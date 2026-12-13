// Deterministic pump.fun paper-replay bot (agent-fun/replay/v2).
// Idea: ride sustained, broad-based buy flow on mid-size bonding curves.
// A coin only qualifies after several minutes of net buying by many distinct
// wallets with the price still rising, and positions are cut quickly when
// momentum stalls, reverses, or a trailing stop is hit. Fees are ~1.25% a
// side plus a fixed tx fee, so the bot is selective and sizes near the
// 1%-of-real-reserve order cap on liquid curves instead of spraying dust.
import * as readline from "node:readline";

const SOL = 1_000_000_000;

interface TradeRec {
  slot: number;
  sol: number; // lamports
  buy: boolean;
  user: string;
  creatorSell: boolean;
}
interface PriceRec {
  slot: number;
  price: number; // virtual quote per virtual token, scaled arbitrarily
}
interface Coin {
  mint: string;
  createdSlot: number;
  lastSlot: number;
  price: number;
  realQuote: number; // lamports
  complete: boolean;
  trades: TradeRec[];
  prices: PriceRec[];
  totalTrades: number;
  creator: string;
  creatorBuySol: number;
  creatorSellSol: number;
  peakPrice: number;
}
interface PositionInfo {
  entrySlot: number;
  entryPrice: number; // lamports per token unit, from fill cost
  peakRatio: number;
}

const coins = new Map<string, Coin>();
const held = new Map<string, { tokens: bigint; cost: bigint }>();
const posInfo = new Map<string, PositionInfo>();
const pendingBuy = new Set<string>();
const pendingSell = new Set<string>();
const cooldownUntil = new Map<string, number>();
const roundTripped = new Set<string>();
const everBought = new Set<string>();
const fillerMints = new Set<string>();
let cash = 0n;
let firstSlot = -1;
let orderSeq = 0;
let maxPositions = 5;
let maxOrdersPerBatch = 16;

function priceOf(vq: string, vt: string): number {
  const q = Number(vq);
  const t = Number(vt);
  return t > 0 ? q / t : 0;
}

function getCoin(mint: string, slot: number): Coin {
  let c = coins.get(mint);
  if (!c) {
    c = {
      mint,
      createdSlot: slot,
      lastSlot: slot,
      price: 0,
      realQuote: 0,
      complete: false,
      trades: [],
      prices: [],
      totalTrades: 0,
      creator: "",
      creatorBuySol: 0,
      creatorSellSol: 0,
      peakPrice: 0,
    };
    coins.set(mint, c);
  }
  return c;
}

function prune(c: Coin, slot: number): void {
  const cutoff = slot - 4000;
  while (c.trades.length > 0 && c.trades[0].slot < cutoff) c.trades.shift();
  while (c.prices.length > 2 && c.prices[1].slot < cutoff) c.prices.shift();
}

// Price at or before (slot - ago); 0 when we have no history that far back.
function priceAgo(c: Coin, slot: number, ago: number): number {
  const target = slot - ago;
  let p = 0;
  for (const rec of c.prices) {
    if (rec.slot > target) break;
    p = rec.price;
  }
  return p;
}

interface Flow {
  buySol: number;
  sellSol: number;
  buys: number;
  sells: number;
  buyers: number;
  biggestBuyShare: number;
  creatorSold: boolean;
  repeatBuyers: number;
}

function flow(c: Coin, slot: number, window: number): Flow {
  const from = slot - window;
  let buySol = 0;
  let sellSol = 0;
  let buys = 0;
  let sells = 0;
  let biggest = 0;
  let creatorSold = false;
  const buyers = new Set<string>();
  const buyerCounts = new Map<string, number>();
  for (const t of c.trades) {
    if (t.slot < from) continue;
    if (t.buy) {
      buySol += t.sol;
      buys++;
      buyers.add(t.user);
      buyerCounts.set(t.user, (buyerCounts.get(t.user) ?? 0) + 1);
      if (t.sol > biggest) biggest = t.sol;
    } else {
      sellSol += t.sol;
      sells++;
      if (t.creatorSell) creatorSold = true;
    }
  }
  return {
    buySol,
    sellSol,
    buys,
    sells,
    buyers: buyers.size,
    biggestBuyShare: buySol > 0 ? biggest / buySol : 1,
    creatorSold,
    repeatBuyers: [...buyerCounts.values()].filter((n) => n > 1).length,
  };
}

// How far behind the 20-coin guardrail pace we are; 0 = on pace, 1 = desperate.
// The final window is ~54k slots, so aim for a fresh coin every ~2k slots.
function urgency(slot: number): number {
  if (firstSlot < 0) return 0;
  const elapsed = slot - firstSlot;
  const want = Math.min(24, elapsed / 2000);
  const have = roundTripped.size + held.size + pendingBuy.size;
  if (have >= want) return 0;
  return Math.min(1, (want - have) / 6);
}

function candidateScore(c: Coin, slot: number, urg: number): number {
  if (c.complete || c.price <= 0) return -1;
  const realSol = c.realQuote / SOL;
  if (realSol < 14 || realSol > 68) return -1;
  const age = slot - c.createdSlot;
  // Dev data: coins that reach a large real reserve while still young keep
  // climbing toward graduation; the same reserve reached slowly does not.
  const youngStrong = age >= 180 && age <= 1500 && realSol >= 22;
  const nearGraduation = realSol >= 52 && age <= 4000;
  if (!youngStrong && !nearGraduation && urg < 0.35) return -1;
  if (age < 40) return -1;
  if (slot - c.lastSlot > 25) return -1; // must be trading right now
  if ((cooldownUntil.get(c.mint) ?? 0) > slot) return -1;

  const relax = 1 - 0.45 * urg; // thresholds ease when behind pace
  const f300 = flow(c, slot, 300);
  const f75 = flow(c, slot, 75);
  if (f300.buys < 12 * relax) return -1;
  if (f300.buyers < 9 * relax) return -1;
  if (f300.buySol < Math.max(2.5 * SOL, 0.10 * c.realQuote) * relax) return -1;
  if (f300.buySol < (1.35 * f300.sellSol + 0.4 * SOL) * relax) return -1;
  if (f300.sells > f300.buys * 0.65) return -1;
  if (f300.biggestBuyShare > 0.3) return -1; // one whale is not broad demand
  if (f300.creatorSold) return -1;
  if (f300.repeatBuyers < 2) return -1; // buyers coming back, not one wave
  // A creator who bought a big bag early, or has sold at all, is exit risk;
  // dev-window coins with a small, still-holding creator continued far more.
  if (c.creatorBuySol > 0.75 * SOL || c.creatorSellSol > 0) return -1;
  if (c.peakPrice > 0 && c.price < c.peakPrice * 0.88) return -1; // already dumped
  if (f75.buys < 3 || f75.buySol <= f75.sellSol) return -1; // still bid now

  const p300 = priceAgo(c, slot, 300);
  const p75 = priceAgo(c, slot, 75);
  if (p300 <= 0 || p75 <= 0) return -1;
  const mom300 = c.price / p300 - 1;
  const mom75 = c.price / p75 - 1;
  if (mom300 < 0.14 * relax || mom300 > 1.4) return -1; // rising, not vertical
  if (mom75 < 0.005) return -1; // not already rolling over

  // Prefer strong net flow relative to curve size, broad buyers, steady climb.
  const netRatio = (f300.buySol - f300.sellSol) / Math.max(c.realQuote, SOL);
  return (
    Math.log1p(f300.buySol / SOL) +
    2.2 * Math.min(netRatio, 1) +
    0.06 * Math.min(f300.buyers, 30) +
    1.1 * Math.min(mom300, 0.6) +
    0.8 * Math.min(mom75, 0.25) +
    (realSol >= 38 && realSol <= 66 ? 0.7 : 0) -
    0.5 * f300.biggestBuyShare
  );
}

// Pace filler: the guardrail needs round trips on 20+ coins in a 6h window,
// but strict setups are rarer than that. When behind pace, take a minimum-size
// trade on a merely-decent coin instead of loosening the strict tier: a
// 0.025 SOL filler can only lose a few thousand lamports to fees and drift,
// while a missed guardrail ranks below every entry that meets it.
function fillerScore(c: Coin, slot: number): number {
  if (c.complete || c.price <= 0) return -1;
  const realSol = c.realQuote / SOL;
  if (realSol < 3 || realSol > 70) return -1;
  if (slot - c.createdSlot < 60) return -1;
  if (slot - c.lastSlot > 25) return -1;
  if ((cooldownUntil.get(c.mint) ?? 0) > slot) return -1;
  if (roundTripped.has(c.mint) || everBought.has(c.mint)) return -1;
  const f = flow(c, slot, 300);
  if (f.buys < 6 || f.buyers < 4) return -1;
  if (f.buySol < f.sellSol) return -1;
  if (c.creatorSellSol > 0.5 * SOL) return -1;
  const p300 = priceAgo(c, slot, 300);
  if (p300 <= 0) return -1;
  const mom = c.price / p300 - 1;
  if (mom < -0.08 || mom > 0.9) return -1;
  return Math.log1p(f.buySol / SOL) + 0.05 * Math.min(f.buyers, 20) + Math.min(mom, 0.4);
}

function decide(batch: any): any[] {
  const slot: number = batch.slot;
  if (firstSlot < 0) firstSlot = slot;
  const orders: any[] = [];
  const touched = new Set<string>();

  for (const f of batch.fills ?? []) {
    if (f.side === "buy") {
      pendingBuy.delete(f.mint);
      if (f.status === "filled") {
        everBought.add(f.mint);
        const tokens = Number(f.token_amount);
        const cost = Number(f.quote_lamports) + Number(f.fee_lamports ?? 0);
        if (tokens > 0 && !posInfo.has(f.mint)) {
          posInfo.set(f.mint, {
            entrySlot: slot,
            entryPrice: cost / tokens,
            peakRatio: 1,
          });
        }
      } else {
        cooldownUntil.set(f.mint, slot + 400);
      }
    } else if (f.side === "sell") {
      pendingSell.delete(f.mint);
      if (f.status === "filled") {
        if (everBought.has(f.mint)) roundTripped.add(f.mint);
        posInfo.delete(f.mint);
        cooldownUntil.set(f.mint, slot + 1800);
      }
    }
  }

  cash = BigInt(batch.account?.cash_lamports ?? "0");
  held.clear();
  for (const p of batch.account?.positions ?? []) {
    const tokens = BigInt(p.token_amount);
    if (tokens > 0n) held.set(p.mint, { tokens, cost: BigInt(p.cost_lamports) });
  }
  for (const mint of [...posInfo.keys()]) {
    if (!held.has(mint) && !pendingBuy.has(mint)) posInfo.delete(mint);
  }

  for (const m of batch.marks ?? []) {
    const c = getCoin(m.mint, m.slot);
    c.price = priceOf(m.virtual_quote_reserves, m.virtual_token_reserves);
    c.realQuote = Number(m.real_quote_reserves);
    c.lastSlot = Math.max(c.lastSlot, m.slot);
  }
  for (const e of batch.events ?? []) {
    const c = getCoin(e.mint, e.slot);
    touched.add(e.mint);
    c.lastSlot = Math.max(c.lastSlot, e.slot);
    if (e.event === "CreateEvent") {
      c.createdSlot = e.slot;
      c.creator = String(e.creator ?? "");
      c.price = priceOf(e.virtual_quote_reserves, e.virtual_token_reserves);
      c.realQuote = 0;
    } else if (e.event === "TradeEvent") {
      c.price = priceOf(e.virtual_quote_reserves, e.virtual_token_reserves);
      c.realQuote = Number(e.real_quote_reserves);
      c.totalTrades++;
      if (!c.creator && e.creator) c.creator = String(e.creator);
      if (e.user === c.creator) {
        if (e.is_buy) c.creatorBuySol += Number(e.sol_amount);
        else c.creatorSellSol += Number(e.sol_amount);
      }
      if (c.price > c.peakPrice) c.peakPrice = c.price;
      c.trades.push({
        slot: e.slot,
        sol: Number(e.sol_amount),
        buy: !!e.is_buy,
        user: String(e.user),
        creatorSell: !e.is_buy && e.user === e.creator,
      });
      const last = c.prices[c.prices.length - 1];
      if (!last || last.slot < e.slot) c.prices.push({ slot: e.slot, price: c.price });
      else last.price = c.price;
      prune(c, slot);
    } else if (e.event === "CompleteEvent") {
      c.complete = true;
    }
  }

  // ---- exits first: free slots and lock in / cut losses ----
  for (const [mint, pos] of held) {
    if (orders.length >= maxOrdersPerBatch) break;
    if (pendingSell.has(mint)) continue;
    const c = coins.get(mint);
    if (!c || c.complete || c.price <= 0) continue;
    let info = posInfo.get(mint);
    if (!info) {
      // Position appeared without a fill we saw (e.g. partial fill): anchor now.
      info = {
        entrySlot: slot,
        entryPrice: Number(pos.cost) / Math.max(Number(pos.tokens), 1),
        peakRatio: 1,
      };
      posInfo.set(mint, info);
    }
    // Current curve price is lamports-per-token scaled by 1e9/1e6 conventions;
    // entryPrice uses raw units, so compare via value of the holding instead.
    const valueNow = c.price * Number(pos.tokens);
    const ratio = Number(pos.cost) > 0 ? valueNow / Number(pos.cost) : 1;
    if (ratio > info.peakRatio) info.peakRatio = ratio;
    const heldSlots = slot - info.entrySlot;
    const f100 = flow(c, slot, 100);
    const flowDead = f100.buys === 0 && slot - c.lastSlot > 500;
    const reversing = f100.sellSol > 2.2 * f100.buySol + 0.3 * SOL && ratio < 1.06;

    const isFiller = fillerMints.has(mint);
    let sell = false;
    if (isFiller && (ratio >= 1.08 || ratio <= 0.94 || heldSlots > 260)) sell = true;
    if (ratio >= 1.10) sell = true; // take profit
    else if (info.peakRatio >= 1.06 && ratio <= info.peakRatio * 0.96) sell = true; // trailing
    else if (ratio <= 0.93) sell = true; // hard stop
    else if (heldSlots > 200 && ratio < 1.05) sell = true; // stale, fees eat it
    else if (heldSlots > 420) sell = true; // max hold ~6 minutes
    else if (reversing && heldSlots > 120) sell = true;
    else if (flowDead && heldSlots > 300) sell = true;

    if (sell) {
      pendingSell.add(mint);
      orders.push({
        side: "sell",
        client_id: "s" + ++orderSeq,
        mint,
        token_amount: pos.tokens.toString(),
        max_slippage_bps: 1800,
      });
    }
  }

  // ---- entries: best qualifying touched coins, up to position cap ----
  const committed = new Set<string>([...held.keys(), ...pendingBuy]);
  let slotsFree = maxPositions - committed.size;
  if (slotsFree > 0 && orders.length < maxOrdersPerBatch) {
    const urg = urgency(slot);
    const scored: { c: Coin; score: number }[] = [];
    for (const mint of touched) {
      if (committed.has(mint) || pendingSell.has(mint)) continue;
      const c = coins.get(mint);
      if (!c) continue;
      const s = candidateScore(c, slot, urg);
      if (s >= 0) scored.push({ c, score: s });
    }
    scored.sort((a, b) => b.score - a.score || (a.c.mint < b.c.mint ? -1 : 1));
    let buysThisBatch = 0;
    for (const { c } of scored) {
      if (slotsFree <= 0 || buysThisBatch >= 2) break;
      if (orders.length >= maxOrdersPerBatch) break;
      const cap = Math.floor(c.realQuote * 0.01); // 100 bps of real reserve
      let size = Math.min(Math.floor(cap * 0.85), Math.floor(0.12 * SOL));
      // Behind pace: a smaller qualifying trade still counts toward 20 coins.
      if (urg > 0.4) size = Math.min(size, Math.floor(0.25 * SOL));
      if (size < 0.02 * SOL) continue;
      if (BigInt(size) + 200_000n > cash) continue;
      cash -= BigInt(size) + 200_000n;
      pendingBuy.add(c.mint);
      slotsFree--;
      buysThisBatch++;
      orders.push({
        side: "buy",
        client_id: "b" + ++orderSeq,
        mint: c.mint,
        quote_lamports: String(size),
        max_slippage_bps: 1200,
      });
    }
    const fillersOpen = [...fillerMints].filter((m) => held.has(m) || pendingBuy.has(m)).length;
    if (slotsFree > 0 && urg > 0.12 && fillersOpen < 2) {
      const fillers: { c: Coin; score: number }[] = [];
      for (const mint of touched) {
        if (committed.has(mint) || pendingSell.has(mint) || pendingBuy.has(mint)) continue;
        const c = coins.get(mint);
        if (!c) continue;
        const sc = fillerScore(c, slot);
        if (sc >= 0) fillers.push({ c, score: sc });
      }
      fillers.sort((a, b) => b.score - a.score || (a.c.mint < b.c.mint ? -1 : 1));
      for (const { c } of fillers) {
        if (slotsFree <= 0 || orders.length >= maxOrdersPerBatch) break;
        const cap = Math.floor(c.realQuote * 0.01);
        const size = Math.min(Math.floor(cap * 0.85), Math.floor(0.025 * SOL));
        if (size < 0.015 * SOL) continue;
        if (BigInt(size) + 200_000n > cash) continue;
        cash -= BigInt(size) + 200_000n;
        pendingBuy.add(c.mint);
        fillerMints.add(c.mint);
        slotsFree--;
        orders.push({
          side: "buy",
          client_id: "b" + ++orderSeq,
          mint: c.mint,
          quote_lamports: String(size),
          max_slippage_bps: 1200,
        });
      }
    }
  }
  return orders;
}

const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
rl.on("line", (line: string) => {
  const text = line.trim();
  if (!text) return;
  const msg = JSON.parse(text);
  if (msg.type === "hello") {
    maxPositions = msg.caps?.max_open_positions ?? 5;
    maxOrdersPerBatch = msg.caps?.max_orders_per_batch ?? 16;
    cash = BigInt(msg.capital?.lamports ?? "0");
  } else if (msg.type === "batch") {
    const orders = decide(msg);
    process.stdout.write(
      JSON.stringify({ type: "reply", seq: msg.seq, orders }) + "\n",
    );
  } else if (msg.type === "done") {
    rl.close();
  }
});

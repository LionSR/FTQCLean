/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SingleDensity
import FTQCLean.Stabilizer.SingleSize
import FTQCLean.FT.MemoryNearPrice
import FTQCLean.FT.Readout.PackedQuote

/-!
# One-error block sizing and readout prices

Run `lake env lean --run tools/single_budget.lean --help`.
All rows are CSV. The deadline mode distinguishes exact prices
from one-sided bounds. A lower bound alone gives no assurance
that the deadline is feasible. See `docs/new-results/single-exact.md`.
-/

open StabCode StabCode.Memory PauliReadout

private def usage : String :=
  "Use lake env lean --run tools/single_budget.lean MODE ARGS\n\
  length N ...       maximum payload for N sites\n\
  payload K ...      shortest block for K logical qubits\n\
  rate A ...         shortest positive block at rate >= 1 - 1/A, A >= 2\n\
  deadline N T ...   direct readout for N sites at each deadline T\n\
  risk N J P Q       minimum failure budget on J block-rounds, p = P/Q\n\
  lifetime N P Q E F maximum block-rounds at p = P/Q, failure budget E/F\n\
  The last three modes use perfect or seven-hole lengths at maximum payload.\n\
  Risk and lifetime require N >= 40. All arguments are unsigned integers."

private def failUsage {α : Type} (message : String) : IO α :=
  throw (IO.userError (message ++ "\n" ++ usage))

private def parse (s : String) : IO ℕ :=
  match s.toNat? with
  | some n => pure n
  | none => failUsage s!"Expected an unsigned integer, got {s}."

private def packed (n : ℕ) (memory : Bool) : IO (ℕ × ℕ) := do
  let r := singleRank n
  let w := (3 * n + 1) / 4
  unless decide (PackedWeight n r w) do
    failUsage s!"{n} is outside the perfect and seven-hole families."
  if memory && n < 40 then failUsage "Use at least 40 sites for this memory result."
  return (r, w)

private def sizeTable (mode : String) (ns : List ℕ) : IO Unit := do
  if mode == "rate" && ns.any (· < 2) then failUsage "Each A must be at least two."
  IO.println "mode,requested,sites,checks,max_logical"
  for m in ns do
    let n := if mode == "length" then m else if mode == "rate" then densitySize m else singleSize m
    let r := singleRank n
    IO.println s!"{mode},{m},{n},{r},{n-r}"

private def clocks (n : ℕ) (ts : List ℕ) : IO Unit := do
  let (r, w) ← packed n false
  IO.println "sites,logical,checks,check_weight,layers,controls,two_qubit_gates,status"
  for t in ts do
    let (price, status) := match packedQuote n t with
      | some price => (price, "exact")
      | none => (rowPrice r w t, "lower_bound_only")
    IO.println s!"{n},{n-r},{r},{w},{t},{price.1},{price.2},{status}"

private def riskTable (n j u v : ℕ) : IO Unit := do
  let (r, _) ← packed n true
  unless 0 < j && 0 < v && u ≤ v do failUsage "Use J > 0, Q > 0 and P <= Q."
  let y := nearRisk n j ((u : ℚ) / v)
  IO.println "sites_cap,logical,rounds,p_num,p_den,risk_num,risk_den"
  IO.println s!"{n},{n-r},{j},{u},{v},{y.num},{y.den}"

private def lifetimeTable (n u v e f : ℕ) : IO Unit := do
  let (r, _) ← packed n true
  unless 0 < u && u ≤ v && e < f do failUsage "Use 0 < P <= Q and E < F."
  let m := nearLifetime n ((u : ℚ) / v) ((e : ℚ) / f)
  IO.println "sites_cap,logical,p_num,p_den,budget_num,budget_den,max_block_rounds"
  IO.println s!"{n},{n-r},{u},{v},{e},{f},{m}"

def main (args : List String) : IO Unit := do
  match args with
  | [] | ["--help"] | ["-h"] => IO.println usage
  | mode :: rest =>
    let xs ← rest.mapM parse
    match mode, xs with
    | "length", _ :: _ | "payload", _ :: _ | "rate", _ :: _ => sizeTable mode xs
    | "deadline", n :: t :: ts => clocks n (t :: ts)
    | "risk", [n, j, u, v] => riskTable n j u v
    | "lifetime", [n, u, v, e, f] => lifetimeTable n u v e f
    | _, _ => failUsage "Unknown mode or wrong number of arguments."

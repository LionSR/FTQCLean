/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleDensity
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleSize
import FTQCLean.FT.Memory.CheckBudget.PackedPlan
import FTQCLean.FT.Readout.Bounds.WireTime

/-!
# One-error block sizing and readout prices

Run `lake env lean --run tools/single_budget.lean --help`.
All rows are CSV. The deadline mode distinguishes exact prices
from one-sided bounds. A lower bound alone gives no assurance
that the deadline is feasible. The precise tests are
`exact_budgets`, `fastestWith_spec` and `direct_lifetime_iff`.
See `docs/new-results/packed-readout.md`.
-/

open StabCode StabCode.Memory PauliReadout

private def usage : String :=
  "Use lake env lean --run tools/single_budget.lean MODE ARGS\n\
  length N ...       maximum payload for N sites\n\
  payload K ...      shortest block for K logical qubits\n\
  rate A ...         shortest positive block at rate >= 1 - 1/A, A >= 2\n\
  rank R ...         longest block, fastest readout and least wire-time, R >= 16\n\
  deadline N T ...   direct readout for N sites at each deadline T\n\
  hardware N A G     fastest direct readout with A controls, G gates\n\
  joint N A G P Q E F  fastest readout and maximum lifetime\n\
  risk N J P Q       minimum failure budget on J block-rounds, p = P/Q\n\
  lifetime N P Q E F maximum block-rounds at p = P/Q, failure budget E/F\n\
  The last five modes use perfect or seven-hole lengths at maximum payload.\n\
  Hardware and joint use rank >= 16. A excludes data. G counts two-qubit gates.\n\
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

private def ranks (rs : List ℕ) : IO Unit := do
  if rs.any (· < 16) then failUsage "Each R must be at least 16."
  IO.println ("checks,sites,logical,check_weight,site_load,first_layers,controls," ++
    "two_qubit_gates,total_wires,min_wire_layers,extra_wire_layers_per_late_layer_at_least")
  for r in rs do
    let n := packedLength r
    let w := packedWeight r
    let t := firstClock r
    let c := firstCopies r w
    let a := r * c
    let g := r * (w + (c - 1))
    let start := s!"{r},{n},{n-r},{w},{packedDegree r},{t},{a},{g}"
    IO.println s!"{start},{n+a},{wireTime n r w},{wireSlope n r w}"

private def clocks (n : ℕ) (ts : List ℕ) : IO Unit := do
  let (r, w) ← packed n false
  IO.println "sites,logical,checks,check_weight,layers,controls,two_qubit_gates,status"
  for t in ts do
    let start := s!"{n},{n-r},{r},{w},{t}"
    if 8 ≤ r && t < firstClock r then
      IO.println s!"{start},,,impossible"
    else
      let cert := 16 ≤ r || (packedQuote n t).isSome
      let status := if cert then "exact" else "lower_bound_only"
      let (a, g) := rowPrice r w t
      IO.println s!"{start},{a},{g},{status}"

private def hardware (n a g : ℕ) (life : Option ℕ := none) : IO Unit := do
  let (r, w) ← packed n false
  if r < 16 then failUsage "Use a block with at least 16 checks."
  let head := "sites,logical,checks,control_cap,gate_cap,status,layers,controls,two_qubit_gates"
  let extra := if life.isSome then ",max_block_rounds" else ""
  IO.println (head ++ extra)
  let start := s!"{n},{n-r},{r},{a},{g}"
  match fastestWith r w a g with
  | none => IO.println (s!"{start},impossible,,," ++ if life.isSome then "," else "")
  | some t =>
    let (ca, cg) := rowPrice r w t
    let suffix := life.elim "" fun j => s!",{j}"
    IO.println s!"{start},exact,{t},{ca},{cg}{suffix}"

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
    | "rank", r :: rs => ranks (r :: rs)
    | "deadline", n :: t :: ts => clocks n (t :: ts)
    | "hardware", [n, a, g] => hardware n a g
    | "joint", [n, a, g, u, v, e, f] =>
      unless 0 < u && u ≤ v && e < f do failUsage "Use 0 < P <= Q and E < F."
      hardware n a g (some (nearLifetime n ((u : ℚ) / v) ((e : ℚ) / f)))
    | "risk", [n, j, u, v] => riskTable n j u v
    | "lifetime", [n, u, v, e, f] => lifetimeTable n u v e f
    | _, _ => failUsage "Unknown mode or wrong number of arguments."

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistillFactory
import FTQCSkel.FT.Universal.LinProg

/-!
# A parallel schedule of the magic-state factories

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.7.2 (the
`15`-to-`1` distillation, `r` rounds, eqs. (14.58) to (14.60)) and Theorem 10.4 (size
`O(T polylog (T / ε))`, wait locations included, Definition 10.1).

The factory `Fac.depth (r + 1)` runs fifteen copies of `Fac.depth r` and then the
distillation gadget `DistillCircuit.prog` (`245` locations). The copies act on disjoint qubits
and read only their own records, so they run side by side; the gadget runs one location per
step after them. The factory of depth `r` takes `245 r` steps, its output qubit is touched
only in the last `245` of them, and the spans of its qubits sum to at most `750 (15 ^ r - 1)`:
the qubits of a round wait at most `374` steps (the output of a copy, until the gadget reads
it), so the number of wait locations of a factory is linear in its number of locations.

## Main definitions

* `FProg.gT`: the step of a location of the gadget (its position in the gadget).
* `FProg.facTime`: the steps of the factory of depth `r`.

## Main statements

* `FProg.facTime_lt`, `FProg.opSched_facTime`: the factory runs in `245 r` steps, with a valid
  schedule.
* `FProg.le_facTime_of_out`: the output qubit is touched only in the last round.
* `FProg.sum_opSpan_facTime_le`: the spans of the qubits of the factory.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open CSSTower MTower DistillTower DistillCircuit

/-- **The step of a location of the distillation gadget**: its position in
`DistillCircuit.prog` (stages `0` to `11` of `15`, `5`, `5`, `75`, `15`, `15`, `15`, `15`, `75`,
`4`, `4`, `2` locations). -/
noncomputable def gT : DL → ℕ
  | .prepC p => idx p
  | .prepI i => 15 + i.val
  | .hadI i => 20 + i.val
  | .fan i p => 25 + 15 * i.val + idx p
  | .tel p => 100 + idx p
  | .mz p => 115 + idx p
  | .sc p => 130 + idx p
  | .sd p => 145 + idx p
  | .unfan i p => 160 + 15 * i.val + idx p
  | .hadT k => 235 + k.val
  | .ms k => 239 + k.val
  | .zc k => 243 + k.val

/-- The gadget takes `245` steps. -/
theorem gT_lt (d : DL) : gT d < 245 := by
  cases d with
  | prepC p => have := idx_lt p; simp only [gT]; omega
  | prepI i => have := i.isLt; simp only [gT]; omega
  | hadI i => have := i.isLt; simp only [gT]; omega
  | fan i p => have := i.isLt; have := idx_lt p; simp only [gT]; omega
  | tel p => have := idx_lt p; simp only [gT]; omega
  | mz p => have := idx_lt p; simp only [gT]; omega
  | sc p => have := idx_lt p; simp only [gT]; omega
  | sd p => have := idx_lt p; simp only [gT]; omega
  | unfan i p => have := i.isLt; have := idx_lt p; simp only [gT]; omega
  | hadT k => have := k.isLt; simp only [gT]; omega
  | ms k => have := k.isLt; simp only [gT]; omega
  | zc k => have := k.isLt; simp only [gT]; omega

/-- **The steps of the factory of depth `r`**: the fifteen copies of depth `r - 1` side by
side at their own steps, then the gadget one location per step from the step `245 (r - 1)`. -/
noncomputable def facTime : ∀ r, (Fac.depth r).L → ℕ
  | 0 => fun _ => 0
  | r + 1 => fun l =>
    (Sum.elim (fun pl => facTime r pl.2) (fun d => 245 * r + gT d) :
      {x : Fin 4 → ZMod 2 // x ≠ 0} × (Fac.depth r).L ⊕ DL → ℕ) l

/-- **The factory of depth `r` runs in `245 r` steps.** -/
theorem facTime_lt : ∀ (r : ℕ) (l : (Fac.depth r).L), facTime r l < 245 * r
  | 0, l => (l : Empty).elim
  | r + 1, .inl pl => by
    have := facTime_lt r pl.2
    change facTime r pl.2 < 245 * (r + 1)
    omega
  | r + 1, .inr d => by
    have := gT_lt d
    change 245 * r + gT d < 245 * (r + 1)
    omega

-- SKEL unit=g10.lin_fac size=M route=induction on r (r = 0: empty program). Step: stepProg =
--   copies (flatMap over finRange 15 of subProg (ptE k)) ++ gadget; List.pairwise_append and
--   List.pairwise_flatMap. Inside a copy: the hypothesis for depth r, moved along subQ p
--   (injective: Op.supp of Op.map is the image, supp_map) and stepPh (its flag on (p, l) is
--   F.ph on the records of copy p, so PhIndep transfers). Two copies p ≠ p': qubits subQ p q
--   vs subQ p' q' differ (mag p / env (p, q)), flags read only their own copy. Copy before
--   gadget: steps < 245 r ≤ 245 r + gT, nothing to show. Gadget: gT strictly increases along
--   DistillCircuit.prog (map_fst_prog = labs; check gT on labs, e.g. by List.Pairwise on the
--   explicit stages), so opSched_of_lt
/-- **The schedule of the factory is valid.** -/
theorem opSched_facTime (r : ℕ) :
    OpSched (Fac.depth r).ph (facTime r) (Fac.depth r).prog := by
  sorry

-- SKEL unit=g10.lin_fac size=S route=the output of depth r + 1 is info 0 (Fac.step, out
--   field); copies act on subQ p q ∈ {mag p, env (p, q)} ≠ info 0; so x is a gadget location,
--   step 245 r + gT ≥ 245 r
/-- **The output qubit is touched only in the last round**: from the step `245 r` on, for the
factory of depth `r + 1`. -/
theorem le_facTime_of_out (r : ℕ) {x : (Fac.depth (r + 1)).L × Op (Fac.depth (r + 1)).Q}
    (hx : x ∈ (Fac.depth (r + 1)).prog) (hq : (Fac.depth (r + 1)).out ∈ x.2.supp) :
    245 * r ≤ facTime (r + 1) x.1 := by
  sorry

-- SKEL unit=g10.lin_fac size=M route=induction on r with S_{r+1} ≤ 15 S_r + 10265 (so
--   S_r ≤ 734 (15 ^ r - 1)). Qubits of depth r + 1 (DQ (Q15 × F.Q)): env (p, q), q ≠ out: the
--   span of q in the copy (steps unchanged); mag p: the output of copy p (steps in
--   [245 (r - 1), 245 r) by le_facTime_of_out and facTime_lt; none if r = 0, the leaf) and
--   tel p, mz p at 245 r + 100 + idx p, 245 r + 115 + idx p: span ≤ 245 + 129 = 374;
--   code p: prepC .. unfan, span ≤ 234; info i: prepI .. zc, span ≤ 229; the gadget alone gives
--   15 · 234 + 5 · 229 ≤ 4655. Fintype.sum over DQ via an equivalence (dqEquiv in PlainComp)
/-- **The spans of the factory of depth `r`** sum to at most `750 (15 ^ r - 1)`. -/
theorem sum_opSpan_facTime_le (r : ℕ) :
    ∑ q, opSpan (facTime r) (Fac.depth r).prog q + 750 ≤ 750 * 15 ^ r := by
  sorry

end FProg

end MemTower

end HilbertMB

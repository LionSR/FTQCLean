/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.BasePair
import FTQCLean.FT.Threshold.BiasedDirect.DirectSubNoise
import FTQCLean.FT.Threshold.Fibonacci.Recursion

/-!
# Bell pairs of every level in the repetition code

The Bell pairs of the Fibonacci scheme are prepared on blocks of seven qubits of the repetition
code by parity measurements (`BiasedDirect.dirPair`). Every parity is measured seven times in the
block teleportations and five times in the other steps, and every input is the first accepted one of
four attempts. Under noise with two kinds of faults, the errors of the accepted pairs have
strengths bounded by a recursion on fixed-point numbers (`BiasedDirect.dirStr`).

## Main definitions

* `BiasedDirect.dirPair`: the preparation of a pair of level `n + 1`, with its output qubits.
* `BiasedDirect.RepStr`, `BiasedDirect.dirStr`: the strengths, as fixed-point numbers.

## Main statements

* `BiasedDirect.repOk_dirPair`: the circuits prepare Bell pairs, with these strengths.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V and Appendix D; P. Aliferis and J. Preskill, *Fibonacci scheme for
fault-tolerant quantum computation*, arXiv:0809.5063, Sections III and IV; D. Gottesman, *Surviving
as a Quantum Computer in a Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace BiasedDirect

open FibonacciScheme

/-! ### The circuits -/

/-- A preparation of Bell pairs of level `j` on blocks of seven qubits, with its output qubits. -/
abbrev RepPrep (j : ℕ) : Type 1 :=
  Σ S : SelectCircuit (Bool × Frame j), (Bool × Addr j) × Fin (2 * 3 + 1) → S.Q

/-- **The preparation of a Bell pair of level `n + 1`**: a block teleportation of pairs of level `n`
and, from level two on, a teleportation of the subblocks, with four attempts for every input. -/
noncomputable def dirPair : ∀ n : ℕ, RepPrep (n + 1)
  | 0 => ⟨dirBlock 3 3 (basePair 3 2 1) baseOut, dirOut⟩
  | n + 1 => ⟨dirSub 3 2 (dirBlock 3 3 (dirPair n).1 (dirPair n).2) dirOut (dirPair n).1
      (dirPair n).2, dirSubOut⟩

/-! ### The strengths

The rates of the dephasing faults (`Q false`) and of the other faults (`Q true`) are fixed-point
numbers. -/

variable (Q : Bool → ℕ)

/-- **The strengths of a pair**: for every picture and level, the weight of a mark, the constant and
the rate of the flips of a block, and the probability of rejection. -/
abbrev RepStr : Type := (Bool → ℕ → ℕ) × (ℕ × ℕ × ℕ) × ℕ

/-- The weight of a mark, after the choice of an attempt. -/
def RepStr.mk (s : RepStr) : ℕ := mulUp (geoUp s.2.2) s.2.1.1

/-- The constant of the flips, after the choice of an attempt. -/
def RepStr.cst (s : RepStr) : ℕ := mulUp (geoUp s.2.2) s.2.1.2.1

/-- The weight of a bad block that takes part in `c` parities, each measured `r` times. -/
def badUp (r β g lam c : ℕ) : ℕ :=
  β + (c * r * 7 * Q true + 35 * mulUp g (powUp (lam + (c * r + 1) * Q false) 4))

/-- The weight of a wrong majority of seven measurements of the parity of `c` blocks. -/
def voteSeven (c : ℕ) : ℕ := 35 * powUp ((c * 7 + 2) * Q false) 4

/-- The weight of a wrong majority of five measurements of the parity of `c` blocks. -/
def voteFive (c : ℕ) : ℕ := 10 * powUp ((c * 7 + 2) * Q false) 3

/-- The strengths of the sources made by a block teleportation. -/
def dirQUp (s : RepStr) (m : Bool) : LeafS → ℕ
  | .inl e => bif m then badUp Q 7 s.mk s.cst s.2.1.2.2 1
      else (bif e == 0 then 3 else 2) * 7 * 7 * Q true
  | .inr (h, a) => bif m then (bif h || a then 0 else badUp Q 7 s.mk s.cst s.2.1.2.2 2)
      else bif a then voteSeven Q (bif h then 4 else 3) else 0

/-- The strength of the single locations on a subblock of the test `h`. -/
def dirTUp (s : RepStr) (m h : Bool) : ℕ :=
  dirQUp Q s m (.inr (h, false)) + dirQUp Q s m (.inr (h, true)) + dirQUp Q s m (.inl 0) +
    dirQUp Q s m (.inl (via h))

/-- The strengths of the errors of a decoded block in a block teleportation. -/
def dirArg (j : ℕ) (s : RepStr) (m h : Bool) (l : ℕ) : ℕ :=
  if l ≤ j then cTest false m h * mulUp (geoUp s.2.2) (s.1 m l) + leafStr (dirTUp Q s m h) l else 0

/-- **Block teleportation** of pairs of level `j` with the strengths `s`. -/
def dirBlockUp (j : ℕ) (s : RepStr) : RepStr :=
  (fun m l => if l ≤ j then cOut false m * mulUp (geoUp s.2.2) (s.1 m l) +
      leafStr (dirQUp Q s m (.inl 1)) l
    else max (decUp (dirArg Q j s m false) (j + 1)).2.2 (decUp (dirArg Q j s m true) (j + 1)).2.2,
  (s.mk + 7 * 7 * Q true, s.cst, s.2.1.2.2 + 7 * Q false),
  12 * powUp s.2.2 4 +
    (((decUp (dirArg Q j s true true) (j + 1)).1 + (decUp (dirArg Q j s true false) (j + 1)).1) +
      ((decUp (dirArg Q j s false true) (j + 1)).1 + (decUp (dirArg Q j s false false) (j + 1)).1)))

/-- The strengths of the errors of the record of a subblock teleportation. -/
def dirSubQUp (P s : RepStr) (m : Bool) : ℕ :=
  bif m then badUp Q 5 P.mk P.cst P.2.1.2.2 1 + badUp Q 5 s.mk s.cst s.2.1.2.2 1
    else 2 * (5 * 7) * Q true + voteFive Q 2

/-- The strengths of the errors of a decoded subblock in a subblock teleportation. -/
def dirSubArg (P s : RepStr) (m : Bool) (l : ℕ) : ℕ :=
  mulUp (geoUp P.2.2) (P.1 m l) + mulUp (geoUp s.2.2) (s.1 m l) + leafStr (dirSubQUp Q P s m) l

/-- **Subblock teleportation** of a pair of level `j + 1` with the strengths `P` through pairs of
level `j` with the strengths `s`. -/
def dirSubUp (j : ℕ) (P s : RepStr) : RepStr :=
  (fun m l => if l < j then mulUp (geoUp s.2.2) (s.1 m l)
    else if l = j then mulUp (geoUp s.2.2) (s.1 m l) + (decUp (dirSubArg Q P s m) j).2.2
    else mulUp (geoUp P.2.2) (P.1 m l),
  (s.mk, s.cst, s.2.1.2.2),
  powUp P.2.2 4 + 8 * powUp s.2.2 4 + (8 * (decUp (dirSubArg Q P s true) j).1 +
    8 * (decUp (dirSubArg Q P s false) j).1))

/-- The strengths of the physical pair. -/
def baseUp : RepStr :=
  (fun m _ => bif m then 0 else 70 * Q true + 5 * powUp (16 * Q false) 4,
    (35 * Q true, unit, 6 * Q false),
      70 * Q true + 10 * powUp (16 * Q false) 2)

/-- **The strengths of the pair of level `n + 1`.** -/
def dirStr : ℕ → RepStr
  | 0 => dirBlockUp Q 0 (baseUp Q)
  | n + 1 => dirSubUp Q (n + 1) (dirBlockUp Q (n + 1) (dirStr n)) (dirStr n)

theorem leafStr_up' (a l : ℕ) : leafStr (up a) l = up (leafStr a l) := by
  rw [leafStr, leafStr]
  split_ifs
  · rfl
  · exact up_zero.symm

/-! ### Bounds of the strengths -/

/-- The rates of the noise. -/
noncomputable def rateE (k : Bool) : ℝ≥0∞ := up (Q k)

variable {Q}

theorem badC_le {r lam c b g : ℕ} {β γ : ℝ≥0∞} (hβ : β ≤ up b) (hg : γ ≤ up g) :
    badC 3 r (rateE Q) β γ (up lam) c ≤ up (badUp Q r b g lam c) := by
  rw [badC, badUp, up_add, up_add, up_mul, up_mul]
  refine add_le_add hβ (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_up hg ?_)))
  rw [rateE, ← up_mul, ← up_add]
  exact up_pow _ 4

theorem voteC_seven (c : ℕ) : voteC 7 3 (rateE Q) c ≤ up (voteSeven Q c) := by
  rw [voteC, voteSeven, up_mul, rateE, ← up_mul]
  exact mul_le_mul' le_rfl (up_pow _ 4)

theorem voteC_five (c : ℕ) : voteC 7 2 (rateE Q) c ≤ up (voteFive Q c) := by
  rw [voteC, voteFive, up_mul, rateE, ← up_mul]
  exact mul_le_mul' le_rfl (up_pow _ 3)

theorem dirQ_le (s : RepStr) (m : Bool) (l : LeafS) :
    dirQ 3 3 (rateE Q) (up (geoUp s.2.2) * up s.2.1.1) (up (geoUp s.2.2) * up s.2.1.2.1)
      (up s.2.1.2.2) m l ≤ up (dirQUp Q s m l) := by
  rcases l with e | ⟨h, a⟩
  · cases m
    · change _ ≤ up ((bif e == 0 then 3 else 2) * 7 * 7 * Q true)
      rw [up_mul]
      exact le_of_eq (congrArg (fun c : ℕ => (c : ℝ≥0∞) * rateE Q true) rfl)
    · exact badC_le (up_mul_up _ _) (up_mul_up _ _)
  · cases m
    · cases a
      · exact zero_le
      · exact voteC_seven _
    · cases h <;> cases a
      · exact badC_le (up_mul_up _ _) (up_mul_up _ _)
      · exact zero_le
      · exact zero_le
      · exact zero_le

theorem dirT_le (s : RepStr) (m h : Bool) :
    dirT 3 3 (rateE Q) (up (geoUp s.2.2) * up s.2.1.1) (up (geoUp s.2.2) * up s.2.1.2.1)
      (up s.2.1.2.2) m h ≤ up (dirTUp Q s m h) := by
  rw [dirT, dirTUp, up_add, up_add, up_add]
  exact add_le_add (add_le_add (add_le_add (dirQ_le s m _) (dirQ_le s m _)) (dirQ_le s m _))
    (dirQ_le s m _)

theorem dirSubQ_le (P s : RepStr) (m : Bool) :
    subQ 3 2 (rateE Q) (subBad 3 2 (rateE Q) (up (geoUp P.2.2) * up P.2.1.1)
      (up (geoUp P.2.2) * up P.2.1.2.1) (up P.2.1.2.2) (up (geoUp s.2.2) * up s.2.1.1)
        (up (geoUp s.2.2) * up s.2.1.2.1) (up s.2.1.2.2)) m true ≤ up (dirSubQUp Q P s m) := by
  cases m
  · change _ ≤ up (2 * (5 * 7) * Q true + voteFive Q 2)
    rw [up_add, up_mul]
    exact add_le_add (le_of_eq (congrArg (fun c : ℕ => (c : ℝ≥0∞) * rateE Q true) rfl))
      (voteC_five 2)
  · change _ ≤ up (badUp Q 5 P.mk P.cst P.2.1.2.2 1 + badUp Q 5 s.mk s.cst s.2.1.2.2 1)
    rw [up_add]
    exact add_le_add (badC_le (up_mul_up _ _) (up_mul_up _ _))
      (badC_le (up_mul_up _ _) (up_mul_up _ _))

theorem leafStr_le {a : ℝ≥0∞} {b : ℕ} (h : a ≤ up b) (l : ℕ) :
    leafStr a l ≤ up (leafStr b l) := by
  rw [← leafStr_up', leafStr, leafStr]
  split_ifs
  · exact h
  · exact le_rfl

/-! ### The quality of the pairs -/

/-- Larger strengths. -/
theorem RepGood.mono {j n : ℕ} {L : Type} {K : L → Bool → Set Fault} {q : Bool → ℝ≥0∞}
    {x x' : Bool → ℕ → ℝ≥0∞} {β β' g g' lam lam' ρ ρ' : ℝ≥0∞} {acc : (L → Fault) → Bool}
    {N : (L → Fault) → Bool → Bool → Noise j} {e : (L → Fault) → Bool × Addr j → LErr n}
    (h : RepGood K q x β g lam ρ acc N e) (hx : ∀ m, ∀ l ≤ j, x m l ≤ x' m l) (hβ : β ≤ β')
    (hg : g ≤ g') (hl : lam ≤ lam') (hρ : ρ ≤ ρ') : RepGood K q x' β' g' lam' ρ' acc N e :=
  ⟨fun p => (h.good_x p).mono le_rfl (prod_le_prod fun h _ => Pat.wt_mono (hx false) (p h)),
    fun p s => (h.good_z p s).mono le_rfl (mul_le_mul'
      (prod_le_prod fun h _ => Pat.wt_mono (hx true) (p h))
        (prod_le_prod fun y _ => LPat.wt_mono hβ hg hl (s y))), h.reject.mono le_rfl hρ⟩

variable (Q) in
/-- **A preparation of the quality `s`**: the circuit prepares Bell pairs whose errors, under noise
of the rates `Q`, have the strengths `s`. -/
def RepOk {j : ℕ} (S : RepPrep j) (s : RepStr) : Prop :=
  1 ≤ up s.2.1.2.1 ∧ ∃ (acc : (S.1.L → Fault) → Bool) (N : (S.1.L → Fault) → Bool → Bool → Noise j)
    (cb : (S.1.L → Fault) → (S.1.L → Bool) → Bool → Bool)
    (e : (S.1.L → Fault) → Bool × Addr j → LErr (2 * 3 + 1)), IsRepBell S.1 S.2 acc N cb e ∧
      RepGood (circK S.1.toCircuit) (rateE Q) (fun m l => up (s.1 m l)) (up s.2.1.1) (up s.2.1.2.1)
        (up s.2.1.2.2) (up s.2.2) acc N e

theorem one_le_cst {s : RepStr} (h : 1 ≤ up s.2.1.2.1) : 1 ≤ up s.cst :=
  (one_le_mul (one_le_geoUp s.2.2) h).trans (up_mul_up _ _)

theorem RepOk.block {j : ℕ} {S : RepPrep j} {s : RepStr} (h : RepOk Q S s) :
    RepOk Q ⟨dirBlock 3 3 S.1 S.2, dirOut⟩ (dirBlockUp Q j s) := by
  obtain ⟨hg, acc, N, cb, e, hB, hn⟩ := h
  refine ⟨one_le_cst hg, _, _, _, _, isRepBell_dirBlock 3 3 hB, ?_⟩
  have h1 := repGood_dirBlock (M := 3) (u := 3) (ρ' := up (dirBlockUp Q j s).2.2)
    (x' := fun m l => up ((dirBlockUp Q j s).1 m l)) (y := fun m h l => up (dirArg Q j s m h l))
    hn hg (one_le_geoUp s.2.2) (sum_pow_le_geoUp s.2.2) (fun m h l hl => ?_) (fun m h l hl => ?_)
      (fun m h => ?_) ?_
  · rw [circK_dirBlock]
    refine h1.mono (fun _ _ _ => le_rfl) ?_ (up_mul_up _ _) ?_ le_rfl
    · change _ ≤ up (s.mk + 7 * 7 * Q true)
      rw [up_add, up_mul]
      exact add_le_add (up_mul_up _ _) le_rfl
    · change _ ≤ up (s.2.1.2.2 + 7 * Q false)
      rw [up_add, up_mul]
      exact le_rfl
  · rw [dirArg, ite_eq_left hl, up_add]
    exact add_le_add (mul_up_le _ _ _) (leafStr_le (dirT_le s m h) l)
  · rw [dirBlockUp]
    simp only [hl, ite_true]
    rw [up_add]
    refine add_le_add (mul_up_le _ _ _) (leafStr_le ((dirQ_le s m _).trans (le_of_eq ?_)) l)
    cases h <;> cases m <;> rfl
  · rw [dirBlockUp]
    simp only [Nat.not_succ_le_self, ite_false]
    refine (decW_le_decUp fun i _ => le_rfl).2.2.trans (up_mono ?_)
    cases h
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have h2 : ∀ m h, (decW (fun l => up (dirArg Q j s m h l)) (j + 1)).1 ≤
        up (decUp (dirArg Q j s m h) (j + 1)).1 := fun m h => (decW_le_decUp fun i _ => le_rfl).1
    rw [dirBlockUp]
    simp only [Fintype.sum_bool, up_add, up_mul]
    exact add_le_add (mul_le_mul_right (up_pow _ _) _)
      (add_le_add (add_le_add (h2 _ _) (h2 _ _)) (add_le_add (h2 _ _) (h2 _ _)))

theorem RepOk.sub {j : ℕ} {P : RepPrep (j + 1)} {S : RepPrep j} {p s : RepStr} (hP : RepOk Q P p)
    (h : RepOk Q S s) : RepOk Q ⟨dirSub 3 2 P.1 P.2 S.1 S.2, dirSubOut⟩ (dirSubUp Q j p s) := by
  obtain ⟨hgP, aP, nP, cP, eP, hP, hnP⟩ := hP
  obtain ⟨hg, acc, n, cb, e, hB, hn⟩ := h
  refine ⟨one_le_cst hg, _, _, _, _, isRepBell_dirSub 3 2 hP hB, ?_⟩
  have h1 := repGood_dirSub (M := 3) (u := 2) (ρ' := up (dirSubUp Q j p s).2.2)
    (x' := fun m l => up ((dirSubUp Q j p s).1 m l)) (y := fun m l => up (dirSubArg Q p s m l))
    hnP hn hgP hg (one_le_geoUp p.2.2) (sum_pow_le_geoUp p.2.2) (one_le_geoUp s.2.2)
    (sum_pow_le_geoUp s.2.2) (fun m l _ => ?_) (fun m l hl => ?_) (fun m => ?_) (fun m => ?_) ?_
  · rw [circK_dirSub]
    exact h1.mono (fun _ _ _ => le_rfl) (up_mul_up _ _) (up_mul_up _ _) le_rfl le_rfl
  · rw [dirSubArg, up_add, up_add]
    exact add_le_add (add_le_add (up_mul_up _ _) (up_mul_up _ _)) (leafStr_le (dirSubQ_le p s m) l)
  · rw [dirSubUp]
    simp only [hl, ite_true]
    exact up_mul_up _ _
  · rw [dirSubUp]
    simp only [lt_irrefl, ite_false, ite_true, up_add]
    exact add_le_add (up_mul_up _ _) (decW_le_decUp fun i _ => le_rfl).2.2
  · rw [dirSubUp]
    simp only [Nat.not_succ_lt_self, Nat.succ_ne_self, ite_false]
    exact up_mul_up _ _
  · rw [dirSubUp, Fintype.sum_bool, up_add, up_add, up_add, up_mul, up_mul, up_mul]
    refine add_le_add (add_le_add (up_pow _ _) (mul_le_mul_right (up_pow _ _) _))
      (add_le_add ?_ ?_)
    · exact mul_le_mul_right (decW_le_decUp fun i _ => le_rfl).1 _
    · exact mul_le_mul_right (decW_le_decUp fun i _ => le_rfl).1 _

theorem repOk_base : RepOk Q (j := 0) ⟨basePair 3 2 1, baseOut⟩ (baseUp Q) := by
  refine ⟨up_unit.ge, _, _, _, _, isRepBell_basePair 3 2 1, ?_⟩
  have h1 : ∀ m, baseW 3 2 (rateE Q) m ≤ up (Nat.choose 5 m * powUp (16 * Q false) m) := fun m => by
    rw [baseW, rateE, ← up_mul, up_mul (Nat.choose 5 m)]
    exact mul_le_mul' le_rfl (up_pow _ m)
  have h2 : baseM 3 2 (rateE Q) = up (70 * Q true) := (up_mul _ _).symm
  rw [circK_basePair]
  refine (repGood_basePair (rateE Q) (by norm_num)).mono (fun m l _ => ?_) ?_ up_unit.ge ?_ ?_
  · cases m
    · change _ ≤ up (70 * Q true + 5 * powUp (16 * Q false) 4)
      rw [up_add, ← h2]
      exact add_le_add le_rfl (h1 4)
    · exact zero_le
  · exact (up_mul 35 _).ge
  · exact (up_mul 6 _).ge
  · change _ ≤ up (70 * Q true + 10 * powUp (16 * Q false) 2)
    rw [up_add, ← h2]
    exact add_le_add le_rfl (h1 2)

/-- **The Bell pairs of every level**: the circuits prepare Bell pairs, and under noise of the
rates `Q` their errors have the strengths of the recursion. -/
theorem repOk_dirPair : ∀ n, RepOk Q (dirPair n) (dirStr Q n)
  | 0 => repOk_base.block
  | n + 1 => (repOk_dirPair n).block.sub (repOk_dirPair n)

end BiasedDirect

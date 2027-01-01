/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Inputs.TowerOutCoef
import FTQCLean.FT.Tower.CSS.Inputs.Encoded
import FTQCLean.FT.Tower.CSS.Inputs.AdaptiveFault

/-!
# CSS circuits with inputs chosen on earlier records: the Born rule is normalized

A CSS circuit whose unprepared qubits are filled, slot by slot, with states that are chosen
classically on the records of the circuit itself (Gottesman `arXiv:1310.2984v3`, Section 6,
l.441: the state supplied for a correction depends on the result of an earlier logical Bell
measurement) defines a record distribution only if the choice is causal: the state of a slot may
depend only on records written before any location acts on the slot. Under that condition the
Born probabilities of the records, each computed with the input chosen on that record, sum to
the product of the traces of the slot states.

## The argument

On the input `σ ⊗ |0…0⟩⟨0…0|` the record distribution is the combination, with the phase-point
coefficients of `σ`, of the record laws of the two-bit model from the points of `σ`
(`CSSInput.recDistI_outExt`). For a tensor product `σ = ⊗_j ρ_j` the coefficients are products
over the slots (`CSSInput.ppCoef_sigmaTensor`). Without faults and tape, the two-bit run from a
point carried by qubits that no location of rank below `n` touches writes no record of rank
below `n` (`CSSInput.grec_eq_false_of_untouched`); by linearity of the run, the records of rank
below `t j` do not see the points of the slots `k` with `t j ≤ t k`. For each tape the sum over
the points is then the sum of a product of normalized kernels along an order of the slots, which
is the product of the normalizations (`CSSInput.sum_prod_eq_prod_of_causal`).

The same holds when the Pauli faults and the bases are also chosen causally on the record
(`CSSInput.CausalF`, Gottesman's adversary of Section 2, l.95–125). The record of a run is then
the fixed point `CSSInput.grs` of the adversary's choices, and its records of rank below `n` still
do not see the points of the slots untouched below rank `n` (`CSSInput.grs_eq_of_untouched`, by
induction on the rank).

## Main statements

* `CSSInput.sum_prod_eq_prod_of_causal`: the chain rule for kernels ordered by a rank.
* `CSSInput.grecord_eq_of_untouched`: the records of rank below `n` do not see the initial point
  on qubits untouched below rank `n`.
* `CSSInput.grs_eq_of_untouched`: the same for the record consistent with a causal adversary.
* `CSSInput.sum_recDistI_outExt_adaptive_causalFault`: the record distribution with inputs,
  bases and Pauli faults chosen causally on the record sums to the product of the traces.
* `CSSInput.sum_recDistI_outExt_adaptive`: its case of fixed bases and faults.
-/

open Matrix Finset CSSTower

namespace CSSInput

/-! ### The chain rule for kernels ordered by a rank -/

section Chain

variable {J : Type} [Fintype J] [DecidableEq J] {P : J → Type} [∀ j, Fintype (P j)]

/-- **Averaging over one coordinate**: summing `H` over all points with the coordinate `j`
replaced by every value counts every point `|P j|` times. -/
theorem sum_sum_update_pi (j : J) (H : (∀ k, P k) → ℂ) :
    ∑ p, ∑ y, H (Function.update p j y) = (Fintype.card (P j) : ℂ) * ∑ p, H p := by
  let σ : (∀ k, P k) × P j ≃ (∀ k, P k) × P j :=
    ⟨fun x => (Function.update x.1 j x.2, x.1 j), fun x => (Function.update x.1 j x.2, x.1 j),
      fun x => by simp, fun x => by simp⟩
  rw [← Fintype.sum_prod_type']
  refine (Equiv.sum_comp σ fun x => H x.1).trans ?_
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.mul_sum]

/-- **The chain rule for kernels ordered by a rank**: if the factor `g j` depends only on the
coordinates of rank below `t j` and on the coordinate `j`, and sums to `c j` over the coordinate
`j` whatever the others, then the sum over all points of the product of the factors is the
product of the `c j`. -/
theorem sum_prod_eq_prod_of_causal [∀ j, Nonempty (P j)] (t : J → ℕ) (g : J → (∀ j, P j) → ℂ)
    (c : J → ℂ) (hg : ∀ j p p', (∀ k, t k < t j ∨ k = j → p k = p' k) → g j p = g j p')
    (hsum : ∀ j p, ∑ y, g j (Function.update p j y) = c j) :
    ∑ p, ∏ j, g j p = ∏ j, c j := by
  have key : ∀ S : Finset J,
      ∑ p, ∏ j ∈ S, g j p = (∏ j ∈ S, c j) * ∏ j ∈ Sᶜ, (Fintype.card (P j) : ℂ) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp [Fintype.card_pi]
      obtain ⟨j, hj, hmax⟩ := S.exists_max_image t hne
      have ih' := ih (S.erase j) (Finset.erase_ssubset hj)
      have hF : ∀ p y, ∏ k ∈ S.erase j, g k (Function.update p j y) = ∏ k ∈ S.erase j, g k p :=
        fun p y => Finset.prod_congr rfl fun k hk => by
          obtain ⟨hkj, hkS⟩ := Finset.mem_erase.1 hk
          refine hg k _ _ fun m hm => Function.update_of_ne ?_ _ _
          rintro rfl
          rcases hm with hm | rfl
          · exact absurd (hmax k hkS) (not_le.2 hm)
          · exact hkj rfl
      have hcard : (Fintype.card (P j) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hc : (S.erase j)ᶜ = insert j Sᶜ := by
        ext k
        by_cases hk : k = j <;> simp [hk]
      refine mul_left_cancel₀ hcard ?_
      have e := sum_sum_update_pi j fun p => ∏ k ∈ S, g k p
      simp only [← Finset.mul_prod_erase S _ hj, hF] at e
      simp only [← Finset.sum_mul, hsum] at e
      have hS : ∀ p, ∏ k ∈ S, g k p = g j p * ∏ k ∈ S.erase j, g k p := fun p =>
        (Finset.mul_prod_erase S _ hj).symm
      simp only [hS]
      rw [← e, ← Finset.mul_sum, ih', hc, Finset.prod_insert (by simp [hj]),
        ← Finset.mul_prod_erase S c hj]
      ring
  simpa using key Finset.univ

end Chain

/-! ### Records below a rank do not see untouched qubits -/

section Local

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- Without fault and tape, a location acting off `S` keeps a state that vanishes off `S`, and
keeps every record that vanishes. -/
theorem step_untouched (b : Bool) (l : L) (op : Op Q) {S : Set Q} (hS : ∀ q ∈ op.supp, q ∉ S)
    (s : PSt Q L) (hv : ∀ q ∉ S, s.v q = false) :
    (∀ q ∉ S, (step b l op 0 0 s).v q = false) ∧
      ∀ l', s.r l' = false → (step b l op 0 0 s).r l' = false := by
  cases op with
  | prep q =>
    refine ⟨fun q' hq' => ?_, fun l' h => by cases b <;> exact h⟩
    cases b <;> simp only [step, Function.update_apply] <;> split_ifs <;>
      simp_all <;> rfl
  | cnot a c hac =>
    have ha := hv a (hS a (by simp [Op.supp]))
    have hc := hv c (hS c (by simp [Op.supp]))
    refine ⟨fun q' hq' => ?_, fun l' h => by cases b <;> exact h⟩
    cases b <;> simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_apply] <;>
      split_ifs <;> simp_all
  | meas q =>
    have hq := hv q (hS q (by simp [Op.supp]))
    refine ⟨fun q' hq' => ?_, fun l' h => ?_⟩
    · cases b <;> simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_apply] <;>
        split_ifs <;> simp_all
    · cases b <;> simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_apply] <;>
        (try split_ifs) <;> simp_all
  | wait q =>
    have hq := hv q (hS q (by simp [Op.supp]))
    refine ⟨fun q' hq' => ?_, fun l' h => h⟩
    simp only [step, Function.update_apply]
    split_ifs <;> simp_all

/-- A run does not change the record of a label outside the program. -/
theorem run_r_of_forall_ne (β : L → Bool) (F : L → PF) (ω : L → Bool) {l : L} :
    ∀ {P : List (L × Op Q)}, (∀ x ∈ P, x.1 ≠ l) → ∀ s : PSt Q L, (run β P F ω s).r l = s.r l
  | [], _, _ => rfl
  | x :: P, h, s => by
    rw [run_cons, run_r_of_forall_ne β F ω (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    obtain ⟨l', op⟩ := x
    have hl : l ≠ l' := (h _ List.mem_cons_self).symm
    cases op <;> cases β l' <;> simp [step, Function.update_of_ne hl]

/-- **A run sorted by rank writes no record of rank below `n` from untouched qubits**: without
faults and tape, if no location of rank below `n` acts on `S`, a run from a state vanishing off
`S`, with no record of rank below `n`, writes no record of rank below `n`. -/
theorem run_r_eq_false_of_untouched (β : L → Bool) (rk : L → ℕ) (n : ℕ) {S : Set Q} :
    ∀ {P : List (L × Op Q)}, P.Pairwise (fun x y => rk x.1 ≤ rk y.1) →
      (∀ x ∈ P, rk x.1 < n → ∀ q ∈ x.2.supp, q ∉ S) → ∀ s : PSt Q L,
      (∀ q ∉ S, s.v q = false) → (∀ l, rk l < n → s.r l = false) →
      ∀ l, rk l < n → (run β P 0 0 s).r l = false
  | [], _, _, _, _, hr, l, hl => hr l hl
  | x :: P, hsort, hS, s, hv, hr, l, hl => by
    rw [List.pairwise_cons] at hsort
    rw [run_cons]
    by_cases hx : rk x.1 < n
    · obtain ⟨hv', hr'⟩ := step_untouched (β x.1) x.1 x.2 (hS x List.mem_cons_self hx) s hv
      exact run_r_eq_false_of_untouched β rk n hsort.2
        (fun y hy => hS y (List.mem_cons_of_mem _ hy)) _ hv' (fun l' hl' => hr' l' (hr l' hl'))
        l hl
    · have hne : ∀ y ∈ x :: P, y.1 ≠ l := by
        intro y hy he
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hx (he ▸ hl)
        · have := hsort.1 y hy
          rw [he] at this
          omega
      have h := run_r_of_forall_ne β 0 0 hne s
      rw [run_cons] at h
      rw [h]
      exact hr l hl

/-- **The two-bit run without faults and tape writes no record of rank below `n` from untouched
qubits**: the program sorted by rank, no location of rank below `n` acting on `S`, and the
initial point vanishing off `S`. -/
theorem grec_eq_false_of_untouched (β : L → Bool) (rk : L → ℕ) (n : ℕ) {S : Set Q}
    {P : List (L × Op Q)} (hsort : P.Pairwise (fun x y => rk x.1 ≤ rk y.1))
    (hS : ∀ x ∈ P, rk x.1 < n → ∀ q ∈ x.2.supp, q ∉ S) {a b : Q → Bool}
    (ha : ∀ q ∉ S, a q = false) (hb : ∀ q ∉ S, b q = false) {l : L} (hl : rk l < n) :
    grec β 0 P 0 a b l = false := by
  unfold grec grun
  split_ifs
  · exact run_r_eq_false_of_untouched (fun l => !β l) rk n hsort hS ⟨b, 0⟩ hb
      (fun _ _ => rfl) l hl
  · exact run_r_eq_false_of_untouched β rk n hsort hS ⟨a, 0⟩ ha (fun _ _ => rfl) l hl

/-- **The records below a rank do not see untouched qubits**: if the program of `C` is sorted by
the rank `rk` and no location of rank below `n` acts on `S`, the records of rank below `n` of
the two-bit run do not depend on the initial point on `S`. -/
theorem grecord_eq_of_untouched {Out : Type} (C : Circuit Out) (rk : C.L → ℕ)
    (hsort : C.prog.Pairwise fun x y => rk x.1 ≤ rk y.1) (n : ℕ) {S : Set C.Q}
    (hS : ∀ x ∈ C.prog, rk x.1 < n → ∀ q ∈ x.2.supp, q ∉ S) {x z x' z' : C.Q → Bool}
    (hx : ∀ q ∉ S, x q = x' q) (hz : ∀ q ∉ S, z q = z' q) (F : C.L → Fault) (ω : C.L → Bool)
    {l : C.L} (hl : rk l < n) : grecord C x z F ω l = grecord C x' z' F ω l := by
  have ex : x = x' + (x + x') := by
    funext q; simp only [Pi.add_apply]; cases x q <;> cases x' q <;> rfl
  have ez : z = z' + (z + z') := by
    funext q; simp only [Pi.add_apply]; cases z q <;> cases z' q <;> rfl
  rw [ex, ez, grecord_add, Pi.add_apply, grecord, grecord,
    grec_eq_false_of_untouched C.basis rk n hsort hS (a := x + x') (b := z + z')
      (fun q hq => by rw [Pi.add_apply, hx q hq]; cases x' q <;> rfl)
      (fun q hq => by rw [Pi.add_apply, hz q hq]; cases z' q <;> rfl) hl]
  cases grec C.basis F C.prog ω x' z' l <;> rfl

/-- **The records below a rank do not see untouched qubits, under a causal adversary**: if no
location of rank below `n` acts on `S`, the records of rank below `n` of the record consistent
with a causal adversary (`CSSInput.grs`) do not depend on the initial point on `S`. -/
theorem grs_eq_of_untouched {Out : Type} {C : Circuit Out} {bas : (C.L → Bool) → C.L → Bool}
    {F : (C.L → Bool) → C.L → Fault} {rk : C.L → ℕ} (hc : CausalF C bas F rk) (n : ℕ)
    {S : Set C.Q} (hS : ∀ x ∈ C.prog, rk x.1 < n → ∀ q ∈ x.2.supp, q ∉ S)
    {x z x' z' : C.Q → Bool} (hx : ∀ q ∉ S, x q = x' q) (hz : ∀ q ∉ S, z q = z' q)
    (ω : C.L → Bool) {l : C.L} (hl : rk l < n) :
    grs bas F x z ω l = grs bas F x' z' ω l := by
  set r := grs bas F x z ω
  set r' := grs bas F x' z' ω
  have e : grec (bas r) (F r) C.prog ω x z = r := (grec_eq_iff_grs hc x z ω r).2 rfl
  have e' : grec (bas r') (F r') C.prog ω x' z' = r' := (grec_eq_iff_grs hc x' z' ω r').2 rfl
  suffices H : ∀ m l, rk l < m → rk l < n → r l = r' l from H _ l (Nat.lt_succ_self _) hl
  intro m
  induction m with
  | zero => intro l h; omega
  | succ m ih =>
    intro l hlm hln
    have IH : ∀ j, rk j < rk l → r j = r' j := fun j hj => ih j (by omega) (by omega)
    calc r l = grec (bas r) (F r) C.prog ω x z l := (congrFun e l).symm
      _ = grec (bas r') (F r') C.prog ω x z l :=
        grec_congr_causal rk hc.sorted ω x z l (hc.bas r r' l IH) fun y _ hle =>
          ⟨hc.bas r r' y.1 fun i hi => IH i (by omega),
            hc.fault r r' y.1 fun i hi => IH i (by omega)⟩
      _ = grec (bas r') (F r') C.prog ω x' z' l :=
        grecord_eq_of_untouched (rebase C (bas r')) rk hc.sorted n hS hx hz (F r') ω hln
      _ = r' l := congrFun e' l

end Local

/-! ### Inputs chosen on the record -/

section Adaptive

/-- The expectation of a weight under the law of a function of a uniform tape. -/
theorem sum_mul_lawOf {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (g : (α → Bool) → β) (h : β → ℂ) :
    ∑ r, h r * (lawOf g r : ℂ) = ((2 : ℂ) ^ Fintype.card α)⁻¹ * ∑ ω, h (g ω) := by
  have hl : ∀ r, (lawOf g r : ℂ) =
      ((2 : ℂ) ^ Fintype.card α)⁻¹ * ∑ ω, if g ω = r then (1 : ℂ) else 0 := by
    intro r
    rw [lawOf_eq_sum_div, Complex.ofReal_div, Complex.ofReal_sum]
    simp only [apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_one, Complex.ofReal_zero]
    push_cast
    ring
  simp only [hl, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (g ω) (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  simp only [↓reduceIte]
  ring

variable {Out : Type} (C : Circuit Out)

variable {C} in
/-- **The Born rule with inputs and Pauli faults chosen causally on the record is normalized**
(Gottesman `arXiv:1310.2984v3`, Section 6, l.441: the state supplied for a correction depends on
the result of an earlier logical Bell measurement; Section 2, l.95–125: the adversary of the
local stochastic fault model). Let the bases `bas r` and the Pauli faults `F r` be chosen
causally on the record along the rank `rk` (`CSSInput.CausalF`), let the qubits outside the slots
`out ⟨j, ·⟩` be prepared before use, and let the state `ρ r j` of the slot `j` have trace `c j`
and depend on the record `r` only through the labels of rank below `t j`, where no location of
rank below `t j` acts on the slot `j`. Then the Born probabilities of the records on the inputs
`⊗_j ρ r j ⊗ |0…0⟩⟨0…0|`, each computed with the bases, the faults and the input chosen on that
record, sum to `Re ∏_j c j`. -/
theorem sum_recDistI_outExt_adaptive_causalFault {bas : (C.L → Bool) → C.L → Bool}
    {F : (C.L → Bool) → C.L → Fault} {rk : C.L → ℕ} (hc : CausalF C bas F rk) {J : Type}
    [Fintype J] {A : J → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    (out : (Σ j, A j) ↪ C.Q) (hP : PrepFirst (Set.range out) C.prog)
    (ρ : (C.L → Bool) → ∀ j, Matrix (A j → F2) (A j → F2) ℂ) (c : J → ℂ)
    (htr : ∀ r j, trace (ρ r j) = c j) (t : J → ℕ)
    (hρ : ∀ r r' j, (∀ l, rk l < t j → r l = r' l) → ρ r j = ρ r' j)
    (ht : ∀ j a, ∀ x ∈ C.prog, out ⟨j, a⟩ ∈ x.2.supp → t j ≤ rk x.1) :
    ∑ r, recDistI (rebase C (bas r)) (outExt out (sigmaTensor (ρ r))) (F r) r =
      (∏ j, c j).re := by
  classical
  -- the points of the slots, slot by slot
  let e : (∀ j, (A j → Bool) × (A j → Bool)) ≃ ((Σ j, A j) → Bool) × ((Σ j, A j) → Bool) :=
    ⟨fun p => (fun v => (p v.1).1 v.2, fun v => (p v.1).2 v.2),
      fun x => fun j => (fun q => x.1 ⟨j, q⟩, fun q => x.2 ⟨j, q⟩), fun _ => rfl, fun _ => rfl⟩
  -- the record consistent with the adversary from the points `p`, with the tape `ω`
  let R : (C.L → Bool) → (∀ j, (A j → Bool) × (A j → Bool)) → C.L → Bool := fun ω p =>
    grs bas F (Function.extend out (e p).1 0) (Function.extend out (e p).2 0) ω
  -- the records below `n` see only the slots of rank below `n`
  have hR : ∀ ω n p p', (∀ k, t k < n → p k = p' k) → ∀ l, rk l < n → R ω p l = R ω p' l := by
    intro ω n p p' h l hl
    refine grs_eq_of_untouched hc n (S := {q | ∃ v, out v = q ∧ n ≤ t v.1}) ?_ ?_ ?_ ω hl
    · rintro x hx hxn q hq ⟨v, rfl, hv⟩
      have := ht v.1 v.2 x hx hq
      omega
    · intro q hq
      by_cases hr : q ∈ Set.range out
      · obtain ⟨v, rfl⟩ := hr
        have hv : t v.1 < n := not_le.1 fun h' => hq ⟨v, rfl, h'⟩
        simp only [out.injective.extend_apply, e, Equiv.coe_fn_mk, h v.1 hv]
      · rw [Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hr ⟨v, hv⟩,
          Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hr ⟨v, hv⟩]
    · intro q hq
      by_cases hr : q ∈ Set.range out
      · obtain ⟨v, rfl⟩ := hr
        have hv : t v.1 < n := not_le.1 fun h' => hq ⟨v, rfl, h'⟩
        simp only [out.injective.extend_apply, e, Equiv.coe_fn_mk, h v.1 hv]
      · rw [Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hr ⟨v, hv⟩,
          Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hr ⟨v, hv⟩]
  -- for each tape, the chain rule over the slots
  have hω : ∀ ω, ∑ a, ∑ b, ppCoef (sigmaTensor (ρ (grs bas F (Function.extend out a 0)
      (Function.extend out b 0) ω))) a b = ∏ j, c j := by
    intro ω
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    simp only [ppCoef_sigmaTensor]
    refine sum_prod_eq_prod_of_causal t
      (fun j p => ppCoef (ρ (R ω p) j) (p j).1 (p j).2) c ?_ ?_
    · intro j p p' h
      rw [hρ _ _ j (hR ω (t j) p p' fun k hk => h k (Or.inl hk)), h j (Or.inr rfl)]
    · intro j p
      simp only [Function.update_self]
      have hu : ∀ y, ρ (R ω (Function.update p j y)) j = ρ (R ω p) j := fun y =>
        hρ _ _ j (hR ω (t j) _ _ fun k hk => Function.update_of_ne (by rintro rfl; omega) _ _)
      simp only [hu]
      rw [Fintype.sum_prod_type, ← trace_eq_sum_ppCoef, htr]
  -- on the record `r`, the run with the choices made on `r` gives `r` exactly on the fixed point
  have hlaw : ∀ (r : C.L → Bool) (x z : C.Q → Bool),
      lawOf (fun ω => grecord (rebase C (bas r)) x z (F r) ω) r =
        lawOf (fun ω => grs bas F x z ω) r := fun r x z => by
    unfold lawOf
    exact congrArg (fun s : Finset (C.L → Bool) => (#s : ℝ) / 2 ^ Fintype.card C.L)
      (Finset.filter_congr fun ω _ => grec_eq_iff_grs hc x z ω r)
  simp only [fun r => recDistI_outExt (rebase C (bas r)) out hP (sigmaTensor (ρ r)) (F r) r,
    hlaw]
  rw [← Complex.re_sum]
  congr 1
  calc ∑ r, ∑ a, ∑ b, ppCoef (sigmaTensor (ρ r)) a b * (lawOf (fun ω => grs bas F
        (Function.extend out a 0) (Function.extend out b 0) ω) r : ℂ)
      = ∑ a, ∑ b, ∑ r, ppCoef (sigmaTensor (ρ r)) a b * (lawOf (fun ω => grs bas F
        (Function.extend out a 0) (Function.extend out b 0) ω) r : ℂ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ((2 : ℂ) ^ Fintype.card C.L)⁻¹ * ∑ ω, ppCoef (sigmaTensor (ρ (grs bas F
        (Function.extend out a 0) (Function.extend out b 0) ω))) a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          sum_mul_lawOf _ fun r => ppCoef (sigmaTensor (ρ r)) a b
    _ = ((2 : ℂ) ^ Fintype.card C.L)⁻¹ * ∑ ω, ∑ a, ∑ b, ppCoef (sigmaTensor (ρ (grs bas F
        (Function.extend out a 0) (Function.extend out b 0) ω))) a b := by
        simp only [← Finset.mul_sum]
        congr 1
        exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∏ j, c j := by
        simp only [hω, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          nsmul_eq_mul]
        push_cast
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

/-- **The Born rule with inputs chosen causally on the record is normalized** (Gottesman
`arXiv:1310.2984v3`, Section 6, l.441: the state supplied for a correction depends on the result
of an earlier logical Bell measurement). Let the program of `C` be sorted by the rank `rk`, let
the qubits outside the slots `out ⟨j, ·⟩` be prepared before use, and let the state `ρ r j` of
the slot `j` have trace `c j` and depend on the record `r` only through the labels of rank below
`t j`, where no location of rank below `t j` acts on the slot `j`. Then the Born probabilities of
the records on the inputs `⊗_j ρ r j ⊗ |0…0⟩⟨0…0|`, each computed with the input chosen on that
record, sum to `Re ∏_j c j`, for every Pauli fault pattern. This is the case of fixed bases and
faults of `CSSInput.sum_recDistI_outExt_adaptive_causalFault`. -/
theorem sum_recDistI_outExt_adaptive (rk : C.L → ℕ)
    (hsort : C.prog.Pairwise fun x y => rk x.1 ≤ rk y.1) {J : Type} [Fintype J]
    {A : J → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] (out : (Σ j, A j) ↪ C.Q)
    (hP : PrepFirst (Set.range out) C.prog)
    (ρ : (C.L → Bool) → ∀ j, Matrix (A j → F2) (A j → F2) ℂ) (c : J → ℂ)
    (htr : ∀ r j, trace (ρ r j) = c j) (t : J → ℕ)
    (hρ : ∀ r r' j, (∀ l, rk l < t j → r l = r' l) → ρ r j = ρ r' j)
    (ht : ∀ j a, ∀ x ∈ C.prog, out ⟨j, a⟩ ∈ x.2.supp → t j ≤ rk x.1) (F : C.L → Fault) :
    ∑ r, recDistI C (outExt out (sigmaTensor (ρ r))) F r = (∏ j, c j).re :=
  sum_recDistI_outExt_adaptive_causalFault (C := C) (bas := fun _ => C.basis) (F := fun _ => F)
    ⟨⟨hsort, fun _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩ out hP ρ c htr t hρ ht

end Adaptive

end CSSInput

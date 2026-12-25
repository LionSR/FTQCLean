/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckFlagged

/-!
# The `Z`-flagged `d = 3` check with coherent faults: wrong magic is `O(q³)`

`out S`: the accepted data output of the circuit of `CheckFlagged` with the fault terms
`S ⊆ faults` (912 terms) inserted. The frame of a set of faults is the sum of the frames of its
faults (`symp_fin`, `syn_eq`), so the certificates of `FlaggedCertificate` give: no fault, one
fault or two faults leave no component orthogonal to the magic state (`out_le_two`). The
`q³` bound `flagged_bound` follows.
-/

open Matrix hiding vec
open Finset Pauli Cultivation ColorCode2D CheckCircuit FlaggedCertificate CheckFine CheckFlagged

namespace CheckFlaggedBound

/-- The number of fault terms. -/
abbrev N : ℕ := 912

/-- The fault term `k`, as masks. -/
def raw (k : Fin N) : (Bool × ℕ) × ℕ × ℕ := faults[k.val]'(by rw [faults_length]; exact k.isLt)

/-- The fault term `k`: its position and its Pauli. -/
def fault (k : Fin N) : (Bool × ℕ) × Pauli (Fin 15) := ((raw k).1, ofMasks (raw k).2.1 (raw k).2.2)

theorem pos_lt (k : Fin N) : (fault k).1.2 < 17 := by
  have : ∀ f ∈ faults, f.1.2 < 17 := by decide +kernel
  exact this _ (List.getElem_mem _)

/-- The faults of `S` at the position `(b, n)`, multiplied. -/
def insP (S : Finset (Fin N)) (b : Bool) (n : ℕ) : Pauli (Fin 15) :=
  ((List.finRange N).map fun k => if k ∈ S ∧ (fault k).1 = (b, n) then (fault k).2 else 1).prod

/-- **The check circuit with the faults `S`.** -/
noncomputable def full (S : Finset (Fin N)) : CheckFlagged.Op :=
  CheckFlagged.run gB (fun n => toMatrix (insP S false n)) * p6 1 *
    CheckFlagged.run gA (fun n => toMatrix (insP S true n))

/-- **The accepted data output**, normalized by the partner postselection. -/
noncomputable def out (S : Finset (Fin N)) : (Fin 7 → F2) → ℂ :=
  (1 / 64 : ℂ) • (tN *ᵥ readout (full S *ᵥ lift (tNᴴ *ᵥ mag)))

/-! ### Frames are linear -/

theorem apply_mul (C : CliffordCircuit (Fin 15)) (P Q : Pauli (Fin 15)) :
    C.apply (P * Q) = C.apply P * C.apply Q := by
  simp only [← CliffordCircuit.toPauliAut_apply, map_mul]

theorem symp_apply_prod (C : CliffordCircuit (Fin 15)) (l : List (Pauli (Fin 15))) :
    (C.apply l.prod).toSymp = (l.map fun P => (C.apply P).toSymp).sum := by
  induction l with
  | nil => simp [← CliffordCircuit.toPauliAut_apply]
  | cons P l ih => simp [apply_mul, ih]

theorem symp_frun (L : CliffordCircuit (Fin 15)) (e : ℕ → Pauli (Fin 15)) :
    (frun L e).toSymp =
      ∑ n ∈ range (L.length + 1), (CliffordCircuit.apply (L.drop n) (e n)).toSymp := by
  induction L generalizing e with
  | nil => simp [frun, CliffordCircuit.apply]
  | cons g L ih =>
    rw [frun, GenPauli.toSymp_mul, ih, List.length_cons, sum_range_succ' _ (L.length + 1)]; rfl

theorem symp_ins (C : CliffordCircuit (Fin 15)) (S : Finset (Fin N)) (b : Bool) (n : ℕ) :
    (C.apply (insP S b n)).toSymp =
      ∑ k, if k ∈ S ∧ (fault k).1 = (b, n) then (C.apply (fault k).2).toSymp else 0 := by
  rw [insP, symp_apply_prod, List.map_map, Fin.sum_univ_def]
  exact congrArg List.sum (List.map_congr_left fun k _ => by
    by_cases h : k ∈ S ∧ (fault k).1 = (b, n) <;> simp [h, ← CliffordCircuit.toPauliAut_apply])

theorem sum_pos (k : Fin N) (S : Finset (Fin N)) (b : Bool) (g : ℕ → Symp (Fin 15) F2) :
    ∑ n ∈ range 17, (if k ∈ S ∧ (fault k).1 = (b, n) then g n else 0) =
      if k ∈ S ∧ (fault k).1.1 = b then g (fault k).1.2 else 0 := by
  split_ifs with hk
  · rw [sum_eq_single (fault k).1.2]
    · simp [hk.1, ← hk.2]
    · intro n _ hn; simp only [ite_eq_right_iff]; intro h; exact absurd (by rw [h.2]) hn
    · intro h; exact absurd (mem_range.2 (pos_lt k)) h
  · exact sum_eq_zero fun n _ => by
      simp only [ite_eq_right_iff]; intro h; exact absurd ⟨h.1, by rw [h.2]⟩ hk

/-- The frame of the faults of `S` in the half `b`. -/
theorem symp_half (L : CliffordCircuit (Fin 15)) (hL : L.length = 16) (S : Finset (Fin N))
    (b : Bool) : (frun L (insP S b)).toSymp =
      ∑ k, if k ∈ S ∧ (fault k).1.1 = b then
        (CliffordCircuit.apply (L.drop (fault k).1.2) (fault k).2).toSymp else 0 := by
  rw [symp_frun, hL]
  simp only [symp_ins]
  rw [sum_comm]
  exact sum_congr rfl fun k _ =>
    sum_pos k S b fun n => (CliffordCircuit.apply (L.drop n) (fault k).2).toSymp

theorem gA_length : gA.length = 16 := rfl
theorem gB_length : gB.length = 16 := rfl

/-- The root absorbed, on symplectic vectors. -/
def clrH : Symp (Fin 15) F2 →+ Symp (Fin 15) F2 where
  toFun v j := if j = Sum.inl 6 ∨ j = Sum.inr 6 then 0 else v j
  map_zero' := by funext j; simp
  map_add' u v := by funext j; simp only [Pi.add_apply]; split_ifs <;> simp

theorem symp_clr (P : Pauli (Fin 15)) : (clr P).toSymp = clrH P.toSymp := by
  funext j; rcases j with i | i <;> by_cases hi : i = 6 <;>
    simp [clr, clrH, GenPauli.toSymp, Symp.mk, hi]

/-- The final frame of the faults `S`. -/
def fin (S : Finset (Fin N)) : Pauli (Fin 15) :=
  frun gB (insP S false) * gB.apply (clr (frun gA (insP S true)))

theorem symp_gB (P : Pauli (Fin 15)) :
    (gB.apply P).toSymp = (CliffordCircuit.toPauliAut gB).symplecticMatrix *ᵥ P.toSymp := by
  rw [← CliffordCircuit.toPauliAut_apply, PauliAut.toSymp_apply]

/-- **The final frame is the sum of the frames of the faults.** -/
theorem symp_fin (S : Finset (Fin N)) :
    (fin S).toSymp = ∑ k, if k ∈ S then (frame (fault k).1 (fault k).2).2.toSymp else 0 := by
  rw [fin, GenPauli.toSymp_mul, symp_gB, symp_clr, symp_half gA gA_length, symp_half gB gB_length,
    map_sum, mulVec_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases hk : (fault k).1 with ⟨b, i⟩
  cases b <;> by_cases hS : k ∈ S <;> simp [hS, frame, symp_gB, symp_clr]

/-- **The root syndrome is the sum of the syndromes of the faults.** -/
theorem syn_eq (S : Finset (Fin N)) :
    (frun gA (insP S true)).z 6 = ∑ k, if k ∈ S then (frame (fault k).1 (fault k).2).1 else 0 := by
  have h := congrFun (symp_half gA gA_length S true) (Sum.inr 6)
  simp only [Finset.sum_apply] at h
  rw [show (frun gA (insP S true)).z 6 = (frun gA (insP S true)).toSymp (Sum.inr 6) from rfl, h]
  refine sum_congr rfl fun k _ => ?_
  rcases hk : (fault k).1 with ⟨b, i⟩
  cases b <;> by_cases hS : k ∈ S <;> simp [hS, frame, GenPauli.toSymp, Symp.mk]

/-! ### At most two faults -/

theorem fm_eq (k : Fin N) : fm k = frameM (raw k).1 (raw k).2 := by
  rw [fm, List.getD_eq_getElem?_getD, frs, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [faults_length]; exact k.isLt)]; rfl

theorem frame_fault (k : Fin N) : (frame (fault k).1 (fault k).2).1 = (if (fm k).1 then 1 else 0) ∧
    (frame (fault k).1 (fault k).2).2.toSymp = Symp.mk (vec (fm k).2.1) (vec (fm k).2.2) := by
  obtain ⟨h1, h2, h3⟩ := frame_eq (raw k) (List.getElem_mem _)
  rw [fm_eq]
  exact ⟨h1, by rw [GenPauli.toSymp]; exact congrArg₂ _ h2 h3⟩

theorem out_zero_of {S : Finset (Fin N)} {r : Bool} {x z : ℕ} (ha : accept r x z = true)
    (hr : (frun gA (insP S true)).z 6 = if r then 1 else 0)
    (hs : (fin S).toSymp = Symp.mk (vec x) (vec z)) {φ : (Fin 7 → F2) → ℂ}
    (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) : star φ ⬝ᵥ out S = 0 := by
  rw [out, full, full_lift, dotProduct_smul]
  split_ifs with h
  · rw [show readout (0 : V) = 0 from funext fun x => by simp [readout]]; simp
  · have hr' : r = false := by cases r <;> simp_all
    rw [wrong_eq_zero_accept ha (congrArg Symp.x hs) (congrArg Symp.z hs) hr' hφ hφm, smul_zero]

/-- **No fault, one fault or two faults leave no wrong magic component.** -/
theorem out_le_two {S : Finset (Fin N)} (hS : S.card ≤ 2) {φ : (Fin 7 → F2) → ℂ}
    (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) : star φ ⬝ᵥ out S = 0 := by
  have hsum : ∀ f : Fin N → Symp (Fin 15) F2, (∑ k, if k ∈ S then f k else 0) = ∑ k ∈ S, f k :=
    fun f => by rw [sum_ite_mem, univ_inter]
  have hsum' : ∀ f : Fin N → F2, (∑ k, if k ∈ S then f k else 0) = ∑ k ∈ S, f k :=
    fun f => by rw [sum_ite_mem, univ_inter]
  rcases Nat.lt_or_ge S.card 1 with h0 | h1
  · obtain rfl := card_eq_zero.1 (show S.card = 0 by omega)
    refine out_zero_of (r := false) (x := 0) (z := 0) (by decide) ?_ ?_ hφ hφm
    · rw [syn_eq]; simp
    · rw [symp_fin]; funext t; rcases t with t | t <;> simp [Symp.mk, vec]
  rcases Nat.lt_or_ge S.card 2 with h1' | h2
  · obtain ⟨k, rfl⟩ := card_eq_one.1 (show S.card = 1 by omega)
    obtain ⟨e1, e2⟩ := frame_fault k
    have hm : fm k ∈ frs := by
      rw [fm, List.getD_eq_getElem _ _ (by rw [frs_length]; exact k.isLt)]; exact List.getElem_mem _
    refine out_zero_of (singles_ok _ hm) ?_ ?_ hφ hφm
    · rw [syn_eq, hsum', sum_singleton, e1]
    · rw [symp_fin, hsum, sum_singleton, e2]
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 (show S.card = 2 by omega)
    obtain ⟨e1, e2⟩ := frame_fault i
    obtain ⟨e3, e4⟩ := frame_fault j
    refine out_zero_of (pair_ok i.isLt j.isLt (Fin.val_ne_of_ne hij)) ?_ ?_ hφ hφm
    · rw [syn_eq, hsum', sum_pair hij, e1, e3]
      cases (fm i).1 <;> cases (fm j).1 <;> rfl
    · rw [symp_fin, hsum, sum_pair hij, e2, e4, vec_xor, vec_xor]
      funext t; rcases t with t | t <;> rfl

/-! ### Norms -/

open CheckGSJBound (sq_unitary norm_dot_le)

theorem run_mem (L : CliffordCircuit (Fin 15)) (ins : ℕ → CheckFlagged.Op)
    (h : ∀ n, ins n ∈ unitaryGroup (Fin 15 → F2) ℂ) :
    CheckFlagged.run L ins ∈ unitaryGroup _ ℂ := by
  induction L generalizing ins with
  | nil => rw [CheckFlagged.run]; exact h 0
  | cons g L ih =>
    rw [CheckFlagged.run]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (ih (fun n => ins (n + 1)) fun n => h (n + 1))
      g.toMatrix_mem_unitaryGroup) (h 0)

theorem sq_full_le (S : Finset (Fin N)) (w : V) :
    CheckGSJBound.sq (full S *ᵥ w) ≤ CheckGSJBound.sq w := by
  have hp : p6 1 * p6 1 = p6 1 ∧ (p6 1)ᴴ = p6 1 := by
    have hx : (toMatrix x6)ᴴ = toMatrix x6 := by
      rw [conjTranspose_toMatrix, show x6⁻¹ = x6 from inv_eq_of_mul_eq_one_right
        (by ext i <;> simp [x6, CharTwo.add_self_eq_zero])]
    constructor
    · simp only [p6, one_smul, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, one_mul,
        mul_one, x6_mul_self]
      rw [show (1 : CheckFlagged.Op) + toMatrix x6 + (toMatrix x6 + 1) =
        (2 : ℂ) • (1 + toMatrix x6) by rw [two_smul]; abel, smul_smul]; norm_num
    · simp [p6, conjTranspose_smul, hx]
  have hB := run_mem gB _ fun n => toMatrix_mem_unitaryGroup (insP S false n)
  have hA := run_mem gA _ fun n => toMatrix_mem_unitaryGroup (insP S true n)
  rw [full, ← mulVec_mulVec, ← mulVec_mulVec, sq_unitary hB]
  exact (CheckRound.sum_norm_sq_mulVec_le hp.1 hp.2 _).trans (sq_unitary hA w).le

theorem sum15 (f : (Fin 15 → F2) → ℝ) : ∑ y, f y = ∑ x, ∑ p, ∑ g, f (join x p g) := by
  rw [← split.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => Fintype.sum_prod_type _

theorem sq_lift (w : (Fin 7 → F2) → ℂ) : CheckGSJBound.sq (lift w) = 64 * CheckGSJBound.sq w := by
  simp only [CheckGSJBound.sq, sum15, lift, (join_comp _ _ _).1, (join_comp _ _ _).2.2]
  norm_num [mul_sum]
  exact sum_congr rfl fun x _ => by
    rw [sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]; simp

theorem sq_readout_le (u : V) : CheckGSJBound.sq (readout u) ≤ 64 * CheckGSJBound.sq u := by
  rw [CheckGSJBound.sq, CheckGSJBound.sq, sum15, mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have h1 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun p => ‖u (join x p 0)‖)
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h1
  refine h1.trans ?_
  norm_num
  exact sum_le_sum fun p _ => single_le_sum (f := fun g => ‖u (join x p g)‖ ^ 2)
    (fun _ _ => by positivity) (mem_univ 0)

theorem sq_out_le (S : Finset (Fin N)) : CheckGSJBound.sq (out S) ≤ CheckGSJBound.sq mag := by
  have hT : tN ∈ unitaryGroup _ ℂ := (mem_unitaryGroup_iff').2 tN_unitary
  have hT' : tNᴴ ∈ unitaryGroup _ ℂ := (mem_unitaryGroup_iff').2 (by
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact CheckGSJBound.tN_mul_conjTranspose)
  have h1 := sq_readout_le (full S *ᵥ lift (tNᴴ *ᵥ mag))
  have h2 := sq_full_le S (lift (tNᴴ *ᵥ mag))
  rw [sq_lift, sq_unitary hT'] at h2
  have : CheckGSJBound.sq (out S) =
      (1 / 4096) * CheckGSJBound.sq (readout (full S *ᵥ lift (tNᴴ *ᵥ mag))) := by
    rw [out, ← sq_unitary hT (readout _), CheckGSJBound.sq, CheckGSJBound.sq, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp [Pi.smul_apply, mul_pow]; norm_num
  rw [this]; nlinarith

/-- The tail of the fault sets with at least three faults. -/
theorem tail_sum {q : ℝ} (hq0 : 0 ≤ q) (hq : 912 * q ≤ 1) :
    ∑ S : Finset (Fin N), (if 3 ≤ S.card then q ^ S.card else 0) ≤
      Real.exp 1 * (912 * q) ^ 3 := by
  have hs := Finset.sum_pow_mul_eq_add_pow (1 / 912 : ℝ) 1 (univ : Finset (Fin N))
  simp only [one_pow, mul_one, powerset_univ, card_univ, Fintype.card_fin] at hs
  have he : (1 / 912 + 1 : ℝ) ^ 912 ≤ Real.exp 1 := by
    calc (1 / 912 + 1 : ℝ) ^ 912 ≤ Real.exp (1 / 912) ^ 912 :=
          pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
      _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
  calc _ ≤ ∑ S : Finset (Fin N), (912 * q) ^ 3 * (1 / 912) ^ S.card :=
        sum_le_sum fun S _ => by
          split_ifs with h
          · rw [show q ^ S.card = (912 * q) ^ S.card * (1 / 912) ^ S.card by
              rw [← mul_pow, show 912 * q * (1 / 912) = q by ring]]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hq h)
              (by positivity)
          · positivity
    _ ≤ _ := by rw [← mul_sum, hs, mul_comm]; gcongr

/-- **The `Z`-flagged `d = 3` check with coherent faults: wrong magic is `O(q³)`.**

The circuit: the `Z`-flagged distance-3 double check of Chan, Strikis, Sun, Cai
(arXiv:2609.17706 v3, Section 6, Figure 8), one round, on the `[[7,1,3]]` code `tri7`, with
real `T` gates: `T†`/`T` layers on the data, the 16 CNOTs of the forward half, the root `6`
measured in `X` (postselected on `+`) and reset, the 16 CNOTs of the backward half, the six
partners measured in `X` (postselected on `+`), the two flags measured in `Z` (postselected on
`0`). Exact magic input `|m̄⟩`; partners start in `|+⟩`, flags in `|0⟩`.

The fault model: a coherent fault at each location, expanded in Paulis as `∑ S, c S • out S`
over the sets `S` of the 912 fault terms of `FlaggedCertificate.faults`, with
`‖c S‖ ≤ q ^ #S`. The terms: `X`, `Y`, `Z` on every live qubit after every CNOT layer and
before the first (flags excluded there), the nine two-qubit Paulis on the qubits of every
CNOT after its layer, and faults on the reset root. They include 6 locations on the flags
between the last CNOT layer and their measurement, which the paper's tick model does not have;
they only enlarge the constant. Faults on the `T` gates and on the measurements are covered only
as faults just after `T†` or just before `T` (and before a measurement), with other
coefficients.

For every code vector `φ` orthogonal to the magic state:
`|⟨φ, out⟩| ≤ e (912 q)³ ‖φ‖ ‖m̄‖`, normalized against `‖m̄‖`, not against the accepted norm.
The exponent 3 is the fault distance 3 that Chan et al. state for this circuit (Section 6.1);
that it is tight is shown numerically (random fault triples give a wrong component `‖m̄‖/2`,
`postselection-scripts/flagged_d3_check.py`), not here. -/
theorem flagged_bound (c : Finset (Fin N) → ℂ) {q : ℝ} (hc : ∀ S, ‖c S‖ ≤ q ^ S.card)
    (hq0 : 0 ≤ q) (hq : 912 * q ≤ 1) {φ : (Fin 7 → F2) → ℂ}
    (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    ‖star φ ⬝ᵥ ∑ S, c S • out S‖ ≤
      Real.exp 1 * (912 * q) ^ 3 * Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag) := by
  rw [dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun S _ => ?_).trans
    (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (tail_sum hq0 hq) (Real.sqrt_nonneg _)))
  rw [norm_mul]
  split_ifs with h
  · exact mul_le_mul (hc S) ((norm_dot_le _ _).trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (sq_out_le S) (sum_nonneg fun _ _ => by positivity))))
      (norm_nonneg _) (pow_nonneg hq0 _)
  · simp [out_le_two (by omega : S.card ≤ 2) hφ hφm]

end CheckFlaggedBound

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckCoherentPhys

/-!
# Arbitrary unitaries on the locations of the `Z`-flagged `d = 3` check

`coherent_unitary`: for the check of `CheckCoherentPhys` (Chan, Strikis, Sun, Cai,
arXiv:2609.17706 v3, Section 6, Figure 8), put an arbitrary unitary `U ℓ` on the qubits of each
location of `physLocs` (one per CNOT, one per idle live qubit, one per data qubit after the first
and before the last `T` layer, e.g. the over-rotation `e^{iεZ}`). If every Pauli coefficient
`tr (σ_v U ℓ) / 2^15`, `v ≠ 0`, has modulus at most `q`, and `954 q ≤ 1`, then for every code
vector `φ ⊥ m̄` the wrong component is at most `e (954 q)³ ‖φ‖ ‖m̄‖`. Here 954 counts all the
Pauli terms of all locations (the 14 extra locations carry `X`, `Y`, `Z`).

The proof writes `U ℓ` in the Pauli basis (`Pauli.eq_sum_trace_smul_toMatrix_herm`): coefficients
of Paulis not supported on the location vanish (`coef_zero`); the others are, up to a phase, the
fault terms of the location (`exists_fault`, the masks of `FlaggedCertificate.faults`); and
`CheckCoherent.coherent_bound` applies.

The noise is unitary and memoryless on the system only (no bath); mixtures of such unitaries
follow by convexity, which is not stated as a theorem. Limits: noise after each layer; one
round; exact magic input; uniform `T` layers (see `FlaggedCertificate`, "The `T` convention");
normalized against `‖m̄‖`.
-/

open Matrix hiding vec
open Finset Pauli Cultivation ColorCode2D CheckCircuit FlaggedCertificate CheckFlagged
  CheckFlaggedBound CheckCoherent CheckOverRotation CheckCoherentPhys

namespace CheckCoherentUnitary

-- The kernel checks below run one after another, to bound the memory.
set_option Elab.async false

/-- The qubits of a location, as a list, a mask and a set. -/
def qsL (ℓ : Fin Lp) : List ℕ := (physLocs.get ℓ).2.1
def maskL (ℓ : Fin Lp) : ℕ := (qsL ℓ).foldl (fun m q => m ||| (1 <<< q)) 0
def Sq (ℓ : Fin Lp) : Finset (Fin 15) := ((qsL ℓ).map (Fin.ofNat 15)).toFinset

/-- All fault terms on the qubits of a location. -/
def tmQ (ℓ : Fin Lp) : Finset (Fin N) :=
  univ.filter fun k =>
    (raw k).1 = posP ℓ ∧ ((raw k).2.1 ||| (raw k).2.2) &&& (32767 ^^^ maskL ℓ) = 0

theorem htmQ : ∀ ℓ, ∀ k ∈ tmQ ℓ, (fault k).1 = posP ℓ := fun _ _ hk => (mem_filter.1 hk).2.1


theorem faults_eq_map : faults = (List.finRange N).map raw :=
  List.ext_getElem (by simp [faults_length]) fun i h1 h2 => by simp [raw]

/-- A filter on the fault indices is a filter on the fault list. -/
theorem card_filter_raw (p : (Bool × ℕ) × ℕ × ℕ → Prop) [DecidablePred p] :
    (univ.filter fun k : Fin N => p (raw k)).card = (faults.filter p).length := by
  rw [faults_eq_map, List.filter_map, List.length_map, Finset.card_filter, Fin.sum_univ_def,
    ← List.countP_eq_length_filter]
  induction List.finRange N with
  | nil => rfl
  | cons a l ih => by_cases h : p (raw a) <;> simp [h, ih, add_comm]

theorem card_list : ∀ ℓ : Fin Lp, (faults.filter fun f => f.1 = posP ℓ ∧
    (f.2.1 ||| f.2.2) &&& (32767 ^^^ maskL ℓ) = 0).length = 4 ^ (qsL ℓ).length - 1 := by
  decide +kernel

theorem M_Q : M tmQ = 954 := by
  have h : ∀ ℓ : Fin Lp, (tmQ ℓ).card = 4 ^ (qsL ℓ).length - 1 := fun ℓ => by
    rw [tmQ, card_filter_raw (fun f => f.1 = posP ℓ ∧
      (f.2.1 ||| f.2.2) &&& (32767 ^^^ maskL ℓ) = 0), card_list]
  simp only [M, h]; decide +kernel

/-- The submasks of a list of qubits. -/
def subs : List ℕ → List ℕ
  | [] => [0]
  | q :: qs => subs qs ++ (subs qs).map (· ||| (1 <<< q))

theorem mem_subs : ∀ (qs : List ℕ) (m : ℕ), (∀ i, m.testBit i → i ∈ qs) → m ∈ subs qs
  | [], m, h => by
    rw [show m = 0 from Nat.eq_of_testBit_eq fun i => by
      rw [Nat.zero_testBit]; by_contra hc; exact absurd (h i (by simpa using hc)) (by simp)]
    simp [subs]
  | q :: qs, m, h => by
    rw [subs, List.mem_append, List.mem_map]
    by_cases hq : m.testBit q
    · refine Or.inr ⟨m ^^^ 2 ^ q, mem_subs qs _ fun i hi => ?_, Nat.eq_of_testBit_eq fun i => ?_⟩
      · rw [Nat.testBit_xor, Nat.testBit_two_pow] at hi
        by_cases hiq : i = q
        · subst hiq; simp [hq] at hi
        · simp only [Ne.symm hiq, decide_false, Bool.xor_false] at hi
          exact (List.mem_cons.1 (h i hi)).resolve_left hiq
      · rw [Nat.testBit_or, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases hiq : i = q
        · subst hiq; simp [hq]
        · simp [Ne.symm hiq]
    · exact Or.inl (mem_subs qs m fun i hi =>
        (List.mem_cons.1 (h i hi)).resolve_left (by rintro rfl; exact hq hi))

/-- Every pair of submasks, not both zero, is a fault term at the location's position. -/
theorem cover0 : ∀ ℓ : Fin Lp, 0 ≤ ℓ.val → ℓ.val < 48 → ∀ x ∈ subs (qsL ℓ),
    ∀ z ∈ subs (qsL ℓ), (x != 0 || z != 0) = true →
    (posP ℓ, x, z) ∈ faults ∧ (x ||| z) &&& (32767 ^^^ maskL ℓ) = 0 := by decide +kernel
theorem cover1 : ∀ ℓ : Fin Lp, 48 ≤ ℓ.val → ℓ.val < 96 → ∀ x ∈ subs (qsL ℓ),
    ∀ z ∈ subs (qsL ℓ), (x != 0 || z != 0) = true →
    (posP ℓ, x, z) ∈ faults ∧ (x ||| z) &&& (32767 ^^^ maskL ℓ) = 0 := by decide +kernel
theorem cover2 : ∀ ℓ : Fin Lp, 96 ≤ ℓ.val → ℓ.val < 144 → ∀ x ∈ subs (qsL ℓ),
    ∀ z ∈ subs (qsL ℓ), (x != 0 || z != 0) = true →
    (posP ℓ, x, z) ∈ faults ∧ (x ||| z) &&& (32767 ^^^ maskL ℓ) = 0 := by decide +kernel
theorem cover3 : ∀ ℓ : Fin Lp, 144 ≤ ℓ.val → ℓ.val < 190 → ∀ x ∈ subs (qsL ℓ),
    ∀ z ∈ subs (qsL ℓ), (x != 0 || z != 0) = true →
    (posP ℓ, x, z) ∈ faults ∧ (x ||| z) &&& (32767 ^^^ maskL ℓ) = 0 := by decide +kernel

theorem cover (ℓ : Fin Lp) : ∀ x ∈ subs (qsL ℓ), ∀ z ∈ subs (qsL ℓ), (x != 0 || z != 0) = true →
    (posP ℓ, x, z) ∈ faults ∧ (x ||| z) &&& (32767 ^^^ maskL ℓ) = 0 := by
  by_cases h0 : ℓ.val < 48; · exact cover0 ℓ (by omega) h0
  by_cases h1 : ℓ.val < 96; · exact cover1 ℓ (by omega) h1
  by_cases h2 : ℓ.val < 144; · exact cover2 ℓ (by omega) h2
  exact cover3 ℓ (by omega) ℓ.isLt

/-- The fault terms at one position (the body of `faults`). -/
def blk (x : (Bool × ℕ) × List (ℕ × ℕ)) : List ((Bool × ℕ) × ℕ × ℕ) :=
  (((List.range 15).filter fun q => x.1 ≠ (true, 0) ∨ (q ≠ 4 ∧ q ≠ 9)).flatMap fun q =>
    [(1, 0), (1, 1), (0, 1)].map fun ab => (x.1, ab.1 <<< q, ab.2 <<< q)) ++
  x.2.flatMap fun g => [(1, 0), (1, 1), (0, 1)].flatMap fun a => [(1, 0), (1, 1), (0, 1)].map
    fun b => (x.1, (a.1 <<< g.1) ^^^ (b.1 <<< g.2), (a.2 <<< g.1) ^^^ (b.2 <<< g.2))

theorem qs_lt : ∀ ℓ : Fin Lp, ∀ q ∈ qsL ℓ, q < 15 := by decide +kernel
theorem masks_lt : ∀ f ∈ faults, f.2.1 < 2 ^ 15 ∧ f.2.2 < 2 ^ 15 := by decide +kernel
theorem blk_ok : ∀ x ∈ layout, (blk x).Nodup ∧ ∀ f ∈ blk x, f.1 = x.1 := by decide +kernel

theorem faults_nodup : faults.Nodup := by
  have h1 := blk_ok
  have h2 : (layout.map Prod.fst).Nodup := by decide +kernel
  rw [show faults = layout.flatMap blk from rfl, List.nodup_flatMap]
  refine ⟨fun x hx => (h1 x hx).1, ?_⟩
  refine (List.pairwise_map.1 h2).imp_of_mem fun {x y} hx hy hne => ?_
  exact List.disjoint_left.2 fun {f} hfx hfy =>
    hne (((h1 x hx).2 f hfx).symm.trans ((h1 y hy).2 f hfy))

/-- **A Pauli not supported on `S` has coefficient 0 in an operator supported on `S`.** -/
theorem coef_zero {S : Finset (Fin 15)} {U : CheckFlagged.Op}
    (hU : U.IsSupportedOn (X := fun _ => F2) S) {w : Symp (Fin 15) F2} (hw : ¬ Symp.support w ⊆ S) :
    (toMatrix (herm w) * U).trace = 0 := by
  have hmem : U ∈ Submodule.span ℂ (toMatrix '' {P : Pauli (Fin 15) | P.support ⊆ S}) := by
    rw [GenPauli.span_toMatrix_support_subset (φ := F2.toPhase) phaseChar
      isPrimitive_phaseChar_toPhase (K := F2) S]; exact hU
  clear hU
  induction hmem using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨P, hP, rfl⟩ := hM
    rw [← (isHermitian_toMatrix_herm w).eq, GenPauli.trace_conjTranspose_mul_toMatrix phaseChar
      isPrimitive_phaseChar_toPhase, toSymp_herm]
    exact ite_eq_right_iff.2 fun h => absurd (h ▸ (GenPauli.support_def P ▸ hP)) hw
  | zero => simp
  | add M M' _ _ h1 h2 => rw [Matrix.mul_add, trace_add, h1, h2, add_zero]
  | smul c M _ h => rw [Matrix.mul_smul, trace_smul, h, smul_zero]

/-- The mask of a vector on 15 qubits. -/
def bits15 (f : Fin 15 → F2) : ℕ :=
  bits ((List.range 15).map fun i => decide (f (Fin.ofNat 15 i) = 1))

theorem testBit_bits15 (f : Fin 15 → F2) (i : ℕ) :
    (bits15 f).testBit i = (decide (i < 15) && decide (f (Fin.ofNat 15 i) = 1)) := by
  rw [bits15, testBit_bits, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < 15 <;> simp [hi]

theorem vec_bits15 (f : Fin 15 → F2) : (maskVec (bits15 f) : Fin 15 → F2) = f := by
  funext i
  rw [maskVec, testBit_bits15, show Fin.ofNat 15 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  rcases F2.eq_zero_or_eq_one (f i) with h | h <;> simp [h, i.isLt]

theorem vec_inj {x x' : ℕ} (hx : x < 2 ^ 15) (hx' : x' < 2 ^ 15)
    (h : (maskVec x : Fin 15 → F2) = maskVec x') : x = x' := Nat.eq_of_testBit_eq fun i => by
  by_cases hi : i < 15
  · have := congrFun h ⟨i, hi⟩; simp only [maskVec] at this
    cases hb : x.testBit i <;> cases hb' : x'.testBit i <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx' (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- **Every nonzero Pauli on the qubits of a location is one of its fault terms.** -/
theorem exists_fault (ℓ : Fin Lp) {w : Symp (Fin 15) F2} (hw0 : w ≠ 0)
    (hws : Symp.support w ⊆ Sq ℓ) : ∃ k ∈ tmQ ℓ, (fault k).2.toSymp = w := by
  have hsub : ∀ f : Fin 15 → F2, (∀ i, f i ≠ 0 → i ∈ Sq ℓ) → bits15 f ∈ subs (qsL ℓ) := fun f hf =>
    mem_subs _ _ fun i hi => by
      rw [testBit_bits15, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hi
      obtain ⟨q, hq, e⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (hf _ (by rw [hi.2]; exact one_ne_zero)))
      have := qs_lt ℓ q hq
      rw [Fin.ext_iff, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt this,
        Nat.mod_eq_of_lt hi.1] at e
      rwa [← e]
  have hx := hsub (Symp.x w) fun i h => hws (Symp.mem_support.2 (Or.inl h))
  have hz := hsub (Symp.z w) fun i h => hws (Symp.mem_support.2 (Or.inr h))
  have hnz : (bits15 (Symp.x w) != 0 || bits15 (Symp.z w) != 0) = true := by
    by_contra hc
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hc
    apply hw0
    rw [← Symp.mk_x_z w, ← vec_bits15 (Symp.x w), ← vec_bits15 (Symp.z w), hc.1, hc.2]
    funext t; rcases t with t | t <;> simp [maskVec, Symp.mk]
  obtain ⟨hmem, hmask⟩ := cover ℓ _ hx _ hz hnz
  obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨⟨n, by rw [faults_length] at hn; exact hn⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
  · simp only [raw, e]; exact ⟨trivial, hmask⟩
  · simp only [fault, raw, e, ofMasks, GenPauli.toSymp, vec_bits15, Symp.mk_x_z]

theorem symp_inj (ℓ : Fin Lp) : Set.InjOn (fun k : Fin N => (fault k).2.toSymp) (tmQ ℓ) := by
  intro k hk k' hk' h
  have hb := masks_lt
  have hnd := faults_nodup
  have e1 := (mem_filter.1 hk).2.1; have e2 := (mem_filter.1 hk').2.1
  have hb1 := hb (raw k) (List.getElem_mem _)
  have hb2 := hb (raw k') (List.getElem_mem _)
  have hx := vec_inj hb1.1 hb2.1 (congrArg Symp.x h)
  have hz := vec_inj hb1.2 hb2.2 (congrArg Symp.z h)
  have : raw k = raw k' := Prod.ext (e1.trans e2.symm) (Prod.ext hx hz)
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 this)

theorem herm_zero : herm (0 : Symp (Fin 15) F2) = 1 := by ext i <;> simp [herm, numY]

/-- The Pauli coefficient `tr (σ_v U) / 2^15`. -/
noncomputable def coef (U : CheckFlagged.Op) (v : Symp (Fin 15) F2) : ℂ :=
  ((2 : ℂ) ^ 15)⁻¹ * (toMatrix (herm v) * U).trace

/-- **The Pauli expansion of an operator on the qubits of a location**, in its fault terms. -/
theorem expand (ℓ : Fin Lp) (U : CheckFlagged.Op) (hU : U.IsSupportedOn (X := fun _ => F2) (Sq ℓ)) :
    U = coef U 0 • 1 + ∑ k ∈ tmQ ℓ, (coef U (fault k).2.toSymp *
      phaseChar (numY (fault k).2.toSymp : ZMod 4)) • toMatrix (fault k).2 := by
  have he := eq_sum_trace_smul_toMatrix_herm U
  rw [Fintype.card_fin] at he
  have h0 : (0 : Symp (Fin 15) F2) ∉ (tmQ ℓ).image fun k => (fault k).2.toSymp := fun h => by
    obtain ⟨k, -, e⟩ := mem_image.1 h; exact symp_ne k e
  have hsub := Finset.sum_subset
    (subset_univ (insert 0 ((tmQ ℓ).image fun k => (fault k).2.toSymp)))
    (f := fun v => (((2 : ℂ) ^ 15)⁻¹ * (toMatrix (herm v) * U).trace) • toMatrix (herm v))
    fun v _ hv => by
      simp only [mem_insert, mem_image, not_or, not_exists, not_and] at hv
      rw [coef_zero hU fun hs => by
        obtain ⟨k, hk, e⟩ := exists_fault ℓ hv.1 hs; exact hv.2 k hk e, mul_zero, zero_smul]
  refine he.trans (hsub.symm.trans ?_)
  rw [sum_insert h0, sum_image (symp_inj ℓ)]
  have e1 : (((2 : ℂ) ^ 15)⁻¹ * (toMatrix (herm 0) * U).trace) •
      toMatrix (herm (0 : Symp (Fin 15) F2)) = coef U 0 • 1 := by rw [coef, herm_zero, map_one]
  rw [e1]
  refine congrArg (coef U 0 • 1 + ·) (sum_congr rfl fun k _ => ?_)
  conv_lhs => arg 2; rw [toMatrix_herm]
  rw [smul_smul, coef]
  rfl

theorem norm_coef0_le {U : CheckFlagged.Op} (hU : U ∈ unitaryGroup _ ℂ) : ‖coef U 0‖ ≤ 1 := by
  have h1 : ‖U.trace‖ ≤ 2 ^ 15 := by
    rw [Matrix.trace]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_diag_le hU i).trans ?_)
    norm_num
  rw [coef, herm_zero, map_one, Matrix.one_mul, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat,
    inv_mul_le_iff₀ (by positivity), mul_one]; exact h1

/-- **Arbitrary unitaries on the locations of the `Z`-flagged `d = 3` check, with the `T`
over-rotations: wrong magic is `O(q³)`.** Every `U ℓ` unitary and supported on the qubits of the
location `ℓ` of `physLocs`, every Pauli coefficient `coef (U ℓ) v`, `v ≠ 0`, of modulus at most
`q`, and `954 q ≤ 1`: for every code vector `φ ⊥ m̄`, `|⟨φ, out⟩| ≤ e (954 q)³ ‖φ‖ ‖m̄‖`. -/
theorem coherent_unitary (U : Fin Lp → CheckFlagged.Op) (hU : ∀ ℓ, U ℓ ∈ unitaryGroup _ ℂ)
    (hS : ∀ ℓ, (U ℓ).IsSupportedOn (X := fun _ => F2) (Sq ℓ)) {q : ℝ}
    (hc : ∀ ℓ v, v ≠ 0 → ‖coef (U ℓ) v‖ ≤ q) (hq0 : 0 ≤ q) (hq : 954 * q ≤ 1)
    {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    ‖star φ ⬝ᵥ outL (circ posP U)‖ ≤
      Real.exp 1 * (954 * q) ^ 3 * Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag) := by
  have hUe : U = Uop tmQ (fun ℓ => coef (U ℓ) 0) (fun ℓ k => coef (U ℓ) (fault k).2.toSymp *
      phaseChar (numY (fault k).2.toSymp : ZMod 4)) := funext fun ℓ => expand ℓ (U ℓ) (hS ℓ)
  have ha : ∀ ℓ, ‖coef (U ℓ) 0‖ ≤ 1 := fun ℓ => norm_coef0_le (hU ℓ)
  have hb : ∀ ℓ k, ‖coef (U ℓ) (fault k).2.toSymp *
      phaseChar (numY (fault k).2.toSymp : ZMod 4)‖ ≤ q := fun ℓ k => by
    rw [norm_mul, phaseChar_apply, norm_pow, Complex.norm_I, one_pow, mul_one]
    exact hc ℓ _ (symp_ne k)
  have h := coherent_bound _ _ htmQ hpos ha hb hq0 (by rw [M_Q]; norm_num)
    (by rw [M_Q]; exact_mod_cast hq) hφ hφm
  rw [M_Q, Nat.cast_ofNat] at h
  rw [hUe]; exact h

end CheckCoherentUnitary

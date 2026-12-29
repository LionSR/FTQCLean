/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.ProductSlice

/-!
# Logical translation symmetry of phase noise

A distribution on phase faults may be invariant under addition of a
fixed logical phase, after quotienting by stabilizers. Then no function
of the ideal syndrome can predict the sign of a conjugate logical with
any advantage. Pairing is one way to certify this distributional
symmetry. A coupling need not be directly accessible to the decoder.
-/

open Finset Matrix

namespace CSSCode

variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {C : CSSCode V} {B : CSSCode W} {ρ : Finset V → ℝ} {z : V → F2}

/-- Translation by `z` preserves the noise law on phase cosets. -/
structure HidesPhase (C : CSSCode V) (ρ : Finset V → ℝ) (z : V → F2) : Prop where
  logical : z ∈ C.C_X.dual
  nontrivial : z ∉ C.C_Z
  invariant : ∀ f : (V → F2) → ℝ, (∀ u v, u + v ∈ C.C_Z → f u = f v) →
    ∑ D, ρ D * f (F2.indicator D) = ∑ D, ρ D * f (F2.indicator D + z)

namespace HidesPhase

theorem expectation {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Finset V)
    (f : Finset V → ℝ) :
    ∑ D, (∑ a with E a = D, w a) * f D = ∑ a, w a * f (E a) := by
  rw [← sum_fiberwise univ E (fun a => w a * f (E a))]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

/-- Pairing equal-mass samples modulo the phase checks suffices. -/
theorem of_pairs {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Finset V) (τ : Equiv.Perm Ω)
    (hw : ∀ a, w (τ a) = w a) (hl : z ∈ C.C_X.dual) (hn : z ∉ C.C_Z)
    (he : ∀ a, F2.indicator (E (τ a)) + (F2.indicator (E a) + z) ∈ C.C_Z) :
    C.HidesPhase (fun D => ∑ a with E a = D, w a) z := by
  refine ⟨hl, hn, fun f hf => ?_⟩
  rw [expectation w E (fun D => f (F2.indicator D)),
    expectation w E (fun D => f (F2.indicator D + z)),
    ← Equiv.sum_comp τ (fun a => w a * f (F2.indicator (E a)))]
  exact sum_congr rfl fun a _ => by rw [hw, hf _ _ (he a)]

/-- Transfer the symmetry to another code along an embedding of the
sites that preserves the action of phases modulo stabilizers. -/
theorem push (h : C.HidesPhase ρ z) (e : V ↪ W) (ι : (V → F2) → W → F2)
    (he : ∀ D, ι (F2.indicator D) = F2.indicator (D.map e))
    (ha : ∀ u v, ι (u + v) = ι u + ι v)
    (hs : ∀ u ∈ C.C_Z, ι u ∈ B.C_Z) (hl : ι z ∈ B.C_X.dual) (hn : ι z ∉ B.C_Z) :
    B.HidesPhase (ProductSlice.push e ρ) (ι z) := by
  refine ⟨hl, hn, fun f hf => ?_⟩
  unfold ProductSlice.push
  rw [expectation ρ (fun D => D.map e) (fun T => f (F2.indicator T)),
    expectation ρ (fun D => D.map e) (fun T => f (F2.indicator T + ι z))]
  have hh := h.invariant (fun u => f (ι u))
    (fun u v hu => hf _ _ (by rw [← ha]; exact hs _ hu))
  simpa only [ha, he] using hh

/-- Every score whose two logical alternatives add to at most one has
expectation at most a half. -/
theorem average_le (h : C.HidesPhase ρ z) (hn : ∀ D, 0 ≤ ρ D) (ht : ∑ D, ρ D = 1)
    (f : (V → F2) → ℝ) (hf : ∀ u v, u + v ∈ C.C_Z → f u = f v)
    (hb : ∀ u, f u + f (u + z) ≤ 1) :
    ∑ D, ρ D * f (F2.indicator D) ≤ 1 / 2 := by
  have hh : ∑ D, ρ D * (f (F2.indicator D) + f (F2.indicator D + z)) ≤ ∑ D, ρ D :=
    sum_le_sum fun D _ => mul_le_of_le_one_right (hn D) (hb _)
  simp only [mul_add, sum_add_distrib, ← h.invariant f hf, ht] at hh
  linarith

theorem conjugate (h : C.HidesPhase ρ z) : ∃ x ∈ C.C_Z.dual, x ⬝ᵥ z = 1 := by
  by_contra! he
  refine h.nontrivial ?_
  rw [← LinearCode.dual_dual C.C_Z, LinearCode.mem_dual]
  exact fun x hx => by_contra fun hn => he x hx (F2.eq_one_of_ne_zero hn)

variable {H : Matrix X V F2}

omit [DecidableEq V] in
private theorem syndrome_eq (hH : LinearCode.ofGenerator H ≤ C.C_X)
    {u v : V → F2} (h : u + v ∈ C.C_Z) : H *ᵥ u = H *ᵥ v := by
  have hz := LinearCode.dual_anti hH (C.C_Z_le_C_X_dual h)
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, mulVec_add] at hz
  exact (add_eq_zero_iff_eq_neg.mp hz).trans (funext fun _ => F2.neg_eq _)

/-- Even for a predictor tailored to the entire law, the conjugate
logical sign is a fair bit given the syndrome. -/
theorem predict (h : C.HidesPhase ρ z) (ht : ∑ D, ρ D = 1)
    (hH : LinearCode.ofGenerator H ≤ C.C_X) {x : V → F2} (hx : x ∈ C.C_Z.dual)
    (hxz : x ⬝ᵥ z = 1) (δ : (X → F2) → F2) :
    ∑ D with δ (H *ᵥ F2.indicator D) ≠ F2.indicator D ⬝ᵥ x, ρ D = 1 / 2 := by
  let f (u : V → F2) : ℝ := if δ (H *ᵥ u) ≠ u ⬝ᵥ x then 1 else 0
  have hf (u v : V → F2) (hu : u + v ∈ C.C_Z) : f u = f v := by
    have he := LinearCode.mem_dual.mp hx _ hu
    rw [add_dotProduct, add_eq_zero_iff_eq_neg, F2.neg_eq] at he
    unfold f
    rw [he, syndrome_eq hH hu]
  have hz := LinearCode.dual_anti hH h.logical
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hz
  have hc (u : V → F2) : f u + f (u + z) = 1 := by
    unfold f
    rw [mulVec_add, hz, add_zero, add_dotProduct, dotProduct_comm z, hxz]
    rcases F2.eq_zero_or_eq_one (δ (H *ᵥ u)) with hδ | hδ <;>
      rcases F2.eq_zero_or_eq_one (u ⬝ᵥ x) with hu | hu <;> simp [hδ, hu, F2.add_self]
  have he : ∑ D, ρ D * (f (F2.indicator D) + f (F2.indicator D + z)) = 1 := by
    simp only [hc, mul_one, ht]
  simp only [mul_add, sum_add_distrib, ← h.invariant f hf] at he
  have hh : ∑ D, ρ D * f (F2.indicator D) = 1 / 2 := by linarith
  simpa only [f, mul_ite, mul_one, mul_zero, sum_filter] using hh

/-- Any phase correction, consistent or otherwise, fails modulo
stabilizers with probability at least one half. -/
theorem failure [Fintype X] (h : C.HidesPhase ρ z) (hn : ∀ D, 0 ≤ ρ D) (ht : ∑ D, ρ D = 1)
    (hH : LinearCode.ofGenerator H ≤ C.C_X) (dec : Decoder (C.zDistProblem H)) :
    1 / 2 ≤ ∑ D with (C.zDistProblem H).L *ᵥ dec.residualOfSet D ≠ 0, ρ D := by
  obtain ⟨x, hx, hxz⟩ := h.conjugate
  rw [← h.predict ht hH hx hxz (fun s => dec.decode s ⬝ᵥ x)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun D _ _ => hn D)
  intro D hD
  refine mem_filter.mpr ⟨mem_univ _, fun hs => (mem_filter.mp hD).2 ?_⟩
  have he := LinearCode.mem_dual.mp hx _ ((C.zDistProblem_L_mulVec_eq_zero_iff H _).mp hs)
  rw [Decoder.residualOfSet, add_dotProduct, add_eq_zero_iff_eq_neg, F2.neg_eq] at he
  exact he.symm

/-! ## Several concealed logical phases -/

variable {K : Type*} [Fintype K] {lx lz : K → V → F2}

/-- Invariance under each basis shift gives invariance under their span.
The shifts need not be independent for this step. -/
theorem translate (h : ∀ k, C.HidesPhase ρ (lz k))
    (f : (V → F2) → ℝ) (hf : ∀ u v, u + v ∈ C.C_Z → f u = f v) (c : K → F2) :
    ∑ D, ρ D * f (F2.indicator D) =
      ∑ D, ρ D * f (F2.indicator D + ∑ k, c k • lz k) := by
  classical
  suffices ∀ s : Finset K, ∑ D, ρ D * f (F2.indicator D) =
      ∑ D, ρ D * f (F2.indicator D + ∑ k ∈ s, c k • lz k) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [sum_insert hk]
    rcases F2.eq_zero_or_eq_one (c k) with h0 | h1
    · simpa only [h0, zero_smul, zero_add] using ih
    simp only [h1, one_smul]
    let z' := ∑ i ∈ s, c i • lz i
    refine ih.trans ?_
    have he := (h k).invariant (fun u => f (u + z')) (fun u v hu =>
      hf _ _ (by rw [add_add_add_comm, F2.vec_add_self, add_zero]; exact hu))
    simpa only [add_assoc, z'] using he

/-- Double-count an arbitrary score over the orbit of the concealed phases. -/
theorem orbit [DecidableEq K] (h : ∀ k, C.HidesPhase ρ (lz k))
    (f : (V → F2) → ℝ) (hf : ∀ u v, u + v ∈ C.C_Z → f u = f v) :
    (2 : ℝ) ^ Fintype.card K * ∑ D, ρ D * f (F2.indicator D) =
      ∑ D, ρ D * ∑ c : K → F2, f (F2.indicator D + ∑ k, c k • lz k) := by
  classical
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  simp_rw [← translate h f hf]
  simp [F2, ZMod.card]

/-- Even after conditioning on any event visible to the syndrome
observer, no vector of guesses beats uniform guessing. The identity
is in unnormalized form, including zero-probability events. -/
theorem register (h : ∀ k, C.HidesPhase ρ (lz k))
    (b : C.IsLogicalBasis lx lz) (hH : LinearCode.ofGenerator H ≤ C.C_X)
    (T : (X → F2) → Prop) [DecidablePred T] (δ : (X → F2) → K → F2) :
    ∑ D with T (H *ᵥ F2.indicator D) ∧
      δ (H *ᵥ F2.indicator D) = (fun k => F2.indicator D ⬝ᵥ lx k), ρ D =
        (∑ D with T (H *ᵥ F2.indicator D), ρ D) / 2 ^ Fintype.card K := by
  classical
  let signs (u : V → F2) (k : K) := u ⬝ᵥ lx k
  let f (u : V → F2) : ℝ :=
    if T (H *ᵥ u) ∧ δ (H *ᵥ u) = signs u then 1 else 0
  have hf (u v : V → F2) (hu : u + v ∈ C.C_Z) : f u = f v := by
    have he : signs u = signs v := by
      funext k
      have hz := b.dotProduct_lx_eq_zero hu k
      rw [add_dotProduct, add_eq_zero_iff_eq_neg, F2.neg_eq] at hz
      exact hz
    unfold f
    rw [he, syndrome_eq hH hu]
  have ho (u : V → F2) : ∑ c : K → F2, f (u + ∑ k, c k • lz k) =
      if T (H *ᵥ u) then 1 else 0 := by
    let t := δ (H *ᵥ u) - signs u
    have he (c : K → F2) : f (u + ∑ k, c k • lz k) =
        if t = c then (if T (H *ᵥ u) then 1 else 0) else 0 := by
      have hz := LinearCode.dual_anti hH (C.C_X.dual.sum_mem
        (fun k (_ : k ∈ univ) => C.C_X.dual.smul_mem (c k) (b.lz_mem k)))
      rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hz
      have hs : signs (u + ∑ k, c k • lz k) = signs u + c := by
        funext k
        simp only [signs, Pi.add_apply, add_dotProduct, b.dual.sum_smul_dotProduct]
      unfold f
      rw [mulVec_add, hz, add_zero, hs, add_comm (signs u)]
      have eq : (δ (H *ᵥ u) = c + signs u) ↔ t = c := sub_eq_iff_eq_add.symm
      by_cases hc : t = c <;> simp [eq, hc]
    simp_rw [he]
    exact Fintype.sum_ite_eq t _
  have hh := orbit h f hf
  simp_rw [ho] at hh
  rw [eq_div_iff (by positivity), mul_comm]
  simpa only [f, signs, mul_ite, mul_one, mul_zero, sum_filter] using hh

variable [Fintype X]

/-- No phase decoder can achieve a success probability above `2⁻ᵏ`
when all `k` basis phases are concealed under the same law. -/
theorem success_le (h : ∀ k, C.HidesPhase ρ (lz k))
    (b : C.IsLogicalBasis lx lz) (hn : ∀ D, 0 ≤ ρ D) (ht : ∑ D, ρ D = 1)
    (hH : LinearCode.ofGenerator H ≤ C.C_X) (dec : Decoder (C.zDistProblem H)) :
    ∑ D with (C.zDistProblem H).L *ᵥ dec.residualOfSet D = 0, ρ D ≤
      1 / 2 ^ C.toStabCode.numLogical := by
  have he := register h b hH (fun _ => True) (fun s k => dec.decode s ⬝ᵥ lx k)
  simp only [true_and, filter_true, ht, b.card_eq] at he
  rw [← he]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun D _ _ => hn D)
  intro D hD
  refine mem_filter.mpr ⟨mem_univ _, funext fun k => ?_⟩
  have hz := b.dotProduct_lx_eq_zero ((C.zDistProblem_L_mulVec_eq_zero_iff H _).mp
    (mem_filter.mp hD).2) k
  rw [Decoder.residualOfSet, add_dotProduct, add_eq_zero_iff_eq_neg, F2.neg_eq] at hz
  exact hz.symm

/-- With a complete syndrome, every consistent phase decoder attains this bound. -/
theorem success (h : ∀ k, C.HidesPhase ρ (lz k))
    (b : C.IsLogicalBasis lx lz) (ht : ∑ D, ρ D = 1) (hH : LinearCode.ofGenerator H = C.C_X)
    {dec : Decoder (C.zDistProblem H)} (hd : dec.IsConsistent) :
    ∑ D with (C.zDistProblem H).L *ᵥ dec.residualOfSet D = 0, ρ D =
      1 / 2 ^ C.toStabCode.numLogical := by
  have he := register h b hH.le (fun _ => True) (fun s k => dec.decode s ⬝ᵥ lx k)
  simp only [true_and, filter_true, ht, b.card_eq] at he
  rw [← he]
  refine sum_congr (filter_congr fun D _ => ?_) fun _ _ => rfl
  rw [C.zDistProblem_L_mulVec_eq_zero_iff]
  have hz : dec.residualOfSet D ∈ C.C_X.dual := by
    rw [← hH, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, Decoder.residualOfSet,
      mulVec_add]
    exact F2.vec_add_eq_zero_iff.mpr (hd _).symm
  constructor
  · intro hu
    funext k
    have hx := b.dotProduct_lx_eq_zero hu k
    rw [Decoder.residualOfSet, add_dotProduct, add_eq_zero_iff_eq_neg, F2.neg_eq] at hx
    exact hx.symm
  · intro hu
    refine b.dual.mem_C_X_of_forall hz fun k => ?_
    rw [Decoder.residualOfSet, add_dotProduct, add_eq_zero_iff_eq_neg, F2.neg_eq]
    exact (congrFun hu k).symm

end HidesPhase

end CSSCode

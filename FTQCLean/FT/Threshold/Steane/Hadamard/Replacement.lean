/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Hadamard.Rectangle
import Mathlib.LinearAlgebra.Center

/-!
# Logical-input-independent replacement of one good Steane Hadamard branch

The coefficients of the output Pauli errors may depend on the raw record and on the
fault operator. A single coefficient vector works for the whole encoded qubit. In
particular this equality can be used before a continuation that acts on the syndrome.
-/

open Matrix Finset Steane713.Ancilla GateTeleportation
open Steane713.Syndrome.Layout

namespace Steane713.Syndrome.HadamardRect

private theorem afterPair_add (a : Axis) (m : Word) (i : Wire) (F : Matrix Cell Cell ℂ)
    (u v anc : Ket) :
    afterPair a m i F (u + v) anc = afterPair a m i F u anc + afterPair a m i F v anc := by
  have ht : tensorBlock (u + v) anc = tensorBlock u anc + tensorBlock v anc :=
    funext fun _ => add_mul ..
  have hp (x y : JointKet) : pairAt i F (x + y) = pairAt i F x + pairAt i F y := by
    funext p
    simp only [pairAt, Pi.add_apply, mul_add, sum_add_distrib]
  have hc (x y : State) : cells (x + y) = cells x + cells y := rfl
  have hr (j : Word) (x y : JointKet) : read j (x + y) = read j x + read j y := rfl
  simp only [afterPair, ht, Matrix.mulVec_add, hc, hp, measure, hr, smul_add, sum_add_distrib]

private theorem faulty_add (a : Axis) (r m : Word) (u v : Ket) (l : FaultSite) (F : l.Error) :
    faulty a r m (u + v) l F = faulty a r m u l F + faulty a r m v l F := by
  cases l with
  | factory => simp only [faulty, ← dataMap_apply, map_add]
  | dataWait => simp only [faulty, Matrix.mulVec_add, ← dataMap_apply, map_add, smul_add]
  | conversion b i => cases b <;> simp only [faulty, Matrix.mulVec_add, ← dataMap_apply,
      map_add, smul_add]
  | coupling i =>
    change zeroKet r • afterPair a m i F (u + v) (ancilla a) = _
    rw [afterPair_add a m i F u v (ancilla a), smul_add]
    rfl
  | readout b i => cases b <;> simp only [faulty, afterPair_add, smul_add]

theorem round_add (q : Round) (r : RoundRecord) (u v : Ket) :
    q.run r (u + v) = q.run r u + q.run r v := by
  cases q <;> simp only [Round.run, map_add, faulty_add]

noncomputable def Boundary.linear (b : Boundary) (c : Layout.Circuit) : Ket →ₗ[ℂ] Ket where
  toFun := b.run c
  map_smul' := b.run_smul c
  map_add' u v := by
    simp only [Boundary.run, Circuit.refines, twice, round_add, map_add, smul_add]

noncomputable def Prefix.linear : Prefix → Boundary → Ket →ₗ[ℂ] Ket
  | .ec c, b => H.mulVecLin.comp (b.linear c)
  | .gate g, b => g.matrix.mulVecLin.comp (b.linear .ideal)

noncomputable def Full.linear : Full → Boundary → Boundary → Ket →ₗ[ℂ] Ket
  | .prefix p, b, t => (t.linear .ideal).comp (p.linear b)
  | .trailing c, b, t => (t.linear c).comp ((Prefix.ec .ideal).linear b)

@[simp] theorem Prefix.linear_apply (p : Prefix) (b : Boundary) (d : Ket) :
    p.linear b d = p.run b d := by cases p <;> rfl

@[simp] theorem Full.linear_apply (f : Full) (b t : Boundary) (d : Ket) :
    f.linear b t d = f.run b t d := by
  cases f with
  | «prefix» p => cases p <;> rfl
  | trailing c => rfl

/-- Phase-free Pauli representatives of the identity and the 21 one-site errors. -/
structure Shift where
  val : Word × Word
  property : (xz val.1 val.2).weight ≤ 1
  deriving DecidableEq

@[ext] theorem Shift.ext {e k : Shift} (h : e.val = k.val) : e = k := by
  cases e; cases k; cases h; rfl

instance : Finite Shift := Finite.of_injective Shift.val fun _ _ => Shift.ext
noncomputable instance : Fintype Shift := Fintype.ofFinite Shift

def Shift.pauli (e : Shift) := xz e.val.1 e.val.2

private def sample (e : Shift) : RoundRecord := ⟨0, e.val.1, 0, e.val.2⟩

private theorem decode_shift (e : Shift) :
    (Hamming743.decoder (sample e).reports.1, Hamming743.decoder (sample e).reports.2) = e.val := by
  have h := e.property
  have bit : hammingNorm e.val.1 ≤ (xz e.val.1 e.val.2).weight := by
    apply Finset.card_le_card (t := (xz e.val.1 e.val.2).support)
    intro j hj
    simp [xz, GenPauli.mem_support, (Finset.mem_filter.mp hj).2]
  have phase : hammingNorm e.val.2 ≤ (xz e.val.1 e.val.2).weight := by
    apply Finset.card_le_card (t := (xz e.val.1 e.val.2).support)
    intro j hj
    simp [xz, GenPauli.mem_support, (Finset.mem_filter.mp hj).2]
  exact Prod.ext (Hamming743.isSyndromeDecoder_decoder _ (bit.trans h))
    (Hamming743.isSyndromeDecoder_decoder _ (phase.trans h))

/-- A normalized linear coordinate on the one-error space, computed using an ideal raw
syndrome branch. This coordinate is used in the proof only. -/
private noncomputable def coordinate (e : Shift) : Ket →ₗ[ℂ] Ket :=
  (amplitude (sample e))⁻¹ • (frame (sample e).reports).comp (perfect (sample e))

private theorem coordinate_act (e k : Shift) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    coordinate e (act k.pauli ψ) = if e = k then ψ else 0 := by
  have ha : amplitude (sample e) ≠ 0 := by
    simp [amplitude, sample, zeroKet_apply, scale_ne_zero]
  have hr : (sample e).reports = (sample k).reports ↔ e = k := by
    constructor
    · intro he
      apply Shift.ext
      rw [← decode_shift e, ← decode_shift k, he]
    · rintro rfl
      rfl
  rw [coordinate, LinearMap.smul_apply, LinearMap.comp_apply]
  change (amplitude (sample e))⁻¹ • frame _ (perfect _ (act (xz _ _) ψ)) = _
  rw [perfect_pauli _ _ _ hψ]
  change _ • frame _ ((if (sample e).reports = (sample k).reports then _ else _) • _) = _
  simp only [map_smul, hr]
  by_cases hk : e = k
  · subst k
    simp only [↓reduceIte, smul_smul, inv_mul_cancel₀ ha, one_smul]
    exact frame_cancel _ _ e.property ψ
  · simp [hk]

private theorem coordinate_mem (e : Shift) {ψ d : Ket} (hψ : ψ ∈ code.codeSpace)
    (hd : d ∈ errorSpan ψ) : coordinate e d ∈ ℂ ∙ ψ := by
  rw [coordinate, LinearMap.smul_apply, LinearMap.comp_apply]
  exact (ℂ ∙ ψ).smul_mem _ (corrected_perfect (sample e) hψ hd)

private noncomputable def reassemble : Ket →ₗ[ℂ] Ket :=
  ∑ e : Shift, (Pauli.toMatrix e.pauli).mulVecLin.comp (coordinate e)

private theorem reassemble_act (k : Shift) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    reassemble (act k.pauli ψ) = act k.pauli ψ := by
  simp only [reassemble, LinearMap.sum_apply, LinearMap.comp_apply, coordinate_act _ _ hψ]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]; rfl
  · intro e _ he
    simp [he]
  · simp

private theorem reassemble_eq {ψ d : Ket} (hψ : ψ ∈ code.codeSpace) (hd : d ∈ errorSpan ψ) :
    reassemble d = d := by
  let fixed : Submodule ℂ Ket :=
    { carrier := {v | reassemble v = v}
      zero_mem' := map_zero reassemble
      add_mem' := fun {x y} (hx : reassemble x = x) (hy : reassemble y = y) => by
        change reassemble (x + y) = x + y
        rw [map_add, hx, hy]
      smul_mem' := fun c x (hx : reassemble x = x) => by
        change reassemble (c • x) = c • x
        rw [map_smul, hx] }
  exact map_errorSpan (L := LinearMap.id) (T := fixed)
    (fun x z hw => reassemble_act (⟨(x, z), hw⟩ : Shift) hψ) hd

/-- Collinearity of a linear branch with the encoded unitary on every superposition
forces a single proportionality constant on the full code subspace. -/
theorem uniform_scalar (L : Ket →ₗ[ℂ] Ket)
    (h : ∀ ψ ∈ code.codeSpace, L ψ ∈ ℂ ∙ (H *ᵥ ψ)) :
    ∃ a : ℂ, ∀ ψ ∈ code.codeSpace, L ψ = a • (H *ᵥ ψ) := by
  have hleft : Hᴴ * H = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp Clifford.transversalH_mem_unitaryGroup)
  have hright : H * Hᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff.mp Clifford.transversalH_mem_unitaryGroup)
  let back := Hᴴ.mulVecLin.comp L
  have line (ψ : code.codeSpace) : ∃ a : ℂ, back ψ.val = a • ψ.val := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h ψ ψ.property)
    change ∃ a : ℂ, Hᴴ *ᵥ L ψ.val = _
    exact ⟨a, by rw [← ha, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]⟩
  let f : code.codeSpace →ₗ[ℂ] code.codeSpace :=
    (back.comp code.codeSpace.subtype).codRestrict code.codeSpace fun v => by
      obtain ⟨a, ha⟩ := line v
      exact ha ▸ code.codeSpace.smul_mem a v.property
  obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := f) (by
    intro v hi
    obtain ⟨b, hb⟩ := line v
    have eq : f v = b • v := Subtype.ext hb
    exact one_ne_zero ((LinearIndependent.pair_iff.mp hi) (-b) 1 (by simp [eq])).2)
  refine ⟨a, fun ψ hψ => ?_⟩
  have he : Hᴴ *ᵥ L ψ = a • ψ :=
    congrArg Subtype.val (LinearMap.congr_fun ha (⟨ψ, hψ⟩ : code.codeSpace))
  have eq := congrArg (H *ᵥ ·) he
  simpa only [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec, Matrix.mulVec_smul] using eq

/-- A fixed physical branch with pointwise containment has a *common* residual error
operator on code space. Each term is a Pauli of weight at most one. -/
theorem common_error (L : Ket →ₗ[ℂ] Ket)
    (h : ∀ ψ ∈ code.codeSpace, L ψ ∈ errorSpan (H *ᵥ ψ)) :
    ∃ a : Shift → ℂ, ∀ ψ ∈ code.codeSpace, L ψ = ∑ e, a e • act e.pauli (H *ᵥ ψ) := by
  choose a ha using fun e : Shift => uniform_scalar ((coordinate e).comp L)
    fun ψ hψ => coordinate_mem e (ψ := H *ᵥ ψ) (d := L ψ) (hadamard_encoded hψ) (h ψ hψ)
  refine ⟨a, fun ψ hψ => ?_⟩
  calc L ψ = reassemble (L ψ) := (reassemble_eq (hadamard_encoded hψ) (h ψ hψ)).symm
       _ = _ := by
          simp only [reassemble, LinearMap.sum_apply, LinearMap.comp_apply]
          apply Finset.sum_congr rfl
          intro e _
          rw [show coordinate e (L ψ) = _ from ha e ψ hψ]
          exact Matrix.mulVec_smul (Pauli.toMatrix e.pauli) (a e) (H *ᵥ ψ)

/-- A fixed incoming coherent one-wire error and fault-free hardware. Both scheduled
EC transcripts remain in the scalar. It is independent of the encoded input state. -/
theorem ideal_filtered_replacement (i : Wire) (F : Matrix F2 F2 ℂ) (b t : Boundary) :
    ∃ a : ℂ, ∀ ψ ∈ code.codeSpace,
      (Full.prefix (.ec .ideal)).run b t ((onWire i F).val *ᵥ ψ) = a • (H *ᵥ ψ) := by
  let L := ((Full.prefix (.ec .ideal)).linear b t).comp (onWire i F).val.mulVecLin
  apply uniform_scalar L
  intro ψ hψ
  change t.run .ideal ((Prefix.ec .ideal).run b ((onWire i F).val *ᵥ ψ)) ∈ _
  apply t.corrects (hadamard_encoded hψ)
  apply ((Submodule.span_singleton_le_iff_mem ..).mpr (self_mem _))
  exact prefix_ideal_corrects b hψ (local_act_mem (onWire i F).property ψ)

/-- Good truncated rectangle replacement, valid before an arbitrary right-hand
continuation. The trailing EC belongs to the successor and contributes no amplitude here. -/
theorem truncated_replacement (p : Prefix) (b : Boundary) :
    ∃ a : Shift → ℂ, ∀ ψ ∈ code.codeSpace,
      p.run b ψ = ∑ e, a e • act e.pauli (H *ᵥ ψ) := by
  simpa only [Prefix.linear_apply] using common_error (p.linear b)
    (fun ψ hψ => by simpa only [Prefix.linear_apply] using p.contains b hψ)

theorem full_replacement (f : Full) (b t : Boundary) :
    ∃ a : Shift → ℂ, ∀ ψ ∈ code.codeSpace,
      f.run b t ψ = ∑ e, a e • act e.pauli (H *ᵥ ψ) := by
  simpa only [Full.linear_apply] using common_error (f.linear b t)
    (fun ψ hψ => by simpa only [Full.linear_apply] using f.contains b t hψ)

end Steane713.Syndrome.HadamardRect

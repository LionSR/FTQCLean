/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.RecordParity
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Pauli paths with measured parities

Track a whole family of Pauli observables through a circuit, allowing
a different linear sign of the record for each observable. The label
map need only preserve commutation on a subspace containing the survivors.
Extend the X observation by flags for violation of this subspace. The flags
vanish on every surviving path and make the kernel isotropic globally.
-/

open Finset Matrix Pauli

namespace FlatCircuit

/-- A Pauli label map that preserves the symplectic form on a subspace. -/
structure PauliPath (δ A : Type) [Fintype δ] [Fintype A] where
  live : Submodule F2 (Symp δ F2)
  label : Symp δ F2 →ₗ[F2] Symp A F2
  form : ∀ u ∈ live, ∀ v ∈ live, Symp.form (label u) (label v) = Symp.form u v

namespace PauliPath

variable {A δ : Type} [Fintype A] [Fintype δ]

local notation "D" => Symp δ F2
local notation "H" => Matrix (A → F2) (A → F2) ℂ

/-- Record the X coordinates and all linear constraints for survival. -/
noncomputable def observe (T : PauliPath δ A) :
    D →ₗ[F2] (A ⊕ Symp.dual T.live → F2) :=
  LinearMap.pi fun
    | .inl i => (LinearMap.proj i).comp (Symp.x.comp T.label)
    | .inr u => Symp.form u.val

theorem observe_isotropic (T : PauliPath δ A) : Symp.IsIsotropic (LinearMap.ker T.observe) := by
  have h (v : D) (hv : v ∈ LinearMap.ker T.observe) :
      v ∈ T.live ∧ Symp.x (T.label v) = 0 := by
    have he := LinearMap.mem_ker.mp hv
    refine ⟨?_, funext fun i => congrFun he (.inl i)⟩
    rw [← Symp.dual_dual T.live]
    exact Symp.mem_dual.mpr fun u hu => congrFun he (.inr ⟨u, hu⟩)
  refine Symp.isIsotropic_iff.mpr fun v hv w hw => ?_
  rw [← T.form v (h v hv).1 w (h w hw).1, Symp.form_apply, (h v hv).2, (h w hw).2,
    dotProduct_zero, zero_dotProduct, sub_zero]

theorem observe_weight (T : PauliPath δ A) [Fintype ↥(Symp.dual T.live)]
    {v : D} (hv : v ∈ T.live) :
    hammingNorm (T.observe v) = hammingNorm (Symp.x (T.label v)) := by
  have he : T.observe v = Sum.elim (Symp.x (T.label v)) 0 := by
    ext (i | u)
    · rfl
    change Symp.form u.val v = 0
    rw [Symp.form_comm]
    exact Symp.mem_dual.mp u.property v hv
  simp [he, F2.hammingNorm_sumElim]

/-- Apply the inverse Heisenberg change of basis supplied by a gate. -/
def rotate (T : PauliPath δ A) (φ : PauliAut A) : PauliPath δ A where
  live := T.live
  label := (AddMonoidHom.toZModLinearMap 2 φ.sympImage).comp T.label
  form := by
    intro u hu v hv
    change Symp.form (φ (ofSymp (T.label u))).toSymp (φ (ofSymp (T.label v))).toSymp = _
    rw [PauliAut.form_toSymp_apply, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp,
      T.form u hu v hv]

/-- A measured label constrains the survivors. If its recorded bit
enters the frame with coefficient `w`, it also shifts their labels. -/
def measure (T : PauliPath δ A) (b : Symp A F2) (w : D) : PauliPath δ A where
  live := T.live ⊓ LinearMap.ker ((Symp.form b).comp T.label)
  label := (Symp.form w).smulRight b + T.label
  form := by
    intro u hu v hv
    have h₁ : Symp.form b (T.label v) = 0 := hv.2
    have h₂ : Symp.form (T.label u) b = 0 := (Symp.form_comm _ _).trans hu.2
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul,
      LinearMap.smul_apply, h₁, h₂, Symp.form_self, smul_zero, add_zero, zero_add,
      T.form u hu.1 v hv.1]

variable [DecidableEq A]

/-- A family is tracked when every nonzero observable is a Pauli
with the predicted label, up to its phase. -/
def Tracks (T : PauliPath δ A) (X : Pauli δ → H) : Prop :=
  ∀ P, X P = 0 ∨ P.toSymp ∈ T.live ∧
    ∃ Q : Pauli A, X P = toMatrix Q ∧ Q.toSymp = T.label P.toSymp

variable {T : PauliPath δ A} {X : Pauli δ → Matrix (A → F2) (A → F2) ℂ}

theorem Tracks.gate (hX : T.Tracks X) (g : CliffordGate A) (h : ℕ → D) :
    (T.rotate g.toPauliAut⁻¹).Tracks
      (fun P => parityPull [.gate g] h P.toSymp (X P)) := by
  intro P
  dsimp only
  rw [parityPull_unrecorded (m := [.gate g]) rfl]
  rcases hX P with hz | ⟨hv, Q, he, hl⟩
  · exact Or.inl (by rw [hz, map_zero])
  refine Or.inr ⟨hv, g.toPauliAut⁻¹ Q, by rw [he, pull_gate], ?_⟩
  exact PauliAut.toSymp_apply_congr _ (hl.trans (GenPauli.toSymp_ofSymp (T.label P.toSymp)).symm)

theorem Tracks.mpp (hX : T.Tracks X) {B : Pauli A} (hb : B.IsHermitian) (h : ℕ → D) :
    (T.measure B.toSymp (h 0)).Tracks
      (fun P => parityPull [.mpp B] h P.toSymp (X P)) := by
  intro P
  dsimp only
  rcases hX P with hz | ⟨hv, Q, he, hl⟩
  · exact Or.inl (by rw [hz, map_zero])
  rw [parityPull_mpp hb, he, ← map_mul, pull_measurement hb]
  split_ifs with hc
  · have hx (b : F2) : (B ^ b.val * Q).toSymp = b • B.toSymp + T.label P.toSymp := by
      rcases F2.eq_zero_or_eq_one b with h₀ | h₁
      · simp [h₀, hl]
      rw [h₁, ZMod.val_one, pow_one, GenPauli.toSymp_mul, hl, one_smul]
    rw [hx, Symp.form_comm, map_add, map_smul, Symp.form_self, smul_zero, zero_add] at hc
    exact Or.inr ⟨⟨hv, hc⟩, _, rfl, hx _⟩
  exact Or.inl rfl

/-- Simultaneous propagation of all tested Paulis and all their linear
record parities, through arbitrarily interleaved Clifford gates and
Hermitian Pauli measurements. -/
theorem Tracks.circuit (hX : T.Tracks X) {m : FlatCircuit A} (hm : m.MeasHermitian)
    (h : ℕ → D) :
    ∃ T' : PauliPath δ A, T'.Tracks (fun P => m.parityPull h P.toSymp (X P)) := by
  induction m generalizing h with
  | nil =>
    refine ⟨T, ?_⟩
    simp only [parityPull_unrecorded (m := []) rfl, pull_nil]
    exact hX
  | cons g m ih =>
    obtain ⟨hg, hm'⟩ := (measHermitian_append_iff [g] m).mp hm
    obtain ⟨T', ht⟩ := ih hm' (fun i => h (i + numMeas [g]))
    simp only [show g :: m = [g] ++ m from rfl, parityPull_append]
    cases g with
    | gate g => exact ⟨_, ht.gate g h⟩
    | mpp B => exact ⟨_, ht.mpp hg.1 h⟩

end PauliPath

end FlatCircuit

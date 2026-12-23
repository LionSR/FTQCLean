/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.QuantumPerturbation
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.SignedRotation

/-!
# Coherent rotations on every bank of the affine circuit

On an arbitrary subset of output wires, a physical device can apply
a superposition of the identity and the simultaneous X operator. Its
phase is imaginary. Each address has its own angle and choice of subset.
-/

open Matrix Finset
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open SupportedChannel SignedClock

noncomputable section

variable {I O : Type} [Fintype O] [DecidableEq O] (w : O → Bool)

def flipMatrix : Matrix (O → Bool) (O → Bool) ℂ :=
  Matrix.of fun y x => if y = flip w x then 1 else 0

theorem flip_unitary : (flipMatrix w)ᴴ * flipMatrix w = 1 := by
  have h : (KrausFamily.single (flipMatrix w)).IsTP := (flips w).tp
  rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single] at h

omit [DecidableEq O] in
theorem flip_adj : (flipMatrix w)ᴴ = flipMatrix w := by
  ext x y
  have he : y = flip w x ↔ x = flip w y := by
    constructor
    · rintro rfl
      exact ((flip_involutive w) _).symm
    · rintro rfl
      exact ((flip_involutive w) _).symm
  simp [flipMatrix, he]

def axis : Axis (O → Bool) where
  J := Complex.I • flipMatrix w
  skew := by
    rw [Matrix.conjTranspose_smul, flip_adj, Complex.star_def, Complex.conj_I, neg_smul]
  unitary := by
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, flip_unitary,
      smul_smul, Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

variable (q : Turn)

def rotator (u : Mode) : XNoise O where
  channel := q.channel (axis w) u
  tp := q.tp _ _
  commutes b := by
    intro i y x
    have he : flipMatrix w (flip b y) (flip b x) = flipMatrix w y x :=
      (flips w).commutes b () y x
    change q.rotation (axis w) u (flip b y) (flip b x) = q.rotation (axis w) u y x
    simp only [Turn.rotation, axis, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      (flip_involutive b).injective.eq_iff, he]

variable [Fintype I] [DecidableEq I]

theorem comparison (g : Gate I O) (d : Mode → Model)
    (hd : ∀ u, d u g = rotator w q u) :
    Response True q.sine (fun u => (active (d u) g (flag u)).channel) := by
  let K := (tagged g (garbage g) (garbage_injective g)).channel
  have he (u) (ρ : Matrix (I → Bool) (I → Bool) ℂ) :
      (active (d u) g (flag u)).channel.map ρ =
        ((q.channel (axis w) u).comp K).map ρ := by
    cases u
    · change K.map ρ = _
      rw [KrausFamily.map_comp, Turn.channel, Turn.ideal, KrausFamily.map_single]
      simp
    · change ((d .actual g).channel.comp K).map ρ = _
      rw [hd]; rfl
    · change ((d .plus g).channel.comp K).map ρ = _
      rw [hd]; rfl
    · change ((d .minus g).channel.comp K).map ρ = _
      rw [hd]; rfl
  intro i j y z
  simp only [he]
  exact ((Response.const False q.sine K).comp (q.response (axis w)) False.elim
    |>.extend (fun _ => trivial)) i j y z

/-- A per-gate choice of the rotated subset. -/
abbrev Mask := ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O],
  Gate I O → (O → Bool)

def all : Mask := fun {_ _} _ _ _ _ _ _ => true

variable {n m t r k : ℕ}

def rotations (angles : Sites n m t r → Turn) (bits : Sites n m t r → Mask) :
    Noise n m t r where
  scale i := (angles i).sine
  nonneg i := (angles i).nonneg
  device i u := fun {_ _} _ _ _ _ g => rotator (bits i g) (angles i) u
  compare i := by
    intro J L _ _ _ _ g
    exact comparison (bits i g) (angles i) g _ (fun _ => rfl)

/-- No probabilistic fault law and no perturbation-certificate premise.
The angle restriction is checked at the individual physical banks. -/
theorem rotations_threshold (hk : 0 < k) (hm : 4 * k < m)
    {p : Program n m t} (hp : Reversible p) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (t * n) ε
    0 < limit (width m) ∧ Budget k (min (ε / 2) (1 / 2)) r p ∧
    ∀ (angles : Sites n m t r → Turn) (bits : Sites n m t r → Mask),
      (∀ i, 2 * (angles i).sine ≤ limit (width m)) →
      ∀ (E : Type) [Fintype E] [DecidableEq E] (u : ℕ) (e : Fin u ≃ Data n m × E)
        (ρ : Matrix (Data n m × E) (Data n m × E) ℂ), ρ.PosSemidef → ρ.trace = 1 →
        traceNorm ((rotations angles bits).observe p e ρ (by omega) (fun _ => .actual) -
          joint e ρ (logical p)) ≤ ε := by
  have h := signed_threshold hk hm hp hε
  exact ⟨h.1, h.2.1, fun a b => h.2.2 (rotations a b)⟩

end

end FTQCLean.AharonovBenOr.Repetition.Quantum

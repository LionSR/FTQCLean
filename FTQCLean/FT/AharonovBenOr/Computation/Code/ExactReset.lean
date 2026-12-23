/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Logical

/-!
# Exact reference-preserving channel on correctable input sectors
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem recovery_channel (r : ℕ) {D : Device Q one S} (hd : D.IsTP)
    (hs : ∀ i, D.op i ∈ sector h.code k) :
    let z := h.recoveryRows r
    ∀ (F : Finset z.net.Live), F.card ≤ r → k + F.card ≤ q →
    ∀ d : z.Fault F, let K := z.operate (z.flags F) d
    ((logical h.code h.recovery).comp (K.comp D)).map =
      (KrausFamily.single (1 : Act Q one one)).map := by
  let _ : Nonempty Q := ⟨W.blank⟩
  intro z F hn hk d K
  refine line_agreement (fun _ => W.blank)
    (h.range.logical_tp.comp ((z.operate_tp _ d).comp hd)) (Coding.identity_tp _ _) 1
    (fun i => ?_) (fun _ => ⟨1, (one_smul _ _).symm⟩)
  exact h.corrects.logical_reads (show F.card ≤ q by omega) i.1 _
    (bridge_apply (h.physical_reset r F hn hk d i.2.1) (hs i.2.2))

theorem recovery_reference (r : ℕ) {D : Device Q one S} (hd : D.IsTP)
    (hs : ∀ i, D.op i ∈ sector h.code k) :
    let z := h.recoveryRows r
    ∀ (F : Finset z.net.Live), F.card ≤ r → k + F.card ≤ q →
    ∀ (d : z.Fault F) (ρ : Act Q (side one R) (side one R)),
    let K := z.operate (z.flags F) d
    withReference ((logical h.code h.recovery).comp (K.comp D)) ρ = ρ := by
  intro z F hn hk d ρ K
  rw [withReference, ← forward_product, h.recovery_channel r hd hs F hn hk d]
  have he : pullPair (KrausFamily.single (1 : Act Q one one)).map
      (KrausFamily.single (1 : Act Q R R)).map = LinearMap.id := by
    apply pull_ext
    intro M N
    simp only [pullPair_apply, KrausFamily.map_single, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, LinearMap.id_apply]
  rw [he, LinearMap.id_apply]

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

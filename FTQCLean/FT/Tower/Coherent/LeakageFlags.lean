/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.Leakage

/-!
# The flag model of leakage: an instance of `LeakyNoise`

This file shows that the hypotheses of `QCoh.LeakyNoise` are met by an explicit model in which
leakage happens and is removed, so that the leakage threshold of
`FTQCLean.FT.Tower.Coherent.Leakage` is not vacuous.

## The flag model

The bath `FlagBath D` has the basis `FlagIdx D`.
* Every qubit has a leakage flag (`true`: leaked).
* Every location has a record of the flags its LRUs removed.

On this bath:
* `noLeak` is the projection onto "no qubit leaked";
* `lru l` resets every flag and writes the old flags into the blank record of `l`
  (`lru_single`). It is a contraction (`norm_lru_le`).
* The ideal gate `extGate l` is the ideal location if no qubit is leaked, and does nothing at all
  otherwise (`extGate_leaked`). So without LRUs a location is not ideal on a leaked input.

## Results

* `QCoh.flagNoise D : LeakyNoise D (FlagBath D) 0 1`: every field of `LeakyNoise` holds, with
  `P = noLeak`, `Λ = lru` and `U = extGate`. Every location is the LRUs followed by the gate.
* `QCoh.flagNoise_leaked`: from leaked flags `f` and a blank record, the LRU-0-Rec applies the
  ideal Kraus operators of the location to the qubits. It leaves no qubit leaked and keeps `f` in
  its record. This is the content of `LeakyNoise.ideal_form` on a leaked input.
* `QCoh.leakEmbed`, `QCoh.norm_leakEmbed`: the qubit space `ℂ² ⊕ ℂ^ℓ` of Aliferis and Terhal, with
  `ℓ` leakage levels, embeds isometrically into a qubit with a flag:
  `|b⟩ ↦ |b⟩ ⊗ |∗⟩` and `|λ⟩ ↦ |0⟩ ⊗ |λ⟩`.
  * On the image, the non-leaked states are those with flag `∗`.
  * An ideal gate of Aliferis and Terhal preserves the computational space and acts there ideally.
    On the image it therefore acts ideally on flag `∗`, which is the hypothesis `LeakyNoise.gate`.
    This last step is stated, not proved.

## Not covered

* The instance is noiseless (`ε = 0`, one fine operation per location). Noisy instances add
  deviations of norm at most `ε` to the fine operations.
* No physical LRU circuit (teleportation) is built from gates.

Source: P. Aliferis and B. M. Terhal, quant-ph/0511065, Sections 2-3.
-/

open Finset Matrix

namespace QCoh

open CSSTower HTower STower CoherentTower

variable {Out : Type} (D : STower.Circuit Out)

/-- The basis of the bath of the flag model: a leakage flag for every qubit (`true`: leaked) and,
for every location, the record of the flags its LRUs removed. -/
abbrev FlagIdx : Type := (D.Q → Bool) × (D.L → D.Q → Bool)

/-- The bath of the flag model. -/
abbrev FlagBath : Type := EuclideanSpace ℂ (FlagIdx D)

variable {D}

/-- **No qubit leaked**: the projection onto the flags all `false`. -/
noncomputable def noLeak : FlagBath D →L[ℂ] FlagBath D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => if i.1 = 0 then v i else 0
      map_add' := fun x y => by
        ext i
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem noLeak_apply (v : FlagBath D) (i : FlagIdx D) :
    noLeak v i = if i.1 = 0 then v i else 0 := rfl

/-- **The ideal LRUs of the location `l`**: they reset every flag and write the old flags into the
record of `l`, if that record is still blank. -/
noncomputable def lru (l : D.L) : FlagBath D →L[ℂ] FlagBath D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i =>
        if i.1 = 0 then v (i.2 l, Function.update i.2 l 0) else 0
      map_add' := fun x y => by
        ext i
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem lru_apply (l : D.L) (v : FlagBath D) (i : FlagIdx D) :
    lru l v i = if i.1 = 0 then v (i.2 l, Function.update i.2 l 0) else 0 := rfl

theorem noLeak_comp_lru (l : D.L) : noLeak ∘L lru l = (lru l : FlagBath D →L[ℂ] FlagBath D) := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, noLeak_apply, lru_apply]
  split_ifs <;> simp

theorem noLeak_idem : noLeak ∘L noLeak = (noLeak : FlagBath D →L[ℂ] FlagBath D) := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, noLeak_apply]
  split_ifs <;> simp

/-- The LRUs are a contraction: distinct outputs come from distinct inputs. -/
theorem norm_lru_le (l : D.L) : ‖(lru l : FlagBath D →L[ℂ] FlagBath D)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hsq : ‖lru l v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let g : (D.L → D.Q → Bool) → FlagIdx D := fun r => (r l, Function.update r l 0)
    have hg : Function.Injective g := fun r r' h => by
      simp only [g, Prod.mk.injEq] at h
      funext k
      by_cases hk : k = l
      · subst hk
        exact h.1
      · have := congrFun h.2 k
        simpa [Function.update_of_ne hk] using this
    calc ∑ i, ‖lru l v i‖ ^ 2 = ∑ r, ‖v (g r)‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          rw [Fintype.sum_eq_single (0 : D.Q → Bool) fun f hf => by
            simp [lru_apply, hf]]
          simp [lru_apply, g]
      _ = ∑ i ∈ univ.image g, ‖v i‖ ^ 2 := by
          rw [sum_image fun r _ r' _ h => hg h]
      _ ≤ ∑ i, ‖v i‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- **The LRUs return a leaked qubit**: from the flags `f` and a blank record they produce no flag
and the record `f`. -/
theorem lru_single (l : D.L) (f : D.Q → Bool) :
    lru l (EuclideanSpace.single ((f, 0) : FlagIdx D) (1 : ℂ)) =
      EuclideanSpace.single ((0, Function.update (0 : D.L → D.Q → Bool) l f) : FlagIdx D) 1 := by
  ext ⟨f', r'⟩
  rw [lru_apply, PiLp.single_apply, PiLp.single_apply]
  by_cases hf' : f' = 0
  · subst hf'
    simp only [ite_true, Prod.mk.injEq, true_and]
    by_cases hr : r' = Function.update (0 : D.L → D.Q → Bool) l f
    · subst hr
      simp
    · rw [ite_eq_right hr, ite_eq_right]
      rintro ⟨h1, h2⟩
      apply hr
      funext k
      by_cases hk : k = l
      · subst hk
        simp [h1]
      · have := congrFun h2 k
        simpa [Function.update_of_ne hk] using this
  · simp [hf']

section Instance

/-- An operator on the bath has norm at most its norm on the bath. -/
theorem norm_bathOp_le {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (B : H →L[ℂ] H) :
    ‖(bathOp B : CoherentTower.Op (Cfg L Q) H)‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun Ψ => ?_
  have hsq : ‖bathOp B Ψ‖ ^ 2 ≤ (‖B‖ * ‖Ψ‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [bathOp_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **The ideal gate of the flag model** at the location `l`: the ideal location if no qubit is
leaked, nothing at all if some qubit is leaked. -/
noncomputable def extGate (l : D.L) : CoherentTower.Op (Cfg D.L D.Q) (FlagBath D) :=
  slotOp l (idealK D (l, opOf D l)) (fun _ => noLeak) + bathOp (1 - noLeak)

/-- The ideal gate acts ideally on non-leaked inputs. -/
theorem extGate_comp_noLeak (l : D.L) :
    extGate l ∘L bathOp noLeak = slotOp l (idealK D (l, opOf D l)) (fun _ => noLeak) := by
  have h1 : ((1 : FlagBath D →L[ℂ] FlagBath D) - noLeak) ∘L noLeak = 0 := by
    ext v i
    simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, PiLp.sub_apply,
      noLeak_apply, zero_apply, PiLp.zero_apply]
    split_ifs <;> simp
  have h2 : (bathOp 0 : CoherentTower.Op (Cfg D.L D.Q) (FlagBath D)) = 0 := by
    ext Ψ p
    simp [bathOp_apply]
  rw [extGate, ContinuousLinearMap.add_comp, slotOp_comp_bathOp, ← bathOp_comp, h1, h2, add_zero]
  simp only [noLeak_idem]

/-- **The fault-free LRU-0-Rec of the flag model**: the LRUs, then the gate. It is the ideal
location, with the LRUs acting on the bath. -/
theorem extGate_comp_lru (l : D.L) :
    extGate l ∘L bathOp (lru l) = slotOp l (idealK D (l, opOf D l)) (fun _ => lru l) := by
  rw [← noLeak_comp_lru l, bathOp_comp, ← ContinuousLinearMap.comp_assoc, extGate_comp_noLeak,
    slotOp_comp_bathOp, noLeak_comp_lru]

theorem norm_extGate_comp_lru_le (l : D.L) : ‖extGate l ∘L bathOp (lru l)‖ ≤ 1 := by
  rw [extGate_comp_lru]
  have h := slotOp_comp_bathOp (H := FlagBath D) l (idealK D (l, opOf D l))
    (fun _ => ContinuousLinearMap.id ℂ _) (lru l)
  simp only [ContinuousLinearMap.id_comp] at h
  rw [← h]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := norm_slotOp_le (H := FlagBath D) l (M := idealK D (l, opOf D l)) zero_le_one
    (sum_idealK_conj D _)
  rw [Real.sqrt_one] at h1
  have h2 := (norm_bathOp_le (L := D.L) (Q := D.Q) (lru l : FlagBath D →L[ℂ] FlagBath D)).trans
    (norm_lru_le l)
  nlinarith [norm_nonneg (slotOp (H := FlagBath D) l (idealK D (l, opOf D l))
    (fun _ => ContinuousLinearMap.id ℂ _)), norm_nonneg (bathOp (L := D.L) (Q := D.Q) (lru l))]

/-- **The flag model is leaky noise**: every location is an LRU-0-Rec with one fine operation (the
LRUs followed by the gate), here without faults (`ε = 0`). -/
noncomputable def flagNoise (D : STower.Circuit Out) : LeakyNoise D (FlagBath D) 0 1 where
  P _ := noLeak
  Λ := lru
  U := extGate
  n _ := 1
  n_le _ := le_rfl
  V l _ := extGate l ∘L bathOp (lru l)
  G l _ := extGate l ∘L bathOp (lru l)
  norm_V_le l _ := norm_extGate_comp_lru_le l
  norm_sub_le _ _ := by simp
  ideal_rec l := by
    rw [MultilinearMap.mkPiAlgebraFin_apply]
    simp
  lru l := noLeak_comp_lru l
  gate x hx := ⟨fun _ => noLeak, by rw [extGate_comp_noLeak, opOf_eq D hx]⟩
  local_fault x hx := ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    by simp⟩

/-- **The gate alone does nothing to a leaked input**: on a leaked qubit (flags `f ≠ 0`) the ideal
gate of the flag model is the identity, so without LRUs the location is not ideal. -/
theorem extGate_leaked (l : D.L) (s : D.L → Bool) (φ : (D.Q → F2) → ℂ) {f : D.Q → Bool}
    (hf : f ≠ 0) (r : D.L → D.Q → Bool) :
    extGate l (vec s φ (EuclideanSpace.single ((f, r) : FlagIdx D) (1 : ℂ))) =
      vec s φ (EuclideanSpace.single ((f, r) : FlagIdx D) (1 : ℂ)) := by
  have h0 : noLeak (EuclideanSpace.single ((f, r) : FlagIdx D) (1 : ℂ)) = 0 := by
    ext i
    rw [noLeak_apply, PiLp.single_apply]
    by_cases hi : i.1 = 0
    · rw [ite_eq_left hi, ite_eq_right fun h => hf (by rw [h] at hi; exact hi)]
      rfl
    · rw [ite_eq_right hi]
      rfl
  ext p
  simp only [extGate, add_apply, PiLp.add_apply, slotOp_apply,
    bathOp_apply, vec_apply, sub_apply, one_apply_eq_self]
  split_ifs <;> simp [h0]

/-- **The LRU-0-Rec returns a leaked input and applies the ideal location to it**: from the leaked
flags `f` and a blank record, the fault-free LRU-0-Rec of the flag model writes every outcome
`b` with the ideal Kraus operator, as the ideal location does, and leaves no qubit leaked, the
flags `f` being kept in the record of `l`. -/
theorem flagNoise_leaked (l : D.L) {s : D.L → Bool} (hs : s l = false) (φ : (D.Q → F2) → ℂ)
    (f : D.Q → Bool) :
    (flagNoise D).G l (0 : Fin 1) (vec s φ (EuclideanSpace.single ((f, 0) : FlagIdx D) (1 : ℂ))) =
      ∑ b, vec (Function.update s l b) (idealK D (l, opOf D l) b *ᵥ φ)
        (EuclideanSpace.single
          ((0, Function.update (0 : D.L → D.Q → Bool) l f) : FlagIdx D) 1) := by
  change (extGate l ∘L bathOp (lru l)) _ = _
  rw [extGate_comp_lru, slotOp_vec l _ _ hs, lru_single]

end Instance

/-! ## The direct-sum model embeds into the flag model -/

section Embed

variable (ℓ : ℕ)

/-- **The leaky qubit of Aliferis and Terhal in the flag model**: the space `ℂ² ⊕ ℂ^ℓ` of a qubit
with `ℓ` leakage levels maps to a qubit with a flag, `|b⟩ ↦ |b⟩ ⊗ |∗⟩` (`none`: not leaked) and
`|λ⟩ ↦ |0⟩ ⊗ |λ⟩`. -/
noncomputable def leakEmbed :
    EuclideanSpace ℂ (F2 ⊕ Fin ℓ) →ₗ[ℂ] EuclideanSpace ℂ (F2 × Option (Fin ℓ)) where
  toFun v := WithLp.toLp 2 fun i =>
    match i.2 with
    | none => v (Sum.inl i.1)
    | some k => if i.1 = 0 then v (Sum.inr k) else 0
  map_add' x y := by
    ext ⟨b, o⟩
    cases o with
    | none => simp
    | some k => simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    ext ⟨b, o⟩
    cases o with
    | none => simp
    | some k => simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- The embedding is an isometry. On its image the non-leaked states are those with flag `∗`, so an
ideal gate of Aliferis and Terhal, which preserves the computational space and acts there as the
ideal gate, acts on the image with flag `∗` as the ideal gate and leaves the flag `∗`; this is the
hypothesis `LeakyNoise.gate` with `P` the projection onto flag `∗`. -/
theorem norm_leakEmbed (v : EuclideanSpace ℂ (F2 ⊕ Fin ℓ)) : ‖leakEmbed ℓ v‖ = ‖v‖ := by
  have hsq : ‖leakEmbed ℓ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_sum_type]
    simp only [Fintype.sum_option]
    rw [sum_add_distrib]
    congr 1
    rw [Fintype.sum_eq_single (0 : F2) fun b hb => by
      simp [leakEmbed, hb]]
    simp [leakEmbed]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

end Embed

end QCoh

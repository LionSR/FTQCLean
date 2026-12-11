/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagCSSSched

/-!
# Flag error correction of stabilizer codes with generators of weight at most seven

A Pauli `p` of weight `w` is measured by a flag circuit with one controlled gate on every qubit of
its support, in any order, applying the single-qubit component of `p` on that qubit
(`PauliFrame.StabFlag.circOf`); the circuit measures `p` (`PauliFrame.StabFlag.circOf_pauli`).
With the schedule for its weight (`PauliFrame.CSSFlag.sched`), the block-restart protocol
corrects `t` faults on every stabilizer code with generators of weight at most seven and distance
at least `2 t + 1` (`PauliFrame.StabFlag.flagShorEC_isFTEC`,
`PauliFrame.StabFlag.stabCode_flagShorEC_isFTEC`). No CSS structure is needed: this covers the
XZZX surface code, whose weight-four checks mix `X` and `Z`; it corrects `m` faults at distance
`2 m + 1` (`PauliFrame.StabFlag.xzzxSurfaceCode_flagShorEC_isFTEC`).

## Main statements

* `PauliFrame.StabFlag.flagShorEC_isFTEC`: flag fault-tolerant error correction up to half the
  distance, for measured Paulis of weight at most seven spanning the stabilizer space.
* `PauliFrame.StabFlag.stabCode_flagShorEC_isFTEC`: the same for a stabilizer code given by
  generators.
* `PauliFrame.StabFlag.xzzxSurfaceCode_flagShorEC_isFTEC`: the XZZX surface code of distance
  `2 m + 1` corrects `m` faults.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

namespace StabFlag

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The support of `p`, in the order of an enumeration. -/
noncomputable def pos (p : Symp ι F2) (k : Fin (Symp.support p).card) : ι :=
  ((Symp.support p).equivFin.symm k : ι)

omit [DecidableEq ι] in
theorem pos_injective (p : Symp ι F2) : Function.Injective (pos p) := fun _ _ h =>
  (Symp.support p).equivFin.symm.injective (Subtype.ext h)

omit [DecidableEq ι] in
theorem pos_mem (p : Symp ι F2) (k : Fin (Symp.support p).card) : pos p k ∈ Symp.support p :=
  ((Symp.support p).equivFin.symm k).property

/-- The circuit measuring `p`: one controlled gate on every qubit of its support, applying the
component of `p` on that qubit. -/
noncomputable def circOf (p : Symp ι F2) : FlagCircuit ι (Symp.weight p) :=
  ⟨pos p, pos_injective p, Symp.mk (fun k => Symp.x p (pos p k)) (fun k => Symp.z p (pos p k))⟩

/-- **The circuit measures `p`.** -/
theorem circOf_pauli (p : Symp ι F2) : (circOf p).pauli = p := by
  have key : ∀ (f : Fin (Symp.support p).card → F2) (u : ι → F2),
      (∀ k, f k = u (pos p k)) → (∀ i, i ∉ Symp.support p → u i = 0) →
      ∀ i, ∑ k ∈ univ.filter (fun k => pos p k = i), f k = u i := by
    intro f u hf hu i
    by_cases hi : i ∈ Symp.support p
    · have hk : univ.filter (fun k => pos p k = i) = {(Symp.support p).equivFin ⟨i, hi⟩} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro rfl
          simp [pos]
        · rintro rfl
          simp [pos]
      rw [hk, sum_singleton, hf]
      simp [pos]
    · rw [hu i hi]
      exact sum_eq_zero fun k hk => absurd ((mem_filter.1 hk).2 ▸ pos_mem p k) hi
  apply Symp.ext_xz <;> funext i
  · exact key _ _ (fun k => rfl) (fun i hi => by
      simp only [Symp.mem_support, not_or, not_not] at hi
      exact hi.1) i
  · exact key _ _ (fun k => rfl) (fun i hi => by
      simp only [Symp.mem_support, not_or, not_not] at hi
      exact hi.2) i

/-- The flag gadget measuring `p`, with flags extended by zeros. -/
noncomputable def gadget (p : Symp ι F2) :=
  ((circOf p).schedGadget (CSSFlag.sched (Symp.weight p))).mapFlag extFlag

/-- The flagged errors of the circuit measuring `p`. -/
noncomputable def errors (p : Symp ι F2) (c : ℕ → F2) (v : ℕ) : Set (Symp ι F2) :=
  {h | ∃ c', extFlag c' = c ∧ h ∈ (circOf p).schedErrors (CSSFlag.sched (Symp.weight p)) c' v}

/-- **Flag fault-tolerant error correction up to half the distance with generators of weight at
most seven.** If the measured Paulis `g j`, `j < m`, of weight at most seven lie in the stabilizer
space and span it, and the distance is at least `2 t + 1`, measuring each with the schedule for
its weight, in blocks of `(t + 1)²` rounds and at most `t + 1` blocks, satisfies ECRP and ECCP for
`t` faults. -/
theorem flagShorEC_isFTEC {V : Submodule F2 (Symp ι F2)} (hV : V ≤ Symp.dual V) {m t : ℕ}
    (g : ℕ → Symp ι F2) (hw : ∀ j, Symp.weight (g j) ≤ 7) (hM : ∀ j, g j ∈ V)
    (hspan : Submodule.span F2 (Set.range fun j : Fin m => g j) = V)
    (hd : DistGE V (2 * t + 1)) :
    (flagShorEC (fun j => gadget (g j)) m g (fun j => errors (g j)) t ((t + 1) * (t + 1))
      (t + 1)).IsFTEC V t := by
  have h := mixed_flagShorEC_isFTEC hV (fun j => circOf (g j))
    (fun j => CSSFlag.sched (Symp.weight (g j))) (fun j => CSSFlag.sched_core (hw j))
    (fun j => (circOf_pauli (g j)).symm ▸ hM j)
    (by simpa only [circOf_pauli] using hspan) hd
  simp only [circOf_pauli] at h
  exact h

/-- **Flag fault-tolerant error correction of stabilizer codes with generators of weight at most
seven, up to half the distance.** Generator `j` is `M` at the element numbered `j`. -/
theorem stabCode_flagShorEC_isFTEC (S : StabCode ι) {κ : Type*} [Fintype κ] [Nonempty κ]
    {M : κ → Pauli ι} (hgen : S.IsGeneratedBy M) (hw : ∀ k, (M k).weight ≤ 7) {t : ℕ}
    (hd : ((2 * t + 1 : ℕ) : ℕ∞) ≤ S.distance) :
    (flagShorEC (fun j => gadget (M (CSSFlag.elem j)).toSymp) (Fintype.card κ)
      (fun j => (M (CSSFlag.elem j)).toSymp) (fun j => errors (M (CSSFlag.elem j)).toSymp) t
      ((t + 1) * (t + 1)) (t + 1)).IsFTEC S.hat t := by
  refine flagShorEC_isFTEC S.hat_le_dual (fun j => (M (CSSFlag.elem j)).toSymp)
    (fun j => hw _) (fun j => ?_) ?_ (StabCode.distGE_iff_symp.1 (StabCode.le_distance_iff.1 hd))
  · rw [hgen.hat_eq]
    exact Submodule.subset_span ⟨_, rfl⟩
  · rw [hgen.hat_eq]
    congr 1
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨Fintype.equivFin κ k, (Fintype.equivFin κ k).isLt⟩, by
        simp only [CSSFlag.elem_index]⟩

omit [DecidableEq ι] in
theorem weight_ofX (x : ι → F2) : (Pauli.ofX x : Pauli ι).weight = hammingNorm x := by
  rw [GenPauli.weight_eq_card_support, hammingNorm]
  exact congrArg Finset.card (Finset.ext fun i => by simp)

omit [DecidableEq ι] in
theorem weight_ofZ (z : ι → F2) : (Pauli.ofZ z : Pauli ι).weight = hammingNorm z := by
  rw [GenPauli.weight_eq_card_support, hammingNorm]
  exact congrArg Finset.card (Finset.ext fun i => by simp)

theorem xzzxGenerators_weight_le (m : ℕ)
    (k : (Fin (2 * m + 2) × Fin m) ⊕ (Fin (2 * m + 2) × Fin m)) :
    (xzzxGenerators m k).weight ≤ 4 := by
  rw [xzzxGenerators, checkerboardH, PauliAut.weight_hadamardOn]
  rcases k with k | k
  · rw [CSSCode.checkGenerators_inl, weight_ofX]
    exact rowWeightLe_rotHX m k
  · rw [CSSCode.checkGenerators_inr, weight_ofZ]
    exact rowWeightLe_rotHZ m k

/-- **The XZZX surface code of distance `2 m + 1` corrects `m` faults with flag circuits**: each
`XZZX` plaquette is measured with one flag, gates applying `X` or `Z` as the plaquette does, in
blocks of `(m + 1)²` rounds and at most `m + 1` blocks. -/
theorem xzzxSurfaceCode_flagShorEC_isFTEC (m : ℕ) [NeZero m] :
    (flagShorEC (fun j => gadget (xzzxGenerators m (CSSFlag.elem j)).toSymp)
      (2 * ((2 * m + 2) * m)) (fun j => (xzzxGenerators m (CSSFlag.elem j)).toSymp)
      (fun j => errors (xzzxGenerators m (CSSFlag.elem j)).toSymp) m ((m + 1) * (m + 1))
      (m + 1)).IsFTEC (xzzxSurfaceCode m).hat m := by
  have hm : 2 * ((2 * m + 2) * m) =
      Fintype.card ((Fin (2 * m + 2) × Fin m) ⊕ (Fin (2 * m + 2) × Fin m)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hm]
  exact stabCode_flagShorEC_isFTEC _ (xzzxSurfaceCode_isGeneratedBy m)
    (fun k => (xzzxGenerators_weight_le m k).trans (by norm_num))
    (by rw [xzzxSurfaceCode_distance]; norm_num)

end StabFlag

end PauliFrame

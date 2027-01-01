/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.ForcedAmplitudesMap
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.PeriodMemory

/-!
# The circuit of the memory with forced locations

`PeriodMemory.lean` composes the fault-path amplitudes of the seven noise periods of every round to
those of the whole circuit (`amplitudes_memory`). Here every round `t` has a set `F t` of
*forced* slots, where the noise may be of any strength (`ForcedAmplitudes`); on the other slots the
amplitudes are locally bounded with the rate `p`
(`docs/research/baths/quantum_dephasing_bath.md`, route B).

* `ForcedPeriodNoise L E p F`: the operators of the periods of a round with forced slots `F`.
* `forcedAmplitudes_memory`: **the amplitudes of the fault paths of the circuit, with the forced
  locations `{(t, s) | s ∈ F t}`.**
-/

open Finset Matrix SignedNoise LocalFamilies BathFamilies BathAmplitudes PeriodAmplitudes
open scoped Kronecker

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot prepK readK matchK memoryOperator dataOperator recordEquiv)

variable {L T : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- **The noise of a round with the forced slots `F`**: for every period its operator on qubits and
environment, and the amplitudes of its fault paths, with forced faults at the slots of `F`. -/
structure ForcedPeriodNoise (L : ℕ) (E : Type) [Fintype E] (p : ℝ) (F : Finset (Slot L)) where
  /-- the operators of the periods `0, …, 5` -/
  U : ℕ → Matrix (Bits L × E) (Bits L × E) ℂ
  /-- the operator of the last period, for the data qubits -/
  D : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ
  /-- the amplitudes of the fault paths of the periods `0, …, 5` -/
  pathU : ℕ → Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ
  /-- the amplitudes of the fault paths of the last period -/
  pathD : Finset (Slot L) → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ
  amplitudes : ∀ k < 6, ForcedAmplitudes (R := Unit) (stepSet L k \ F) (stepSet L k ∩ F) p
    (fun Φ _ => pathU k Φ) (fun _ => U k) fun _ => layerOp k
  amplitudes_data : ForcedAmplitudes (R := Unit) (stepSet L 6 \ F) (stepSet L 6 ∩ F) p
    (fun Φ _ => pathD Φ) (fun _ => D) fun _ => idleOp

section Compose

variable {S X R : Type} [DecidableEq S] [Zero X] [DecidableEq X] [Fintype R] {n m l : Type}
  [Fintype n] [Fintype m] [Fintype l] {A F A' F' : Finset S} {p : ℝ}

omit [DecidableEq E] in
theorem forced_unit_mul (hd : Disjoint (A ∪ F) (A' ∪ F'))
    {K : Finset S → Matrix (n × E) (m × E) ℂ} {W : Matrix (n × E) (m × E) ℂ}
    {f : (S → X → ℂ) → Matrix n m ℂ}
    {K' : Finset S → R → Matrix (m × E) (l × E) ℂ} {W' : R → Matrix (m × E) (l × E) ℂ}
    {g : R → (S → X → ℂ) → Matrix m l ℂ}
    (h : ForcedAmplitudes (R := Unit) A F p (fun Φ _ => K Φ) (fun _ => W) fun _ => f)
    (h' : ForcedAmplitudes A' F' p K' W' g) :
    ForcedAmplitudes (A ∪ A') (F ∪ F') p (fun Φ r => K Φ * K' Φ r) (fun r => W * W' r)
      fun r v => f v * g r v :=
  (h.mul hd h').reindex (Equiv.punitProd R).symm

omit [DecidableEq E] in
theorem forced_mul_unit (hd : Disjoint (A ∪ F) (A' ∪ F'))
    {K : Finset S → R → Matrix (n × E) (m × E) ℂ} {W : R → Matrix (n × E) (m × E) ℂ}
    {f : R → (S → X → ℂ) → Matrix n m ℂ}
    {K' : Finset S → Matrix (m × E) (l × E) ℂ} {W' : Matrix (m × E) (l × E) ℂ}
    {g : (S → X → ℂ) → Matrix m l ℂ} (h : ForcedAmplitudes A F p K W f)
    (h' : ForcedAmplitudes (R := Unit) A' F' p (fun Φ _ => K' Φ) (fun _ => W') fun _ => g) :
    ForcedAmplitudes (A ∪ A') (F ∪ F') p (fun Φ r => K Φ r * K' Φ) (fun r => W r * W')
      fun r v => f r v * g v :=
  (h.mul hd h').reindex (Equiv.prodPUnit R).symm

end Compose

/-- The sets of a period, split by `F`. -/
theorem stepSet_union_before (k : ℕ) (F : Finset (Slot L)) :
    (stepSet L k \ F ∪ before L k \ F = before L (k + 1) \ F) ∧
      (stepSet L k ∩ F ∪ before L k ∩ F = before L (k + 1) ∩ F) := by
  rw [← before_succ, ← union_sdiff_distrib, ← union_inter_distrib_right]
  exact ⟨rfl, rfl⟩

theorem disjoint_stepSet_before (k : ℕ) (F : Finset (Slot L)) :
    Disjoint (stepSet L k \ F ∪ stepSet L k ∩ F) (before L k \ F ∪ before L k ∩ F) := by
  rw [sdiff_union_inter, sdiff_union_inter]
  exact disjoint_before k

omit [DecidableEq E] in
theorem forced_period {p : ℝ} {k : ℕ} {F : Finset (Slot L)}
    {U : Matrix (Bits L × E) (Bits L × E) ℂ}
    {V : Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ}
    (hU : ForcedAmplitudes (X := Label) (R := Unit) (stepSet L k \ F) (stepSet L k ∩ F) p
      (fun Φ _ => V Φ) (fun _ => U) fun _ => layerOp k)
    {K : Finset (Slot L) → Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ}
    {W : Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ}
    {f : (Slot L → Coef) → Matrix (Bits L) (Toric.Edge L → F2) ℂ}
    (h : ForcedAmplitudes (R := Unit) (before L k \ F) (before L k ∩ F) p (fun Φ _ => K Φ)
      (fun _ => W) fun _ => f) :
    ForcedAmplitudes (R := Unit) (before L (k + 1) \ F) (before L (k + 1) ∩ F) p
      (fun Φ _ => V Φ * K Φ) (fun _ => U * W) fun _ v => layerOp k v * f v := by
  obtain ⟨e1, e2⟩ := stepSet_union_before k F
  rw [← e1, ← e2]
  exact forced_unit_mul (disjoint_stepSet_before k F) hU h

theorem forced_match {p : ℝ} {A F : Finset (Slot L)} (d)
    {K : Finset (Slot L) → Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ}
    {W : Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ}
    {f : (Slot L → Coef) → Matrix (Bits L) (Toric.Edge L → F2) ℂ}
    (h : ForcedAmplitudes (R := Unit) A F p (fun Φ _ => K Φ) (fun _ => W) fun _ => f) :
    ForcedAmplitudes (R := Unit) A F p (fun Φ _ => onSystem E (matchK L d) * K Φ)
      (fun _ => onSystem E (matchK L d) * W) fun _ v => matchK L d * f v := by
  have h0 := (amplitudes_const (S := Slot L) (X := Label) (E := E) (R := Unit) p
    (C := fun _ => matchK L d) (by simpa using isometry_matchK d)).toForced
  have h1 := forced_unit_mul (by simp) h0 h
  rwa [empty_union, empty_union] at h1

theorem forced_round {p : ℝ} {F : Finset (Slot L)} (N : ForcedPeriodNoise L E p F) :
    ForcedAmplitudes (univ \ F) F p
      (fun Φ => periodRound (fun k => N.pathU k Φ) (N.pathD Φ)) (periodRound N.U N.D)
        fun r v => noisyRound v r := by
  have h0 : ForcedAmplitudes (R := Unit) (before L 0 \ F) (before L 0 ∩ F) p
      (fun _ _ => onSystem E (prepK L)) (fun _ => onSystem E (prepK L))
        fun _ (_ : Slot L → Coef) => prepK L := by
    rw [before_zero, empty_sdiff, empty_inter]
    exact (amplitudes_const (S := Slot L) (X := Label) (E := E) (R := Unit) p
      (C := fun _ => prepK L) (by simpa using isometry_prepK)).toForced
  have h1 := forced_period (N.amplitudes 5 (by norm_num)) <|
    forced_period (N.amplitudes 4 (by norm_num)) <| forced_match .west <|
    forced_period (N.amplitudes 3 (by norm_num)) <| forced_match .south <|
    forced_period (N.amplitudes 2 (by norm_num)) <| forced_match .north <|
    forced_period (N.amplitudes 1 (by norm_num)) <| forced_match .east <|
    forced_period (N.amplitudes 0 (by norm_num)) h0
  have h2 := forced_mul_unit (by simp)
    (amplitudes_const (S := Slot L) (X := Label) (E := E) p (complete_readK (L := L))).toForced
    h1
  rw [empty_union, empty_union] at h2
  have h3 := forced_unit_mul (disjoint_stepSet_before 6 F) N.amplitudes_data h2
  obtain ⟨e1, e2⟩ := stepSet_union_before 6 F
  rw [e1, e2, before_seven, univ_inter] at h3
  exact h3

/-- The forced locations of the circuit. -/
def forcedLocs (F : Fin T → Finset (Slot L)) : Finset (Fin T × Slot L) :=
  univ.filter fun l => l.2 ∈ F l.1

/-- **The amplitudes of the fault paths of the circuit with forced slots.** -/
theorem forcedAmplitudes_memory {p : ℝ} {F : Fin T → Finset (Slot L)}
    (N : (t : Fin T) → ForcedPeriodNoise L E p (F t)) :
    ∃ K : Finset (Fin T × Slot L) → (Fin (T + 1) → Anc L → F2) →
        Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ,
      ForcedAmplitudes (univ \ forcedLocs F) (forcedLocs F) p K
        (periodMemory (fun t => (N t).U) fun t => (N t).D)
        fun rs v => noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs) := by
  classical
  induction T with
  | zero =>
    have h := ((amplitudes_const (S := Fin 0 × Slot L) (X := Label) (E := E) p
      (complete_dataOperator (L := L))).toForced).reindex (Equiv.funUnique (Fin 1) (Anc L → F2))
    have hu : (univ : Finset (Fin 0 × Slot L)) = ∅ := by ext ⟨t, _⟩; exact t.elim0
    have hF : forcedLocs F = ∅ := by rw [forcedLocs, hu, filter_empty]
    rw [hF, hu, empty_sdiff]
    exact ⟨_, h⟩
  | succ T ih =>
    obtain ⟨K, hK⟩ := ih fun t => N t.succ
    let i₁ : Fin T × Slot L → Fin (T + 1) × Slot L := fun l => (l.1.succ, l.2)
    let i₀ : Slot L → Fin (T + 1) × Slot L := fun s => (0, s)
    have hi₁ : Function.Injective i₁ := fun a b h => by
      obtain ⟨h4, h5⟩ := Prod.mk.inj h
      exact Prod.ext (Fin.succ_injective _ h4) h5
    have hi₀ : Function.Injective i₀ := fun a b h => (Prod.mk.inj h).2
    have hd : Disjoint ((univ \ forcedLocs fun t => F t.succ).image i₁ ∪
        (forcedLocs fun t => F t.succ).image i₁) ((univ \ F 0).image i₀ ∪ (F 0).image i₀) := by
      refine Finset.disjoint_left.2 fun x h h' => ?_
      have h1 : ∃ l : Fin T × Slot L, i₁ l = x := by
        rcases mem_union.1 h with h | h <;> obtain ⟨l, -, e⟩ := mem_image.1 h <;> exact ⟨l, e⟩
      have h2 : ∃ s, i₀ s = x := by
        rcases mem_union.1 h' with h | h <;> obtain ⟨s, -, e⟩ := mem_image.1 h <;> exact ⟨s, e⟩
      obtain ⟨l, rfl⟩ := h1
      obtain ⟨s, e⟩ := h2
      exact Fin.succ_ne_zero _ (Prod.mk.inj e).1.symm
    have hA : (univ \ forcedLocs fun t => F t.succ).image i₁ ∪ (univ \ F 0).image i₀ =
        univ \ forcedLocs F := by
      ext ⟨t, s⟩
      simp only [mem_union, mem_image, mem_sdiff, mem_univ, true_and, forcedLocs, mem_filter,
        i₁, i₀, Prod.mk.injEq]
      refine Fin.cases ?_ (fun t => ?_) t
      · simp [Fin.succ_ne_zero]
      · simp only [Fin.succ_inj, (Fin.succ_ne_zero t).symm, false_and]
        simp
    have hF : (forcedLocs fun t => F t.succ).image i₁ ∪ (F 0).image i₀ = forcedLocs F := by
      ext ⟨t, s⟩
      simp only [mem_union, mem_image, mem_univ, true_and, forcedLocs, mem_filter, i₁, i₀,
        Prod.mk.injEq]
      refine Fin.cases ?_ (fun t => ?_) t
      · simp [Fin.succ_ne_zero]
      · simp only [Fin.succ_inj, (Fin.succ_ne_zero t).symm, false_and]
        simp
    have h := ((hK.map hi₁).mul hd ((forced_round (N 0)).map hi₀)).reindex
      ((Fin.consEquiv fun _ => Anc L → F2).symm.trans (Equiv.prodComm _ _))
    rw [hA, hF] at h
    have hf : (fun (rs : Fin (T + 2) → Anc L → F2) (v : Fin (T + 1) × Slot L → Coef) =>
        noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs)) = fun rs v =>
          noisyMemory (List.ofFn fun t s => v (i₁ (t, s))) (List.ofFn fun t => rs t.succ) *
            noisyRound (fun s => v (i₀ s)) (rs 0) := by
      funext rs v
      rw [List.ofFn_succ, show List.ofFn rs = rs 0 :: List.ofFn fun t => rs t.succ from
        List.ofFn_succ]
      rfl
    rw [hf]
    exact ⟨_, h⟩

end LocalDecoder.Sweep.Circuit

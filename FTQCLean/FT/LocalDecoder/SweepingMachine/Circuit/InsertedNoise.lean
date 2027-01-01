/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.ForcedMemory
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.DephasingPeriods

/-!
# Noise with inserted Paulis

The two-sided expansion of a bath with non-commuting couplings (`docs/research/
noncommuting_bath_proof.md`, Lemma 4) inserts Paulis `Z` at the locations of pair faults, on the
ket and on the bra. This file checks that the fault paths keep their form: the components of the
circuit with insertions are those of `forcedAmplitudes_memory`, indexed by the same unforced
locations, with the inserted locations added to the span of the faults only.

* `wirePauli_mem_faultSpan`: a Pauli at a slot of period `k` is a fault at that slot.
* `ForcedAmplitudes.mul_pauli`: **inserting a Pauli after a period** keeps the amplitudes, with the
  slot added to the forced faults of the span and the same index set.
* `InsPeriodNoise`: the noise of a round whose span has forced faults `G ⊇` the forced slots `F`.
* `InsPeriodNoise.insert`: the noise with one more inserted Pauli.
* `insAmplitudes_memory`: **the amplitudes of the circuit with inserted Paulis**: indexed by the
  locations outside `F`, with faults in the span of `Φ ∪ G`.
-/

open Finset Matrix LocalFamilies BathFamilies BathAmplitudes PeriodAmplitudes PeriodHamiltonian
open scoped Kronecker

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot prepK readK matchK dataOperator recordEquiv)

variable {L T : ℕ} {E : Type} [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- **A Pauli at a slot of period `k` is a fault at that slot.** -/
theorem wirePauli_mem_faultSpan {k : ℕ} {s : Slot L} (hs : stepOf s = k) (a : Label) :
    onSystem E (Pauli.toMatrix (wirePauli s a)) ∈ faultSpan E (layerOp k) {s} := by
  have h := mem_faultSpan (E := E) (f := layerOp k) (Φ := {s})
    (ω := (Pi.single s a : Slot L → Label)) (fun s' hs' => Pi.single_eq_of_ne
      (fun e => hs' (mem_singleton.2 e)) _) 1
  have e : layerOp k (basis (Pi.single s a)) = Pauli.toMatrix (wirePauli s a) := by
    change listOp wirePauli (fun s => stepOf s = k) (slots L) _ = _
    rw [listOp_basis, listPauli_single isLabelling_wirePauli slots_nodup
      (by rw [← List.mem_toFinset, slots_toFinset]; exact mem_univ _) hs]
  rw [e] at h
  exact h

/-- **Inserting a Pauli after a period** keeps the amplitudes. The index set `A` is unchanged; the
slot is added to the forced faults of the span. -/
theorem ForcedAmplitudes.mul_pauli {k : ℕ} {A F : Finset (Slot L)} {p : ℝ}
    {K : Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ}
    {W : Matrix (Bits L × E) (Bits L × E) ℂ}
    (h : ForcedAmplitudes (X := Label) (R := Unit) A F p (fun Φ _ => K Φ) (fun _ => W)
      fun _ => layerOp k)
    {s : Slot L} (hs : stepOf s = k) (a : Label) :
    ForcedAmplitudes (X := Label) (R := Unit) A (F ∪ {s}) p
      (fun Φ _ => K Φ * onSystem E (Pauli.toMatrix (wirePauli s a)))
      (fun _ => W * onSystem E (Pauli.toMatrix (wirePauli s a))) fun _ => layerOp k := by
  set P := onSystem E (Pauli.toMatrix (wirePauli s a))
  have hP : ∀ x, (star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)).re = (star x ⬝ᵥ x).re := by
    intro x
    have hU := (Unitary.mem_iff.1 (Pauli.toMatrix_mem_unitaryGroup (wirePauli s a))).1
    rw [star_eq_conjTranspose] at hU
    have h' := preserves_of_complete (E := E) (R := Unit)
      (K := fun _ => Pauli.toMatrix (wirePauli s a)) (by simpa using hU) x
    rw [nsq_unit] at h'
    exact h'
  refine ⟨fun r v v' hv => h.depends r v v' fun s' hs' =>
      hv s' (union_subset_union_right subset_union_left hs'),
    fun Φ => funext fun _ => by rw [congrFun (h.inter Φ) ()], fun Φ r => ?_,
    fun Q hQ => ⟨(h.bounded Q hQ).1, fun x => ?_⟩, fun r => ?_, fun x => ?_⟩
  · have h1 := faultSpan_mono (E := E) (f := layerOp k)
      (show Φ ∩ A ∪ F ⊆ Φ ∩ A ∪ (F ∪ {s}) from union_subset_union_right subset_union_left)
      (h.mem Φ r)
    have h2 := faultSpan_mono (E := E) (f := layerOp k)
      (show ({s} : Finset (Slot L)) ⊆ Φ ∩ A ∪ (F ∪ {s}) from
        subset_union_right.trans subset_union_right) (wirePauli_mem_faultSpan hs a)
    exact (mem_spanAlgebra (hP := isLabelling_wirePauli) (q := fun s => stepOf s = k)
      (ls := slots L)).1 (Subalgebra.mul_mem _ h1 h2)
  · have h1 := (h.bounded Q hQ).2 (P *ᵥ x)
    rw [hP x] at h1
    simpa only [← sum_mul, ← mulVec_mulVec] using h1
  · rw [← sum_mul, h.total r]
  · have h1 := h.preserves (P *ᵥ x)
    rw [hP x] at h1
    simpa only [← mulVec_mulVec] using h1

/-- **The noise of a round with inserted Paulis**: the amplitudes of each period are indexed by
its slots outside `F`, with forced faults of the span at its slots in `G`. -/
structure InsPeriodNoise (L : ℕ) (E : Type) [Fintype E] (p : ℝ) (F G : Finset (Slot L)) where
  /-- the operators of the periods `0, …, 5` -/
  U : ℕ → Matrix (Bits L × E) (Bits L × E) ℂ
  /-- the operator of the last period -/
  D : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ
  /-- the amplitudes of the periods `0, …, 5` -/
  pathU : ℕ → Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ
  /-- the amplitudes of the last period -/
  pathD : Finset (Slot L) → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ
  amplitudes : ∀ k < 6, ForcedAmplitudes (R := Unit) (stepSet L k \ F) (stepSet L k ∩ G) p
    (fun Φ _ => pathU k Φ) (fun _ => U k) fun _ => layerOp k
  amplitudes_data : ForcedAmplitudes (R := Unit) (stepSet L 6 \ F) (stepSet L 6 ∩ G) p
    (fun Φ _ => pathD Φ) (fun _ => D) fun _ => idleOp

/-- The noise without insertions. -/
def ForcedPeriodNoise.toIns {p : ℝ} {F : Finset (Slot L)} (N : ForcedPeriodNoise L E p F) :
    InsPeriodNoise L E p F F :=
  ⟨N.U, N.D, N.pathU, N.pathD, N.amplitudes, N.amplitudes_data⟩

theorem mem_stepSet_stepOf (s : Slot L) : s ∈ stepSet L (stepOf s) :=
  mem_filter.2 ⟨by rw [slots_toFinset]; exact mem_univ _, rfl⟩

/-- **The noise with one more inserted Pauli**, after the period of the slot `s`. -/
noncomputable def InsPeriodNoise.insert {p : ℝ} {F G : Finset (Slot L)}
    (N : InsPeriodNoise L E p F G) {s : Slot L} (hs : stepOf s < 6) (a : Label) :
    InsPeriodNoise L E p F (G ∪ {s}) where
  U k := if k = stepOf s then N.U k * onSystem E (Pauli.toMatrix (wirePauli s a)) else N.U k
  D := N.D
  pathU k Φ := if k = stepOf s then N.pathU k Φ * onSystem E (Pauli.toMatrix (wirePauli s a))
    else N.pathU k Φ
  pathD := N.pathD
  amplitudes k hk := by
    by_cases e : k = stepOf s
    · subst e
      simp only [↓reduceIte]
      have h := ForcedAmplitudes.mul_pauli (N.amplitudes _ hk) rfl a
      have e2 : stepSet L (stepOf s) ∩ (G ∪ {s}) = stepSet L (stepOf s) ∩ G ∪ {s} := by
        rw [inter_union_distrib_left, inter_singleton_of_mem (mem_stepSet_stepOf s)]
      rw [e2]
      exact h
    · simp only [e, ↓reduceIte]
      have e2 : stepSet L k ∩ (G ∪ {s}) = stepSet L k ∩ G := by
        rw [inter_union_distrib_left, inter_singleton_of_notMem fun h => e (mem_filter.1 h).2.symm,
          union_empty]
      rw [e2]
      exact N.amplitudes k hk
  amplitudes_data := by
    have e2 : stepSet L 6 ∩ (G ∪ {s}) = stepSet L 6 ∩ G := by
      rw [inter_union_distrib_left, inter_singleton_of_notMem fun h => by
        have := (mem_filter.1 h).2; omega, union_empty]
    rw [e2]
    exact N.amplitudes_data

theorem disjoint_stepSet_before' (k : ℕ) (F G : Finset (Slot L)) :
    Disjoint (stepSet L k \ F ∪ stepSet L k ∩ G) (before L k \ F ∪ before L k ∩ G) :=
  (disjoint_before k).mono (union_subset sdiff_subset inter_subset_left)
    (union_subset sdiff_subset inter_subset_left)

omit [DecidableEq E] in
theorem ins_period {p : ℝ} {k : ℕ} {F G : Finset (Slot L)}
    {U : Matrix (Bits L × E) (Bits L × E) ℂ}
    {V : Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ}
    (hU : ForcedAmplitudes (X := Label) (R := Unit) (stepSet L k \ F) (stepSet L k ∩ G) p
      (fun Φ _ => V Φ) (fun _ => U) fun _ => layerOp k)
    {K : Finset (Slot L) → Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ}
    {W : Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ}
    {f : (Slot L → Coef) → Matrix (Bits L) (Toric.Edge L → F2) ℂ}
    (h : ForcedAmplitudes (R := Unit) (before L k \ F) (before L k ∩ G) p (fun Φ _ => K Φ)
      (fun _ => W) fun _ => f) :
    ForcedAmplitudes (R := Unit) (before L (k + 1) \ F) (before L (k + 1) ∩ G) p
      (fun Φ _ => V Φ * K Φ) (fun _ => U * W) fun _ v => layerOp k v * f v := by
  rw [← (stepSet_union_before k F).1, ← (stepSet_union_before k G).2]
  exact forced_unit_mul (disjoint_stepSet_before' k F G) hU h

theorem ins_round {p : ℝ} {F G : Finset (Slot L)} (N : InsPeriodNoise L E p F G) :
    ForcedAmplitudes (univ \ F) G p
      (fun Φ => periodRound (fun k => N.pathU k Φ) (N.pathD Φ)) (periodRound N.U N.D)
        fun r v => noisyRound v r := by
  have h0 : ForcedAmplitudes (R := Unit) (before L 0 \ F) (before L 0 ∩ G) p
      (fun _ _ => onSystem E (prepK L)) (fun _ => onSystem E (prepK L))
        fun _ (_ : Slot L → Coef) => prepK L := by
    rw [before_zero, empty_sdiff, empty_inter]
    exact (amplitudes_const (S := Slot L) (X := Label) (E := E) (R := Unit) p
      (C := fun _ => prepK L) (by simpa using isometry_prepK)).toForced
  have h1 := ins_period (N.amplitudes 5 (by norm_num)) <|
    ins_period (N.amplitudes 4 (by norm_num)) <| forced_match .west <|
    ins_period (N.amplitudes 3 (by norm_num)) <| forced_match .south <|
    ins_period (N.amplitudes 2 (by norm_num)) <| forced_match .north <|
    ins_period (N.amplitudes 1 (by norm_num)) <| forced_match .east <|
    ins_period (N.amplitudes 0 (by norm_num)) h0
  have h2 := forced_mul_unit (by simp)
    (amplitudes_const (S := Slot L) (X := Label) (E := E) p (complete_readK (L := L))).toForced
    h1
  rw [empty_union, empty_union] at h2
  have h3 := forced_unit_mul (disjoint_stepSet_before' 6 F G) N.amplitudes_data h2
  rw [(stepSet_union_before 6 F).1, (stepSet_union_before 6 G).2, before_seven, univ_inter] at h3
  exact h3

/-- **The amplitudes of the circuit with inserted Paulis**: indexed by the locations outside the
forced locations of `F`, with their faults in the span of `Φ` and the locations of `G`. -/
theorem insAmplitudes_memory {p : ℝ} {F G : Fin T → Finset (Slot L)}
    (N : (t : Fin T) → InsPeriodNoise L E p (F t) (G t)) :
    ∃ K : Finset (Fin T × Slot L) → (Fin (T + 1) → Anc L → F2) →
        Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ,
      ForcedAmplitudes (univ \ forcedLocs F) (forcedLocs G) p K
        (periodMemory (fun t => (N t).U) fun t => (N t).D)
        fun rs v => noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs) := by
  classical
  induction T with
  | zero =>
    have h := ((amplitudes_const (S := Fin 0 × Slot L) (X := Label) (E := E) p
      (complete_dataOperator (L := L))).toForced).reindex (Equiv.funUnique (Fin 1) (Anc L → F2))
    have hu : (univ : Finset (Fin 0 × Slot L)) = ∅ := by ext ⟨t, _⟩; exact t.elim0
    have hF : forcedLocs G = ∅ := by rw [forcedLocs, hu, filter_empty]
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
        (forcedLocs fun t => G t.succ).image i₁) ((univ \ F 0).image i₀ ∪ (G 0).image i₀) := by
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
    have hF : (forcedLocs fun t => G t.succ).image i₁ ∪ (G 0).image i₀ = forcedLocs G := by
      ext ⟨t, s⟩
      simp only [mem_union, mem_image, mem_univ, true_and, forcedLocs, mem_filter, i₁, i₀,
        Prod.mk.injEq]
      refine Fin.cases ?_ (fun t => ?_) t
      · simp [Fin.succ_ne_zero]
      · simp only [Fin.succ_inj, (Fin.succ_ne_zero t).symm, false_and]
        simp
    have h := ((hK.map hi₁).mul hd ((ins_round (N 0)).map hi₀)).reindex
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

/-- **The components of the fault paths of the circuit with inserted Paulis**: the circuit of the
components of the periods, for the slices of `Φ` in every round. -/
noncomputable def insPaths : ∀ {T : ℕ} {p : ℝ} {F G : Fin T → Finset (Slot L)},
    ((t : Fin T) → InsPeriodNoise L E p (F t) (G t)) → Finset (Fin T × Slot L) →
    (Fin (T + 1) → Anc L → F2) → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ
  | 0, _, _, _, _, _, rs => onSystem E (dataOperator ((recordEquiv L).symm (rs 0)))
  | _ + 1, _, _, _, N, Φ, rs =>
    insPaths (fun t => N t.succ) (univ.filter fun l => (l.1.succ, l.2) ∈ Φ) (fun t => rs t.succ) *
      periodRound (fun k => (N 0).pathU k (univ.filter fun s => (0, s) ∈ Φ))
        ((N 0).pathD (univ.filter fun s => (0, s) ∈ Φ)) (rs 0)

/-- **The amplitudes of the circuit with inserted Paulis, explicitly**: the component of the fault
path `Φ` is the circuit of the components of the periods for the slices of `Φ` (`insPaths`). -/
theorem insPaths_amplitudes {p : ℝ} {F G : Fin T → Finset (Slot L)}
    (N : (t : Fin T) → InsPeriodNoise L E p (F t) (G t)) :
      ForcedAmplitudes (univ \ forcedLocs F) (forcedLocs G) p (insPaths N)
        (periodMemory (fun t => (N t).U) fun t => (N t).D)
        fun rs v => noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs) := by
  classical
  induction T with
  | zero =>
    have h := ((amplitudes_const (S := Fin 0 × Slot L) (X := Label) (E := E) p
      (complete_dataOperator (L := L))).toForced).reindex (Equiv.funUnique (Fin 1) (Anc L → F2))
    have hu : (univ : Finset (Fin 0 × Slot L)) = ∅ := by ext ⟨t, _⟩; exact t.elim0
    have hF : forcedLocs G = ∅ := by rw [forcedLocs, hu, filter_empty]
    rw [hF, hu, empty_sdiff]
    exact h
  | succ T ih =>
    have hK := ih fun t => N t.succ
    let i₁ : Fin T × Slot L → Fin (T + 1) × Slot L := fun l => (l.1.succ, l.2)
    let i₀ : Slot L → Fin (T + 1) × Slot L := fun s => (0, s)
    have hi₁ : Function.Injective i₁ := fun a b h => by
      obtain ⟨h4, h5⟩ := Prod.mk.inj h
      exact Prod.ext (Fin.succ_injective _ h4) h5
    have hi₀ : Function.Injective i₀ := fun a b h => (Prod.mk.inj h).2
    have hd : Disjoint ((univ \ forcedLocs fun t => F t.succ).image i₁ ∪
        (forcedLocs fun t => G t.succ).image i₁) ((univ \ F 0).image i₀ ∪ (G 0).image i₀) := by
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
    have hF : (forcedLocs fun t => G t.succ).image i₁ ∪ (G 0).image i₀ = forcedLocs G := by
      ext ⟨t, s⟩
      simp only [mem_union, mem_image, mem_univ, true_and, forcedLocs, mem_filter, i₁, i₀,
        Prod.mk.injEq]
      refine Fin.cases ?_ (fun t => ?_) t
      · simp [Fin.succ_ne_zero]
      · simp only [Fin.succ_inj, (Fin.succ_ne_zero t).symm, false_and]
        simp
    have h := ((hK.map hi₁).mul hd ((ins_round (N 0)).map hi₀)).reindex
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
    exact h

end LocalDecoder.Sweep.Circuit

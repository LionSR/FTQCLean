/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.BathFamilies
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.ChannelCircuit

/-!
# The syndrome extraction of the toric code with a common environment

All locations of the circuit of `ChannelCircuit.lean` interact with the same environment `E`. The
operator of a location `s` is `∑ a, P a ⊗ v s a`, where the `P a` are the Pauli operators on the
qubits of the location and the `v s a` are matrices on the environment. So the environment has a
memory, which connects all rounds. The locations act one after the other, those of a layer in a
fixed order.

* `bathRound`, `bathMemory`: the operators on data qubits and environment.
* `exists_order`: **the expansion** in the circuits with Pauli errors, with ordered products of the
  matrices on the environment.
* `bounded_bathMemory`, `preserves_bathMemory`: the norms.
-/

open Finset Matrix LocalFamilies BathFamilies BathAmplitudes
open scoped Kronecker

namespace LocalDecoder.Sweep.Circuit

open Toric.Extraction (Anc Wire Bits prepK readK matchK Slot memoryOperator dataOperator
  recordEquiv)

variable {L T : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The matrices on the environment for the Pauli operators of a location. -/
abbrev BathCoef (E : Type) : Type := Label → Matrix E E ℂ

/-- The operator of a location on wires and environment. -/
noncomputable def slotBath (s : Slot L) (w : BathCoef E) : Matrix (Bits L × E) (Bits L × E) ℂ :=
  ∑ a, Pauli.toMatrix (wirePauli s a) ⊗ₖ w a

/-- The operator of a waiting data qubit, on data qubits and environment. -/
noncomputable def dataBath (s : Slot L) (w : BathCoef E) :
    Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ :=
  ∑ a, Pauli.toMatrix (Toric.Extraction.dataPauli (wirePauli s a)) ⊗ₖ w a

/-- The operators of all locations of a step. -/
noncomputable def layerBath (i : ℕ) (v : Slot L → BathCoef E) :
    Matrix (Bits L × E) (Bits L × E) ℂ :=
  ((slots L).map fun s => if stepOf s = i then slotBath s (v s) else 1).prod

/-- The operators of all waiting data qubits at the end of a round. -/
noncomputable def idleBath (v : Slot L → BathCoef E) :
    Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ :=
  ((slots L).map fun s => if stepOf s = 6 then dataBath s (v s) else 1).prod

/-- An operator on the system alone. -/
noncomputable abbrev onSystem (E : Type) [DecidableEq E] {n m : Type} (C : Matrix n m ℂ) :
    Matrix (n × E) (m × E) ℂ := C ⊗ₖ (1 : Matrix E E ℂ)

/-- The round before the readout. -/
noncomputable def layersBath (v : Slot L → BathCoef E) :
    Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ :=
  layerBath 5 v * (layerBath 4 v * (onSystem E (matchK L .west) * (layerBath 3 v *
    (onSystem E (matchK L .south) * (layerBath 2 v * (onSystem E (matchK L .north) *
      (layerBath 1 v * (onSystem E (matchK L .east) * (layerBath 0 v *
        onSystem E (prepK L))))))))))

/-- **A round with the environment** and the outcomes `r`. -/
noncomputable def bathRound (v : Slot L → BathCoef E) (r : Anc L → F2) :
    Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ :=
  idleBath v * (onSystem E (readK r) * layersBath v)

/-- **The circuit with the environment**, with a perfect syndrome measurement at the end. -/
noncomputable def bathMemory : ∀ {T : ℕ}, (Fin T → Slot L → BathCoef E) →
    (Fin (T + 1) → Anc L → F2) → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ
  | 0, _, rs => dataOperator ((recordEquiv L).symm (rs 0)) ⊗ₖ 1
  | _ + 1, v, rs => bathMemory (fun t => v t.succ) (fun t => rs t.succ) * bathRound (v 0) (rs 0)

/-! ### The expansion -/

/-- The order of the locations of the steps before `k`, the last one first. -/
noncomputable def orderBefore (L : ℕ) : ℕ → List (Slot L)
  | 0 => []
  | k + 1 => ((slots L).filter fun s => stepOf s = k) ++ orderBefore L k

theorem mem_orderBefore {k : ℕ} {s : Slot L} : s ∈ orderBefore L k ↔ stepOf s < k := by
  induction k with
  | zero => simp [orderBefore]
  | succ k ih =>
    rw [orderBefore, List.mem_append, List.mem_filter, ih]
    have : s ∈ slots L := mem_toList.2 (mem_univ s)
    simp only [this, true_and, decide_eq_true_eq]
    omega

theorem not_mem_orderBefore {k : ℕ} : ∀ s ∈ (slots L).filter fun s => stepOf s = k,
    s ∉ orderBefore L k := fun s hs h => by
  have h1 := (List.mem_filter.1 hs).2
  have h2 := mem_orderBefore.1 h
  simp only [decide_eq_true_eq] at h1
  omega

theorem bathExpansion_layer {k : ℕ} {m : Type}
    {F : (Slot L → BathCoef E) → Matrix (Bits L × E) (m × E) ℂ}
    {f : (Slot L → Coef) → Matrix (Bits L) m ℂ}
    (h : BathExpansion (0 : Label) (orderBefore L k) F f) :
    BathExpansion (0 : Label) (orderBefore L (k + 1)) (fun v => layerBath k v * F v)
      fun v => layerOp k v * f v :=
  (bathExpansion_list 0 (fun s a => Pauli.toMatrix (wirePauli s a)) (fun s => stepOf s = k)
    slots_nodup).mul not_mem_orderBefore h

theorem bathExpansion_const_mul {o : List (Slot L)} {n m l : Type} [Fintype m]
    (C : Matrix n m ℂ) {F : (Slot L → BathCoef E) → Matrix (m × E) (l × E) ℂ}
    {f : (Slot L → Coef) → Matrix m l ℂ} (h : BathExpansion (0 : Label) o F f) :
    BathExpansion (0 : Label) o (fun v => onSystem E C * F v) fun v => C * f v :=
  (bathExpansion_const (S := Slot L) (0 : Label) C).mul (fun _ h => absurd h List.not_mem_nil) h

theorem bathExpansion_layers : BathExpansion (E := E) (0 : Label) (orderBefore L 6)
    (layersBath (L := L)) noisyLayers := by
  have h0 : BathExpansion (0 : Label) (orderBefore L 0) (fun _ => onSystem E (prepK L))
      fun _ : Slot L → Coef => prepK L := bathExpansion_const (S := Slot L) (E := E) 0 (prepK L)
  exact bathExpansion_layer <| bathExpansion_layer <| bathExpansion_const_mul _ <|
    bathExpansion_layer <| bathExpansion_const_mul _ <| bathExpansion_layer <|
      bathExpansion_const_mul _ <| bathExpansion_layer <| bathExpansion_const_mul _ <|
        bathExpansion_layer h0

theorem bathExpansion_round (r : Anc L → F2) : BathExpansion (E := E) (0 : Label)
    (orderBefore L 7) (fun v => bathRound v r) fun v => noisyRound v r :=
  (bathExpansion_list 0 (fun s a => Pauli.toMatrix (Toric.Extraction.dataPauli (wirePauli s a)))
    (fun s => stepOf s = 6) slots_nodup).mul not_mem_orderBefore
      (bathExpansion_const_mul (readK r) bathExpansion_layers)

/-- **The expansion of the circuit with an environment** in the physical circuits with Pauli errors
at the locations. There is one order of all locations for all operators and records. -/
theorem exists_order (L T : ℕ) (E : Type) [Fintype E] [DecidableEq E] :
    ∃ o : List (Fin T × Slot L), o.Nodup ∧ (∀ l, l ∈ o) ∧
    ∀ (v : Fin T × Slot L → BathCoef E) (rs : Fin (T + 1) → Anc L → F2),
      bathMemory (fun t s => v (t, s)) rs = ∑ ω : Fin T × Slot L → Label,
        memoryOperator (List.ofFn fun t => roundFaults fun s => ω (t, s)) (List.ofFn rs) ⊗ₖ
          ordProd o v ω := by
  classical
  induction T with
  | zero =>
    refine ⟨[], List.nodup_nil, fun l => l.1.elim0, fun v rs => ?_⟩
    rw [Fintype.sum_unique]
    simp only [bathMemory, List.ofFn_zero, List.ofFn_succ, ordProd, List.map_nil, List.prod_nil]
    rfl
  | succ T ih =>
    obtain ⟨o, h1, h2, h3⟩ := ih
    let i₁ : Fin T × Slot L → Fin (T + 1) × Slot L := fun l => (l.1.succ, l.2)
    let i₀ : Slot L → Fin (T + 1) × Slot L := fun s => (0, s)
    have hi₁ : Function.Injective i₁ := fun a b h => by
      obtain ⟨h4, h5⟩ := Prod.mk.inj h
      exact Prod.ext (Fin.succ_injective _ h4) h5
    have hi₀ : Function.Injective i₀ := fun a b h => (Prod.mk.inj h).2
    refine ⟨o.map i₁ ++ (orderBefore L 7).map i₀, ?_, ?_, fun v rs => ?_⟩
    · refine List.nodup_append.2 ⟨h1.map hi₁, (bathExpansion_round (E := E) 0).nodup.map hi₀, ?_⟩
      intro a ha b hb hab
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hb
      exact Fin.succ_ne_zero _ (Prod.mk.inj hab).1
    · rintro ⟨t, s⟩
      refine Fin.cases ?_ (fun t => ?_) t
      · exact List.mem_append_right _ (List.mem_map.2
          ⟨s, mem_orderBefore.2 (Nat.lt_succ_of_le (stepOf_le s)), rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.2 ⟨(t, s), h2 _, rfl⟩)
    · -- the choices for the first round and for the others
      have hsum : ∀ F : (Fin (T + 1) × Slot L → Label) →
          Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ,
          ∑ ω, F ω = ∑ ω₀ : Slot L → Label, ∑ ω₁ : Fin T × Slot L → Label,
            F fun l => (Fin.cons ω₀ fun t s => ω₁ (t, s) : Fin (T + 1) → Slot L → Label)
              l.1 l.2 := by
        intro F
        rw [← (Equiv.curry (Fin (T + 1)) (Slot L) Label).symm.sum_comp, Fin.sum_univ_fun_cons]
        refine sum_congr rfl fun ω₀ _ => ?_
        rw [← (Equiv.curry (Fin T) (Slot L) Label).sum_comp]
        rfl
      have hu : (orderBefore L 7).toFinset = univ := eq_univ_of_forall fun s =>
        List.mem_toFinset.2 (mem_orderBefore.2 (Nat.lt_succ_of_le (stepOf_le s)))
      have h5 := (bathExpansion_round (E := E) (rs 0)).eq_sum fun s => v (0, s)
      rw [hu, choices_univ] at h5
      change bathMemory (fun t s => v (t.succ, s)) (fun t => rs t.succ) *
        bathRound (fun s => v (0, s)) (rs 0) = _
      rw [hsum, h3 (fun l => v (i₁ l)) fun t => rs t.succ, h5, Matrix.mul_sum]
      refine sum_congr rfl fun ω₀ _ => ?_
      rw [Matrix.sum_mul]
      refine sum_congr rfl fun ω₁ _ => ?_
      have hrs : List.ofFn rs = rs 0 :: List.ofFn fun t => rs t.succ := List.ofFn_succ
      have hf : (List.ofFn fun t : Fin (T + 1) => roundFaults fun s =>
          (Fin.cons ω₀ fun t s => ω₁ (t, s) : Fin (T + 1) → Slot L → Label) t s) =
            roundFaults ω₀ :: List.ofFn fun t : Fin T => roundFaults fun s => ω₁ (t, s) := by
        rw [List.ofFn_succ]; rfl
      rw [← mul_kronecker_mul, noisyRound_basis, ordProd_append, hrs, hf]
      refine congrArg₂ (· ⊗ₖ ·) rfl ?_
      unfold ordProd
      rw [List.map_map, List.map_map]
      rfl

/-! ### Norms -/

/-- The operator of a location increases norms by at most `c`. -/
def BoundedAt (s : Slot L) (c : ℝ) (w : BathCoef E) : Prop :=
  if stepOf s = 6 then Bounded c fun _ : Unit => dataBath s w
  else Bounded c fun _ : Unit => slotBath s w

/-- The operator of a location is an isometry on its qubits and the environment. -/
def IsometricAt (s : Slot L) (w : BathCoef E) : Prop :=
  if stepOf s = 6 then (dataBath s w)ᴴ * dataBath s w = 1 else (slotBath s w)ᴴ * slotBath s w = 1

theorem bounded_layer {k : ℕ} (hk : k < 6) {m : Type} [Fintype m] {v : Slot L → BathCoef E}
    {c : Slot L → ℝ} (hv : ∀ s, BoundedAt s (c s) (v s)) {F : Matrix (Bits L × E) m ℂ}
    (h : Bounded (∏ s ∈ before L k, c s) fun _ : Unit => F) :
    Bounded (∏ s ∈ before L (k + 1), c s) fun _ : Unit => layerBath k v * F := by
  rw [← before_succ, prod_union (disjoint_before k)]
  refine (bounded_list (fun s => slotBath s (v s)) c (fun s => stepOf s = k) (fun s hs => ?_)
    slots_nodup).mul_left h
  have h1 := hv s
  unfold BoundedAt at h1
  rwa [ite_eq_right (by omega)] at h1

theorem bounded_match {c : ℝ} (d) {m : Type} [Fintype m] {F : Matrix (Bits L × E) m ℂ}
    (h : Bounded c fun _ : Unit => F) :
    Bounded c fun _ : Unit => (matchK L d ⊗ₖ (1 : Matrix E E ℂ)) * F := by
  have h1 := (preserves_of_complete (E := E) (R := Unit) (K := fun _ => matchK L d)
    (by simpa using isometry_matchK d)).bounded.mul_left h
  rwa [one_mul] at h1

theorem bounded_round {v : Slot L → BathCoef E} {c : Slot L → ℝ}
    (hv : ∀ s, BoundedAt s (c s) (v s)) : Bounded (∏ s, c s) (bathRound v) := by
  have h0 : Bounded (∏ s ∈ before L 0, c s)
      fun _ : Unit => prepK L ⊗ₖ (1 : Matrix E E ℂ) := by
    rw [before_zero, prod_empty]
    exact (preserves_of_complete (R := Unit) (by simpa using isometry_prepK)).bounded
  have h1 : Bounded (∏ s ∈ before L 6, c s) fun _ : Unit => layersBath v :=
    bounded_layer (by norm_num) hv <| bounded_layer (by norm_num) hv <| bounded_match _ <|
      bounded_layer (by norm_num) hv <| bounded_match _ <| bounded_layer (by norm_num) hv <|
        bounded_match _ <| bounded_layer (by norm_num) hv <| bounded_match _ <|
          bounded_layer (by norm_num) hv h0
  have h2 := (preserves_of_complete (E := E) (complete_readK (L := L))).bounded.mul_right h1
  rw [one_mul] at h2
  rw [← before_seven, ← before_succ, prod_union (disjoint_before 6)]
  refine (bounded_list (fun s => dataBath s (v s)) c (fun s => stepOf s = 6) (fun s hs => ?_)
    slots_nodup).mul_left h2
  have h3 := hv s
  unfold BoundedAt at h3
  rwa [ite_eq_left hs] at h3

theorem bounded_bathMemory {v : Fin T → Slot L → BathCoef E} {c : Fin T → Slot L → ℝ}
    (hv : ∀ t s, BoundedAt s (c t s) (v t s)) : Bounded (∏ t, ∏ s, c t s) (bathMemory v) := by
  induction T with
  | zero =>
    rw [univ_eq_empty, prod_empty]
    exact ((preserves_of_complete (E := E) (complete_dataOperator (L := L))).reindex
      (Equiv.funUnique (Fin 1) (Anc L → F2))).bounded
  | succ T ih =>
    rw [Fin.prod_univ_succ, mul_comm]
    exact ((ih fun t s => hv t.succ s).comp (bounded_round (hv 0))).reindex
      ((Fin.consEquiv fun _ => Anc L → F2).symm.trans (Equiv.prodComm _ _))

theorem preserves_round {v : Slot L → BathCoef E} (hv : ∀ s, IsometricAt s (v s)) :
    Preserves (bathRound v) := by
  have hl : ∀ k < 6, ∀ {F : Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ},
      (Preserves fun _ : Unit => F) → Preserves fun _ : Unit => layerBath k v * F := by
    intro k hk F h
    refine (preserves_list (fun s => slotBath s (v s)) (fun s => stepOf s = k) (fun s hs => ?_)
      (slots L)).mul_left h
    have h1 := hv s
    unfold IsometricAt at h1
    rw [ite_eq_right (by omega)] at h1
    exact preserves_of_isometry h1
  have hm : ∀ d, ∀ {F : Matrix (Bits L × E) ((Toric.Edge L → F2) × E) ℂ},
      (Preserves fun _ : Unit => F) →
        Preserves fun _ : Unit => (matchK L d ⊗ₖ (1 : Matrix E E ℂ)) * F := fun d F h =>
    (preserves_of_complete (E := E) (R := Unit) (K := fun _ => matchK L d)
      (by simpa using isometry_matchK d)).mul_left h
  have h0 : Preserves fun _ : Unit => prepK L ⊗ₖ (1 : Matrix E E ℂ) :=
    preserves_of_complete (R := Unit) (by simpa using isometry_prepK)
  have h1 : Preserves fun _ : Unit => layersBath v :=
    hl 5 (by norm_num) <| hl 4 (by norm_num) <| hm _ <| hl 3 (by norm_num) <| hm _ <|
      hl 2 (by norm_num) <| hm _ <| hl 1 (by norm_num) <| hm _ <| hl 0 (by norm_num) h0
  have h2 := (preserves_of_complete (E := E) (complete_readK (L := L))).mul_right h1
  refine (preserves_list (fun s => dataBath s (v s)) (fun s => stepOf s = 6) (fun s hs => ?_)
    (slots L)).mul_left h2
  have h3 := hv s
  unfold IsometricAt at h3
  rw [ite_eq_left hs] at h3
  exact preserves_of_isometry h3

theorem preserves_bathMemory {v : Fin T → Slot L → BathCoef E}
    (hv : ∀ t s, IsometricAt s (v t s)) : Preserves (bathMemory v) := by
  induction T with
  | zero =>
    exact (preserves_of_complete (E := E) (complete_dataOperator (L := L))).reindex
      (Equiv.funUnique (Fin 1) (Anc L → F2))
  | succ T ih =>
    exact ((ih fun t s => hv t.succ s).comp (preserves_round (hv 0))).reindex
      ((Fin.consEquiv fun _ => Anc L → F2).symm.trans (Equiv.prodComm _ _))

end LocalDecoder.Sweep.Circuit

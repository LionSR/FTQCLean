/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.EncoderExists
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.SeamPreserved

/-!
# Separate rounds, merge, and separate rounds: operators at the start and at the end

* `seam_heisenberg`: how an operator at the end of `seamCircuit` moves to the start, for every
  branch of the noisy circuit.
* `IsSeamInput`: the inputs, which are states of the two patches with the qubits of the seam in the
  state of the preserved basis.
* `fixes_window`, `fixes_seamDet`: the detectors of the two bases measure operators that fix an
  input.
* `fixes_past`: the outcome measures the product of the logical operators of the two patches.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT LogicalQubits

namespace FowlerCircuit

variable {m T : ℕ} {a b : CheckBasis} {k t₁ t₂ : ℕ}

/-- The operator at the end of the circuit for a function on the vertices. -/
noncomputable def seamEndOp (b : CheckBasis) (m T k t₁ t₂ : ℕ) (a : CheckBasis)
    (f : ℤ × ℤ × ℤ → F2) : Pauli (Qubit m T) :=
  Pauli.framed (seamFrame b k t₁ t₂ a (8 * T + 8)) (seamRegion b k t₁ t₂ a f (8 * T + 8))

/-- The outcomes in the parity of a function on the vertices. -/
noncomputable def seamMask (b : CheckBasis) (m T k t₁ t₂ : ℕ) (a : CheckBasis)
    (f : ℤ × ℤ × ℤ → F2) : Fin (seamCircuit b m T k t₁ t₂).flat.numMeas → F2 :=
  FlatCircuit.parityMask (seamParity b k t₁ t₂ a f) (seamCircuit b m T k t₁ t₂).flat

/-- The support of the operator at the start, by the roles in the basis `a`. -/
noncomputable def seamStartParity (b : CheckBasis) (k t₁ t₂ : ℕ) (a : CheckBasis)
    (f : ℤ × ℤ × ℤ → F2) (q : Qubit m T) : F2 := seamRegion b k t₁ t₂ a f 0 (q.role a)

theorem framed_seamFrame (n : ℕ) {r : Qubit m T → F2}
    (h : ∀ q, IsIdleSeamAncilla b k t₁ t₂ q → r q = 0) :
    Pauli.framed (seamFrame b k t₁ t₂ a n) r = Pauli.framed (frame a n) r :=
  framed_congr (fun _ => rfl) fun q hq => ite_eq_right fun h' => hq (h q h')

theorem seamRegion_idle (f : ℤ × ℤ × ℤ → F2) (n : ℕ) {q : Qubit m T}
    (h : IsIdleSeamAncilla b k t₁ t₂ q) : seamRegion b k t₁ t₂ a f n q = 0 := ite_eq_left h

/-- **An operator at the end of the circuit moves to the start.** The sign is the parity of the
outcomes plus the sum of the function over the ends of the links of the faults. -/
theorem seam_heisenberg {f : ℤ × ℤ × ℤ → F2} (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1)
    (hf : IsSeamFun b m T k t₁ t₂ a f) (E : Finset (seamCircuit b m T k t₁ t₂).Mech)
    (p : (seamCircuit b m T k t₁ t₂).Branch E) :
    Pauli.toMatrix (seamEndOp b m T k t₁ t₂ a f) * (seamCircuit b m T k t₁ t₂).noisyKraus E p =
      F2.sign ℂ (seamMask b m T k t₁ t₂ a f ⬝ᵥ (seamCircuit b m T k t₁ t₂).outcomes E p +
        ∑ μ ∈ E, (seamLab b m T k t₁ t₂ a μ).elim 0 (endSum f)) •
        ((seamCircuit b m T k t₁ t₂).noisyKraus E p *
          Pauli.toMatrix (startOp a (seamStartParity b k t₁ t₂ a f))) := by
  have h := (isRegionT_seam ht ht₂ hf).toMatrix_mul_noisyKraus E p
  have h0 : Pauli.framed (seamFrame b k t₁ t₂ a 0) (seamRegion b k t₁ t₂ a f 0) =
      (startOp a (seamStartParity b k t₁ t₂ a f) : Pauli (Qubit m T)) := by
    rw [framed_seamFrame 0 fun q hq => seamRegion_idle f 0 hq]
    exact framed_congr (fun q => by unfold seamStartParity; rw [Qubit.role_role]) fun _ _ => rfl
  rw [sum_congr rfl fun μ _ => faultSign_seam ht ht₂ hf μ, h0] at h
  exact h

/-! ### Inputs -/

/-- **An input of the circuit**: a state that the checks of both bases of the two patches fix, with
the ancillas in `|0⟩` and the qubits of the seam in the state `|0⟩` of the basis `b`. -/
structure IsSeamInput (b : CheckBasis) (m T k : ℕ) (ψ : (Qubit m T → F2) → ℂ) : Prop where
  /-- The checks of the preserved basis. -/
  preserved : IsPreservedInput b m T k ψ
  /-- The checks of the measured basis. -/
  measured : IsSurgeryInput b.other m T k ψ
  /-- The qubits of the seam. -/
  seam : ∀ (i Y : Fin m), Y.val = k → Fixes b ψ (Pi.single (Qubit.v i Y) 1)

variable {ψ : (Qubit m T → F2) → ℂ}

/-- An operator fixes a state if the operators of the qubits in its support do. -/
theorem fixes_of_support {r : Qubit m T → F2} (h : ∀ q, r q ≠ 0 → Fixes a ψ (Pi.single q 1)) :
    Fixes a ψ r := by
  classical
  have h1 : r = ∑ q, r q • (Pi.single q 1 : Qubit m T → F2) := by
    funext x
    rw [Finset.sum_apply, sum_eq_single x]
    · simp
    · intro q _ hq
      rw [Pi.smul_apply, Pi.single_eq_of_ne hq.symm, smul_zero]
    · exact fun h => absurd (mem_univ _) h
  rw [h1]
  refine Fixes.sum _ fun q _ => ?_
  rcases F2.eq_zero_or_eq_one (r q) with h2 | h2
  · rw [h2, zero_smul]
    exact Fixes.zero
  · rw [h2, one_smul]
    exact h q (by rw [h2]; exact one_ne_zero)

/-! ### The operators at the start -/

theorem isSeamQubit_role {q : Qubit m T} (h : IsData q) :
    IsSeamQubit b k (q.role b) ↔ ∃ i Y, q = .v i Y ∧ Y.val = k := by
  unfold IsSeamQubit
  rw [Qubit.role_role]
  cases q with
  | h X Y => exact ⟨False.elim, by rintro ⟨_, _, ⟨⟩, _⟩⟩
  | v i Y => exact ⟨fun h => ⟨i, Y, rfl, h⟩, by rintro ⟨_, _, ⟨⟩, h⟩; exact h⟩
  | _ => exact h.elim

theorem isSeamQubit_role_other {q : Qubit m T} (h : IsData q) :
    IsSeamQubit b k (q.role b.other) ↔ ∃ i Y, q = .v i Y ∧ i.val = k := by
  cases b <;> cases q <;> simp [IsSeamQubit, CheckBasis.other, Qubit.role, Qubit.transpose]

/-- On a data qubit off the seam the operator at the start is that of the memory experiment. -/
theorem seamStartParity_data {f : ℤ × ℤ × ℤ → F2} {q : Qubit m T} (hd : IsData q)
    (hs : ¬ IsSeamQubit b k (q.role a)) :
    seamStartParity b k t₁ t₂ a f q = potential a f 0 q := by
  have hd' : IsData (q.role a) := (isData_role a q).2 hd
  unfold seamStartParity seamRegion
  rw [ite_eq_right fun h => h.not_isData hd', ite_eq_right hs, ite_eq_left hd', Qubit.role_role,
    min_eq_left (Nat.zero_le _)]

/-- The ancillas with the role `xa` are not in an operator at the start. -/
theorem seamStartParity_xa {f : ℤ × ℤ × ℤ → F2} (r : Fin (T + 1)) (X : Fin (m + 1))
    (Y : Fin m) :
    seamStartParity b k t₁ t₂ a f (.xa r X Y) = 0 := by
  have hd' : ¬ IsData ((Qubit.xa r X Y : Qubit m T).role a) := fun h => (isData_role a _).1 h
  unfold seamStartParity seamRegion
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h2.isData hd'
  · rfl
  · rw [Qubit.role_role]
    exact potential_xa_eq_zero f (by omega) (by omega) (by omega) X Y

/-- **Comparison with an operator that fixes the input.** Two operators that agree on the data
qubits off the seam and do not contain ancillas with the role `xa` act in the same way on an input,
if the operators of the other qubits fix it. -/
theorem fixes_of_agree {r r' : Qubit m T → F2} (hxa : ∀ t X Y, r (.xa t X Y) = 0)
    (hxa' : ∀ t X Y, r' (.xa t X Y) = 0) (hh : ∀ X Y, r (.h X Y) = r' (.h X Y))
    (hv : ∀ i Y, r (.v i Y) = r' (.v i Y) ∨ Fixes a ψ (Pi.single (Qubit.v i Y) 1))
    (hza : ∀ t i Y, Fixes a ψ (Pi.single (Qubit.za t i Y) 1)) (h : Fixes a ψ r') :
    Fixes a ψ r := by
  have h1 : Fixes a ψ (r + r') := by
    refine fixes_of_support fun q hq => ?_
    cases q with
    | h X Y => exact absurd (by rw [Pi.add_apply, hh, CharTwo.add_self_eq_zero]) hq
    | v i Y =>
      rcases hv i Y with h2 | h2
      · exact absurd (by rw [Pi.add_apply, h2, CharTwo.add_self_eq_zero]) hq
      · exact h2
    | xa t X Y => exact absurd (by rw [Pi.add_apply, hxa, hxa', add_zero]) hq
    | za t i Y => exact hza t i Y
  have h2 := h1.add h
  rwa [add_assoc, F2.vec_add_self, add_zero] at h2

/-- The operator of a check at time zero on the data qubits. -/
theorem potential_det_data {q : Qubit m T} (hd : IsData q) (d : Det m T) :
    potential a (vertexFun {detPos d}) 0 q =
      if d.1.val = 0 then checkSupport d.2.1 d.2.2 q else 0 := by
  have h := congrFun (startParity_det (b := a) d.1 d.2.1 d.2.2 (T := T)) q
  refine Eq.trans h ?_
  rw [Pi.add_apply, Finset.sum_apply, sum_eq_zero fun r _ => ?_, add_zero]
  · split_ifs <;> rfl
  · split_ifs
    · exact Pi.single_eq_of_ne (by rintro rfl; exact hd) _
    · rfl

/-- **The detectors of the preserved basis** measure operators that fix an input. -/
theorem IsSeamInput.fixes_seamDet (h : IsSeamInput b m T k ψ) (d : Det m T) :
    Fixes b ψ (seamStartParity b k t₁ t₂ b (vertexFun {detPos d})) := by
  refine fixes_of_agree (r' := if d.1.val = 0 then patchCheck k d.2.1 d.2.2 else 0)
    (fun _ _ _ => seamStartParity_xa _ _ _) (fun _ _ _ => by split_ifs <;> rfl) (fun X Y => ?_)
    (fun i Y => ?_) (fun t i Y => h.preserved.ancilla t i Y) ?_
  · have hs : ¬ IsSeamQubit b k ((Qubit.h X Y : Qubit m T).role b) := fun hs => by
      obtain ⟨_, _, ⟨⟩, _⟩ := (isSeamQubit_role (by trivial)).1 hs
    rw [seamStartParity_data (by trivial) hs, potential_det_data (by trivial)]
    split_ifs <;> rfl
  · by_cases hY : Y.val = k
    · exact Or.inr (h.seam i Y hY)
    · left
      have hs : ¬ IsSeamQubit b k ((Qubit.v i Y : Qubit m T).role b) := fun hs => by
        obtain ⟨_, _, ⟨⟩, h1⟩ := (isSeamQubit_role (by trivial)).1 hs
        exact hY h1
      rw [seamStartParity_data (by trivial) hs, potential_det_data (by trivial)]
      split_ifs
      · exact (ite_eq_right hY).symm
      · rfl
  · split_ifs
    · exact h.preserved.check _ _
    · exact Fixes.zero

/-- **The detectors of the measured basis** measure operators that fix an input. -/
theorem IsSeamInput.fixes_window (h : IsSeamInput b m T k ψ) (d : WindowDet m T k t₁ t₂) :
    Fixes b.other ψ (seamStartParity b k t₁ t₂ b.other (vertexFun {detPos d.val})) := by
  have hd := d.property
  have hab : b.other ≠ b := by cases b <;> decide
  refine fixes_of_agree
    (r' := if d.val.1.val = 0 then checkSupport d.val.2.1 d.val.2.2 else 0)
    (fun _ _ _ => seamStartParity_xa _ _ _) (fun _ _ _ => by split_ifs <;> rfl) (fun X Y => ?_)
    (fun i Y => Or.inl ?_) (fun t i Y => h.measured.ancilla t i Y) ?_
  · have hs : ¬ IsSeamQubit b k ((Qubit.h X Y : Qubit m T).role b.other) := fun hs => by
      obtain ⟨_, _, ⟨⟩, _⟩ := (isSeamQubit_role_other (by trivial)).1 hs
    rw [seamStartParity_data (by trivial) hs, potential_det_data (by trivial)]
    split_ifs <;> rfl
  · by_cases hi : i.val = k
    · have hs : IsSeamQubit b k ((Qubit.v i Y : Qubit m T).role b.other) :=
        (isSeamQubit_role_other (by trivial)).2 ⟨i, Y, rfl, hi⟩
      have h1 : seamStartParity b k t₁ t₂ b.other (vertexFun {detPos d.val})
          (Qubit.v i Y : Qubit m T) = 0 := by
        have h2 := potential_absent (T := T) (m := m) (t₁ := t₁) (t₂ := t₂) (n := 8 * t₁) hab
          (f := vertexFun {detPos d.val}) (c := 0) (c' := 0)
          (fun t Y' ht => ite_eq_right fun h' => hd (by
            simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq] at h'
            omega))
          (fun t Y' ht => ite_eq_right fun h' => hd (by
            simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq] at h'
            omega))
          (Or.inl ⟨hs, Or.inl le_rfl⟩)
        unfold seamStartParity seamRegion
        rw [ite_eq_right fun h => h.not_isData hs.isData, ite_eq_left hs]
        split_ifs
        · rw [max_eq_right (Nat.zero_le _)]
          exact h2
        · rfl
      rw [h1]
      split_ifs with h0
      · refine (ite_eq_right fun h' => hd ?_).symm
        have := congrArg Fin.val h'.1
        omega
      · rfl
    · have hs : ¬ IsSeamQubit b k ((Qubit.v i Y : Qubit m T).role b.other) := fun hs => by
        obtain ⟨_, _, ⟨⟩, h1⟩ := (isSeamQubit_role_other (by trivial)).1 hs
        exact hi h1
      rw [seamStartParity_data (by trivial) hs, potential_det_data (by trivial)]
      split_ifs <;> rfl
  · split_ifs with h0
    · exact h.measured.check _ _ fun hi => hd ⟨hi, Or.inl (by omega)⟩
    · exact Fixes.zero

/-- **The outcome measures the product of the logical operators** of the two patches. -/
theorem IsSeamInput.fixes_past (h : IsSeamInput b m T k ψ) (hk : k < m) (ht : t₁ < t₂) :
    Fixes b.other ψ (obsParity + farParity +
      seamStartParity b k t₁ t₂ b.other (vertexFun (seamPast k t₁))) := by
  have hab : b.other ≠ b := by cases b <;> decide
  have hl := lag_mem b.other
  refine fixes_of_agree (r' := obsParity + farParity + startParity b.other m T (seamStart k))
    (fun t X Y => ?_) (fun t X Y => ?_) (fun X Y => ?_) (fun i Y => Or.inl ?_)
    (fun t i Y => h.measured.ancilla t i Y) (h.measured.fixes_seam hk)
  · rw [Pi.add_apply, seamStartParity_xa]
    rfl
  · rw [Pi.add_apply]
    exact (congrArg (_ + ·) (potential_xa_eq_zero _ (by omega) (by omega) (by omega) X Y)).trans
      rfl
  · have hs : ¬ IsSeamQubit b k ((Qubit.h X Y : Qubit m T).role b.other) := fun hs => by
      obtain ⟨_, _, ⟨⟩, _⟩ := (isSeamQubit_role_other (by trivial)).1 hs
    rw [Pi.add_apply, Pi.add_apply _ (startParity _ _ _ _), seamStartParity_data (by trivial) hs]
    refine congrArg (_ + ·) ?_
    unfold startParity
    rw [potential_h _ (s := 0) (s' := 0) (by omega) (by omega) (by omega),
      potential_h _ (s := 0) (s' := 0) (by omega) (by omega) (by omega)]
    simp [vertexFun, seamPast, seamStart]
  · rw [Pi.add_apply, Pi.add_apply _ (startParity _ _ _ _)]
    refine congrArg (_ + ·) ?_
    have hst : startParity b.other m T (seamStart k) (.v i Y) = 0 := by
      unfold startParity
      rw [potential_v _ (s := 0) (s' := 0) (by omega) (by omega) (by omega)]
      by_cases hi : i.val = k <;> simp [vertexFun, seamStart, hi, CharTwo.add_self_eq_zero]
    rw [hst]
    by_cases hi : i.val = k
    · have hs : IsSeamQubit b k ((Qubit.v i Y : Qubit m T).role b.other) :=
        (isSeamQubit_role_other (by trivial)).2 ⟨i, Y, rfl, hi⟩
      have h2 := potential_absent (T := T) (m := m) (t₁ := t₁) (t₂ := t₂) (n := 8 * t₁) hab
        (f := vertexFun (seamPast k t₁)) (c := 1) (c' := 0)
        (fun t Y' ht => ite_eq_left ⟨rfl, ht⟩)
        (fun t Y' ht' => ite_eq_right fun h' => by have := h'.2; simp only at this; omega)
        (Or.inl ⟨hs, Or.inl le_rfl⟩)
      unfold seamStartParity seamRegion
      rw [ite_eq_right fun h => h.not_isData hs.isData, ite_eq_left hs]
      split_ifs
      · rw [max_eq_right (Nat.zero_le _)]
        exact h2
      · rfl
    · have hs : ¬ IsSeamQubit b k ((Qubit.v i Y : Qubit m T).role b.other) := fun hs => by
        obtain ⟨_, _, ⟨⟩, h1⟩ := (isSeamQubit_role_other (by trivial)).1 hs
        exact hi h1
      rw [seamStartParity_data (by trivial) hs,
        potential_v _ (s := 0) (s' := 0) (by omega) (by omega) (by omega)]
      have hi' : ¬ ((i.val : ℤ) = k) := by omega
      simp [vertexFun, seamPast, hi']

/-! ### The logical operators at the start and at the end -/

/-- The qubits `v` do not lie in the logical operators at any time. -/
theorem potential_v_read (j : Fin 2) (n : ℕ) (i Y : Fin m) :
    potential a (vertexFun (readSet m k j.castSucc)) n (Qubit.v i Y : Qubit m T) = 0 := by
  have hi := i.isLt
  have h0 : ∀ t Y', vertexFun (readSet m k j.castSucc) (t, (i : ℤ) + 1, Y') = 0 := by
    intro t Y'
    refine ite_eq_right fun h => ?_
    fin_cases j
    · have h : (i : ℤ) + 1 = 0 := h
      omega
    · have h : (i : ℤ) + 1 = m + 1 := h
      omega
  by_cases hT : n ≤ 8 * T + 7
  · rw [potential_v _ hT rfl rfl, h0, h0, add_zero]
  · exact potential_data_last _ (by omega)

theorem surgeryParity_v (j : Fin 2) (i Y : Fin m) :
    surgeryParity k j.castSucc (Qubit.v i Y : Qubit m T) = 0 := by fin_cases j <;> rfl

theorem surgeryParity_ancilla (j : Fin 2) {q : Qubit m T} (hq : ¬ IsData q) :
    surgeryParity k j.castSucc q = 0 := by
  fin_cases j <;> cases q <;> first | rfl | exact (hq trivial).elim

/-- A qubit of the seam has the role `v` in both bases. -/
theorem IsSeamQubit.role_eq {q : Qubit m T} (h : IsSeamQubit b k q) (a : CheckBasis) :
    ∃ i Y, q.role a = .v i Y := by
  cases a <;> cases b <;> cases q <;> first | exact ⟨_, _, rfl⟩ | exact h.elim

/-- **The logical operators at the start.** -/
theorem seamStartParity_read (j : Fin 2) :
    seamStartParity b k t₁ t₂ a (vertexFun (readSet m k j.castSucc)) =
      (surgeryParity k j.castSucc : Qubit m T → F2) := by
  funext q
  by_cases hd : IsData q
  · by_cases hs : IsSeamQubit b k (q.role a)
    · obtain ⟨i, Y, hq⟩ := hs.role_eq a
      rw [Qubit.role_role] at hq
      subst hq
      rw [surgeryParity_v]
      unfold seamStartParity seamRegion
      rw [ite_eq_right fun h => h.not_isData hs.isData, ite_eq_left hs, Qubit.role_role,
        potential_v_read, ite_self]
    · rw [seamStartParity_data hd hs]
      fin_cases j
      · exact congrFun (startParity_near (b := a)) q
      · exact congrFun (startParity_far (b := a)) q
  · have hd' : ¬ IsData (q.role a) := fun h => hd ((isData_role a q).1 h)
    rw [surgeryParity_ancilla j hd]
    unfold seamStartParity seamRegion
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h2.isData hd'
    · rfl
    · rw [Qubit.role_role]
      refine Eq.trans ?_ (surgeryParity_ancilla (k := k) j hd)
      fin_cases j
      · exact congrFun (startParity_near (b := a)) q
      · exact congrFun (startParity_far (b := a)) q

/-- A region after the last step: only on the data qubits off the seam. -/
theorem seamRegion_end (ht₂ : t₂ ≤ T + 1) (f : ℤ × ℤ × ℤ → F2) (q : Qubit m T) :
    seamRegion b k t₁ t₂ a f (8 * T + 8) q = 0 ∨ (IsData q ∧ ¬ IsSeamQubit b k q ∧
      seamRegion b k t₁ t₂ a f (8 * T + 8) q = potential a f (8 * T + 7) (q.role a)) := by
  unfold seamRegion
  by_cases h1 : IsIdleSeamAncilla b k t₁ t₂ q
  · exact Or.inl (ite_eq_left h1)
  rw [ite_eq_right h1]
  by_cases h2 : IsSeamQubit b k q
  · rw [ite_eq_left h2]
    exact Or.inl (ite_eq_right (by omega))
  rw [ite_eq_right h2]
  by_cases h3 : IsData q
  · rw [ite_eq_left h3, min_eq_right (by omega)]
    exact Or.inr ⟨h3, h2, rfl⟩
  · rw [ite_eq_right h3]
    exact Or.inl (potential_data_last _ (by omega))

/-- **The logical operators at the end** are the same operators. -/
theorem seamEndOp_read (ht₂ : t₂ ≤ T + 1) (j : Fin 2) :
    seamEndOp b m T k t₁ t₂ a (vertexFun (readSet m k j.castSucc)) =
      startOp a (surgeryParity k j.castSucc) := by
  classical
  have key : ∀ q : Qubit m T, seamRegion b k t₁ t₂ a (vertexFun (readSet m k j.castSucc))
      (8 * T + 8) q = surgeryParity k j.castSucc (q.role a) := by
    intro q
    by_cases hd : IsData q
    · by_cases hs : IsSeamQubit b k q
      · obtain ⟨i, Y, hq⟩ := hs.role_eq a
        rw [hq, surgeryParity_v]
        rcases seamRegion_end ht₂ (vertexFun (readSet m k j.castSucc)) q with h | ⟨-, h, -⟩
        · exact h
        · exact absurd hs h
      · have hi : ¬ IsIdleSeamAncilla b k t₁ t₂ q := fun h => h.not_isData hd
        unfold seamRegion
        rw [ite_eq_right hi, ite_eq_right hs, ite_eq_left hd, min_eq_right (by omega),
          surgeryParity_eq (b := a) (k := k) j.castSucc (q.role a),
          measStep_of_isData ((isData_role a q).2 hd)]
        unfold vertexFun
        rfl
    · rw [surgeryParity_ancilla j fun h => hd ((isData_role a q).1 h)]
      rcases seamRegion_end ht₂ (vertexFun (readSet m k j.castSucc)) q with h | ⟨h, -, -⟩
      · exact h
      · exact absurd h hd
  unfold seamEndOp
  refine framed_congr key fun q hq => ?_
  have hd : IsData q := by
    by_contra hd
    exact hq (surgeryParity_ancilla j fun h => hd ((isData_role a q).1 h))
  unfold seamFrame
  rw [ite_eq_right fun h => h.not_isData hd, frame_of_isData hd, frame_of_isData hd]

/-- The logical operators have no outcomes. -/
theorem seamMask_read (j : Fin 2) :
    seamMask b m T k t₁ t₂ a (vertexFun (readSet m k j.castSucc)) = 0 := by
  classical
  have h : (seamParity b k t₁ t₂ a (vertexFun (readSet m k j.castSucc)) : Qubit m T → F2) = 0 := by
    funext q
    unfold seamParity
    split_ifs with h1 h2 h3
    · rfl
    · obtain ⟨i, Y, hq⟩ := h2.role_eq a
      rw [hq, potential_v_read]
      rfl
    · rfl
    · have h4 := surgeryParity_eq (b := a) (k := k) j.castSucc (q.role a)
      rw [measStep_role, surgeryParity_ancilla j fun h => h3 ((isData_role a q).1 h)] at h4
      refine Eq.trans ?_ h4.symm
      unfold vertexFun
      rfl
  unfold seamMask
  rw [h]
  exact funext fun i => zero_dotProduct _

/-- **The outcome** is not an operator at the end. -/
theorem seamEndOp_past (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1) :
    seamEndOp b m T k t₁ t₂ a (vertexFun (seamPast k t₁)) = 1 := by
  have hl := lag_mem a
  have h0 : ∀ x Y : ℤ, vertexFun (seamPast k t₁) ((T : ℤ) + 1, x, Y) = 0 := fun x Y =>
    ite_eq_right fun h => by
      have := h.2
      simp only at this
      omega
  have h : (seamRegion b k t₁ t₂ a (vertexFun (seamPast k t₁)) (8 * T + 8) : Qubit m T → F2) =
      0 := by
    funext q
    rcases seamRegion_end ht₂ (vertexFun (seamPast k t₁)) q with h | ⟨h, -, h1⟩
    · exact h
    · rw [h1]
      have h2 : IsData (q.role a) := (isData_role a q).2 h
      generalize q.role a = q' at h2
      cases q' with
      | h X Y =>
        rw [potential_h _ (s := T + 1) (s' := T + 1) le_rfl (by omega) (by omega)]
        push_cast
        rw [h0, h0]
        rfl
      | v i Y =>
        rw [potential_v _ (s := T + 1) (s' := T + 1) le_rfl (by omega) (by omega)]
        push_cast
        rw [h0, h0]
        rfl
      | _ => exact h2.elim
  unfold seamEndOp
  rw [h]
  exact Pauli.framed_zero _

end FowlerCircuit

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.StripMeasured

/-!
# Several merges in one circuit: operators at the start and at the end

* `strip_heisenberg`: how an operator at the end of `Strip.seamCircuit` moves to the start, for
  every branch of the noisy circuit.
* `IsStripInput`: the inputs, which are states of the patches with the qubits of the seams in the
  state `|0⟩` of the preserved basis.
* `IsStripInput.fixes_det`, `IsStripInput.fixes_preserved`: the detectors measure operators that fix
  an input.
* `IsStripInput.fixes_past`: the outcome of the merge at a seam measures the product of the logical
  operators of the two patches next to the seam.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT LogicalQubits

namespace FowlerCircuit.Strip

variable {m T : ℕ} {a b : CheckBasis} {W : Windows}

/-- The operator at the end of the circuit for a function on the vertices. -/
noncomputable def stripEndOp (b : CheckBasis) (m T : ℕ) (W : Windows) (a : CheckBasis)
    (f : ℤ × ℤ × ℤ → F2) : Pauli (Qubit m T) :=
  Pauli.framed (seamFrame b W a (8 * T + 8)) (seamRegion b W a f (8 * T + 8))

/-- The outcomes in the parity of a function on the vertices. -/
noncomputable def stripMask (b : CheckBasis) (m T : ℕ) (W : Windows) (a : CheckBasis)
    (f : ℤ × ℤ × ℤ → F2) : Fin (seamCircuit b m T W).flat.numMeas → F2 :=
  FlatCircuit.parityMask (seamParity b W a f) (seamCircuit b m T W).flat

/-- The support of the operator at the start, by the roles in the basis `a`. -/
noncomputable def stripStart (b : CheckBasis) (W : Windows) (a : CheckBasis)
    (f : ℤ × ℤ × ℤ → F2) (q : Qubit m T) : F2 := seamRegion b W a f 0 (q.role a)

theorem framed_seamFrame (n : ℕ) {r : Qubit m T → F2}
    (h : ∀ q, IsIdleSeamAncilla b W q → r q = 0) :
    Pauli.framed (seamFrame b W a n) r = Pauli.framed (frame a n) r :=
  framed_congr (fun _ => rfl) fun q hq => ite_eq_right fun h' => hq (h q h')

theorem seamRegion_idle (f : ℤ × ℤ × ℤ → F2) (n : ℕ) {q : Qubit m T}
    (h : IsIdleSeamAncilla b W q) : seamRegion b W a f n q = 0 := ite_eq_left h

/-- **An operator at the end of the circuit moves to the start.** The sign is the parity of the
outcomes plus the sum of the function over the ends of the links of the faults. -/
theorem strip_heisenberg {f : ℤ × ℤ × ℤ → F2} (hW : W.Valid T) (hf : IsSeamFun b m T W a f)
    (E : Finset (seamCircuit b m T W).Mech) (p : (seamCircuit b m T W).Branch E) :
    Pauli.toMatrix (stripEndOp b m T W a f) * (seamCircuit b m T W).noisyKraus E p =
      F2.sign ℂ (stripMask b m T W a f ⬝ᵥ (seamCircuit b m T W).outcomes E p +
        ∑ μ ∈ E, (seamLab b m T W a μ).elim 0 (endSum f)) •
        ((seamCircuit b m T W).noisyKraus E p *
          Pauli.toMatrix (startOp a (stripStart b W a f))) := by
  have h := (isRegionT_seam hW hf).toMatrix_mul_noisyKraus E p
  have h0 : Pauli.framed (seamFrame b W a 0) (seamRegion b W a f 0) =
      (startOp a (stripStart b W a f) : Pauli (Qubit m T)) := by
    rw [framed_seamFrame 0 fun q hq => seamRegion_idle f 0 hq]
    exact framed_congr (fun q => by unfold stripStart; rw [Qubit.role_role]) fun _ _ => rfl
  rw [sum_congr rfl fun μ _ => faultSign_seam hW hf μ, h0] at h
  exact h

/-! ### Inputs -/

/-- **An input of the circuit**: a state that the checks of both bases of the patches fix, with the
ancillas in `|0⟩` and the qubits of the seams in the state `|0⟩` of the basis `b`. The check of the
basis `b` next to a seam is the check of the merged strip: the qubits of the seam in it have known
values. -/
structure IsStripInput (b : CheckBasis) (m T : ℕ) (W : Windows) (ψ : (Qubit m T → F2) → ℂ) :
    Prop where
  /-- The checks of the preserved basis. -/
  preserved : ∀ (i : Fin m) Y, Fixes b ψ (checkSupport i Y)
  /-- The checks of the measured basis, without the checks on the seams. -/
  measured : ∀ (i : Fin m) Y, ¬ W.cut i → Fixes b.other ψ (checkSupport i Y)
  /-- The qubits of the seams. -/
  seam : ∀ i Y : Fin m, W.cut Y → Fixes b ψ (Pi.single (Qubit.v i Y) 1)
  /-- The ancillas of the preserved basis. -/
  ancilla : ∀ r i Y, Fixes b ψ (Pi.single (Qubit.za r i Y) 1)
  /-- The ancillas of the measured basis. -/
  ancilla_other : ∀ r i Y, Fixes b.other ψ (Pi.single (Qubit.za r i Y) 1)

variable {ψ : (Qubit m T → F2) → ℂ}

/-! ### The operators at the start -/

theorem isSeamQubit_role {q : Qubit m T} (h : IsData q) :
    IsSeamQubit b W (q.role b) ↔ ∃ i Y, q = .v i Y ∧ W.cut Y := by
  unfold IsSeamQubit
  rw [Qubit.role_role]
  cases q with
  | h X Y => exact ⟨False.elim, by rintro ⟨_, _, ⟨⟩, _⟩⟩
  | v i Y => exact ⟨fun h => ⟨i, Y, rfl, h⟩, by rintro ⟨_, _, ⟨⟩, h⟩; exact h⟩
  | _ => exact h.elim

theorem isSeamQubit_role_other {q : Qubit m T} (h : IsData q) :
    IsSeamQubit b W (q.role b.other) ↔ ∃ i Y, q = .v i Y ∧ W.cut i := by
  cases b <;> cases q <;> simp [IsSeamQubit, CheckBasis.other, Qubit.role, Qubit.transpose]

/-- A qubit of a seam has the role `v` in both bases. -/
theorem IsSeamQubit.role_eq {q : Qubit m T} (h : IsSeamQubit b W q) (a : CheckBasis) :
    ∃ i Y, q.role a = .v i Y := by
  cases a <;> cases b <;> cases q <;> first | exact ⟨_, _, rfl⟩ | exact h.elim

/-- On a data qubit off the seams the operator at the start is that of the memory experiment. -/
theorem stripStart_data {f : ℤ × ℤ × ℤ → F2} {q : Qubit m T} (hd : IsData q)
    (hs : ¬ IsSeamQubit b W (q.role a)) : stripStart b W a f q = potential a f 0 q := by
  have hd' : IsData (q.role a) := (isData_role a q).2 hd
  unfold stripStart seamRegion
  rw [ite_eq_right fun h => h.not_isData hd', ite_eq_right hs, ite_eq_left hd', Qubit.role_role,
    min_eq_left (Nat.zero_le _)]

/-- On a qubit of a seam the operator at the start is the region at the preparation. -/
theorem stripStart_seam {f : ℤ × ℤ × ℤ → F2} {q : Qubit m T} (hs : IsSeamQubit b W (q.role a))
    (h0 : potential a f (8 * W.start b (q.role a)) q = 0) : stripStart b W a f q = 0 := by
  unfold stripStart seamRegion
  rw [ite_eq_right fun h => h.not_isData hs.isData, ite_eq_left hs, Qubit.role_role,
    max_eq_right (Nat.zero_le _), h0, ite_self]

/-- The ancillas with the role `xa` are not in an operator at the start. -/
theorem stripStart_xa {f : ℤ × ℤ × ℤ → F2} (r : Fin (T + 1)) (X : Fin (m + 1)) (Y : Fin m) :
    stripStart b W a f (.xa r X Y) = 0 := by
  have hd' : ¬ IsData ((Qubit.xa r X Y : Qubit m T).role a) := fun h => (isData_role a _).1 h
  unfold stripStart seamRegion
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h2.isData hd'
  · rfl
  · rw [Qubit.role_role]
    exact potential_xa_eq_zero f (by omega) (by omega) (by omega) X Y

/-- In the measured basis the qubits of the seams are not in an operator at the start. -/
theorem stripStart_seam_measured (hab : a ≠ b) {f : ℤ × ℤ × ℤ → F2} (hf : IsStripFun m W f)
    {q : Qubit m T} (hs : IsSeamQubit b W (q.role a)) : stripStart b W a f q = 0 := by
  refine stripStart_seam hs ?_
  have h := potential_absent (T := T) (n := 8 * W.start b (q.role a)) hab hf
    (Or.inl ⟨hs, Or.inl le_rfl⟩)
  rwa [Qubit.role_role] at h

/-! ### Detectors -/

theorem isStripFun_det (hW : W.Valid T) (d : StripDet m T W) :
    IsStripFun m W (vertexFun {detPos d.val}) where
  left := ⟨0, (vertexFun_det_side d.val).1⟩
  right := ⟨0, (vertexFun_det_side d.val).2⟩
  past k hk := ⟨0, fun t Y ht => ite_eq_right fun h' => d.property (by
    simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq] at h'
    obtain rfl : d.val.2.1.val = k := by omega
    exact ⟨hk, by omega⟩)⟩
  future k hk := ⟨0, fun t Y ht => ite_eq_right fun h' => d.property (by
    have := hW k hk
    simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq] at h'
    obtain rfl : d.val.2.1.val = k := by omega
    exact ⟨hk, by omega⟩)⟩

/-- **The detectors of the preserved basis** measure operators that fix an input. -/
theorem IsStripInput.fixes_preserved (h : IsStripInput b m T W ψ) (d : Det m T) :
    Fixes b ψ (stripStart b W b (vertexFun {detPos d})) := by
  refine fixes_of_agree (r' := if d.1.val = 0 then checkSupport d.2.1 d.2.2 else 0)
    (fun _ _ _ => stripStart_xa _ _ _) (fun _ _ _ => by split_ifs <;> rfl) (fun X Y => ?_)
    (fun i Y => ?_) (fun t i Y => h.ancilla t i Y) ?_
  · have hs : ¬ IsSeamQubit b W ((Qubit.h X Y : Qubit m T).role b) := fun hs => by
      obtain ⟨_, _, ⟨⟩, _⟩ := (isSeamQubit_role (by trivial)).1 hs
    rw [stripStart_data (by trivial) hs, potential_det_data (by trivial)]
    split_ifs <;> rfl
  · by_cases hY : W.cut Y
    · exact Or.inr (h.seam i Y hY)
    · left
      have hs : ¬ IsSeamQubit b W ((Qubit.v i Y : Qubit m T).role b) := fun hs => by
        obtain ⟨_, _, ⟨⟩, h1⟩ := (isSeamQubit_role (by trivial)).1 hs
        exact hY h1
      rw [stripStart_data (by trivial) hs, potential_det_data (by trivial)]
      split_ifs <;> rfl
  · split_ifs
    · exact h.preserved _ _
    · exact Fixes.zero

/-- **The detectors of the measured basis** measure operators that fix an input. -/
theorem IsStripInput.fixes_det (hW : W.Valid T) (h : IsStripInput b m T W ψ)
    (d : StripDet m T W) :
    Fixes b.other ψ (stripStart b W b.other (vertexFun {detPos d.val})) := by
  have hd := d.property
  have hab : b.other ≠ b := by cases b <;> decide
  refine fixes_of_agree
    (r' := if d.val.1.val = 0 then checkSupport d.val.2.1 d.val.2.2 else 0)
    (fun _ _ _ => stripStart_xa _ _ _) (fun _ _ _ => by split_ifs <;> rfl) (fun X Y => ?_)
    (fun i Y => Or.inl ?_) (fun t i Y => h.ancilla_other t i Y) ?_
  · have hs : ¬ IsSeamQubit b W ((Qubit.h X Y : Qubit m T).role b.other) := fun hs => by
      obtain ⟨_, _, ⟨⟩, _⟩ := (isSeamQubit_role_other (by trivial)).1 hs
    rw [stripStart_data (by trivial) hs, potential_det_data (by trivial)]
    split_ifs <;> rfl
  · by_cases hi : W.cut i
    · rw [stripStart_seam_measured hab (isStripFun_det hW d)
        ((isSeamQubit_role_other (by trivial)).2 ⟨i, Y, rfl, hi⟩)]
      split_ifs with h0
      · refine (ite_eq_right fun h' => hd ?_).symm
        rw [← h'.1]
        exact ⟨hi, Or.inl (by omega)⟩
      · rfl
    · have hs : ¬ IsSeamQubit b W ((Qubit.v i Y : Qubit m T).role b.other) := fun hs => by
        obtain ⟨_, _, ⟨⟩, h1⟩ := (isSeamQubit_role_other (by trivial)).1 hs
        exact hi h1
      rw [stripStart_data (by trivial) hs, potential_det_data (by trivial)]
      split_ifs <;> rfl
  · split_ifs with h0
    · exact h.measured _ _ fun hi => hd ⟨hi, Or.inl (by omega)⟩
    · exact Fixes.zero

/-! ### Columns -/

/-- The qubits `h X Y` with the coefficients `g X`. -/
def columnParity (g : ℕ → F2) : Qubit m T → F2
  | .h X _ => g X
  | _ => 0

theorem columnParity_add (g g' : ℕ → F2) :
    (columnParity (g + g') : Qubit m T → F2) = columnParity g + columnParity g' := by
  funext q
  cases q <;> rfl

/-- The potential of a function that depends only on the column. -/
theorem potential_column {f : ℤ × ℤ × ℤ → F2} {F : ℕ → F2}
    (hf : ∀ (t : ℤ) (X : ℕ) (Y : ℤ), f (t, X, Y) = F X) {n : ℕ} (hn : n ≤ 8 * T + 7)
    (q : Qubit m T) (hq : IsData q ∨ (n = 0 ∨ n = measStep q)) :
    potential a f n q = columnParity (fun X => F X + F (X + 1)) q := by
  have hcc : ∀ x : F2, x + x = 0 := CharTwo.add_self_eq_zero
  have hf' : ∀ (t : ℤ) (X : ℕ) (Y : ℤ), f (t, (X : ℤ) + 1, Y) = F (X + 1) := fun t X Y => by
    rw [← hf t (X + 1) Y]
    push_cast
    rfl
  cases q with
  | h X Y =>
    rw [potential_h _ hn rfl rfl, hf, hf']
    rfl
  | v i Y =>
    rw [potential_v _ hn rfl rfl, hf', hf', hcc]
    rfl
  | za r i Y =>
    by_cases hr : n ≤ 8 * r + 7
    · rw [potential_za _ hr, hf', hf', hcc]
      rfl
    · exact potential_za_eq_zero _ (by omega) _ _
  | xa r X Y =>
    have h : n = 0 ∨ n = 8 * r.val + 7 := (hq.resolve_left id)
    exact potential_xa_eq_zero _ (by omega) (by omega) (by omega) _ _

/-- **A function of the column at the start.** -/
theorem stripStart_column {f : ℤ × ℤ × ℤ → F2} {F : ℕ → F2} (hW : W.Valid T)
    (hf : ∀ (t : ℤ) (X : ℕ) (Y : ℤ), f (t, X, Y) = F X) :
    (stripStart b W a f : Qubit m T → F2) = columnParity fun X => F X + F (X + 1) := by
  funext q
  by_cases hd : IsData q
  · by_cases hs : IsSeamQubit b W (q.role a)
    · have h1 : (columnParity fun X => F X + F (X + 1)) q = 0 := by
        obtain ⟨i, Y, hq⟩ := hs.role_eq a
        rw [Qubit.role_role] at hq
        rw [hq]
        rfl
      have h2 := hs.window hW
      rw [stripStart_seam hs ((potential_column hf (by omega) q (Or.inl hd)).trans h1), h1]
    · rw [stripStart_data hd hs, potential_column hf (by omega) q (Or.inl hd)]
  · have hd' : ¬ IsData (q.role a) := fun h => hd ((isData_role a q).1 h)
    unfold stripStart seamRegion
    split_ifs with h1 h2 h3
    · cases q <;> first | rfl | exact absurd trivial hd
    · exact absurd h2.isData hd'
    · exact absurd h2.isData hd'
    · rw [Qubit.role_role, potential_column hf (by omega) q (Or.inr (Or.inl rfl))]

/-- A region after the last step: only on the data qubits off the seams. -/
theorem seamRegion_end (hW : W.Valid T) (f : ℤ × ℤ × ℤ → F2) (q : Qubit m T) :
    seamRegion b W a f (8 * T + 8) q = 0 ∨ (IsData q ∧ ¬ IsSeamQubit b W q ∧
      seamRegion b W a f (8 * T + 8) q = potential a f (8 * T + 7) (q.role a)) := by
  unfold seamRegion
  by_cases h1 : IsIdleSeamAncilla b W q
  · exact Or.inl (ite_eq_left h1)
  rw [ite_eq_right h1]
  by_cases h2 : IsSeamQubit b W q
  · have := h2.window hW
    rw [ite_eq_left h2]
    exact Or.inl (ite_eq_right (by omega))
  rw [ite_eq_right h2]
  by_cases h3 : IsData q
  · rw [ite_eq_left h3, min_eq_right (by omega)]
    exact Or.inr ⟨h3, h2, rfl⟩
  · rw [ite_eq_right h3]
    exact Or.inl (potential_data_last _ (by omega))

theorem columnParity_of_not_isData {g : ℕ → F2} {q : Qubit m T} (h : ¬ IsData q) :
    columnParity g q = 0 := by
  cases q <;> first | rfl | exact absurd trivial h

/-- **A function of the column at the end** gives the same operator. -/
theorem stripEndOp_column {f : ℤ × ℤ × ℤ → F2} {F : ℕ → F2} (hW : W.Valid T)
    (hf : ∀ (t : ℤ) (X : ℕ) (Y : ℤ), f (t, X, Y) = F X) :
    (stripEndOp b m T W a f : Pauli (Qubit m T)) =
      startOp a (columnParity fun X => F X + F (X + 1)) := by
  have key : ∀ q : Qubit m T, seamRegion b W a f (8 * T + 8) q =
      columnParity (fun X => F X + F (X + 1)) (q.role a) := by
    intro q
    by_cases hd : IsData q
    · have hd' : IsData (q.role a) := (isData_role a q).2 hd
      by_cases hs : IsSeamQubit b W q
      · obtain ⟨i, Y, hq⟩ := hs.role_eq a
        rw [hq]
        rcases seamRegion_end hW f q with h | ⟨-, h, -⟩
        · exact h
        · exact absurd hs h
      · unfold seamRegion
        rw [ite_eq_right fun h => h.not_isData hd, ite_eq_right hs, ite_eq_left hd,
          min_eq_right (by omega), potential_column hf le_rfl _ (Or.inl hd')]
    · rw [columnParity_of_not_isData fun h => hd ((isData_role a q).1 h)]
      rcases seamRegion_end hW f q with h | ⟨h, -, -⟩
      · exact h
      · exact absurd h hd
  unfold stripEndOp
  refine framed_congr key fun q hq => ?_
  have hd : IsData q := by
    by_contra hd
    exact hq (columnParity_of_not_isData fun h => hd ((isData_role a q).1 h))
  unfold seamFrame
  rw [ite_eq_right fun h => h.not_isData hd, frame_of_isData hd, frame_of_isData hd]

/-- A function of the column has no outcomes. -/
theorem stripMask_column {f : ℤ × ℤ × ℤ → F2} {F : ℕ → F2} (hW : W.Valid T)
    (hf : ∀ (t : ℤ) (X : ℕ) (Y : ℤ), f (t, X, Y) = F X) : stripMask b m T W a f = 0 := by
  have h : (seamParity b W a f : Qubit m T → F2) = 0 := by
    funext q
    unfold seamParity
    split_ifs with h1 h2 h3
    · rfl
    · obtain ⟨i, Y, hq⟩ := h2.role_eq a
      have := h2.window hW
      rw [hq, potential_column hf (n := 8 * W.stop b q - 1) (by omega) _ (Or.inl (by trivial))]
      rfl
    · rfl
    · have h4 : measStep q ≤ 8 * T + 7 := by
        cases q <;> simp only [measStep] <;> omega
      rw [potential_column hf h4 _ (Or.inr (Or.inr (measStep_role a q).symm))]
      exact columnParity_of_not_isData fun h => h3 ((isData_role a q).1 h)
  unfold stripMask
  rw [h]
  exact funext fun i => zero_dotProduct _

/-! ### Outcomes -/

theorem isStripFun_past (hW : W.Valid T) {c : ℕ} (hc : W.cut c) (hcm : c < m) :
    IsStripFun m W (vertexFun (pastSet m W c)) := by
  obtain ⟨-, hn1, hn2⟩ := W.next_spec hcm
  refine ⟨⟨0, fun t Y => ite_eq_right fun h => ?_⟩, ⟨0, fun t Y => ite_eq_right fun h => ?_⟩,
    fun k hk => ?_, fun k hk => ⟨0, fun t Y ht => ite_eq_right fun h => ?_⟩⟩
  · simp only [pastSet, Set.mem_ofPred_eq] at h
    omega
  · simp only [pastSet, Set.mem_ofPred_eq] at h
    omega
  · by_cases hkc : k = c
    · subst hkc
      exact ⟨1, fun t Y ht => ite_eq_left (Or.inl ⟨rfl, ht⟩)⟩
    · refine ⟨0, fun t Y ht => ite_eq_right fun h => ?_⟩
      simp only [pastSet, Set.mem_ofPred_eq] at h
      have := hn2 k
      have : c < k → W.next m c ≤ k := fun h' => hn2 k h' hk
      omega
  · have h1 := hW k hk
    have h2 : c < k → W.next m c ≤ k := fun h' => hn2 k h' hk
    simp only [pastSet, Set.mem_ofPred_eq] at h
    by_cases hkc : k = c
    · subst hkc
      omega
    · omega

/-- **The outcome of the merge at the seam `c`** measures the product of the logical operators of
the patches that end at the columns `c` and `W.next m c`. -/
theorem IsStripInput.fixes_past (hW : W.Valid T) (h : IsStripInput b m T W ψ) {c : ℕ}
    (hc : W.cut c) (hcm : c < m) :
    Fixes b.other ψ (stripStart b W b.other (vertexFun (pastSet m W c)) +
      columnParity fun X => (if X = c then 1 else 0) + if X = W.next m c then 1 else 0) := by
  have hab : b.other ≠ b := by cases b <;> decide
  have hl := lag_mem b.other
  have hf := isStripFun_past hW hc hcm
  obtain ⟨⟨hn0, -⟩, hn1, hn2⟩ := W.next_spec hcm
  -- the function at time zero
  have h0 : ∀ X : ℕ, ∀ Y : ℤ, vertexFun (pastSet m W c) (((0 : ℕ) : ℤ), (X : ℤ), Y) =
      if c + 1 ≤ X ∧ X ≤ W.next m c then 1 else 0 := by
    intro X Y
    have h1 : (((0 : ℕ) : ℤ), (X : ℤ), Y) ∈ pastSet m W c ↔ c + 1 ≤ X ∧ X ≤ W.next m c := by
      simp only [pastSet, Set.mem_ofPred_eq]
      omega
    by_cases hX : c + 1 ≤ X ∧ X ≤ W.next m c
    · rw [ite_eq_left hX]
      exact ite_eq_left (h1.2 hX)
    · rw [ite_eq_right hX]
      exact ite_eq_right (mt h1.1 hX)
  have h0' : ∀ X : ℕ, ∀ Y : ℤ, vertexFun (pastSet m W c) (((0 : ℕ) : ℤ), (X : ℤ) + 1, Y) =
      if c + 1 ≤ X + 1 ∧ X + 1 ≤ W.next m c then 1 else 0 := by
    intro X Y
    rw [← h0 (X + 1) Y]
    push_cast
    rfl
  refine fixes_of_agree (r' := 0) (fun t X Y => ?_) (fun _ _ _ => rfl) (fun X Y => ?_)
    (fun i Y => Or.inl ?_) (fun t i Y => h.ancilla_other t i Y) Fixes.zero
  · rw [Pi.add_apply, stripStart_xa]
    rfl
  · have hs : ¬ IsSeamQubit b W ((Qubit.h X Y : Qubit m T).role b.other) := fun hs => by
      obtain ⟨_, _, ⟨⟩, _⟩ := (isSeamQubit_role_other (by trivial)).1 hs
    rw [Pi.add_apply, stripStart_data (by trivial) hs,
      potential_h _ (s := 0) (s' := 0) (by omega) (by omega) (by omega), h0, h0']
    simp only [columnParity]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [Pi.add_apply]
    refine (add_zero _).trans ?_
    by_cases hi : W.cut i
    · exact stripStart_seam_measured hab hf
        ((isSeamQubit_role_other (by trivial)).2 ⟨i, Y, rfl, hi⟩)
    · have hs : ¬ IsSeamQubit b W ((Qubit.v i Y : Qubit m T).role b.other) := fun hs => by
        obtain ⟨_, _, ⟨⟩, h1⟩ := (isSeamQubit_role_other (by trivial)).1 hs
        exact hi h1
      rw [stripStart_data (by trivial) hs,
        potential_v _ (s := 0) (s' := 0) (by omega) (by omega) (by omega), h0', h0',
        CharTwo.add_self_eq_zero]
      rfl

/-- **The outcome of a merge** is not an operator at the end. -/
theorem stripEndOp_past (hW : W.Valid T) {c : ℕ} (hc : W.cut c) :
    stripEndOp b m T W a (vertexFun (pastSet m W c)) = 1 := by
  have hl := lag_mem a
  have hct := hW c hc
  have h0 : ∀ x Y : ℤ, vertexFun (pastSet m W c) ((T : ℤ) + 1, x, Y) = 0 := fun x Y =>
    ite_eq_right fun h => by
      simp only [pastSet, Set.mem_ofPred_eq] at h
      omega
  have h : (seamRegion b W a (vertexFun (pastSet m W c)) (8 * T + 8) : Qubit m T → F2) = 0 := by
    funext q
    rcases seamRegion_end hW (vertexFun (pastSet m W c)) q with h | ⟨h, -, h1⟩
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
  unfold stripEndOp
  rw [h]
  exact Pauli.framed_zero _

end FowlerCircuit.Strip

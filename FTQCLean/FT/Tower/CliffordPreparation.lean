/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.OutputTower
import FTQCLean.Clifford.Synthesis

/-!
# Factories for the states of Clifford circuits

A list `W` of Hadamard, phase and controlled-NOT gates with the matrix `U` gives the circuit
`prepareC W`: prepare every qubit in `|0⟩`, apply the gates, and wait once on every qubit. The
Steane tower over this circuit is a factory for `U |0…0⟩`.

## Main statements

* `STower.prepareC`, `STower.sum_outVal_prepareC`: the circuit and its output without faults.
* `STower.prepareOut`: the circuit with its outputs and their regions.
* `STower.factory_out` (**a Clifford factory**): the output of the tower, corrected from the record,
  is `U |0…0⟩` with a Pauli error, which is zero on every output without a witness in the faults,
  unless the whole factory fails.

## Restrictions

As in `FTQCLean.FT.Tower.OutputTower`. The gates act one after another. **Idle qubits have no
faults during the gates**: `prepareC` lists one wait for every qubit at the end, but no waits for
the qubits that a gate does not touch.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 5.
-/

open Finset Matrix CSSTower STower HTower

namespace STower

section Prepare

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The gates of a circuit that are locations: the Hadamard, the phase and the controlled-NOT
gate. -/
abbrev Gate (Q : Type) [Fintype Q] [DecidableEq Q] := {g : CliffordGate Q // g.IsHSCNOT}

/-- The location of a gate; the Hadamard and the phase gates are flagged waits. -/
def gateOp : Gate Q → Op Q
  | ⟨.H j, _⟩ => .wait j
  | ⟨.S j, _⟩ => .wait j
  | ⟨.CNOT c t h, _⟩ => .cnot c t h

/-- The gate is a Hadamard gate. -/
def gateHad : Gate Q → Bool
  | ⟨.H _, _⟩ => true
  | _ => false

/-- The gate is a phase gate. -/
def gatePh : Gate Q → Bool
  | ⟨.S _, _⟩ => true
  | _ => false

/-- The labels of `prepareC`: a preparation of every qubit, the gates, a wait on every qubit. -/
abbrev PLab (W : List (Gate Q)) := Q ⊕ Fin W.length ⊕ Q

/-- The locations of `prepareC`. -/
noncomputable def prepareProg (W : List (Gate Q)) : List (PLab W × Op Q) :=
  (univ : Finset Q).toList.map (fun q => (Sum.inl q, .prep q)) ++
    ((List.finRange W.length).map (fun j => (Sum.inr (Sum.inl j), gateOp W[j])) ++
      (univ : Finset Q).toList.map fun q => (Sum.inr (Sum.inr q), .wait q))

/-- The Hadamard gates of `prepareC`. -/
def prepareHad (W : List (Gate Q)) : PLab W → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun j => gateHad W[j]) fun _ => false)

/-- The phase gates of `prepareC`. -/
def preparePh (W : List (Gate Q)) : PLab W → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun j => gatePh W[j]) fun _ => false)

/-- **The circuit that prepares `U |0…0⟩`**, `U` the matrix of the gates `W`: prepare all qubits in
`|0⟩`, apply the gates, wait once on every qubit. -/
noncomputable def prepareC (W : List (Gate Q)) : Circuit Unit where
  Q := Q
  L := PLab W
  prog := prepareProg W
  nodup := by
    simp only [prepareProg, List.map_append, List.map_map, Function.comp_def]
    refine List.Nodup.append ((nodup_toList _).map Sum.inl_injective) (List.Nodup.append
      ((List.nodup_finRange _).map (Sum.inr_injective.comp Sum.inl_injective))
      ((nodup_toList _).map (Sum.inr_injective.comp Sum.inr_injective)) ?_) ?_
    · intro x hx hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, -, h⟩ := List.mem_map.1 hy
      simp at h
    · intro x hx hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      rcases List.mem_append.1 hy with hy | hy <;>
      · obtain ⟨q, -, h⟩ := List.mem_map.1 hy
        simp at h
  complete := by
    rintro (q | j | q) <;> simp [prepareProg]
  basis _ := false
  readout _ := ()
  had := prepareHad W
  ph := preparePh W
  dg _ := false

/-- The matrix of the gates. -/
noncomputable def gatesMat (W : List (Gate Q)) : Matrix (Q → F2) (Q → F2) ℂ :=
  CliffordCircuit.toMatrix (W.map Subtype.val)

theorem pmat_zero : pmat (0 : Q → F2) 0 = 1 := map_one _

theorem skraus_gate (g : Gate Q) (m : Bool) :
    skraus false (gateHad g) (gatePh g) false (gateOp g) 0 m =
      if m then 0 else g.val.toMatrix := by
  obtain ⟨g, hg⟩ := g
  cases g with
  | H j => cases m <;> simp [skraus, hkraus, baseH, gateHad, gatePh, gateOp, faultX_zero,
      faultZ_zero, pmat_zero, CliffordGate.toMatrix]
  | S j => cases m <;> simp [skraus, gatePh, gateOp, faultX_zero, faultZ_zero, pmat_zero, sgate,
      CliffordGate.toMatrix]
  | CNOT c t h => cases m <;> simp [skraus, hkraus, baseH, baseKraus, gateOp, faultX_zero,
      faultZ_zero, pmat_zero, CliffordGate.toMatrix]
  | CZ a b h => exact hg.elim
  | pauli P => exact hg.elim

/-- A gate without fault acts in the Heisenberg picture by conjugation. -/
theorem pmatO_gate (g : Gate Q) (W : PW Q) :
    pmatO (W.bind (sstep false (gateHad g) (gatePh g) false false (gateOp g) 0)) =
      (g.val.toMatrix)ᴴ * pmatO W * g.val.toMatrix := by
  rw [← skraus_heisO, Fintype.sum_bool]
  simp [skraus_gate]

/-- Gates without faults. -/
theorem pmatO_gates {L : Type} (β had ph dg : L → Bool) (G : List (L × Gate Q))
    (h : ∀ x ∈ G, β x.1 = false ∧ had x.1 = gateHad x.2 ∧ ph x.1 = gatePh x.2 ∧ dg x.1 = false)
    (W : PW Q) :
    pmatO (sback β had ph dg 0 0 (G.map fun x => (x.1, gateOp x.2)) W) =
      (gatesMat (G.map Prod.snd))ᴴ * pmatO W * gatesMat (G.map Prod.snd) := by
  induction G with
  | nil => simp [sback_nil, gatesMat, CliffordCircuit.toMatrix]
  | cons x G ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h x List.mem_cons_self
    rw [List.map_cons, sback_cons]
    simp only [h1, h2, h3, h4, Pi.zero_apply]
    refine (pmatO_gate x.2 _).trans ?_
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp only [gatesMat, List.map_cons, CliffordCircuit.toMatrix, conjTranspose_mul,
      Matrix.mul_assoc]

theorem sstep_wait_zero (q : Q) (W : PW Q) :
    W.bind (sstep false false false false false (.wait q) 0) = W := by
  cases W with
  | none => rfl
  | some w => simp [sstep, hstep, hbase, fsgn_zero, liftW, sgn4]

theorem pmat4_zero_zero (w : PV Q) :
    pmat4 w 0 0 = if w.2.1 = 0 then Pauli.phaseChar w.1 else 0 := by
  obtain ⟨k, u, v⟩ := w
  simp only [pmat4, Matrix.smul_apply, pmat_apply, smul_eq_mul, zero_add, dotProduct_zero, sg_zero]
  have h : (0 : Q → F2) = toF u ↔ u = 0 :=
    ⟨fun h => toF_injective h.symm, fun h => by rw [h, toF_zero]⟩
  simp [h]

/-- A preparation of `|0⟩` without fault does not change the vacuum value. -/
theorem pmatO_prep (q : Q) (W : PW Q) :
    pmatO (W.bind (sstep false false false false false (.prep q) 0)) 0 0 = pmatO W 0 0 := by
  cases W with
  | none => rfl
  | some w =>
    obtain ⟨k, u, v⟩ := w
    simp only [Option.bind_some, sstep, hstep, hbase, fsgn_zero, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp only [liftW, Option.map_none, pmatO, Matrix.zero_apply]
      rw [pmat4_zero_zero, ite_eq_right fun h0 : u = 0 => by simp [h0] at h]
    · simp [liftW, pmatO, pmat4_zero_zero, sgn4]

/-- The Heisenberg evolution of `prepareC` without faults, in the vacuum. -/
theorem pmatO_prepareProg (W : List (Gate Q)) (V : PW Q) :
    pmatO (sback (fun _ => false) (prepareHad W) (preparePh W) (fun _ => false) 0 0
      (prepareProg W) V) 0 0 = ((gatesMat W)ᴴ * pmatO V * gatesMat W) 0 0 := by
  rw [prepareProg, sback_append, sback_append]
  have h1 : ∀ (l : List Q) (V : PW Q), sback (fun _ => false) (prepareHad W) (preparePh W)
      (fun _ => false) 0 0 (l.map fun q => ((Sum.inr (Sum.inr q) : PLab W), .wait q)) V = V := by
    intro l V
    induction l with
    | nil => rfl
    | cons q l ih => exact (congrArg (Option.bind · _) ih).trans (sstep_wait_zero q V)
  have h2 : ∀ (l : List Q) (V : PW Q), pmatO (sback (fun _ => false) (prepareHad W) (preparePh W)
      (fun _ => false) 0 0 (l.map fun q => ((Sum.inl q : PLab W), .prep q)) V) 0 0 =
        pmatO V 0 0 := by
    intro l V
    induction l with
    | nil => rfl
    | cons q l ih => exact (pmatO_prep q _).trans ih
  have h3 := pmatO_gates (fun _ => false) (prepareHad W) (preparePh W) (fun _ => false)
    ((List.finRange W.length).map fun j => ((Sum.inr (Sum.inl j) : PLab W), W[j])) (by
      intro x hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨rfl, rfl, rfl, rfl⟩) V
  rw [List.map_map, List.map_map] at h3
  have h4 : (List.finRange W.length).map
      (Prod.snd ∘ fun j => ((Sum.inr (Sum.inl j) : PLab W), W[j])) = W := by
    simp [Function.comp_def]
  rw [h4] at h3
  refine (h2 _ _).trans ?_
  rw [h1]
  exact congrFun (congrFun h3 0) 0

/-- **The ideal output of `prepareC`**, over all records, is `U |0…0⟩`. -/
theorem sum_outVal_prepareC (W : List (Gate Q)) (w : PV Q) :
    ∑ r, (prepareC W).outVal 0 w r = ((gatesMat W)ᴴ * pmat4 w * gatesMat W) 0 0 := by
  have h := (prepareC W).fourier_outVal 0 w 0
  have h0 : ∀ r : (prepareC W).L → Bool, chiR 0 r = 1 := fun r => by simp [chiR]
  simp only [h0, Complex.ofReal_one, one_mul] at h
  exact h.trans (pmatO_prepareProg W (some w))

/-- The number of locations of `prepareC`. -/
theorem card_prepareC (W : List (Gate Q)) :
    Fintype.card (prepareC W).L = 2 * Fintype.card Q + W.length := by
  change Fintype.card (PLab W) = _
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-! ### The outputs -/

omit [Fintype Q] [DecidableEq Q] in
theorem prepFirstH_preps {L : Type} (had : L → Bool) (f : Q → L) (l : List Q) :
    ∀ S : Set Q, PrepFirstH had S (l.map fun q => (f q, .prep q)) := by
  induction l with
  | nil => exact fun _ => trivial
  | cons q l ih => exact fun S => ih (insert q S)

omit [Fintype Q] [DecidableEq Q] in
theorem prepFirstH_univ {L : Type} (had : L → Bool) (P : List (L × Op Q)) :
    PrepFirstH had Set.univ P := by
  induction P with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => exact ih.mono (Set.subset_univ _ |>.trans (by simp))
    | cnot a b h => exact ⟨trivial, trivial, ih⟩
    | meas q => exact ⟨trivial, ih⟩
    | wait q => exact ⟨fun _ => trivial, ih⟩

/-- **The outputs of `prepareC`**: all qubits, with their last wait as region. -/
noncomputable def prepareOut (W : List (Gate Q)) : OutCircuit Unit Q where
  C := prepareC W
  o := id
  inj := Function.injective_id
  regs :=
    { reg := fun q => {l | l = (Sum.inr (Sum.inr q) : PLab W)}
      closed := fun q => by
        refine List.pairwise_append.2 ⟨?_, List.pairwise_append.2 ⟨?_, ?_, ?_⟩, ?_⟩
        · refine List.pairwise_of_forall_mem_list fun x hx y _ h => ?_
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
          cases h
        · refine List.pairwise_of_forall_mem_list fun x hx y _ h => ?_
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
          cases h
        · refine List.pairwise_of_forall_mem_list fun x hx y hy h ⟨z, h1, h2⟩ => ?_
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
          obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
          have e : b = a := (List.mem_singleton.1 h2).symm.trans (List.mem_singleton.1 h1)
          exact e ▸ h
        · intro x hx y _ h
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
          cases h
        · intro x hx y _ h
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
          cases h
      disjoint := fun q q' h => Set.disjoint_left.2 fun l h1 h2 =>
        h (Sum.inr_injective (Sum.inr_injective (h1.symm.trans h2)))
      only := fun q q' y hy h h' => by
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
          cases h
        · rcases List.mem_append.1 hy with hy | hy
          · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
            cases h
          · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
            exact (List.mem_singleton.1 h').trans (Sum.inr_injective (Sum.inr_injective h))
      last := fun q => (Sum.inr (Sum.inr q) : PLab W)
      last_mem := fun _ => rfl
      last_spec := fun q => by
        obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (Finset.mem_toList.2 (Finset.mem_univ q))
        have hnd := hl ▸ Finset.nodup_toList (univ : Finset Q)
        have hq : q ∉ l₂ := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
        refine ⟨(univ : Finset Q).toList.map (fun q => (Sum.inl q, .prep q)) ++
          ((List.finRange W.length).map (fun j => (Sum.inr (Sum.inl j), gateOp W[j])) ++
            l₁.map fun q => (Sum.inr (Sum.inr q), .wait q)),
          l₂.map fun q => (Sum.inr (Sum.inr q), .wait q), ?_, ?_, ?_⟩
        · have h1 : (univ : Finset Q).toList.map
              (fun q => ((Sum.inr (Sum.inr q) : PLab W), Op.wait q)) =
                l₁.map (fun q => (Sum.inr (Sum.inr q), .wait q)) ++
                  (Sum.inr (Sum.inr q), .wait q) ::
                    l₂.map fun q => (Sum.inr (Sum.inr q), .wait q) := by
            rw [hl, List.map_append, List.map_cons]
          change _ = prepareProg W
          rw [prepareProg, h1]
          exact (List.append_assoc _ _ _).trans (congrArg _ (List.append_assoc _ _ _))
        · intro y hy h
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
          have e : q = a := List.mem_singleton.1 h
          exact hq (by rw [e]; exact ha)
        · exact ⟨Sum.inl q, List.mem_append_left _
            (List.mem_map.2 ⟨q, Finset.mem_toList.2 (Finset.mem_univ q), rfl⟩)⟩
      plain := fun _ => ⟨rfl, rfl⟩ }
  pf := by
    refine PrepFirstH.append (prepFirstH_preps _ _ _ _) ((prepFirstH_univ _ _).mono fun q _ =>
      Or.inr ⟨Sum.inl q, List.mem_map.2 ⟨q, Finset.mem_toList.2 (Finset.mem_univ q), rfl⟩⟩)

/-- **A Clifford factory.** Let `W` be a list of Hadamard, phase and controlled-NOT gates on the
qubits `Q`, with the matrix `U`. For every fault path in `Φ` on the tower with `k` levels over
`prepareC W` whose faults contain no set of `common`, the output of the tower, corrected as its
record says and averaged over the records, is `U |0…0⟩` with a Pauli error `e`: the expectation of
every Pauli operator is that in `P_e U |0…0⟩`. The error on the qubit `q` is zero unless `Φ`
contains a set of `wit q`. -/
theorem factory_out (W : List (Gate Q)) (k : ℕ)
    {Φ : Finset (((prepareOut W).tower k).C.L)} {F : ((prepareOut W).tower k).C.L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) (hΦ : ∀ M ∈ (prepareOut W).common k, ¬ M ⊆ Φ) :
    ∃ e : (Q → Bool) × (Q → Bool),
      (∀ q, (∀ M ∈ (prepareOut W).wit q k, ¬ M ⊆ Φ) → e.1 q = false ∧ e.2 q = false) ∧
      ∀ a a' : Q → Bool,
        ∑ r : ((prepareOut W).tower k).C.L → Bool,
          sg (bf (sgnI ((prepareOut W).corT k r) a a')) *
            ((prepareOut W).tower k).C.outVal F (opI ((prepareOut W).tower k).o a a') r =
        sg (bf (sgnI e a a')) *
          ((gatesMat W)ᴴ * pmat (toF a) (toF a') * gatesMat W) 0 0 := by
  obtain ⟨G, e, h1, h2, h3⟩ := (prepareOut W).tower_out k hF
  refine ⟨e, h2, fun a a' => ?_⟩
  have h4 := sum_congr (rfl : (univ : Finset ((prepareOut W).C.L → Bool)) = univ)
    fun s _ => h3 a a' s
  rw [← mul_sum, h1 hΦ] at h4
  have h5 : opI (prepareOut W).o a a' = ((0, a, a') : PV Q) := by
    have : ∀ a : Q → Bool, Function.extend id a (fun _ => false) = a := fun a =>
      funext fun q => Function.injective_id.extend_apply a _ q
    exact Prod.ext rfl (Prod.ext (this a) (this a'))
  have h6 := sum_outVal_prepareC W (0, a, a')
  have h7 : pmat4 ((0, a, a') : PV Q) = pmat (toF a) (toF a') := by simp [pmat4]
  rw [h7] at h6
  rw [h5] at h4
  refine Eq.trans ?_ (h4.trans (congrArg _ h6))
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_mul, sum_ite_eq]
  simp

end Prepare

end STower

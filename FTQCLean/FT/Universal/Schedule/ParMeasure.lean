/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.GateSet
import FTQCLean.FT.ExRec.Hilbert.Memory.Compile

/-!
# Ideal circuits with intermediate measurements and classically controlled gates

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.1.1 and
Definition 10.1 (item 5): a circuit may measure qubits before its end, and the outcomes, after
a classical computation that is not counted, may decide which gates are applied later.

An ideal circuit of this kind (`MCircuit`) is a list of instructions on a register `ι` with
record slots `R`:

* `MInstr.gate g e s`: the gate `V g b` on the qubits `e`, where `b` is the content of the
  record slots `s`;
* `MInstr.meas q s`: the measurement of the qubit `q` in the computational basis, the outcome
  written into the slot `s`; every slot is written at most once, and holds `0` until then.

At the end every qubit is measured. The outcome law `mLaw` is that of the final measurement
together with the records. It is defined by the unnormalised branches of the state: one vector
for every content of the records.

The principle of deferred measurement turns such a circuit into a circuit of unitary gates on
the register `ι ⊕ R`, one qubit for every record slot: a measurement becomes a `CNOT` onto
the qubit of its slot, a controlled gate becomes the unitary `∑_b V g b ⊗ |b⟩⟨b|`. Its
measurement distribution on `|0…0⟩` is the outcome law of the circuit
(`mLaw_eq_gateSetLaw`), so the threshold theorem for unitary circuits followed by
measurements applies to it.

The gates and their classical controls come from a finite family, each gate reading finitely many
record slots; the classical computation between an outcome and the gates it controls is the
dependence of `V g b` on `b`. Theorem 10.4 for every finite family of instruments chosen by the
records is `CRec.threshold_instrument` (`FTQCLean.FT.Universal.Adaptive.InstrumentFinal`).

## Main definitions

* `MInstr`, `MCircuit`, `mLaw`: the circuits and their outcome law.
* `ctrlMat`, `ctrlU`, `cnotU`, `deferU`, `defer`: the deferred circuit.

## Main statements

* `ctrlMat_mem_unitaryGroup`, `embMat_ctrlMat_mulVec`, `embMat_cnot_mulVec`.
* `mLaw_eq_gateSetLaw`: the principle of deferred measurement.
-/

open Matrix

namespace HilbertMB

namespace MemTower

namespace FProg

open MagicRealize CompilingBudget MemEC

/-- **An instruction of an ideal circuit with measurements**, for gates `g` acting on `κ g`
qubits and reading `lam g` record slots, on the register `ι` with the record slots `R`. -/
inductive MInstr {G : Type} (κ lam : G → Type) (ι R : Type) : Type
  /-- The gate `g` on the qubits `e`, controlled by the record slots `s`. -/
  | gate (g : G) (e : κ g ↪ ι) (s : lam g ↪ R)
  /-- The measurement of the qubit `q`, the outcome written into the slot `s`. -/
  | meas (q : ι) (s : R)

/-- The record slot an instruction writes. -/
def MInstr.slot {G : Type} {κ lam : G → Type} {ι R : Type} : MInstr κ lam ι R → Option R
  | .gate _ _ _ => none
  | .meas _ s => some s

/-- **An ideal circuit with intermediate measurements and classically controlled gates**
(Definition 10.1, item 5): a list of instructions in which every record slot is written at
most once. -/
structure MCircuit {G : Type} (κ lam : G → Type) (ι R : Type) where
  /-- The instructions, in the order in which they act. -/
  instrs : List (MInstr κ lam ι R)
  /-- Every record slot is written at most once. -/
  nodup : (instrs.filterMap MInstr.slot).Nodup

/-! ### The controlled gates of the deferred circuit -/

section Ctrl

variable {K Λ : Type} [Fintype K] [DecidableEq K] [Fintype Λ] [DecidableEq Λ]

/-- **A gate controlled by qubits**: `∑_b V b ⊗ |b⟩⟨b|` on the qubits `K` of the gate and the
control qubits `Λ`. -/
noncomputable def ctrlMat (V : (Λ → F2) → Matrix.unitaryGroup (K → F2) ℂ) :
    Matrix (K ⊕ Λ → F2) (K ⊕ Λ → F2) ℂ :=
  Matrix.of fun x y =>
    if (fun a => x (.inr a)) = fun a => y (.inr a) then
      (V fun a => x (.inr a)).val (fun k => x (.inl k)) (fun k => y (.inl k))
    else 0

/-- A gate controlled by qubits is unitary. -/
theorem ctrlMat_mem_unitaryGroup (V : (Λ → F2) → Matrix.unitaryGroup (K → F2) ℂ) :
    ctrlMat V ∈ Matrix.unitaryGroup (K ⊕ Λ → F2) ℂ := by
  set e : (K ⊕ Λ → F2) ≃ (K → F2) × (Λ → F2) := Equiv.sumArrowEquivProdArrow K Λ F2
  have h : ctrlMat V = (Matrix.blockDiagonal fun b => (V b).val).submatrix e e := by
    ext x y
    simp only [ctrlMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply, e,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Function.comp_def]
  rw [h, Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix,
    submatrix_mul_equiv, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp_rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem (SetLike.coe_mem _)]
  rw [← Pi.one_def, blockDiagonal_one, submatrix_one_equiv]

/-- A gate controlled by qubits, as a unitary. -/
noncomputable def ctrlU (V : (Λ → F2) → Matrix.unitaryGroup (K → F2) ℂ) :
    Matrix.unitaryGroup (K ⊕ Λ → F2) ℂ :=
  ⟨ctrlMat V, ctrlMat_mem_unitaryGroup V⟩

end Ctrl

/-- The `CNOT` from the first to the second of two qubits. -/
noncomputable def cnotU : Matrix.unitaryGroup (Unit ⊕ Unit → F2) ℂ :=
  ⟨cxQ (Sum.inl ()) (Sum.inr ()), Matrix.mem_unitaryGroup_iff'.2 (cxQ_unitary Sum.inl_ne_inr)⟩

variable {G : Type} {κ lam : G → Type}

/-- **The qubits of a gate of the deferred circuit**: two for the `CNOT` of a measurement, the
qubits and the controls for a controlled gate. -/
def dκ (κ lam : G → Type) : Option G → Type
  | none => Unit ⊕ Unit
  | some g => κ g ⊕ lam g

instance [∀ g, Fintype (κ g)] [∀ g, Fintype (lam g)] : ∀ o, Fintype (dκ κ lam o)
  | none => inferInstanceAs (Fintype (Unit ⊕ Unit))
  | some g => inferInstanceAs (Fintype (κ g ⊕ lam g))

instance [∀ g, DecidableEq (κ g)] [∀ g, DecidableEq (lam g)] : ∀ o, DecidableEq (dκ κ lam o)
  | none => inferInstanceAs (DecidableEq (Unit ⊕ Unit))
  | some g => inferInstanceAs (DecidableEq (κ g ⊕ lam g))

instance [∀ g, Nonempty (κ g)] : ∀ o, Nonempty (dκ κ lam o)
  | none => inferInstanceAs (Nonempty (Unit ⊕ Unit))
  | some g => inferInstanceAs (Nonempty (κ g ⊕ lam g))

variable [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Fintype (lam g)]
  [∀ g, DecidableEq (lam g)]

/-- **The gates of the deferred circuit**: the `CNOT`, and the gates of the family controlled
by qubits. -/
noncomputable def deferU (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∀ o, Matrix.unitaryGroup (dκ κ lam o → F2) ℂ
  | none => cnotU
  | some g => ctrlU (V g)

variable {ι R : Type}

/-- **The deferred instruction** on the register `ι ⊕ R`: the controlled gate on its qubits
and the qubits of its slots, or the `CNOT` from the measured qubit to the qubit of the slot. -/
def defer : MInstr κ lam ι R → Σ o : Option G, dκ κ lam o ↪ ι ⊕ R
  | .gate g e s => ⟨some g, e.sumMap s⟩
  | .meas q s => ⟨none, (Function.Embedding.punit q).sumMap (Function.Embedding.punit s)⟩

/-! ### The outcome law -/

variable [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

/-- **One instruction on the branches**: `Ψ ρ` is the unnormalised state of the register on the
branch in which the records are `ρ`. A gate acts on every branch as the unitary selected by
the records; a measurement into the slot `s` sends the branch with `ρ s = 0` to the two
branches of its outcome. -/
noncomputable def mStep (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ) :
    MInstr κ lam ι R → ((R → F2) → (ι → F2) → ℂ) → (R → F2) → (ι → F2) → ℂ
  | .gate g e s, Ψ => fun ρ =>
      CompilingEmbedded.embMat e (V g fun a => ρ (s a)).val *ᵥ Ψ ρ
  | .meas q s, Ψ => fun ρ x => if x q = ρ s then Ψ (Function.update ρ s 0) x else 0

/-- **The branches after a list of instructions**, from `|0…0⟩` with all records `0`. -/
noncomputable def mRun (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (MInstr κ lam ι R)) : (R → F2) → (ι → F2) → ℂ :=
  c.foldl (fun Ψ a => mStep V a Ψ) fun ρ x => if ρ = 0 ∧ x = 0 then 1 else 0

/-- **The outcome law of an ideal circuit with measurements**: the probability of the final
computational-basis measurement of the register together with the records. -/
noncomputable def mLaw (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (MInstr κ lam ι R)) (y : ι ⊕ R → F2) : ℝ :=
  ‖mRun V c (fun s => y (.inr s)) (fun q => y (.inl q))‖ ^ 2

omit [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Fintype (lam g)]
  [∀ g, DecidableEq (lam g)] in
/-- **A controlled gate of the deferred circuit acts on every branch of the records as the
selected gate.** -/
theorem embMat_ctrlMat_mulVec {K Λ : Type} [Fintype K] [DecidableEq K] [Fintype Λ]
    (e : K ↪ ι) (s : Λ ↪ R) (W : (Λ → F2) → Matrix.unitaryGroup (K → F2) ℂ)
    (Φ : (ι ⊕ R → F2) → ℂ) (y : ι ⊕ R → F2) :
    (CompilingEmbedded.embMat (e.sumMap s) (ctrlMat W) *ᵥ Φ) y =
      (CompilingEmbedded.embMat e (W fun a => y (.inr (s a))).val *ᵥ
        fun x => Φ (Sum.elim x fun r => y (.inr r))) fun q => y (.inl q) := by
  simp only [mulVec, dotProduct]
  rw [← (Equiv.sumArrowEquivProdArrow ι R F2).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsymm : ∀ p : (ι → F2) × (R → F2),
      (Equiv.sumArrowEquivProdArrow ι R F2).symm p = Sum.elim p.1 p.2 := fun _ => rfl
  rw [Finset.sum_eq_single (fun r => y (.inr r))]
  · have hiff : (∀ i : ι ⊕ R, (∀ k, e.sumMap s k ≠ i) → y i = Sum.elim x (fun r => y (.inr r)) i)
        ↔ ∀ i, (∀ k, e k ≠ i) → y (.inl i) = x i := by
      refine ⟨fun h i hi => h (.inl i) ?_, ?_⟩
      · rintro (k | k) hk
        · exact hi k (Sum.inl_injective hk)
        · exact Sum.inr_ne_inl hk
      · rintro h (i | r) hi
        · exact h i fun k hk => hi (.inl k) (congrArg Sum.inl hk)
        · rfl
    simp only [hsymm, CompilingEmbedded.embMat_apply, ctrlMat, Matrix.of_apply, hiff]
    simp only [Function.comp_apply, Function.Embedding.coe_sumMap, Sum.map_inr, Sum.map_inl,
      Sum.elim_inr, Sum.elim_inl, ↓reduceIte]
    rfl
  · intro ρ _ hρ
    simp only [hsymm, CompilingEmbedded.embMat_apply, ctrlMat, Matrix.of_apply]
    split_ifs with h1 h2
    · refine absurd (funext fun r => ?_) hρ
      by_cases hr : ∃ a, s a = r
      · obtain ⟨a, rfl⟩ := hr
        exact (congrFun h2 a).symm
      · refine (h1 (.inr r) ?_).symm
        rintro (k | k) hk
        · exact Sum.inl_ne_inr hk
        · exact hr ⟨k, Sum.inr_injective hk⟩
    all_goals exact zero_mul _
  · exact fun h => absurd (Finset.mem_univ _) h

omit [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Fintype (lam g)]
  [∀ g, DecidableEq (lam g)] in
/-- **The entries of the `CNOT` of a deferred measurement**: one nonzero entry in every row. -/
theorem embMat_cnot_apply (q : ι) (s : R) (y y' : ι ⊕ R → F2) :
    CompilingEmbedded.embMat ((Function.Embedding.punit q).sumMap (Function.Embedding.punit s))
      cnotU.val y y' =
      if y' = Function.update y (.inr s) (y (.inr s) + y (.inl q)) then 1 else 0 := by
  rw [CompilingEmbedded.embMat_apply]
  change (if _ then DepthOne.permM _ _ _ else 0) = _
  rw [DepthOne.permM_apply]
  have hqs : (Sum.inl q : ι ⊕ R) ≠ .inr s := Sum.inl_ne_inr
  by_cases h : y' = Function.update y (.inr s) (y (.inr s) + y (.inl q))
  · subst h
    have hC : ∀ i, (∀ k, (Function.Embedding.punit q).sumMap (Function.Embedding.punit s) k ≠ i) →
        y i = Function.update y (.inr s) (y (.inr s) + y (.inl q)) i := fun i hi =>
      (Function.update_of_ne (fun h => hi (.inr ()) h.symm) _ _).symm
    have hP : y ∘ (Function.Embedding.punit q).sumMap (Function.Embedding.punit s) =
        F2.cnotMap (.inl ()) (.inr ())
        (Function.update y (.inr s) (y (.inr s) + y (.inl q)) ∘
          (Function.Embedding.punit q).sumMap (Function.Embedding.punit s)) := by
      funext k
      rcases k with ⟨⟩ | ⟨⟩ <;>
        simp [F2.cnotMap, Function.Embedding.punit, add_assoc, CharTwo.add_self_eq_zero]
    simp only [hP, ↓reduceIte]
    exact ite_eq_left hC
  · rw [ite_eq_right_iff.2 fun h' => absurd h' h]
    split_ifs with hC hP
    · refine absurd (funext fun i => ?_) h
      have h1 := congrFun hP (.inl ())
      have h2 := congrFun hP (.inr ())
      simp [F2.cnotMap, Function.Embedding.punit] at h1 h2
      by_cases his : i = .inr s
      · subst his
        simp [h2, ← h1, add_assoc, CharTwo.add_self_eq_zero]
      · rw [Function.update_of_ne his]
        by_cases hiq : i = .inl q
        · subst hiq
          exact h1.symm
        · refine (hC i fun k => ?_).symm
          rcases k with ⟨⟩ | ⟨⟩
          · exact fun h => hiq h.symm
          · exact fun h => his h.symm
    · rfl
    · rfl

omit [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Fintype (lam g)]
  [∀ g, DecidableEq (lam g)] in
/-- **The `CNOT` of a deferred measurement** adds the measured qubit to the qubit of the
slot. -/
theorem embMat_cnot_mulVec (q : ι) (s : R) (Φ : (ι ⊕ R → F2) → ℂ) (y : ι ⊕ R → F2) :
    (CompilingEmbedded.embMat ((Function.Embedding.punit q).sumMap (Function.Embedding.punit s))
      cnotU.val *ᵥ Φ) y =
      Φ (Function.update y (.inr s) (y (.inr s) + y (.inl q))) := by
  simp only [mulVec, dotProduct, embMat_cnot_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [∀ g, Fintype (lam g)] [∀ g, DecidableEq (lam g)] in
/-- The branches after one more instruction. -/
theorem mRun_append_singleton (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (MInstr κ lam ι R)) (a : MInstr κ lam ι R) :
    mRun V (c ++ [a]) = mStep V a (mRun V c) := by
  simp [mRun, List.foldl_append]

omit [∀ g, Fintype (lam g)] [∀ g, DecidableEq (lam g)] in
/-- **A slot never written holds `0`**: every branch in which it holds `1` vanishes. -/
theorem mRun_eq_zero_of_notMem (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (MInstr κ lam ι R)) {s : R} (hs : s ∉ c.filterMap MInstr.slot) {ρ : R → F2}
    (hρ : ρ s ≠ 0) (x : ι → F2) : mRun V c ρ x = 0 := by
  induction c using List.reverseRecOn generalizing ρ x with
  | nil =>
    simp only [mRun, List.foldl_nil]
    exact ite_eq_right_iff.2 fun h => absurd (congrFun h.1 s) hρ
  | append_singleton c a ih =>
    rw [List.filterMap_append] at hs
    have hc : s ∉ c.filterMap MInstr.slot := fun h => hs (List.mem_append_left _ h)
    rw [mRun_append_singleton]
    cases a with
    | gate g e t =>
      simp only [mStep]
      rw [show mRun V c ρ = 0 from funext (ih hc hρ), mulVec_zero, Pi.zero_apply]
    | meas q t =>
      have hts : t ≠ s := by
        rintro rfl
        exact hs (List.mem_append_right _ (by simp [MInstr.slot]))
      simp only [mStep]
      split_ifs
      · exact ih hc (by rwa [Function.update_of_ne hts.symm]) x
      · rfl

/-- The unitary of a circuit over a gate set with one more gate, acting last. -/
theorem gateSetMat_append_singleton {κ' : G → Type} [∀ g, Fintype (κ' g)]
    [∀ g, DecidableEq (κ' g)] (U : ∀ g, Matrix.unitaryGroup (κ' g → F2) ℂ)
    (c : List (Σ g, κ' g ↪ ι)) (a : Σ g, κ' g ↪ ι) :
    gateSetMat U (c ++ [a]) =
      CompilingEmbedded.embMat a.snd (U a.fst).val * gateSetMat U c := by
  simp [gateSetMat]
  rfl

/-- **The deferred circuit carries the branches**: its amplitude at the register content `x`
and the slot qubits `ρ` is the branch `ρ` of the circuit at `x`, when every slot is written at
most once. -/
theorem gateSetMat_defer_mulVec (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (MInstr κ lam ι R)) (hc : (c.filterMap MInstr.slot).Nodup) (y : ι ⊕ R → F2) :
    (gateSetMat (deferU V) (c.map defer) *ᵥ fun y' => if y' = 0 then 1 else 0) y =
      mRun V c (fun s => y (.inr s)) fun q => y (.inl q) := by
  induction c using List.reverseRecOn generalizing y with
  | nil =>
    simp only [List.map_nil, gateSetMat, List.reverse_nil, List.prod_nil, one_mulVec, mRun,
      List.foldl_nil]
    refine if_congr ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => funext ?_⟩ rfl rfl
    rintro (q | s)
    · exact congrFun h.2 q
    · exact congrFun h.1 s
  | append_singleton c a ih =>
    rw [List.filterMap_append] at hc
    have ih := ih (hc.sublist (List.sublist_append_left _ _))
    rw [List.map_append, List.map_singleton, gateSetMat_append_singleton, ← mulVec_mulVec,
      mRun_append_singleton]
    cases a with
    | gate g e s =>
      change (CompilingEmbedded.embMat (e.sumMap s) (ctrlMat (V g)) *ᵥ _) y = _
      rw [embMat_ctrlMat_mulVec]
      simp only [mStep]
      congr 1
      funext x
      exact ih _
    | meas q s =>
      change (CompilingEmbedded.embMat ((Function.Embedding.punit q).sumMap
        (Function.Embedding.punit s)) cnotU.val *ᵥ _) y = _
      rw [embMat_cnot_mulVec, ih]
      have hs : s ∉ c.filterMap MInstr.slot := fun h =>
        List.disjoint_of_nodup_append hc h (by simp [MInstr.slot])
      set v := y (.inr s) + y (.inl q)
      have h1 : (fun q' => Function.update y (.inr s) v (.inl q')) = fun q' => y (.inl q') :=
        funext fun _ => Function.update_of_ne Sum.inl_ne_inr _ _
      have h2 : (fun s' => Function.update y (.inr s) v (.inr s')) =
          Function.update (fun s' => y (.inr s')) s v :=
        Function.update_comp_eq_of_injective y Sum.inr_injective s v
      simp only [mStep, h1, h2]
      split_ifs with hq
      · have hv : v = 0 := by simp only [v, hq, CharTwo.add_self_eq_zero]
        rw [hv]
      · refine mRun_eq_zero_of_notMem V c hs ?_ _
        rw [Function.update_self]
        exact fun h => hq (CharTwo.add_eq_zero.1 h).symm

/-- **The principle of deferred measurement**: the outcome law of an ideal circuit with
intermediate measurements and classically controlled gates is the measurement distribution on
`|0…0⟩` of the deferred circuit of unitary gates on the register and one qubit per record
slot. -/
theorem mLaw_eq_gateSetLaw (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : MCircuit κ lam ι R) :
    mLaw V c.instrs = gateSetLaw (deferU V) (c.instrs.map defer) := by
  funext y
  rw [mLaw, gateSetLaw, born, ← gateSetMat_defer_mulVec V c.instrs c.nodup y]
  congr 2
  simp [circuitOut, EuclideanSpace.single, mulVec, dotProduct]

end FProg

end MemTower

end HilbertMB

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadExtraction
import FTQCLean.FT.CSSExtractionSchedule
import FTQCLean.FT.HilbertECCircuits
import FTQCLean.Classical.Lloyd
import FTQCLean.Quantum.Code.LinearProgramming
import FTQCLean.Codes.Quantum.CodeSwitching

/-!
# The extraction circuit in Hilbert space

`ConstantOverheadCSS` describes a noisy syndrome extraction by its Pauli errors and outcomes. This
file builds the circuit on state vectors and proves that it behaves as described.

* `Wire`: the data, one ancilla per `X`-type check and one per `Z`-type check.
* `prepare`: the ancillas of the `X`-type checks start in `|+⟩`, the others in `|0⟩`.
* `layerMap`: the `CNOT`s of a step, on basis states; `layerMap_eq_foldr`: it is the product of the
  single `CNOT`s of the step, in any order, when the schedule is proper.
* `measure`: the `X`-type ancillas are measured in the `X` basis, the others in the `Z` basis.
* `extractionRound`: a round of `S` steps with Pauli faults on all qubits before every step, after
  every gate and before the measurements.

## Main results

* `layersMap_all`: the `CNOT`s of a round with a measuring schedule add to the data the `X`-type
  checks of the ancillas, and to the ancillas of the `Z`-type checks the syndrome of the data. This
  is where `IsMeasuringCSS.even_before` is needed.
* `extractionRound_eq`: **a noisy round on a code state with a Pauli error** has determined
  outcomes, the errors that the Pauli frame (`roundFrame`) puts on the ancillas, and leaves the code
  state with the Pauli error of the frame. In particular a noiseless round measures the checks.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 3 (syndrome extraction with one ancilla per generator).
-/

open Finset Matrix ConstantOverheadCircuit PauliFrame PauliFrame.ECCircuit ExtractionSchedule

namespace ConstantOverheadCSS

section Layers

/-- The qubits of an extraction round: the data, the ancillas of the `X`-type checks and those of
the `Z`-type checks. -/
abbrev Wire (Q Cp Cb : Type*) : Type _ := Q ⊕ Cp ⊕ Cb

/-- A `CNOT` with control `c` and target `g`, on basis states. -/
def cxMap {W : Type*} [DecidableEq W] (g : W × W) (s : W → F2) : W → F2 :=
  fun w => s w + if w = g.2 then s g.1 else 0

/-- `CNOT`s no control of which is a target add to every qubit the controls of its gates, in any
order. -/
theorem foldr_cxMap {W : Type*} [DecidableEq W] (l : List (W × W))
    (h : ∀ g ∈ l, ∀ g' ∈ l, g.1 ≠ g'.2) (s : W → F2) (w : W) :
    l.foldr cxMap s w = s w + (l.map fun g => if w = g.2 then s g.1 else 0).sum := by
  induction l generalizing w with
  | nil => simp
  | cons g l ih =>
    have ih' := ih fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have h0 : (l.map fun g' => if g.1 = g'.2 then s g'.1 else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
      exact ite_eq_right (h g List.mem_cons_self g' (List.mem_cons_of_mem _ hg'))
    rw [List.foldr_cons, cxMap, ih', ih', h0, add_zero, List.map_cons, List.sum_cons]
    ring

variable {Q Cp Cb : Type*} [Fintype Q] [Fintype Cp] [Fintype Cb] {S : ℕ}
  (HX : Matrix Cp Q F2) (τX : Cp → Q → Fin S) (HZ : Matrix Cb Q F2) (τZ : Cb → Q → Fin S)

/-- **The `CNOT`s of step `k`** on basis states: the ancilla of an `X`-type check is the control of
gates onto its data qubits, that of a `Z`-type check the target of gates from them. -/
def layerMap (k : ℕ) (s : Wire Q Cp Cb → F2) : Wire Q Cp Cb → F2
  | .inl q => s (.inl q) + ∑ i, if HX i q ≠ 0 ∧ (τX i q).val = k then s (.inr (.inl i)) else 0
  | .inr (.inl i) => s (.inr (.inl i))
  | .inr (.inr j) => s (.inr (.inr j)) +
      ∑ q, if HZ j q ≠ 0 ∧ (τZ j q).val = k then s (.inl q) else 0

/-- The action of the gates of step `k` on the `Z` parts of Pauli operators. -/
def layerAdj (k : ℕ) (z : Wire Q Cp Cb → F2) : Wire Q Cp Cb → F2
  | .inl q => z (.inl q) + ∑ j, if HZ j q ≠ 0 ∧ (τZ j q).val = k then z (.inr (.inr j)) else 0
  | .inr (.inl i) => z (.inr (.inl i)) +
      ∑ q, if HX i q ≠ 0 ∧ (τX i q).val = k then z (.inl q) else 0
  | .inr (.inr j) => z (.inr (.inr j))

/-- The pair `(control, target)` is a gate of step `k`. -/
def IsGateAt (k : ℕ) : Wire Q Cp Cb × Wire Q Cp Cb → Prop
  | (.inr (.inl i), .inl q) => HX i q ≠ 0 ∧ (τX i q).val = k
  | (.inl q, .inr (.inr j)) => HZ j q ≠ 0 ∧ (τZ j q).val = k
  | _ => False

variable {HX τX HZ τZ}

omit [Fintype Cb] in
/-- **The layer is the product of its `CNOT`s**, in any order. -/
theorem layerMap_eq_foldr [Finite Cb] [DecidableEq Q] [DecidableEq Cp] [DecidableEq Cb]
    (h : IsProperCSS HX HZ τX τZ) (k : ℕ) (l : List (Wire Q Cp Cb × Wire Q Cp Cb))
    (hl : l.Nodup) (hg : ∀ g, g ∈ l ↔ IsGateAt HX τX HZ τZ k g) (s : Wire Q Cp Cb → F2) :
    l.foldr cxMap s = layerMap HX τX HZ τZ k s := by
  classical
  have := Fintype.ofFinite Cb
  have hct : ∀ g ∈ l, ∀ g' ∈ l, g.1 ≠ g'.2 := by
    rintro ⟨c, g⟩ hc ⟨c', g'⟩ hc' he
    rw [hg] at hc hc'
    obtain rfl : c = g' := he
    rcases c with q | i | j <;> rcases g with q' | i' | j' <;> rcases c' with q'' | i'' | j'' <;>
      simp only [IsGateAt] at hc hc'
    exact h.2.2 _ _ _ hc'.1 hc.1 (Fin.ext (hc'.2.trans hc.2.symm))
  funext w
  have hset : l.toFinset = univ.filter (IsGateAt HX τX HZ τZ k) := by
    ext g
    simp [hg]
  rw [foldr_cxMap l hct, ← List.sum_toFinset _ hl, hset, sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type]
  rcases w with q | i | j
  · simp only [layerMap, IsGateAt, Sum.inl.injEq, reduceCtorEq, ite_false, ite_self,
      sum_const_zero, add_zero, zero_add]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single q (fun q' _ hq => by simp [hq.symm]) (by simp)]
    simp
  · simp [layerMap, IsGateAt]
  · simp only [layerMap, IsGateAt, Sum.inr.injEq, reduceCtorEq, ite_false, ite_self,
      sum_const_zero, add_zero, zero_add]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    rw [sum_eq_single j (fun j' _ hj => by simp [hj.symm]) (by simp)]
    simp

omit [Fintype Cb] in
theorem layerMap_add (k : ℕ) (s t : Wire Q Cp Cb → F2) :
    layerMap HX τX HZ τZ k (s + t) = layerMap HX τX HZ τZ k s + layerMap HX τX HZ τZ k t := by
  funext w
  rcases w with q | i | j
  · simp only [layerMap, Pi.add_apply]
    rw [add_add_add_comm, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  · rfl
  · simp only [layerMap, Pi.add_apply]
    rw [add_add_add_comm, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by split_ifs <;> simp

omit [Fintype Cb] in
theorem layerMap_layerMap (h : IsProperCSS HX HZ τX τZ) (k : ℕ) (s : Wire Q Cp Cb → F2) :
    layerMap HX τX HZ τZ k (layerMap HX τX HZ τZ k s) = s := by
  funext w
  rcases w with q | i | j
  · simp only [layerMap, add_assoc, f2_add_self, add_zero]
  · rfl
  · simp only [layerMap]
    rw [add_assoc, ← sum_add_distrib]
    refine (congrArg _ (sum_eq_zero fun q _ => ?_)).trans (add_zero _)
    split_ifs with hq
    · rw [← add_assoc, f2_add_self, zero_add]
      refine sum_eq_zero fun i _ => ite_eq_right fun hi => ?_
      exact h.2.2 q i j hi.1 hq.1 (Fin.ext (hi.2.trans hq.2.symm))
    · exact add_zero _

theorem layerAdj_dotProduct (k : ℕ) (z u : Wire Q Cp Cb → F2) :
    layerAdj HX τX HZ τZ k z ⬝ᵥ u = z ⬝ᵥ layerMap HX τX HZ τZ k u := by
  simp only [dotProduct, Fintype.sum_sum_type, layerAdj, layerMap, add_mul, mul_add,
    sum_add_distrib, sum_mul, mul_sum]
  have h1 : (∑ q, ∑ j, (if HZ j q ≠ 0 ∧ (τZ j q).val = k then z (.inr (.inr j)) else 0) *
      u (.inl q)) = ∑ j, ∑ q, z (.inr (.inr j)) *
        if HZ j q ≠ 0 ∧ (τZ j q).val = k then u (.inl q) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun q _ => by split_ifs <;> simp
  have h2 : (∑ i, ∑ q, (if HX i q ≠ 0 ∧ (τX i q).val = k then z (.inl q) else 0) *
      u (.inr (.inl i))) = ∑ q, ∑ i, z (.inl q) *
        if HX i q ≠ 0 ∧ (τX i q).val = k then u (.inr (.inl i)) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun q _ => by split_ifs <;> simp
  rw [h1, h2]
  ring

variable [DecidableEq Q] [DecidableEq Cp] [DecidableEq Cb]

/-- **Pauli operators through a layer**: `X` parts go from controls to targets, `Z` parts from
targets to controls. The layer acts on a state `Ψ` as `Ψ ∘ layerMap`. -/
theorem toMatrix_mulVec_comp_layerMap (h : IsProperCSS HX HZ τX τZ) (k : ℕ)
    (P : Pauli (Wire Q Cp Cb)) (Ψ : (Wire Q Cp Cb → F2) → ℂ) :
    (Pauli.toMatrix P *ᵥ Ψ) ∘ layerMap HX τX HZ τZ k =
      Pauli.toMatrix (⟨layerMap HX τX HZ τZ k P.x, layerAdj HX τX HZ τZ k P.z, P.phase⟩ :
        Pauli (Wire Q Cp Cb)) *ᵥ (Ψ ∘ layerMap HX τX HZ τZ k) := by
  funext s
  have h1 : layerMap HX τX HZ τZ k (s + layerMap HX τX HZ τZ k P.x) =
      layerMap HX τX HZ τZ k s + P.x := by rw [layerMap_add, layerMap_layerMap h]
  rw [Function.comp_apply, toMatrix_mulVec_apply, toMatrix_mulVec_apply, Function.comp_apply]
  simp only
  rw [layerAdj_dotProduct, h1]

end Layers

section Ideal

variable {Q Cp Cb : Type*} [Fintype Q] [Fintype Cp] {S : ℕ}
  {HX : Matrix Cp Q F2} {τX : Cp → Q → Fin S} {HZ : Matrix Cb Q F2} {τZ : Cb → Q → Fin S}

variable (HX τX HZ τZ) in
/-- The composition of the layers of the steps before `n`, the last one applied first: a state `Ψ`
becomes `Ψ ∘ layersMap n` after these steps. -/
def layersMap : ℕ → (Wire Q Cp Cb → F2) → Wire Q Cp Cb → F2
  | 0, s => s
  | n + 1, s => layersMap n (layerMap HX τX HZ τZ n s)

theorem layersMap_ancX (n : ℕ) (s : Wire Q Cp Cb → F2) (i : Cp) :
    layersMap HX τX HZ τZ n s (.inr (.inl i)) = s (.inr (.inl i)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [layersMap, ih, layerMap]

private theorem sum_lt_succ' {ι : Type*} [Fintype ι] {P : ι → Prop} [DecidablePred P]
    (τ : ι → Fin S) (n : ℕ) (f : ι → F2) :
    (∑ x, if P x ∧ (τ x).val < n + 1 then f x else 0) =
      (∑ x, if P x ∧ (τ x).val = n then f x else 0) +
        ∑ x, if P x ∧ (τ x).val < n then f x else 0 := by
  rw [← sum_filter, ← sum_filter (fun x => P x ∧ (τ x).val < n),
    sum_lt_succ (P := P) τ n f, add_comm]

theorem layersMap_data (n : ℕ) (s : Wire Q Cp Cb → F2) (q : Q) :
    layersMap HX τX HZ τZ n s (.inl q) =
      s (.inl q) + ∑ i, if HX i q ≠ 0 ∧ (τX i q).val < n then s (.inr (.inl i)) else 0 := by
  induction n generalizing s with
  | zero => simp [layersMap]
  | succ n ih =>
    rw [layersMap, ih, sum_lt_succ' (P := fun i => HX i q ≠ 0) (fun i => τX i q), ← add_assoc]
    rfl

/-- The ancilla of a `Z`-type check collects the data bits at the times of its gates. -/
theorem layersMap_ancZ (h : IsProperCSS HX HZ τX τZ) (n : ℕ) (s : Wire Q Cp Cb → F2) (j : Cb) :
    layersMap HX τX HZ τZ n s (.inr (.inr j)) = s (.inr (.inr j)) +
      ∑ q, if HZ j q ≠ 0 ∧ (τZ j q).val < n then
        layersMap HX τX HZ τZ n s (.inl q) +
          ∑ i, if HX i q ≠ 0 ∧ τX i q < τZ j q then s (.inr (.inl i)) else 0 else 0 := by
  induction n generalizing s with
  | zero => simp [layersMap]
  | succ n ih =>
    rw [layersMap, ih, sum_lt_succ' (P := fun q => HZ j q ≠ 0) (τZ j), ← add_assoc]
    congr 1
    rw [layerMap]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · have h1 : (∑ i, if HX i q ≠ 0 ∧ τX i q < τZ j q then s (.inr (.inl i)) else 0) =
          ∑ i, if HX i q ≠ 0 ∧ (τX i q).val < n then s (.inr (.inl i)) else 0 := by
        simp only [Fin.lt_def, hq.2]
      have h2 : (∑ i, if HX i q ≠ 0 ∧ (τX i q).val = n then s (.inr (.inl i)) else 0) = 0 :=
        sum_eq_zero fun i _ => ite_eq_right fun hi =>
          h.2.2 q i j hi.1 hq.1 (Fin.ext (hi.2.trans hq.2.symm))
      rw [layersMap_data, h1, layerMap, h2, add_zero, add_assoc]
      simp only [layerMap, f2_add_self, add_zero]
    · rfl

private theorem f2_ite (a b : F2) : a * b = if a ≠ 0 then b else 0 := by
  revert a b
  decide

/-- **All layers together** add to the data the `X`-type checks of the ancillas `a`, and to the
ancillas of the `Z`-type checks the syndrome of the resulting data. -/
theorem layersMap_all (h : IsMeasuringCSS HX HZ τX τZ) (s : Wire Q Cp Cb → F2) :
    layersMap HX τX HZ τZ S s =
      Sum.elim ((fun q => s (.inl q)) + (fun i => s (.inr (.inl i))) ᵥ* HX)
        (Sum.elim (fun i => s (.inr (.inl i))) ((fun j => s (.inr (.inr j))) +
          HZ *ᵥ ((fun q => s (.inl q)) + (fun i => s (.inr (.inl i))) ᵥ* HX))) := by
  have hd : ∀ q, layersMap HX τX HZ τZ S s (.inl q) =
      ((fun q => s (.inl q)) + (fun i => s (.inr (.inl i))) ᵥ* HX) q := fun q => by
    rw [layersMap_data]
    simp only [Fin.isLt, and_true, Pi.add_apply, vecMul, dotProduct]
    congr 1
    exact sum_congr rfl fun i _ => by rw [mul_comm, f2_ite]
  funext w
  rcases w with q | i | j
  · exact hd q
  · exact layersMap_ancX S s i
  · rw [layersMap_ancZ h.proper]
    simp only [Fin.isLt, and_true, hd, Sum.elim_inr, Pi.add_apply (M := fun _ => F2) (ι := Cb)]
    congr 1
    set D := (fun q => s (.inl q)) + (fun i => s (.inr (.inl i))) ᵥ* HX with hD
    have h1 : ∀ q, (if HZ j q ≠ 0 then D q +
        ∑ i, (if HX i q ≠ 0 ∧ τX i q < τZ j q then s (.inr (.inl i)) else 0) else 0) =
        HZ j q * D q + ∑ i, if HX i q ≠ 0 ∧ HZ j q ≠ 0 ∧ τX i q < τZ j q then
          s (.inr (.inl i)) else 0 := fun q => by
      rw [f2_ite]
      by_cases hq : HZ j q = 0 <;> simp [hq]
    rw [sum_congr rfl fun q _ => h1 q, sum_add_distrib, sum_comm]
    refine (congrArg _ (sum_eq_zero fun i _ => ?_)).trans (add_zero _)
    rw [← sum_filter, sum_const]
    obtain ⟨c, hc⟩ := h.even_before i j
    rw [hc, add_nsmul, f2_add_self]

/-- **The state at the beginning of a round**: the data in the state `χ`, the ancillas of the
`X`-type checks in `|+⟩` and those of the `Z`-type checks in `|0⟩`. -/
noncomputable def prepare [Fintype Cb] (χ : (Q → F2) → ℂ) : (Wire Q Cp Cb → F2) → ℂ :=
  fun s => hadRow 0 (fun i => s (.inr (.inl i))) *
    if (fun j => s (.inr (.inr j))) = 0 then χ fun q => s (.inl q) else 0

/-- **The measurement at the end of a round**, as a map from the states of all qubits to those of
the data: the ancillas of the `X`-type checks are measured in the `X` basis with the outcomes `mX`
and those of the `Z`-type checks in the `Z` basis with the outcomes `mZ`. -/
noncomputable def measure [DecidableEq Cp] (mX : Cp → F2) (mZ : Cb → F2)
    (Ψ : (Wire Q Cp Cb → F2) → ℂ) : (Q → F2) → ℂ :=
  fun d => ∑ a, hadRow mX a * Ψ (Sum.elim d (Sum.elim a mZ))

omit [Fintype Cp] in
/-- A code state is invariant under shifts by words of `C_X` and vanishes off the kernel of the
`Z`-type checks. -/
theorem codeState_shift [DecidableEq Q] {C : CSSCode Q} {χ : (Q → F2) → ℂ}
    (hχ : χ ∈ C.toStabCode.codeSpace) {x : Q → F2} (hx : x ∈ C.C_X) (d : Q → F2) :
    χ (d + x) = χ d := by
  have h := congrFun (hχ (GenPauli.ofSymp (Symp.mk x 0)) ⟨hx, C.C_Z.zero_mem, rfl⟩) d
  rw [toMatrix_mulVec_apply] at h
  simpa using h

theorem codeState_syndrome [DecidableEq Q] {C : CSSCode Q} (hZ : ∀ j, HZ j ∈ C.C_Z)
    {χ : (Q → F2) → ℂ} (hχ : χ ∈ C.toStabCode.codeSpace) {d : Q → F2} (hd : χ d ≠ 0) :
    HZ *ᵥ d = 0 := by
  funext j
  have h := congrFun (hχ (GenPauli.ofSymp (Symp.mk 0 (HZ j))) ⟨C.C_X.zero_mem, hZ j, rfl⟩) d
  rw [toMatrix_mulVec_apply] at h
  have h1 : sgn (HZ j ⬝ᵥ d) = 1 := mul_right_cancel₀ hd (by simpa using h)
  have h2 : ∀ a : F2, a = 0 ∨ a = 1 := by decide
  rcases h2 (HZ j ⬝ᵥ d) with h0 | h0
  · exact h0
  · rw [h0, sgn_one] at h1
    norm_num at h1

/-- **The noiseless layers fix a code state** with fresh ancillas. -/
theorem prepare_comp_layersMap [DecidableEq Q] [Fintype Cb] (h : IsMeasuringCSS HX HZ τX τZ)
    {C : CSSCode Q} (hX : ∀ i, HX i ∈ C.C_X) (hZ : ∀ j, HZ j ∈ C.C_Z) {χ : (Q → F2) → ℂ}
    (hχ : χ ∈ C.toStabCode.codeSpace) :
    prepare (Cp := Cp) (Cb := Cb) χ ∘ layersMap HX τX HZ τZ S = prepare χ := by
  funext s
  rw [Function.comp_apply, layersMap_all h, prepare, prepare]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  have hx : (fun i => s (.inr (.inl i))) ᵥ* HX ∈ C.C_X := by
    rw [vecMul_eq_sum]
    exact C.C_X.sum_mem fun i _ => C.C_X.smul_mem _ (hX i)
  have h1 := codeState_shift hχ hx fun q => s (.inl q)
  change (if (fun j => s (.inr (.inr j))) + HZ *ᵥ ((fun q => s (.inl q)) + _) = 0 then
    χ ((fun q => s (.inl q)) + _) else 0) = _
  by_cases h0 : χ (fun q => s (.inl q)) = 0
  · rw [h1, h0, ite_self, ite_self]
  · rw [codeState_syndrome hZ hχ (h1.trans_ne h0), add_zero, h1]

end Ideal

section Round

variable {Q Cp Cb : Type*} [Fintype Q] [Fintype Cp] [Fintype Cb] {S T : ℕ}
  (HX : Matrix Cp Q F2) (τX : Cp → Q → Fin S) (HZ : Matrix Cb Q F2) (τZ : Cb → Q → Fin S)

theorem sympExt {W : Type*} {u v : Symp W F2} (hx : Symp.x u = Symp.x v)
    (hz : Symp.z u = Symp.z v) : u = v := by
  rw [← Symp.mk_x_z u, ← Symp.mk_x_z v, hx, hz]

private theorem sum_ite_add {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (a b : ι → F2) : (∑ i, if P i then a i + b i else 0) =
      (∑ i, if P i then b i else 0) + ∑ i, if P i then a i else 0 := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp [add_comm]

private theorem sympx_add {W : Type*} (u v : Symp W F2) :
    Symp.x (u + v) = Symp.x u + Symp.x v := rfl

private theorem sympz_add {W : Type*} (u v : Symp W F2) :
    Symp.z (u + v) = Symp.z u + Symp.z v := rfl

/-- The Pauli error of all qubits with the bit flips `f` and the phase flips `g`. The ancillas
measured in the bit sector are those of the `Z`-type checks. -/
def wireSymp (f : SecFrame Q Cb Cp) (g : SecFrame Q Cp Cb) : Symp (Wire Q Cp Cb) F2 :=
  Symp.mk (Sum.elim f.d (Sum.elim f.b f.a)) (Sum.elim g.d (Sum.elim g.a g.b))

/-- **The faults of round `t`** with the errors `e`: `F k` is a product of Pauli errors on the
qubits before step `k`, and `G k` one of Pauli errors after the gates of step `k`, on their
qubits. The order of the factors, that is the phase, is free. -/
structure RoundFaults (e : CSSLoc Q Cp Cb S T → Pauli2) (t : Fin T)
    (F G : ℕ → Pauli (Wire Q Cp Cb)) : Prop where
  idle : ∀ k : Fin (S + 1), (F k).toSymp =
    wireSymp (idleStep (bitErr e) t k ⟨0, 0, 0⟩) (idleStep (phaseErr e) t k ⟨0, 0, 0⟩)
  gate : ∀ k < S, (G k).toSymp =
    wireSymp (gateStep HZ τZ HX τX (bitErr e) t k ⟨0, 0, 0⟩)
      (gateStep HX τX HZ τZ (phaseErr e) t k ⟨0, 0, 0⟩)

variable [DecidableEq Q] [DecidableEq Cp] [DecidableEq Cb]

/-- **The state of a noisy round before the gates of step `n`**, from the state `Ψ`. -/
noncomputable def roundState (F G : ℕ → Pauli (Wire Q Cp Cb)) (Ψ : (Wire Q Cp Cb → F2) → ℂ) :
    ℕ → (Wire Q Cp Cb → F2) → ℂ
  | 0 => Pauli.toMatrix (F 0) *ᵥ Ψ
  | n + 1 => Pauli.toMatrix (F (n + 1)) *ᵥ
      (Pauli.toMatrix (G n) *ᵥ (roundState F G Ψ n ∘ layerMap HX τX HZ τZ n))

/-- **A noisy extraction round** with the outcomes `mX`, `mZ`, as a map of the states of the data:
fresh ancillas, `S` steps of gates with their faults, and the measurements. -/
noncomputable def extractionRound (F G : ℕ → Pauli (Wire Q Cp Cb)) (mX : Cp → F2) (mZ : Cb → F2)
    (χ : (Q → F2) → ℂ) : (Q → F2) → ℂ :=
  measure mX mZ (roundState HX τX HZ τZ F G (prepare χ) S)

theorem extractionRound_smul (F G : ℕ → Pauli (Wire Q Cp Cb)) (mX : Cp → F2) (mZ : Cb → F2)
    (z : ℂ) (χ : (Q → F2) → ℂ) : extractionRound HX τX HZ τZ F G mX mZ (z • χ) =
      z • extractionRound HX τX HZ τZ F G mX mZ χ := by
  have h1 : prepare (Cp := Cp) (Cb := Cb) (z • χ) = z • prepare χ := by
    funext s
    simp only [prepare, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have h2 : ∀ n Ψ, roundState HX τX HZ τZ F G (z • Ψ) n =
      z • roundState HX τX HZ τZ F G Ψ n := fun n Ψ => by
    induction n with
    | zero => rw [roundState, roundState, Matrix.mulVec_smul]
    | succ n ih =>
      rw [roundState, ih, roundState, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul]
      rfl
  funext d
  simp only [extractionRound, h1, h2, measure, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun a _ => by ring

variable {HX τX HZ τZ}

omit [Fintype Q] [Fintype Cp] [Fintype Cb] [DecidableEq Q] [DecidableEq Cp] [DecidableEq Cb] in
theorem wireSymp_idleStep (e : CSSLoc Q Cp Cb S T → Pauli2) (t : Fin T) (k : Fin (S + 1))
    (f : SecFrame Q Cb Cp) (g : SecFrame Q Cp Cb) :
    wireSymp (idleStep (bitErr e) t k f) (idleStep (phaseErr e) t k g) =
      wireSymp (idleStep (bitErr e) t k ⟨0, 0, 0⟩) (idleStep (phaseErr e) t k ⟨0, 0, 0⟩) +
        wireSymp f g := by
  refine sympExt ?_ ?_ <;> funext w <;> rcases w with q | i | j <;>
    simp [wireSymp, idleStep, add_comm]

omit [DecidableEq Q] [DecidableEq Cp] [DecidableEq Cb] in
/-- **The gates of a step act on Pauli errors as `layerMap` and `layerAdj`.** -/
theorem wireSymp_gateStep (e : CSSLoc Q Cp Cb S T → Pauli2) (t : Fin T) (k : ℕ)
    (f : SecFrame Q Cb Cp) (g : SecFrame Q Cp Cb) :
    wireSymp (gateStep HZ τZ HX τX (bitErr e) t k f) (gateStep HX τX HZ τZ (phaseErr e) t k g) =
      wireSymp (gateStep HZ τZ HX τX (bitErr e) t k ⟨0, 0, 0⟩)
        (gateStep HX τX HZ τZ (phaseErr e) t k ⟨0, 0, 0⟩) +
      Symp.mk (layerMap HX τX HZ τZ k (Symp.x (wireSymp f g)))
        (layerAdj HX τX HZ τZ k (Symp.z (wireSymp f g))) := by
  refine sympExt ?_ ?_ <;> funext w <;> rcases w with q | i | j <;>
    simp only [wireSymp, gateStep, Symp.x_mk, Symp.z_mk, sympx_add, sympz_add, Pi.add_apply,
      Sum.elim_inl, Sum.elim_inr, layerMap, layerAdj, sum_ite_add, Pi.zero_apply, zero_add] <;>
    ring

/-- **The state of a noisy round**: the error-free state with the Pauli error of the frame. -/
theorem roundState_eq (h : IsProperCSS HX HZ τX τZ) {e : CSSLoc Q Cp Cb S T → Pauli2} {t : Fin T}
    {F G : ℕ → Pauli (Wire Q Cp Cb)} (hFG : RoundFaults HX τX HZ τZ e t F G)
    (P : Pauli (Wire Q Cp Cb)) (v : Symp Q F2)
    (hP : P.toSymp = wireSymp ⟨Symp.x v, 0, 0⟩ ⟨Symp.z v, 0, 0⟩)
    (Ψ : (Wire Q Cp Cb → F2) → ℂ) (n : ℕ) (hn : n < S + 1) :
    ∃ R : Pauli (Wire Q Cp Cb),
      R.toSymp = wireSymp (roundFrame HZ τZ HX τX (bitErr e) t (Symp.x v) n hn)
        (roundFrame HX τX HZ τZ (phaseErr e) t (Symp.z v) n hn) ∧
      roundState HX τX HZ τZ F G (Pauli.toMatrix P *ᵥ Ψ) n =
        Pauli.toMatrix R *ᵥ (Ψ ∘ layersMap HX τX HZ τZ n) := by
  induction n with
  | zero =>
    refine ⟨F 0 * P, ?_, ?_⟩
    · rw [GenPauli.toSymp_mul, hP]
      exact (congrArg (· + _) (hFG.idle ⟨0, hn⟩)).trans (wireSymp_idleStep e t _ _ _).symm
    · exact toMatrix_mulVec_toMatrix _ _ _
  | succ n ih =>
    obtain ⟨R, hR, hs⟩ := ih (Nat.lt_of_succ_lt hn)
    refine ⟨F (n + 1) * (G n * ⟨layerMap HX τX HZ τZ n R.x, layerAdj HX τX HZ τZ n R.z, R.phase⟩),
      ?_, ?_⟩
    · have hx : R.x = Symp.x (wireSymp (roundFrame HZ τZ HX τX (bitErr e) t (Symp.x v) n _)
          (roundFrame HX τX HZ τZ (phaseErr e) t (Symp.z v) n _)) := congrArg Symp.x hR
      have hz : R.z = Symp.z (wireSymp (roundFrame HZ τZ HX τX (bitErr e) t (Symp.x v) n _)
          (roundFrame HX τX HZ τZ (phaseErr e) t (Symp.z v) n _)) := congrArg Symp.z hR
      rw [GenPauli.toSymp_mul, GenPauli.toSymp_mul, hFG.gate n (Nat.succ_lt_succ_iff.1 hn)]
      refine (congrArg (· + _) (hFG.idle ⟨n + 1, hn⟩)).trans ?_
      have h1 := wireSymp_gateStep (HX := HX) (τX := τX) (HZ := HZ) (τZ := τZ) e t n
        (roundFrame HZ τZ HX τX (bitErr e) t (Symp.x v) n (Nat.lt_of_succ_lt hn))
        (roundFrame HX τX HZ τZ (phaseErr e) t (Symp.z v) n (Nat.lt_of_succ_lt hn))
      rw [← hx, ← hz] at h1
      have h2 := wireSymp_idleStep e t ⟨n + 1, hn⟩
        (gateStep HZ τZ HX τX (bitErr e) t n
          (roundFrame HZ τZ HX τX (bitErr e) t (Symp.x v) n (Nat.lt_of_succ_lt hn)))
        (gateStep HX τX HZ τZ (phaseErr e) t n
          (roundFrame HX τX HZ τZ (phaseErr e) t (Symp.z v) n (Nat.lt_of_succ_lt hn)))
      rw [h1] at h2
      exact h2.symm
    · rw [roundState, hs, toMatrix_mulVec_comp_layerMap h, toMatrix_mulVec_toMatrix,
        toMatrix_mulVec_toMatrix, mul_assoc]
      have hcomp : (Ψ ∘ layersMap HX τX HZ τZ n) ∘ layerMap HX τX HZ τZ n =
        Ψ ∘ layersMap HX τX HZ τZ (n + 1) := rfl
      rw [hcomp]

private theorem f2_add_eq_zero {κ : Type*} (a b : κ → F2) : a + b = 0 ↔ a = b :=
  ⟨fun h => by rw [← add_zero a, ← f2_add_self b, ← add_assoc, h, zero_add],
    fun h => by rw [h, f2_add_self]⟩

/-- **The measurement of a state with a Pauli error**: the outcomes are the errors on the ancillas,
and the data keep their part of the error, up to a phase. -/
theorem measure_toMatrix_prepare (R : Pauli (Wire Q Cp Cb)) {f : SecFrame Q Cb Cp}
    {g : SecFrame Q Cp Cb} (hR : R.toSymp = wireSymp f g) (χ : (Q → F2) → ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ mX mZ, measure mX mZ (Pauli.toMatrix R *ᵥ prepare χ) =
      if mX = g.a ∧ mZ = f.a then
        c • (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk f.d g.d)) *ᵥ χ) else 0 := by
  have hx : R.x = Sum.elim f.d (Sum.elim f.b f.a) := congrArg Symp.x hR
  have hz : R.z = Sum.elim g.d (Sum.elim g.a g.b) := congrArg Symp.z hR
  have hsgn : ∀ a : F2, ‖sgn a‖ = 1 := fun a => by
    have h2 : ∀ a : F2, a = 0 ∨ a = 1 := by decide
    rcases h2 a with rfl | rfl <;> simp [sgn_one]
  refine ⟨Pauli.phaseChar R.phase * sgn (g.a ⬝ᵥ f.b), ?_, fun mX mZ => ?_⟩
  · rw [norm_mul, hsgn, mul_one]
    have h := Pauli.normSq_phaseChar R.phase
    rw [Complex.normSq_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  funext d
  have hdot : ∀ a : Cp → F2, R.z ⬝ᵥ (Sum.elim d (Sum.elim a mZ) + R.x) =
      g.d ⬝ᵥ (d + f.d) + (g.a ⬝ᵥ (a + f.b) + g.b ⬝ᵥ (mZ + f.a)) := fun a => by
    rw [hz, hx]
    simp only [dotProduct, Fintype.sum_sum_type, Pi.add_apply, Sum.elim_inl, Sum.elim_inr]
  have hprep : ∀ a : Cp → F2, prepare χ (Sum.elim d (Sum.elim a mZ) + R.x) =
      hadRow 0 (a + f.b) * if mZ + f.a = 0 then χ (d + f.d) else 0 := fun a => by
    rw [hx]
    rfl
  have h0 : ∀ a : Cp → F2, hadRow 0 a = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card Cp := fun a => by
    simp [hadRow]
  have hZ : mZ + f.a = 0 ↔ mZ = f.a := f2_add_eq_zero mZ f.a
  simp only [measure, toMatrix_mulVec_apply, hdot, hprep]
  by_cases hb : mZ = f.a
  · have hb0 := hZ.2 hb
    simp only [hb0, ite_true, dotProduct_zero, add_zero, h0]
    have hterm : ∀ a : Cp → F2, hadRow mX a * (Pauli.phaseChar R.phase *
        sgn (g.d ⬝ᵥ (d + f.d) + g.a ⬝ᵥ (a + f.b)) *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card Cp * χ (d + f.d))) =
        (Pauli.phaseChar R.phase * sgn (g.a ⬝ᵥ f.b) * (sgn (g.d ⬝ᵥ (d + f.d)) * χ (d + f.d))) *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card Cp *
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card Cp) * sgn (a ⬝ᵥ (mX + g.a)) := fun a => by
      rw [hadRow, sgn_add, dotProduct_add g.a, sgn_add, dotProduct_add a, sgn_add,
        dotProduct_comm a mX, dotProduct_comm a g.a]
      ring
    have hsum : ∑ a : Cp → F2, sgn (a ⬝ᵥ (mX + g.a)) =
        if mX + g.a = 0 then (2 ^ Fintype.card Cp : ℂ) else 0 := by
      have he : ∀ a : F2, sgn a = LinearCode.sgn a := fun a => by
        have h2 : ∀ a : F2, a = 0 ∨ a = 1 := by decide
        rcases h2 a with rfl | rfl
        · simp
        · rw [sgn_one, LinearCode.sgn_one]
      simp only [he]
      exact LinearCode.Lloyd.sum_sgn_univ (mX + g.a)
    rw [sum_congr rfl fun a _ => hterm a, ← mul_sum, hsum]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card Cp *
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card Cp * 2 ^ Fintype.card Cp = 1 := by
      rw [← mul_pow, ← mul_pow, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    by_cases ha : mX = g.a
    · rw [ite_eq_left (by rw [ha, f2_add_self]), ite_eq_left ⟨ha, hb⟩, mul_assoc, h2, mul_one,
        Pi.smul_apply, toMatrix_mulVec_apply]
      simp
    · rw [ite_eq_right (mt (f2_add_eq_zero mX g.a).1 ha), ite_eq_right fun h => ha h.1, mul_zero]
      rfl
  · rw [ite_eq_right (c := mX = g.a ∧ mZ = f.a) fun h => hb h.2]
    refine sum_eq_zero fun a _ => ?_
    rw [ite_eq_right (mt hZ.1 hb), mul_zero, mul_zero, mul_zero]

/-- **A noisy extraction round on a code state with a Pauli error** (Gottesman `1310.2984v3`,
Section 3). Let the state of the data be `P(v) χ` with `χ` in the code space. Then the outcomes
are determined: they are the errors that the frame puts on the ancillas before their measurement.
For these outcomes the data are left in `χ` with the Pauli error of the frame, up to a phase. -/
theorem extractionRound_eq (h : IsMeasuringCSS HX HZ τX τZ) {C : CSSCode Q}
    (hX : ∀ i, HX i ∈ C.C_X) (hZ : ∀ j, HZ j ∈ C.C_Z) {e : CSSLoc Q Cp Cb S T → Pauli2}
    {t : Fin T} {F G : ℕ → Pauli (Wire Q Cp Cb)} (hFG : RoundFaults HX τX HZ τZ e t F G)
    (v : Symp Q F2) {χ : (Q → F2) → ℂ} (hχ : χ ∈ C.toStabCode.codeSpace) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ mX mZ,
      extractionRound HX τX HZ τZ F G mX mZ (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ) =
        if mX = (roundFrame HX τX HZ τZ (phaseErr e) t (Symp.z v) S (Nat.lt_succ_self S)).a ∧
            mZ = (roundFrame HZ τZ HX τX (bitErr e) t (Symp.x v) S (Nat.lt_succ_self S)).a then
          c • (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk
            (roundFrame HZ τZ HX τX (bitErr e) t (Symp.x v) S (Nat.lt_succ_self S)).d
            (roundFrame HX τX HZ τZ (phaseErr e) t (Symp.z v) S (Nat.lt_succ_self S)).d)) *ᵥ χ)
        else 0 := by
  have hprep : prepare (Cp := Cp) (Cb := Cb) (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ) =
      Pauli.toMatrix (GenPauli.ofSymp (wireSymp ⟨Symp.x v, 0, 0⟩ ⟨Symp.z v, 0, 0⟩) :
        Pauli (Wire Q Cp Cb)) *ᵥ prepare χ := by
    funext s
    rw [toMatrix_mulVec_apply, prepare, prepare, toMatrix_mulVec_apply]
    have h1 : (Symp.z (wireSymp (Q := Q) (Cp := Cp) (Cb := Cb) ⟨Symp.x v, 0, 0⟩
        ⟨Symp.z v, 0, 0⟩)) ⬝ᵥ (s + Symp.x (wireSymp ⟨Symp.x v, 0, 0⟩ ⟨Symp.z v, 0, 0⟩)) =
        Symp.z v ⬝ᵥ ((fun q => s (.inl q)) + Symp.x v) := by
      simp [wireSymp, dotProduct, Fintype.sum_sum_type]
    simp only [GenPauli.ofSymp_x, GenPauli.ofSymp_z, GenPauli.ofSymp_phase, h1]
    simp only [wireSymp, Symp.x_mk, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      add_zero, AddChar.map_zero_eq_one, one_mul]
    split_ifs
    · rw [mul_left_comm]
      rfl
    · simp
  obtain ⟨R, hR, hs⟩ := roundState_eq h.proper hFG
    (GenPauli.ofSymp (wireSymp ⟨Symp.x v, 0, 0⟩ ⟨Symp.z v, 0, 0⟩)) v (GenPauli.toSymp_ofSymp _)
    (prepare χ) S (Nat.lt_succ_self S)
  obtain ⟨c, hc, hm⟩ := measure_toMatrix_prepare R hR χ
  refine ⟨c, hc, fun mX mZ => ?_⟩
  rw [extractionRound, hprep, hs, prepare_comp_layersMap h hX hZ hχ, hm]

end Round

end ConstantOverheadCSS

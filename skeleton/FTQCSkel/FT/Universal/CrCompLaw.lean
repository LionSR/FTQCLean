/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Universal.CrModel
import FTQCLean.Clifford.Matrix.Generation

/-!
# The compiled word computes the ideal adaptive circuit

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (item 5:
classical computation on earlier outcomes chooses later gates) and Theorem 10.4 (L8775), with
Section 15.1.1 (approximating a finite gate set by Clifford + `T` words).

A gate `k` on the qubits `e` controlled by `f` becomes in the compiled word the load `X` of the
control qubit of `f ρ`, the word `w k`, and the unload. With `S = R_{π/4}` the letters
`H S S H` of a load multiply to `-i X`, so on the branches of the records the letters of an
instruction are one unitary (`CRec.cWordB`) up to a global phase, which leaves the outcome law
unchanged; with the exact controlled unitary
`∑_a V k a ⊗ |e_a⟩⟨e_a|` in place of the word (`CRec.cIdealB`) the control qubits return to `0`
after every instruction, and the outcome law is that of the ideal adaptive circuit. A word within
`δ` of the controlled unitary up to a phase moves the outcome law by at most `δ` per instruction.

## Main definitions

* `CRec.loadMat`: `X` on the control qubit of a parameter.
* `CRec.cWordB`, `CRec.cIdealB`: an instruction of the compiled word as one step, with the word
  and with the exact controlled unitary.

## Main statements

* `CRec.brRun_loads_smul`: the loads of an instruction are `-i X` on a control qubit.
* `CRec.exists_brRun_cword`, `CRec.brLaw_cword`: the compiled word runs as its instructions, one
  step each, up to a global phase, with the same outcome law.
* `CRec.brLaw_cIdealB`: the exact controlled unitaries give the outcome law of the circuit.
* `CRec.statDist_cword_le`: words within `δ` give an outcome law within `N δ`.
-/

open Finset Matrix

namespace CRec

open HilbertMB.MemTower.FProg MagicRealize

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
  {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

/-- **The load of a parameter**: `X` on its control qubit, `|x⟩ ↦ |x + e_a⟩`. -/
noncomputable def loadMat (k : K) (a : A k) : Matrix (κ k ⊕ A k → F2) (κ k ⊕ A k → F2) ℂ :=
  Matrix.of fun x y => if x = y + Pi.single (Sum.inr a) 1 then 1 else 0

/-- **An instruction of the compiled word as one step**: the loads, the word of the controlled
unitary and the unloads multiplied out, on the qubits and control qubits of the gate. -/
noncomputable def cWordB (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    AInstr κ A ι R → BStep (CQ A ι) R
  | .gate k e f => .unit fun ρ => CompilingEmbedded.embMat (ce k e)
      (loadMat k (f ρ) * ((w k).reverse.map RGate.mat).prod * loadMat k (f ρ))
  | .meas q s => .meas (.inl q) s

/-- **An instruction with its exact controlled unitary**: the load, `∑_a V k a ⊗ |e_a⟩⟨e_a|`, the
unload. -/
noncomputable def cIdealB (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    AInstr κ A ι R → BStep (CQ A ι) R
  | .gate k e f => .unit fun ρ => CompilingEmbedded.embMat (ce k e)
      (loadMat k (f ρ) * ctrlMat (Wsel V k) * loadMat k (f ρ))
  | .meas q s => .meas (.inl q) s

/-! ### Global phases on the branches -/

section Phase

omit [Fintype R] in
/-- **A step commutes with a global phase** of the branches. -/
theorem bStep_smul (a : BStep ι R) (z : ℂ) (Ψ : (R → F2) → (ι → F2) → ℂ) :
    bStep a (z • Ψ) = z • bStep a Ψ := by
  cases a with
  | unit U =>
    funext ρ
    simp only [bStep, Pi.smul_apply, Matrix.mulVec_smul]
  | meas q s =>
    funext ρ x
    simp only [bStep, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp

omit [Fintype R] in
/-- **A list of steps commutes with a global phase** of the branches. -/
theorem foldl_bStep_smul (l : List (BStep ι R)) (z : ℂ) (Ψ : (R → F2) → (ι → F2) → ℂ) :
    l.foldl (fun Ψ a => bStep a Ψ) (z • Ψ) = z • l.foldl (fun Ψ a => bStep a Ψ) Ψ := by
  induction l generalizing Ψ with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, bStep_smul, ih]

/-- **A global phase of one unitary step is a global phase of the run.** -/
theorem brRun_smul_unit (c c' : List (BStep ι R)) (z : ℂ)
    (U : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ) :
    brRun (c ++ [.unit fun ρ => z • U ρ] ++ c') = z • brRun (c ++ [.unit U] ++ c') := by
  rw [brRun_append, brRun_append (c ++ [_]), brRun_append_singleton, brRun_append_singleton,
    ← foldl_bStep_smul, ← bStep_smul]
  congr 1
  funext ρ
  simp only [bStep, Pi.smul_apply, Matrix.smul_mulVec, Matrix.mulVec_smul]

/-- **Runs equal up to a global phase have the same outcome law.** -/
theorem brLaw_eq_of_brRun_eq_smul {Out : Type} [DecidableEq Out]
    (rd : (ι → F2) → (R → F2) → Out) {c₁ c₂ : List (BStep ι R)} {z : ℂ} (hz : ‖z‖ = 1)
    (h : brRun c₁ = z • brRun c₂) : brLaw rd c₁ = brLaw rd c₂ := by
  funext o
  simp only [brLaw, h, Pi.smul_apply, smul_eq_mul, norm_mul, hz, one_mul]

end Phase

/-! ### The loads -/

/-- **`H S S H = -i X`** on a qubit, `S = R_{π/4}` the phase gate. -/
theorem hadamard_mul_sgate_mul_sgate_mul_hadamard {Q : Type} [Fintype Q] [DecidableEq Q]
    (q : Q) :
    Clifford.hadamard q * (STower.sgate false q * (STower.sgate false q * Clifford.hadamard q)) =
      (-Complex.I) • Pauli.toMatrix (GenPauli.X q) := by
  simp only [STower.sgate, Bool.false_eq_true, ite_false]
  rw [← mul_assoc (Clifford.phaseGate q), Clifford.phaseGate_mul_phaseGate, Matrix.smul_mul,
    Matrix.mul_smul, ← mul_assoc, Clifford.hadamard_mul_toMatrix, PauliAut.hadamard_Z, mul_assoc,
    Clifford.hadamard_mul_self, mul_one]

/-- **`X` on one qubit placed on the register** is `X` on the image of the qubit. -/
theorem embMat_toMatrix_X {Q Q' : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q']
    [DecidableEq Q'] {e : Q → Q'} (he : Function.Injective e) (j : Q) :
    CompilingEmbedded.embMat e (Pauli.toMatrix (GenPauli.X j)) =
      Pauli.toMatrix (GenPauli.X (e j)) := by
  ext t s
  rw [CompilingEmbedded.embMat_apply, Pauli.toMatrix_X_apply, Pauli.toMatrix_X_apply]
  have hcomp : (s + Pi.single (e j) 1) ∘ e = s ∘ e + Pi.single j 1 := by
    funext i
    simp [Pi.single_apply, he.eq_iff]
  by_cases h : t = s + Pi.single (e j) 1
  · subst h
    rw [ite_eq_left (fun i hi => by simp [Ne.symm (hi j)]), hcomp, ite_eq_left rfl,
      ite_eq_left rfl]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · refine absurd (funext fun i => ?_) h
      by_cases hi : ∃ k, e k = i
      · obtain ⟨k, rfl⟩ := hi
        simpa [Pi.single_apply, he.eq_iff] using congrFun h2 k
      · have hne : e j ≠ i := fun hji => hi ⟨j, hji⟩
        simp [h1 i fun k hk => hi ⟨k, hk⟩, Ne.symm hne]
    · rfl
    · rfl

omit [Fintype K] [DecidableEq K] [∀ k, Nonempty (κ k)] in
/-- The load of a parameter is the Pauli `X` on its control qubit. -/
theorem loadMat_eq (k : K) (a : A k) :
    loadMat k a = Pauli.toMatrix (GenPauli.X (Sum.inr a : κ k ⊕ A k)) := by
  ext x y
  rw [loadMat, Matrix.of_apply, Pauli.toMatrix_X_apply]

omit [Fintype K] [DecidableEq K] [∀ k, Nonempty (κ k)] in
/-- The load of a parameter is unitary. -/
theorem loadMat_mem_unitaryGroup (k : K) (a : A k) :
    loadMat k a ∈ Matrix.unitaryGroup (κ k ⊕ A k → F2) ℂ := by
  rw [loadMat_eq]
  exact Pauli.toMatrix_mem_unitaryGroup _

/-- **The load of a parameter on the register** is `X` on the control qubit of the parameter at
the anchor. -/
theorem embMat_loadMat (k : K) (e : κ k ↪ ι) (a : A k) :
    CompilingEmbedded.embMat (ce k e) (loadMat k a) =
      Pauli.toMatrix (GenPauli.X (Sum.inr (anchor k e, ⟨k, a⟩) : CQ A ι)) := by
  rw [loadMat_eq, embMat_toMatrix_X (ce k e).injective]
  rfl

/-- **The load of a parameter flips its control qubit** at the anchor. -/
theorem embMat_loadMat_mulVec (k : K) (e : κ k ↪ ι) (a : A k)
    (Φ : (CQ A ι → F2) → ℂ) (y : CQ A ι → F2) :
    (CompilingEmbedded.embMat (ce k e) (loadMat k a) *ᵥ Φ) y =
      Φ (y + Pi.single (Sum.inr (anchor k e, ⟨k, a⟩)) 1) := by
  rw [embMat_loadMat]
  simp only [Matrix.mulVec, dotProduct, Pauli.toMatrix_X_apply, ite_mul, one_mul, zero_mul]
  set d : CQ A ι → F2 := Pi.single (Sum.inr (anchor k e, ⟨k, a⟩)) 1
  have hdd : d + d = 0 := funext fun _ => F2.add_self _
  have h : ∀ z, (y = z + d ↔ z = y + d) := fun z => by
    constructor <;> rintro rfl <;> rw [add_assoc, hdd, add_zero]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **The loads of an instruction are one step up to the phase `-i`**: the letters
`H S^b S^b H` multiply to `X` on the control qubit of `f ρ` times `-i`. -/
theorem brRun_loads_smul (k : K) (e : κ k ↪ ι) (f : (R → F2) → A k)
    (c c' : List (BStep (CQ A ι) R)) :
    brRun (c ++ (loads k e f).map ALetter.toB ++ c') =
      brRun (c ++ [.unit fun ρ => (-Complex.I) •
        CompilingEmbedded.embMat (ce k e) (loadMat k (f ρ))] ++ c') := by
  let q : A k → CQ A ι := fun a => .inr (anchor k e, ⟨k, a⟩)
  let S : A k → (R → F2) → Matrix (CQ A ι → F2) (CQ A ι → F2) ℂ := fun a ρ =>
    if decide (f ρ = a) then STower.sgate false (q a) else 1
  let g : A k → List ((R → F2) → Matrix (CQ A ι → F2) (CQ A ι → F2) ℂ) := fun a =>
    [fun _ => Clifford.hadamard (q a), S a, S a, fun _ => Clifford.hadamard (q a)]
  have hmap : (loads k e f).map ALetter.toB =
      ((univ : Finset (A k)).toList.flatMap g).map BStep.unit := by
    simp only [loads, List.map_flatMap]
    rfl
  have hprod : ∀ ρ (L : List (A k)), L.Nodup → ((L.flatMap g).reverse.map fun U => U ρ).prod =
      if f ρ ∈ L then (-Complex.I) • Pauli.toMatrix (GenPauli.X (q (f ρ))) else 1 := by
    intro ρ L hL
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons, List.reverse_append, List.map_append, List.prod_append,
        ih (List.nodup_cons.mp hL).2]
      by_cases ha : f ρ = a
      · subst ha
        simp [(List.nodup_cons.mp hL).1, g, S, hadamard_mul_sgate_mul_sgate_mul_hadamard]
      · simp [ha, g, S, Clifford.hadamard_mul_self]
  rw [hmap, brRun_append_units]
  refine congrArg (fun U => brRun (c ++ [BStep.unit U] ++ c')) (funext fun ρ => ?_)
  rw [hprod ρ _ (Finset.nodup_toList _), ite_eq_left (Finset.mem_toList.mpr (Finset.mem_univ _)),
    embMat_loadMat]

-- SKEL unit=g10.cr_claw size=M route=every letter of loads is a unit (ALetter.toB of a gate or
--   of sc); brRun_append_units; the four letters of loadL q b multiply to H S^b S^b H = X^b on
--   q (STower.sgate false squared is Z, H Z H = X, as single-qubit matrices through
--   CompilingEmbedded.embMat_onSite); q = ce k e (.inr a); the X on distinct control qubits
--   commute and b is true for a = f ρ only, so the product is embMat (ce k e) (loadMat k (f ρ))
/-- **The loads of an instruction are one step**: `X` on the control qubit of `f ρ`. -/
theorem brRun_loads (k : K) (e : κ k ↪ ι) (f : (R → F2) → A k) (c c' : List (BStep (CQ A ι) R)) :
    brRun (c ++ (loads k e f).map ALetter.toB ++ c') =
      brRun (c ++ [.unit fun ρ => CompilingEmbedded.embMat (ce k e) (loadMat k (f ρ))] ++ c') := by
  sorry

/-- **The word of a controlled unitary is one step.** -/
theorem brRun_wordGates (k : K) (e : κ k ↪ ι) (w : ∀ k, List (RGate (κ k ⊕ A k)))
    (c c' : List (BStep (CQ A ι) R)) :
    brRun (c ++ ((w k).map fun a => ALetter.gate (rmap (ce k e) a)).map ALetter.toB ++ c') =
      brRun (c ++ [.unit fun _ => CompilingEmbedded.embMat (ce k e)
        ((w k).reverse.map RGate.mat).prod] ++ c') := by
  have h : ((w k).map fun a => ALetter.gate (rmap (ce k e) a)).map ALetter.toB =
      ((w k).map fun a (_ : R → F2) => CompilingEmbedded.embMat (ce k e) a.mat).map
        BStep.unit := by
    simp only [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, ALetter.toB, mat_rmap]
  rw [h, brRun_append_units]
  refine congrArg (fun U => brRun (c ++ [BStep.unit U] ++ c')) (funext fun _ => ?_)
  rw [CompilingEmbedded.embMat_list_prod (ce k e).injective]
  simp only [List.map_reverse, List.map_map]
  rfl

/-- **The letters of an instruction are one step up to a global phase**: `-1` for a gate (the
phase `-i` of the loads, twice), `1` for a measurement. -/
theorem exists_brRun_iword (w : ∀ k, List (RGate (κ k ⊕ A k))) (i : AInstr κ A ι R)
    (c c' : List (BStep (CQ A ι) R)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      brRun (c ++ (iword w i).map ALetter.toB ++ c') = z • brRun (c ++ [cWordB w i] ++ c') := by
  cases i with
  | meas q s => exact ⟨1, norm_one, by rw [one_smul]; rfl⟩
  | gate k e f =>
    refine ⟨-1, by rw [norm_neg, norm_one], ?_⟩
    conv_lhs => simp only [iword, List.map_append, List.append_assoc]
    rw [← List.append_assoc c, brRun_loads_smul, ← List.append_assoc (c ++ _), brRun_wordGates,
      ← List.append_assoc (c ++ _ ++ _), brRun_loads_smul,
      show ∀ U₁ U₂ U₃ : (R → F2) → Matrix (CQ A ι → F2) (CQ A ι → F2) ℂ,
        c ++ [BStep.unit U₁] ++ [BStep.unit U₂] ++ [BStep.unit U₃] ++ c' =
          c ++ [U₁, U₂, U₃].map BStep.unit ++ c' from fun _ _ _ => by simp,
      brRun_append_units, show cWordB w (.gate k e f) = .unit _ from rfl, ← brRun_smul_unit]
    refine congrArg (fun U => brRun (c ++ [BStep.unit U] ++ c')) (funext fun ρ => ?_)
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I]
    rw [← CompilingEmbedded.embMat_mul (ce k e).injective,
      ← CompilingEmbedded.embMat_mul (ce k e).injective, mul_assoc]

/-- **The compiled word runs as its instructions up to a global phase.** -/
theorem exists_brRun_cword (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      brRun (wordB (cword c w).get) = z • brRun (c.layers.flatten.map (cWordB w)) := by
  have hw : wordB (cword c w).get = (cword c w).map ALetter.toB := by
    change (List.finRange _).map (ALetter.toB ∘ (cword c w).get) = _
    rw [← List.map_map, List.map_get_finRange]
  have key : ∀ (l : List (AInstr κ A ι R)) (c₀ : List (BStep (CQ A ι) R)), ∃ z : ℂ, ‖z‖ = 1 ∧
      brRun (c₀ ++ l.flatMap fun i => (iword w i).map ALetter.toB) =
        z • brRun (c₀ ++ l.map (cWordB w)) := by
    intro l
    induction l with
    | nil => exact fun c₀ => ⟨1, norm_one, by rw [one_smul]; rfl⟩
    | cons i l ih =>
      intro c₀
      obtain ⟨z₁, hz₁, h₁⟩ := exists_brRun_iword w i c₀
        (l.flatMap fun i => (iword w i).map ALetter.toB)
      obtain ⟨z₂, hz₂, h₂⟩ := ih (c₀ ++ [cWordB w i])
      refine ⟨z₁ * z₂, by rw [norm_mul, hz₁, hz₂, one_mul], ?_⟩
      rw [List.flatMap_cons, ← List.append_assoc, h₁, h₂, mul_smul, List.map_cons,
        List.append_assoc, List.singleton_append]
  obtain ⟨z, hz, h⟩ := key c.layers.flatten []
  refine ⟨z, hz, ?_⟩
  rw [hw, cword, List.map_flatMap]
  simpa using h

/-- **The compiled word has the outcome law of its instructions**, one step each. -/
theorem brLaw_cword {Out : Type} [DecidableEq Out] (rd : (CQ A ι → F2) → (R → F2) → Out)
    (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    brLaw rd (wordB (cword c w).get) = brLaw rd (c.layers.flatten.map (cWordB w)) := by
  obtain ⟨z, hz, h⟩ := exists_brRun_cword c w
  exact brLaw_eq_of_brRun_eq_smul rd hz h

-- SKEL unit=g10.cr_claw size=M route=wordB l.get = l.map ALetter.toB (List.finRange_map_get);
--   cword is a flatMap, so induct on the instructions with brRun_append; for a gate,
--   brRun_loads twice and brRun_wordGates, then brRun_append_units on the three units and
--   CompilingEmbedded.embMat_mul (ce k e).injective
/-- **The compiled word runs as its instructions, one step each.** -/
theorem brRun_cword (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    brRun (wordB (cword c w).get) = brRun (c.layers.flatten.map (cWordB w)) := by
  sorry

omit [Fintype K] [DecidableEq K] [∀ k, Fintype (A k)] [∀ k, Nonempty (κ k)] in
/-- **The controlled unitary of a kind on the basis vector of `a`** is `V k a`. -/
theorem wsel_single (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) (k : K) (a : A k) :
    Wsel V k (Pi.single a 1) = V k a := by
  have h : ∃ a', (Pi.single a' (1 : F2) : A k → F2) = Pi.single a 1 := ⟨a, rfl⟩
  rw [Wsel, dite_eq_left h]
  exact congrArg (V k) (Pi.single_left_injective one_ne_zero h.choose_spec)

omit [∀ k, Fintype (κ k)] in
/-- **A controlled unitary on the qubits of a gate and the control qubits of its anchor** acts on
every state of the control qubits as the unitary it selects. -/
theorem embMat_ce_ctrlMat_mulVec (k : K) (e : κ k ↪ ι) [Fintype (κ k)]
    (W : (A k → F2) → Matrix.unitaryGroup (κ k → F2) ℂ) (Φ : (CQ A ι → F2) → ℂ)
    (y : CQ A ι → F2) :
    (CompilingEmbedded.embMat (ce k e) (ctrlMat W) *ᵥ Φ) y =
      (CompilingEmbedded.embMat e (W fun b => y (.inr (anchor k e, ⟨k, b⟩))).val *ᵥ
        fun x => Φ (Sum.elim x fun r => y (.inr r))) fun q => y (.inl q) :=
  embMat_ctrlMat_mulVec e _ W Φ y

/-- **The exact controlled unitaries keep the control qubits at `0`**: the branches of the
instructions with their exact controlled unitaries are the branches of the circuit, the control
qubits at `0`. -/
theorem brRun_cIdealB (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ)
    (l : List (AInstr κ A ι R)) (ρ : R → F2) (x : CQ A ι → F2) :
    brRun (l.map (cIdealB V)) ρ x =
      if ∀ p, x (.inr p) = 0 then brRun (l.map (AInstr.toB V)) ρ (fun q => x (.inl q))
      else 0 := by
  suffices h : brRun (l.map (cIdealB V)) = fun ρ x =>
      if ∀ p, x (.inr p) = 0 then brRun (l.map (AInstr.toB V)) ρ (fun q => x (.inl q))
      else 0 from congrFun (congrFun h ρ) x
  induction l using List.reverseRecOn with
  | nil =>
    funext ρ x
    have hx0 : x = 0 ↔ (∀ p, x (.inr p) = 0) ∧ (fun q => x (.inl q)) = 0 := by
      refine ⟨fun h => ⟨fun p => by rw [h]; rfl, by rw [h]; rfl⟩, fun ⟨h₁, h₂⟩ => ?_⟩
      funext j
      rcases j with q | p
      · exact congrFun h₂ q
      · exact h₁ p
    simp only [List.map_nil, brRun, List.foldl_nil]
    by_cases h₁ : ∀ p, x (.inr p) = 0
    · rw [ite_eq_left h₁]
      exact if_congr (and_congr_right fun _ => hx0.trans (and_iff_right h₁)) rfl rfl
    · rw [ite_eq_right h₁, ite_eq_right]
      rintro ⟨-, rfl⟩
      exact h₁ fun _ => rfl
  | append_singleton l i ih =>
    funext ρ x
    rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      brRun_append_singleton, brRun_append_singleton]
    cases i with
    | meas q s =>
      simp only [cIdealB, AInstr.toB, bStep, ih]
      split_ifs <;> rfl
    | gate k e f =>
      simp only [cIdealB, AInstr.toB, bStep, ih]
      rw [CompilingEmbedded.embMat_mul (ce k e).injective,
        CompilingEmbedded.embMat_mul (ce k e).injective, ← mulVec_mulVec, ← mulVec_mulVec,
        embMat_loadMat_mulVec, embMat_ce_ctrlMat_mulVec]
      simp only [embMat_loadMat_mulVec]
      set d : CQ A ι → F2 := Pi.single (Sum.inr (anchor k e, ⟨k, f ρ⟩)) 1 with hd
      have hE : ∀ x' : ι → F2, Sum.elim x' (fun r => (x + d) (.inr r)) + d =
          Sum.elim x' fun r => x (.inr r) := fun x' => by
        funext j
        rcases j with q | p
        · simp [hd]
        · simp only [Pi.add_apply, Sum.elim_inr]
          rw [add_assoc, F2.add_self, add_zero]
      have hxl : (fun q => (x + d) (.inl q)) = fun q => x (.inl q) := by
        funext q
        simp [hd]
      simp only [hE, hxl, Sum.elim_inr, Sum.elim_inl]
      by_cases hx : ∀ p, x (.inr p) = 0
      · have hW : (fun b => (x + d) (.inr (anchor k e, ⟨k, b⟩))) = Pi.single (f ρ) 1 := by
          funext b
          simp [hd, hx, Pi.single_apply]
        simp only [hx, implies_true, ↓reduceIte, hW, wsel_single]
      · simp only [hx, ↓reduceIte]
        exact congrFun (Matrix.mulVec_zero _) _

/-- **The exact controlled unitaries give the outcome law of the circuit.** -/
theorem brLaw_cIdealB (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ)
    (c : ACircuit κ A ι R) :
    brLaw cRd (c.layers.flatten.map (cIdealB V)) = aLaw V c := by
  funext o
  simp only [brLaw, aLaw]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← (Equiv.sumArrowEquivProdArrow ι (ι × Σ k, A k) F2).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsymm : ∀ y, (Equiv.sumArrowEquivProdArrow ι (ι × Σ k, A k) F2).symm (x, y) =
      Sum.elim x y := fun _ => rfl
  rw [Finset.sum_eq_single 0]
  · simp only [hsymm, brRun_cIdealB, cRd, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply,
      implies_true, ↓reduceIte]
  · intro y _ hy
    have hy' : ¬∀ p, y p = 0 := fun h => hy (funext h)
    simp only [hsymm, brRun_cIdealB, Sum.elim_inr, hy', ↓reduceIte, norm_zero]
    simp
  · simp

omit [Fintype R] [DecidableEq R] in
/-- **The steps of the instructions with the words of the controlled unitaries are unitary.** -/
theorem bUnitary_cWordB (w : ∀ k, List (RGate (κ k ⊕ A k))) (l : List (AInstr κ A ι R)) :
    BUnitary (l.map (cWordB w)) := by
  intro U hU ρ
  obtain ⟨i, -, hi⟩ := List.mem_map.mp hU
  cases i with
  | gate k e f =>
    simp only [cWordB, BStep.unit.injEq] at hi
    subst hi
    refine CompilingEmbedded.embMat_mem_unitary (ce k e).injective
      (mul_mem (mul_mem (loadMat_mem_unitaryGroup k (f ρ)) ?_) (loadMat_mem_unitaryGroup k (f ρ)))
    exact Submonoid.list_prod_mem _ fun M hM => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hM
      exact RGate.mat_mem_unitaryGroup g
  | meas q s => simp [cWordB] at hi

omit [Fintype R] [DecidableEq R] in
/-- **The steps of the instructions with the exact controlled unitaries are unitary.** -/
theorem bUnitary_cIdealB (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ)
    (l : List (AInstr κ A ι R)) : BUnitary (l.map (cIdealB V)) := by
  intro U hU ρ
  obtain ⟨i, -, hi⟩ := List.mem_map.mp hU
  cases i with
  | gate k e f =>
    simp only [cIdealB, BStep.unit.injEq] at hi
    subst hi
    exact CompilingEmbedded.embMat_mem_unitary (ce k e).injective
      (mul_mem (mul_mem (loadMat_mem_unitaryGroup k (f ρ)) (ctrlMat_mem_unitaryGroup _))
        (loadMat_mem_unitaryGroup k (f ρ)))
  | meas q s => simp [cIdealB] at hi

omit [Fintype R] [DecidableEq R] in
/-- The steps of the instructions with the words write the record slots of the instructions. -/
theorem filterMap_slot_cWordB (w : ∀ k, List (RGate (κ k ⊕ A k))) (l : List (AInstr κ A ι R)) :
    (l.map (cWordB w)).filterMap BStep.slot = l.filterMap AInstr.slot := by
  rw [List.filterMap_map]
  congr 1
  funext i
  cases i <;> rfl

omit [Fintype R] [DecidableEq R] in
/-- The steps of the instructions with the exact controlled unitaries write the record slots of
the instructions. -/
theorem filterMap_slot_cIdealB (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ)
    (l : List (AInstr κ A ι R)) :
    (l.map (cIdealB V)).filterMap BStep.slot = l.filterMap AInstr.slot := by
  rw [List.filterMap_map]
  congr 1
  funext i
  cases i <;> rfl

omit [Fintype R] [DecidableEq R] in
open scoped Matrix.Norms.L2Operator in
/-- **An instruction with a word within `δ` of its controlled unitary**, up to a phase, is within
`δ` of the instruction with the exact controlled unitary. -/
theorem bClose_cWordB_cIdealB (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) {δ : ℝ}
    (hw : ∀ k, ∃ μ : ℂ, ‖μ‖ = 1 ∧
      ‖μ • ((w k).reverse.map RGate.mat).prod - ctrlMat (Wsel V k)‖ ≤ δ)
    (i : AInstr κ A ι R) : BClose δ (cWordB w i) (cIdealB V i) := by
  cases i with
  | meas q s => exact Or.inl ⟨.inl q, s, rfl, rfl⟩
  | gate k e f =>
    obtain ⟨μ, hμ, hd⟩ := hw k
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      simp at hμ
    refine Or.inr ⟨_, _, μ⁻¹, rfl, rfl, by rw [norm_inv, hμ, inv_one], fun ρ => ?_⟩
    have hL := loadMat_mem_unitaryGroup (κ := κ) k (f ρ)
    set L := loadMat (κ := κ) k (f ρ)
    set W := ((w k).reverse.map RGate.mat).prod
    set C : Matrix (κ k ⊕ A k → F2) (κ k ⊕ A k → F2) ℂ := ctrlMat (Wsel V k)
    have heq : L * W * L - μ⁻¹ • (L * C * L) = L * (μ⁻¹ • (μ • W - C)) * L := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hμ0, one_smul, mul_sub, sub_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [← CompilingEmbedded.embMat_smul, ← CompilingEmbedded.embMat_sub, heq]
    refine (CompilingEmbedded.norm_embMat_le (ce k e).injective _).trans ?_
    rw [CStarRing.norm_mul_mem_unitary _ hL, CStarRing.norm_mem_unitary_mul _ hL, norm_smul,
      norm_inv, hμ, inv_one, one_mul]
    exact hd

open scoped Matrix.Norms.L2Operator in
/-- **Words within `δ` give the outcome law of the circuit within `N δ`**: when the word of every
kind is within `δ` of its controlled unitary up to a phase, the compiled word has outcome law
within `N δ` of the ideal adaptive circuit, `N` the number of its instructions. -/
theorem statDist_cword_le (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ)
    (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ k, ∃ μ : ℂ, ‖μ‖ = 1 ∧
      ‖μ • ((w k).reverse.map RGate.mat).prod - ctrlMat (Wsel V k)‖ ≤ δ) :
    statDist (awLaw (cword c w).get cRd) (aLaw V c) ≤ c.layers.flatten.length * δ := by
  rw [awLaw, brLaw_cword, ← brLaw_cIdealB V c]
  have h := statDist_brLaw_le cRd hδ (bUnitary_cWordB w c.layers.flatten)
    (bUnitary_cIdealB V c.layers.flatten) (List.forall₂_map_left_iff.2
      (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun i _ => bClose_cWordB_cIdealB V w hw i)))
  rwa [List.length_map] at h

end CRec

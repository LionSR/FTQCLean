/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Semantics.CircuitBridge
import FTQCLean.Circuit.ZBack

/-!
# The Born rule for parities of measurement outcomes

For a flat circuit `c` with Hermitian measurements, a commuting check `w` (a parity of
measurements whose back-propagated operator `P_w = backPropPauli c w` commutes with every
measurement) has the expectation `∑_r (-1)^{w ⬝ r} Pr(r) = tr(P_w ρ)` on every input `ρ`: the
parity is a measurement of `P_w` on the input (`sum_neg_one_pow_trace_branchOp`). By Fourier
inversion over `F₂^O`, the clean law of the observables of detector data whose parities are all
commuting checks is the Born law of the commuting operators `P_{W_o}` on the input
(`sum_cleanDetObsProb_eq`).

For `CNOT` circuits whose measured parity only involves `Z`-type measurements, the back-propagated
operator is a `Z`-type operator with trivial phase (`backPropPauli_eq_ofZ`).

## Main results

* `FlatCircuit.sum_trace_branchOp`: the branch operators form a complete family.
* `FlatCircuit.sum_neg_one_pow_trace_branchOp`: **the Born rule for one parity**.
* `FlatCircuit.sum_cleanDetObsProb_eq`: **the Born rule for the joint law of the observables**.
* `FlatCircuit.backPropPauli_eq_ofZ`: back-propagated `Z`-parities are `Z`-type operators.
* `FlatCircuit.zBornLaw_eq_sum`: the Born law of commuting `Z`-type operators is the law of the
  parities of a computational-basis measurement.
-/

open Matrix FTQCLean.Semantics QuantumCircuit

namespace CircuitInstr

variable {ι : Type*}

/-- A `CNOT` gate, the identity gate or a Pauli product measurement. -/
def IsCnotInstr : CircuitInstr ι → Prop
  | .gate (.CNOT _ _ _) => True
  | .gate (.pauli P) => P = 1
  | .gate _ => False
  | .mpp _ => True

end CircuitInstr

namespace FlatCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-! ### Completeness of the branch operators -/

/-- **The branch operators form a complete family**: `∑_r B_r X B_r† ` has the trace of `X`. -/
theorem sum_trace_branchOp (c : FlatCircuit Q) (hc : MeasHermitian c)
    (X : Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ r : Fin (numMeas c) → F2, (branchOp c r * X * (branchOp c r)ᴴ).trace = X.trace := by
  have hmap : (∑ p : (toQICCircuit c).Index, (toQICCircuit c).kraus StabGate.ev p * X *
      ((toQICCircuit c).kraus StabGate.ev p)ᴴ) = (toQICCircuit c).map StabGate.ev X := rfl
  have htr := (toQICCircuit c).trace_map StabGate.ev (toQICCircuit_forall_isTP c hc) X
  rw [← hmap, Matrix.trace_sum] at htr
  rw [← htr]
  exact (Fintype.sum_bijective (readout c) (readout_bijective c) _ _
    fun p => by rw [toQICCircuit_kraus_eq_branchOp]).symm

/-- **The Born rule for a parity**: the expectation of the sign `(-1)^{w ⬝ r}` of a commuting
check is the expectation of its back-propagated operator on the input. -/
theorem sum_neg_one_pow_trace_branchOp (c : FlatCircuit Q) (hc : MeasHermitian c)
    {w : Fin (numMeas c) → F2} (hw : IsCommutingCheck c w) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ r : Fin (numMeas c) → F2,
        (-1 : ℂ) ^ (w ⬝ᵥ r).val * (branchOp c r * ρ * (branchOp c r)ᴴ).trace =
      (Pauli.toMatrix (backPropPauli c w) * ρ).trace := by
  rw [← sum_trace_branchOp c hc]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.mul_assoc, branchOp_mul_toMatrix_backPropPauli c hc hw r, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-! ### Fourier inversion over `F₂^O` -/

/-- The character sum `∑_s (-1)^{s ⬝ v} = 2^{|O|} [v = 0]`. -/
theorem sum_neg_one_pow_dotProduct_F2 {O : Type} [Fintype O] [DecidableEq O] (v : O → F2) :
    ∑ s : O → F2, (-1 : ℂ) ^ (s ⬝ᵥ v).val =
      if v = 0 then (2 : ℂ) ^ Fintype.card O else 0 := by
  split_ifs with hv
  · subst hv
    simp [ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have h1 : (Pi.single i (1 : F2)) ⬝ᵥ v = 1 := by
      rw [single_dotProduct, one_mul]
      exact F2.eq_one_of_ne_zero hi
    set T := ∑ s : O → F2, (-1 : ℂ) ^ (s ⬝ᵥ v).val
    have hT : T = -T := by
      calc T = ∑ s : O → F2, (-1 : ℂ) ^ ((s + Pi.single i 1) ⬝ᵥ v).val :=
            (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun _ => rfl).symm
        _ = -T := by
          simp only [add_dotProduct, neg_one_pow_add_F2, h1,
            show (1 : ZMod 2).val = 1 from rfl, pow_one, mul_neg_one, Finset.sum_neg_distrib, T]
    have : (2 : ℂ) * T = 0 := by linear_combination hT
    simpa using this

theorem add_self_F2 {O : Type} (v : O → F2) : v + v = 0 := by
  funext i
  change v i + v i = 0
  generalize v i = a
  revert a
  decide

/-- The indicator of `x = o` as a character sum. -/
theorem indicator_eq_sum_neg_one_pow {O : Type} [Fintype O] [DecidableEq O] (x o : O → F2) :
    (if x = o then (1 : ℂ) else 0) =
      ((2 : ℂ) ^ Fintype.card O)⁻¹ * ∑ s : O → F2, (-1 : ℂ) ^ (s ⬝ᵥ (x + o)).val := by
  rw [sum_neg_one_pow_dotProduct_F2]
  have h2 : (2 : ℂ) ^ Fintype.card O ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases h : x = o
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (add_self_F2 x)]
    exact (inv_mul_cancel₀ h2).symm
  · have h' : x + o ≠ 0 := fun h0 => h (by
      calc x = x + (o + o) := by rw [add_self_F2, add_zero]
        _ = (x + o) + o := (add_assoc _ _ _).symm
        _ = o := by rw [h0, zero_add])
    rw [ite_eq_right h, ite_eq_right h', mul_zero]

/-! ### The joint law of the observables -/

/-- **The Born rule for the joint law of the observables.** If every parity `s ᵥ* δ.obs` of the
observables is a commuting check, the clean law of the observables is the Fourier transform of
the expectations of the back-propagated operators: the joint Born law of the commuting operators
`P_{W_o}` on the input. -/
theorem sum_cleanDetObsProb_eq {D O : Type} [Fintype D] [Fintype O] [DecidableEq D]
    [DecidableEq O] (c : FlatCircuit Q) (hc : MeasHermitian c) (δ : DetectorData c D O)
    (hcomm : ∀ s : O → F2, IsCommutingCheck c (s ᵥ* δ.obs))
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (o : O → F2) :
    ∑ d, cleanDetObsProb c δ ρ (d, o) =
      (((2 : ℂ) ^ Fintype.card O)⁻¹ * ∑ s : O → F2, (-1 : ℂ) ^ (s ⬝ᵥ o).val *
        (Pauli.toMatrix (backPropPauli c (s ᵥ* δ.obs)) * ρ).trace).re := by
  set g : (Fin (numMeas c) → F2) → (D → F2) × (O → F2) := fun r => (δ.det *ᵥ r, δ.obs *ᵥ r)
  have hg : cleanDetObsReadout c δ = g ∘ readout c := rfl
  have step1 : ∑ d, cleanDetObsProb c δ ρ (d, o) =
      ∑ r : Fin (numMeas c) → F2,
        if δ.obs *ᵥ r = o then (branchOp c r * ρ * (branchOp c r)ᴴ).trace.re else 0 := by
    simp only [cleanDetObsProb, hg,
      outcomeProb_comp_of_bijective StabGate.ev (toQICCircuit c) (readout_bijective c),
      toQICCircuit_outcomeProb_eq_branchOp, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (δ.det *ᵥ r)]
    · simp only [g, Prod.mk.injEq, true_and]
    · intro d _ hd
      rw [ite_eq_right fun h => hd (congrArg Prod.fst h).symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [step1]
  have step2 : (∑ r : Fin (numMeas c) → F2,
      if δ.obs *ᵥ r = o then (branchOp c r * ρ * (branchOp c r)ᴴ).trace.re else 0) =
      (∑ r : Fin (numMeas c) → F2, (if δ.obs *ᵥ r = o then (1 : ℂ) else 0) *
        (branchOp c r * ρ * (branchOp c r)ᴴ).trace).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [step2]
  congr 1
  simp only [indicator_eq_sum_neg_one_pow, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← sum_neg_one_pow_trace_branchOp c hc (hcomm s), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [dotProduct_add, neg_one_pow_add_F2, Matrix.dotProduct_mulVec]
  simp only [Matrix.mul_assoc]
  ring

/-! ### Back-propagated `Z`-parities in `CNOT` circuits -/

theorem cnot_ofZ_apply (c t : Q) (h : c ≠ t) (v : Q → F2) :
    PauliAut.cnot c t h (Pauli.ofZ v) = Pauli.ofZ (Function.update v c (v c + v t)) := by
  ext1
  · funext i
    by_cases hi : i = t <;> simp [Pauli.cnotFun, hi]
  · rfl
  · rfl

theorem cnot_inv_ofZ (c t : Q) (h : c ≠ t) (v : Q → F2) :
    (PauliAut.cnot c t h)⁻¹ (Pauli.ofZ v) = Pauli.ofZ (Function.update v c (v c + v t)) := by
  have e : PauliAut.cnot c t h (Pauli.ofZ (Function.update v c (v c + v t))) = Pauli.ofZ v := by
    rw [cnot_ofZ_apply]
    congr 1
    funext i
    by_cases hi : i = c
    · subst hi
      simp only [Function.update_self, Function.update_of_ne h.symm, add_assoc]
      rw [show v t + v t = 0 by generalize v t = a; revert a; decide, add_zero]
    · simp only [Function.update_of_ne hi]
  rw [← e, PauliAut.inv_apply_apply]

/-- **Back-propagated `Z`-parities are `Z`-type operators with trivial phase**: in a circuit of
`CNOT` gates, identity gates and measurements, a parity of measurements of `Z`-type operators
back-propagates to a `Z`-type operator. -/
theorem backPropPauli_eq_ofZ : ∀ (c : FlatCircuit Q) (w : Fin (numMeas c) → F2),
    (∀ i ∈ c, i.IsCnotInstr) → (∀ m, w m ≠ 0 → ∃ v, c.measPauli m = Pauli.ofZ v) →
    ∃ v, backPropPauli c w = Pauli.ofZ v
  | [], _, _, _ => ⟨0, rfl⟩
  | .gate g :: c, w, hc, hw => by
    obtain ⟨v, hv⟩ := backPropPauli_eq_ofZ c w (fun i hi => hc i (List.mem_cons_of_mem _ hi))
      (fun m hm => hw m hm)
    have hg := hc _ List.mem_cons_self
    rw [backPropPauli, hv]
    cases g with
    | CNOT a b h => exact ⟨_, cnot_inv_ofZ a b h v⟩
    | pauli P =>
      change P = 1 at hg
      subst hg
      exact ⟨v, by simp [CliffordGate.toPauliAut]⟩
    | H _ => exact hg.elim
    | S _ => exact hg.elim
    | CZ _ _ _ => exact hg.elim
  | .mpp P :: c, w, hc, hw => by
    obtain ⟨v, hv⟩ := backPropPauli_eq_ofZ c (fun m => w m.succ)
      (fun i hi => hc i (List.mem_cons_of_mem _ hi)) (fun m hm => by
        obtain ⟨u, hu⟩ := hw m.succ hm
        exact ⟨u, by simpa [measPauli] using hu⟩)
    rw [backPropPauli, hv]
    by_cases h0 : w (0 : Fin (numMeas c + 1)) = 1
    · obtain ⟨u, hu⟩ := hw (0 : Fin (numMeas c + 1)) (by rw [h0]; exact one_ne_zero)
      change P = Pauli.ofZ u at hu
      simp only [h0, ↓reduceIte, hu]
      exact ⟨u + v, (GenPauli.ofZ_add u v).symm⟩
    · simp only [h0, ↓reduceIte, one_mul]
      exact ⟨v, rfl⟩

/-! ### The Born law of commuting `Z`-type operators -/

/-- **The joint Born law of commuting `Z`-type operators** `Z^{z_o}`, `o ∈ O`, on a vector `ψ`, in
Fourier form: the probability of the outcomes `o` is
`2^{-|O|} ∑_s (-1)^{s ⬝ o} ⟨ψ| Z^{∑_o s_o z_o} |ψ⟩`. -/
noncomputable def zBornLaw {ι O : Type} [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    (z : O → ι → F2) (ψ : (ι → F2) → ℂ) (o : O → F2) : ℝ :=
  (((2 : ℂ) ^ Fintype.card O)⁻¹ * ∑ s : O → F2, (-1 : ℂ) ^ (s ⬝ᵥ o).val *
    (star ψ ⬝ᵥ (Pauli.toMatrix (Pauli.ofZ (∑ i, s i • z i)) *ᵥ ψ))).re


theorem toMatrix_ofZ_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → F2)
    (ψ : (ι → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofZ v) *ᵥ ψ = fun x => (-1 : ℂ) ^ (v ⬝ᵥ x).val * ψ x := by
  funext x
  simp [Matrix.mulVec, dotProduct, Pauli.toMatrix_apply]

theorem sum_smul_dotProduct {ι O : Type} [Fintype ι] [Fintype O] (s : O → F2) (z : O → ι → F2)
    (x : ι → F2) : (∑ i, s i • z i) ⬝ᵥ x = s ⬝ᵥ fun i => z i ⬝ᵥ x := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **The Born law of commuting `Z`-type operators is the law of the parities of a
computational-basis measurement**: the probability of the outcomes `o` is the weight of the basis
strings `x` with `z_o ⬝ x = o_o` for every `o`. -/
theorem zBornLaw_eq_sum {ι O : Type} [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    (z : O → ι → F2) (ψ : (ι → F2) → ℂ) (o : O → F2) :
    zBornLaw z ψ o =
      ∑ x : ι → F2, if (fun i => z i ⬝ᵥ x) = o then Complex.normSq (ψ x) else 0 := by
  have hexp : ∀ s : O → F2,
      star ψ ⬝ᵥ (Pauli.toMatrix (Pauli.ofZ (∑ i, s i • z i)) *ᵥ ψ) =
        ∑ x : ι → F2, (-1 : ℂ) ^ (s ⬝ᵥ fun i => z i ⬝ᵥ x).val * (Complex.normSq (ψ x) : ℂ) := by
    intro s
    rw [toMatrix_ofZ_mulVec]
    refine Finset.sum_congr rfl fun x _ => ?_
    beta_reduce
    rw [sum_smul_dotProduct, Complex.normSq_eq_conj_mul_self]
    simp only [Pi.star_apply, RCLike.star_def]
    ring
  unfold zBornLaw
  simp only [hexp]
  have h : ((2 : ℂ) ^ Fintype.card O)⁻¹ * ∑ s : O → F2, (-1 : ℂ) ^ (s ⬝ᵥ o).val *
      ∑ x : ι → F2, (-1 : ℂ) ^ (s ⬝ᵥ fun i => z i ⬝ᵥ x).val * (Complex.normSq (ψ x) : ℂ) =
      ∑ x : ι → F2, (if (fun i => z i ⬝ᵥ x) = o then (1 : ℂ) else 0) *
        (Complex.normSq (ψ x) : ℂ) := by
    simp only [indicator_eq_sum_neg_one_pow, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => ?_
    rw [dotProduct_add, neg_one_pow_add_F2]
    ring
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp


/-! ### Back-propagated `X`-parities -/

theorem cnot_ofX_apply (c t : Q) (h : c ≠ t) (v : Q → F2) :
    PauliAut.cnot c t h (Pauli.ofX v) = Pauli.ofX (Function.update v t (v t + v c)) := by
  ext1
  · rfl
  · funext i
    by_cases hi : i = c <;> simp [Pauli.cnotFun, hi]
  · rfl

theorem cnot_inv_ofX (c t : Q) (h : c ≠ t) (v : Q → F2) :
    (PauliAut.cnot c t h)⁻¹ (Pauli.ofX v) = Pauli.ofX (Function.update v t (v t + v c)) := by
  have e : PauliAut.cnot c t h (Pauli.ofX (Function.update v t (v t + v c))) = Pauli.ofX v := by
    rw [cnot_ofX_apply]
    congr 1
    funext i
    by_cases hi : i = t
    · subst hi
      simp only [Function.update_self, Function.update_of_ne h, add_assoc]
      rw [show v c + v c = 0 by generalize v c = a; revert a; decide, add_zero]
    · simp only [Function.update_of_ne hi]
  rw [← e, PauliAut.inv_apply_apply]

/-- **Back-propagated `X`-parities are `X`-type operators with trivial phase**: in a circuit of
`CNOT` gates, identity gates and measurements, a parity of measurements of `X`-type operators
back-propagates to an `X`-type operator. -/
theorem backPropPauli_eq_ofX : ∀ (c : FlatCircuit Q) (w : Fin (numMeas c) → F2),
    (∀ i ∈ c, i.IsCnotInstr) → (∀ m, w m ≠ 0 → ∃ v, c.measPauli m = Pauli.ofX v) →
    ∃ v, backPropPauli c w = Pauli.ofX v
  | [], _, _, _ => ⟨0, rfl⟩
  | .gate g :: c, w, hc, hw => by
    obtain ⟨v, hv⟩ := backPropPauli_eq_ofX c w (fun i hi => hc i (List.mem_cons_of_mem _ hi))
      (fun m hm => hw m hm)
    have hg := hc _ List.mem_cons_self
    rw [backPropPauli, hv]
    cases g with
    | CNOT a b h => exact ⟨_, cnot_inv_ofX a b h v⟩
    | pauli P =>
      change P = 1 at hg
      subst hg
      exact ⟨v, by simp [CliffordGate.toPauliAut]⟩
    | H _ => exact hg.elim
    | S _ => exact hg.elim
    | CZ _ _ _ => exact hg.elim
  | .mpp P :: c, w, hc, hw => by
    obtain ⟨v, hv⟩ := backPropPauli_eq_ofX c (fun m => w m.succ)
      (fun i hi => hc i (List.mem_cons_of_mem _ hi)) (fun m hm => by
        obtain ⟨u, hu⟩ := hw m.succ hm
        exact ⟨u, by simpa [measPauli] using hu⟩)
    rw [backPropPauli, hv]
    by_cases h0 : w (0 : Fin (numMeas c + 1)) = 1
    · obtain ⟨u, hu⟩ := hw (0 : Fin (numMeas c + 1)) (by rw [h0]; exact one_ne_zero)
      change P = Pauli.ofX u at hu
      simp only [h0, ↓reduceIte, hu]
      exact ⟨u + v, (GenPauli.ofX_add u v).symm⟩
    · simp only [h0, ↓reduceIte, one_mul]
      exact ⟨v, rfl⟩

/-- **The joint Born law of commuting `X`-type operators** `X^{z_o}`, `o ∈ O`, on a vector `ψ`, in
Fourier form. -/
noncomputable def xBornLaw {ι O : Type} [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    (z : O → ι → F2) (ψ : (ι → F2) → ℂ) (o : O → F2) : ℝ :=
  (((2 : ℂ) ^ Fintype.card O)⁻¹ * ∑ s : O → F2, (-1 : ℂ) ^ (s ⬝ᵥ o).val *
    (star ψ ⬝ᵥ (Pauli.toMatrix (Pauli.ofX (∑ i, s i • z i)) *ᵥ ψ))).re

end FlatCircuit

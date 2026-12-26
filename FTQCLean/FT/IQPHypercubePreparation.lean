/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.IQPHypercube

/-!
# Physical preparation and transversal readout of the hypercube IQP circuits

Bluvstein et al., arXiv:2312.03982, Methods, paragraph "[[8,3,2]] circuit implementation": "The
[[8,3,2]] code blocks are initialized in the `|-_L, +_L, -_L⟩` state", and the logical qubits are
measured in the `X` basis by measuring every physical qubit in the `X` basis. This file replaces
the logical Hadamard layers of `IQP.Hypercube.amplitude_logCircuit` by physical operations.

* **Preparation.** On one `[[8, 3, 2]]` block, `|+⟩` on the four qubits `0, e₀, e₁, e₂` of the
  cube and `|0⟩` on the other four, followed by twelve physical `CNOT`s and two physical `Z`s
  (`IQP.Hypercube.prepGates`), is the encoded state `|-_L, +_L, -_L⟩`
  (`IQP.Hypercube.circuitMatrix_prepGates_mulVec_plusZero`). On the `2^D` blocks the prepared
  product state is `enc |ψ_L⟩` with `ψ_L` the logical `|-, +, -⟩` on every block
  (`IQP.Hypercube.physPrep_eq_enc_mulVec`), and `ψ_L` is the logical `Z`s on the logical qubits
  `0` and `2` of every block applied to `|+⟩_L` (`IQP.Hypercube.logPrep_eq`).
* **Readout.** Measuring every physical qubit in the `X` basis is the logical `X`-basis
  measurement: the unnormalized `X`-basis amplitude `∑_f (-1)^{y·f} ψ(f)` of an encoded state
  `enc |ψ⟩` at the physical outcome `y` is `∏_v (1 + (-1)^{|y_v|})` times the logical `X`-basis
  amplitude of `ψ` at the decoded outcome `Y(v, i) = ∑_{x : x_i = 1} y(v, x)`, the parity of `y`
  on the face of logical `X̄ᵢ` (`IQP.Hypercube.xAmp_enc_mulVec`). Outcomes with odd parity on some
  block have amplitude zero; the others are decoded by face parities.
* **End to end.** `IQP.Hypercube.physical_amplitude_eq`: physical preparation, the physical
  hypercube circuit and transversal `X` readout give, up to the explicit block factor, the
  logical amplitude `⟨Y| H U H |0⟩` of the IQP circuit `U` that applies the logical `Z`s and then
  the logical hypercube circuit.

**Correction (preparation circuit):** the source specifies its preparation circuit only in the
extended-data figure `edfig:hypercube` ("preparing two 4-qubit GHZ states ... and subsequently
entangling them (as well as applying `Z` gates)"), whose vertex labels are not in the text. The
circuit here is an encoding circuit of the same state from `|+⟩` and `|0⟩` inputs by physical
`CNOT` and `Z` gates, not the figure's gate sequence. The blocks are prepared independently; the
prepared state of the `2^D` blocks is defined as the product of the block states.
-/

open Matrix Finset

namespace IQP

/-! ### The unnormalized `X`-basis amplitude -/

section XAmp

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The unnormalized `X`-basis amplitude `∑_f (-1)^{y·f} ψ(f)` of a state `ψ` at the outcome
`y`: the amplitude of `y` after a Hadamard on every qubit, times `2^{|κ|/2}`
(`IQP.hadamardLayer_mulVec_apply`; arXiv:2312.03982, Methods: `X`-basis measurement). -/
noncomputable def xAmp (ψ : (κ → F2) → ℂ) (y : κ → F2) : ℂ :=
  ∑ f, csgn (y ⬝ᵥ f) * ψ f

/-- The Hadamard layer followed by a computational-basis measurement is the `X`-basis
measurement: `(H^{⊗κ} ψ)(y) = 2^{-|κ|/2} xAmp ψ y` (arXiv:2312.03982, Methods). -/
theorem hadamardLayer_mulVec_apply (ψ : (κ → F2) → ℂ) (y : κ → F2) :
    (hadamardLayer κ *ᵥ ψ) y = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card κ * xAmp ψ y := by
  simp only [mulVec, dotProduct, hadamardLayer_apply, xAmp, Finset.mul_sum, mul_assoc]

/-- The IQP amplitude `⟨x| H U H |0⟩` is `2^{-|κ|}` times the `X`-basis amplitude of `U |+⟩`,
with `|+⟩` unnormalized (arXiv:2312.03982, Methods). -/
theorem amplitude_eq_xAmp (U : Matrix (κ → F2) (κ → F2) ℂ) (x : κ → F2) :
    (hadamardLayer κ * U * hadamardLayer κ) x 0 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card κ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card κ *
        xAmp (U *ᵥ fun _ => 1) x := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have h : ∀ f, (U * hadamardLayer κ) f 0 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card κ * (U *ᵥ fun _ => 1) f := by
    intro f
    simp only [Matrix.mul_apply, hadamardLayer_apply, mulVec, dotProduct, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, csgn_zero, mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [h, hadamardLayer_apply, xAmp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end XAmp

namespace Hypercube

open Cube832

/-- The vertices of the cube. -/
abbrev V3 := Fin 3 → ZMod 2

/-! ### One block: transversal readout -/

/-- The parity of a physical outcome `y` on the face `{x | xᵢ = 1}` that supports the logical
`X̄ᵢ`: the decoded logical outcome of transversal `X` readout (arXiv:2312.03982, Methods). -/
def faceParity (y : V3 → F2) : Fin 3 → F2 := fun i => ∑ x, y x * x i

/-- `y · linWord a = faceParity y · a`. -/
theorem dotProduct_linWord (y : V3 → F2) (a : Fin 3 → F2) :
    y ⬝ᵥ linWord a = faceParity y ⬝ᵥ a := by
  simp only [dotProduct, linWord, faceParity, Fin.sum_univ_three, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The two words of a coset of the `[[8, 3, 2]]` code are distinct. -/
theorem linWord_ne_one_add (a : Fin 3 → F2) : linWord a ≠ 1 + linWord a := by
  intro h
  have h0 := congrFun h 0
  simp only [Pi.add_apply, Pi.one_apply] at h0
  revert h0
  generalize linWord a 0 = u
  revert u
  decide

/-- The logical basis state as the sum of its two words. -/
theorem logicalBasis_eq_add (a : Fin 3 → F2) (f : V3 → F2) :
    logicalBasis a f =
      (if f = linWord a then 1 else 0) + (if f = 1 + linWord a then 1 else 0) := by
  rw [logicalBasis_apply]
  by_cases h1 : f = linWord a
  · subst h1
    simp
  · by_cases h2 : f = 1 + linWord a <;> simp [h1, h2]

/-- The `X`-basis amplitude of a logical basis state `|a⟩` of the `[[8, 3, 2]]` code is
`(1 + (-1)^{|y|}) (-1)^{faceParity(y) · a}` (arXiv:2312.03982, Methods: transversal `X`
readout). -/
theorem xAmp_logicalBasis (y : V3 → F2) (a : Fin 3 → F2) :
    xAmp (logicalBasis a) y = (1 + csgn (∑ x, y x)) * csgn (faceParity y ⬝ᵥ a) := by
  simp only [xAmp, logicalBasis_eq_add, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [dotProduct_add, csgn_add, dotProduct_one, dotProduct_linWord]
  ring

/-- **Transversal `X` readout of one `[[8, 3, 2]]` block** (arXiv:2312.03982, Methods): the
`X`-basis amplitude of an encoded state at the physical outcome `y` is `1 + (-1)^{|y|}` times the
logical `X`-basis amplitude at the face parities of `y`. -/
theorem xAmp_encoder_mulVec (ψ : (Fin 3 → F2) → ℂ) (y : V3 → F2) :
    xAmp (encoder *ᵥ ψ) y = (1 + csgn (∑ x, y x)) * xAmp ψ (faceParity y) := by
  simp only [xAmp, mulVec, dotProduct, encoder, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := xAmp_logicalBasis y a
  simp only [xAmp] at h
  calc ∑ f, csgn (y ⬝ᵥ f) * (logicalBasis a f * ψ a)
      = (∑ f, csgn (y ⬝ᵥ f) * logicalBasis a f) * ψ a := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h]; simp only [dotProduct]; ring

/-! ### One block: physical preparation -/

/-- The four qubits `0, e₀, e₁, e₂` of the cube prepared in `|+⟩`. -/
def infoSet : Finset V3 := {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}

/-- The unnormalized product state `|+⟩` on `infoSet` and `|0⟩` on the other four qubits. -/
noncomputable def plusZero : (V3 → F2) → ℂ :=
  fun h => if ∀ x, x ∉ infoSet → h x = 0 then 1 else 0

/-- The physical preparation circuit of one block: twelve `CNOT`s from the qubits of `infoSet`
onto the other four, then `Z` on `e₀` and `e₂` (arXiv:2312.03982, Methods, "[[8,3,2]] circuit
implementation"; see the **Correction** of the module docstring). -/
def prepGates : List (Gate V3) :=
  [.cnot ![1, 0, 0] ![1, 1, 0], .cnot ![0, 1, 0] ![1, 1, 0], .cnot ![0, 0, 0] ![1, 1, 0],
   .cnot ![1, 0, 0] ![1, 0, 1], .cnot ![0, 0, 1] ![1, 0, 1], .cnot ![0, 0, 0] ![1, 0, 1],
   .cnot ![0, 1, 0] ![0, 1, 1], .cnot ![0, 0, 1] ![0, 1, 1], .cnot ![0, 0, 0] ![0, 1, 1],
   .cnot ![1, 0, 0] ![1, 1, 1], .cnot ![0, 1, 0] ![1, 1, 1], .cnot ![0, 0, 1] ![1, 1, 1],
   .z ![1, 0, 0], .z ![0, 0, 1]]

/-- The bit strings supported on `infoSet`, parametrized by `c = h(0)` and `aᵢ = h(eᵢ) - h(0)`. -/
def infoWord (p : F2 × (Fin 3 → F2)) : V3 → F2 := fun x =>
  if x = ![0, 0, 0] then p.1 else if x = ![1, 0, 0] then p.1 + p.2 0
  else if x = ![0, 1, 0] then p.1 + p.2 1 else if x = ![0, 0, 1] then p.1 + p.2 2 else 0

private theorem eta3 {α : Type*} (a : Fin 3 → α) : a = ![a 0, a 1, a 2] := by
  ext i; fin_cases i <;> rfl

private theorem circuitMap_infoWord_aux : ∀ c a0 a1 a2 x0 x1 x2 : ZMod 2,
    circuitMap prepGates (infoWord (c, ![a0, a1, a2])) ![x0, x1, x2] =
      c + linWord ![a0, a1, a2] ![x0, x1, x2] := by decide

private theorem circuitPhase_infoWord_aux : ∀ c a0 a1 a2 : ZMod 2,
    circuitPhase prepGates (infoWord (c, ![a0, a1, a2])) = a0 + a2 := by decide

private theorem infoWord_values_aux : ∀ c a0 a1 a2 : ZMod 2,
    infoWord (c, ![a0, a1, a2]) ![0, 0, 0] = c ∧
    infoWord (c, ![a0, a1, a2]) ![1, 0, 0] = c + a0 ∧
    infoWord (c, ![a0, a1, a2]) ![0, 1, 0] = c + a1 ∧
    infoWord (c, ![a0, a1, a2]) ![0, 0, 1] = c + a2 := by decide

/-- The prepared words: the `CNOT`s send `infoWord (c, a)` to `c + linWord a`. -/
theorem circuitMap_infoWord (p : F2 × (Fin 3 → F2)) :
    circuitMap prepGates (infoWord p) = fun x => p.1 + linWord p.2 x := by
  obtain ⟨c, a⟩ := p
  funext x
  rw [eta3 a, eta3 x]
  exact circuitMap_infoWord_aux _ _ _ _ _ _ _

/-- The sign of the prepared words: the two `Z`s contribute `(-1)^{a₀ + a₂}`. -/
theorem circuitPhase_infoWord (p : F2 × (Fin 3 → F2)) :
    circuitPhase prepGates (infoWord p) = p.2 0 + p.2 2 := by
  obtain ⟨c, a⟩ := p
  rw [eta3 a]
  exact circuitPhase_infoWord_aux _ _ _ _

/-- `infoWord` is injective. -/
theorem infoWord_injective : Function.Injective infoWord := by
  rintro ⟨c, a⟩ ⟨c', a'⟩ h
  obtain ⟨h0, h1, h2, h3⟩ := infoWord_values_aux c (a 0) (a 1) (a 2)
  obtain ⟨h0', h1', h2', h3'⟩ := infoWord_values_aux c' (a' 0) (a' 1) (a' 2)
  rw [← eta3 a] at h0 h1 h2 h3
  rw [← eta3 a'] at h0' h1' h2' h3'
  have hc : c = c' := by rw [← h0, ← h0', h]
  subst hc
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  · simpa [h1, h1'] using congrFun h ![1, 0, 0]
  · simpa [h2, h2'] using congrFun h ![0, 1, 0]
  · simpa [h3, h3'] using congrFun h ![0, 0, 1]

/-- `infoWord` takes the value `0` off `infoSet`. -/
theorem infoWord_of_notMem (p : F2 × (Fin 3 → F2)) {x : V3} (hx : x ∉ infoSet) :
    infoWord p x = 0 := by
  simp only [infoSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  simp [infoWord, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

private theorem add_add_self (u v : ZMod 2) : u + (v + u) = v := by
  revert u v; decide

/-- A bit string supported on `infoSet` is an `infoWord`. -/
theorem eq_infoWord {h : V3 → F2} (hh : ∀ x, x ∉ infoSet → h x = 0) :
    h = infoWord (h ![0, 0, 0], fun i => h (Pi.single i 1) + h ![0, 0, 0]) := by
  funext x
  by_cases hx : x ∈ infoSet
  · have e0 : (Pi.single 0 1 : V3) = ![1, 0, 0] := by decide
    have e1 : (Pi.single 1 1 : V3) = ![0, 1, 0] := by decide
    have e2 : (Pi.single 2 1 : V3) = ![0, 0, 1] := by decide
    obtain ⟨h0, h1, h2, h3⟩ := infoWord_values_aux (h ![0, 0, 0])
      (h ![1, 0, 0] + h ![0, 0, 0]) (h ![0, 1, 0] + h ![0, 0, 0]) (h ![0, 0, 1] + h ![0, 0, 0])
    have ha : (fun i : Fin 3 => h (Pi.single i 1) + h ![0, 0, 0]) =
        ![h ![1, 0, 0] + h ![0, 0, 0], h ![0, 1, 0] + h ![0, 0, 0],
          h ![0, 0, 1] + h ![0, 0, 0]] := by
      funext i; fin_cases i <;> simp [e0, e1, e2]
    rw [ha]
    simp only [infoSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [h0]
    · rw [h1, add_add_self]
    · rw [h2, add_add_self]
    · rw [h3, add_add_self]
  · rw [hh x hx, infoWord_of_notMem _ hx]

/-- The logical state `|-, +, -⟩` of one block, unnormalized: `(-1)^{a₀ + a₂}`. -/
noncomputable def minusPlusMinus : (Fin 3 → F2) → ℂ := fun a => csgn (a 0 + a 2)

private theorem sum_zmod_two {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) :
    ∑ c, g c = g 0 + g 1 := by
  refine Fintype.sum_eq_add 0 1 (by decide) fun x hx => ?_
  exact absurd hx (by revert x; decide)

/-- **Physical preparation of `|-_L, +_L, -_L⟩`** (arXiv:2312.03982, Methods, "[[8,3,2]] circuit
implementation"): the circuit `prepGates` of physical `CNOT` and `Z` gates applied to `|+⟩` on
`infoSet` and `|0⟩` on the other qubits is the encoded state `|-, +, -⟩_L`. -/
theorem circuitMatrix_prepGates_mulVec_plusZero :
    circuitMatrix prepGates *ᵥ plusZero = encoder *ᵥ minusPlusMinus := by
  funext f
  rw [circuitMatrix_eq]
  simp only [mulVec, dotProduct, phasedMap, of_apply]
  rw [← Fintype.sum_of_injective infoWord infoWord_injective
    (fun p => (if f = circuitMap prepGates (infoWord p)
      then csgn (circuitPhase prepGates (infoWord p)) else 0) * plusZero (infoWord p))]
  · have hp : ∀ p, plusZero (infoWord p) = 1 := fun p => by
      have hz : ∀ x, x ∉ infoSet → infoWord p x = 0 := fun x hx => infoWord_of_notMem p hx
      simp only [plusZero]
      exact ite_eq_left_iff.2 fun h => absurd hz h
    simp only [hp, mul_one, circuitMap_infoWord, circuitPhase_infoWord]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_zmod_two]
    have e0 : (fun x => (0 : F2) + linWord a x) = linWord a := funext fun _ => zero_add _
    have e1 : (fun x => (1 : F2) + linWord a x) = 1 + linWord a := rfl
    simp only [e0, e1, encoder, of_apply, logicalBasis_eq_add, add_mul, ite_mul, one_mul,
      zero_mul, minusPlusMinus]
  · intro h hh
    have : plusZero h = 0 := by
      by_contra hne
      have hs : ∀ x, x ∉ infoSet → h x = 0 := by
        by_contra hc; exact hne (by simp [plusZero, hc])
      exact hh ⟨_, (eq_infoWord hs).symm⟩
    simp [this]
  · intro _; rfl

/-! ### The hypercube register -/

variable {D : ℕ}

/-- The decoded logical outcome of transversal `X` readout of the hypercube register: the face
parities of every block (arXiv:2312.03982, Methods). -/
def faceParityH (y : (Fin D → F2) × V3 → F2) : (Fin D → F2) × Fin 3 → F2 :=
  fun p => faceParity (fun x => y (p.1, x)) p.2

/-- A sum over bit strings on `V × X` of a product over `V` is the product of the block sums. -/
theorem sum_prod_curry {Vt X : Type*} [Fintype Vt] [DecidableEq Vt] [Fintype X]
    [DecidableEq X] (G : Vt → (X → F2) → ℂ) :
    ∑ f : Vt × X → F2, ∏ v, G v (fun x => f (v, x)) = ∏ v, ∑ g, G v g := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry Vt X F2) _ _ fun _ => rfl

/-- The sign of a dot product on `V × X` is the product of the block signs. -/
theorem csgn_dotProduct_prod {Vt X : Type*} [Fintype Vt] [Fintype X] (y f : Vt × X → F2) :
    csgn (y ⬝ᵥ f) = ∏ v, csgn ((fun x => y (v, x)) ⬝ᵥ fun x => f (v, x)) := by
  rw [← csgn_sum]
  simp only [dotProduct, Fintype.sum_prod_type]

/-- **Transversal `X` readout of the hypercube register** (arXiv:2312.03982, Methods: logical
`X`-basis measurement by physical `X`-basis measurement): the `X`-basis amplitude of an encoded
state `enc |ψ⟩` at the physical outcome `y` is `∏_v (1 + (-1)^{|y_v|})` times the logical
`X`-basis amplitude of `ψ` at the face parities `faceParityH y`. -/
theorem xAmp_enc_mulVec (ψ : ((Fin D → F2) × Fin 3 → F2) → ℂ)
    (y : (Fin D → F2) × V3 → F2) :
    xAmp (enc *ᵥ ψ) y =
      (∏ v, (1 + csgn (∑ x, y (v, x)))) * xAmp ψ (faceParityH y) := by
  simp only [xAmp, mulVec, dotProduct, enc, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hblock : ∑ f, csgn (y ⬝ᵥ f) * encState a f =
      ∏ v, ((1 + csgn (∑ x, y (v, x))) *
        csgn (faceParity (fun x => y (v, x)) ⬝ᵥ fun i => a (v, i))) := by
    simp only [encState, csgn_dotProduct_prod, ← Finset.prod_mul_distrib]
    rw [sum_prod_curry (fun v g => csgn ((fun x => y (v, x)) ⬝ᵥ g) *
      logicalBasis (fun i => a (v, i)) g)]
    refine Finset.prod_congr rfl fun v _ => ?_
    exact xAmp_logicalBasis _ _
  have hsign : ∏ v, csgn (faceParity (fun x => y (v, x)) ⬝ᵥ fun i => a (v, i)) =
      csgn (faceParityH y ⬝ᵥ a) := by
    rw [csgn_dotProduct_prod]
    rfl
  calc ∑ f, csgn (y ⬝ᵥ f) * (encState a f * ψ a)
      = (∑ f, csgn (y ⬝ᵥ f) * encState a f) * ψ a := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [hblock, Finset.prod_mul_distrib, hsign]
        simp only [dotProduct]
        ring

/-- The block factor of transversal readout is `2^{2^D}` when every block has even parity and
`0` otherwise (arXiv:2312.03982, Methods: error detection by the `[[8, 3, 2]]` blocks). -/
theorem prod_one_add_csgn (y : (Fin D → F2) × V3 → F2) :
    ∏ v, (1 + csgn (∑ x, y (v, x))) =
      if ∀ v, ∑ x, y (v, x) = 0 then 2 ^ (2 ^ D) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card, Finset.prod_const]
    norm_num
  · obtain ⟨v, hv⟩ := not_forall.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [F2.eq_one_of_ne_zero hv, csgn, sgn_apply]
    norm_num

/-- The prepared state of the `2^D` blocks: the product of the block states
`circuitMatrix prepGates *ᵥ plusZero` (arXiv:2312.03982, Methods: every block is initialized in
`|-_L, +_L, -_L⟩`). -/
noncomputable def physPrep : ((Fin D → F2) × V3 → F2) → ℂ :=
  fun f => ∏ v, (circuitMatrix prepGates *ᵥ plusZero) fun x => f (v, x)

/-- The logical state `|-, +, -⟩` on every block, unnormalized. -/
noncomputable def logPrep : ((Fin D → F2) × Fin 3 → F2) → ℂ :=
  fun a => ∏ v, minusPlusMinus fun i => a (v, i)

/-- **The physically prepared register is the encoded `|-, +, -⟩` on every block**
(arXiv:2312.03982, Methods). -/
theorem physPrep_eq_enc_mulVec : (physPrep : ((Fin D → F2) × V3 → F2) → ℂ) = enc *ᵥ logPrep := by
  funext f
  simp only [physPrep, circuitMatrix_prepGates_mulVec_plusZero]
  simp only [mulVec, dotProduct, enc, of_apply, encState, logPrep, ← Finset.prod_mul_distrib,
    encoder]
  exact (sum_prod_curry (fun v b => logicalBasis b (fun x => f (v, x)) * minusPlusMinus b)).symm

/-- The logical `Z`s on the logical qubits `0` and `2` of every block. -/
noncomputable def zGates : List (Gate ((Fin D → F2) × Fin 3)) :=
  (Finset.univ : Finset (Fin D → F2)).toList.flatMap fun v => [.z (v, 0), .z (v, 2)]

/-- The logical `|-, +, -⟩` on every block is the logical `Z`s `zGates` applied to the
unnormalized `|+⟩_L` (arXiv:2312.03982, Methods). -/
theorem logPrep_eq : (logPrep : ((Fin D → F2) × Fin 3 → F2) → ℂ) =
    circuitMatrix zGates *ᵥ fun _ => 1 := by
  have hdiag : ∀ g ∈ (zGates : List (Gate ((Fin D → F2) × Fin 3))), g.IsDiag := by
    intro g hg
    simp only [zGates, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain ⟨_, _, rfl | rfl⟩ := hg <;> simp [Gate.IsDiag]
  obtain ⟨hmap, hphase⟩ := circuitMap_of_isDiag hdiag
  funext a
  rw [circuitMatrix_eq, hmap, hphase]
  simp only [mulVec, dotProduct, phasedMap, of_apply, id, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have hsum : ∀ l : List (Fin D → F2),
      ((l.flatMap fun v => [Gate.z (v, 0), Gate.z (v, 2)]).map Gate.phase).sum a =
        (l.map fun v => a (v, 0) + a (v, 2)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, Pi.add_apply, ih,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Gate.phase,
        List.prod_cons, List.prod_nil, mul_one]
  rw [logPrep, zGates, hsum, Finset.sum_map_toList, csgn_sum]
  rfl

/-- **Physical preparation, circuit and readout** (arXiv:2312.03982, Methods): with every block
prepared by `prepGates`, the physical hypercube circuit `physCircuit Ls`, and transversal
`X`-basis readout with outcome `y`, the `X`-basis amplitude is the block factor times the logical
amplitude `⟨faceParityH y| H U H |0⟩` of the IQP circuit `U` that applies the logical `Z`s
`zGates` and then the logical hypercube circuit `logCircuit Ls`. -/
theorem physical_amplitude_eq (Ls : List (Layer D)) (y : (Fin D → F2) × V3 → F2) :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (2 ^ D * 3) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (2 ^ D * 3) *
        xAmp (physCircuit Ls *ᵥ physPrep) y =
      (∏ v, (1 + csgn (∑ x, y (v, x)))) *
        (hadamardLayer _ * circuitMatrix (zGates ++ logCircuit Ls) * hadamardLayer _ :
          Matrix ((Fin D → F2) × Fin 3 → F2) ((Fin D → F2) × Fin 3 → F2) ℂ)
          (faceParityH y) 0 := by
  rw [physPrep_eq_enc_mulVec, mulVec_mulVec, physCircuit_mul_enc, ← mulVec_mulVec,
    xAmp_enc_mulVec, amplitude_eq_xAmp, logPrep_eq, mulVec_mulVec, ← circuitMatrix_append]
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

end Hypercube

end IQP

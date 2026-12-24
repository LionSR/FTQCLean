/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.IQPXEB
import FTQCLean.Clifford.Hierarchy

/-!
# The IQP path sum is the matrix element of the gate sequence

Bluvstein et al., arXiv:2312.03982, Methods, *Classically hard circuits with [[8,3,2]] codes*:
"IQP circuits are defined as initializing `|+⟩^{⊗n}` on `n` qubits, applying a diagonal
entangling unitary such as those composed by `{CCZ, CZ, Z}`, and then measuring in the
`X`-basis"; the transversal gate set "contains diagonal gates `{CCZ, CZ, Z}` that apply `-1`
signs to the bitstrings, but is made non-diagonal by the application of CNOTs, which permute
bitstrings".

`FT/IQPXEB.lean` defines the output amplitude of an IQP circuit as its path sum
`IQP.ampOf f x = 2^{-n} ∑_z (-1)^{f(z) + x·z}`. Here the path sum is derived from the matrices
of the gates. A circuit is a list of gates (`Z`, `CZ`, `CCZ`, `CNOT`) on a register
`ι`, applied in list order, with matrix `IQP.circuitMatrix` the product of the library's gate
matrices `Pauli.toMatrix (Pauli.Z i)`, `Clifford.cz`, `Clifford.ccz`, `Clifford.cnot`.

## Main statements

* `IQP.circuitMatrix_eq`: every such circuit is a phased bit-string map,
  `|s⟩ ↦ (-1)^{φ(s)} |L s⟩`, with `L = IQP.circuitMap l` and `φ = IQP.circuitPhase l`.
* `IQP.circuitMap_add`, `IQP.circuitMap_bijective`: `L` is additive, and bijective when every
  `CNOT` has distinct control and target.
* `IQP.hadamardLayer_eq_prod`: the layer `H^{⊗ι}` (a Kronecker power of `Qubit.hadamard`) is the
  product of the library gates `Clifford.hadamard j`; `IQP.hadamardLayer_apply` gives its
  entries `2^{-|ι|/2} (-1)^{x·z}`.
* `IQP.amplitude_eq`: `⟨x| H^{⊗ι} U H^{⊗ι} |0⟩ = 2^{-|ι|} ∑_z (-1)^{φ(z) + x·L z}` for every
  gate list.
* `IQP.amplitude_eq_ampOf`: on `n` qubits, with well-formed `CNOT`s, the matrix element is the
  path sum `IQP.ampOf (φ ∘ L⁻¹) x` of the effective IQP circuit; for a circuit of diagonal
  gates it is `IQP.ampOf φ x` (`IQP.amplitude_eq_ampOf_of_isDiag`).
* `IQP.exists_cubicPhase_of_isDiag`, `IQP.circuitPhase_cubicGates`: the phases of circuits of
  `{CCZ, CZ, Z}` gates are exactly the cubic polynomials `IQP.cubicPhase c a b`.
-/

open Matrix Finset

namespace IQP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Complex signs and phased bit-string maps -/

/-- The sign `(-1)^u` of a bit as a complex number (arXiv:2312.03982, Methods: the diagonal
gates "apply `-1` signs to the bitstrings"). -/
noncomputable def csgn (u : F2) : ℂ := ((sgn u : ℝ) : ℂ)

/-- The complex sign is a character: `(-1)^{u+v} = (-1)^u (-1)^v`. -/
theorem csgn_add (u v : F2) : csgn (u + v) = csgn u * csgn v := by
  simp [csgn, AddChar.map_add_eq_mul]

/-- `(-1)^0 = 1`. -/
@[simp] theorem csgn_zero : csgn 0 = 1 := by simp [csgn]

/-- The complex sign is the power `(-1)^{u.val}` used by the library's gate matrices. -/
theorem csgn_eq_neg_one_pow (u : F2) : csgn u = (-1 : ℂ) ^ u.val := by
  rcases F2.eq_zero_or_eq_one u with rfl | rfl
  · simp
  · simp [csgn, sgn_apply, show (1 : F2).val = 1 from rfl]

/-- The value of a product of bits is the product of the values. -/
private theorem val_mul (u v : F2) : (u * v).val = u.val * v.val := by
  revert u v; decide

/-- The matrix `|s⟩ ↦ (-1)^{φ(s)} |f s⟩` of a bit-string map `f` with a sign `φ`
(arXiv:2312.03982, Methods: CNOTs "permute bitstrings", the diagonal gates apply signs). -/
noncomputable def phasedMap (f : (ι → F2) → (ι → F2)) (φ : (ι → F2) → F2) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  of fun s' s => if s' = f s then csgn (φ s) else 0

/-- Phased bit-string maps compose: `(f, φ) ∘ (g, ψ) = (f ∘ g, ψ + φ ∘ g)`. -/
theorem phasedMap_mul (f g : (ι → F2) → (ι → F2)) (φ ψ : (ι → F2) → F2) :
    phasedMap f φ * phasedMap g ψ = phasedMap (f ∘ g) fun s => ψ s + φ (g s) := by
  ext s' s
  rw [Matrix.mul_apply, Finset.sum_eq_single (g s)]
  · simp only [phasedMap, of_apply, Function.comp_apply, ite_true, csgn_add]
    split_ifs <;> simp [mul_comm]
  · intro u _ hu
    simp [phasedMap, hu]
  · simp

omit [DecidableEq ι] in
/-- The identity map with no sign is the identity matrix. -/
theorem phasedMap_id_zero : phasedMap (id : (ι → F2) → (ι → F2)) 0 = 1 := by
  ext s' s
  simp [phasedMap, Matrix.one_apply]

/-! ### Gates and circuits -/

/-- The gates of the IQP circuits of arXiv:2312.03982, Methods: `.inl S` is the `Z` gate controlled
by the qubits of the list `S`, with sign `(-1)^{∏_{i ∈ S} s_i}`, so that lists of one, two and
three qubits give `Z`, `CZ` and `CCZ`; `.inr (c, t)` is the `CNOT` with control `c` and target
`t`. -/
abbrev Gate (ι : Type*) := List ι ⊕ ι × ι

namespace Gate

/-- The Pauli `Z` on qubit `i`. -/
abbrev z (i : ι) : Gate ι := .inl [i]

/-- The controlled-`Z` on qubits `i`, `j`. -/
abbrev cz (i j : ι) : Gate ι := .inl [i, j]

/-- The controlled-controlled-`Z` on qubits `i`, `j`, `k`. -/
abbrev ccz (i j k : ι) : Gate ι := .inl [i, j, k]

/-- The controlled-NOT with control `c` and target `t`. -/
abbrev cnot (c t : ι) : Gate ι := .inr (c, t)

/-- The matrix of a gate (arXiv:2312.03982, Methods); on `Z`, `CZ`, `CCZ` and `CNOT` it is the
library's matrix (`toMatrix_z`, `toMatrix_cz`, `toMatrix_ccz`, `toMatrix_cnot`). -/
noncomputable def toMatrix : Gate ι → Matrix (ι → F2) (ι → F2) ℂ
  | .inl S => diagonal fun s => csgn (S.map s).prod
  | .inr p => Clifford.cnot p.1 p.2

/-- The matrix of `z i` is the Pauli matrix `Z_i`. -/
theorem toMatrix_z (i : ι) : (z i).toMatrix = Pauli.toMatrix (Pauli.Z i) := by
  ext t s
  rw [toMatrix, Pauli.toMatrix_Z_apply, diagonal_apply]
  split_ifs with h <;> simp [h, csgn_eq_neg_one_pow]

/-- The matrix of `cz i j` is `Clifford.cz i j`. -/
theorem toMatrix_cz (i j : ι) : (cz i j).toMatrix = Clifford.cz i j := by
  simp [toMatrix, Clifford.cz, csgn_eq_neg_one_pow, val_mul]

/-- The matrix of `ccz i j k` is `Clifford.ccz i j k`. -/
theorem toMatrix_ccz (i j k : ι) : (ccz i j k).toMatrix = Clifford.ccz i j k := by
  simp [toMatrix, Clifford.ccz, csgn_eq_neg_one_pow, val_mul, mul_assoc]

/-- The matrix of `cnot c t` is `Clifford.cnot c t`. -/
theorem toMatrix_cnot (c t : ι) : (cnot c t).toMatrix = Clifford.cnot c t := rfl

/-- The action of a gate on bit strings: the identity for the diagonal gates, and
`s ↦ s + s_c e_t` for `CNOT` (arXiv:2312.03982, Methods: CNOTs "permute bitstrings"). -/
def bitMap : Gate ι → (ι → F2) → (ι → F2)
  | .inl _ => id
  | .inr p => fun s => Function.update s p.2 (s p.2 + s p.1)

/-- The sign exponent of a gate: `z_i`, `z_i z_j`, `z_i z_j z_k` for `Z`, `CZ`, `CCZ`, and `0`
for `CNOT` (arXiv:2312.03982, Methods). -/
def phase : Gate ι → (ι → F2) → F2
  | .inl S => fun s => (S.map s).prod
  | .inr _ => 0

/-- The gate is one of the diagonal gates `Z`, `CZ`, `CCZ`. -/
def IsDiag : Gate ι → Prop
  | .inl S => S ≠ [] ∧ S.length ≤ 3
  | .inr _ => False

/-- A gate is well formed when every `CNOT` has distinct control and target. -/
def WF : Gate ι → Prop
  | .inl _ => True
  | .inr p => p.1 ≠ p.2

/-- Every gate is a phased bit-string map. -/
theorem toMatrix_eq (g : Gate ι) : g.toMatrix = phasedMap g.bitMap g.phase := by
  rcases g with S | ⟨c, t⟩
  · ext t s
    rw [toMatrix, diagonal_apply]
    simp only [phasedMap, bitMap, phase, of_apply, id_eq]
    by_cases h : t = s
    · subst h; simp
    · simp [h]
  · ext t' s
    simp [toMatrix, Clifford.cnot, phasedMap, bitMap, phase]

omit [Fintype ι] in
/-- A diagonal gate does not move bit strings. -/
theorem bitMap_of_isDiag {g : Gate ι} (h : g.IsDiag) : g.bitMap = id := by
  rcases g with S | p
  · rfl
  · exact absurd h id

omit [Fintype ι] in
/-- The bit-string map of a gate is additive. -/
theorem bitMap_add (g : Gate ι) (u v : ι → F2) :
    g.bitMap (u + v) = g.bitMap u + g.bitMap v := by
  rcases g with S | ⟨c, t⟩
  · rfl
  · funext i
    by_cases hi : i = t
    · subst hi; simp [bitMap]; ring
    · simp [bitMap, Function.update_of_ne hi]

omit [Fintype ι] in
/-- A `CNOT` with distinct control and target is an involution on bit strings. -/
theorem bitMap_involutive {g : Gate ι} (h : g.WF) : Function.Involutive g.bitMap := by
  rcases g with S | ⟨c, t⟩
  · intro s; rfl
  · intro s
    funext i
    by_cases hi : i = t
    · subst hi
      have hc : c ≠ i := h
      simp [bitMap, Function.update_of_ne hc, add_assoc, CharTwo.add_self_eq_zero]
    · simp [bitMap, Function.update_of_ne hi]

end Gate

/-- The matrix of a circuit, the gates applied in list order: `circuitMatrix [g₁, …, g_m] =
g_m ⋯ g₁` (arXiv:2312.03982, Methods). -/
noncomputable def circuitMatrix : List (Gate ι) → Matrix (ι → F2) (ι → F2) ℂ
  | [] => 1
  | g :: l => circuitMatrix l * g.toMatrix

/-- The bit-string map `L` of a circuit. -/
def circuitMap : List (Gate ι) → (ι → F2) → (ι → F2)
  | [] => id
  | g :: l => circuitMap l ∘ g.bitMap

/-- The sign exponent `φ` of a circuit: the phases of the gates evaluated on the bit string
that reaches them. -/
def circuitPhase : List (Gate ι) → (ι → F2) → F2
  | [] => 0
  | g :: l => fun s => g.phase s + circuitPhase l (g.bitMap s)

/-- **A circuit of `{Z, CZ, CCZ, CNOT}` is a phased permutation of bit strings**
(arXiv:2312.03982, Methods): `circuitMatrix l |s⟩ = (-1)^{φ(s)} |L s⟩`. -/
theorem circuitMatrix_eq (l : List (Gate ι)) :
    circuitMatrix l = phasedMap (circuitMap l) (circuitPhase l) := by
  induction l with
  | nil => exact phasedMap_id_zero.symm
  | cons g l ih =>
    rw [circuitMatrix, ih, Gate.toMatrix_eq, phasedMap_mul]
    rfl

omit [Fintype ι] in
/-- The bit-string map of a circuit is additive (linear over `F₂`). -/
theorem circuitMap_add (l : List (Gate ι)) (u v : ι → F2) :
    circuitMap l (u + v) = circuitMap l u + circuitMap l v := by
  induction l generalizing u v with
  | nil => rfl
  | cons g l ih => simp only [circuitMap, Function.comp_apply, Gate.bitMap_add, ih]

omit [Fintype ι] in
/-- With well-formed `CNOT`s the bit-string map of a circuit is a bijection. -/
theorem circuitMap_bijective {l : List (Gate ι)} (hl : ∀ g ∈ l, g.WF) :
    Function.Bijective (circuitMap l) := by
  induction l with
  | nil => exact Function.bijective_id
  | cons g l ih =>
    exact (ih fun h hh => hl h (List.mem_cons_of_mem g hh)).comp
      (Gate.bitMap_involutive (hl g List.mem_cons_self)).bijective

omit [Fintype ι] in
/-- For a circuit of diagonal gates the bit-string map is the identity and the sign exponent is
the sum of the gate phases. -/
theorem circuitMap_of_isDiag {l : List (Gate ι)} (hl : ∀ g ∈ l, g.IsDiag) :
    circuitMap l = id ∧ circuitPhase l = (l.map Gate.phase).sum := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons g l ih =>
    obtain ⟨h1, h2⟩ := ih fun h hh => hl h (List.mem_cons_of_mem g hh)
    have hg := Gate.bitMap_of_isDiag (hl g List.mem_cons_self)
    refine ⟨by simp [circuitMap, h1, hg], ?_⟩
    funext s
    simp [circuitPhase, hg, h2]

/-! ### The Hadamard layer -/

/-- The layer `H^{⊗ι}` of Hadamard gates on every qubit, the Kronecker power of
`Qubit.hadamard` (arXiv:2312.03982, Methods: `|+⟩^{⊗n}` preparation and `X`-basis
measurement). -/
noncomputable def hadamardLayer (ι : Type*) [Fintype ι] : Matrix (ι → F2) (ι → F2) ℂ :=
  piKron fun _ : ι => Qubit.hadamard

/-- Hadamard gates on the distinct qubits of a list multiply to a Kronecker product. -/
private theorem prod_hadamard_list (l : List ι) (hl : l.Nodup) :
    (l.map Clifford.hadamard).prod =
      piKron fun i : ι => if i ∈ l then Qubit.hadamard else 1 := by
  induction l with
  | nil => simp [piKron_one]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2, Clifford.hadamard, Qubit.onSite,
      piKron_mul]
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij; simp [hl.1]
    · simp [hij]

/-- The Hadamard layer is the product of the library's Hadamard gates `Clifford.hadamard j`
over all qubits. -/
theorem hadamardLayer_eq_prod :
    hadamardLayer ι =
      ((Finset.univ : Finset ι).toList.map Clifford.hadamard).prod := by
  rw [prod_hadamard_list _ (Finset.nodup_toList _)]
  simp [hadamardLayer]

omit [DecidableEq ι] in
/-- The entries of the Hadamard layer: `⟨x| H^{⊗ι} |z⟩ = 2^{-|ι|/2} (-1)^{x·z}`. -/
theorem hadamardLayer_apply (x z : ι → F2) :
    hadamardLayer ι x z =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * csgn (x ⬝ᵥ z) := by
  rw [hadamardLayer, piKron_apply, csgn, dotProduct, sgn_sum, Complex.ofReal_prod,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Qubit.hadamard, Matrix.smul_apply, of_apply, smul_eq_mul, ← csgn, csgn_eq_neg_one_pow,
    val_mul]

/-! ### The matrix element -/

/-- **The output amplitude of a `{Z, CZ, CCZ, CNOT}` circuit between Hadamard layers**
(arXiv:2312.03982, Methods): `⟨x| H^{⊗ι} U H^{⊗ι} |0⟩ = 2^{-|ι|} ∑_z (-1)^{φ(z) + x·L z}`, with
`U = circuitMatrix l`, `L = circuitMap l`, `φ = circuitPhase l`. -/
theorem amplitude_eq (l : List (Gate ι)) (x : ι → F2) :
    (hadamardLayer ι * circuitMatrix l * hadamardLayer ι) x 0 =
      ((((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ z : ι → F2, sgn (circuitPhase l z + x ⬝ᵥ circuitMap l z) : ℝ) : ℂ) := by
  set c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι
  have hin : ∀ j : ι → F2, (hadamardLayer ι * circuitMatrix l) x j =
      c * csgn (x ⬝ᵥ circuitMap l j) * csgn (circuitPhase l j) := by
    intro j
    rw [Matrix.mul_apply, Finset.sum_eq_single (circuitMap l j)]
    · rw [circuitMatrix_eq, hadamardLayer_apply]
      simp [phasedMap, c]
    · intro u _ hu
      rw [circuitMatrix_eq]
      simp [phasedMap, hu]
    · simp
  have hcc : c * c = (((2 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) := by
    rw [← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    push_cast
    rw [inv_pow]
  rw [Matrix.mul_apply]
  simp_rw [hin, hadamardLayer_apply, dotProduct_zero, csgn_zero, mul_one]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, ← hcc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [AddChar.map_add_eq_mul, Complex.ofReal_mul]
  simp only [csgn]
  ring

/-- **The matrix element of the gate sequence is the IQP path sum** (arXiv:2312.03982, Methods:
the circuits "are equivalent to an effective IQP circuit"). On `n` qubits, with every `CNOT`
having distinct control and target, `⟨x| H^{⊗n} U H^{⊗n} |0⟩ = IQP.ampOf (φ ∘ L⁻¹) x`, the
amplitude of the IQP circuit with phase `φ ∘ L⁻¹`. -/
theorem amplitude_eq_ampOf {n : ℕ} {l : List (Gate (Fin n))} (hl : ∀ g ∈ l, g.WF)
    (x : Fin n → F2) :
    (hadamardLayer (Fin n) * circuitMatrix l * hadamardLayer (Fin n)) x 0 =
      (ampOf (fun w => circuitPhase l ((Equiv.ofBijective _ (circuitMap_bijective hl)).symm w))
        x : ℂ) := by
  rw [amplitude_eq, ampOf, Fintype.card_fin]
  congr 2
  exact Fintype.sum_equiv (Equiv.ofBijective _ (circuitMap_bijective hl)) _ _ fun z => by
    simp

/-- For a circuit of diagonal gates `{Z, CZ, CCZ}` the matrix element
`⟨x| H^{⊗n} U H^{⊗n} |0⟩` is the IQP amplitude `IQP.ampOf φ x` of its sign exponent
(arXiv:2312.03982, Methods, definition of IQP circuits). -/
theorem amplitude_eq_ampOf_of_isDiag {n : ℕ} {l : List (Gate (Fin n))}
    (hl : ∀ g ∈ l, g.IsDiag) (x : Fin n → F2) :
    (hadamardLayer (Fin n) * circuitMatrix l * hadamardLayer (Fin n)) x 0 =
      (ampOf (circuitPhase l) x : ℂ) := by
  rw [amplitude_eq, ampOf, Fintype.card_fin, (circuitMap_of_isDiag hl).1]
  rfl

/-! ### Diagonal circuits are the cubic phases -/

section Cubic

variable {n : ℕ}

/-- `IQP.cubicPhase` is additive in its coefficients. -/
theorem cubicPhase_add (c c' : Fin n × Fin n × Fin n → F2) (a a' : Fin n → F2)
    (b b' : Fin n × Fin n → F2) (z : Fin n → F2) :
    cubicPhase (c + c') (a + a') (b + b') z = cubicPhase c a b z + cubicPhase c' a' b' z := by
  simp only [cubicPhase, phase, add_dotProduct]
  ring

/-- The cubic polynomial with zero coefficients vanishes. -/
theorem cubicPhase_zero : cubicPhase (0 : Fin n × Fin n × Fin n → F2) 0 0 = 0 := by
  funext z
  simp [cubicPhase, phase]

/-- The phase of each diagonal gate is a cubic polynomial. -/
theorem Gate.exists_cubicPhase {g : Gate (Fin n)} (hg : g.IsDiag) :
    ∃ c a b, g.phase = cubicPhase c a b := by
  rcases g with S | p
  · rcases S with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨l, S⟩⟩⟩⟩
    · exact absurd rfl hg.1
    · exact ⟨0, Pi.single i 1, 0, by funext s; simp [Gate.phase, cubicPhase, IQP.phase]⟩
    · exact ⟨0, 0, Pi.single (i, j) 1, by
        funext s; simp [Gate.phase, cubicPhase, IQP.phase, quad]⟩
    · exact ⟨Pi.single (i, j, k) 1, 0, 0, by
        funext s; simp [Gate.phase, cubicPhase, IQP.phase, mul_assoc]⟩
    · exact absurd hg.2 (by simp)
  · exact absurd hg id

/-- **The sign exponent of a circuit of `{CCZ, CZ, Z}` gates is a cubic polynomial**
(arXiv:2312.03982, Methods: "randomly applied `{CCZ, CZ, Z}` gates (random degree-3
polynomials)"). -/
theorem exists_cubicPhase_of_isDiag {l : List (Gate (Fin n))} (hl : ∀ g ∈ l, g.IsDiag) :
    ∃ c a b, circuitPhase l = cubicPhase c a b := by
  rw [(circuitMap_of_isDiag hl).2]
  induction l with
  | nil => exact ⟨0, 0, 0, cubicPhase_zero.symm⟩
  | cons g l ih =>
    obtain ⟨c, a, b, h⟩ := ih fun h hh => hl h (List.mem_cons_of_mem g hh)
    obtain ⟨c', a', b', h'⟩ := Gate.exists_cubicPhase (hl g List.mem_cons_self)
    refine ⟨c' + c, a' + a, b' + b, ?_⟩
    funext s
    rw [List.map_cons, List.sum_cons, Pi.add_apply, h, h', cubicPhase_add]

/-- The circuit of `{CCZ, CZ, Z}` gates realizing the cubic polynomial
`∑ c_{klm} z_k z_l z_m + ∑ b_{kl} z_k z_l + ∑ a_k z_k`: one `CCZ` for every `c_{klm} = 1`, one
`CZ` for every `b_{kl} = 1`, one `Z` for every `a_k = 1` (arXiv:2312.03982, Methods: the gate
set "can realize arbitrary IQP circuits composed of `{CCZ, CZ, Z}` gates"). -/
noncomputable def cubicGates (c : Fin n × Fin n × Fin n → F2) (a : Fin n → F2)
    (b : Fin n × Fin n → F2) :
    List (Gate (Fin n)) :=
  (univ.filter (c · = 1)).toList.map (fun p => Gate.ccz p.1 p.2.1 p.2.2) ++
    (univ.filter (b · = 1)).toList.map (fun p => Gate.cz p.1 p.2) ++
    (univ.filter (a · = 1)).toList.map Gate.z

/-- The circuit `IQP.cubicGates c a b` consists of diagonal gates. -/
theorem isDiag_cubicGates (c : Fin n × Fin n × Fin n → F2) (a : Fin n → F2)
    (b : Fin n × Fin n → F2) : ∀ g ∈ cubicGates c a b, g.IsDiag := by
  intro g hg
  simp only [cubicGates, List.mem_append, List.mem_map] at hg
  rcases hg with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp [Gate.IsDiag]

/-- Summing `m` over the support of a bit vector `w` gives `w · m`. -/
private theorem sum_filter_eq_one {κ : Type*} [Fintype κ] (w : κ → F2) (m : κ → F2) :
    ∑ p ∈ univ.filter (w · = 1), m p = w ⬝ᵥ m := by
  rw [Finset.sum_filter, dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases F2.eq_zero_or_eq_one (w p) with h | h <;> simp [h]

/-- **Every cubic phase is realized by a circuit of `{CCZ, CZ, Z}` gates**
(arXiv:2312.03982, Methods). -/
theorem circuitPhase_cubicGates (c : Fin n × Fin n × Fin n → F2) (a : Fin n → F2)
    (b : Fin n × Fin n → F2) : circuitPhase (cubicGates c a b) = cubicPhase c a b := by
  rw [(circuitMap_of_isDiag (isDiag_cubicGates c a b)).2]
  funext s
  simp only [cubicGates, List.map_append, List.sum_append, Pi.add_apply, List.map_map,
    Finset.sum_map_toList, Function.comp_def, Gate.phase, Finset.sum_apply]
  rw [sum_filter_eq_one, sum_filter_eq_one, sum_filter_eq_one, cubicPhase, IQP.phase, add_assoc]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  rfl

end Cubic

end IQP

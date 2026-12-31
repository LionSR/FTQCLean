/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Schema.CliffordTCompile
import FTQCLean.FT.Schema.Law

/-!
# A circuit on `k` qubits with per-qubit bases, embedded in a larger register

Gottesman (arXiv:1310.2984, Theorem 1, l.139–154) simulates a circuit on `k` qubits, every qubit
prepared in a state and read out in a basis of its own. The simulations of this library run a
circuit on a register of logical qubits that may be larger, every logical qubit prepared in `|0⟩`
and every block read in the `Z` basis. This file bridges the two.

A circuit on the qubits `ι` is placed into a register `J` along an injection `e : ι ↪ J`: every
gate acts on the image qubits, and the qubits off the image start in `|0⟩` and are not touched.
Read out in the `Z` basis, the law of the image qubits is the law of the original circuit, the
idle qubits factoring out. A preparation in `|+⟩` is a preparation in `|0⟩` followed by a
Hadamard gate, and a read-out in the `X` basis is a Hadamard gate followed by a read-out in the
`Z` basis: the circuit with Hadamard gates on the selected qubits before and after it, prepared
in `|0⟩` and read in the `Z` basis, has the law of the circuit with the per-qubit preparations
and read-outs.

## Main definitions

* `CliffordWord.qubitVec bas x`: the product basis vector of the outcome `x`, qubit `q` in the
  `Z` basis (`bas q = false`) or the `X` basis (`bas q = true`); `qubitVec inp 0` is the product
  of `|0⟩` and `|+⟩` states.
* `CliffordWord.qubitLaw inp bas U`: the Born law of a matrix `U` on the input `qubitVec inp 0`,
  qubit `q` read in the basis `bas q`.
* `CliffordWord.cliffBases inp bas C`, `CliffordWord.ctBases inp bas C`: the circuit `C` with
  Hadamard gates on the qubits with `inp q = true` before it and on the qubits with
  `bas q = true` after it.
* `CliffordWord.embOp e U`: the matrix `U` on the image of `e`, the identity off it.
* `CliffordWord.CliffStep.emb e`, `CliffordWord.CTStep.emb e`: a step of a Clifford or a
  Clifford+T circuit moved along `e`.
* `CliffordWord.zRestrict e`: the outcome of the image qubits, their blocks read in the `Z` basis.

## Main statements

* `CliffordWord.qubitLaw_hadSteps`: the Hadamard conjugation identity, for every matrix `U`.
* `CliffordWord.cliffLaw_eq_pushforward_qubitLaw`, `CliffordWord.ctLaw_eq_pushforward_qubitLaw`:
  the laws `cliffLaw` and `ctLaw`, with per-qubit preparations and per-block read-out bases, are
  the per-qubit laws `qubitLaw` read block by block.
* `CliffordWord.pushforward_comp_embOp`: for every matrix `U` and injection `e` of finite types,
  the `Z`-basis law of `embOp e U` on `|0⟩`, restricted to the image of `e`, is the `Z`-basis law
  of `U` on `|0⟩`.
* `CliffordWord.pushforward_zRestrict_cliffLaw`, `CliffordWord.pushforward_zRestrict_ctLaw`: a
  Clifford or a Clifford+T circuit `C` with per-qubit preparations `inp` and read-out bases `bas`:
  the circuit `cliffBases inp bas C` (or `ctBases inp bas C`) moved along `e`, every qubit
  prepared in `|0⟩` and every block read in the `Z` basis, has on the image qubits the law
  `qubitLaw inp bas` of `C`.
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport ComposableFT

namespace CliffordWord

/-! ### Matrices on the image of an injection -/

section Embed

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

/-- **The matrix `U` on the image of `e`**, the identity off it: the entry at `(u, v)` is
`U (u ∘ e) (v ∘ e)` if `u` and `v` agree off the image of `e`, and `0` otherwise. -/
noncomputable def embOp (e : ι ↪ J) (U : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix (J → F2) (J → F2) ℂ :=
  Matrix.of fun u v => if ∀ j, (∀ a, e a ≠ j) → u j = v j then U (u ∘ e) (v ∘ e) else 0

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
/-- Two vectors are equal iff they agree off the image of `e` and on it. -/
theorem eq_iff_offRange (e : ι ↪ J) {u v : J → F2} :
    u = v ↔ (∀ j, (∀ a, e a ≠ j) → u j = v j) ∧ u ∘ e = v ∘ e := by
  refine ⟨fun h => ⟨fun _ _ => h ▸ rfl, h ▸ rfl⟩, fun ⟨h1, h2⟩ => funext fun j => ?_⟩
  by_cases hj : ∃ a, e a = j
  · obtain ⟨a, rfl⟩ := hj
    exact congrFun h2 a
  · exact h1 j fun a ha => hj ⟨a, ha⟩

/-- Summing over the vectors that agree with `u` off the image of `e` is summing over their
restrictions to the image. -/
theorem sum_offRange (e : ι ↪ J) (u : J → F2) (f : (ι → F2) → ℂ) :
    ∑ v : J → F2, (if ∀ j, (∀ a, e a ≠ j) → v j = u j then f (v ∘ e) else 0) = ∑ x, f x := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun v => v ∘ e) (fun x => Function.extend e x u)
    (fun _ _ => mem_univ _) (fun x _ => ?_) (fun v hv => ?_) (fun x _ => ?_) (fun _ _ => rfl)
  · simp only [mem_filter, mem_univ, true_and]
    exact fun j hj => Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hj a ha
  · simp only [mem_filter, mem_univ, true_and] at hv
    refine (eq_iff_offRange e).2 ⟨fun j hj => ?_, funext fun a => e.injective.extend_apply _ _ a⟩
    rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hj a ha]
    exact (hv j hj).symm
  · exact funext fun a => e.injective.extend_apply _ _ a

omit [DecidableEq ι] in
theorem embOp_one (e : ι ↪ J) : embOp e (1 : Matrix (ι → F2) (ι → F2) ℂ) = 1 := by
  ext u v
  simp only [embOp, of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · rw [ite_eq_right huv]
    have h := (eq_iff_offRange e).not.1 huv
    split_ifs with h1 h2 <;> first | rfl | exact absurd ⟨h1, h2⟩ h

/-- **Moving a matrix to the image of `e` is multiplicative.** -/
theorem embOp_mul (e : ι ↪ J) (U V : Matrix (ι → F2) (ι → F2) ℂ) :
    embOp e (U * V) = embOp e U * embOp e V := by
  ext u w
  simp only [embOp, of_apply, Matrix.mul_apply]
  by_cases huw : ∀ j, (∀ a, e a ≠ j) → u j = w j
  · rw [ite_eq_left huw, ← sum_offRange e u fun x => U (u ∘ e) x * V x (w ∘ e)]
    refine sum_congr rfl fun v _ => ?_
    by_cases huv : ∀ j, (∀ a, e a ≠ j) → v j = u j
    · have h1 : ∀ j, (∀ a, e a ≠ j) → u j = v j := fun j hj => (huv j hj).symm
      have h2 : ∀ j, (∀ a, e a ≠ j) → v j = w j := fun j hj => (huv j hj).trans (huw j hj)
      rw [ite_eq_left huv, ite_eq_left h1, ite_eq_left h2]
    · have h1 : ¬ ∀ j, (∀ a, e a ≠ j) → u j = v j := fun h => huv fun j hj => (h j hj).symm
      rw [ite_eq_right huv, ite_eq_right h1, zero_mul]
  · rw [ite_eq_right huw]
    refine (sum_eq_zero fun v _ => ?_).symm
    by_cases h1 : ∀ j, (∀ a, e a ≠ j) → u j = v j
    · have h2 : ¬ ∀ j, (∀ a, e a ≠ j) → v j = w j := fun h2 =>
        huw fun j hj => (h1 j hj).trans (h2 j hj)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- **A one-qubit matrix on qubit `j`, moved to the image of `e`**, is the matrix on qubit
`e j`. -/
theorem embOp_onSite (e : ι ↪ J) (j : ι) (K : Matrix F2 F2 ℂ) :
    embOp e (Qubit.onSite j K) = Qubit.onSite (e j) K := by
  ext u v
  rw [embOp, of_apply, Qubit.onSite_apply, Qubit.onSite_apply]
  simp only [Function.comp_apply]
  by_cases h : ∀ i, i ≠ e j → u i = v i
  · have h1 : ∀ i, (∀ a, e a ≠ i) → u i = v i := fun i hi => h i (hi j).symm
    have h2 : ∀ a, a ≠ j → u (e a) = v (e a) := fun a ha => h _ (e.injective.ne ha)
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ i, (∀ a, e a ≠ i) → u i = v i
    · have h2 : ¬ ∀ a, a ≠ j → u (e a) = v (e a) := by
        refine fun h2 => h fun i hi => ?_
        by_cases hr : ∃ a, e a = i
        · obtain ⟨a, rfl⟩ := hr
          exact h2 a fun haj => hi (haj ▸ rfl)
        · exact h1 i fun a ha => hr ⟨a, ha⟩
      rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

/-- **The CNOT from `c` to `t`, moved to the image of `e`**, is the CNOT from `e c` to
`e t`. -/
theorem embOp_cnot (e : ι ↪ J) (c t : ι) :
    embOp e (Clifford.cnot c t) = Clifford.cnot (e c) (e t) := by
  ext u v
  have h1 : (∀ i, (∀ a, e a ≠ i) → u i = Function.update v (e t) (v (e t) + v (e c)) i) ↔
      ∀ i, (∀ a, e a ≠ i) → u i = v i :=
    forall_congr' fun i => imp_congr_right fun hi => by rw [Function.update_of_ne (hi t).symm]
  have h2 : Function.update v (e t) (v (e t) + v (e c)) ∘ e =
      Function.update (v ∘ e) t ((v ∘ e) t + (v ∘ e) c) :=
    Function.update_comp_eq_of_injective v e.injective t _
  have key : u = Function.update v (e t) (v (e t) + v (e c)) ↔
      (∀ i, (∀ a, e a ≠ i) → u i = v i) ∧
        u ∘ e = Function.update (v ∘ e) t ((v ∘ e) t + (v ∘ e) c) := by
    rw [eq_iff_offRange e, h1, h2]
  simp only [embOp, Clifford.cnot, of_apply]
  by_cases hA : ∀ i, (∀ a, e a ≠ i) → u i = v i
  · by_cases hB : u ∘ e = Function.update (v ∘ e) t ((v ∘ e) t + (v ∘ e) c)
    · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left (key.2 ⟨hA, hB⟩)]
    · rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right fun h => hB (key.1 h).2]
  · rw [ite_eq_right hA, ite_eq_right fun h => hA (key.1 h).1]

/-- **The `Z`-basis law of a matrix moved to the image of `e`, restricted to the image**: for
every matrix `U`, the probability of the outcome `x` on the image qubits of the state
`embOp e U |0⟩`, read in the `Z` basis, is the probability of `x` for the state `U |0⟩`. The
qubits off the image stay in `|0⟩` and factor out. -/
theorem pushforward_comp_embOp (e : ι ↪ J) (U : Matrix (ι → F2) (ι → F2) ℂ) :
    pushforward (fun u : J → F2 => u ∘ e) (fun u => ‖(embOp e U *ᵥ Pi.single 0 1) u‖ ^ 2) =
      fun x => ‖(U *ᵥ Pi.single 0 1) x‖ ^ 2 := by
  funext x
  simp only [pushforward, mulVec_single_one, col_apply, embOp, of_apply, Pi.zero_apply]
  have hx : Function.extend e x 0 ∘ e = x := funext fun a => e.injective.extend_apply _ _ a
  have h0 : ∀ j, (∀ a, e a ≠ j) → Function.extend e x 0 j = 0 :=
    fun j hj => Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hj a ha
  rw [sum_eq_single_of_mem (Function.extend e x 0) (by simp [hx]) fun u hu hne => ?_]
  · rw [ite_eq_left h0, hx]
    rfl
  · simp only [mem_filter, mem_univ, true_and] at hu
    rw [ite_eq_right fun h => hne ((eq_iff_offRange e).2 ⟨fun j hj => (h j hj).trans (h0 j hj).symm,
      hu.trans hx.symm⟩), norm_zero, zero_pow two_ne_zero]

end Embed

/-! ### Per-qubit preparations and read-outs -/

section Basis

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The product basis vector of an outcome in per-qubit bases**: qubit `q` in the computational
basis vector `|x q⟩` if `bas q = false` and in the Hadamard basis vector
`(|0⟩ + (-1)^(x q) |1⟩) / √2` if `bas q = true`. Its amplitude at `u` is
`2^(-n/2) (-1)^(∑_{bas q} x q u q)` if `u` agrees with `x` on the qubits with `bas q = false`,
`n` the number of qubits with `bas q = true`, and `0` otherwise. The vector `qubitVec inp 0` is
the input with qubit `q` prepared in `|0⟩` (`inp q = false`) or in `|+⟩` (`inp q = true`). -/
noncomputable def qubitVec (bas : Q → Bool) (x : Q → F2) : (Q → F2) → ℂ :=
  fun u => if ∀ q, bas q = false → u q = x q then
    (((Real.sqrt ((2 : ℝ) ^ #(univ.filter fun q => bas q = true)))⁻¹ : ℝ) : ℂ) *
      F2.sign ℂ ((fun q => if bas q then x q else 0) ⬝ᵥ u)
    else 0

/-- **The Born law of a matrix with per-qubit preparations and read-outs** (Gottesman
arXiv:1310.2984, Theorem 1, l.139–154: the output law of a circuit on `k` qubits): the
probability `|⟨b_x|U|in⟩|²` of the outcome `x` for the input `|in⟩ = qubitVec inp 0`, qubit `q`
prepared in `|0⟩` (`inp q = false`) or `|+⟩` (`inp q = true`), evolved by `U`, and qubit `q` read
in the `Z` basis (`bas q = false`) or the `X` basis (`bas q = true`), `|b_x⟩ = qubitVec bas x`. -/
noncomputable def qubitLaw (inp bas : Q → Bool) (U : Matrix (Q → F2) (Q → F2) ℂ) :
    (Q → F2) → ℝ :=
  fun x => ‖star (qubitVec bas x) ⬝ᵥ (U *ᵥ qubitVec inp 0)‖ ^ 2

omit [DecidableEq Q] in
/-- In the `Z` basis on every qubit, the basis vector of `x` is the computational basis vector. -/
theorem qubitVec_false (x : Q → F2) : qubitVec (fun _ => false) x = Pi.single x 1 := by
  funext u
  simp [qubitVec, Pi.single_apply, funext_iff]

/-- With every qubit prepared in `|0⟩` and read in the `Z` basis, the law of `U` is the law of the
squared amplitudes of `U |0⟩`. -/
theorem qubitLaw_false (U : Matrix (Q → F2) (Q → F2) ℂ) :
    qubitLaw (fun _ => false) (fun _ => false) U = fun x => ‖(U *ᵥ Pi.single 0 1) x‖ ^ 2 := by
  funext x
  rw [qubitLaw, qubitVec_false, qubitVec_false, ← Pi.single_star, star_one,
    single_one_dotProduct]

/-- The entries of the Hadamard matrix: `H a b = (-1)^(a b) / √2`. -/
theorem hadamard_apply_eq (a b : F2) :
    Qubit.hadamard a b = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * F2.sign ℂ (b * a) := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [Qubit.hadamard, show (1 : F2).val = 1 from rfl]

/-- The Hadamard matrix is Hermitian. -/
theorem hadamard_conjTranspose : Qubit.hadamardᴴ = Qubit.hadamard := by
  ext a b
  rw [conjTranspose_apply, hadamard_apply_eq, hadamard_apply_eq, mul_comm b a]
  rcases F2.eq_zero_or_eq_one (a * b) with h | h <;> simp [h, ← Complex.ofReal_inv]

omit [DecidableEq Q] in
/-- **The columns of the Hadamard gates on the qubits of `s`**: the entry at `(u, x)` of the
Kronecker product with the Hadamard matrix at the qubits of `s` and the identity elsewhere is the
amplitude at `u` of the basis vector `qubitVec s x`. -/
theorem prod_hadamard_ite (s : Q → Bool) (x u : Q → F2) :
    ∏ q, (if s q then Qubit.hadamard else 1 : Matrix F2 F2 ℂ) (u q) (x q) = qubitVec s x u := by
  have h1 : ∀ q, (if s q then Qubit.hadamard else 1 : Matrix F2 F2 ℂ) (u q) (x q) =
      if s q = true then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * F2.sign ℂ (x q * u q)
      else if u q = x q then 1 else 0 := by
    intro q
    cases s q <;> simp [hadamard_apply_eq, Matrix.one_apply]
  have h2 : (fun q => if s q then x q else 0) ⬝ᵥ u =
      ∑ q ∈ univ.filter fun q => s q = true, x q * u q := by
    rw [dotProduct, sum_filter]
    exact sum_congr rfl fun q _ => by split_ifs <;> simp
  have h3 : (((Real.sqrt ((2 : ℝ) ^ #(univ.filter fun q => s q = true)))⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ #(univ.filter fun q => s q = true) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow,
      ← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) _), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by norm_num)]
  rw [prod_congr rfl fun q _ => h1 q, prod_ite, prod_mul_distrib, prod_const, ← sg_sum,
    prod_boole, qubitVec, h2, h3]
  simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true]
  split_ifs <;> ring

end Basis

/-! ### Circuits on blocks moved along an injection -/

section Blocks

variable {Bd Bd' : ℕ} {K K' : Type} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']

/-- **A step of a logical Clifford circuit moved along `e`**: the same gate on the images of its
qubits. -/
def CliffStep.emb (e : Fin Bd × K ↪ Fin Bd' × K') : CliffStep Bd K → CliffStep Bd' K'
  | .cnot c t h => .cnot (e c) (e t) (e.injective.ne h)
  | .had q => .had (e q)
  | .phase q => .phase (e q)

/-- **A step of a logical Clifford+T circuit moved along `e`**. -/
def CTStep.emb (e : Fin Bd × K ↪ Fin Bd' × K') : CTStep Bd K → CTStep Bd' K'
  | .cliff s => .cliff (s.emb e)
  | .t q => .t (e q)

/-- **The unitary of a Clifford circuit moved along `e`** is its unitary on the image of `e`. -/
theorem cliffWord_map_emb (e : Fin Bd × K ↪ Fin Bd' × K') (C : List (CliffStep Bd K)) :
    cliffWord (C.map (CliffStep.emb e)) = embOp e (cliffWord C) := by
  induction C with
  | nil => exact (embOp_one e).symm
  | cons s C ih =>
    simp only [List.map_cons, cliffWord, CliffordCircuit.toMatrix] at ih ⊢
    rw [ih, embOp_mul]
    congr 1
    cases s with
    | cnot c t h => exact (embOp_cnot e c t).symm
    | had q => exact (embOp_onSite e q _).symm
    | phase q => exact (embOp_onSite e q _).symm

/-- **The unitary of a Clifford+T circuit moved along `e`** is its unitary on the image of
`e`. -/
theorem ctWord_map_emb (e : Fin Bd × K ↪ Fin Bd' × K') (C : List (CTStep Bd K)) :
    ctWord (C.map (CTStep.emb e)) = embOp e (ctWord C) := by
  induction C with
  | nil => exact (embOp_one e).symm
  | cons s C ih =>
    rw [List.map_cons, ctWord_cons, ctWord_cons, ih, embOp_mul]
    congr 1
    cases s with
    | cliff s => exact (cliffWord_map_emb e [s]).trans rfl
    | t q => exact (embOp_onSite e q _).symm

/-! ### Hadamard gates before and after a circuit -/

/-- **The Hadamard gates on the qubits of `s`**, one step per qubit `q` with `s q = true`. -/
noncomputable def hadSteps (s : Fin Bd × K → Bool) : List (CliffStep Bd K) :=
  (univ.filter fun q => s q = true).toList.map CliffStep.had

/-- **A Clifford circuit with per-qubit preparations and read-out bases, compiled to `|0⟩`
preparations and `Z` read-outs**: Hadamard gates on the qubits prepared in `|+⟩`
(`inp q = true`), then `C`, then Hadamard gates on the qubits read in the `X` basis
(`bas q = true`). -/
noncomputable def cliffBases (inp bas : Fin Bd × K → Bool) (C : List (CliffStep Bd K)) :
    List (CliffStep Bd K) :=
  hadSteps inp ++ C ++ hadSteps bas

/-- **A Clifford+T circuit with per-qubit preparations and read-out bases, compiled to `|0⟩`
preparations and `Z` read-outs**, as `cliffBases`. -/
noncomputable def ctBases (inp bas : Fin Bd × K → Bool) (C : List (CTStep Bd K)) :
    List (CTStep Bd K) :=
  (hadSteps inp).map CTStep.cliff ++ C ++ (hadSteps bas).map CTStep.cliff

omit [DecidableEq K] in
theorem length_hadSteps_le (s : Fin Bd × K → Bool) :
    (hadSteps s).length ≤ Bd * Fintype.card K := by
  rw [hadSteps, List.length_map, length_toList]
  exact (card_filter_le _ _).trans (by simp [Fintype.card_prod])

omit [DecidableEq K] in
/-- The compiled Clifford circuit has at most `2 Bd |K|` steps more than `C`. -/
theorem length_cliffBases_le (inp bas : Fin Bd × K → Bool) (C : List (CliffStep Bd K)) :
    (cliffBases inp bas C).length ≤ C.length + 2 * (Bd * Fintype.card K) := by
  have h1 := length_hadSteps_le inp
  have h2 := length_hadSteps_le bas
  simp only [cliffBases, List.length_append]
  omega

omit [DecidableEq K] in
/-- The compiled Clifford+T circuit has at most `2 Bd |K|` steps more than `C`. -/
theorem length_ctBases_le (inp bas : Fin Bd × K → Bool) (C : List (CTStep Bd K)) :
    (ctBases inp bas C).length ≤ C.length + 2 * (Bd * Fintype.card K) := by
  have h1 := length_hadSteps_le inp
  have h2 := length_hadSteps_le bas
  simp only [ctBases, List.length_append, List.length_map]
  omega

/-- The unitary of Hadamard gates on distinct qubits `l` is the Kronecker product with the
Hadamard matrix at the qubits of `l` and the identity elsewhere. -/
theorem cliffWord_map_had {l : List (Fin Bd × K)} (hl : l.Nodup) :
    cliffWord (l.map CliffStep.had) =
      piKronecker fun q => if q ∈ l then Qubit.hadamard else 1 := by
  induction l with
  | nil => simp [cliffWord, CliffordCircuit.toMatrix]
  | cons q l ih =>
    rw [List.nodup_cons] at hl
    have hq : cliffWord [CliffStep.had q] = Clifford.hadamard q := Matrix.one_mul _
    have hon : Qubit.onSite q Qubit.hadamard =
        piKronecker fun r => if r = q then Qubit.hadamard else 1 := by
      ext u v
      simp only [Qubit.onSite, Matrix.piKron_apply, piKronecker_apply]
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hr : r = q
      · subst hr; simp
      · simp [hr]
    rw [List.map_cons, cliffWord_cons, ih hl.2, hq, Clifford.hadamard, hon, piKronecker_mul]
    congr 1
    funext r
    by_cases hr : r = q
    · subst hr
      simp [hl.1]
    · simp [hr]

/-- The Hadamard gates on the qubits of `s` form a Hermitian matrix. -/
theorem conjTranspose_cliffWord_hadSteps (s : Fin Bd × K → Bool) :
    (cliffWord (hadSteps s))ᴴ = cliffWord (hadSteps s) := by
  rw [hadSteps, cliffWord_map_had (nodup_toList _), conjTranspose_piKronecker]
  congr 1
  funext q
  split_ifs <;> simp [hadamard_conjTranspose]

/-- **The Hadamard gates on the qubits of `s` map the computational basis vector of `x` to the
basis vector of `x` in the bases `s`.** -/
theorem cliffWord_hadSteps_mulVec_single (s : Fin Bd × K → Bool) (x : Fin Bd × K → F2) :
    cliffWord (hadSteps s) *ᵥ Pi.single x 1 = qubitVec s x := by
  funext u
  rw [mulVec_single_one, col_apply, hadSteps, cliffWord_map_had (nodup_toList _),
    piKronecker_apply]
  simp only [mem_toList, mem_filter, mem_univ, true_and]
  exact prod_hadamard_ite s x u

/-- **The Hadamard conjugation identity**: for every matrix `U`, the law of `U` with per-qubit
preparations `inp` and read-out bases `bas` is the law of `H^{bas} U H^{inp}`, every qubit
prepared in `|0⟩` and read in the `Z` basis, `H^{s}` the Hadamard gates on the qubits of `s`. -/
theorem qubitLaw_hadSteps (inp bas : Fin Bd × K → Bool)
    (U : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ) :
    qubitLaw (fun _ => false) (fun _ => false)
        (cliffWord (hadSteps bas) * U * cliffWord (hadSteps inp)) = qubitLaw inp bas U := by
  funext x
  rw [qubitLaw, qubitLaw, qubitVec_false, qubitVec_false,
    ← cliffWord_hadSteps_mulVec_single bas x, ← cliffWord_hadSteps_mulVec_single inp 0,
    star_mulVec, conjTranspose_cliffWord_hadSteps, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

/-- **A Clifford circuit with per-qubit bases**: the law of the compiled circuit
`cliffBases inp bas C`, every qubit prepared in `|0⟩` and read in the `Z` basis, is the law of
`C` with preparations `inp` and read-out bases `bas`. -/
theorem qubitLaw_cliffBases (inp bas : Fin Bd × K → Bool) (C : List (CliffStep Bd K)) :
    qubitLaw (fun _ => false) (fun _ => false) (cliffWord (cliffBases inp bas C)) =
      qubitLaw inp bas (cliffWord C) := by
  rw [cliffBases, cliffWord_append, cliffWord_append, ← Matrix.mul_assoc, qubitLaw_hadSteps]

/-- The unitary of a concatenation of Clifford+T circuits: the second after the first. -/
theorem ctWord_append (C C' : List (CTStep Bd K)) :
    ctWord (C ++ C') = ctWord C' * ctWord C := by
  induction C with
  | nil => exact (Matrix.mul_one _).symm
  | cons s C ih => rw [List.cons_append, ctWord_cons, ctWord_cons, ih, Matrix.mul_assoc]

/-- A Clifford circuit read as a Clifford+T circuit has the same unitary. -/
theorem ctWord_map_cliff (C : List (CliffStep Bd K)) :
    ctWord (C.map CTStep.cliff) = cliffWord C := by
  induction C with
  | nil => rfl
  | cons s C ih => rw [List.map_cons, ctWord_cons, ih, cliffWord_cons]; rfl

/-- **A Clifford+T circuit with per-qubit bases**: the law of the compiled circuit
`ctBases inp bas C`, every qubit prepared in `|0⟩` and read in the `Z` basis, is the law of `C`
with preparations `inp` and read-out bases `bas`. -/
theorem qubitLaw_ctBases (inp bas : Fin Bd × K → Bool) (C : List (CTStep Bd K)) :
    qubitLaw (fun _ => false) (fun _ => false) (ctWord (ctBases inp bas C)) =
      qubitLaw inp bas (ctWord C) := by
  rw [ctBases, ctWord_append, ctWord_append, ctWord_map_cliff, ctWord_map_cliff,
    ← Matrix.mul_assoc, qubitLaw_hadSteps]

/-! ### The block laws as per-qubit laws -/

/-- **The block outcome of a per-qubit outcome**: block `i` read in the `Z` basis
(`bas i = false`) carries the outcomes of its qubits in the first component, read in the `X`
basis in the second. -/
def blockOut (bas : Fin Bd → Bool) (x : Fin Bd × K → F2) : Fin Bd → (K → F2) × (K → F2) :=
  fun i => LogicalCSS.selPair (bas i) (fun q => x (i, q), fun q => x (i, q))

omit [DecidableEq K] in
/-- The input `inputVec inp` is the per-qubit input `qubitVec inp 0`. -/
theorem inputVec_eq_qubitVec (inp : Fin Bd → K → Bool) :
    inputVec inp = qubitVec (fun p => inp p.1 p.2) 0 := by
  funext u
  simp [inputVec, qubitVec]

/-- **The mixed-basis Born law of a pure state is a per-qubit law read block by block**: the law
`PhaseTeleport.mixedBorn` of `|ψ⟩⟨ψ|`, block `i` read in the basis `bas i`, is the law of the
squared amplitudes `|⟨b_x|ψ⟩|²`, qubit `(i, q)` read in the basis `bas i`, pushed forward along
`blockOut bas`. -/
theorem mixedBorn_vecMulVec_eq_pushforward (ψ : (Fin Bd × K → F2) → ℂ) (bas : Fin Bd → Bool) :
    mixedBorn (vecMulVec ψ (star ψ)) bas = pushforward (blockOut bas)
      fun x => ‖star (qubitVec (fun p => bas p.1) x) ⬝ᵥ ψ‖ ^ 2 := by
  funext y
  rw [mixedBorn_vecMulVec, pushforward]
  by_cases hy : ∀ i, LogicalCSS.selPair (bas i) (y i) = y i
  · set x₀ : Fin Bd × K → F2 := fun p => if bas p.1 then (y p.1).2 p.2 else (y p.1).1 p.2
      with hx₀
    have hx : ∀ x, blockOut bas x = y ↔ x = x₀ := by
      intro x
      constructor
      · rintro rfl
        funext p
        cases h : bas p.1 <;> simp [hx₀, blockOut, LogicalCSS.selPair, h]
      · rintro rfl
        funext i
        have hi := hy i
        cases h : bas i <;> simp only [blockOut, LogicalCSS.selPair, h, hx₀] at hi ⊢ <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> rw [← hi]
    have hv : mixedVec bas y = qubitVec (fun p => bas p.1) x₀ := by
      funext u
      have h1 : (fun q : Fin Bd × K => if bas q.1 then x₀ q else 0) = readZ bas y :=
        funext fun q => by simp only [hx₀, readZ]; split_ifs <;> rfl
      have h2 : (∀ q : Fin Bd × K, bas q.1 = false → u q = x₀ q) ↔
          ∀ p : Fin Bd × K, bas p.1 = false → u p = (y p.1).1 p.2 :=
        forall_congr' fun q => imp_congr_right fun h => by simp [hx₀, h]
      rw [mixedVec, qubitVec, h1]
      exact if_congr h2.symm rfl rfl
    rw [ite_eq_left hy, sum_eq_single_of_mem x₀ (by simp [hx]) fun x hx' hne =>
      absurd ((hx x).1 (by simpa using hx')) hne, hv]
  · rw [ite_eq_right hy]
    refine (sum_eq_zero fun x hx => absurd ?_ hy).symm
    simp only [mem_filter, mem_univ, true_and] at hx
    subst hx
    intro i
    cases h : bas i <;> simp [blockOut, LogicalCSS.selPair, h]

/-- **The law `cliffLaw` as a per-qubit law** (Gottesman arXiv:1310.2984, Theorem 1,
l.139–154): the law of a Clifford circuit with per-qubit preparations `inp` and per-block read-out
bases `bas` is the law `qubitLaw` of its unitary, qubit `(i, q)` read in the basis `bas i`, read
block by block. -/
theorem cliffLaw_eq_pushforward_qubitLaw (inp : Fin Bd → K → Bool) (bas : Fin Bd → Bool)
    (C : List (CliffStep Bd K)) :
    cliffLaw inp bas C = pushforward (blockOut bas)
      (qubitLaw (fun p => inp p.1 p.2) (fun p => bas p.1) (cliffWord C)) := by
  rw [cliffLaw, mixedBorn_vecMulVec_eq_pushforward, inputVec_eq_qubitVec]
  rfl

/-- **The law `ctLaw` as a per-qubit law** (Gottesman arXiv:1310.2984, Theorem 1, l.139–154),
as `cliffLaw_eq_pushforward_qubitLaw`. -/
theorem ctLaw_eq_pushforward_qubitLaw (inp : Fin Bd → K → Bool) (bas : Fin Bd → Bool)
    (C : List (CTStep Bd K)) :
    ctLaw inp bas C = pushforward (blockOut bas)
      (qubitLaw (fun p => inp p.1 p.2) (fun p => bas p.1) (ctWord C)) := by
  rw [ctLaw, ctLawOn, mul_vecMulVec, vecMulVec_mul, ← star_mulVec,
    mixedBorn_vecMulVec_eq_pushforward, inputVec_eq_qubitVec]
  rfl

/-! ### The read-outs of the image qubits -/

/-- **The outcome of the image qubits**: the outcome of the qubits `Fin Bd × K` read from an
outcome of the register `Fin Bd' × K'` at the images of the qubits under `e`, every block read in
the `Z` basis. -/
def zRestrict (e : Fin Bd × K ↪ Fin Bd' × K') (y : Fin Bd' → (K' → F2) × (K' → F2)) :
    Fin Bd × K → F2 :=
  fun p => (y (e p).1).1 (e p).2

/-- **The `Z`-basis law of a register matrix moved along `e`, restricted to the image qubits**:
for every matrix `U` on the qubits `Fin Bd × K`, the law of `embOp e U`, every qubit prepared in
`|0⟩` and read in the `Z` basis, read block by block and pushed forward along `zRestrict e`, is
the law of `U`, every qubit prepared in `|0⟩` and read in the `Z` basis. -/
theorem pushforward_zRestrict_blockOut (e : Fin Bd × K ↪ Fin Bd' × K')
    (U : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ) :
    pushforward (zRestrict e) (pushforward (blockOut fun _ => false)
      (qubitLaw (fun _ => false) (fun _ => false) (embOp e U))) =
      qubitLaw (fun _ => false) (fun _ => false) U := by
  rw [← pushforward_comp, qubitLaw_false, qubitLaw_false, ← pushforward_comp_embOp e U]
  rfl

/-- **A Clifford circuit with per-qubit bases, moved along `e`** (Gottesman arXiv:1310.2984,
Theorem 1, l.139–154: a circuit on `k` qubits, every qubit prepared in `|0⟩` or `|+⟩` and read in
the `Z` or the `X` basis, run on a larger register): the compiled circuit `cliffBases inp bas C`
moved along `e`, every qubit started in `|0⟩` and every block read in the `Z` basis, has on the
image qubits the law of `C` with preparations `inp` and read-out bases `bas`. -/
theorem pushforward_zRestrict_cliffLaw (e : Fin Bd × K ↪ Fin Bd' × K')
    (inp bas : Fin Bd × K → Bool) (C : List (CliffStep Bd K)) :
    pushforward (zRestrict e) (cliffLaw (fun _ _ => false) (fun _ => false)
        ((cliffBases inp bas C).map (CliffStep.emb e))) =
      qubitLaw inp bas (cliffWord C) := by
  rw [cliffLaw_eq_pushforward_qubitLaw, cliffWord_map_emb]
  exact (pushforward_zRestrict_blockOut e _).trans (qubitLaw_cliffBases inp bas C)

/-- **A Clifford+T circuit with per-qubit bases, moved along `e`** (Gottesman arXiv:1310.2984,
Theorem 1, l.139–154): the compiled circuit `ctBases inp bas C` moved along `e`, every qubit
started in `|0⟩` and every block read in the `Z` basis, has on the image qubits the law of `C`
with preparations `inp` and read-out bases `bas`. -/
theorem pushforward_zRestrict_ctLaw (e : Fin Bd × K ↪ Fin Bd' × K')
    (inp bas : Fin Bd × K → Bool) (C : List (CTStep Bd K)) :
    pushforward (zRestrict e) (ctLaw (fun _ _ => false) (fun _ => false)
        ((ctBases inp bas C).map (CTStep.emb e))) =
      qubitLaw inp bas (ctWord C) := by
  rw [ctLaw_eq_pushforward_qubitLaw, ctWord_map_emb]
  exact (pushforward_zRestrict_blockOut e _).trans (qubitLaw_ctBases inp bas C)

end Blocks

end CliffordWord

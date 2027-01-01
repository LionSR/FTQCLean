/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.LayeredSynthesis
import FTQCLean.Stabilizer.Bounds.CodeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# An arbitrary stabilizer code needs of order `n² / log n` gates to encode

The counting argument for the lower bound on the size of encoding circuits. There are at least
`2 ^ (n r / 2)` isotropic subspaces of dimension `r = n - k` of the symplectic space on `n` qubits,
hence at least so many `[[n, k]]` stabilizer codes that differ by more than signs, and at most
`(2 n² + 2 n + 1) ^ m` symplectic matrices of circuits of `m` Hadamard, phase, controlled-NOT and
controlled-`Z` gates. A circuit is an encoder of the code `S` with ancillas `A` when it carries the
operator `Z_a` of every ancilla `a ∈ A` into the stabilizer of `S` up to sign, and `A` has as many
elements as `S` has independent generators; then the class of the stabilizer is determined by the
matrix of the circuit and by `A`.

Consequently, for every rate `k / n ≤ 1 / 2`, some `[[n, k]]` stabilizer code has no encoder with
fewer than `n² / (32 log₂ n)` gates. The matching upper bound, `O(n² / log n)` gates for every
Clifford operation, is `CliffordCircuit.exists_eq_length_mul_log_le`.

The gates counted are the four gates of the library; the Pauli gates, which only change signs, are
not needed because the bound already holds for encoders up to signs. Replacing the gate set by
another fixed finite set of Clifford gates on a bounded number of qubits only changes the constant.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 2.6 (the remark on the size of encoders of an arbitrary stabilizer code).

## Main definitions

* `CliffordCircuit.EncodesUpToSigns`

## Main statements

* `StabCode.two_pow_mul_le_card_isIsotropic_sq`
* `CliffordCircuit.card_realizes_le`
* `CliffordCircuit.two_pow_le_of_forall_encodes`
* `CliffordCircuit.exists_stabCode_forall_encoder`
-/

open Finset Module Matrix

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- There are at least `2 ^ (n r / 2)` isotropic subspaces of dimension `r` of the symplectic space
on `n` qubits. -/
theorem two_pow_mul_le_card_isIsotropic_sq {r : ℕ} (hr : r ≤ Fintype.card ι) :
    2 ^ (Fintype.card ι * r) ≤
      Nat.card {V : Submodule F2 (Symp ι F2) // Symp.IsIsotropic V ∧ finrank F2 V = r} ^ 2 := by
  have h := card_isIsotropic_mul_prod (ι := ι) r
  set n := Fintype.card ι
  set I := Nat.card {V : Submodule F2 (Symp ι F2) // Symp.IsIsotropic V ∧ finrank F2 V = r}
  -- pair the `i`-th factor on the right with the factor `r - 1 - i` on the left
  have hrefl : ∏ i ∈ range r, (2 ^ (i + 1) - 1) = ∏ i ∈ range r, (2 ^ (r - i) - 1) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [show r - 1 - i + 1 = r - i by omega]
  have hpos : 0 < ∏ i ∈ range r, (2 ^ (r - i) - 1) := prod_pos fun i hi ↦ by
    rw [mem_range] at hi
    exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hfac : ∀ i ∈ range r, 2 ^ (2 * n - r - i) * (2 ^ (r - i) - 1) ≤ 4 ^ (n - i) - 1 := by
    intro i hi
    rw [mem_range] at hi
    have h4 : (4 : ℕ) ^ (n - i) = 2 ^ (2 * n - r - i) * 2 ^ (r - i) := by
      rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1
      omega
    rw [Nat.mul_sub, mul_one, h4]
    exact Nat.sub_le_sub_left Nat.one_le_two_pow _
  have hprod : (∏ i ∈ range r, 2 ^ (2 * n - r - i)) * ∏ i ∈ range r, (2 ^ (r - i) - 1) ≤
      I * ∏ i ∈ range r, (2 ^ (r - i) - 1) := by
    rw [← hrefl, h, hrefl, ← prod_mul_distrib]
    exact prod_le_prod hfac
  have hI : ∏ i ∈ range r, 2 ^ (2 * n - r - i) ≤ I := Nat.le_of_mul_le_mul_right hprod hpos
  refine le_trans ?_ (Nat.pow_le_pow_left hI 2)
  rw [← prod_pow]
  -- the exponents of `i` and `r - 1 - i` add up to at least `n`
  have hsq : ∏ i ∈ range r, (2 ^ (2 * n - r - i)) ^ 2 =
      ∏ i ∈ range r, (2 ^ (2 * n - r - i) * 2 ^ (2 * n - r - (r - 1 - i))) := by
    rw [prod_pow, sq, prod_mul_distrib,
      prod_range_reflect (fun i ↦ 2 ^ (2 * n - r - i))]
  rw [hsq, pow_mul]
  calc (2 ^ n) ^ r = ∏ _i ∈ range r, 2 ^ n := by rw [prod_const, card_range]
    _ ≤ _ := prod_le_prod fun i hi ↦ by
      rw [mem_range] at hi
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)

end StabCode

namespace CliffordCircuit

open Symp

variable {n : ℕ}

/-- The symplectic matrices of the four local gates on `n` qubits, with the identity. -/
private def gateMatrices (n : ℕ) : Finset (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F2) :=
  univ.image fun g : Option (Fin n ⊕ Fin n ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)) ↦
    match g with
    | none => 1
    | some (.inl j) => hadamardMatrix j
    | some (.inr (.inl j)) => phaseMatrix j
    | some (.inr (.inr (.inl (c, t)))) => cnotMatrix c t
    | some (.inr (.inr (.inr (a, b)))) => czMatrix a b

private theorem card_gateMatrices_le : #(gateMatrices n) ≤ 2 * n ^ 2 + 2 * n + 1 := by
  refine card_image_le.trans (le_of_eq ?_)
  simp only [card_univ, Fintype.card_option, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  ring

private theorem mem_gateMatrices {g : CliffordGate (Fin n)} (hg : g.IsLocal) :
    g.toPauliAut.symplecticMatrix ∈ gateMatrices n := by
  cases g with
  | H j => exact mem_image.2 ⟨some (.inl j), mem_univ _, by
      simp [CliffordGate.toPauliAut, PauliAut.symplecticMatrix_hadamard]⟩
  | S j => exact mem_image.2 ⟨some (.inr (.inl j)), mem_univ _, by
      simp [CliffordGate.toPauliAut, PauliAut.symplecticMatrix_phaseGate]⟩
  | CNOT c t h => exact mem_image.2 ⟨some (.inr (.inr (.inl (c, t)))), mem_univ _, by
      simp [CliffordGate.toPauliAut, PauliAut.symplecticMatrix_cnot]⟩
  | CZ a b h => exact mem_image.2 ⟨some (.inr (.inr (.inr (a, b)))), mem_univ _, by
      simp [CliffordGate.toPauliAut, PauliAut.symplecticMatrix_cz]⟩
  | pauli Q => exact absurd hg id

/-- The symplectic matrices of the circuits of at most `m` local gates form a set of at most
`(2 n² + 2 n + 1) ^ m` elements. -/
theorem card_realizes_le (n m : ℕ) :
    ∃ 𝓜 : Finset (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F2),
      #𝓜 ≤ (2 * n ^ 2 + 2 * n + 1) ^ m ∧ ∀ L, Realizes m L → L ∈ 𝓜 := by
  induction m with
  | zero =>
    refine ⟨{1}, by simp, ?_⟩
    rintro L ⟨C, hC, -, rfl⟩
    rw [Nat.le_zero, List.length_eq_zero_iff] at hC
    subst hC
    simp
  | succ m ih =>
    obtain ⟨𝓜, hcard, hmem⟩ := ih
    refine ⟨image₂ (· * ·) 𝓜 (gateMatrices n), ?_, ?_⟩
    · rw [pow_succ]
      exact card_image₂_le _ _ _ |>.trans (Nat.mul_le_mul hcard card_gateMatrices_le)
    · rintro L ⟨C, hC, hloc, rfl⟩
      cases C with
      | nil =>
        refine mem_image₂.2 ⟨1, hmem 1 (Realizes.one.mono (Nat.zero_le _)), 1, ?_, by simp⟩
        exact mem_image.2 ⟨none, mem_univ _, rfl⟩
      | cons g C =>
        rw [List.length_cons] at hC
        refine mem_image₂.2 ⟨_, hmem _ ⟨C, by omega,
          fun g' hg' ↦ hloc g' (List.mem_cons_of_mem _ hg'), rfl⟩, _,
          mem_gateMatrices (hloc g List.mem_cons_self), ?_⟩
        simp [toPauliAut_cons]

/-- The circuit `C` *encodes the stabilizer code `S`, up to signs, with the ancillas `A`*: `A` has
as many qubits as `S` has independent generators, and `C` carries the operator `Z_a` of each
ancilla, which fixes the initial state `|0⟩` of the ancilla, into the stabilizer of `S` up to a
sign. -/
def EncodesUpToSigns {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CliffordCircuit ι)
    (A : Finset ι) (S : StabCode ι) : Prop :=
  #A = S.rank ∧ ∀ a ∈ A, (toPauliAut C (Pauli.Z a)).toSymp ∈ S.hat

/-- The space spanned by the classes of `Z_a` for `a ∈ A`. -/
private def zSpan {ι : Type*} [DecidableEq ι] (A : Finset ι) : Submodule F2 (Symp ι F2) :=
  Submodule.span F2 (Set.range fun a : A ↦ (Pi.single (Sum.inr a.val) 1 : Symp ι F2))

private theorem finrank_zSpan {ι : Type*} [Finite ι] [DecidableEq ι] (A : Finset ι) :
    finrank F2 (zSpan A) = #A := by
  have := Fintype.ofFinite ι
  have hli : LinearIndependent F2
      (fun a : A ↦ (Pi.single (Sum.inr a.val) 1 : Symp ι F2)) := by
    have h := (Pi.basisFun F2 (ι ⊕ ι)).linearIndependent.comp (fun a : A ↦ Sum.inr a.val)
      (Sum.inr_injective.comp Subtype.val_injective)
    convert h using 1
    funext a
    simp
  rw [zSpan, finrank_span_eq_card hli, Fintype.card_coe]

/-- The class of the stabilizer of a code is determined by the matrix of an encoder and the
position of its ancillas. -/
theorem EncodesUpToSigns.exists_hat_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) :
    ∃ V : Submodule F2 (Symp ι F2), ∀ (C : CliffordCircuit ι) (S : StabCode ι),
      EncodesUpToSigns C A S →
        S.hat = V.map (Matrix.mulVecLin (toPauliAut C).symplecticMatrix) := by
  refine ⟨zSpan A, fun C S ⟨hcard, hmem⟩ ↦ ?_⟩
  have hle : (zSpan A).map (Matrix.mulVecLin (toPauliAut C).symplecticMatrix) ≤ S.hat := by
    rw [zSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    have h := hmem a.val a.property
    rw [Matrix.mulVecLin_apply, PauliAut.symplecticMatrix_mulVec, Pauli.ofSymp_single_inr]
    exact h
  have hinj : Function.Injective
      (Matrix.mulVecLin (toPauliAut C).symplecticMatrix) := by
    rw [Matrix.coe_mulVecLin]
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2
        (SymplecticGroup.symplectic_det (toPauliAut C).symplecticMatrix_mem))
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [← (Submodule.equivMapOfInjective _ hinj (zSpan A)).finrank_eq, finrank_zSpan, hcard]
  rfl

/-- **Counting bound for encoders.** If every stabilizer code with `r` independent generators on
`n` qubits has, up to signs and for some choice of its ancillas, an encoder of at most `m` local
gates, then `2 ^ (n r) ≤ (2 ^ n (2 n² + 2 n + 1) ^ m) ^ 2`. -/
theorem two_pow_le_of_forall_encodes {r m : ℕ} (hr : r ≤ n)
    (h : ∀ S : StabCode (Fin n), S.rank = r → ∃ (C : CliffordCircuit (Fin n)) (A : Finset (Fin n)),
      C.length ≤ m ∧ (∀ g ∈ C, g.IsLocal) ∧ EncodesUpToSigns C A S) :
    2 ^ (n * r) ≤ (2 ^ n * (2 * n ^ 2 + 2 * n + 1) ^ m) ^ 2 := by
  classical
  obtain ⟨𝓜, hcard, hmem⟩ := card_realizes_le n m
  choose V hV using fun A : Finset (Fin n) ↦ EncodesUpToSigns.exists_hat_eq A
  have hle := StabCode.two_pow_mul_le_card_isIsotropic_sq (ι := Fin n) (r := r)
    (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hle
  refine hle.trans (Nat.pow_le_pow_left ?_ 2)
  let f : Finset (Fin n) × 𝓜 → Submodule F2 (Symp (Fin n) F2) :=
    fun p ↦ (V p.1).map (Matrix.mulVecLin p.2.val)
  have hsurj : ∀ W : {W : Submodule F2 (Symp (Fin n) F2) //
      Symp.IsIsotropic W ∧ finrank F2 W = r}, ∃ p, f p = W.val := by
    rintro ⟨W, hW, hWr⟩
    obtain ⟨⟨S, hS⟩⟩ : Nonempty {S : StabCode (Fin n) // S.hat = W} :=
      (Nat.card_pos_iff.1 (by rw [StabCode.card_hat_eq hW]; positivity)).1
    obtain ⟨C, A, hlen, hloc, henc⟩ := h S (by rw [StabCode.rank, hS, hWr])
    refine ⟨(A, ⟨_, hmem _ ⟨C, hlen, hloc, rfl⟩⟩), ?_⟩
    exact (hV A C S henc).symm.trans hS
  choose p hp using hsurj
  have hinj : Function.Injective p := fun W W' hW ↦
    Subtype.ext ((hp W).symm.trans ((congrArg f hW).trans (hp W')))
  calc Nat.card {W : Submodule F2 (Symp (Fin n) F2) // Symp.IsIsotropic W ∧ finrank F2 W = r}
      ≤ Nat.card (Finset (Fin n) × 𝓜) := Nat.card_le_card_of_injective p hinj
    _ = 2 ^ n * #𝓜 := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

/-- **An arbitrary stabilizer code needs `Ω(n² / log n)` gates to encode.** For `n ≥ 8` qubits and
every number `k ≤ n / 2` of encoded qubits there is an `[[n, k]]` stabilizer code such that every
circuit of Hadamard, phase, controlled-NOT and controlled-`Z` gates that encodes it, even up to
signs and with any choice of the ancillas, has at least `n² / (32 log₂ n)` gates (Gottesman,
Section 2.6). -/
theorem exists_stabCode_forall_encoder {k : ℕ} (hn : 8 ≤ n) (hk : 2 * k ≤ n) :
    ∃ S : StabCode (Fin n), S.numLogical = k ∧
      ∀ (C : CliffordCircuit (Fin n)) (A : Finset (Fin n)), (∀ g ∈ C, g.IsLocal) →
        EncodesUpToSigns C A S → (n : ℝ) ^ 2 ≤ 32 * C.length * Real.logb 2 n := by
  classical
  by_contra hcon
  push Not at hcon
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) hn1
  set x : ℝ := (n : ℝ) ^ 2 / (32 * Real.logb 2 n) with hx
  have hx0 : 0 < x := by positivity
  set m := ⌈x⌉₊ - 1 with hm
  have hceil : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
  have hmx : (m : ℝ) < x := by
    rw [← Nat.lt_ceil]
    omega
  have hkey := two_pow_le_of_forall_encodes (n := n) (r := n - k) (m := m) (Nat.sub_le n k)
    fun S hS ↦ by
      have hSk : S.numLogical = k := by
        have := S.rank_add_numLogical
        rw [Fintype.card_fin] at this
        omega
      obtain ⟨C, A, hloc, henc, hlt⟩ := hcon S hSk
      refine ⟨C, A, ?_, hloc, henc⟩
      have hCx : (C.length : ℝ) < x := by
        rw [hx, lt_div_iff₀ (by positivity)]
        linarith
      have := Nat.lt_ceil.2 hCx
      omega
  -- compare exponents of `2`
  have hpoly : 2 * n ^ 2 + 2 * n + 1 ≤ n ^ 4 := by nlinarith [Nat.pow_le_pow_left hn 2]
  have hkey' : (2 : ℝ) ^ (n * (n - k)) ≤ (2 ^ n * ((n : ℝ) ^ 4) ^ m) ^ 2 := by
    have h1 : 2 ^ (n * (n - k)) ≤ (2 ^ n * (n ^ 4) ^ m) ^ 2 :=
      hkey.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpoly m)) 2)
    exact_mod_cast h1
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hkey'
  have hn0 : (0 : ℝ) < n := by positivity
  rw [Real.logb_pow, Real.logb_pow, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
  push_cast [Nat.cast_sub (show k ≤ n by omega)] at hl
  have hmL : (m : ℝ) * Real.logb 2 n < (n : ℝ) ^ 2 / 32 := by
    calc (m : ℝ) * Real.logb 2 n < x * Real.logb 2 n := by gcongr
      _ = (n : ℝ) ^ 2 / 32 := by rw [hx]; field_simp
  have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have h2k : 2 * (k : ℝ) ≤ n := by exact_mod_cast hk
  nlinarith

end CliffordCircuit

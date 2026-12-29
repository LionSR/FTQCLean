/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageAchievability
import FTQCLean.Clifford.Matrix.Gates

/-!
# Clifford storage achievability (`Ω(n / (p log(n/ε)))`) without coherent correction

This file formalizes **Proposition `prop:ach`** of `docs/new-results/bgh-log-clifford.tex`,
strengthening the repetition-code achievability of `DephasingStorageAchievability.lean` by
eliminating the non-Clifford majority-vote correction gate during storage.

At steps `k, 2k, ...` (`k = ⌊1 / (8 p)⌋`), the protocol applies a pure **Clifford circuit**
`synCopyCircuit : CliffordCircuit (Fin n)` consisting solely of Hadamard (`CliffordGate.H`) and
controlled-NOT (`CliffordGate.CNOT`) gates: it conjugates the `L = 2 m + 1` data qubits by `H`,
copies each parity check `c_0 ⊕ c_{j+1}` (`j < 2 m`) into a fresh computational-basis ancilla
via two CNOTs, and conjugates back by `H`. No correction is applied during storage; the code
error accumulates across rounds while dephasing leaves all recorded computational-basis ancillas
untouched. At the end of `T` steps, the decoder reads the recorded syndromes, takes consecutive
differences to recover each round's syndrome, decodes each round to minimum weight, removes the
cumulative error, and decodes the final round with `decChannel`.

## Main results

* `DephasingStorage.synCopyCircuit`: explicit `CliffordCircuit (Fin n)` using only `H` and `CNOT`.
* `DephasingStorage.cliffordMat_synCopyCircuit`: its matrix equals
  `hCodeMat * permMat (synCopyPerm) * hCodeMat`.
* `DephasingStorage.clifford_storage_achievability_exact`: exact fidelity bound
  `1 - ((T / k : ℕ) + 1) * (7 / 16) ^ ((2 * m + 1 : ℝ) / 2)` in `DephasingStorage.storageState`
  with every step unitary `U t = cliffordMat (C t)` for an explicit `C t : CliffordCircuit (Fin n)`
  (Proposition `prop:ach` of `docs/new-results/bgh-log-clifford.tex`).
* `DephasingStorage.clifford_storage_achievability_asymptotic`: asymptotic bound
  `T ≥ (1 / 480) * n / (p * Real.log (n / ε))` using only Clifford circuits during storage.
-/

open Matrix Finset
open scoped Matrix ComplexOrder Kronecker

namespace DephasingStorage

open EntropyFresh

/-! ### Bridge between `CliffordCircuit (Fin n)` and matrices on `Fin (2 ^ n)` -/

section CliffordBridge

/-- Reindexing equivalence `(Fin n → F2) ≃ Fin (2 ^ n)` (definitionally `bitsEquiv n`, typed
over `F2 = ZMod 2` so `Matrix.reindex` composes cleanly with `CliffordCircuit.toMatrix`). -/
def bitsEquivF2 (n : ℕ) : (Fin n → F2) ≃ Fin (2 ^ n) :=
  bitsEquiv n

/-- Unitary matrix on `Fin (2 ^ n)` of a `CliffordCircuit (Fin n)`, reindexed from `Fin n → F2`
via `bitsEquivF2 n`. -/
noncomputable def cliffordMat {n : ℕ} (C : CliffordCircuit (Fin n)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  C.toMatrix.reindex (bitsEquivF2 n) (bitsEquivF2 n)

theorem cliffordMat_nil (n : ℕ) : cliffordMat ([] : CliffordCircuit (Fin n)) = 1 := by
  ext u v
  simp [cliffordMat, CliffordCircuit.toMatrix, Matrix.one_apply]

theorem cliffordMat_cons {n : ℕ} (g : CliffordGate (Fin n)) (C : CliffordCircuit (Fin n)) :
    cliffordMat (g :: C) =
      cliffordMat C * g.toMatrix.reindex (bitsEquivF2 n) (bitsEquivF2 n) := by
  unfold cliffordMat
  rw [CliffordCircuit.toMatrix, Matrix.reindex_mul]

theorem cliffordMat_append {n : ℕ} (C₁ C₂ : CliffordCircuit (Fin n)) :
    cliffordMat (C₁ ++ C₂) = cliffordMat C₂ * cliffordMat C₁ := by
  induction C₁ with
  | nil => simp [cliffordMat_nil]
  | cons g C ih =>
    rw [List.cons_append, cliffordMat_cons, ih, cliffordMat_cons, Matrix.mul_assoc]

theorem cliffordMat_unitary {n : ℕ} (C : CliffordCircuit (Fin n)) :
    (cliffordMat C)ᴴ * cliffordMat C = 1 := by
  have hU := C.toMatrix_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
  unfold cliffordMat
  rw [Matrix.conjTranspose_reindex, ← Matrix.reindex_mul, hU]
  ext u v
  simp [Matrix.one_apply]

/-- Clifford circuit applying Hadamard gates to the first `k` qubits (`0, ..., k - 1`). -/
def hadamardPrefix (n : ℕ) : (k : ℕ) → k ≤ n → CliffordCircuit (Fin n)
  | 0, _ => []
  | k + 1, hk => CliffordGate.H ⟨k, hk⟩ :: hadamardPrefix n k (by omega)

/-- The matrix of `hadamardPrefix n k hk` equals `hCodeMat k n hk`. -/
theorem cliffordMat_hadamardPrefix (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), cliffordMat (hadamardPrefix n k hk) = hCodeMat k n hk
  | 0, hk => by
    rw [hadamardPrefix, cliffordMat_nil]
    ext u v
    obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective u
    obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective v
    have hiff : (∀ i : Fin n, 0 ≤ i.val → x i = y i) ↔ bitsEquiv n x = bitsEquiv n y :=
      ⟨fun h => congrArg (bitsEquiv n) (funext fun i => h i (Nat.zero_le _)),
        fun h i _ => congrFun ((bitsEquiv n).injective h) i⟩
    simp only [hCodeMat, Equiv.symm_apply_apply, Matrix.one_apply, hiff]
    split_ifs <;> simp
  | k + 1, hk => by
    rw [hadamardPrefix, cliffordMat_cons, cliffordMat_hadamardPrefix n k (by omega)]
    ext u v
    obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective u
    obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective v
    rw [Matrix.mul_apply, ← Equiv.sum_comp (bitsEquiv n)]
    have hgate : ∀ z : Fin n → Fin 2,
        (CliffordGate.H ⟨k, hk⟩).toMatrix.reindex (bitsEquivF2 n) (bitsEquivF2 n)
          (bitsEquiv n z) (bitsEquiv n y) =
        if ∀ i : Fin n, i ≠ ⟨k, hk⟩ → z i = y i then
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (if z ⟨k, hk⟩ = 1 ∧ y ⟨k, hk⟩ = 1 then (-1 : ℂ) else 1)
        else 0 := fun z => by
      let zF : Fin n → F2 := z
      let yF : Fin n → F2 := y
      have hsz : (bitsEquivF2 n).symm (bitsEquiv n z) = zF :=
        Equiv.symm_apply_apply (bitsEquiv n) z
      have hsy : (bitsEquivF2 n).symm (bitsEquiv n y) = yF :=
        Equiv.symm_apply_apply (bitsEquiv n) y
      simp only [CliffordGate.toMatrix, Clifford.hadamard, Matrix.reindex_apply,
        Matrix.submatrix_apply, hsz, hsy]
      rw [Qubit.onSite_apply]
      simp only [Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hne : ∀ i : Fin n, i ≠ ⟨k, hk⟩ → zF i = yF i
      · have hne' : ∀ i : Fin n, i ≠ ⟨k, hk⟩ → z i = y i := hne
        rw [ite_eq_left hne, ite_eq_left hne']
        congr 1
        have hbit : ∀ a b : F2, (-1 : ℂ) ^ (ZMod.val a * ZMod.val b) =
            if a = 1 ∧ b = 1 then (-1 : ℂ) else 1 := by
          intro a b
          have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
          have hb : b = 0 ∨ b = 1 := by fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · change (-1 : ℂ) ^ (0 * 0) = if (0 : F2) = 1 ∧ (0 : F2) = 1 then -1 else 1; norm_num
          · change (-1 : ℂ) ^ (0 * 1) = if (0 : F2) = 1 ∧ (1 : F2) = 1 then -1 else 1; norm_num
          · change (-1 : ℂ) ^ (1 * 0) = if (1 : F2) = 1 ∧ (0 : F2) = 1 then -1 else 1; norm_num
          · change (-1 : ℂ) ^ (1 * 1) = if (1 : F2) = 1 ∧ (1 : F2) = 1 then -1 else 1; norm_num
        exact hbit (zF ⟨k, hk⟩) (yF ⟨k, hk⟩)
      · have hne' : ¬∀ i : Fin n, i ≠ ⟨k, hk⟩ → z i = y i := hne
        rw [ite_eq_right hne, ite_eq_right hne']
    simp_rw [hgate]
    simp only [hCodeMat, Equiv.symm_apply_apply]
    let z0 : Fin n → Fin 2 := Function.update y ⟨k, hk⟩ (x ⟨k, hk⟩)
    have hsum : ∑ z : Fin n → Fin 2,
        (if ∀ i : Fin n, k ≤ i.val → x i = z i then
          ((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
            ∏ i : Fin k, if x ⟨i.val, by omega⟩ = 1 ∧ z ⟨i.val, by omega⟩ = 1 then -1 else 1
        else 0) *
        (if ∀ i : Fin n, i ≠ ⟨k, hk⟩ → z i = y i then
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            if z ⟨k, hk⟩ = 1 ∧ y ⟨k, hk⟩ = 1 then (-1 : ℂ) else 1
        else 0) =
      if ∀ i : Fin n, k + 1 ≤ i.val → x i = y i then
        ((Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
          ∏ i : Fin (k + 1),
            if x ⟨i.val, by omega⟩ = 1 ∧ y ⟨i.val, by omega⟩ = 1 then -1 else 1
      else 0 := by
      by_cases htail : ∀ i : Fin n, k + 1 ≤ i.val → x i = y i
      · rw [ite_eq_left htail, Finset.sum_eq_single z0]
        · have hz1 : ∀ i : Fin n, k ≤ i.val → x i = z0 i := fun i hi => by
            by_cases hik : i = ⟨k, hk⟩
            · subst hik; simp [z0]
            · have hi' : k + 1 ≤ i.val := by
                have hne : i.val ≠ k := fun h => hik (Fin.ext h)
                omega
              simp [z0, Function.update_of_ne hik, htail i hi']
          have hz2 : ∀ i : Fin n, i ≠ ⟨k, hk⟩ → z0 i = y i := fun i hi =>
            Function.update_of_ne hi _ _
          rw [ite_eq_left hz1, ite_eq_left hz2]
          have hzk : z0 ⟨k, hk⟩ = x ⟨k, hk⟩ := Function.update_self _ _ _
          have hprod : (∏ i : Fin k,
              if x ⟨i.val, by omega⟩ = 1 ∧ z0 ⟨i.val, by omega⟩ = 1 then (-1 : ℂ) else 1) =
              ∏ i : Fin k,
                if x ⟨i.val, by omega⟩ = 1 ∧ y ⟨i.val, by omega⟩ = 1 then (-1 : ℂ) else 1 := by
            refine Finset.prod_congr rfl fun i _ => ?_
            have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨k, hk⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [hz2 _ hne]
          rw [hprod, hzk, Fin.prod_univ_castSucc]
          have hsqrt : ((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
              ((Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ := by
            rw [← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
            congr 3; push_cast; ring
          calc ((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
                (∏ i : Fin k,
                  if x ⟨i.val, by omega⟩ = 1 ∧ y ⟨i.val, by omega⟩ = 1 then (-1 : ℂ) else 1) *
                (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                  if x ⟨k, hk⟩ = 1 ∧ y ⟨k, hk⟩ = 1 then (-1 : ℂ) else 1)
              = (((Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                ((∏ i : Fin k,
                  if x ⟨i.val, by omega⟩ = 1 ∧ y ⟨i.val, by omega⟩ = 1 then (-1 : ℂ) else 1) *
                  if x ⟨k, hk⟩ = 1 ∧ y ⟨k, hk⟩ = 1 then (-1 : ℂ) else 1) := by ring
            _ = _ := by rw [hsqrt]; rfl
        · intro z _ hzne
          by_cases h1 : ∀ i : Fin n, k ≤ i.val → x i = z i
          · by_cases h2 : ∀ i : Fin n, i ≠ ⟨k, hk⟩ → z i = y i
            · exfalso; apply hzne; funext i
              dsimp only [z0]
              by_cases hik : i = ⟨k, hk⟩
              · subst hik; rw [Function.update_self]; exact (h1 _ le_rfl).symm
              · rw [Function.update_of_ne hik]; exact h2 i hik
            · rw [ite_eq_right h2, mul_zero]
          · rw [ite_eq_right h1, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right htail]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases h1 : ∀ i : Fin n, k ≤ i.val → x i = z i
        · by_cases h2 : ∀ i : Fin n, i ≠ ⟨k, hk⟩ → z i = y i
          · exfalso; apply htail; intro i hi
            have hik : i ≠ ⟨k, hk⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            exact (h1 i (by omega)).trans (h2 i hik)
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    exact hsum

lemma permMat_mul {n : ℕ} (σ₁ σ₂ : (Fin n → Fin 2) ≃ (Fin n → Fin 2)) :
    permMat σ₁ * permMat σ₂ = permMat (σ₂.trans σ₁) := by
  ext u v
  obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective u
  obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective v
  rw [Matrix.mul_apply, ← Equiv.sum_comp (bitsEquiv n)]
  simp only [permMat, Equiv.symm_apply_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (σ₂ y)]
  · simp
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- CNOT permutation equivalence on `Fin n → Fin 2` for `c ≠ t`. -/
def cnotEquiv {n : ℕ} (c t : Fin n) (hct : c ≠ t) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun s := Function.update s t (s t + s c)
  invFun s := Function.update s t (s t + s c)
  left_inv s := by
    funext i
    by_cases hi : i = t
    · subst hi
      simp only [Function.update_self, Function.update_of_ne hct]
      have h2 : ∀ a b : Fin 2, a + b + b = a := by decide
      exact h2 (s i) (s c)
    · simp [Function.update_of_ne hi]
  right_inv s := by
    funext i
    by_cases hi : i = t
    · subst hi
      simp only [Function.update_self, Function.update_of_ne hct]
      have h2 : ∀ a b : Fin 2, a + b + b = a := by decide
      exact h2 (s i) (s c)
    · simp [Function.update_of_ne hi]

lemma cnot_reindex_eq_permMat {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (CliffordGate.CNOT c t hct).toMatrix.reindex (bitsEquivF2 n) (bitsEquivF2 n) =
      permMat (cnotEquiv c t hct) := by
  ext u v
  simp only [CliffordGate.toMatrix, Clifford.cnot, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply, permMat, cnotEquiv, Equiv.coe_fn_mk]
  rfl

lemma fin2_add_eq_xor (a b : Fin 2) :
    a + b = boolToFin2 (xor (fin2ToBool a) (fin2ToBool b)) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Partial syndrome-copying bijection on `Fin n → Fin 2`: XORs `y 0 + y (j + 1)` into ancilla
`off + j` for `j < k` (`k ≤ 2 * m`). -/
def synCopyPartialPerm (m n off k : ℕ) (hL : 2 * m + 1 ≤ off) (hOff : off + k ≤ n)
    (hk : k ≤ 2 * m) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun y i :=
    if h : off ≤ i.val ∧ i.val < off + k then
      y i + y ⟨0, by omega⟩ + y ⟨i.val - off + 1, by omega⟩
    else y i
  invFun y i :=
    if h : off ≤ i.val ∧ i.val < off + k then
      y i + y ⟨0, by omega⟩ + y ⟨i.val - off + 1, by omega⟩
    else y i
  left_inv y := by
    funext i
    have h0 : ¬(off ≤ 0 ∧ 0 < off + k) := by omega
    by_cases hi : off ≤ i.val ∧ i.val < off + k
    · have h1 : ¬(off ≤ i.val - off + 1 ∧ i.val - off + 1 < off + k) := by omega
      simp only [dite_eq_left hi, dite_eq_right h0, dite_eq_right h1]
      have h2 : ∀ a b c : Fin 2, a + b + c + b + c = a := by decide
      exact h2 _ _ _
    · simp only [dite_eq_right hi]
  right_inv y := by
    funext i
    have h0 : ¬(off ≤ 0 ∧ 0 < off + k) := by omega
    by_cases hi : off ≤ i.val ∧ i.val < off + k
    · have h1 : ¬(off ≤ i.val - off + 1 ∧ i.val - off + 1 < off + k) := by omega
      simp only [dite_eq_left hi, dite_eq_right h0, dite_eq_right h1]
      have h2 : ∀ a b c : Fin 2, a + b + c + b + c = a := by decide
      exact h2 _ _ _
    · simp only [dite_eq_right hi]

/-- Full syndrome-copying bijection for all `2 * m` parity checks at offset `off`. -/
def synCopyPerm (m n off : ℕ) (hL : 2 * m + 1 ≤ off) (hOff : off + 2 * m ≤ n) :
    (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
  synCopyPartialPerm m n off (2 * m) hL hOff le_rfl

/-- Pure CNOT circuit copying the first `k` parity checks `y 0 ⊕ y (j + 1)` into ancillas
`off + j` (`j < k`). -/
def synCopyCnotsAux (m n off : ℕ) (hL : 2 * m + 1 ≤ off) :
    (k : ℕ) → off + k ≤ n → k ≤ 2 * m → CliffordCircuit (Fin n)
  | 0, _, _ => []
  | k + 1, hOff, hk =>
    CliffordGate.CNOT ⟨0, by omega⟩ ⟨off + k, by omega⟩ (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega) ::
    CliffordGate.CNOT ⟨k + 1, by omega⟩ ⟨off + k, by omega⟩ (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega) ::
    synCopyCnotsAux m n off hL k (by omega) (by omega)

lemma cliffordMat_synCopyCnotsAux (m n off : ℕ) (hL : 2 * m + 1 ≤ off) :
    ∀ (k : ℕ) (hOff : off + k ≤ n) (hk : k ≤ 2 * m),
      cliffordMat (synCopyCnotsAux m n off hL k hOff hk) =
        permMat (synCopyPartialPerm m n off k hL hOff hk)
  | 0, hOff, hk => by
    rw [synCopyCnotsAux, cliffordMat_nil]
    ext u v
    obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective u
    obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective v
    have hperm : synCopyPartialPerm m n off 0 hL hOff hk y = y := by
      funext i; simp [synCopyPartialPerm]
    simp [permMat, hperm, Matrix.one_apply]
  | k + 1, hOff, hk => by
    rw [synCopyCnotsAux, cliffordMat_cons, cliffordMat_cons,
      cliffordMat_synCopyCnotsAux m n off hL k (by omega) (by omega),
      cnot_reindex_eq_permMat, cnot_reindex_eq_permMat, permMat_mul, permMat_mul]
    congr 1
    ext y i
    simp only [Equiv.trans_apply, cnotEquiv, synCopyPartialPerm, Equiv.coe_fn_mk]
    by_cases hik : i = ⟨off + k, by omega⟩
    · subst hik
      have hne1 : ¬(off ≤ off + k ∧ off + k < off + k) := by omega
      have hne2 : off ≤ off + k ∧ off + k < off + (k + 1) := by omega
      have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨off + k, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hk1 : (⟨k + 1, by omega⟩ : Fin n) ≠ ⟨off + k, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hsub : (⟨off + k - off + 1, by omega⟩ : Fin n) = ⟨k + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [dite_eq_right hne1, dite_eq_left hne2, Function.update_self,
        Function.update_of_ne h0, Function.update_of_ne hk1, hsub]
    · have hlt_iff : (off ≤ i.val ∧ i.val < off + k) ↔ (off ≤ i.val ∧ i.val < off + (k + 1)) := by
        have hne : i.val ≠ off + k := fun h => hik (Fin.ext h)
        omega
      have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨off + k, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      by_cases hi : off ≤ i.val ∧ i.val < off + k
      · have hi' : off ≤ i.val ∧ i.val < off + (k + 1) := hlt_iff.mp hi
        have hk2 : (⟨i.val - off + 1, by omega⟩ : Fin n) ≠ ⟨off + k, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [dite_eq_left hi, dite_eq_left hi', Function.update_of_ne hik,
          Function.update_of_ne h0, Function.update_of_ne hk2]
      · have hi' : ¬(off ≤ i.val ∧ i.val < off + (k + 1)) := mt hlt_iff.mpr hi
        simp only [dite_eq_right hi, dite_eq_right hi', Function.update_of_ne hik]

/-- Pure Clifford circuit (`H` and `CNOT` gates only) that copies all `2 * m` `X`-basis
repetition-code syndromes into fresh computational-basis ancillas at `[off, off + 2 * m)` without
modifying the code qubits (Proposition `prop:ach` of `docs/new-results/bgh-log-clifford.tex`). -/
def synCopyCircuit (m n off : ℕ) (hL : 2 * m + 1 ≤ off) (hOff : off + 2 * m ≤ n) :
    CliffordCircuit (Fin n) :=
  hadamardPrefix n (2 * m + 1) (by omega) ++
    synCopyCnotsAux m n off hL (2 * m) hOff le_rfl ++
    hadamardPrefix n (2 * m + 1) (by omega)

/-- The matrix of `synCopyCircuit` equals `H^{⊗ L} · permMat(synCopyPerm) · H^{⊗ L}`. -/
theorem cliffordMat_synCopyCircuit (m n off : ℕ) (hL : 2 * m + 1 ≤ off) (hOff : off + 2 * m ≤ n) :
    cliffordMat (synCopyCircuit m n off hL hOff) =
      hCodeMat (2 * m + 1) n (by omega) * permMat (synCopyPerm m n off hL hOff) *
        hCodeMat (2 * m + 1) n (by omega) := by
  unfold synCopyCircuit synCopyPerm
  rw [cliffordMat_append, cliffordMat_append, cliffordMat_hadamardPrefix,
    cliffordMat_synCopyCnotsAux, Matrix.mul_assoc]

/-- `synCopyPerm` leaves the code bits untouched and writes `repSyn e` into fresh zero ancillas
at `[off, off + 2 * m)` for BOTH logical branches `b = false` and `b = true`. -/
theorem synCopyPerm_mergeCodeAnc {m n off : ℕ} (hL : 2 * m + 1 ≤ off) (hOff : off + 2 * m ≤ n)
    (e : Fin (2 * m + 1) → Bool)
    {a : Fin n → Fin 2} (ha : ∀ i : Fin n, off ≤ i.val → i.val < off + 2 * m → a i = 0)
    (b : Bool) :
    synCopyPerm m n off hL hOff (mergeCodeAnc (L := 2 * m + 1) (if b then fun i => !e i else e) a) =
      mergeCodeAnc (L := 2 * m + 1) (if b then fun i => !e i else e)
        (writeSyn m n off a (repSyn e)) := by
  let v : Fin (2 * m + 1) → Bool := if b then fun i => !e i else e
  have hsyn : repSyn v = repSyn e := by
    cases b
    · rfl
    · exact repSyn_not e
  funext i
  simp only [synCopyPerm, synCopyPartialPerm, Equiv.coe_fn_mk]
  by_cases hi : off ≤ i.val ∧ i.val < off + 2 * m
  · have hnotL : ¬(i.val < 2 * m + 1) := by omega
    have hai : a i = 0 := ha i hi.1 hi.2
    have h0L : (0 : ℕ) < 2 * m + 1 := by omega
    have h1L : i.val - off + 1 < 2 * m + 1 := by omega
    simp only [dite_eq_left hi, mergeCodeAnc, dite_eq_right hnotL, dite_eq_left h0L,
      dite_eq_left h1L, writeSyn, hai, zero_add]
    rw [fin2_add_eq_xor, fin2ToBool_boolToFin2, fin2ToBool_boolToFin2]
    congr 1
    rw [← hsyn]
    rfl
  · by_cases h1 : i.val < 2 * m + 1
    · simp only [dite_eq_right hi, mergeCodeAnc, dite_eq_left h1]
    · simp only [dite_eq_right hi, mergeCodeAnc, dite_eq_right h1, writeSyn]

/-- Action of the pure Clifford syndrome-copying unitary `cliffordMat (synCopyCircuit ...)` on
any `codeErrMat hLn e a` with fresh zero ancillas at `[off, off + 2 * m)`: preserves the code
error `e` and writes `repSyn e` into `[off, off + 2 * m)`. -/
theorem idTensorMap_synCopyCircuit_codeErrMat {m n off : ℕ} (hL : 2 * m + 1 ≤ off)
    (hOff : off + 2 * m ≤ n) (e : Fin (2 * m + 1) → Bool)
    {a : Fin n → Fin 2} (ha : ∀ i : Fin n, off ≤ i.val → i.val < off + 2 * m → a i = 0) :
    idTensorMap (singleKrausMap (cliffordMat (synCopyCircuit m n off hL hOff)))
        (codeErrMat (by omega : 2 * m + 1 ≤ n) e a) =
      codeErrMat (by omega : 2 * m + 1 ≤ n) e (writeSyn m n off a (repSyn e)) := by
  rw [codeErrMat, codeErrMat, idTensorMap_singleKrausMap_vecMulVec]
  have hvec : (fun p : Fin 2 × Fin (2 ^ n) =>
      (cliffordMat (synCopyCircuit m n off hL hOff) *ᵥ fun b =>
        codeErrVec (by omega : 2 * m + 1 ≤ n) e a (p.fst, b)) p.snd) =
      codeErrVec (by omega : 2 * m + 1 ≤ n) e (writeSyn m n off a (repSyn e)) := by
    funext ⟨b, u⟩
    have hact : ∀ v : Fin (2 * m + 1) → Bool,
        cliffordMat (synCopyCircuit m n off hL hOff) *ᵥ
          (hCodeMat (2 * m + 1) n (by omega) *ᵥ basisKet (mergeCodeAnc v a)) =
          hCodeMat (2 * m + 1) n (by omega) *ᵥ
            basisKet (synCopyPerm m n off hL hOff (mergeCodeAnc v a)) := fun v => by
      rw [cliffordMat_synCopyCircuit, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        hCodeMat_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec, permMat_mulVec_basisKet]
    by_cases hb : b = 0
    · subst hb
      have hfun : (fun x => codeErrVec (by omega : 2 * m + 1 ≤ n) e a (0, x)) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (hCodeMat (2 * m + 1) n (by omega) *ᵥ basisKet (mergeCodeAnc e a)) := by
        funext x; simp [codeErrVec]
      change (cliffordMat (synCopyCircuit m n off hL hOff) *ᵥ
        fun x => codeErrVec (by omega : 2 * m + 1 ≤ n) e a (0, x)) u = _
      rw [hfun, Matrix.mulVec_smul, hact e]
      have h0 := synCopyPerm_mergeCodeAnc hL hOff e ha false
      simp only [Bool.false_eq_true, ↓reduceIte] at h0
      rw [h0]
      simp [codeErrVec]
    · have hb1 : b = 1 := by fin_cases b <;> simp_all
      subst hb1
      have hfun : (fun x => codeErrVec (by omega : 2 * m + 1 ≤ n) e a (1, x)) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (hCodeMat (2 * m + 1) n (by omega) *ᵥ
              basisKet (mergeCodeAnc (fun i => !e i) a)) := by
        funext x; simp [codeErrVec]
      change (cliffordMat (synCopyCircuit m n off hL hOff) *ᵥ
        fun x => codeErrVec (by omega : 2 * m + 1 ≤ n) e a (1, x)) u = _
      rw [hfun, Matrix.mulVec_smul, hact (fun i => !e i)]
      have h1 := synCopyPerm_mergeCodeAnc hL hOff e ha true
      simp only [↓reduceIte] at h1
      rw [h1]
      simp [codeErrVec]
  rw [hvec]

end CliffordBridge

/-! ### Dephasing on `codeErrMat`, cumulative decoder, and round invariant -/

section CliffordDecoding

/-- Action of `id ⊗ Z(e)` on `codeErrMat hL e₀ a`: XORs `e|_L` onto `e₀` and fixes `a`. -/
theorem idTensorMap_zErrorMat_codeErrMat {L n : ℕ} (hL : L ≤ n) (e : Fin n → Bool)
    (e₀ : Fin L → Bool) (a : Fin n → Fin 2) :
    idTensorMap (singleKrausMap (zErrorMat e)) (codeErrMat hL e₀ a) =
      codeErrMat hL (fun i : Fin L => xor (e₀ i) (e ⟨i.val, by omega⟩)) a := by
  rw [codeErrMat, idTensorMap_singleKrausMap_vecMulVec]
  set s := zTailSign L n e a
  have hs : s * star s = 1 := zTailSign_mul_star L n e a
  have h0 := zErrorMat_mulVec_hCodeMat hL e e₀ a
  have h1 := zErrorMat_mulVec_hCodeMat hL e (fun i => !e₀ i) a
  have hnot_xor : (fun i : Fin L => xor (!e₀ i) (e ⟨i.val, by omega⟩)) =
      fun i : Fin L => !(xor (e₀ i) (e ⟨i.val, by omega⟩)) := by
    funext i; cases e₀ i <;> cases e ⟨i.val, by omega⟩ <;> rfl
  have hvec : (fun p : Fin 2 × Fin (2 ^ n) =>
      (zErrorMat e *ᵥ fun b => codeErrVec hL e₀ a (p.fst, b)) p.snd) =
      s • codeErrVec hL (fun i : Fin L => xor (e₀ i) (e ⟨i.val, by omega⟩)) a := by
    funext ⟨b, u⟩
    by_cases hb : b = 0
    · subst hb
      have hfun : (fun x => codeErrVec hL e₀ a (0, x)) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc (L := L) e₀ a)) := by
        funext x; simp [codeErrVec]
      change (zErrorMat e *ᵥ fun x => codeErrVec hL e₀ a (0, x)) u = _
      rw [hfun, Matrix.mulVec_smul, h0]
      simp only [Pi.smul_apply, smul_eq_mul, codeErrVec, ↓reduceIte, s]
      ring
    · have hb1 : b = 1 := by fin_cases b <;> simp_all
      subst hb1
      have hfun : (fun x => codeErrVec hL e₀ a (1, x)) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc (L := L) (fun i => !e₀ i) a)) := by
        funext x; simp [codeErrVec]
      change (zErrorMat e *ᵥ fun x => codeErrVec hL e₀ a (1, x)) u = _
      rw [hfun, Matrix.mulVec_smul, h1, hnot_xor]
      simp only [Pi.smul_apply, smul_eq_mul, codeErrVec, one_ne_zero, ↓reduceIte, s]
      ring
  rw [hvec, codeErrMat]
  set ψ := codeErrVec hL (fun i : Fin L => xor (e₀ i) (e ⟨i.val, by omega⟩)) a
  ext p q
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  calc s * ψ p * (star s * star (ψ q)) = (s * star s) * (ψ p * star (ψ q)) := by ring
    _ = ψ p * star (ψ q) := by rw [hs, one_mul]

/-- Action of `id ⊗ dephN (1 - 2 q) n` on `codeErrMat hL e₀ a`. -/
theorem idTensorMap_dephN_codeErrMat {L n : ℕ} (hL : L ≤ n) (q : ℝ) (e₀ : Fin L → Bool)
    (a : Fin n → Fin 2) :
    idTensorMap (dephN (1 - 2 * q) n) (codeErrMat hL e₀ a) =
      ∑ e : Fin n → Bool, (errProb q e : ℂ) •
        codeErrMat hL (fun i : Fin L => xor (e₀ i) (e ⟨i.val, by omega⟩)) a := by
  have hfun : dephN (1 - 2 * q) n =
      ∑ e : Fin n → Bool, (errProb q e : ℂ) • singleKrausMap (zErrorMat e) := by
    ext X u v
    rw [dephN_eq_sum_zError q n X]
    simp [singleKrausMap_apply]
  rw [hfun]
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [idTensorMap_apply, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := congrFun (congrFun (idTensorMap_zErrorMat_codeErrMat hL e e₀ a) (i, x)) (j, y)
  simp only [idTensorMap_apply] at h
  rw [h]

/-- The `j`-th recorded ancilla syndrome block `[2m + 1 + 2m * j, 2m + 1 + 2m * (j + 1))`. -/
def ancBlock (m n j : ℕ) (hOff : (2 * m + 1) + 2 * m * (j + 1) ≤ n) (a : Fin n → Fin 2) :
    Fin (2 * m) → Bool :=
  ancBits m n ((2 * m + 1) + 2 * m * j) (by
    have : 2 * m * j + 2 * m = 2 * m * (j + 1) := by ring
    omega) a

/-- The most recently recorded syndrome after `r` rounds (`0` if `r = 0`, `ancBlock (r - 1)` if
`r ≥ 1`). -/
def prevSyn (m n : ℕ) :
    (r : ℕ) → (2 * m + 1) + 2 * m * r ≤ n → (Fin n → Fin 2) → Fin (2 * m) → Bool
  | 0, _, _ => fun _ => false
  | r + 1, hOff, a => ancBlock m n r hOff a

/-- Cumulative minimum-weight error reconstructed from the first `r` recorded syndrome blocks
by taking consecutive syndrome differences. -/
def cumulErr (m n : ℕ) :
    (r : ℕ) → (2 * m + 1) + 2 * m * r ≤ n → (Fin n → Fin 2) → Fin (2 * m + 1) → Bool
  | 0, _, _ => fun _ => false
  | r + 1, hOff, a =>
    let prev := prevSyn m n r (by
      have : 2 * m * r ≤ 2 * m * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_succ r)
      omega) a
    let cur := ancBlock m n r hOff a
    let ePrev := cumulErr m n r (by
      have : 2 * m * r ≤ 2 * m * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_succ r)
      omega) a
    fun i => xor (ePrev i) (repMinErr (fun j => xor (cur j) (prev j)) i)

lemma ancBlock_congr_tail {m n j : ℕ} (hOff : (2 * m + 1) + 2 * m * (j + 1) ≤ n)
    {a b : Fin n → Fin 2} (h : ∀ i : Fin n, 2 * m + 1 ≤ i.val → a i = b i) :
    ancBlock m n j hOff a = ancBlock m n j hOff b := by
  funext k
  unfold ancBlock ancBits
  have hlt : (2 * m + 1) + 2 * m * j + k.val < n := by
    have : 2 * m * j + 2 * m = 2 * m * (j + 1) := by ring
    omega
  rw [h ⟨(2 * m + 1) + 2 * m * j + k.val, hlt⟩ (by dsimp; omega)]

lemma prevSyn_congr_tail {m n : ℕ} :
    ∀ (r : ℕ) (hOff : (2 * m + 1) + 2 * m * r ≤ n) {a b : Fin n → Fin 2},
      (∀ i : Fin n, 2 * m + 1 ≤ i.val → a i = b i) →
      prevSyn m n r hOff a = prevSyn m n r hOff b
  | 0, _, _, _, _ => rfl
  | _ + 1, hOff, _, _, h => ancBlock_congr_tail hOff h

lemma cumulErr_congr_tail {m n : ℕ} :
    ∀ (r : ℕ) (hOff : (2 * m + 1) + 2 * m * r ≤ n) {a b : Fin n → Fin 2},
      (∀ i : Fin n, 2 * m + 1 ≤ i.val → a i = b i) →
      cumulErr m n r hOff a = cumulErr m n r hOff b
  | 0, _, _, _, _ => rfl
  | r + 1, hOff, a, b, h => by
    unfold cumulErr
    rw [prevSyn_congr_tail r _ h, ancBlock_congr_tail hOff h, cumulErr_congr_tail r _ h]

lemma ancBlock_writeSyn_lt {m n j r : ℕ} (hjr : j < r)
    (hOffj : (2 * m + 1) + 2 * m * (j + 1) ≤ n) (a : Fin n → Fin 2) (s : Fin (2 * m) → Bool) :
    ancBlock m n j hOffj (writeSyn m n ((2 * m + 1) + 2 * m * r) a s) =
      ancBlock m n j hOffj a := by
  funext k
  unfold ancBlock ancBits writeSyn
  have hle : 2 * m * j + k.val < 2 * m * r := by
    have : 2 * m * (j + 1) ≤ 2 * m * r := Nat.mul_le_mul_left _ hjr
    have : 2 * m * j + 2 * m = 2 * m * (j + 1) := by ring
    omega
  have hnot : ¬((2 * m + 1) + 2 * m * r ≤ (2 * m + 1) + 2 * m * j + k.val ∧
      (2 * m + 1) + 2 * m * j + k.val < (2 * m + 1) + 2 * m * r + 2 * m) := by omega
  simp [hnot]

lemma ancBlock_writeSyn_self {m n r : ℕ} (hOff : (2 * m + 1) + 2 * m * (r + 1) ≤ n)
    (a : Fin n → Fin 2) (s : Fin (2 * m) → Bool) :
    ancBlock m n r hOff (writeSyn m n ((2 * m + 1) + 2 * m * r) a s) = s := by
  funext k
  unfold ancBlock ancBits writeSyn
  have hin : (2 * m + 1) + 2 * m * r ≤ (2 * m + 1) + 2 * m * r + k.val ∧
      (2 * m + 1) + 2 * m * r + k.val < (2 * m + 1) + 2 * m * r + 2 * m := by omega
  simp only [dite_eq_left hin, fin2ToBool_boolToFin2]
  congr 1
  exact Fin.ext (by dsimp; omega)

lemma prevSyn_writeSyn {m n : ℕ} :
    ∀ (r : ℕ) (hOff : (2 * m + 1) + 2 * m * r ≤ n) (a : Fin n → Fin 2) (s : Fin (2 * m) → Bool),
      prevSyn m n r hOff (writeSyn m n ((2 * m + 1) + 2 * m * r) a s) =
        prevSyn m n r hOff a
  | 0, _, _, _ => rfl
  | r + 1, hOff, a, s => ancBlock_writeSyn_lt (Nat.lt_succ_self r) hOff a s

lemma cumulErr_writeSyn_ge {m n : ℕ} :
    ∀ (r r' : ℕ), r ≤ r' → ∀ (hOff : (2 * m + 1) + 2 * m * r ≤ n)
      (a : Fin n → Fin 2) (s : Fin (2 * m) → Bool),
      cumulErr m n r hOff (writeSyn m n ((2 * m + 1) + 2 * m * r') a s) =
        cumulErr m n r hOff a
  | 0, _, _, _, _, _ => rfl
  | r + 1, r', hrr', hOff, a, s => by
    unfold cumulErr
    have hlt : r < r' := by omega
    have hOffr : (2 * m + 1) + 2 * m * r ≤ n := by
      have : 2 * m * r ≤ 2 * m * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_succ r)
      omega
    have hanc : ancBlock m n r hOff (writeSyn m n ((2 * m + 1) + 2 * m * r') a s) =
        ancBlock m n r hOff a := ancBlock_writeSyn_lt hlt hOff a s
    have hprev : prevSyn m n r hOffr (writeSyn m n ((2 * m + 1) + 2 * m * r') a s) =
        prevSyn m n r hOffr a := by
      cases r with
      | zero => rfl
      | succ r0 => exact ancBlock_writeSyn_lt (by omega) hOffr a s
    rw [hanc, hprev, cumulErr_writeSyn_ge r r' (by omega) hOffr a s]

/-- Self-inverse permutation on `Fin n → Fin 2` that XORs the ancilla-reconstructed cumulative
error `cumulErr m n r hOff y` onto the `2 * m + 1` code qubits, leaving all ancillas untouched. -/
def uncorruptPerm (m n r : ℕ) (hOff : (2 * m + 1) + 2 * m * r ≤ n) :
    (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun y i :=
    if hi : i.val < 2 * m + 1 then
      boolToFin2 (xor (fin2ToBool (y i)) (cumulErr m n r hOff y ⟨i.val, hi⟩))
    else y i
  invFun y i :=
    if hi : i.val < 2 * m + 1 then
      boolToFin2 (xor (fin2ToBool (y i)) (cumulErr m n r hOff y ⟨i.val, hi⟩))
    else y i
  left_inv y := by
    have htail : ∀ i : Fin n, 2 * m + 1 ≤ i.val →
        (if hi : i.val < 2 * m + 1 then
          boolToFin2 (xor (fin2ToBool (y i)) (cumulErr m n r hOff y ⟨i.val, hi⟩))
        else y i) = y i := fun i hi => by
      have hnot : ¬(i.val < 2 * m + 1) := by omega
      simp [hnot]
    have hce := cumulErr_congr_tail r hOff htail
    funext i
    dsimp only
    by_cases hi : i.val < 2 * m + 1
    · rw [dite_eq_left hi, dite_eq_left hi, hce, fin2ToBool_boolToFin2]
      have hxor : xor (xor (fin2ToBool (y i)) (cumulErr m n r hOff y ⟨i.val, hi⟩))
          (cumulErr m n r hOff y ⟨i.val, hi⟩) = fin2ToBool (y i) := by
        cases fin2ToBool (y i) <;> cases cumulErr m n r hOff y ⟨i.val, hi⟩ <;> rfl
      rw [hxor, boolToFin2_fin2ToBool]
    · simp [hi]
  right_inv y := by
    have htail : ∀ i : Fin n, 2 * m + 1 ≤ i.val →
        (if hi : i.val < 2 * m + 1 then
          boolToFin2 (xor (fin2ToBool (y i)) (cumulErr m n r hOff y ⟨i.val, hi⟩))
        else y i) = y i := fun i hi => by
      have hnot : ¬(i.val < 2 * m + 1) := by omega
      simp [hnot]
    have hce := cumulErr_congr_tail r hOff htail
    funext i
    dsimp only
    by_cases hi : i.val < 2 * m + 1
    · rw [dite_eq_left hi, dite_eq_left hi, hce, fin2ToBool_boolToFin2]
      have hxor : xor (xor (fin2ToBool (y i)) (cumulErr m n r hOff y ⟨i.val, hi⟩))
          (cumulErr m n r hOff y ⟨i.val, hi⟩) = fin2ToBool (y i) := by
        cases fin2ToBool (y i) <;> cases cumulErr m n r hOff y ⟨i.val, hi⟩ <;> rfl
      rw [hxor, boolToFin2_fin2ToBool]
    · simp [hi]

/-- Unitary `H^{⊗ L} · permMat(uncorruptPerm) · H^{⊗ L}` removing the ancilla-reconstructed
cumulative error before running `decChannel`. -/
noncomputable def uncorruptUnitary (m n r : ℕ) (hOff : (2 * m + 1) + 2 * m * r ≤ n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  hCodeMat (2 * m + 1) n (by omega) * permMat (uncorruptPerm m n r hOff) *
    hCodeMat (2 * m + 1) n (by omega)

theorem uncorruptUnitary_unitary (m n r : ℕ) (hOff : (2 * m + 1) + 2 * m * r ≤ n) :
    (uncorruptUnitary m n r hOff)ᴴ * uncorruptUnitary m n r hOff = 1 := by
  set H := hCodeMat (2 * m + 1) n (by omega)
  set P := permMat (uncorruptPerm m n r hOff)
  have hH : Hᴴ * H = 1 := hCodeMat_unitary (2 * m + 1) n (by omega)
  have hP : Pᴴ * P = 1 := permMat_unitary (uncorruptPerm m n r hOff)
  calc (H * P * H)ᴴ * (H * P * H)
      = Hᴴ * (Pᴴ * ((Hᴴ * H) * (P * H))) := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Hᴴ * ((Pᴴ * P) * H) := by rw [hH, Matrix.one_mul, Matrix.mul_assoc]
    _ = Hᴴ * H := by rw [hP, Matrix.one_mul]
    _ = 1 := hH

/-- Full deferred CPTP decoder for the Clifford storage protocol: removes the cumulative error
reconstructed from the `r` ancilla syndrome blocks, then applies `decChannel`. -/
noncomputable def cliffordDecChannel (m n r : ℕ) (hOff : (2 * m + 1) + 2 * m * r ≤ n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  decChannel m n (by omega) ∘ₗ singleKrausMap (uncorruptUnitary m n r hOff)

theorem isKrausCPTP_cliffordDecChannel (m n r : ℕ) (hOff : (2 * m + 1) + 2 * m * r ≤ n) :
    IsKrausCPTP (cliffordDecChannel m n r hOff) :=
  isKrausCPTP_comp (singleKrausMap_isKrausCPTP _ (uncorruptUnitary_unitary m n r hOff))
    (isKrausCPTP_decChannel m n (by omega))

/-- When `cumulErr m n r hOff a = e₀` and `hammingWeight d ≤ m`, `cliffordDecChannel` decodes
`codeErrMat (e₀ ⊕ d) a` back to `eprMat` with fidelity `1`. -/
theorem idTensorMap_cliffordDecChannel_codeErrMat {m n r : ℕ}
    (hOff : (2 * m + 1) + 2 * m * r ≤ n)
    {e₀ d : Fin (2 * m + 1) → Bool} (hd : hammingWeight d ≤ m)
    {a : Fin n → Fin 2} (ha : cumulErr m n r hOff a = e₀) :
    idTensorMap (cliffordDecChannel m n r hOff)
        (codeErrMat (by omega : 2 * m + 1 ≤ n) (fun i => xor (e₀ i) (d i)) a) =
      eprMat := by
  have hun : idTensorMap (singleKrausMap (uncorruptUnitary m n r hOff))
      (codeErrMat (by omega : 2 * m + 1 ≤ n) (fun i => xor (e₀ i) (d i)) a) =
      codeErrMat (by omega : 2 * m + 1 ≤ n) d a := by
    rw [codeErrMat, codeErrMat, idTensorMap_singleKrausMap_vecMulVec]
    have hperm : ∀ b : Bool,
        uncorruptPerm m n r hOff
          (mergeCodeAnc (L := 2 * m + 1)
            (if b then fun i => !(xor (e₀ i) (d i)) else fun i => xor (e₀ i) (d i)) a) =
        mergeCodeAnc (L := 2 * m + 1) (if b then fun i => !d i else d) a := fun b => by
      have htail : ∀ i : Fin n, 2 * m + 1 ≤ i.val →
          mergeCodeAnc (L := 2 * m + 1)
            (if b then fun i => !(xor (e₀ i) (d i)) else fun i => xor (e₀ i) (d i)) a i = a i :=
        fun i hi => by
          have hnot : ¬(i.val < 2 * m + 1) := by omega
          simp [mergeCodeAnc, hnot]
      have hce := (cumulErr_congr_tail r hOff htail).trans ha
      funext i
      simp only [uncorruptPerm, Equiv.coe_fn_mk, hce]
      by_cases hi : i.val < 2 * m + 1
      · simp only [dite_eq_left hi, mergeCodeAnc, fin2ToBool_boolToFin2]
        congr 1
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          cases e₀ ⟨i.val, hi⟩ <;> cases d ⟨i.val, hi⟩ <;> rfl
      · simp only [dite_eq_right hi, mergeCodeAnc]
    have hvec : (fun p : Fin 2 × Fin (2 ^ n) =>
        (uncorruptUnitary m n r hOff *ᵥ fun b =>
          codeErrVec (by omega : 2 * m + 1 ≤ n) (fun i => xor (e₀ i) (d i)) a (p.fst, b)) p.snd) =
        codeErrVec (by omega : 2 * m + 1 ≤ n) d a := by
      funext ⟨b, u⟩
      have hact : ∀ v : Fin (2 * m + 1) → Bool,
          uncorruptUnitary m n r hOff *ᵥ
            (hCodeMat (2 * m + 1) n (by omega) *ᵥ basisKet (mergeCodeAnc v a)) =
            hCodeMat (2 * m + 1) n (by omega) *ᵥ
              basisKet (uncorruptPerm m n r hOff (mergeCodeAnc v a)) := fun v => by
        rw [uncorruptUnitary, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          hCodeMat_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec, permMat_mulVec_basisKet]
      by_cases hb : b = 0
      · subst hb
        have hfun : (fun x =>
            codeErrVec (by omega : 2 * m + 1 ≤ n) (fun i => xor (e₀ i) (d i)) a (0, x)) =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
              (hCodeMat (2 * m + 1) n (by omega) *ᵥ
                basisKet (mergeCodeAnc (fun i => xor (e₀ i) (d i)) a)) := by
          funext x; simp [codeErrVec]
        change (uncorruptUnitary m n r hOff *ᵥ fun x =>
          codeErrVec (by omega : 2 * m + 1 ≤ n) (fun i => xor (e₀ i) (d i)) a (0, x)) u = _
        rw [hfun, Matrix.mulVec_smul, hact]
        have h0 := hperm false
        simp only [Bool.false_eq_true, ↓reduceIte] at h0
        rw [h0]
        simp [codeErrVec]
      · have hb1 : b = 1 := by fin_cases b <;> simp_all
        subst hb1
        have hfun : (fun x =>
            codeErrVec (by omega : 2 * m + 1 ≤ n) (fun i => xor (e₀ i) (d i)) a (1, x)) =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
              (hCodeMat (2 * m + 1) n (by omega) *ᵥ
                basisKet (mergeCodeAnc (fun i => !(xor (e₀ i) (d i))) a)) := by
          funext x; simp [codeErrVec]
        change (uncorruptUnitary m n r hOff *ᵥ fun x =>
          codeErrVec (by omega : 2 * m + 1 ≤ n) (fun i => xor (e₀ i) (d i)) a (1, x)) u = _
        rw [hfun, Matrix.mulVec_smul, hact]
        have h1 := hperm true
        simp only [↓reduceIte] at h1
        rw [h1]
        simp [codeErrVec]
    rw [hvec]
  rw [cliffordDecChannel, idTensorMap_comp, hun]
  exact idTensorMap_decChannel_codeErrMat (by omega) hd a

/-- Invariant after `r` Clifford syndrome-recording rounds: `ρ` dominates (in PSD order) a
mixture of `codeErrMat e a` of total weight `≥ w`, supported only on pairs `(e, a)` whose
unused ancillas (`≥ 2m + 1 + 2m * r`) are `0`, whose cumulative ancilla decoder recovers `e`,
and whose latest recorded syndrome `prevSyn r a` equals `repSyn e`. -/
def DominatesCliffordMix (m n r : ℕ) (hOff : (2 * m + 1) + 2 * m * r ≤ n) (w : ℝ)
    (ρ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ) : Prop :=
  ∃ μ : (Fin (2 * m + 1) → Bool) × (Fin n → Fin 2) → ℝ,
    (∀ p, 0 ≤ μ p) ∧
    (∀ p, μ p ≠ 0 →
      (∀ i : Fin n, (2 * m + 1) + 2 * m * r ≤ i.val → p.snd i = 0) ∧
      cumulErr m n r hOff p.snd = p.fst ∧
      prevSyn m n r hOff p.snd = repSyn p.fst) ∧
    w ≤ ∑ p, μ p ∧
    (ρ - ∑ p, (μ p : ℂ) • codeErrMat (by omega : 2 * m + 1 ≤ n) p.fst p.snd).PosSemidef

/-- Total probability over all `n`-qubit error patterns whose restriction to the `2 m + 1` code
qubits has weight at most `m` equals `1 - failProb m q`. -/
private theorem sum_good_errProb_full_clifford (m n : ℕ) (hL : 2 * m + 1 ≤ n) (q : ℝ) :
    ∑ e ∈ Finset.univ.filter
        (fun e : Fin n → Bool =>
          hammingWeight (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) ≤ m),
        errProb q e = 1 - failProb m q := by
  let split : (Fin n → Bool) ≃ (Fin (2 * m + 1) → Bool) × (Fin (n - (2 * m + 1)) → Bool) :=
    { toFun := fun e => (fun i => e ⟨i.val, by omega⟩, fun j => e ⟨2 * m + 1 + j.val, by omega⟩)
      invFun := fun p i =>
        if h : i.val < 2 * m + 1 then p.fst ⟨i.val, h⟩
        else p.snd ⟨i.val - (2 * m + 1), by omega⟩
      left_inv := fun e => by
        funext i
        by_cases h : i.val < 2 * m + 1
        · simp [h]
        · simp only [dite_eq_right h]
          congr 1; ext; dsimp; omega
      right_inv := fun ⟨e₁, e₂⟩ => Prod.ext
        (by funext i; simp only [i.isLt, ↓reduceDIte])
        (by
          funext j
          have hn : ¬(2 * m + 1 + j.val < 2 * m + 1) := by omega
          simp only [dite_eq_right hn]
          congr 1; ext; dsimp; omega) }
  have herr_split : ∀ p : (Fin (2 * m + 1) → Bool) × (Fin (n - (2 * m + 1)) → Bool),
      errProb q (split.symm p) = errProb q p.fst * errProb q p.snd := fun ⟨e₁, e₂⟩ => by
    rw [errProb, errProb, errProb, ← Finset.prod_mul_prod_compl
      (Finset.univ.filter fun i : Fin n => i.val < 2 * m + 1)]
    congr 1
    · let emb : Fin (2 * m + 1) ↪ Fin n :=
        ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hS : Finset.univ.filter (fun i : Fin n => i.val < 2 * m + 1) =
          Finset.univ.map emb := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        exact ⟨fun h => ⟨⟨i.val, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
      rw [hS, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => by
        change (if split.symm (e₁, e₂) ⟨i.val, by omega⟩ then q else 1 - q) = _
        simp only [split, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
    · let emb : Fin (n - (2 * m + 1)) ↪ Fin n :=
        ⟨fun j => ⟨2 * m + 1 + j.val, by omega⟩,
          fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hSc : (Finset.univ.filter fun i : Fin n => i.val < 2 * m + 1)ᶜ =
          Finset.univ.map emb := by
        ext i; simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          Finset.mem_map, emb]
        constructor
        · intro h
          refine ⟨⟨i.val - (2 * m + 1), by omega⟩, ?_⟩
          apply Fin.ext; change 2 * m + 1 + (i.val - (2 * m + 1)) = i.val; omega
        · rintro ⟨j, hj⟩
          have hval : 2 * m + 1 + j.val = i.val := congrArg Fin.val hj
          omega
      rw [hSc, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ => by
        have hn : ¬(2 * m + 1 + j.val < 2 * m + 1) := by omega
        change (if split.symm (e₁, e₂) ⟨2 * m + 1 + j.val, by omega⟩ then q else 1 - q) = _
        simp only [split, Equiv.coe_fn_symm_mk, dite_eq_right hn, Nat.add_sub_cancel_left]
  have hsum_eq :
      ∑ e ∈ Finset.univ.filter
          (fun e : Fin n → Bool =>
            hammingWeight (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) ≤ m),
          errProb q e =
        ∑ p ∈ (Finset.univ.filter fun e₁ : Fin (2 * m + 1) → Bool => hammingWeight e₁ ≤ m) ×ˢ
          (Finset.univ : Finset (Fin (n - (2 * m + 1)) → Bool)), errProb q (split.symm p) := by
    refine Finset.sum_nbij' (fun e => split e) (fun p => split.symm p) ?_ ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp [split, he]
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfun : (fun i : Fin (2 * m + 1) => split.symm p ⟨i.val, by omega⟩) = p.fst := by
        funext i; simp only [split, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
      rwa [hfun]
    · intro e _; exact split.symm_apply_apply e
    · intro p _; exact split.apply_symm_apply p
    · intro e _; rw [split.symm_apply_apply]
  rw [hsum_eq]
  simp_rw [herr_split]
  rw [Finset.sum_product]
  simp only [← Finset.mul_sum, sum_errProb, mul_one, sum_good_errProb]

/-- One Clifford round (`dephN (1 - 2 q)` followed by `synCopyCircuit`) preserves
`DominatesCliffordMix` while advancing `r → r + 1` and multiplying `w` by `1 - failProb m q`. -/
theorem dominatesCliffordMix_round {m n r : ℕ}
    (hOff' : (2 * m + 1) + 2 * m * (r + 1) ≤ n)
    {q w : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    {ρ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ}
    (hρ : DominatesCliffordMix m n r (by
      have : 2 * m * r ≤ 2 * m * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_succ r)
      omega) w ρ) :
    let off := (2 * m + 1) + 2 * m * r
    have hOff : off + 2 * m ≤ n := by
      have : 2 * m * r + 2 * m = 2 * m * (r + 1) := by ring
      omega
    DominatesCliffordMix m n (r + 1) hOff' (w * (1 - failProb m q))
      (idTensorMap (singleKrausMap (cliffordMat (synCopyCircuit m n off (by omega) hOff)))
        (idTensorMap (dephN (1 - 2 * q) n) ρ)) := by
  intro off hOff
  have hLn : 2 * m + 1 ≤ n := by omega
  have hOffr : (2 * m + 1) + 2 * m * r ≤ n := by omega
  obtain ⟨μ, hμ0, hμsupp, hμw, hpsd⟩ := hρ
  let good : Finset (Fin n → Bool) :=
    Finset.univ.filter fun e => hammingWeight (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) ≤ m
  let f : ((Fin (2 * m + 1) → Bool) × (Fin n → Fin 2)) × (Fin n → Bool) →
      (Fin (2 * m + 1) → Bool) × (Fin n → Fin 2) := fun ⟨⟨e₀, a⟩, e⟩ =>
    let e₁ : Fin (2 * m + 1) → Bool := fun i => xor (e₀ i) (e ⟨i.val, by omega⟩)
    (e₁, writeSyn m n off a (repSyn e₁))
  let μ' : (Fin (2 * m + 1) → Bool) × (Fin n → Fin 2) → ℝ := fun q' =>
    ∑ x ∈ (Finset.univ ×ˢ good).filter (fun x => f x = q'), μ x.fst * errProb q x.snd
  have hμ'0 : ∀ q', 0 ≤ μ' q' := fun q' =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ0 x.fst) (errProb_nonneg hq0 (by linarith) x.snd)
  have hμ'supp : ∀ q', μ' q' ≠ 0 →
      (∀ i : Fin n, (2 * m + 1) + 2 * m * (r + 1) ≤ i.val → q'.snd i = 0) ∧
      cumulErr m n (r + 1) hOff' q'.snd = q'.fst ∧
      prevSyn m n (r + 1) hOff' q'.snd = repSyn q'.fst := by
    intro q' hq'
    have hex : ∃ x ∈ (Finset.univ ×ˢ good).filter (fun x => f x = q'),
        μ x.fst * errProb q x.snd ≠ 0 := by
      by_contra hall; push Not at hall
      exact hq' (Finset.sum_eq_zero hall)
    obtain ⟨⟨⟨e₀, a⟩, e⟩, hx, hne⟩ := hex
    obtain ⟨hmem, hfeq⟩ := Finset.mem_filter.mp hx
    have hμe : μ (e₀, a) ≠ 0 := left_ne_zero_of_mul hne
    have hge : hammingWeight (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) ≤ m :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
    obtain ⟨ha0, hce0, hps0⟩ := hμsupp (e₀, a) hμe
    subst hfeq
    set d : Fin (2 * m + 1) → Bool := fun i => e ⟨i.val, by omega⟩
    set e₁ : Fin (2 * m + 1) → Bool := fun i => xor (e₀ i) (d i)
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hnot : ¬(off ≤ i.val ∧ i.val < off + 2 * m) := by
        have : 2 * m * r + 2 * m = 2 * m * (r + 1) := by ring
        omega
      simp only [f, writeSyn, dite_eq_right hnot]
      exact ha0 i (by
        have : 2 * m * r ≤ 2 * m * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_succ r)
        omega)
    · unfold cumulErr
      dsimp only [f, off]
      rw [prevSyn_writeSyn r hOffr a (repSyn e₁), ancBlock_writeSyn_self hOff' a (repSyn e₁),
        cumulErr_writeSyn_ge r r le_rfl hOffr a (repSyn e₁), hps0, hce0]
      have hdiff : (fun j => xor (repSyn e₁ j) (repSyn e₀ j)) = repSyn d := by
        have hx : repSyn e₁ = fun j => xor (repSyn e₀ j) (repSyn d j) := repSyn_xor e₀ d
        funext j; rw [hx]; dsimp only; cases repSyn e₀ j <;> cases repSyn d j <;> rfl
      rw [hdiff, repMinErr_repSyn hge]
    · exact ancBlock_writeSyn_self hOff' a (repSyn e₁)
  have hgood_sum : ∑ e ∈ good, errProb q e = 1 - failProb m q :=
    sum_good_errProb_full_clifford m n hLn q
  have hμ'w : w * (1 - failProb m q) ≤ ∑ q', μ' q' := by
    have htot : ∑ q', μ' q' = ∑ x ∈ Finset.univ ×ˢ good, μ x.fst * errProb q x.snd := by
      simp only [μ']
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
    rw [htot, Finset.sum_product]
    simp only [← Finset.mul_sum, hgood_sum, ← Finset.sum_mul]
    have hfail_le : failProb m q ≤ 1 := by
      rw [failProb]
      calc ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * m + 1) → Bool => m < hammingWeight e),
              errProb q e
          ≤ ∑ e : Fin (2 * m + 1) → Bool, errProb q e :=
            Finset.sum_le_univ_sum_of_nonneg (fun e => errProb_nonneg hq0 (by linarith) e)
        _ = 1 := sum_errProb q
    exact mul_le_mul_of_nonneg_right hμw (by linarith)
  refine ⟨μ', hμ'0, hμ'supp, hμ'w, ?_⟩
  let U := singleKrausMap (cliffordMat (synCopyCircuit m n off (by omega) hOff))
  let T := U ∘ₗ dephN (1 - 2 * q) n
  have hT : IsKrausCPTP T :=
    isKrausCPTP_comp (isKrausCPTP_dephN (by linarith) (by linarith) n)
      (singleKrausMap_isKrausCPTP _ (cliffordMat_unitary _))
  have h1 : (idTensorMap T (ρ - ∑ p, (μ p : ℂ) • codeErrMat hLn p.fst p.snd)).PosSemidef :=
    (idTensorMapLM_isKrausCPTP (δ := Fin 2) hT).map_posSemidef hpsd
  have hmap_sub : idTensorMap T (ρ - ∑ p, (μ p : ℂ) • codeErrMat hLn p.fst p.snd) =
      idTensorMap U (idTensorMap (dephN (1 - 2 * q) n) ρ) -
        ∑ p, (μ p : ℂ) • idTensorMap T (codeErrMat hLn p.fst p.snd) := by
    change idTensorMapLM T (ρ - ∑ p, (μ p : ℂ) • codeErrMat hLn p.fst p.snd) = _
    rw [map_sub, map_sum, idTensorMapLM_apply, idTensorMap_comp]
    congr 1
    refine Finset.sum_congr rfl fun p _ => by rw [map_smul]; rfl
  rw [hmap_sub] at h1
  have hterm_expand : ∀ p : (Fin (2 * m + 1) → Bool) × (Fin n → Fin 2),
      idTensorMap T (codeErrMat hLn p.fst p.snd) =
        ∑ e : Fin n → Bool, (errProb q e : ℂ) •
          idTensorMap U (codeErrMat hLn
            (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) := fun p => by
    rw [idTensorMap_comp, idTensorMap_dephN_codeErrMat]
    change idTensorMapLM U _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => by rw [map_smul]; rfl
  have hbad_psd :
      (∑ p, (μ p : ℂ) • idTensorMap T (codeErrMat hLn p.fst p.snd) -
        ∑ q', (μ' q' : ℂ) • codeErrMat hLn q'.fst q'.snd).PosSemidef := by
    have hgood_eq : ∑ q', (μ' q' : ℂ) • codeErrMat hLn q'.fst q'.snd =
        ∑ p, ∑ e ∈ good, ((μ p * errProb q e : ℝ) : ℂ) •
          idTensorMap U (codeErrMat hLn
            (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) := by
      have h1' : ∑ q', (μ' q' : ℂ) • codeErrMat hLn q'.fst q'.snd =
          ∑ x ∈ Finset.univ ×ˢ good,
            ((μ x.fst * errProb q x.snd : ℝ) : ℂ) • codeErrMat hLn (f x).fst (f x).snd := by
        simp only [μ', Complex.ofReal_sum, Finset.sum_smul]
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [h1', Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hμp : μ p = 0
      · simp [hμp]
      · have ha0 : ∀ i : Fin n, off ≤ i.val → i.val < off + 2 * m → p.snd i = 0 := fun i hi _ =>
          (hμsupp p hμp).1 i hi
        rw [show U = singleKrausMap (cliffordMat (synCopyCircuit m n off (by omega) hOff)) from rfl,
          idTensorMap_synCopyCircuit_codeErrMat (by omega) hOff _ ha0]
    rw [hgood_eq]
    have hdiff_eq :
        ∑ p, (μ p : ℂ) • idTensorMap T (codeErrMat hLn p.fst p.snd) -
          ∑ p, ∑ e ∈ good, ((μ p * errProb q e : ℝ) : ℂ) •
            idTensorMap U (codeErrMat hLn
              (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) =
        ∑ p, ∑ e ∈ goodᶜ, ((μ p * errProb q e : ℝ) : ℂ) •
          idTensorMap U (codeErrMat hLn
            (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hterm_expand p, Finset.smul_sum, ← Finset.sum_add_sum_compl good]
      have hEq1 : ∑ e ∈ good, (μ p : ℂ) • (errProb q e : ℂ) •
            idTensorMap U (codeErrMat hLn
              (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) =
          ∑ e ∈ good, ((μ p * errProb q e : ℝ) : ℂ) •
            idTensorMap U (codeErrMat hLn
              (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) :=
        Finset.sum_congr rfl fun e _ => by rw [smul_smul, Complex.ofReal_mul]
      rw [hEq1, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun e _ => by rw [smul_smul, Complex.ofReal_mul]
    rw [hdiff_eq]
    refine Matrix.posSemidef_sum _ fun p _ => Matrix.posSemidef_sum _ fun e _ => ?_
    have hcoeff : 0 ≤ μ p * errProb q e :=
      mul_nonneg (hμ0 p) (errProb_nonneg hq0 (by linarith) e)
    have hUcp := idTensorMapLM_isKrausCPTP (δ := Fin 2)
      (singleKrausMap_isKrausCPTP (cliffordMat (synCopyCircuit m n off (by omega) hOff))
        (cliffordMat_unitary (synCopyCircuit m n off (by omega) hOff)))
    have hpsd_e := hUcp.map_posSemidef
      (codeErrMat_posSemidef hLn
        (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd)
    have hsm : ((μ p * errProb q e : ℝ) : ℂ) •
          idTensorMap U (codeErrMat hLn
            (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) =
        (μ p * errProb q e) •
          idTensorMap U (codeErrMat hLn
            (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact hpsd_e.smul hcoeff
  have htotal : idTensorMap U (idTensorMap (dephN (1 - 2 * q) n) ρ) -
        ∑ q', (μ' q' : ℂ) • codeErrMat hLn q'.fst q'.snd =
      (idTensorMap U (idTensorMap (dephN (1 - 2 * q) n) ρ) -
        ∑ p, (μ p : ℂ) • idTensorMap T (codeErrMat hLn p.fst p.snd)) +
      (∑ p, (μ p : ℂ) • idTensorMap T (codeErrMat hLn p.fst p.snd) -
        ∑ q', (μ' q' : ℂ) • codeErrMat hLn q'.fst q'.snd) := by
    abel
  rw [htotal]
  exact h1.add hbad_psd

/-- Final decoding step from `DominatesCliffordMix`: after one final noise layer `dephN (1 - 2 q)`
and `cliffordDecChannel`, the entanglement fidelity to `eprVec` is at least
`w * (1 - failProb m q)`. -/
theorem fidelity_cliffordDecChannel_dephN_ge {m n r : ℕ}
    (hOff : (2 * m + 1) + 2 * m * r ≤ n) {q w : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    {ρ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ}
    (hρ : DominatesCliffordMix m n r hOff w ρ) :
    w * (1 - failProb m q) ≤
      (star eprVec ⬝ᵥ
        (idTensorMap (cliffordDecChannel m n r hOff)
          (idTensorMap (dephN (1 - 2 * q) n) ρ) *ᵥ eprVec)).re := by
  have hLn : 2 * m + 1 ≤ n := by omega
  obtain ⟨μ, hμ0, hμsupp, hμw, hpsd⟩ := hρ
  let good : Finset (Fin n → Bool) :=
    Finset.univ.filter fun e => hammingWeight (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) ≤ m
  let D := cliffordDecChannel m n r hOff
  let T := D ∘ₗ dephN (1 - 2 * q) n
  have hT : IsKrausCPTP T :=
    isKrausCPTP_comp (isKrausCPTP_dephN (by linarith) (by linarith) n)
      (isKrausCPTP_cliffordDecChannel m n r hOff)
  have h1 : (idTensorMap T (ρ - ∑ p, (μ p : ℂ) • codeErrMat hLn p.fst p.snd)).PosSemidef :=
    (idTensorMapLM_isKrausCPTP (δ := Fin 2) hT).map_posSemidef hpsd
  have hgood_sum : ∑ e ∈ good, errProb q e = 1 - failProb m q :=
    sum_good_errProb_full_clifford m n hLn q
  have hdec_ge :
      (idTensorMap D (idTensorMap (dephN (1 - 2 * q) n) ρ) -
        (((∑ p, μ p) * (1 - failProb m q) : ℝ) : ℂ) • eprMat).PosSemidef := by
    have hmap_sub : idTensorMap T (ρ - ∑ p, (μ p : ℂ) • codeErrMat hLn p.fst p.snd) =
        idTensorMap D (idTensorMap (dephN (1 - 2 * q) n) ρ) -
          ∑ p, (μ p : ℂ) • idTensorMap T (codeErrMat hLn p.fst p.snd) := by
      change idTensorMapLM T (ρ - ∑ p, (μ p : ℂ) • codeErrMat hLn p.fst p.snd) = _
      rw [map_sub, map_sum, idTensorMapLM_apply, idTensorMap_comp]
      congr 1
      refine Finset.sum_congr rfl fun p _ => by rw [map_smul]; rfl
    rw [hmap_sub] at h1
    have hT_expand : ∀ p : (Fin (2 * m + 1) → Bool) × (Fin n → Fin 2),
        idTensorMap T (codeErrMat hLn p.fst p.snd) =
          ∑ e : Fin n → Bool, (errProb q e : ℂ) •
            idTensorMap D (codeErrMat hLn
              (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) := fun p => by
      rw [idTensorMap_comp, idTensorMap_dephN_codeErrMat]
      change idTensorMapLM D _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => by rw [map_smul]; rfl
    have hbad :
        (∑ p, (μ p : ℂ) • idTensorMap T (codeErrMat hLn p.fst p.snd) -
          (((∑ p, μ p) * (1 - failProb m q) : ℝ) : ℂ) • eprMat).PosSemidef := by
      have hgood_eq :
          (((∑ p, μ p) * (1 - failProb m q) : ℝ) : ℂ) • eprMat =
            ∑ p, ∑ e ∈ good, ((μ p * errProb q e : ℝ) : ℂ) •
              idTensorMap D (codeErrMat hLn
                (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) := by
        rw [← hgood_sum, Finset.sum_mul, Complex.ofReal_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun e he => ?_
        by_cases hμp : μ p = 0
        · simp [hμp]
        · have hge : hammingWeight (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) ≤ m :=
            (Finset.mem_filter.mp he).2
          have hce : cumulErr m n r hOff p.snd = p.fst := (hμsupp p hμp).2.1
          rw [show D = cliffordDecChannel m n r hOff from rfl,
            idTensorMap_cliffordDecChannel_codeErrMat hOff hge hce]
      rw [hgood_eq]
      have hdiff :
          ∑ p, (μ p : ℂ) • idTensorMap T (codeErrMat hLn p.fst p.snd) -
            ∑ p, ∑ e ∈ good, ((μ p * errProb q e : ℝ) : ℂ) •
              idTensorMap D (codeErrMat hLn
                (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) =
          ∑ p, ∑ e ∈ goodᶜ, ((μ p * errProb q e : ℝ) : ℂ) •
            idTensorMap D (codeErrMat hLn
              (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hT_expand p, Finset.smul_sum, ← Finset.sum_add_sum_compl good]
        have hEq1 : ∑ e ∈ good, (μ p : ℂ) • (errProb q e : ℂ) •
              idTensorMap D (codeErrMat hLn
                (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) =
            ∑ e ∈ good, ((μ p * errProb q e : ℝ) : ℂ) •
              idTensorMap D (codeErrMat hLn
                (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) :=
          Finset.sum_congr rfl fun e _ => by rw [smul_smul, Complex.ofReal_mul]
        rw [hEq1, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun e _ => by rw [smul_smul, Complex.ofReal_mul]
      rw [hdiff]
      refine Matrix.posSemidef_sum _ fun p _ => Matrix.posSemidef_sum _ fun e _ => ?_
      have hcoeff : 0 ≤ μ p * errProb q e :=
        mul_nonneg (hμ0 p) (errProb_nonneg hq0 (by linarith) e)
      have hDcp := idTensorMapLM_isKrausCPTP (δ := Fin 2)
        (isKrausCPTP_cliffordDecChannel m n r hOff)
      have hpsd_e := hDcp.map_posSemidef
        (codeErrMat_posSemidef hLn
          (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd)
      have hsm : ((μ p * errProb q e : ℝ) : ℂ) •
            idTensorMap D (codeErrMat hLn
              (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) =
          (μ p * errProb q e) •
            idTensorMap D (codeErrMat hLn
              (fun i : Fin (2 * m + 1) => xor (p.fst i) (e ⟨i.val, by omega⟩)) p.snd) := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]
      exact hpsd_e.smul hcoeff
    have htotal : idTensorMap D (idTensorMap (dephN (1 - 2 * q) n) ρ) -
          (((∑ p, μ p) * (1 - failProb m q) : ℝ) : ℂ) • eprMat =
        (idTensorMap D (idTensorMap (dephN (1 - 2 * q) n) ρ) -
          ∑ p, (μ p : ℂ) • idTensorMap T (codeErrMat hLn p.fst p.snd)) +
        (∑ p, (μ p : ℂ) • idTensorMap T (codeErrMat hLn p.fst p.snd) -
          (((∑ p, μ p) * (1 - failProb m q) : ℝ) : ℂ) • eprMat) := by
      abel
    rw [htotal]
    exact h1.add hbad
  have hquad : 0 ≤ (star eprVec ⬝ᵥ
      ((idTensorMap D (idTensorMap (dephN (1 - 2 * q) n) ρ) -
        (((∑ p, μ p) * (1 - failProb m q) : ℝ) : ℂ) • eprMat) *ᵥ eprVec)).re :=
    (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.1 hdec_ge).2 eprVec)).1
  have hepr_quad : star eprVec ⬝ᵥ (eprMat *ᵥ eprVec) = 1 := by
    have hmul : eprMat *ᵥ eprVec = eprVec := by
      ext i
      rw [eprMat, Matrix.mulVec, dotProduct]
      calc ∑ j : Fin 2 × Fin 2, Matrix.vecMulVec eprVec (star eprVec) i j * eprVec j
          = eprVec i * (star eprVec ⬝ᵥ eprVec) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Matrix.vecMulVec_apply, mul_assoc]
        _ = eprVec i := by rw [eprVec_norm, mul_one]
    rw [hmul, eprVec_norm]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hepr_quad, mul_one, Complex.sub_re, Complex.ofReal_re] at hquad
  have hfail_le : failProb m q ≤ 1 := by
    rw [failProb]
    calc ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * m + 1) → Bool => m < hammingWeight e),
            errProb q e
        ≤ ∑ e : Fin (2 * m + 1) → Bool, errProb q e :=
          Finset.sum_le_univ_sum_of_nonneg (fun e => errProb_nonneg hq0 (by linarith) e)
      _ = 1 := sum_errProb q
  have hmul_le : w * (1 - failProb m q) ≤ (∑ p, μ p) * (1 - failProb m q) :=
    mul_le_mul_of_nonneg_right hμw (by linarith)
  linarith

end CliffordDecoding

/-! ### Main theorems: Clifford achievability (Proposition `prop:ach` of `bgh-log-clifford.tex`) -/

section MainTheorems

private theorem eprMat_fidelity_self_clifford : (star eprVec ⬝ᵥ (eprMat *ᵥ eprVec)).re = 1 := by
  have hmul : eprMat *ᵥ eprVec = eprVec := by
    ext i; rw [eprMat, Matrix.mulVec, dotProduct]
    calc ∑ j, Matrix.vecMulVec eprVec (star eprVec) i j * eprVec j
        = eprVec i * (star eprVec ⬝ᵥ eprVec) := by
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp [Matrix.vecMulVec_apply, mul_assoc]
      _ = eprVec i := by rw [eprVec_norm, mul_one]
  rw [hmul, eprVec_norm, Complex.one_re]

/-- **Proposition `prop:ach` (exact Clifford achievability)**
(`docs/new-results/bgh-log-clifford.tex`): for `0 < p ≤ 1 / 16`, `k = ⌊1 / (8 p)⌋`, odd length
`L = 2 * m + 1` (`m ≥ 1`), and `L + (L - 1) * (T / k) ≤ n`, there exist an encoded stabilizer EPR
initial state `ρ₀`, a sequence of **Clifford circuits** `C : ℕ → CliffordCircuit (Fin n)` (built
solely from `H` and `CNOT`), and a CPTP decoder `Dec` such that with `U t = cliffordMat (C t)`:
`1 - ((T / k : ℕ) + 1) * (7 / 16) ^ ((L : ℝ) / 2) ≤ ⟨Φ⁺, (id ⊗ Dec)(ρ_T) Φ⁺⟩`. -/
theorem clifford_storage_achievability_exact {p : ℝ} (hp0 : 0 < p) (hp16 : p ≤ 1 / 16)
    {m n T : ℕ} (hm : 1 ≤ m)
    (hn : (2 * m + 1) + 2 * m * (T / Nat.floor (1 / (8 * p))) ≤ n) :
    let k := Nat.floor (1 / (8 * p))
    ∃ (ρ₀ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
      (C : ℕ → CliffordCircuit (Fin n))
      (Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧
      partialTraceRight ρ₀ = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsKrausCPTP Dec ∧
      1 - (((T / k : ℕ) : ℝ) + 1) * (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) ≤
        (star eprVec ⬝ᵥ
          (idTensorMap Dec
            (storageState (fun _ => 1 - 2 * p) (fun t => cliffordMat (C t)) ρ₀ T) *ᵥ
              eprVec)).re := by
  intro k
  have hk_ge2 : 2 ≤ k := by
    refine Nat.le_floor ?_
    rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    linarith
  have hk_pos : 0 < k := by omega
  have hkp : (k : ℝ) * p ≤ 1 / 8 := by
    have hfl : (k : ℝ) ≤ 1 / (8 * p) := Nat.floor_le (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hfl hp0.le
    rw [div_mul_eq_mul_div, one_mul, div_eq_mul_inv, mul_inv, ← mul_assoc,
      mul_comm p (8 : ℝ)⁻¹, mul_assoc, mul_inv_cancel₀ hp0.ne', mul_one] at h1
    linarith
  have hLn : 2 * m + 1 ≤ n := by omega
  let R := T / k
  have hhn : (2 * m + 1) + 2 * m * R ≤ n := hn
  let ρ₀ := codeMat hLn (fun _ => 0)
  let C : ℕ → CliffordCircuit (Fin n) := fun t =>
    if h : 0 < t ∧ t % k = 0 ∧ t / k - 1 < R then
      synCopyCircuit m n ((2 * m + 1) + 2 * m * (t / k - 1))
        (by omega) (by
          have hr : t / k - 1 + 1 ≤ R := by omega
          have hmul : 2 * m * (t / k - 1 + 1) ≤ 2 * m * R := Nat.mul_le_mul_left _ hr
          have hdist : 2 * m * (t / k - 1) + 2 * m = 2 * m * (t / k - 1 + 1) := by ring
          omega)
    else []
  let U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun t => cliffordMat (C t)
  set c := 1 - 2 * p
  set α := (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · refine ⟨ρ₀, C, decChannel m n hLn, codeErrMat_posSemidef hLn _ _, codeErrMat_trace hLn _ _,
      partialTraceRight_codeErrMat hLn (by omega) _ _, isKrausCPTP_decChannel m n hLn, ?_⟩
    have hdec0 : idTensorMap (decChannel m n hLn) ρ₀ = eprMat :=
      idTensorMap_decChannel_codeErrMat hLn (by simp [hammingWeight]) (fun _ => 0)
    simp only [storageState, hdec0, eprMat_fidelity_self_clifford, Nat.zero_div, Nat.cast_zero,
      zero_add, one_mul]
    linarith
  · let R_in := (T - 1) / k
    let rem := (T - 1) % k + 1
    have hR_in_le : R_in ≤ R := Nat.div_le_div_right (by omega)
    have hrem_pos : 1 ≤ rem := by omega
    have hrem_le : rem ≤ k := by have := Nat.mod_lt (T - 1) hk_pos; omega
    have hT_eq : T = R_in * k + rem := by
      have hdm := Nat.div_add_mod (T - 1) k
      have hmul : k * ((T - 1) / k) = R_in * k := mul_comm k ((T - 1) / k)
      change T = R_in * k + ((T - 1) % k + 1)
      omega
    have hOff_in : (2 * m + 1) + 2 * m * R_in ≤ n := by
      have : 2 * m * R_in ≤ 2 * m * R := Nat.mul_le_mul_left _ hR_in_le
      omega
    let Dec := cliffordDecChannel m n R_in hOff_in
    refine ⟨ρ₀, C, Dec, codeErrMat_posSemidef hLn _ _, codeErrMat_trace hLn _ _,
      partialTraceRight_codeErrMat hLn (by omega) _ _,
      isKrausCPTP_cliffordDecChannel m n R_in hOff_in, ?_⟩
    have hU0 : U 0 = 1 := by simp [U, C, cliffordMat_nil]
    have hU_mid : ∀ r d, 1 ≤ d → d < k → U (r * k + d) = 1 := fun r d hd1 hdk => by
      have hmod : (r * k + d) % k ≠ 0 := by
        rw [mul_comm r k, Nat.mul_add_mod, Nat.mod_eq_of_lt hdk]
        exact Nat.ne_of_gt hd1
      simp only [U, C, hmod, false_and, and_false, ↓reduceDIte, cliffordMat_nil]
    have hsyn_eq : ∀ off₁ off₂ (h1 : 2 * m + 1 ≤ off₁) (h2 : off₁ + 2 * m ≤ n)
        (h1' : 2 * m + 1 ≤ off₂) (h2' : off₂ + 2 * m ≤ n), off₁ = off₂ →
        synCopyCircuit m n off₁ h1 h2 = synCopyCircuit m n off₂ h1' h2' := by
      rintro off _ h1 h2 h1' h2' rfl; rfl
    have hU_step : ∀ r (hr : r < R),
        U ((r + 1) * k) = cliffordMat (synCopyCircuit m n ((2 * m + 1) + 2 * m * r)
          (by omega) (by
            have hmul : 2 * m * (r + 1) ≤ 2 * m * R := Nat.mul_le_mul_left _ (by omega)
            have hdist : 2 * m * r + 2 * m = 2 * m * (r + 1) := by ring
            omega)) := fun r hr => by
      have hpos : 0 < (r + 1) * k := Nat.mul_pos (by omega) hk_pos
      have hmod : ((r + 1) * k) % k = 0 := Nat.mul_mod_left (r + 1) k
      have hdiv : ((r + 1) * k) / k = r + 1 := Nat.mul_div_cancel (r + 1) hk_pos
      have hcond : 0 < (r + 1) * k ∧ ((r + 1) * k) % k = 0 ∧ ((r + 1) * k) / k - 1 < R := by
        refine ⟨hpos, hmod, ?_⟩; omega
      simp only [U, C, dite_eq_left hcond]
      exact congrArg cliffordMat (hsyn_eq _ _ _ _ _ _ (by rw [hdiv]; simp))
    have hblock_d : ∀ r d, 1 ≤ d → d ≤ k →
        storageState (fun _ => c) U ρ₀ (r * k + d) =
          idTensorMap (dephN (c ^ d) n)
            (idTensorMap (singleKrausMap (U (r * k)))
              (storageState (fun _ => c) U ρ₀ (r * k))) := by
      intro r d hd1 hdk
      induction d with
      | zero => omega
      | succ d ih =>
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · simp [storageState, pow_one]
        · have hprev := ih hdpos (by omega)
          rw [show r * k + (d + 1) = (r * k + d) + 1 by omega, storageState, hU_mid r d hdpos
            (by omega), hprev]
          have h1 : singleKrausMap (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = LinearMap.id := by
            apply LinearMap.ext; intro X; simp [singleKrausMap_apply]
          rw [h1, idTensorMap_id, ← idTensorMap_comp]
          have hcomp : dephN c n ∘ₗ dephN (c ^ d) n = dephN (c ^ (d + 1)) n := by
            apply LinearMap.ext; intro X; rw [LinearMap.comp_apply, dephN_comp, pow_succ']
          rw [hcomp]
    have hinv : ∀ r (hr : r ≤ R_in),
        DominatesCliffordMix m n r (by
          have : 2 * m * r ≤ 2 * m * R_in := Nat.mul_le_mul_left _ hr
          omega) ((1 - α) ^ r)
          (idTensorMap (singleKrausMap (U (r * k)))
            (storageState (fun _ => c) U ρ₀ (r * k))) := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [zero_mul, hU0, storageState, pow_zero]
        have h1 : singleKrausMap (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = LinearMap.id := by
          apply LinearMap.ext; intro X; simp [singleKrausMap_apply]
        rw [h1, idTensorMap_id]
        refine ⟨fun p => if p = (fun _ => false, fun _ => 0) then 1 else 0,
          fun p => by dsimp only; split_ifs <;> norm_num,
          fun p hp => by
            have h0 : p = (fun _ => false, fun _ => 0) := by
              by_contra hne; exact hp (ite_eq_right hne)
            subst h0
            refine ⟨fun _ _ => rfl, rfl, ?_⟩
            funext j; simp [prevSyn, repSyn],
          by simp, ?_⟩
        have hsum : ∑ p : (Fin (2 * m + 1) → Bool) × (Fin n → Fin 2),
              (((if p = (fun _ => false, fun _ => 0) then 1 else 0) : ℝ) : ℂ) •
                codeErrMat hLn p.fst p.snd = ρ₀ := by
          rw [Finset.sum_eq_single (fun _ => false, fun _ => 0)]
          · simp [ρ₀, codeMat]
          · intro p _ hp; simp [hp]
          · simp
        rw [hsum, sub_self]
        exact Matrix.PosSemidef.zero
      | succ r ih =>
        intro hr
        have hr_lt_R : r < R := by omega
        have hprev := ih (by omega)
        have hstep_eq : storageState (fun _ => c) U ρ₀ ((r + 1) * k) =
            idTensorMap (dephN (c ^ k) n)
              (idTensorMap (singleKrausMap (U (r * k)))
                (storageState (fun _ => c) U ρ₀ (r * k))) := by
          rw [show (r + 1) * k = r * k + k by ring]
          exact hblock_d r k hk_pos le_rfl
        rw [hstep_eq, hU_step r hr_lt_R]
        obtain ⟨hq0, hq1, hqkp, hck⟩ := iterated_deph_rate hp0.le (by linarith) k
        set q := (1 - c ^ k) / 2
        have hq8 : q ≤ 1 / 8 := by linarith
        have hfail : failProb m q ≤ α := failProb_le_seven_sixteenths m hq0 hq8
        have hck' : c ^ k = 1 - 2 * q := by linarith
        rw [hck']
        have hOff_next : (2 * m + 1) + 2 * m * (r + 1) ≤ n := by
          have : 2 * m * (r + 1) ≤ 2 * m * R_in := Nat.mul_le_mul_left _ hr
          omega
        have hround := dominatesCliffordMix_round hOff_next hq0 hq1 hprev
        obtain ⟨μ, hμ0, hμsupp, hμw, hpsd⟩ := hround
        refine ⟨μ, hμ0, hμsupp, ?_, hpsd⟩
        have hle : (1 - α) ^ (r + 1) ≤ (1 - α) ^ r * (1 - failProb m q) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) r)
        exact hle.trans hμw
    have hfinal := hinv R_in le_rfl
    change 1 - ((R : ℝ) + 1) * α ≤ (star eprVec ⬝ᵥ
      (idTensorMap Dec (storageState (fun _ => c) U ρ₀ T) *ᵥ eprVec)).re
    rw [hT_eq, hblock_d R_in rem hrem_pos hrem_le]
    obtain ⟨hq0, hq1, hqrp, hcr⟩ := iterated_deph_rate hp0.le (by linarith) rem
    set q_rem := (1 - c ^ rem) / 2
    have hqr8 : q_rem ≤ 1 / 8 := by
      have hremR : (rem : ℝ) ≤ k := by exact_mod_cast hrem_le
      have hmul : (rem : ℝ) * p ≤ (k : ℝ) * p := mul_le_mul_of_nonneg_right hremR hp0.le
      linarith
    have hfail_rem : failProb m q_rem ≤ α := failProb_le_seven_sixteenths m hq0 hqr8
    have hcr' : c ^ rem = 1 - 2 * q_rem := by linarith
    rw [hcr']
    have hfid := fidelity_cliffordDecChannel_dephN_ge hOff_in hq0 hq1 hfinal
    have hpow_le : (1 - α) ^ (R + 1) ≤ (1 - α) ^ R_in * (1 - failProb m q_rem) := by
      have h1 : (1 - α) ^ (R + 1) ≤ (1 - α) ^ (R_in + 1) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      have h2 : (1 - α) ^ (R_in + 1) ≤ (1 - α) ^ R_in * (1 - failProb m q_rem) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) R_in)
      exact h1.trans h2
    have hbern : 1 - ((R : ℝ) + 1) * α ≤ (1 - α) ^ (R + 1) := by
      have h := one_add_mul_le_pow (a := -α) (by linarith : (-2 : ℝ) ≤ -α) (R + 1)
      rw [← sub_eq_add_neg] at h
      push_cast at h
      linarith
    exact hbern.trans (hpow_le.trans hfid)

private theorem two_thirds_lt_log_16_7 : (2 / 3 : ℝ) < Real.log (16 / 7) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 2 < (2 : ℝ) ^ (3 : ℕ) := by
    have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hsq]; nlinarith
  have hlog2 := Real.log_lt_log (Real.exp_pos 2) h2
  rw [Real.log_exp, Real.log_pow] at hlog2
  norm_num at hlog2
  have hlt : Real.log 2 < Real.log (16 / 7) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- **Proposition `prop:ach` (asymptotic Clifford achievability)**
(`docs/new-results/bgh-log-clifford.tex`): for `0 < p ≤ 1 / 16`, `0 < ε < 1`, and every `n : ℕ`
with `4 ≤ n` and `20 * Real.log (n / ε) ≤ n`, there exists a pure Clifford storage protocol
(`U t = cliffordMat (C t)` for `C t : CliffordCircuit (Fin n)`) storing half an EPR pair with
entanglement fidelity at least `1 - ε` for `T ≥ (1 / 480) * n / (p * Real.log (n / ε))` steps. -/
theorem clifford_storage_achievability_asymptotic {p ε : ℝ} (hp0 : 0 < p) (hp16 : p ≤ 1 / 16)
    (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ} (hn4 : 4 ≤ n)
    (hnlog : 20 * Real.log ((n : ℝ) / ε) ≤ n) :
    ∃ (T : ℕ) (ρ₀ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
      (C : ℕ → CliffordCircuit (Fin n))
      (Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      (1 / 480 : ℝ) * n / (p * Real.log ((n : ℝ) / ε)) ≤ T ∧
      ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧
      partialTraceRight ρ₀ = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsKrausCPTP Dec ∧
      1 - ε ≤ (star eprVec ⬝ᵥ
        (idTensorMap Dec
          (storageState (fun _ => 1 - 2 * p) (fun t => cliffordMat (C t)) ρ₀ T) *ᵥ eprVec)).re := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hlog_pos : 4 / 3 < Real.log ((n : ℝ) / ε) := by
    have h4lt : (4 : ℝ) < (n : ℝ) / ε := by rw [lt_div_iff₀ hε0]; nlinarith
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
      have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have he0 : 0 < Real.exp 1 := Real.exp_pos 1
      have h2 : Real.exp 2 < (2 : ℝ) ^ (3 : ℕ) := by
        have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [hsq]; nlinarith
      have hl := Real.log_lt_log (Real.exp_pos 2) h2
      rw [Real.log_exp, Real.log_pow] at hl; norm_num at hl; linarith
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlt := Real.log_lt_log (by norm_num) h4lt
    linarith
  let m : ℕ := Nat.ceil (3 * Real.log (((n : ℝ) + 1) / ε) / 2) + 1
  let L : ℕ := 2 * m + 1
  have hm1 : 1 ≤ m := by omega
  have hlog_n1 : Real.log (((n : ℝ) + 1) / ε) ≤ 2 * Real.log ((n : ℝ) / ε) := by
    have hle : ((n : ℝ) + 1) / ε ≤ 2 * ((n : ℝ) / ε) := by
      rw [div_le_iff₀ hε0, mul_div_assoc', div_mul_cancel₀ _ hε0.ne']; linarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have hlog2_lt : Real.log 2 < Real.log ((n : ℝ) / ε) := by
      refine Real.log_lt_log (by norm_num) ?_; rw [lt_div_iff₀ hε0]; nlinarith
    linarith
  have hL_le : (L : ℝ) ≤ 10 * Real.log ((n : ℝ) / ε) := by
    have hceil : (Nat.ceil (3 * Real.log (((n : ℝ) + 1) / ε) / 2) : ℝ) <
        3 * Real.log (((n : ℝ) + 1) / ε) / 2 + 1 :=
      Nat.ceil_lt_add_one (by
        have : 1 ≤ ((n : ℝ) + 1) / ε := by rw [one_le_div hε0]; linarith
        have := Real.log_nonneg this
        linarith)
    have hLm : (L : ℝ) = 2 * (Nat.ceil (3 * Real.log (((n : ℝ) + 1) / ε) / 2) : ℝ) + 3 := by
      simp only [L, m]; push_cast; ring
    linarith
  have h2L_le_n : 2 * L ≤ n := by
    have : (2 * L : ℝ) ≤ n := by linarith
    exact_mod_cast this
  let k := Nat.floor (1 / (8 * p))
  have hk_ge2 : 2 ≤ k := by
    refine Nat.le_floor ?_
    rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]; linarith
  have hk_pos : 0 < k := by omega
  let R := n / L - 1
  let T := k * R
  have hTR : T / k = R := Nat.mul_div_cancel_left R hk_pos
  have hq_ge2 : 2 ≤ n / L := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  have hn_req : (2 * m + 1) + 2 * m * (T / k) ≤ n := by
    rw [hTR]
    have h1 : (2 * m + 1) + 2 * m * R ≤ L * (R + 1) := by simp only [L]; nlinarith
    have h2 : L * (R + 1) = L * (n / L) := by congr 1; omega
    exact h1.trans (h2 ▸ Nat.mul_div_le n L)
  obtain ⟨ρ₀, C, Dec, hpsd, htr, hR0, hDec, hfid⟩ :=
    clifford_storage_achievability_exact hp0 hp16 hm1 hn_req
  refine ⟨T, ρ₀, C, Dec, ?_, hpsd, htr, hR0, hDec, ?_⟩
  · have hk_lower : 1 / (16 * p) ≤ (k : ℝ) := by
      have hgt : 1 / (8 * p) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
      have h16 : 1 ≤ 1 / (16 * p) := by rw [one_le_div (by positivity)]; linarith
      have hhalf : 1 / (8 * p) - 1 / (16 * p) = 1 / (16 * p) := by field_simp; ring
      linarith
    have hR_lower : (n : ℝ) / (3 * (L : ℝ)) ≤ (R : ℝ) := by
      have hlt : n < L * (n / L + 1) := by
        have := Nat.lt_div_mul_add (a := n) (b := L) (by omega); linarith
      have h3 : n / L + 1 ≤ 3 * R := by omega
      have hle : n ≤ 3 * L * R := by nlinarith
      have hleR : (n : ℝ) ≤ 3 * (L : ℝ) * (R : ℝ) := by exact_mod_cast hle
      rw [div_le_iff₀ (by positivity)]; linarith
    have hT_eq : (T : ℝ) = (k : ℝ) * (R : ℝ) := by simp [T]
    rw [hT_eq]
    have hLpos : (0 : ℝ) < L := by positivity
    calc (1 / 480 : ℝ) * n / (p * Real.log ((n : ℝ) / ε))
        = (1 / (16 * p)) * ((n : ℝ) / (3 * (10 * Real.log ((n : ℝ) / ε)))) := by
            field_simp; ring
      _ ≤ (1 / (16 * p)) * ((n : ℝ) / (3 * (L : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ ≤ (k : ℝ) * (R : ℝ) := mul_le_mul hk_lower hR_lower (by positivity) (by positivity)
  · have hR1_le : ((T / k : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : T / k ≤ n := by rw [hTR]; exact (Nat.sub_le _ _).trans (Nat.div_le_self n L)
      have : ((T / k : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have hL_ge : 3 * Real.log (((n : ℝ) + 1) / ε) / 2 ≤ ((L : ℝ) / 2) := by
      have hceil := Nat.le_ceil (3 * Real.log (((n : ℝ) + 1) / ε) / 2)
      have hLm : (L : ℝ) = 2 * (Nat.ceil (3 * Real.log (((n : ℝ) + 1) / ε) / 2) : ℝ) + 3 := by
        simp only [L, m]; push_cast; ring
      linarith
    have hpow_le : (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) ≤ ε / ((n : ℝ) + 1) := by
      have hlog167 := two_thirds_lt_log_16_7
      have hlog_neg : Real.log (7 / 16) = -Real.log (16 / 7) := by
        rw [← Real.log_inv]; norm_num
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7 / 16), hlog_neg]
      have hexp : Real.log (((n : ℝ) + 1) / ε) ≤
          Real.log (16 / 7) * (((2 * m + 1 : ℕ) : ℝ) / 2) := by
        have hlog_nn : 0 ≤ Real.log (((n : ℝ) + 1) / ε) :=
          Real.log_nonneg (by rw [one_le_div hε0]; linarith)
        have hL' : ((2 * m + 1 : ℕ) : ℝ) / 2 = (L : ℝ) / 2 := rfl
        rw [hL']; nlinarith
      have h1 : Real.exp (-(Real.log (16 / 7) * (((2 * m + 1 : ℕ) : ℝ) / 2))) ≤
          Real.exp (-Real.log (((n : ℝ) + 1) / ε)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-Real.log (((n : ℝ) + 1) / ε)) = ε / ((n : ℝ) + 1) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [h2] at h1
      have heq : -Real.log (16 / 7) * (((2 * m + 1 : ℕ) : ℝ) / 2) =
          -(Real.log (16 / 7) * (((2 * m + 1 : ℕ) : ℝ) / 2)) := by ring
      rwa [heq]
    have hmul_le : (((T / k : ℕ) : ℝ) + 1) * (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) ≤ ε := by
      calc (((T / k : ℕ) : ℝ) + 1) * (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2)
          ≤ ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) :=
            mul_le_mul hR1_le hpow_le (by positivity) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    linarith

end MainTheorems

end DephasingStorage

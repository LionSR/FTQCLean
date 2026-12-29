/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageGeneralExtra
import FTQCLean.FT.Assumptions.DephasingStorageCliffordExtra

/-!
# Quantum stabilizer frame reduction for Clifford storage protocols (Theorem `thm:frame`)

This file formalizes the quantum density-matrix frame reduction of **Theorem `thm:frame`(a), (b),
(c), (f)** in `docs/new-results/bgh-log-clifford.tex` (with parts (d) and (e) proved in
`DephasingStorageCliffordExtra.lean`), connecting `DephasingStorage.storageState` directly to the
classical frame process `DephasingStorageClifford.runSteps`, Bayes error `lam`, and Shannon
entropy `shannonEntropy`.

Given `r ≤ n + 1` pairwise commuting Hermitian involutive generators `G : Fin r → M_RC n` on one
reference qubit `R` (`Fin 2`) and `n` code qubits `C` (`Fin (2 ^ n)`), the frame projectors are
`stabProj G s = ∏_{i : Fin r} ½ (1 + (-1)^{s i} G i)` and the normalized frame states are
`stabState r n G s = 2^{-(n + 1 - r)} stabProj G s`.

## Main results

* `DephasingStorageGeneral.stabProj_isHermitian`, `stabProj_mul_same`, `stabProj_mul_ne`,
  `sum_stabProj`, `stabProj_trace_eq_of_traceless`: the frame projectors form an orthogonal
  resolution of the identity of common rank `2 ^ (n + 1 - r)` whenever all nontrivial generator
  products are traceless.
* `DephasingStorageGeneral.idTensorMap_singleKrausMap_frameMix`,
  `idTensorMap_dephN_frameMix`, `storageState_frameMix`: **Theorem `thm:frame`(a)** — under any
  sequence of unitaries `U_τ` on `C` (which conjugate the generators) and independent `Z`-dephasing
  `dephN (1 - 2 * p) n`, a stabilizer frame mixture evolves as
  `ρ_τ = ∑ s, P_τ(s) • ρ_τ^(s)` with `P_τ = runSteps p τ M P₀`.
* `DephasingStorageGeneral.stateEntropy_frameMix`: **Theorem `thm:frame`(a),(f)** —
  `stateEntropy (frameMix r n G P) = (n + 1 - r) * log 2 + shannonEntropy P`.
* `DephasingStorageGeneral.onRef_comm_conj_unitary`, `onRef_pY_sign`, `onRef_conj_stabState`:
  **Theorem `thm:frame`(b)** — the logical shifts `t_X, t_Y, t_Z` are invariant under all unitaries
  on `C`, satisfy `t_Y = t_X + t_Z`, and `P_R ρ_τ^(s) P_R = ρ_τ^(s + t_P)`.
* `DephasingStorageGeneral.lam_le_one_sub_bellFidelity_frameMix`: **Theorem `thm:frame`(c)** — for
  every Kraus CPTP decoder `Dec` and every reference Pauli `V ∈ {pX, pY, pZ}`,
  `lam t_V P ≤ 1 - bellFidelity (idTensorMap Dec (frameMix r n G P))`.
* `DephasingStorageGeneral.sum_shannonEntropy_frameMix_budget`: **Theorem `thm:frame`(f)** —
  `∑ τ < T, (H(P_{τ+1}) - H(P_τ)) ≤ r * log 2 - H(P₀) = (n + 1) * log 2 - S(ρ₀)`.
-/

open Matrix Finset
open scoped Matrix ComplexOrder Kronecker

namespace DephasingStorageGeneral

open DephasingStorage EntropyFresh DephasingStorageClifford

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp [zmod2_val_one]
  · simp [zmod2_val_one]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11]; simp [zmod2_val_one]

private def finSuccEquiv (r : ℕ) : ZMod 2 × (Fin r → ZMod 2) ≃ (Fin (r + 1) → ZMod 2) where
  toFun p := Fin.cons p.fst p.snd
  invFun s := (s 0, fun i => s i.succ)
  left_inv p := by ext <;> simp
  right_inv s := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

private lemma list_map_finRange_sum {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ j : Fin n, f j :=
  (Fin.sum_univ_def f).symm

/-! ### Stabilizer frame projectors and algebraic identities -/

section StabProj

/-- Single-generator sign projector `½ (1 + (-1)^b G)`. -/
noncomputable def signProj {α : Type*} [DecidableEq α] (A : Matrix α α ℂ) (b : ZMod 2) :
    Matrix α α ℂ :=
  (2 : ℂ)⁻¹ • (1 + (-1 : ℂ) ^ b.val • A)

lemma signProj_herm {α : Type*} [DecidableEq α] {A : Matrix α α ℂ} (hA : Aᴴ = A) (b : ZMod 2) :
    (signProj A b)ᴴ = signProj A b := by
  unfold signProj
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hA]
  have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
  have h1 : star ((-1 : ℂ) ^ b.val) = (-1 : ℂ) ^ b.val := by
    rw [star_pow]; simp
  rw [h2, h1]

lemma signProj_add_zero_one {α : Type*} [DecidableEq α] (A : Matrix α α ℂ) :
    signProj A 0 + signProj A 1 = 1 := by
  unfold signProj
  rw [zmod2_val_zero, zmod2_val_one, pow_zero, pow_one, one_smul, neg_one_smul, ← smul_add]
  have h : (1 + A) + (1 + -A) = (2 : ℂ) • (1 : Matrix α α ℂ) := by
    ext i j; simp; ring
  rw [h, smul_smul]; norm_num

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A family `G : Fin r → Matrix α α ℂ` of pairwise commuting Hermitian involutions. -/
def IsCommHermInvol {r : ℕ} (G : Fin r → Matrix α α ℂ) : Prop :=
  (∀ i, (G i)ᴴ = G i) ∧ (∀ i, G i * G i = 1) ∧ (∀ i j, G i * G j = G j * G i)

lemma signProj_mul_signProj {A : Matrix α α ℂ} (hsq : A * A = 1) (b₁ b₂ : ZMod 2) :
    signProj A b₁ * signProj A b₂ = if b₁ = b₂ then signProj A b₁ else 0 := by
  unfold signProj
  rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
  · simp only [↓reduceIte, zmod2_val_zero, pow_zero, one_smul, smul_mul_smul_comm,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsq]
    have h2 : (1 + A) + (A + 1) = (2 : ℂ) • (1 + A) := by
      ext i j; simp; ring
    rw [h2, smul_smul]; norm_num
  · have hne : (0 : ZMod 2) ≠ 1 := by decide
    simp only [ite_eq_right hne, zmod2_val_zero, zmod2_val_one, pow_zero, pow_one, one_smul,
      neg_one_smul, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_neg, hsq]
    ext i j; simp; ring
  · have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp only [ite_eq_right hne, zmod2_val_zero, zmod2_val_one, pow_zero, pow_one, one_smul,
      neg_one_smul, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, hsq]
    ext i j; simp
  · simp only [↓reduceIte, zmod2_val_one, pow_one, neg_one_smul, smul_mul_smul_comm,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg,
      Matrix.neg_mul, hsq]
    ext i j; simp; ring

lemma signProj_comm {A B : Matrix α α ℂ} (hAB : A * B = B * A) (a b : ZMod 2) :
    signProj A a * signProj B b = signProj B b * signProj A a := by
  unfold signProj
  rw [smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, hAB]
  rw [mul_comm ((-1 : ℂ) ^ a.val) ((-1 : ℂ) ^ b.val)]
  abel

lemma signProj_conj_unitary {A W : Matrix α α ℂ} (hW : W * Wᴴ = 1) (b : ZMod 2) :
    W * signProj A b * Wᴴ = signProj (W * A * Wᴴ) b := by
  unfold signProj
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hW,
    Matrix.mul_smul, Matrix.smul_mul]

lemma signProj_conj_sign {A Q : Matrix α α ℂ} (hQ : Q * Q = 1) {a : ZMod 2}
    (hQA : Q * A = (-1 : ℂ) ^ a.val • (A * Q)) (b : ZMod 2) :
    Q * signProj A b * Q = signProj A (b + a) := by
  unfold signProj
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQ,
    Matrix.mul_smul, Matrix.smul_mul, hQA, Matrix.smul_mul, Matrix.mul_assoc, hQ, Matrix.mul_one,
    smul_smul, neg_one_pow_zmod2_add]

/-- Simultaneous syndrome projector `∏_{i : Fin r} ½ (1 + (-1)^{s i} G i)`. -/
noncomputable def stabProj {r : ℕ} (G : Fin r → Matrix α α ℂ) (s : Fin r → ZMod 2) :
    Matrix α α ℂ :=
  ((List.finRange r).map fun i => signProj (G i) (s i)).prod

private lemma list_prod_comm_left {M : Matrix α α ℂ} :
    ∀ {l : List (Matrix α α ℂ)}, (∀ X ∈ l, M * X = X * M) → M * l.prod = l.prod * M
  | [], _ => by simp
  | X :: xs, h => by
    rw [List.prod_cons, ← Matrix.mul_assoc, h X (List.mem_cons_self ..), Matrix.mul_assoc,
      list_prod_comm_left fun Y hY => h Y (List.mem_cons_of_mem _ hY), ← Matrix.mul_assoc]

private lemma list_prod_conjTranspose_comm :
    ∀ {l : List (Matrix α α ℂ)},
      (∀ X ∈ l, Xᴴ = X) → (∀ X ∈ l, ∀ Y ∈ l, X * Y = Y * X) → l.prodᴴ = l.prod
  | [], _, _ => by simp
  | X :: xs, hH, hC => by
    rw [List.prod_cons, conjTranspose_mul, hH X (List.mem_cons_self ..),
      list_prod_conjTranspose_comm
        (fun Y hY => hH Y (List.mem_cons_of_mem _ hY))
        (fun Y hY Z hZ => hC Y (List.mem_cons_of_mem _ hY) Z (List.mem_cons_of_mem _ hZ))]
    exact (list_prod_comm_left fun Y hY =>
      hC X (List.mem_cons_self ..) Y (List.mem_cons_of_mem _ hY)).symm

private lemma list_prod_mul_zipWith_comm :
    ∀ {l₁ l₂ : List (Matrix α α ℂ)}, l₁.length = l₂.length →
      (∀ X ∈ l₁, ∀ Y ∈ l₂, X * Y = Y * X) →
      l₁.prod * l₂.prod = (List.zipWith (· * ·) l₁ l₂).prod
  | [], [], _, _ => by simp
  | X :: xs, Y :: ys, hlen, hC => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.prod_cons, List.prod_cons, List.zipWith_cons_cons, List.prod_cons]
    have hYxs : Y * xs.prod = xs.prod * Y :=
      list_prod_comm_left fun Z hZ =>
        (hC Z (List.mem_cons_of_mem _ hZ) Y (List.mem_cons_self ..)).symm
    calc X * xs.prod * (Y * ys.prod)
        = X * ((xs.prod * Y) * ys.prod) := by simp [Matrix.mul_assoc]
      _ = X * ((Y * xs.prod) * ys.prod) := by rw [hYxs]
      _ = (X * Y) * (xs.prod * ys.prod) := by simp [Matrix.mul_assoc]
      _ = (X * Y) * (List.zipWith (· * ·) xs ys).prod := by
          rw [list_prod_mul_zipWith_comm hlen fun A hA B hB =>
            hC A (List.mem_cons_of_mem _ hA) B (List.mem_cons_of_mem _ hB)]

lemma stabProj_isHermitian {r : ℕ} {G : Fin r → Matrix α α ℂ} (hG : IsCommHermInvol G)
    (s : Fin r → ZMod 2) : (stabProj G s)ᴴ = stabProj G s := by
  unfold stabProj
  refine list_prod_conjTranspose_comm ?_ ?_
  · intro X hX
    rcases List.mem_map.mp hX with ⟨i, _, rfl⟩
    exact signProj_herm (hG.1 i) (s i)
  · intro X hX Y hY
    rcases List.mem_map.mp hX with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hY with ⟨j, _, rfl⟩
    exact signProj_comm (hG.2.2 i j) (s i) (s j)

lemma stabProj_mul {r : ℕ} {G : Fin r → Matrix α α ℂ} (hG : IsCommHermInvol G)
    (s₁ s₂ : Fin r → ZMod 2) :
    stabProj G s₁ * stabProj G s₂ = if s₁ = s₂ then stabProj G s₁ else 0 := by
  unfold stabProj
  rw [list_prod_mul_zipWith_comm (by simp) (by
    intro X hX Y hY
    rcases List.mem_map.mp hX with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hY with ⟨j, _, rfl⟩
    exact signProj_comm (hG.2.2 i j) (s₁ i) (s₂ j))]
  have hzip : List.zipWith (· * ·)
      ((List.finRange r).map fun i => signProj (G i) (s₁ i))
      ((List.finRange r).map fun i => signProj (G i) (s₂ i)) =
      (List.finRange r).map fun i => signProj (G i) (s₁ i) * signProj (G i) (s₂ i) := by
    induction (List.finRange r) with
    | nil => rfl
    | cons i is ih => simp [ih]
  rw [hzip]
  by_cases hs : s₁ = s₂
  · subst hs
    rw [ite_eq_left rfl]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [signProj_mul_signProj (hG.2.1 i), ite_eq_left rfl]
  · rw [ite_eq_right hs]
    obtain ⟨i₀, hi₀⟩ : ∃ i, s₁ i ≠ s₂ i := Function.ne_iff.mp hs
    have h0mem : (0 : Matrix α α ℂ) ∈
        (List.finRange r).map fun i => signProj (G i) (s₁ i) * signProj (G i) (s₂ i) := by
      refine List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, ?_⟩
      rw [signProj_mul_signProj (hG.2.1 i₀), ite_eq_right hi₀]
    exact List.prod_eq_zero h0mem

lemma stabProj_mul_same {r : ℕ} {G : Fin r → Matrix α α ℂ} (hG : IsCommHermInvol G)
    (s : Fin r → ZMod 2) : stabProj G s * stabProj G s = stabProj G s := by
  rw [stabProj_mul hG, ite_eq_left rfl]

lemma stabProj_mul_ne {r : ℕ} {G : Fin r → Matrix α α ℂ} (hG : IsCommHermInvol G)
    {s₁ s₂ : Fin r → ZMod 2} (h : s₁ ≠ s₂) : stabProj G s₁ * stabProj G s₂ = 0 := by
  rw [stabProj_mul hG, ite_eq_right h]

lemma stabProj_posSemidef {r : ℕ} {G : Fin r → Matrix α α ℂ} (hG : IsCommHermInvol G)
    (s : Fin r → ZMod 2) : (stabProj G s).PosSemidef := by
  have h : stabProj G s = (stabProj G s)ᴴ * stabProj G s := by
    rw [stabProj_isHermitian hG, stabProj_mul_same hG]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma stabProj_succ {r : ℕ} (G : Fin (r + 1) → Matrix α α ℂ) (s : Fin (r + 1) → ZMod 2) :
    stabProj G s = signProj (G 0) (s 0) * stabProj (fun i => G i.succ) (fun i => s i.succ) := by
  unfold stabProj
  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  rfl

lemma sum_stabProj : ∀ {r : ℕ} (G : Fin r → Matrix α α ℂ),
    ∑ s : Fin r → ZMod 2, stabProj G s = 1
  | 0, G => by
    have : Unique (Fin 0 → ZMod 2) := inferInstance
    simp [stabProj]
  | r + 1, G => by
    rw [← (finSuccEquiv r).sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ b : ZMod 2, ∀ t : Fin r → ZMod 2,
        stabProj G (finSuccEquiv r (b, t)) =
          signProj (G 0) b * stabProj (fun i => G i.succ) t := fun b t => by
      rw [stabProj_succ]
      rfl
    simp_rw [hsplit, ← Matrix.mul_sum, sum_stabProj, Matrix.mul_one]
    have hZ2 : ∑ b : ZMod 2, signProj (G 0) b = signProj (G 0) 0 + signProj (G 0) 1 := by
      have hfin : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [hfin, Finset.sum_pair (by decide)]
    rw [hZ2, signProj_add_zero_one]

private lemma list_prod_conj_unitary {W : Matrix α α ℂ} (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1) :
    ∀ l : List (Matrix α α ℂ), W * l.prod * Wᴴ = (l.map fun X => W * X * Wᴴ).prod
  | [] => by simp [hW2]
  | X :: xs => by
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← list_prod_conj_unitary hW1 hW2 xs]
    calc W * (X * xs.prod) * Wᴴ
        = (W * X) * (Wᴴ * W) * xs.prod * Wᴴ := by
          rw [hW1, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (W * X * Wᴴ) * (W * xs.prod * Wᴴ) := by simp [Matrix.mul_assoc]

lemma stabProj_conj_unitary {r : ℕ} (G : Fin r → Matrix α α ℂ) (s : Fin r → ZMod 2)
    {W : Matrix α α ℂ} (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1) :
    W * stabProj G s * Wᴴ = stabProj (fun i => W * G i * Wᴴ) s := by
  unfold stabProj
  rw [list_prod_conj_unitary hW1 hW2, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => signProj_conj_unitary hW2 (s i)

lemma stabProj_conj_sign {r : ℕ} (G : Fin r → Matrix α α ℂ) (s a : Fin r → ZMod 2)
    {Q : Matrix α α ℂ} (hQ : Q * Q = 1)
    (hQG : ∀ i, Q * G i = (-1 : ℂ) ^ (a i).val • (G i * Q)) :
    Q * stabProj G s * Q = stabProj G (s + a) := by
  unfold stabProj
  have hlist : ∀ l : List (Fin r),
      Q * (l.map fun i => signProj (G i) (s i)).prod * Q =
        (l.map fun i => signProj (G i) ((s + a) i)).prod := fun l => by
    induction l with
    | nil => simp [hQ]
    | cons i is ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih]
      calc Q * (signProj (G i) (s i) * (is.map fun j => signProj (G j) (s j)).prod) * Q
          = (Q * signProj (G i) (s i) * Q) *
            (Q * (is.map fun j => signProj (G j) (s j)).prod * Q) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q Q, hQ, Matrix.one_mul]
        _ = signProj (G i) ((s + a) i) * (Q * (is.map fun j => signProj (G j) (s j)).prod * Q) := by
              rw [signProj_conj_sign hQ (hQG i)]; rfl
  exact hlist (List.finRange r)

/-- Subset product `∏_{i : a i = 1} G i` in generator order. -/
noncomputable def genProd {r : ℕ} (G : Fin r → Matrix α α ℂ) (a : Fin r → ZMod 2) :
    Matrix α α ℂ :=
  ((List.finRange r).map fun i => if a i = 1 then G i else 1).prod

lemma stabProj_eq_sum_genProd : ∀ {r : ℕ} (G : Fin r → Matrix α α ℂ) (s : Fin r → ZMod 2),
    stabProj G s = ((2 ^ r : ℕ) : ℂ)⁻¹ •
      ∑ a : Fin r → ZMod 2,
        ((-1 : ℂ) ^ (∑ i : Fin r, (a i).val * (s i).val)) • genProd G a
  | 0, G, s => by
    have : Unique (Fin 0 → ZMod 2) := inferInstance
    simp [stabProj, genProd]
  | r + 1, G, s => by
    rw [stabProj_succ, stabProj_eq_sum_genProd (fun i => G i.succ) (fun i => s i.succ)]
    rw [← (finSuccEquiv r).sum_comp, Fintype.sum_prod_type]
    have hZ2 : ∀ f : ZMod 2 → Matrix α α ℂ, ∑ b : ZMod 2, f b = f 0 + f 1 := fun f => by
      have hfin : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [hfin, Finset.sum_pair (by decide)]
    rw [hZ2]
    have hgen0 : ∀ t : Fin r → ZMod 2,
        genProd G (finSuccEquiv r (0, t)) = genProd (fun i => G i.succ) t := fun t => by
      unfold genProd
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      have h0 : finSuccEquiv r (0, t) 0 = 0 := rfl
      have hne : (0 : ZMod 2) ≠ 1 := by decide
      rw [h0, ite_eq_right hne, Matrix.one_mul]
      rfl
    have hgen1 : ∀ t : Fin r → ZMod 2,
        genProd G (finSuccEquiv r (1, t)) = G 0 * genProd (fun i => G i.succ) t := fun t => by
      unfold genProd
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      have h0 : finSuccEquiv r (1, t) 0 = 1 := rfl
      rw [h0, ite_eq_left rfl]
      rfl
    have hexp0 : ∀ t : Fin r → ZMod 2,
        ∑ i : Fin (r + 1), (finSuccEquiv r (0, t) i).val * (s i).val =
          ∑ i : Fin r, (t i).val * (s i.succ).val := fun t => by
      rw [Fin.sum_univ_succ]
      simp [finSuccEquiv]
    have hexp1 : ∀ t : Fin r → ZMod 2,
        ∑ i : Fin (r + 1), (finSuccEquiv r (1, t) i).val * (s i).val =
          (s 0).val + ∑ i : Fin r, (t i).val * (s i.succ).val := fun t => by
      rw [Fin.sum_univ_succ]
      simp [finSuccEquiv, zmod2_val_one]
    simp_rw [hgen0, hgen1, hexp0, hexp1, pow_add]
    unfold signProj
    rw [smul_mul_smul_comm, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sum]
    have hpow : ((2 : ℂ)⁻¹ * ((2 ^ r : ℕ) : ℂ)⁻¹) = ((2 ^ (r + 1) : ℕ) : ℂ)⁻¹ := by
      push_cast; rw [pow_succ', ← mul_inv]
    rw [hpow]
    congr 1
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_smul, smul_smul]

/-- **Common rank of frame projectors**: if every nontrivial generator product `genProd G a`
(`a ≠ 0`) is traceless, then `(stabProj G s).trace = |α| / 2^r` for every `s`. -/
theorem stabProj_trace_eq_of_traceless {r : ℕ} {G : Fin r → Matrix α α ℂ}
    (htr : ∀ a : Fin r → ZMod 2, a ≠ 0 → (genProd G a).trace = 0) (s : Fin r → ZMod 2) :
    (stabProj G s).trace = ((2 ^ r : ℕ) : ℂ)⁻¹ * (Fintype.card α : ℂ) := by
  rw [stabProj_eq_sum_genProd, trace_smul, trace_sum, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single (0 : Fin r → ZMod 2)]
  · have hgen0 : genProd G 0 = 1 := by
      unfold genProd
      have hne : (0 : ZMod 2) ≠ 1 := by decide
      have : ((List.finRange r).map fun i => if (0 : Fin r → ZMod 2) i = 1 then G i else 1) =
          (List.finRange r).map fun _ => (1 : Matrix α α ℂ) :=
        List.map_congr_left fun i _ => by simp [hne]
      rw [this]; induction (List.finRange r) <;> simp [*]
    rw [trace_smul, hgen0, trace_one, smul_eq_mul]
    simp
  · intro a _ ha
    rw [trace_smul, htr a ha, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Spectral entropy identity for a mixture of orthogonal equal-trace projections**:
if `E : G → Matrix α α ℂ` are pairwise orthogonal Hermitian projections summing to `1` with
common trace `d > 0`, and `P : G → ℝ` is a probability law, then
`stateEntropy (∑ s, (P s / d) • E s) = log d + shannonEntropy P`. -/
theorem stateEntropy_sum_orthProj {G : Type*} [Fintype G] [DecidableEq G]
    (E : G → Matrix α α ℂ)
    (hEherm : ∀ s, (E s)ᴴ = E s)
    (hEmul : ∀ s₁ s₂, E s₁ * E s₂ = if s₁ = s₂ then E s₁ else 0)
    (hEsum : ∑ s, E s = 1)
    {d : ℝ} (hd : 0 < d) (hEtr : ∀ s, (E s).trace = (d : ℂ))
    {P : G → ℝ} (hP0 : ∀ s, 0 ≤ P s) (hP1 : ∑ s, P s = 1) :
    stateEntropy (∑ s : G, ((P s / d : ℝ) : ℂ) • E s) = Real.log d + shannonEntropy P := by
  set c : G → ℝ := fun s => P s / d
  set A : Matrix α α ℂ := ∑ s : G, (c s : ℂ) • E s
  have hA : A.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hEherm s]
  rw [stateEntropy_eq hA, vonNeumannEntropy]
  set U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hUU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hUU2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hdiag : Uᴴ * A * U = Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) := by
    have hsp : A = U * Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ :=
      hA.spectral_theorem
    calc Uᴴ * A * U
        = Uᴴ * (U * Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ) * U := by
          conv_lhs => rw [hsp]
      _ = (Uᴴ * U) * Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * (Uᴴ * U) := by
          simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) := by
          rw [hUU1, Matrix.one_mul, Matrix.mul_one]
  have hAE : ∀ s : G, A * E s = (c s : ℂ) • E s := fun s => by
    simp only [A, Matrix.sum_mul, Matrix.smul_mul, hEmul, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hweight_sum : ∀ k : α, ∑ s : G, ((Uᴴ * E s * U) k k).re = 1 := fun k => by
    rw [← Complex.re_sum]
    have hsum : ∑ s : G, (Uᴴ * E s * U) k k = (Uᴴ * (∑ s : G, E s) * U) k k := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    rw [hsum, hEsum, Matrix.mul_one, hUU1, Matrix.one_apply_eq]; simp
  have htrace_eq : ∀ s : G, ∑ k : α, ((Uᴴ * E s * U) k k).re = d := fun s => by
    rw [← Complex.re_sum]
    change (Uᴴ * E s * U).trace.re = d
    rw [Matrix.trace_mul_cycle, hUU2, Matrix.one_mul, hEtr s, Complex.ofReal_re]
  have heig_match : ∀ k : α, ∀ s : G,
      Real.negMulLog (hA.eigenvalues k) * ((Uᴴ * E s * U) k k).re =
        Real.negMulLog (c s) * ((Uᴴ * E s * U) k k).re := fun k s => by
    set B : Matrix α α ℂ := Uᴴ * E s * U
    have hDB : Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * B = (c s : ℂ) • B := by
      calc Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * B
          = (Uᴴ * A * U) * (Uᴴ * E s * U) := by rw [hdiag]
        _ = Uᴴ * A * (U * Uᴴ) * E s * U := by simp [Matrix.mul_assoc]
        _ = Uᴴ * (A * E s) * U := by rw [hUU2, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = (c s : ℂ) • B := by rw [hAE s, Matrix.mul_smul, Matrix.smul_mul]
    have hkk := congrArg (fun M : Matrix α α ℂ => M k k) hDB
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at hkk
    by_cases h0 : B k k = 0
    · simp [h0]
    · have hceq : (hA.eigenvalues k : ℂ) = (c s : ℂ) := mul_right_cancel₀ h0 hkk
      have hreq : hA.eigenvalues k = c s := Complex.ofReal_injective hceq
      rw [hreq]
  calc ∑ k : α, Real.negMulLog (hA.eigenvalues k)
      = ∑ k : α, Real.negMulLog (hA.eigenvalues k) * ∑ s : G, ((Uᴴ * E s * U) k k).re :=
        Finset.sum_congr rfl fun k _ => by rw [hweight_sum k, mul_one]
    _ = ∑ s : G, ∑ k : α, Real.negMulLog (hA.eigenvalues k) * ((Uᴴ * E s * U) k k).re := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ s : G, ∑ k : α, Real.negMulLog (c s) * ((Uᴴ * E s * U) k k).re :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => heig_match k s
    _ = ∑ s : G, Real.negMulLog (c s) * d :=
        Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, htrace_eq s]
    _ = Real.log d + shannonEntropy P := by
        have hterm : ∀ s : G, Real.negMulLog (c s) * d = P s * Real.log d + Real.negMulLog (P s) :=
          fun s => by
            simp only [c, Real.negMulLog]
            rcases eq_or_lt_of_le (hP0 s) with h0 | hpos
            · rw [← h0]; simp
            · rw [Real.log_div hpos.ne' hd.ne']
              field_simp [hd.ne']; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul]
        rfl

end StabProj

/-! ### Theorem `thm:frame`(a), (b), (c), (f) for Clifford storage protocols -/

section CliffordFrame

/-- Normalized stabilizer frame state `2^{-(n + 1 - r)} stabProj G s` on `R ⊗ C`. -/
noncomputable def stabState (r n : ℕ)
    (G : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
    (s : Fin r → ZMod 2) : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
  (((2 ^ (n + 1 - r) : ℕ) : ℝ) : ℂ)⁻¹ • stabProj G s

/-- Classical mixture `∑ s, P(s) • stabState r n G s` of stabilizer frame states. -/
noncomputable def frameMix (r n : ℕ)
    (G : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
    (P : (Fin r → ZMod 2) → ℝ) : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
  ∑ s : Fin r → ZMod 2, (P s : ℂ) • stabState r n G s

private lemma idTensorMap_singleKrausMap_eq_kron {n : ℕ}
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (X : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ) :
    idTensorMap (singleKrausMap U) X =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U) * X *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U)ᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have hL : ∀ p : Fin 2 × Fin (2 ^ n),
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U) * X) (a, b) p =
        ∑ k : Fin (2 ^ n), U b k * X (a, k) p := fun p => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [kroneckerMap_apply]
    · intro x _ hxa; simp [kroneckerMap_apply, Ne.symm hxa]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp only [hL, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
      idTensorMap_apply, singleKrausMap_apply, bipartiteBlock_apply, Matrix.mul_apply,
      Finset.sum_mul]
  · intro x _ hxc
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [conjTranspose_apply, kroneckerMap_apply, Ne.symm hxc]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma idTensorMap_dephN_eq_sum_zOp {n : ℕ} (p : ℝ)
    (X : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ) :
    idTensorMap (dephN (1 - 2 * p) n) X =
      ∑ F : Fin n → ZMod 2, (piBern p n F : ℂ) •
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F) * X *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F)ᴴ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [idTensorMap_apply, dephN_eq_sum_zOp, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun F _ => ?_
  congr 1
  have h := congrArg (fun M => M (a, b) (c, d)) (idTensorMap_singleKrausMap_eq_kron (zOp F) X)
  simpa [idTensorMap_apply, singleKrausMap_apply, bipartiteBlock_apply] using h

private lemma zOp_eq_finset_prod {n : ℕ} (F : Fin n → ZMod 2) :
    zOp F = ((List.finRange n).map fun j => if F j = 1 then zOp (Pi.single j 1) else 1).prod := by
  have hlist : ∀ l : List (Fin n),
      (l.map fun j => if F j = 1 then zOp (Pi.single j 1) else 1).prod =
        zOp (l.map fun j => if F j = 1 then Pi.single j (1 : ZMod 2) else 0).sum := fun l => by
    induction l with
    | nil => simp [zOp_zero]
    | cons j js ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons]
      by_cases hj : F j = 1
      · rw [ite_eq_left hj, ite_eq_left hj, zOp_mul]
      · rw [ite_eq_right hj, ite_eq_right hj, Matrix.one_mul, zero_add]
  rw [hlist, list_map_finRange_sum]
  congr 1
  funext k
  rw [Finset.sum_apply]
  have hterm : ∀ j : Fin n,
      (if F j = 1 then Pi.single j (1 : ZMod 2) else (0 : Fin n → ZMod 2)) k =
        if j = k then F k else 0 := fun j => by
    by_cases hjk : j = k
    · subst hjk
      rcases zmod2_eq_zero_or_one (F j) with h0 | h1
      · simp [h0, show (0 : ZMod 2) ≠ 1 from by decide]
      · simp [h1]
    · rw [ite_eq_right hjk]
      by_cases hj : F j = 1
      · rw [ite_eq_left hj, Pi.single_eq_of_ne (Ne.symm hjk)]
      · rw [ite_eq_right hj]; rfl
  simp_rw [hterm]
  simp

private lemma zOp_comm_sign {r n : ℕ}
    (G : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
    (M : Fin n → (Fin r → ZMod 2))
    (hM : ∀ j i, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp (Pi.single j 1)) * G i =
      (-1 : ℂ) ^ (M j i).val • (G i * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp (Pi.single j 1))))
    (F : Fin n → ZMod 2) (i : Fin r) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F) * G i =
      (-1 : ℂ) ^ (colMap zmod2_add_self M F i).val •
        (G i * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F)) := by
  have hstep : ∀ l : List (Fin n),
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        (l.map fun j => if F j = 1 then zOp (Pi.single j 1) else 1).prod) * G i =
      (-1 : ℂ) ^ ((l.map fun j => if F j = 1 then M j i else 0).sum).val •
        (G i * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (l.map fun j => if F j = 1 then zOp (Pi.single j 1) else 1).prod)) := fun l => by
    induction l with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      have hk : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          ((if F j = 1 then zOp (Pi.single j 1) else 1) *
            (js.map fun k => if F k = 1 then zOp (Pi.single k 1) else 1).prod)) =
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (if F j = 1 then zOp (Pi.single j 1) else 1)) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            (js.map fun k => if F k = 1 then zOp (Pi.single k 1) else 1).prod) := by
        rw [← mul_kronecker_mul, Matrix.one_mul]
      rw [hk, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc]
      by_cases hj : F j = 1
      · rw [ite_eq_left hj, ite_eq_left hj, hM j i, Matrix.smul_mul, smul_smul,
          Matrix.mul_assoc, neg_one_pow_zmod2_add]
        congr 1; ring
      · simp only [ite_eq_right hj, one_kronecker_one, Matrix.one_mul, zero_add]
  rw [zOp_eq_finset_prod F, hstep (List.finRange n), list_map_finRange_sum]
  have hcol : (∑ j : Fin n, if F j = 1 then M j i else 0) = colMap zmod2_add_self M F i := by
    change (∑ j : Fin n, if F j = 1 then M j i else 0) =
      (∑ j : Fin n, if F j = 0 then (0 : Fin r → ZMod 2) else M j) i
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases zmod2_eq_zero_or_one (F j) with h0 | h1
    · simp [h0, show (0 : ZMod 2) ≠ 1 from by decide]
    · simp [h1, show (1 : ZMod 2) ≠ 0 from by decide]
  rw [hcol]

/-- **Theorem `thm:frame`(a) (unitary step)**: a unitary `U` on the code register conjugates
the stabilizer generators and leaves the classical frame law `P` unchanged. -/
theorem idTensorMap_singleKrausMap_frameMix {r n : ℕ}
    (G : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
    (P : (Fin r → ZMod 2) → ℝ)
    {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : Uᴴ * U = 1) :
    idTensorMap (singleKrausMap U) (frameMix r n G P) =
      frameMix r n
        (fun i => ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U) * G i *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U)ᴴ) P := by
  have hUmem : U ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr hU
  have hU2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUmem
  set W : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U
  have hW1 : Wᴴ * W = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hU,
      one_kronecker_one]
  have hW2 : W * Wᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hU2,
      one_kronecker_one]
  rw [idTensorMap_singleKrausMap_eq_kron]
  unfold frameMix stabState
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    stabProj_conj_unitary G s hW1 hW2]

/-- **Theorem `thm:frame`(a) (dephasing step)**: independent qubit dephasing `dephN (1 - 2 * p) n`
acts on a stabilizer frame mixture by convolving its classical frame law `P` with the column noise
layer `stepNoise p M`. -/
theorem idTensorMap_dephN_frameMix {r n : ℕ}
    (G : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
    (M : Fin n → (Fin r → ZMod 2))
    (hM : ∀ j i, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp (Pi.single j 1)) * G i =
      (-1 : ℂ) ^ (M j i).val • (G i * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp (Pi.single j 1))))
    (p : ℝ) (P : (Fin r → ZMod 2) → ℝ) :
    idTensorMap (dephN (1 - 2 * p) n) (frameMix r n G P) =
      frameMix r n G (stepNoise p M P) := by
  rw [idTensorMap_dephN_eq_sum_zOp]
  have hconj : ∀ F : Fin n → ZMod 2, ∀ s : Fin r → ZMod 2,
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F) * stabState r n G s *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F)ᴴ =
      stabState r n G (s + colMap zmod2_add_self M F) := fun F s => by
    have hQ : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F) = 1 := by
      rw [← mul_kronecker_mul, Matrix.one_mul, zOp_mul_self, one_kronecker_one]
    have hQh : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F)ᴴ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F := by
      rw [conjTranspose_kronecker, conjTranspose_one, zOp_herm]
    unfold stabState
    rw [hQh, Matrix.mul_smul, Matrix.smul_mul, stabProj_conj_sign G s _ hQ (zOp_comm_sign G M hM F)]
  have hstep : ∀ F : Fin n → ZMod 2,
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F) * frameMix r n G P *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F)ᴴ =
      ∑ s : Fin r → ZMod 2, (P (s + colMap zmod2_add_self M F) : ℂ) • stabState r n G s := by
    intro F
    unfold frameMix
    rw [Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, hconj F]
    rw [← Fintype.sum_equiv (Equiv.addRight (colMap zmod2_add_self M F))
      (fun s => (P (s + colMap zmod2_add_self M F) : ℂ) • stabState r n G s)
      (fun s => (P s : ℂ) • stabState r n G (s + colMap zmod2_add_self M F))]
    intro s; simp [add_assoc, zmod2_add_self]
  simp_rw [hstep, Finset.smul_sum]
  rw [Finset.sum_comm]
  unfold frameMix
  refine Finset.sum_congr rfl fun s _ => ?_
  have hstep_conv : stepNoise p M P = conv P (layerLaw p M) := by
    unfold stepNoise layerLaw
    conv_lhs => rw [← conv_deltaZero P]
    exact listNoise_conv zmod2_add_self p (List.ofFn M) P deltaZero
  rw [hstep_conv]
  simp_rw [smul_smul, ← Finset.sum_smul]
  congr 1
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  have hreal : ∑ F : Fin n → ZMod 2, piBern p n F * P (s + colMap zmod2_add_self M F) =
      conv P (layerLaw p M) s := by
    have hziff : ∀ a b c : Fin r → ZMod 2, a + b = c ↔ b = a - c := fun a b c => by
      have h1 : ∀ x y z : ZMod 2, x + y = z ↔ y = x - z := by decide
      constructor
      · intro h; funext i; exact (h1 (a i) (b i) (c i)).1 (congrFun h i)
      · intro h; funext i; exact (h1 (a i) (b i) (c i)).2 (congrFun h i)
    unfold conv
    have hsub : ∀ x : Fin r → ZMod 2,
        P x * layerLaw p M (s - x) =
          ∑ F ∈ Finset.univ.filter (fun F : Fin n → ZMod 2 => colMap zmod2_add_self M F = s - x),
            piBern p n F * P (s + colMap zmod2_add_self M F) := fun x => by
      rw [layerLaw_eq_pushforward zmod2_add_self, Finset.mul_sum]
      refine Finset.sum_congr rfl fun F hF => ?_
      have hFeq : colMap zmod2_add_self M F = s - x := (Finset.mem_filter.mp hF).2
      rw [(hziff s _ x).mpr hFeq, mul_comm]
    simp_rw [hsub]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun F : Fin n → ZMod 2 => s + colMap zmod2_add_self M F)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hziff s (colMap zmod2_add_self M F) x).symm
  exact hreal

/-- Recursive conjugated generators `G_τ` along a sequence of unitaries `U` on `C`. -/
noncomputable def conjGens {r n : ℕ}
    (U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (G₀ : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ) :
    ℕ → Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ
  | 0 => G₀
  | τ + 1 => fun i =>
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U τ) * conjGens U G₀ τ i *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U τ)ᴴ

/-- **Theorem `thm:frame`(a) (multi-step protocol)**: under `storageState (fun _ => 1 - 2 * p) U`,
a stabilizer frame mixture evolves as `frameMix r n (conjGens U G₀ T) (runSteps p T M P₀)`. -/
theorem storageState_frameMix {r n : ℕ} (p : ℝ)
    (U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hU : ∀ τ, (U τ)ᴴ * U τ = 1)
    (G₀ : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
    (M : ℕ → Fin n → (Fin r → ZMod 2))
    (hM : ∀ τ j i,
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp (Pi.single j 1)) * conjGens U G₀ (τ + 1) i =
        (-1 : ℂ) ^ (M τ j i).val •
          (conjGens U G₀ (τ + 1) i * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp (Pi.single j 1))))
    (P₀ : (Fin r → ZMod 2) → ℝ) :
    ∀ T : ℕ,
      storageState (fun _ => 1 - 2 * p) U (frameMix r n G₀ P₀) T =
        frameMix r n (conjGens U G₀ T) (runSteps p T (fun τ : Fin T => M τ.val) P₀)
  | 0 => rfl
  | T + 1 => by
    rw [storageState, storageState_frameMix p U hU G₀ M hM P₀ T,
      idTensorMap_singleKrausMap_frameMix _ _ (hU T)]
    change idTensorMap (dephN (1 - 2 * p) n)
      (frameMix r n (conjGens U G₀ (T + 1)) (runSteps p T (fun τ : Fin T => M τ.val) P₀)) = _
    rw [idTensorMap_dephN_frameMix _ (M T) (hM T), runSteps]
    rfl

/-- **Theorem `thm:frame`(a),(f) (exact von Neumann entropy of a stabilizer frame mixture)**:
`S(ρ) = (n + 1 - r) log 2 + H(P)`. -/
theorem stateEntropy_frameMix {r n : ℕ} (hr : r ≤ n + 1)
    {G : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ}
    (hG : IsCommHermInvol G)
    (htr : ∀ a : Fin r → ZMod 2, a ≠ 0 → (genProd G a).trace = 0)
    {P : (Fin r → ZMod 2) → ℝ} (hP0 : ∀ s, 0 ≤ P s) (hP1 : ∑ s, P s = 1) :
    stateEntropy (frameMix r n G P) = ((n + 1 - r : ℕ) : ℝ) * Real.log 2 + shannonEntropy P := by
  set d : ℝ := ((2 ^ (n + 1 - r) : ℕ) : ℝ)
  have hd : 0 < d := by positivity
  have hEtr : ∀ s : Fin r → ZMod 2, (stabProj G s).trace = (d : ℂ) := fun s => by
    rw [stabProj_trace_eq_of_traceless htr s]
    have hcard : (Fintype.card (Fin 2 × Fin (2 ^ n)) : ℂ) = ((2 ^ (n + 1) : ℕ) : ℂ) := by
      simp [Fintype.card_prod, pow_succ']
    rw [hcard]
    have hsplit : (2 ^ (n + 1) : ℕ) = 2 ^ r * 2 ^ (n + 1 - r) := by
      rw [← pow_add, Nat.add_sub_of_le hr]
    rw [hsplit, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    simp [d]
  have hmix : frameMix r n G P = ∑ s : Fin r → ZMod 2, ((P s / d : ℝ) : ℂ) • stabProj G s := by
    unfold frameMix stabState
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [hmix, stateEntropy_sum_orthProj (stabProj G) (stabProj_isHermitian hG) (stabProj_mul hG)
    (sum_stabProj G) hd hEtr hP0 hP1]
  have hlog : Real.log d = ((n + 1 - r : ℕ) : ℝ) * Real.log 2 := by
    simp [d, Nat.cast_pow, Real.log_pow]
  rw [hlog]

/-- **Theorem `thm:frame`(b) (invariance of logical shift under unitaries on `C`)**:
since `V ⊗ 1` commutes with `1 ⊗ U`, conjugating `G` by `1 ⊗ U` preserves the commutation sign
with `onRef V`. -/
theorem onRef_comm_conj_unitary {r n : ℕ} (V : Matrix (Fin 2) (Fin 2) ℂ)
    (U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hU : ∀ τ, (U τ)ᴴ * U τ = 1)
    (G₀ : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
    (t : Fin r → ZMod 2)
    (h0 : ∀ i, onRef V * G₀ i = (-1 : ℂ) ^ (t i).val • (G₀ i * onRef V)) :
    ∀ τ i, onRef V * conjGens U G₀ τ i = (-1 : ℂ) ^ (t i).val • (conjGens U G₀ τ i * onRef V)
  | 0, i => h0 i
  | τ + 1, i => by
    have ih := onRef_comm_conj_unitary V U hU G₀ t h0 τ i
    set W : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U τ
    have hVW : onRef (β := Fin (2 ^ n)) V * W = W * onRef V := by
      simp only [onRef, W, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hVWh : onRef (β := Fin (2 ^ n)) V * Wᴴ = Wᴴ * onRef V := by
      simp only [onRef, W, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
    change onRef V * (W * conjGens U G₀ τ i * Wᴴ) =
      (-1 : ℂ) ^ (t i).val • ((W * conjGens U G₀ τ i * Wᴴ) * onRef V)
    calc onRef V * (W * conjGens U G₀ τ i * Wᴴ)
        = W * (onRef V * conjGens U G₀ τ i) * Wᴴ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVW]; simp [Matrix.mul_assoc]
      _ = (-1 : ℂ) ^ (t i).val • (W * conjGens U G₀ τ i * (onRef V * Wᴴ)) := by
          rw [ih, Matrix.mul_smul, Matrix.smul_mul]; simp [Matrix.mul_assoc]
      _ = (-1 : ℂ) ^ (t i).val • ((W * conjGens U G₀ τ i * Wᴴ) * onRef V) := by
          rw [hVWh]; simp [Matrix.mul_assoc]

/-- **Theorem `thm:frame`(b) (`t_Y = t_X + t_Z`)**: if `onRef pX` and `onRef pZ` have commutation
shifts `tX` and `tZ` with `G`, then `onRef pY` has commutation shift `tX + tZ`. -/
theorem onRef_pY_sign {r n : ℕ}
    (G : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
    (tX tZ : Fin r → ZMod 2)
    (hX : ∀ i, onRef pX * G i = (-1 : ℂ) ^ (tX i).val • (G i * onRef pX))
    (hZ : ∀ i, onRef pZ * G i = (-1 : ℂ) ^ (tZ i).val • (G i * onRef pZ)) :
    ∀ i, onRef pY * G i = (-1 : ℂ) ^ ((tX + tZ) i).val • (G i * onRef pY) := fun i => by
  have hpY : pY = Complex.I • (pX * pZ) := by
    rw [pX_eq, pY_eq, pZ_eq]
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have honY : onRef (β := Fin (2 ^ n)) pY = Complex.I • (onRef pX * onRef pZ) := by
    rw [onRef, hpY, smul_kronecker, onRef, onRef, ← mul_kronecker_mul, Matrix.one_mul]
  rw [honY, Matrix.smul_mul, Matrix.mul_assoc, hZ i, Matrix.mul_smul,
    ← Matrix.mul_assoc, hX i, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, smul_smul, Matrix.mul_assoc, Pi.add_apply, neg_one_pow_zmod2_add]
  congr 1; ring

/-- **Theorem `thm:frame`(b) (shift action on frame states)**:
`onRef V * stabState r n G s * (onRef V)ᴴ = stabState r n G (s + t)`. -/
theorem onRef_conj_stabState {r n : ℕ} {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hVh : V.IsHermitian) (hVsq : V * V = 1)
    (G : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
    (t : Fin r → ZMod 2)
    (hV : ∀ i, onRef V * G i = (-1 : ℂ) ^ (t i).val • (G i * onRef V))
    (s : Fin r → ZMod 2) :
    onRef V * stabState r n G s * (onRef V)ᴴ = stabState r n G (s + t) := by
  have hQ : onRef (β := Fin (2 ^ n)) V * onRef V = 1 := by
    rw [onRef, ← mul_kronecker_mul, hVsq, Matrix.one_mul, one_kronecker_one]
  have hQh : (onRef (β := Fin (2 ^ n)) V)ᴴ = onRef V := by
    rw [onRef, conjTranspose_kronecker, hVh.eq, conjTranspose_one]
  unfold stabState
  rw [hQh, Matrix.mul_smul, Matrix.smul_mul, stabProj_conj_sign G s t hQ hV]

private lemma omegaProj_two_apply (a b c d : Fin 2) :
    omegaProj 2 (a, b) (c, d) = if a = b ∧ c = d then (2 : ℂ)⁻¹ else 0 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [omegaProj_apply, omegaVec_apply, h]

private lemma omegaProj_isHermitian_two : (omegaProj 2).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [conjTranspose_apply, omegaProj_two_apply, apply_ite star, star_zero]
  have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
  rw [h2]
  simp only [and_comm]

private lemma omegaProj_mul_self_two : omegaProj 2 * omegaProj 2 = omegaProj 2 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [omegaProj_two_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

private lemma omegaProj_mul_onRef_conj_eq_zero {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V = pX ∨ V = pY ∨ V = pZ) :
    omegaProj 2 * (onRef V * omegaProj 2 * (onRef V)ᴴ) = 0 := by
  have htr : V.trace = 0 := by
    rcases hV with rfl | rfl | rfl
    · rw [pX_eq]; simp [Matrix.trace, Fin.sum_univ_two]
    · rw [pY_eq]; simp [Matrix.trace, Fin.sum_univ_two]
    · rw [pZ_eq]; simp [Matrix.trace, Fin.sum_univ_two]
  set W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := onRef V
  have hmid : ∀ x y : Fin 2 × Fin 2,
      (W * omegaProj 2 * Wᴴ) x y =
        (2 : ℂ)⁻¹ * (V x.fst x.snd * star (V y.fst y.snd)) := fun ⟨a, b⟩ ⟨c, d⟩ => by
    have hL : ∀ p : Fin 2 × Fin 2,
        (W * omegaProj 2) (a, b) p =
          if p.fst = p.snd then (2 : ℂ)⁻¹ * V a b else 0 := fun ⟨u, v⟩ => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [W, onRef, kroneckerMap_apply, Matrix.one_apply, omegaProj_two_apply]
      by_cases huv : u = v
      · subst huv
        fin_cases a <;> fin_cases b <;> fin_cases u <;> simp [mul_comm]
      · fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;> simp_all
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hL]
    simp only [conjTranspose_apply, W, onRef, kroneckerMap_apply, Matrix.one_apply]
    fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_two, mul_assoc]
  ext ⟨a, b⟩ ⟨c, d⟩
  change (omegaProj 2 * (W * omegaProj 2 * Wᴴ)) (a, b) (c, d) = 0
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [omegaProj_two_apply, hmid]
  by_cases hab : a = b
  · subst hab
    have hsum : ∑ x : Fin 2, ∑ y : Fin 2,
        (if a = a ∧ x = y then (2 : ℂ)⁻¹ else 0) * ((2 : ℂ)⁻¹ * (V x y * star (V c d))) =
        ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * star (V c d)) * V.trace := by
      simp only [true_and, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply, ↓reduceIte]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [ite_eq_right h01, ite_eq_right h10, zero_mul, add_zero, zero_add]
      ring
    rw [hsum, htr, mul_zero]
  · simp [hab]

private lemma bellFidelity_add_conj_le_trace {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V = pX ∨ V = pY ∨ V = pZ)
    {ω : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hω : ω.PosSemidef) :
    bellFidelity ω + bellFidelity (onRef V * ω * (onRef V)ᴴ) ≤ ω.trace.re := by
  have hVh : Vᴴ = V := by
    rcases hV with rfl | rfl | rfl
    · exact pX_herm.eq
    · exact pY_herm.eq
    · exact pZ_herm.eq
  have hVsq : V * V = 1 := by
    rcases hV with rfl | rfl | rfl
    · exact pX_sq
    · exact pY_sq
    · exact pZ_sq
  have hW : (onRef (β := Fin 2) V)ᴴ = onRef V := by
    rw [onRef, conjTranspose_kronecker, hVh, conjTranspose_one]
  have hWsq : onRef (β := Fin 2) V * onRef V = 1 := by
    rw [onRef, ← mul_kronecker_mul, hVsq, Matrix.one_mul, one_kronecker_one]
  set P₁ := omegaProj 2
  set P₂ := onRef (β := Fin 2) V * P₁ * (onRef V)ᴴ
  have hP₁h : P₁ᴴ = P₁ := omegaProj_isHermitian_two.eq
  have hP₁sq : P₁ * P₁ = P₁ := omegaProj_mul_self_two
  have hP₂h : P₂ᴴ = P₂ := by
    simp only [P₂, conjTranspose_mul, hP₁h, hW, Matrix.mul_assoc]
  have hP₂sq : P₂ * P₂ = P₂ := by
    simp only [P₂, hW, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (onRef V) (onRef V), hWsq, Matrix.one_mul,
      ← Matrix.mul_assoc P₁ P₁, hP₁sq]
  have h12 : P₁ * P₂ = 0 := omegaProj_mul_onRef_conj_eq_zero hV
  have h21 : P₂ * P₁ = 0 := by
    have := congrArg Matrix.conjTranspose h12
    rw [conjTranspose_mul, conjTranspose_zero, hP₁h, hP₂h] at this
    exact this
  set Q := P₁ + P₂
  have hQh : Qᴴ = Q := by simp only [Q, conjTranspose_add, hP₁h, hP₂h]
  have hQsq : Q * Q = Q := by
    simp only [Q, Matrix.add_mul, Matrix.mul_add, hP₁sq, hP₂sq, h12, h21, add_zero, zero_add]
  have h1Q : (1 - Q).PosSemidef := by
    have h : 1 - Q = (1 - Q)ᴴ * (1 - Q) := by
      rw [conjTranspose_sub, conjTranspose_one, hQh, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQsq]
      abel
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hnn : 0 ≤ ((1 - Q) * ω).trace.re := (h1Q.trace_mul_nonneg hω).1
  have htr2 : (P₁ * (onRef V * ω * (onRef V)ᴴ)).trace = (P₂ * ω).trace := by
    calc (P₁ * (onRef V * ω * (onRef V)ᴴ)).trace
        = ((P₁ * (onRef V * ω)) * (onRef V)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((onRef V)ᴴ * (P₁ * (onRef V * ω))).trace := Matrix.trace_mul_comm _ _
      _ = (P₂ * ω).trace := by simp only [P₂, hW, Matrix.mul_assoc]
  have hexp : ((1 - Q) * ω).trace.re =
      ω.trace.re - ((P₁ * ω).trace.re + (P₁ * (onRef V * ω * (onRef V)ᴴ)).trace.re) := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
    have hQω : (Q * ω).trace.re = (P₁ * ω).trace.re + (P₂ * ω).trace.re := by
      change ((P₁ + P₂) * ω).trace.re = _
      rw [Matrix.add_mul, trace_add, Complex.add_re]
    rw [hQω, htr2]
  rw [hexp] at hnn
  unfold bellFidelity
  exact sub_nonneg.mp hnn

/-- **Theorem `thm:frame`(c) (fidelity lower bound `Λ_{t_P}(P) ≤ 1 - F`)**
(`docs/new-results/bgh-log-clifford.tex`): for any reference Pauli `V ∈ {pX, pY, pZ}`, any
frame family `ρ` shifted by `t` under `onRef V`, any probability law `P`, and any Kraus CPTP
decoder `Dec`, `lam t P ≤ 1 - bellFidelity (idTensorMap Dec (∑ s, P(s) • ρ(s)))`. -/
theorem lam_le_one_sub_bellFidelity_frameMix {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) {n : ℕ}
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V = pX ∨ V = pY ∨ V = pZ)
    (t : G)
    (ρ : G → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
    (hρ_psd : ∀ s, (ρ s).PosSemidef) (hρ_tr : ∀ s, (ρ s).trace = 1)
    (hρ_shift : ∀ s, onRef V * ρ s * (onRef V)ᴴ = ρ (s + t))
    {P : G → ℝ} (hP0 : ∀ s, 0 ≤ P s) (hP1 : ∑ s, P s = 1)
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hDec : IsKrausCPTP Dec) :
    lam t P ≤ 1 - bellFidelity (idTensorMap Dec (∑ s : G, (P s : ℂ) • ρ s)) := by
  set σ := ∑ s : G, (P s : ℂ) • ρ s
  set ω := ∑ s : G, ((min (P s) (P (s + t)) : ℝ) : ℂ) • ρ s
  have hω_psd : ω.PosSemidef := by
    refine Matrix.posSemidef_sum _ fun s _ => ?_
    have hsm : ((min (P s) (P (s + t)) : ℝ) : ℂ) • ρ s = min (P s) (P (s + t)) • ρ s := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact (hρ_psd s).smul (le_min (hP0 s) (hP0 (s + t)))
  have hrem_psd : (σ - ω).PosSemidef := by
    have hsub : σ - ω = ∑ s : G, (((P s - min (P s) (P (s + t)) : ℝ)) : ℂ) • ρ s := by
      simp only [σ, ω, ← Finset.sum_sub_distrib, ← sub_smul, Complex.ofReal_sub]
    rw [hsub]
    refine Matrix.posSemidef_sum _ fun s _ => ?_
    have hsm : (((P s - min (P s) (P (s + t)) : ℝ)) : ℂ) • ρ s =
        (P s - min (P s) (P (s + t))) • ρ s := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact (hρ_psd s).smul (sub_nonneg.mpr (min_le_left _ _))
  have hω_inv : onRef V * ω * (onRef V)ᴴ = ω := by
    simp only [ω, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hρ_shift]
    symm
    rw [← Fintype.sum_equiv (Equiv.addRight t)
      (fun s => ((min (P s) (P (s + t)) : ℝ) : ℂ) • ρ (s + t))
      (fun s => ((min (P s) (P (s + t)) : ℝ) : ℂ) • ρ s)]
    intro s
    change ((min (P s) (P (s + t)) : ℝ) : ℂ) • ρ (s + t) =
      ((min (P (s + t)) (P (s + t + t)) : ℝ) : ℂ) • ρ (s + t)
    rw [add_assoc, h2 t, add_zero, min_comm]
  have hω_tr : ω.trace = ((2 * lam t P : ℝ) : ℂ) := by
    simp only [ω, trace_sum, trace_smul, hρ_tr, smul_eq_mul, mul_one, lam, ← Complex.ofReal_sum]
    push_cast; ring
  have hσ_tr : σ.trace = 1 := by
    simp only [σ, trace_sum, trace_smul, hρ_tr, smul_eq_mul, mul_one, ← Complex.ofReal_sum, hP1]
    simp
  have hcp := idTensorMapLM_isKrausCPTP (δ := Fin 2) hDec
  have hDω_psd : (idTensorMap Dec ω).PosSemidef := hcp.map_posSemidef hω_psd
  have hDrem_psd : (idTensorMap Dec (σ - ω)).PosSemidef := hcp.map_posSemidef hrem_psd
  have hDω_tr : (idTensorMap Dec ω).trace = ω.trace := hcp.trace_map ω
  have hDrem_tr : (idTensorMap Dec (σ - ω)).trace = (σ - ω).trace := hcp.trace_map (σ - ω)
  have hDω_inv : onRef V * idTensorMap Dec ω * (onRef V)ᴴ = idTensorMap Dec ω := by
    rw [← idTensorMap_onRef_conj, hω_inv]
  have hFω : bellFidelity (idTensorMap Dec ω) ≤ lam t P := by
    have h2F := bellFidelity_add_conj_le_trace hV hDω_psd
    rw [hDω_inv, hDω_tr, hω_tr, Complex.ofReal_re] at h2F
    linarith
  have hFrem : bellFidelity (idTensorMap Dec (σ - ω)) ≤ 1 - 2 * lam t P := by
    have h1P : (1 - omegaProj 2).PosSemidef := by
      have h : 1 - omegaProj 2 = (1 - omegaProj 2)ᴴ * (1 - omegaProj 2) := by
        rw [conjTranspose_sub, conjTranspose_one, omegaProj_isHermitian_two.eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, omegaProj_mul_self_two]
        abel
      rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hnn : 0 ≤ ((1 - omegaProj 2) * idTensorMap Dec (σ - ω)).trace.re :=
      (h1P.trace_mul_nonneg hDrem_psd).1
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hDrem_tr, trace_sub,
      hσ_tr, hω_tr] at hnn
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hnn
    change 0 ≤ 1 - 2 * lam t P - bellFidelity (idTensorMap Dec (σ - ω)) at hnn
    linarith
  have hFadd : bellFidelity (idTensorMap Dec σ) =
      bellFidelity (idTensorMap Dec ω) + bellFidelity (idTensorMap Dec (σ - ω)) := by
    have hlin : idTensorMap Dec σ = idTensorMap Dec ω + idTensorMap Dec (σ - ω) := by
      change idTensorMapLM Dec σ = idTensorMapLM Dec ω + idTensorMapLM Dec (σ - ω)
      rw [← map_add, add_sub_cancel]
    simp only [bellFidelity, hlin, Matrix.mul_add, trace_add, Complex.add_re]
  linarith

/-- **Theorem `thm:frame`(f) (quantum-to-classical entropy budget)**:
for a stabilizer frame mixture with `r ≤ n + 1` independent generators, the cumulative Shannon
entropy increments over `T` steps satisfy
`∑ τ < T, (H(P_{τ+1}) - H(P_τ)) ≤ r log 2 - H(P₀) = (n + 1) log 2 - S(ρ₀)`. -/
theorem sum_shannonEntropy_frameMix_budget {r n T : ℕ} (hr : r ≤ n + 1)
    {G₀ : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ}
    (hG₀ : IsCommHermInvol G₀)
    (htr : ∀ a : Fin r → ZMod 2, a ≠ 0 → (genProd G₀ a).trace = 0)
    (P : ℕ → (Fin r → ZMod 2) → ℝ)
    (hP0_nn : ∀ s, 0 ≤ P 0 s) (hP0_sum : ∑ s, P 0 s = 1)
    (hPT_nn : ∀ s, 0 ≤ P T s) (hPT_sum : ∑ s, P T s = 1) :
    ∑ τ ∈ Finset.range T, (shannonEntropy (P (τ + 1)) - shannonEntropy (P τ)) ≤
      ((n + 1 : ℕ) : ℝ) * Real.log 2 - stateEntropy (frameMix r n G₀ (P 0)) := by
  have hS0 := stateEntropy_frameMix hr hG₀ htr hP0_nn hP0_sum
  have hbud := sum_shannonEntropy_increment_le P hPT_nn hPT_sum
  have hcast : ((n + 1 - r : ℕ) : ℝ) + (r : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hr
  have hEq : ((n + 1 : ℕ) : ℝ) * Real.log 2 - stateEntropy (frameMix r n G₀ (P 0)) =
      (r : ℝ) * Real.log 2 - shannonEntropy (P 0) := by
    rw [hS0, ← hcast]; ring
  rw [hEq]
  exact hbud

end CliffordFrame

end DephasingStorageGeneral

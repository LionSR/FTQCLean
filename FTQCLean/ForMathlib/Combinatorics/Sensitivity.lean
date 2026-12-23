/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KKL
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Huang's induced subgraph theorem

**Theorem** (`Huang.huang`; Huang 2019). Every set `S` of more than `2ⁿ` vertices of the
`(n+1)`-dimensional hypercube contains a vertex with at least `√(n+1)` neighbours in `S`.

**Theorem** (`Huang.sensitivity`, the **sensitivity conjecture**). A `±1`-valued function of
degree `d` has a point at which at least `√d` coordinate flips change its value.

The second theorem follows from the first by the Gotsman–Linial argument (`Huang.sens_full`):
for full degree, `f · χ_{[n]}` has nonzero mean, so one of its level sets has more than half
the vertices. Along an edge inside a level set, `f` changes sign. For degree `d < n`, restrict
`f` to the subcube on the coordinates of a top coefficient `S`; there `f̂(S)` becomes the full-
degree coefficient.

**Proof.** Sign the edges of the hypercube: the edge flipping coordinate `i` at `x` gets the sign
`σᵢ(x) = ∏_{j<i} (-1)^{xⱼ}`. Each square has an odd number of negative edges, so the signed
adjacency operator `A` satisfies `A² = n`. For every `u`, `Au + √n u` is a `√n`-eigenvector of
`A`.
Taking `u` supported on the half `{x₀ = 0}` gives `2ⁿ` linearly independent eigenvectors: on the
other half `Au + √n u` equals `u ∘ flip₀`. Together with the `|S| > 2ⁿ` coordinate vectors
of `S` they are more than `2ⁿ⁺¹` vectors, so they are linearly dependent. This yields a nonzero
eigenvector `v` supported on `S`. At a vertex `x` where `|v|` is maximal,
`√(n+1) |v x| = |(Av)(x)| ≤ ∑_{flipᵢ x ∈ S} |v(flipᵢ x)| ≤ deg_S(x) |v x|`.

The proof uses no interlacing: the eigenvectors are written down explicitly.

## References

* H. Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Ann. of Math. 190 (2019).
-/

open Finset Real Bonami KKL

namespace Huang

variable {n : ℕ}

/-- Huang's edge sign `σᵢ(x) = ∏_{j<i} (-1)^{xⱼ}`. -/
noncomputable def σ (i : Fin n) (x : Fin n → Bool) : ℝ :=
  ∏ j ∈ univ.filter (· < i), if x j then -1 else 1

/-- The signed adjacency operator of the hypercube. -/
noncomputable def A (v : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, σ i x * v (KKL.flip i x)

theorem σ_sq (i : Fin n) (x : Fin n → Bool) : σ i x * σ i x = 1 := by
  rw [σ, ← prod_mul_distrib]
  exact prod_eq_one fun j _ => by cases x j <;> norm_num

theorem abs_σ (i : Fin n) (x : Fin n → Bool) : |σ i x| = 1 := by
  rw [σ, abs_prod]
  exact prod_eq_one fun j _ => by cases x j <;> norm_num

theorem flip_ne {i j : Fin n} (h : j ≠ i) (x : Fin n → Bool) : KKL.flip i x j = x j := by
  simp [KKL.flip, Function.update_of_ne h]

theorem flip_self (i : Fin n) (x : Fin n → Bool) : KKL.flip i x i = !x i := by
  simp [KKL.flip]

theorem flip_comm (i k : Fin n) (x : Fin n → Bool) :
    KKL.flip i (KKL.flip k x) = KKL.flip k (KKL.flip i x) := by
  funext j
  by_cases hi : j = i <;> by_cases hk : j = k
  · subst hi; subst hk; rfl
  · subst hi; rw [flip_self, flip_ne hk, flip_ne hk, flip_self]
  · subst hk; rw [flip_ne hi, flip_self, flip_self, flip_ne hi]
  · rw [flip_ne hi, flip_ne hk, flip_ne hk, flip_ne hi]

/-- Flipping an earlier coordinate changes the sign of `σₖ`; any other KKL.flip keeps it. -/
theorem σ_flip (i k : Fin n) (x : Fin n → Bool) :
    σ k (KKL.flip i x) = if i < k then -σ k x else σ k x := by
  split_ifs with h
  · simp only [σ]
    have hi : i ∈ univ.filter (· < k) := by simp [h]
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hi, flip_self]
    have : ∏ j ∈ (univ.filter (· < k)).erase i, (if KKL.flip i x j then (-1 : ℝ) else 1) =
        ∏ j ∈ (univ.filter (· < k)).erase i, (if x j then (-1 : ℝ) else 1) :=
      prod_congr rfl fun j hj => by rw [flip_ne (ne_of_mem_erase hj)]
    rw [this]
    cases x i <;> simp
  · exact prod_congr rfl fun j hj => by
      have : j ≠ i := fun e => h (e ▸ (mem_filter.mp hj).2)
      rw [flip_ne this]

/-- **`A² = n`**: every square of the hypercube has an odd number of negative edges. -/
theorem A_A (v : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : A (A v) x = n * v x := by
  set T : Fin n → Fin n → ℝ :=
    fun i k => σ i x * (σ k (KKL.flip i x) * v (KKL.flip k (KKL.flip i x))) with hT
  have hexp : A (A v) x = ∑ i, ∑ k, T i k := by simp only [A, mul_sum, hT]
  set T' : Fin n → Fin n → ℝ := fun i k => if i = k then 0 else T i k with hT'
  have hanti : ∀ i k, T' k i = -T' i k := by
    intro i k
    by_cases h : i = k
    · simp [hT', h]
    · simp only [hT', h, Ne.symm h, ↓reduceIte, hT]
      rw [σ_flip, σ_flip, flip_comm k i]
      rcases lt_or_gt_of_ne h with hlt | hlt
      · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte]
        ring
      · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte]
        ring
  have hzero : ∑ i, ∑ k, T' i k = 0 := by
    have h1 : ∑ i, ∑ k, T' i k = ∑ k, ∑ i, T' i k := sum_comm
    have h2 : ∑ k, ∑ i, T' i k = ∑ k, ∑ i, -T' k i :=
      sum_congr rfl fun k _ => sum_congr rfl fun i _ => hanti k i
    simp only [sum_neg_distrib] at h2
    linarith
  have hdiag : ∀ i, T i i = v x := fun i => by
    simp only [hT, σ_flip, lt_irrefl, ↓reduceIte, KKL.flip_flip]
    rw [← mul_assoc, σ_sq, one_mul]
  have hsplit : ∀ i k, T i k = T' i k + if i = k then T i k else 0 := fun i k => by
    by_cases h : i = k <;> simp [hT', h]
  rw [hexp, show ∑ i, ∑ k, T i k = ∑ i, ∑ k, (T' i k + if i = k then T i k else 0) from
    sum_congr rfl fun i _ => sum_congr rfl fun k _ => hsplit i k]
  simp only [sum_add_distrib, hzero, sum_ite_eq, mem_univ, ↓reduceIte, hdiag,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]

theorem A_add_smul (u w : (Fin n → Bool) → ℝ) (c : ℝ) (x : Fin n → Bool) :
    A (fun y => u y + c * w y) x = A u x + c * A w x := by
  simp only [A, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- `Au + √n u` is a `√n`-eigenvector of `A`. -/
theorem A_eigen (u : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    A (fun y => A u y + √n * u y) x = √n * (A u x + √n * u x) := by
  rw [A_add_smul, A_A, mul_add, ← mul_assoc, mul_self_sqrt (Nat.cast_nonneg n)]
  ring

theorem abs_A_le (v : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    |A v x| ≤ ∑ i, |v (KKL.flip i x)| := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [abs_mul, abs_σ, one_mul]

theorem flip_zero_cons (b : Bool) (z : Fin n → Bool) :
    KKL.flip 0 (Fin.cons b z : Fin (n + 1) → Bool) = Fin.cons (!b) z := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [flip_self]; rfl
  · rw [flip_ne (Fin.succ_ne_zero k)]; rfl

theorem cons_ne (z z' : Fin n → Bool) :
    (Fin.cons true z : Fin (n + 1) → Bool) ≠ Fin.cons false z' := fun h => by
  simpa using congrFun h 0

/-- **Huang's theorem**: a set of more than half of the vertices of the `(n+1)`-cube contains a
vertex with at least `√(n+1)` neighbours inside the set. -/
theorem huang (S : Finset (Fin (n + 1) → Bool)) (hS : 2 ^ n < S.card) :
    ∃ x ∈ S, √((n + 1 : ℕ) : ℝ) ≤ (#{i | KKL.flip i x ∈ S} : ℕ) := by
  classical
  let e : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℝ := fun y x =>
    if x = y then 1 else 0
  let W : (Fin n → Bool) → (Fin (n + 1) → Bool) → ℝ := fun z x =>
    A (e (Fin.cons false z)) x + √((n + 1 : ℕ) : ℝ) * e (Fin.cons false z) x
  let F : S ⊕ (Fin n → Bool) → (Fin (n + 1) → Bool) → ℝ := Sum.elim (fun s => e s) W
  have hdep : ¬LinearIndependent ℝ F := by
    intro hli
    have := LinearIndependent.fintype_card_le_finrank hli
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe] at this
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ] at this
    omega
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hgx : ∀ x, ∑ s : S, g (Sum.inl s) * e s x + ∑ z, g (Sum.inr z) * W z x = 0 := by
    intro x
    have := congrFun hg x
    simpa [Finset.sum_apply, Fintype.sum_sum_type, F] using this
  set v : (Fin (n + 1) → Bool) → ℝ := fun x => ∑ z, g (Sum.inr z) * W z x with hv
  -- `v` is supported on `S`
  have hsupp : ∀ x, x ∉ S → v x = 0 := by
    intro x hx
    have h := hgx x
    have : ∑ s : S, g (Sum.inl s) * e s x = 0 :=
      sum_eq_zero fun s _ => by
        have : x ≠ s := fun h => hx (h ▸ s.property)
        simp [e, this]
    simp only [hv]
    linarith
  -- `v` is a `√m`-eigenvector
  have hW : ∀ z x, A (W z) x = √((n + 1 : ℕ) : ℝ) * W z x := fun z x => A_eigen _ x
  have heig : ∀ x, A v x = √((n + 1 : ℕ) : ℝ) * v x := by
    intro x
    simp only [hv, A, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_left_comm, ← hW z x, A, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  -- the values of `W` on the half `{x₀ = 1}`
  have hWtop : ∀ z z', W z' (Fin.cons true z) = if z = z' then 1 else 0 := by
    intro z z'
    simp only [W, A, Fin.sum_univ_succ]
    have h0 : σ (0 : Fin (n + 1)) (Fin.cons true z) = 1 := prod_eq_one fun j hj => by
      simp at hj
    have hsucc : ∀ k : Fin n, e (Fin.cons false z') (KKL.flip k.succ (Fin.cons true z)) = 0 := by
      intro k
      have : KKL.flip k.succ (Fin.cons true z : Fin (n + 1) → Bool) ≠ Fin.cons false z' :=
        fun h => by
        have := congrFun h 0
        rw [flip_ne (Fin.succ_ne_zero k).symm] at this
        simp at this
      simp [e, this]
    simp only [hsucc, mul_zero, sum_const_zero, add_zero, h0, one_mul, flip_zero_cons,
      Bool.not_true, e, cons_ne, ↓reduceIte, mul_zero, add_zero]
    by_cases h : z = z'
    · simp [h]
    · have : (Fin.cons false z : Fin (n + 1) → Bool) ≠ Fin.cons false z' := fun e =>
        h (by simpa using e)
      simp [h, this]
  have hvtop : ∀ z, v (Fin.cons true z) = g (Sum.inr z) := by
    intro z
    simp only [hv, hWtop, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  -- `v ≠ 0`
  have hne : ∃ x, v x ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hr : ∀ z, g (Sum.inr z) = 0 := fun z => by rw [← hvtop, hall]
    have hl : ∀ s : S, g (Sum.inl s) = 0 := fun s => by
      have h := hgx s
      rw [show ∑ z, g (Sum.inr z) * W z s = v s from rfl, hall, add_zero] at h
      rw [sum_eq_single s (fun t _ hts => by
        have : (s : Fin (n + 1) → Bool) ≠ t := fun h => hts (Subtype.ext h.symm)
        simp [e, this]) (by simp)] at h
      simpa [e] using h
    rcases j with s | z
    · exact hj (hl s)
    · exact hj (hr z)
  -- the maximum argument
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨x, -, hmax⟩ := exists_max_image univ (fun x => |v x|) univ_nonempty
  have hpos : 0 < |v x| := lt_of_lt_of_le (abs_pos.mpr hx0) (hmax x0 (mem_univ _))
  have hxS : x ∈ S := by
    by_contra h
    rw [hsupp x h, abs_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨x, hxS, ?_⟩
  have hbound : √((n + 1 : ℕ) : ℝ) * |v x| ≤ (#{i | KKL.flip i x ∈ S} : ℕ) * |v x| := by
    calc √((n + 1 : ℕ) : ℝ) * |v x| = |A v x| := by
          rw [heig, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      _ ≤ ∑ i, |v (KKL.flip i x)| := abs_A_le v x
      _ ≤ ∑ i, if KKL.flip i x ∈ S then |v x| else 0 := by
          refine sum_le_sum fun i _ => ?_
          split_ifs with h
          · exact hmax _ (mem_univ _)
          · rw [hsupp _ h, abs_zero]
      _ = (#{i | KKL.flip i x ∈ S} : ℕ) * |v x| := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact le_of_mul_le_mul_right hbound hpos


/-! ### The sensitivity theorem -/

/-- The sensitivity of `f` at `x`: the number of coordinates whose flip changes `f`. -/
noncomputable def sens (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℕ :=
  #{i | f (KKL.flip i x) ≠ f x}

theorem χ_sq (y x : Fin n → Bool) : χ y x * χ y x = 1 := by
  simp only [χ, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => by split_ifs <;> norm_num

theorem χ_top_flip (i : Fin n) (x : Fin n → Bool) :
    χ (fun _ => true) (KKL.flip i x) = -χ (fun _ => true) x := by
  rw [χ_flip]
  simp

/-- **Gotsman–Linial**: a Boolean function of full degree has sensitivity at least `√n`. -/
theorem sens_full {f : (Fin n → Bool) → ℝ} (hf : IsBool f)
    (htop : fhat f (fun _ => true) ≠ 0) :
    ∃ x, √(n : ℝ) ≤ sens f x := by
  classical
  rcases n with _ | n
  · exact ⟨zero, by simp⟩
  set h : (Fin (n + 1) → Bool) → ℝ := fun x => f x * χ (fun _ => true) x with hh
  have hsq : ∀ x, h x * h x = 1 := fun x => by
    have h1 : f x * f x = 1 := by rcases hf x with h | h <;> rw [h] <;> norm_num
    calc h x * h x = (f x * f x) * (χ (fun _ => true) x * χ (fun _ => true) x) := by
          simp only [hh]; ring
      _ = 1 := by rw [h1, χ_sq, one_mul]
  have hpm : ∀ x, h x = 1 ∨ h x = -1 := fun x => mul_self_eq_one_iff.mp (hsq x)
  -- along an edge inside a level set of `h`, `f` changes
  have hkey : ∀ x i, h (KKL.flip i x) = h x → f (KKL.flip i x) ≠ f x := by
    intro x i hx he
    simp only [hh, χ_top_flip, he] at hx
    have h0 : h x = 0 := by simp only [hh]; linarith
    have := hsq x
    rw [h0] at this
    norm_num at this
  set P := univ.filter fun x => h x = 1 with hP
  set N := univ.filter fun x => ¬h x = 1 with hN
  have hcard : #P + #N = 2 ^ (n + 1) := by
    rw [hP, hN, card_filter_add_card_filter_not, card_univ]
    simp
  have hsum : ∑ x, h x = #P - #N := by
    have : ∀ x, h x = if h x = 1 then 1 else -1 := fun x => by
      rcases hpm x with e | e <;> simp [e]
    rw [sum_congr rfl fun x _ => this x, sum_ite, sum_const, sum_const, ← hP, ← hN]
    simp [sub_eq_add_neg]
  have hne : #P ≠ #N := by
    intro e
    apply htop
    rw [fhat, show ∑ x, f x * χ (fun _ => true) x = ∑ x, h x from rfl, hsum, e, sub_self,
      zero_div]
  have hlevel : ∀ T : Finset (Fin (n + 1) → Bool), (∀ x ∈ T, ∀ y ∈ T, h x = h y) →
      2 ^ n < #T → ∃ x, √((n + 1 : ℕ) : ℝ) ≤ sens f x := by
    intro T hT hbig
    obtain ⟨x, hx, hdeg⟩ := huang T hbig
    refine ⟨x, hdeg.trans ?_⟩
    exact_mod_cast card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hkey x i (hT _ hi _ hx)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine hlevel N (fun x hx y hy => ?_) (by rw [pow_succ] at hcard; omega)
    simp only [hN, mem_filter, mem_univ, true_and] at hx hy
    rcases hpm x with e | e <;> rcases hpm y with e' | e' <;> simp_all
  · refine hlevel P (fun x hx y hy => ?_) (by rw [pow_succ] at hcard; omega)
    simp only [hP, mem_filter, mem_univ, true_and] at hx hy
    rw [hx, hy]

/-- The coordinates of `S`, enumerated. -/
noncomputable def enum (S : Fin n → Bool) :
    {i // i ∈ univ.filter fun i => S i = true} ≃ Fin (wt S) :=
  (univ.filter fun i => S i = true).equivFin

/-- The `j`-th coordinate of `S`. -/
noncomputable def φ (S : Fin n → Bool) (j : Fin (wt S)) : Fin n := ((enum S).symm j).val

/-- The subcube on the coordinates of `S`, the others set to `0`. -/
noncomputable def emb (S : Fin n → Bool) (y : Fin (wt S) → Bool) : Fin n → Bool := fun i =>
  if h : S i = true then y (enum S ⟨i, by simpa using h⟩) else false

theorem S_φ (S : Fin n → Bool) (j : Fin (wt S)) : S (φ S j) = true := by
  have := ((enum S).symm j).property
  simp only [mem_filter, mem_univ, true_and] at this
  exact this

theorem φ_injective (S : Fin n → Bool) : Function.Injective (φ S) := fun _ _ h =>
  (enum S).symm.injective (Subtype.ext h)

theorem enum_φ (S : Fin n → Bool) (j : Fin (wt S)) {h} : enum S ⟨φ S j, h⟩ = j := by
  rw [show (⟨φ S j, h⟩ : {i // i ∈ univ.filter fun i => S i = true}) = (enum S).symm j from
    Subtype.ext rfl, Equiv.apply_symm_apply]

theorem emb_φ (S : Fin n → Bool) (y : Fin (wt S) → Bool) (j : Fin (wt S)) :
    emb S y (φ S j) = y j := by
  simp only [emb, S_φ, ↓reduceDIte, enum_φ]

theorem emb_flip (S : Fin n → Bool) (y : Fin (wt S) → Bool) (j : Fin (wt S)) :
    emb S (KKL.flip j y) = KKL.flip (φ S j) (emb S y) := by
  funext i
  by_cases hij : i = φ S j
  · subst hij
    rw [flip_self, emb_φ, emb_φ, flip_self]
  · rw [flip_ne hij]
    by_cases hi : S i = true
    · have : enum S ⟨i, by simpa using hi⟩ ≠ j := fun h => hij (by
        rw [← h, φ, Equiv.symm_apply_apply])
      simp only [emb, hi, ↓reduceDIte]
      rw [flip_ne this]
    · simp [emb, hi]

theorem χ_emb (S T : Fin n → Bool) (y : Fin (wt S) → Bool) :
    χ T (emb S y) = χ (fun j => T (φ S j)) y := by
  classical
  simp only [χ]
  rw [← prod_filter_mul_prod_filter_not univ (fun i => S i = true)]
  have hout : ∏ i ∈ univ.filter (fun i => ¬S i = true),
      (if (T i && emb S y i) = true then (-1 : ℝ) else 1) = 1 :=
    prod_eq_one fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi
      simp [emb, hi]
  rw [hout, mul_one, ← prod_coe_sort]
  rw [← Equiv.prod_comp (enum S).symm]
  refine prod_congr rfl fun j _ => ?_
  rw [show ((enum S).symm j : Fin n) = φ S j from rfl, emb_φ]

/-- **The sensitivity theorem** (Huang 2019): a Boolean function of degree `d` has a point of
sensitivity at least `√d`. Here `S` is a top Fourier coefficient: `f̂(S) ≠ 0` and every nonzero
coefficient has weight at most `|S|`. -/
theorem sensitivity {f : (Fin n → Bool) → ℝ} (hf : IsBool f) {S : Fin n → Bool}
    (hS : fhat f S ≠ 0) (hdeg : ∀ T, fhat f T ≠ 0 → wt T ≤ wt S) :
    ∃ x, √(wt S : ℝ) ≤ sens f x := by
  classical
  set g : (Fin (wt S) → Bool) → ℝ := fun y => f (emb S y) with hg
  have hgB : IsBool g := fun y => hf _
  -- the top coefficient of the restriction is `f̂(S)`
  have hcoef : fhat g (fun _ => true) = fhat f S := by
    have h2 : (2 : ℝ) ^ wt S ≠ 0 := by positivity
    have hsum : ∑ y, g y * χ (fun _ => true) y = fhat f S * 2 ^ wt S := by
      calc ∑ y, g y * χ (fun _ => true) y
          = ∑ y, ∑ T, fhat f T * (χ (fun j => T (φ S j)) y * χ (fun _ => true) y) := by
            refine sum_congr rfl fun y _ => ?_
            rw [show g y = f (emb S y) from rfl, ← inversion f (emb S y), sum_mul]
            exact sum_congr rfl fun T _ => by rw [χ_emb]; ring
        _ = ∑ T, fhat f T * (if (fun j => T (φ S j)) = fun _ => true then 2 ^ wt S else 0) := by
            rw [sum_comm]
            exact sum_congr rfl fun T _ => by rw [← mul_sum, sum_χ_mul]
        _ = fhat f S * 2 ^ wt S := by
            rw [sum_eq_single S]
            · have : (fun j => S (φ S j)) = fun _ => true := funext fun j => S_φ S j
              simp only [this, ↓reduceIte]
            · intro T _ hTS
              by_cases hT : fhat f T = 0
              · rw [hT, zero_mul]
              split_ifs with htop
              · exfalso
                apply hTS
                have hsub : (univ.filter fun i => S i = true) ⊆
                    univ.filter fun i => T i = true := by
                  intro i hi
                  simp only [mem_filter, mem_univ, true_and] at hi ⊢
                  have := congrFun htop (enum S ⟨i, by simpa using hi⟩)
                  simpa [φ] using this
                have heq := eq_of_subset_of_card_le hsub (hdeg T hT)
                funext i
                have := congrArg (i ∈ ·) heq
                simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
                cases hTi : T i <;> cases hSi : S i <;> simp_all
              · rw [mul_zero]
            · simp
    rw [fhat, hsum, mul_div_cancel_right₀ _ h2]
  obtain ⟨y, hy⟩ := sens_full hgB (hcoef ▸ hS)
  refine ⟨emb S y, hy.trans ?_⟩
  have : sens g y ≤ sens f (emb S y) := by
    refine card_le_card_of_injOn (φ S) (fun j hj => ?_) (φ_injective S).injOn
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
    simpa [hg, emb_flip] using hj
  exact_mod_cast this

end Huang

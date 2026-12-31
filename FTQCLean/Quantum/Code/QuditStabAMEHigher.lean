/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.QuditStabAMEEven
import FTQCLean.Stabilizer.PrimePower

/-!
# Higher-Length Stabilizer AME States: `AME(11, 4)` and `AME(12, q)` Classification

We extend the self-dual stabilizer AME machinery of `QuditStabAME.lean` and `QuditStabAMEEven.lean`
with:

1. **Fraction-free kernel-sound Gaussian elimination (`QuditStabAME.gaussColRank`)**: an `O(k³)`
   division-free column-rank verifier over any integral domain, certifying full column rank of
   arbitrary rectangular and square submatrices in `decide +kernel` without computing factorial
   determinants or field inverses.
2. **Symmetric circulant graph-state AME criterion**
   (`QuditStabAME.exists_selfDualSympF_of_symmCircGraph`) over any finite field `F`: a symmetric
   `n × n` circulant adjacency matrix `A` gives an `[[n, 0, δ + 1]]_{|F|}` stabilizer state
   whenever every `(n - δ) × δ` off-diagonal block `A_{Sᶜ, S}` (`|S| = δ`, `0 ∈ S`) has full
   column rank `δ`.
3. **Odd prime-power stabilizer purity bridge**
   (`FieldStabCode.exists_isQuditPure_of_selfDualSympF`) and **general quadratic-extension
   Hermitian-unitary MDS bridge** (`QuditStabAME.exists_selfDualSympF_of_quadExtFMDS`) over any
   finite field `K` (handling both prime fields `ZMod p` and odd prime-power fields such as
   `GF(9)` uniformly).

## Main results

* `QCode.exists_ame_eleven_ququart`: **`AME(11, 4)`** (`((11, 1, 6))_4`, IQOQI Open Problem 35)
  via the 6-regular symmetric circulant graph state `(0, 0, 0, 1, ω, ω, ω, ω, 1, 0, 0)` over
  `GF(4)`.
* `QCode.exists_ame_twelve_ququint`, `QCode.exists_ame_eleven_ququint`: **`AME(12, 5)`**
  (`[[12, 0, 7]]_5`; Bevins–Bidav 2026) and **`AME(11, 5)`** (`[[11, 0, 6]]_5`) via a
  `ℤ₃`-invariant Hermitian self-dual `[12, 6, 7]_{25}` MDS code over `GF(25)` and puncturing.
* `QCode.exists_ame_twelve_qusept`, `QCode.exists_ame_eleven_qusept`: **`AME(12, 7)`** and
  **`AME(11, 7)`** via a `ℤ₃`-block-circulant Hermitian self-dual `[12, 6, 7]_{49}` MDS code.
* `QCode.exists_ame_twelve_quooct`, `QCode.exists_ame_eleven_quooct`: **`AME(12, 8)`** and
  **`AME(11, 8)`** via a `ℤ₃`-block-circulant Hermitian self-dual `[12, 6, 7]_{64}` MDS code over
  `GF(8)[t]/(t² + t + 1)`.
* `QCode.exists_ame_twelve_qunine`, `QCode.exists_ame_eleven_qunine`: **`AME(12, 9)`** and
  **`AME(11, 9)`** via a `ℤ₃`-block-circulant Hermitian self-dual `[12, 6, 7]_{81}` MDS code over
  `GF(9)[u]/(u² - (1 + i))`.
* `QCode.exists_ame_twelve_of_primePow_factors_ge_five` and
  **`QCode.exists_ame_twelve_primePow_iff`**: composite existence of `AME(12, d)` for every `d ≥ 1`
  with prime-power factors `≥ 5`, and the **complete prime-power classification**
  `AME(12, p ^ e) ↔ 5 ≤ p ^ e` for every prime `p`, `e ≥ 1`.
* `QCode.exists_ame_eleven_of_primePow_factors_ge_four` and
  `QCode.exists_ame_eleven_of_primePow_ge_four`: composite existence of `AME(11, d)` for every
  `d ≥ 1` with prime-power factors `≥ 4` (every prime power `q ≥ 4`).
* `QCode.exists_ame_nine_primePow_iff`, `QCode.exists_ame_ten_primePow_iff`: **complete
  prime-power classifications `AME(9, p ^ e) ↔ 3 ≤ p ^ e` and `AME(10, p ^ e) ↔ 3 ≤ p ^ e`**.

## References

* M. Grassl and M. Rötteler, *Quantum MDS codes over small fields*, ISIT 2015, 1104–1108.
* F. Huber and M. Grassl, *Quantum Codes of Maximal Distance and Highly Entangled Subspaces*,
  Quantum 4, 284 (2020), arXiv:1907.07733, Table 1.
* S. Bevins and Y. Bidav, *Symmetry-guided constructions of absolutely maximally entangled states
  in five open cases* (2026).
-/

open scoped BigOperators Matrix
open Finset Module

namespace QuditStabAME

/-! ### Fraction-free kernel-sound Gaussian elimination -/

section Gauss

/-- Dot product of two lists over a ring. -/
def dotL {R : Type*} [CommRing R] : List R → List R → R
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

theorem dotL_zero_right {R : Type*} [CommRing R] :
    ∀ (r x : List R), (∀ a ∈ x, a = 0) → dotL r x = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, hx => by
    have hb : b = 0 := hx b (by simp)
    have hbs : ∀ c ∈ bs, c = 0 := fun c hc => hx c (by simp [hc])
    simp [dotL, hb, dotL_zero_right as bs hbs]

theorem dotL_zipWith_elim {R : Type*} [CommRing R] (p c : R) :
    ∀ (cs pt xs : List R), cs.length = pt.length →
      dotL (List.zipWith (fun y q => p * y - c * q) cs pt) xs =
        p * dotL cs xs - c * dotL pt xs
  | [], [], _, _ => by simp [dotL]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _ => by simp [dotL]
  | y :: cs, q :: pt, x :: xs, h => by
    have hlen : cs.length = pt.length := Nat.succ.inj h
    simp only [List.zipWith_cons_cons, dotL]
    rw [dotL_zipWith_elim p c cs pt xs hlen]
    ring

theorem dotL_ofFn {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (f g : Fin m → R), dotL (List.ofFn f) (List.ofFn g) = ∑ i : Fin m, f i * g i
  | 0, _, _ => by simp [dotL]
  | m + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, dotL, Fin.sum_univ_succ, dotL_ofFn]

theorem dotL_map {R α : Type*} [CommRing R] (f g : α → R) :
    ∀ (l : List α), dotL (l.map f) (l.map g) = (l.map fun i => f i * g i).sum
  | [] => by simp [dotL]
  | a :: as => by simp [dotL, dotL_map]

/-- Find the first row with a nonzero leading entry. -/
def findPivot {R : Type*} [Zero R] [DecidableEq R] :
    List (List R) → Option (R × List R × List (List R))
  | [] => none
  | r :: rs =>
    match r with
    | c :: cs =>
      if c ≠ 0 then some (c, cs, rs)
      else
        match findPivot rs with
        | none => none
        | some (p, pt, rest) => some (p, pt, r :: rest)
    | [] => findPivot rs

theorem findPivot_spec {R : Type*} [Zero R] [DecidableEq R] :
    ∀ {rows : List (List R)} {p : R} {pt : List R} {rest : List (List R)},
      findPivot rows = some (p, pt, rest) →
      p ≠ 0 ∧ (p :: pt) ∈ rows ∧ ∀ r ∈ rest, r ∈ rows
  | [], _, _, _, h => by simp [findPivot] at h
  | r :: rs, p, pt, rest, h => by
    cases r with
    | nil =>
      simp only [findPivot] at h
      obtain ⟨hp, hmem, hsub⟩ := findPivot_spec h
      exact ⟨hp, List.mem_cons_of_mem _ hmem, fun x hx => List.mem_cons_of_mem _ (hsub x hx)⟩
    | cons c cs =>
      simp only [findPivot] at h
      split_ifs at h with hc
      · cases h
        exact ⟨hc, List.mem_cons_self .., fun x hx => List.mem_cons_of_mem _ hx⟩
      · cases hfp : findPivot rs with
        | none => simp [hfp] at h
        | some val =>
          rcases val with ⟨p', pt', rest'⟩
          simp only [hfp, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          obtain ⟨hp, hmem, hsub⟩ := findPivot_spec hfp
          refine ⟨hp, List.mem_cons_of_mem _ hmem, fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hsub x hx')

/-- Fraction-free elimination of the leading column using pivot `(p, pt)`. -/
def rowElim {R : Type*} [CommRing R] [DecidableEq R] (p : R) (pt : List R)
    (rows : List (List R)) : List (List R) :=
  rows.map fun r =>
    match r with
    | [] => []
    | c :: cs =>
      if c = 0 then cs
      else List.zipWith (fun y q => p * y - c * q) cs pt

/-- Fraction-free Gaussian elimination checking that `rows` has full column rank `k`. -/
def gaussColRank {R : Type*} [CommRing R] [DecidableEq R] : ℕ → List (List R) → Bool
  | 0, _ => true
  | k + 1, rows =>
    match findPivot rows with
    | none => false
    | some (p, pt, rest) => gaussColRank k (rowElim p pt rest)

/-- Soundness of `gaussColRank`: if `gaussColRank k rows = true`, then the only vector `x` of
length `k` orthogonal to every length-`k` row in `rows` is the zero vector. -/
theorem gaussColRank_sound {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] :
    ∀ (k : ℕ) (rows : List (List R)) (x : List R),
      x.length = k →
      gaussColRank k rows = true →
      (∀ r ∈ rows, r.length = k ∧ dotL r x = 0) →
      ∀ a ∈ x, a = 0
  | 0, _, x, hlen, _, _ => by
    cases x with
    | nil => intro _ ha; cases ha
    | cons _ _ => simp at hlen
  | k + 1, rows, x, hlen, hok, horth => by
    cases x with
    | nil => simp at hlen
    | cons x₀ xs =>
      have hxs_len : xs.length = k := Nat.succ.inj hlen
      simp only [gaussColRank] at hok
      cases hfp : findPivot rows with
      | none => simp [hfp] at hok
      | some val =>
        rcases val with ⟨p, pt, rest⟩
        simp only [hfp] at hok
        obtain ⟨hp0, hp_mem, hrest_sub⟩ := findPivot_spec hfp
        obtain ⟨hp_len, hp_dot⟩ := horth (p :: pt) hp_mem
        have hpt_len : pt.length = k := Nat.succ.inj hp_len
        have hxs_zero : ∀ a ∈ xs, a = 0 := by
          refine gaussColRank_sound k (rowElim p pt rest) xs hxs_len hok ?_
          intro r' hr'
          obtain ⟨r, hr_rest, rfl⟩ := List.mem_map.1 hr'
          obtain ⟨hr_len, hr_dot⟩ := horth r (hrest_sub r hr_rest)
          cases r with
          | nil => simp at hr_len
          | cons c cs =>
            have hcs_len : cs.length = k := Nat.succ.inj hr_len
            dsimp only
            split_ifs with hc0
            · refine ⟨hcs_len, ?_⟩
              simpa [dotL, hc0] using hr_dot
            · refine ⟨by simp [hcs_len, hpt_len], ?_⟩
              rw [dotL_zipWith_elim p c cs pt xs (hcs_len.trans hpt_len.symm)]
              simp only [dotL] at hr_dot hp_dot
              linear_combination p * hr_dot - c * hp_dot
        have hpt_zero : dotL pt xs = 0 := dotL_zero_right pt xs hxs_zero
        simp only [dotL, hpt_zero, add_zero] at hp_dot
        have hx₀ : x₀ = 0 := (mul_eq_zero.1 hp_dot).resolve_left hp0
        intro a ha
        rcases List.mem_cons.1 ha with rfl | hmem
        · exact hx₀
        · exact hxs_zero a hmem

/-- All strictly ordered `k`-element sublists of `l`. -/
def chooseLists {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: as => (chooseLists k as).map (a :: ·) ++ chooseLists (k + 1) as

theorem mem_chooseLists_of_pairwise {α : Type*} [LinearOrder α] :
    ∀ (l xs : List α), l.Pairwise (· < ·) → xs.Pairwise (· < ·) →
      (∀ x ∈ xs, x ∈ l) → xs ∈ chooseLists xs.length l
  | _, [], _, _, _ => by
    cases ‹List α› <;> simp [chooseLists]
  | [], _ :: _, _, _, hsub => by
    have := hsub _ (List.mem_cons_self ..)
    simp at this
  | a :: as, x :: xs, hl, hxs, hsub => by
    have hl_pair := List.pairwise_cons.1 hl
    have hxs_pair := List.pairwise_cons.1 hxs
    rcases List.mem_cons.1 (hsub x (List.mem_cons_self ..)) with rfl | hx_as
    · simp only [List.length_cons, chooseLists, List.mem_append, List.mem_map]
      left
      refine ⟨xs, mem_chooseLists_of_pairwise as xs hl_pair.2 hxs_pair.2 fun y hy => ?_, rfl⟩
      rcases List.mem_cons.1 (hsub y (List.mem_cons_of_mem _ hy)) with rfl | hy_as
      · exact absurd (hxs_pair.1 y hy) (lt_irrefl _)
      · exact hy_as
    · simp only [List.length_cons, chooseLists, List.mem_append]
      right
      refine mem_chooseLists_of_pairwise as (x :: xs) hl_pair.2 hxs fun y hy => ?_
      rcases List.mem_cons.1 (hsub y hy) with hy_eq | hy_as
      · exfalso
        have hax : a < x := hl_pair.1 x hx_as
        rcases List.mem_cons.1 hy with hya | hy_xs
        · exact lt_irrefl _ (hy_eq ▸ hya ▸ hax)
        · exact lt_asymm hax (hy_eq ▸ hxs_pair.1 y hy_xs)
      · exact hy_as

theorem pairwise_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [List.getElem_finRange, Fin.lt_def, hij]

/-- Computable `O(k³)` check that every nonempty square submatrix of `Mᵀ` has full column rank. -/
def allSubmatrixGaussInv {R : Type*} [CommRing R] [DecidableEq R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) : Bool :=
  (List.range k).all fun m0 =>
    let m := m0 + 1
    let subs := chooseLists m (List.finRange k)
    subs.all fun rs =>
      subs.all fun cs =>
        gaussColRank m (rs.map fun r => cs.map fun c => M c r)

theorem mulVec_submatrix_transpose_eq_zero_of_allSubmatrixGaussInv
    {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] {k m : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (hinv : allSubmatrixGaussInv M = true)
    (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (cEmb rEmb : Fin m ↪o Fin k) (w : Fin m → R)
    (hw : (M.submatrix cEmb rEmb)ᵀ.mulVec w = 0) : w = 0 := by
  have hm0 : m - 1 ∈ List.range k := List.mem_range.2 (by omega)
  have hm_eq : m - 1 + 1 = m := by omega
  simp only [allSubmatrixGaussInv, List.all_eq_true] at hinv
  have h1 := hinv (m - 1) hm0
  rw [hm_eq] at h1
  have hcs_pw : (List.ofFn cEmb).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    exact cEmb.strictMono (by simpa [Fin.lt_def] using hij)
  have hrs_pw : (List.ofFn rEmb).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    exact rEmb.strictMono (by simpa [Fin.lt_def] using hij)
  have hcs_mem : List.ofFn cEmb ∈ chooseLists m (List.finRange k) := by
    have h := mem_chooseLists_of_pairwise (List.finRange k) (List.ofFn cEmb)
      (pairwise_finRange k) hcs_pw (fun _ _ => List.mem_finRange _)
    simpa [List.length_ofFn] using h
  have hrs_mem : List.ofFn rEmb ∈ chooseLists m (List.finRange k) := by
    have h := mem_chooseLists_of_pairwise (List.finRange k) (List.ofFn rEmb)
      (pairwise_finRange k) hrs_pw (fun _ _ => List.mem_finRange _)
    simpa [List.length_ofFn] using h
  have hgauss : gaussColRank m
      ((List.ofFn rEmb).map fun r => (List.ofFn cEmb).map fun c => M c r) = true :=
    h1 (List.ofFn rEmb) hrs_mem (List.ofFn cEmb) hcs_mem
  have hall0 : ∀ a ∈ List.ofFn w, a = 0 := by
    refine gaussColRank_sound m _ (List.ofFn w) (List.length_ofFn) hgauss ?_
    intro row hrow
    obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.1 hrow
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hr_mem
    refine ⟨by simp, ?_⟩
    have hmap : ((List.ofFn cEmb).map fun c => M c (rEmb a)) =
        List.ofFn (fun b : Fin m => M (cEmb b) (rEmb a)) := by
      rw [List.map_ofFn]; rfl
    rw [hmap, dotL_ofFn]
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply] using
      congrFun hw a
  funext b
  exact hall0 (w b) (List.mem_ofFn.2 ⟨b, rfl⟩)

end Gauss

/-! ### Symmetric circulant graph-state AME criterion over any finite field `F` -/

section CirculantGraph

/-- Computable check that for a symmetric `n × n` circulant matrix `A i j = row (j - i)` over `F`,
every `(n - δ) × δ` off-diagonal block `A_{Sᶜ, S}` with `0 ∈ S` and `|S| = δ` has full column
rank `δ`. -/
def circOffDiagGaussInv {F : Type*} [CommRing F] [DecidableEq F] {n : ℕ}
    (row : Fin n → F) (δ : ℕ) : Bool :=
  match n with
  | 0 => false
  | m + 1 =>
    let rest := (List.finRange (m + 1)).tail
    (chooseLists (δ - 1) rest).all fun sRest =>
      let S := (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) :: sRest
      let Sc := (List.finRange (m + 1)).filter fun i => !(i ∈ S)
      gaussColRank δ (Sc.map fun i => S.map fun j => row (j - i))

/-- A symmetric `n × n` circulant graph state over a field `F` with full-column-rank off-diagonal
blocks of width `δ` yields a self-dual `F`-isotropic `[[n, 0, δ + 1]]_{|F|}` subspace. -/
theorem exists_selfDualSympF_of_symmCircGraph {F : Type*} [Field F] [DecidableEq F]
    {n δ : ℕ} (hn : 1 ≤ n) (hδ1 : 1 ≤ δ) (hδn : δ ≤ n)
    (row : Fin n → F) (hsym : ∀ i : Fin n, row (-i) = row i)
    (hcheck : circOffDiagGaussInv row δ = true) :
    ∃ W : Submodule F (Symp (Fin n) F),
      Symp.IsIsotropic W ∧ finrank F W = n ∧
      ∀ v ∈ W, v ≠ 0 → δ + 1 ≤ Symp.weight v := by
  have : NeZero n := ⟨by omega⟩
  let A : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => row (j - i)
  have hAsym : Aᵀ = A := by
    ext i j
    simp only [Matrix.transpose_apply, A, Matrix.of_apply]
    have hneg : i - j = -(j - i) := (neg_sub j i).symm
    rw [hneg, hsym]
  let toSymp : (Fin n → F) →ₗ[F] Symp (Fin n) F :=
    { toFun := fun x => Symp.mk x (A.mulVec x)
      map_add' := fun x y => by
        apply Symp.ext_xz <;> simp [Matrix.mulVec_add]
      map_smul' := fun c x => by
        apply Symp.ext_xz <;> simp [Matrix.mulVec_smul] }
  have hinj : Function.Injective toSymp := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext i
    exact congrFun hx (Sum.inl i)
  have hiso : Symp.IsIsotropic (LinearMap.range toSymp) := by
    rw [Symp.isIsotropic_iff]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [Symp.form_apply]
    simp only [toSymp, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Symp.z_mk]
    have heq : (A.mulVec x) ⬝ᵥ y = x ⬝ᵥ (A.mulVec y) := by
      simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : A i j = A j i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hAsym j) i
      rw [hij]; ring
    rw [heq, sub_self]
  have hdim : finrank F (LinearMap.range toSymp) = n := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hwt : ∀ v ∈ LinearMap.range toSymp, v ≠ 0 → δ + 1 ≤ Symp.weight v := by
    rintro _ ⟨x, rfl⟩ hne
    have hx0 : x ≠ 0 := fun h0 => hne (by simp [h0])
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ 0 := Function.ne_iff.1 hx0
    -- Shift by `i₀` so `0` lies in the support of `x'`.
    let x' : Fin n → F := fun i => x (i + i₀)
    have hAx' : ∀ i : Fin n, (A.mulVec x') i = (A.mulVec x) (i + i₀) := fun i => by
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, x']
      let eShift : Fin n ≃ Fin n := Equiv.addRight i₀
      exact Fintype.sum_equiv eShift _ _ fun j => by
        have hsub : eShift j - (i + i₀) = j - i := add_sub_add_right_eq_sub j i i₀
        rw [hsub]
        rfl
    have hwt_eq : Symp.weight (toSymp x') = Symp.weight (toSymp x) := by
      simp only [Symp.weight]
      let eShift : Fin n ≃ Fin n := Equiv.addRight i₀
      refine Finset.card_bij (fun i _ => eShift i) ?_ ?_ ?_
      · intro i hi
        rw [Symp.mem_support] at hi ⊢
        simpa [toSymp, x', hAx', eShift] using hi
      · intro i₁ _ i₂ _ h; exact eShift.injective h
      · intro j hj
        refine ⟨eShift.symm j, ?_, eShift.apply_symm_apply j⟩
        rw [Symp.mem_support] at hj ⊢
        have hadd : eShift.symm j + i₀ = j := eShift.apply_symm_apply j
        simpa [toSymp, x', hAx', hadd] using hj
    rw [← hwt_eq]
    by_contra hlt
    have hsupp_le : (Symp.support (toSymp x')).card ≤ δ := by
      change Symp.weight (toSymp x') ≤ δ; omega
    have h0_supp : (0 : Fin n) ∈ Symp.support (toSymp x') := by
      rw [Symp.mem_support]
      left
      simpa [toSymp, x'] using hi₀
    have hcompl_card : δ - (Symp.support (toSymp x')).card ≤ (Symp.support (toSymp x'))ᶜ.card := by
      have htot : (Symp.support (toSymp x')).card + (Symp.support (toSymp x'))ᶜ.card = n := by
        simp
      omega
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hcompl_card
    let S : Finset (Fin n) := Symp.support (toSymp x') ∪ U
    have hdisj : Disjoint (Symp.support (toSymp x')) U :=
      Finset.disjoint_left.2 fun a ha hUa => (Finset.mem_compl.1 (hU_sub hUa)) ha
    have hS_card : S.card = δ := by
      rw [Finset.card_union_of_disjoint hdisj, hU_card]; omega
    have h0_S : (0 : Fin n) ∈ S := Finset.mem_union_left U h0_supp
    cases n with
    | zero => omega
    | succ m =>
      simp only [circOffDiagGaussInv, List.all_eq_true] at hcheck
      let zeroFin : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
      have hzero_eq : (0 : Fin (m + 1)) = zeroFin := rfl
      let sRest : List (Fin (m + 1)) := (S.erase zeroFin).sort (· ≤ ·)
      have hsRest_len : sRest.length = δ - 1 := by
        rw [Finset.length_sort, Finset.card_erase_of_mem (hzero_eq ▸ h0_S), hS_card]
      have hsRest_pw : sRest.Pairwise (· < ·) := by
        have hsorted := Finset.pairwise_sort (S.erase zeroFin) (· ≤ ·)
        have hnd := Finset.sort_nodup (S.erase zeroFin) (· ≤ ·)
        rw [List.pairwise_iff_getElem] at hsorted ⊢
        intro a b ha hb hab
        have hle : sRest[a] ≤ sRest[b] := hsorted a b ha hb hab
        have hne : sRest[a] ≠ sRest[b] := fun heq =>
          (Nat.ne_of_lt hab) ((List.Nodup.getElem_inj_iff hnd).1 heq)
        exact lt_of_le_of_ne hle hne
      have htail_pw : ((List.finRange (m + 1)).tail).Pairwise (· < ·) := by
        have hpw := pairwise_finRange (m + 1)
        cases hr : List.finRange (m + 1) with
        | nil => simp
        | cons h t =>
          rw [hr] at hpw
          exact (List.pairwise_cons.1 hpw).2
      have hsRest_sub : ∀ y ∈ sRest, y ∈ (List.finRange (m + 1)).tail := by
        intro y hy
        have hy_er : y ∈ S.erase zeroFin := (Finset.mem_sort (· ≤ ·)).1 hy
        have hy_ne : y ≠ zeroFin := (Finset.mem_erase.1 hy_er).1
        have hfr : List.finRange (m + 1) = zeroFin :: (List.finRange (m + 1)).tail := by
          rw [List.finRange_succ]; rfl
        have hy_mem : y ∈ List.finRange (m + 1) := List.mem_finRange y
        rw [hfr] at hy_mem
        rcases List.mem_cons.1 hy_mem with rfl | htail
        · exact absurd rfl hy_ne
        · exact htail
      have hsRest_mem : sRest ∈ chooseLists (δ - 1) (List.finRange (m + 1)).tail := by
        have h := mem_chooseLists_of_pairwise (List.finRange (m + 1)).tail sRest
          htail_pw hsRest_pw hsRest_sub
        rwa [hsRest_len] at h
      have hgauss := hcheck sRest hsRest_mem
      let Slist : List (Fin (m + 1)) := zeroFin :: sRest
      have hSlist_mem : ∀ j : Fin (m + 1), j ∈ Slist ↔ j ∈ S := by
        intro j
        simp only [Slist, List.mem_cons, sRest, Finset.mem_sort, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hj⟩)
          · exact hzero_eq ▸ h0_S
          · exact hj
        · intro hj
          by_cases h0 : j = zeroFin
          · exact Or.inl h0
          · exact Or.inr ⟨h0, hj⟩
      have hSlist_nd : Slist.Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, Finset.sort_nodup (S.erase zeroFin) (· ≤ ·)⟩
        intro hmem
        have := (Finset.mem_sort (· ≤ ·)).1 hmem
        exact (Finset.mem_erase.1 this).1 rfl
      have hall0 : ∀ a ∈ Slist.map x', a = 0 := by
        refine gaussColRank_sound δ _ (Slist.map x') (by simp [Slist, hsRest_len]; omega)
          hgauss ?_
        intro r hr
        obtain ⟨i, hi_Sc, rfl⟩ := List.mem_map.1 hr
        refine ⟨by simp [hsRest_len]; omega, ?_⟩
        rw [dotL_map]
        have hi_notS : i ∉ S := by
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hi_Sc
          exact mt (hSlist_mem i).2 hi_Sc.2
        have hi_notSupp : i ∉ Symp.support (toSymp x') :=
          fun hs => hi_notS (Finset.mem_union_left U hs)
        have hAxi : (A.mulVec x') i = 0 := by
          by_contra hne0
          exact hi_notSupp ((Symp.mem_support).2 (Or.inr hne0))
        have hsum_eq : (Slist.map fun j => row (j - i) * x' j).sum =
            ∑ j ∈ S, row (j - i) * x' j := by
          rw [← List.sum_toFinset _ hSlist_nd]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j
          simp [hSlist_mem]
        rw [hsum_eq]
        have hfull : ∑ j ∈ S, row (j - i) * x' j = ∑ j : Fin (m + 1), row (j - i) * x' j := by
          refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_
          have hj_notSupp : j ∉ Symp.support (toSymp x') :=
            fun hs => hjS (Finset.mem_union_left U hs)
          have hxj : x' j = 0 := by
            by_contra hne0
            exact hj_notSupp ((Symp.mem_support).2 (Or.inl hne0))
          rw [hxj, mul_zero]
        rw [hfull]
        exact hAxi
      have hx'0 : x' zeroFin = 0 :=
        hall0 (x' zeroFin) (List.mem_map.2 ⟨zeroFin, List.mem_cons_self .., rfl⟩)
      exact hi₀ (by simpa [x', zeroFin] using hx'0)
  exact ⟨LinearMap.range toSymp, hiso, hdim, hwt⟩

end CirculantGraph

end QuditStabAME

/-! ### Odd-prime-power `GF(p^m)` self-dual stabilizer purity bridge -/

namespace FieldStabCode

private theorem projMatrix_span_singleton_gen {α : Type*} [Fintype α] [DecidableEq α]
    {ψ : α → ℂ} (hnorm : star ψ ⬝ᵥ ψ = 1) :
    (Submodule.span ℂ {ψ} : QCode α).projMatrix = Matrix.vecMulVec ψ (star ψ) := by
  let Q : QCode α := Submodule.span ℂ {ψ}
  apply Matrix.ext_of_mulVec_single
  intro s
  have hmem : ∀ w : α → ℂ, Q.projMatrix *ᵥ w = (star ψ ⬝ᵥ w) • ψ := fun w => by
    have hdecomp : w = (star ψ ⬝ᵥ w) • ψ + (w - (star ψ ⬝ᵥ w) • ψ) := by abel
    have h1 : Q.projMatrix *ᵥ ((star ψ ⬝ᵥ w) • ψ) = (star ψ ⬝ᵥ w) • ψ :=
      Q.projMatrix_mulVec_of_mem (Submodule.smul_mem Q _ (Submodule.subset_span rfl))
    have h2 : Q.projMatrix *ᵥ (w - (star ψ ⬝ᵥ w) • ψ) = 0 := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (Q.projMatrix_mulVec_mem (w - (star ψ ⬝ᵥ w) • ψ))
      have hdot0 : star ψ ⬝ᵥ (Q.projMatrix *ᵥ (w - (star ψ ⬝ᵥ w) • ψ)) = 0 := by
        rw [Q.star_dotProduct_projMatrix_mulVec (Submodule.subset_span rfl),
          dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm, mul_one, sub_self]
      rw [← hc, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hdot0
      rw [← hc, hdot0, zero_smul]
    conv_lhs => rw [hdecomp]
    rw [Matrix.mulVec_add, h1, h2, add_zero]
  rw [hmem]
  funext t
  simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]

private theorem exists_unit_span_eq {α : Type*} [Fintype α]
    {Q : QCode α} (h1 : finrank ℂ Q = 1) :
    ∃ ψ : α → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ Submodule.span ℂ {ψ} = Q := by
  obtain ⟨v, hv0, hvspan⟩ := finrank_eq_one_iff'.1 h1
  have hv_sum : star v.val ⬝ᵥ v.val = ((∑ i : α, ‖v.val i‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Pi.star_apply, Complex.conj_mul', ← Complex.ofReal_pow]
  have hv_pos : 0 < (star v.val ⬝ᵥ v.val).re := by
    rw [hv_sum, Complex.ofReal_re]
    have hne : ∃ i : α, v.val i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (Subtype.ext (funext h))
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨i₀, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi₀) 2⟩
  have hv_real : star v.val ⬝ᵥ v.val = ((star v.val ⬝ᵥ v.val).re : ℂ) := by
    rw [hv_sum, Complex.ofReal_re]
  set r : ℝ := Real.sqrt (star v.val ⬝ᵥ v.val).re
  have hr_pos : 0 < r := Real.sqrt_pos.2 hv_pos
  let ψ : α → ℂ := ((r : ℂ)⁻¹) • v.val
  have hnorm : star ψ ⬝ᵥ ψ = 1 := by
    dsimp only [ψ]
    rw [Pi.star_def, show (fun i => star (((r : ℂ)⁻¹ • v.val) i)) =
        star ((r : ℂ)⁻¹) • star v.val by funext i; simp [star_mul']]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hv_real]
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hv_pos.le]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hv_pos.ne')
  refine ⟨ψ, hnorm, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Q.smul_mem _ v.property
  · intro w hw
    obtain ⟨c, hc⟩ := hvspan ⟨w, hw⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨c * (r : ℂ), ?_⟩
    have hcw : c • v.val = w := congrArg Subtype.val hc
    rw [← hcw]
    dsimp only [ψ]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hr_pos.ne'), mul_one]

/-- Every self-dual `F`-isotropic subspace `W ≤ Symp ι F` (`F` a finite field of odd
characteristic `p`) of minimum symplectic weight at least `d'` produces a pure
`((|ι|, 1, d'))_{|F|}` quantum code (`QCode.IsQuditPure d'`). -/
theorem exists_isQuditPure_of_selfDualSympF
    {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule F (Symp ι F))
    (hiso : Symp.IsIsotropic W)
    (hdim : finrank F W = Fintype.card ι)
    {d' : ℕ} (hwt : ∀ v ∈ W, v ≠ 0 → d' ≤ Symp.weight v) :
    ∃ Q : QCode (ι → ZMod (Fintype.card F)), finrank ℂ Q = 1 ∧ Q.IsQuditPure d' := by
  classical
  have : NeZero (Fintype.card F) := ⟨Fintype.card_ne_zero⟩
  let S : FieldStabCode p F ι := ofIsotropicF hp W hiso
  have hrank : S.rank = finrank (ZMod p) F * Fintype.card ι := by
    rw [FieldStabCode.rank, hat_ofIsotropicF]
    have hmul := Module.finrank_mul_finrank (ZMod p) F W
    rw [hdim] at hmul
    exact hmul.symm
  have hfin1 : finrank ℂ S.codeSpace = 1 := by
    have h := S.finrank_codeSpace.2
    rw [hrank, Nat.sub_self, pow_zero] at h
    exact h
  have hcardS : Nat.card S = Fintype.card F ^ Fintype.card ι := by
    have h := S.finrank_codeSpace_mul_card
    rw [hfin1, one_mul] at h
    exact h
  obtain ⟨ψ₀, hnorm₀, hspan₀⟩ := exists_unit_span_eq hfin1
  have hproj : S.projector = Matrix.vecMulVec ψ₀ (star ψ₀) := by
    rw [S.projector_eq_projMatrix, ← hspan₀, projMatrix_span_singleton_gen hnorm₀]
  let e : ZMod (Fintype.card F) ≃ F := Fintype.equivOfCardEq (ZMod.card _)
  let ψ : (ι → ZMod (Fintype.card F)) → ℂ := fun x => ψ₀ (fun i => e (x i))
  have hnorm : star ψ ⬝ᵥ ψ = 1 := by
    let eAll : (ι → ZMod (Fintype.card F)) ≃ (ι → F) := Equiv.arrowCongr (Equiv.refl ι) e
    have heq : star ψ ⬝ᵥ ψ = star ψ₀ ⬝ᵥ ψ₀ := by
      simp only [dotProduct, Pi.star_apply, ψ]
      exact Fintype.sum_equiv eAll _ _ fun _ => rfl
    rw [heq, hnorm₀]
  refine ⟨Submodule.span ℂ {ψ}, finrank_span_singleton fun h0 => by simp [h0] at hnorm, ?_⟩
  rw [QCode.isQuditPure_span_singleton_iff_isUniformMarginal hnorm]
  intro T hT r r'
  let mergeF : ({i // i ∈ T} → F) → ({i // i ∉ T} → F) → (ι → F) :=
    fun a b i => if h : i ∈ T then a ⟨i, h⟩ else b ⟨i, h⟩
  let rF : {i // i ∈ T} → F := fun i => e (r i)
  let rF' : {i // i ∈ T} → F := fun i => e (r' i)
  let eExt : ({i // i ∉ T} → ZMod (Fintype.card F)) ≃ ({i // i ∉ T} → F) :=
    Equiv.arrowCongr (Equiv.refl _) e
  have hmerge : ∀ (x : {i // i ∈ T} → ZMod (Fintype.card F))
      (c : {i // i ∉ T} → ZMod (Fintype.card F)),
      (fun i => e (QCode.mergeCfg T x c i)) = mergeF (fun i => e (x i)) (eExt c) := by
    intro x c; funext i; by_cases hi : i ∈ T <;> simp [QCode.mergeCfg, mergeF, hi, eExt]
  have hstep1 :
      (∑ c : {i // i ∉ T} → ZMod (Fintype.card F),
        ψ (QCode.mergeCfg T r c) * star (ψ (QCode.mergeCfg T r' c))) =
      ∑ cF : {i // i ∉ T} → F, S.projector (mergeF rF cF) (mergeF rF' cF) := by
    rw [Fintype.sum_equiv eExt _ (fun cF => S.projector (mergeF rF cF) (mergeF rF' cF)) fun c => ?_]
    dsimp only [ψ]
    rw [hmerge r c, hmerge r' c, hproj, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [hstep1]
  simp only [FieldStabCode.projector, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    ← Finset.mul_sum, hcardS]
  rw [Finset.sum_comm]
  have hP_zero : ∀ P : FieldPauli p F ι, P ∈ S → P ≠ 1 →
      ∑ cF : {i // i ∉ T} → F, FieldPauli.toMatrix P (mergeF rF cF) (mergeF rF' cF) = 0 := by
    intro P hPS hP1
    have hvW : P.toSymp ∈ W := by
      have : P.toSymp ∈ S.hat := FieldStabCode.toSymp_mem_hat hPS
      rwa [hat_ofIsotropicF, Submodule.restrictScalars_mem] at this
    have hv0 : P.toSymp ≠ 0 := fun h0 => hP1 (S.eq_one_of_toSymp_eq_zero hPS h0)
    have hge : d' ≤ Symp.weight P.toSymp := hwt P.toSymp hvW hv0
    have hnot_sub : ¬ Symp.support P.toSymp ⊆ T := fun hsub => by
      have := Finset.card_le_card hsub
      exact absurd (hge.trans this) (not_le.2 hT)
    obtain ⟨i₀, hi₀_supp, hi₀_notT⟩ := Finset.not_subset.1 hnot_sub
    rw [Symp.mem_support] at hi₀_supp
    by_cases hx0 : P.x i₀ ≠ 0
    · refine Finset.sum_eq_zero fun cF _ => ?_
      rw [GenPauli.toMatrix_apply]
      split_ifs with heq
      · exfalso
        have h := congrFun heq i₀
        simp only [mergeF, hi₀_notT, ↓reduceDIte, Pi.add_apply] at h
        exact hx0
          (by simpa using (add_left_cancel (a := cF ⟨i₀, hi₀_notT⟩) (by simpa using h)).symm)
      · rfl
    · push Not at hx0
      have hz0 : P.z i₀ ≠ 0 := hi₀_supp.resolve_left (by change ¬ P.x i₀ ≠ 0; exact not_not.2 hx0)
      let eSplit : ({i // i ∉ T} → F) ≃ F × ({j : {i // i ∉ T} // j.val ≠ i₀} → F) :=
        { toFun := fun c => (c ⟨i₀, hi₀_notT⟩, fun j => c j.val)
          invFun := fun p j => if h : j.val = i₀ then p.1 else p.2 ⟨j, h⟩
          left_inv := fun c => by
            funext j
            by_cases h : j.val = i₀
            · dsimp only
              rw [dite_eq_left h]
              congr 1
              exact Subtype.ext h.symm
            · simp [h]
          right_inv := fun p => by
            ext
            · simp
            · rename_i j; simp [j.property] }
      rw [Fintype.sum_equiv eSplit _ (fun p =>
        FieldPauli.toMatrix P (mergeF rF (eSplit.symm p)) (mergeF rF' (eSplit.symm p)))
        (fun c => by rw [eSplit.symm_apply_apply])]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_eq_zero fun cRest _ => ?_
      let ψTr : AddChar F ℂ :=
        (QuditPauli.phaseChar p).compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom
      have hprim : ψTr.IsPrimitive := FieldPauli.isPrimitive_phaseChar_trace p F
      have hcond_indep : ∀ y : F,
          (mergeF rF (eSplit.symm (y, cRest)) = mergeF rF' (eSplit.symm (y, cRest)) + P.x) ↔
          (mergeF rF (eSplit.symm (0, cRest)) = mergeF rF' (eSplit.symm (0, cRest)) + P.x) := by
        intro y
        constructor <;> intro h <;> funext j <;> by_cases hjT : j ∈ T
        · have := congrFun h j; simpa [mergeF, hjT] using this
        · by_cases hji : j = i₀
          · subst hji; simp [mergeF, hi₀_notT, eSplit, hx0]
          · have := congrFun h j; simpa [mergeF, hjT, eSplit, hji] using this
        · have := congrFun h j; simpa [mergeF, hjT] using this
        · by_cases hji : j = i₀
          · subst hji; simp [mergeF, hi₀_notT, eSplit, hx0]
          · have := congrFun h j; simpa [mergeF, hjT, eSplit, hji] using this
      by_cases hcond :
          mergeF rF (eSplit.symm (0, cRest)) = mergeF rF' (eSplit.symm (0, cRest)) + P.x
      · have hfactor : ∀ y : F,
            FieldPauli.toMatrix P (mergeF rF (eSplit.symm (y, cRest)))
              (mergeF rF' (eSplit.symm (y, cRest))) =
            (QuditPauli.phaseChar p P.phase *
              ψTr (P.z ⬝ᵥ mergeF rF' (eSplit.symm (0, cRest)))) * ψTr (P.z i₀ * y) := by
          intro y
          rw [GenPauli.toMatrix_apply, ite_eq_left ((hcond_indep y).2 hcond)]
          change QuditPauli.phaseChar p P.phase *
            ψTr (P.z ⬝ᵥ mergeF rF' (eSplit.symm (y, cRest))) = _
          rw [mul_assoc, ← AddChar.map_add_eq_mul]
          congr 2
          simp only [dotProduct]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have h0 : mergeF rF' (eSplit.symm (0, cRest)) i₀ = 0 := by
            simp [mergeF, hi₀_notT, eSplit]
          have hy : mergeF rF' (eSplit.symm (y, cRest)) i₀ = y := by
            simp [mergeF, hi₀_notT, eSplit]
          have hrest : ∑ j ∈ Finset.univ.erase i₀,
              P.z j * mergeF rF' (eSplit.symm (y, cRest)) j =
              ∑ j ∈ Finset.univ.erase i₀,
              P.z j * mergeF rF' (eSplit.symm (0, cRest)) j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hji : j ≠ i₀ := (Finset.mem_erase.1 hj).1
            by_cases hjT : j ∈ T <;> simp [mergeF, hjT, eSplit, hji]
          rw [h0, hy, hrest, mul_zero, zero_add, add_comm]
        simp_rw [hfactor, ← Finset.mul_sum]
        have hsum0 : ∑ y : F, ψTr (P.z i₀ * y) = 0 :=
          AddChar.sum_eq_zero_of_ne_one (hprim hz0)
        rw [hsum0, mul_zero]
      · refine Finset.sum_eq_zero fun y _ => ?_
        rw [GenPauli.toMatrix_apply, ite_eq_right (mt (hcond_indep y).1 hcond)]
  rw [Finset.sum_eq_single (1 : FieldPauli p F ι)]
  · simp only [map_one, Matrix.one_apply]
    have hiff_eq : ∀ cF : {i // i ∉ T} → F, mergeF rF cF = mergeF rF' cF ↔ r = r' := by
      intro cF
      constructor
      · intro h
        funext i
        apply e.injective
        have := congrFun h i.val
        simpa [mergeF, i.property, rF, rF'] using this
      · intro h
        subst h
        rfl
    simp_rw [hiff_eq]
    by_cases hrr : r = r'
    · simp only [hrr, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_subtype_compl, Fintype.card_coe, nsmul_eq_mul, mul_one]
      have hd0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hle : T.card ≤ Fintype.card ι := Finset.card_le_univ T
      have hsub : Fintype.card ι - T.card + T.card = Fintype.card ι := Nat.sub_add_cancel hle
      push_cast
      calc ((Fintype.card F : ℂ) ^ Fintype.card ι)⁻¹ *
            (Fintype.card F : ℂ) ^ (Fintype.card ι - T.card)
          = ((Fintype.card F : ℂ) ^ (Fintype.card ι - T.card + T.card))⁻¹ *
            (Fintype.card F : ℂ) ^ (Fintype.card ι - T.card) := by rw [hsub]
        _ = ((Fintype.card F : ℂ) ^ T.card)⁻¹ *
            (((Fintype.card F : ℂ) ^ (Fintype.card ι - T.card))⁻¹ *
              (Fintype.card F : ℂ) ^ (Fintype.card ι - T.card)) := by
            rw [pow_add, mul_inv, mul_comm (((Fintype.card F : ℂ) ^ _)⁻¹), mul_assoc]
        _ = ((Fintype.card F : ℂ) ^ T.card)⁻¹ := by
            rw [inv_mul_cancel₀ (pow_ne_zero _ hd0), mul_one]
    · simp [hrr]
  · intro P hPS hP1
    exact hP_zero P (Finset.mem_filter.1 hPS).2 hP1
  · intro h1
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, S.toSubgroup.one_mem⟩) h1

end FieldStabCode

/-! ### General quadratic extension `QuadExtF K r` and fast-Gauss MDS bridges -/

namespace QuditStabAME

/-- Quadratic extension `K[α]/(α² = r)` over an arbitrary field `K` (`r` a non-square in `K`). -/
@[ext]
structure QuadExtF (K : Type*) (r : K) where
  re : K
  im : K
  deriving DecidableEq

namespace QuadExtF

section Ring

variable {K : Type*} [CommRing K] {r : K}

instance : Zero (QuadExtF K r) := ⟨⟨0, 0⟩⟩
instance : One (QuadExtF K r) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExtF K r) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (QuadExtF K r) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (QuadExtF K r) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (QuadExtF K r) :=
  ⟨fun x y => ⟨x.re * y.re + r * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : SMul K (QuadExtF K r) := ⟨fun a x => ⟨a * x.re, a * x.im⟩⟩

/-- Frobenius conjugation `a + b α ↦ a - b α`. -/
def conj (x : QuadExtF K r) : QuadExtF K r := ⟨x.re, -x.im⟩

/-- Field norm `N(a + b α) = a² - r b²`. -/
def norm (x : QuadExtF K r) : K := x.re * x.re - r * x.im * x.im

@[simp] theorem zero_re : (0 : QuadExtF K r).re = 0 := rfl
@[simp] theorem zero_im : (0 : QuadExtF K r).im = 0 := rfl
@[simp] theorem one_re : (1 : QuadExtF K r).re = 1 := rfl
@[simp] theorem one_im : (1 : QuadExtF K r).im = 0 := rfl
@[simp] theorem add_re (x y : QuadExtF K r) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : QuadExtF K r) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : QuadExtF K r) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : QuadExtF K r) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : QuadExtF K r) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : QuadExtF K r) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : QuadExtF K r) :
    (x * y).re = x.re * y.re + r * x.im * y.im := rfl
@[simp] theorem mul_im (x y : QuadExtF K r) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem smul_re (a : K) (x : QuadExtF K r) : (a • x).re = a * x.re := rfl
@[simp] theorem smul_im (a : K) (x : QuadExtF K r) : (a • x).im = a * x.im := rfl
@[simp] theorem conj_re (x : QuadExtF K r) : x.conj.re = x.re := rfl
@[simp] theorem conj_im (x : QuadExtF K r) : x.conj.im = -x.im := rfl

instance : CommRing (QuadExtF K r) where
  add_assoc a b c := by ext <;> (simp; ring)
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> (simp; ring)
  mul_assoc a b c := by ext <;> (simp; ring)
  left_distrib a b c := by ext <;> (simp; ring)
  right_distrib a b c := by ext <;> (simp; ring)
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> (simp; ring)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : Module K (QuadExtF K r) where
  one_smul x := by ext <;> simp
  mul_smul a₁ a₂ x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a₁ a₂ x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

def linearEquivProd : QuadExtF K r ≃ₗ[K] K × K where
  toFun x := (x.re, x.im)
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ne_zero_iff (x : QuadExtF K r) : x ≠ 0 ↔ x.re ≠ 0 ∨ x.im ≠ 0 := by
  constructor
  · intro hx; by_contra h; push Not at h; exact hx (QuadExtF.ext h.1 h.2)
  · rintro (hr | hi) h
    · exact hr (by rw [h]; rfl)
    · exact hi (by rw [h]; rfl)

theorem sum_im {ι : Type*} (s : Finset ι) (f : ι → QuadExtF K r) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem conj_zero : conj (0 : QuadExtF K r) = 0 := by ext <;> simp

theorem conj_add (x y : QuadExtF K r) : conj (x + y) = conj x + conj y := by
  ext
  · simp
  · simp; ring

theorem conj_sum {ι : Type*} (s : Finset ι) (f : ι → QuadExtF K r) :
    conj (∑ i ∈ s, f i) = ∑ i ∈ s, conj (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conj_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, conj_add, ih]

theorem conj_mul (x y : QuadExtF K r) : conj (x * y) = conj x * conj y := by
  ext
  · simp
  · simp; ring

theorem mul_conj_im (x y : QuadExtF K r) :
    (x * y.conj).im = x.im * y.re - x.re * y.im := by
  simp [sub_eq_add_neg, add_comm]

end Ring

section Field

variable {K : Type*} [Field K] {r : K}

theorem norm_ne_zero (hr : ∀ a : K, a * a ≠ r) {x : QuadExtF K r} (hx : x ≠ 0) :
    norm x ≠ 0 := by
  intro hn
  rw [norm, sub_eq_zero] at hn
  by_cases hi : x.im = 0
  · rw [hi, mul_zero] at hn
    exact hx (QuadExtF.ext (mul_self_eq_zero.1 hn) hi)
  · apply hr (x.re * x.im⁻¹)
    have h1 : x.re * x.re = r * (x.im * x.im) := by simpa [mul_assoc] using hn
    calc (x.re * x.im⁻¹) * (x.re * x.im⁻¹)
        = (x.re * x.re) * (x.im⁻¹ * x.im⁻¹) := by ring
      _ = (r * (x.im * x.im)) * (x.im⁻¹ * x.im⁻¹) := by rw [h1]
      _ = r * ((x.im * x.im⁻¹) * (x.im * x.im⁻¹)) := by ring
      _ = r := by rw [mul_inv_cancel₀ hi]; ring

@[instance_reducible]
def fieldOfNonSquare (hr : ∀ a : K, a * a ≠ r) : Field (QuadExtF K r) where
  __ := (inferInstance : CommRing (QuadExtF K r))
  inv := fun x => ⟨x.re * (norm x)⁻¹, -(x.im * (norm x)⁻¹)⟩
  inv_zero := by
    change (⟨(0 : K) * (norm (0 : QuadExtF K r))⁻¹,
      -((0 : K) * (norm (0 : QuadExtF K r))⁻¹)⟩ : QuadExtF K r) = 0
    ext <;> simp
  mul_inv_cancel x hx := by
    have hn : norm x ≠ 0 := norm_ne_zero hr hx
    ext
    · change x.re * (x.re * (norm x)⁻¹) + r * x.im * -(x.im * (norm x)⁻¹) = 1
      have hfac : x.re * (x.re * (norm x)⁻¹) + r * x.im * -(x.im * (norm x)⁻¹) =
          norm x * (norm x)⁻¹ := by simp only [norm]; ring
      rw [hfac, mul_inv_cancel₀ hn]
    · change x.re * -(x.im * (norm x)⁻¹) + x.im * (x.re * (norm x)⁻¹) = 0
      ring
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QuadExtF.re h)⟩
  nnqsmul := _
  qsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul_def := fun _ _ => rfl

end Field

end QuadExtF

/-- Hermitian-unitary MDS matrix over `QuadExtF K r ≅ 𝔽_{q²}` certified by fraction-free Gaussian
elimination produces a self-dual `K`-isotropic `[[2k, 0, k + 1]]_{|K|}` subspace. -/
theorem exists_selfDualSympF_of_quadExtFMDS
    {K : Type*} [Field K] [DecidableEq K] {r : K} (hr : ∀ a : K, a * a ≠ r)
    {k : ℕ} (M : Matrix (Fin k) (Fin k) (QuadExtF K r))
    (hunit : ∀ i j : Fin k, ∑ l : Fin k, M i l * (M j l).conj = if i = j then -1 else 0)
    (hmds : allSubmatrixGaussInv M = true) :
    ∃ W : Submodule K (Symp (Fin (2 * k)) K),
      Symp.IsIsotropic W ∧ finrank K W = 2 * k ∧
      ∀ v ∈ W, v ≠ 0 → k + 1 ≤ Symp.weight v := by
  let encode : (Fin k → QuadExtF K r) → (Fin k ⊕ Fin k → QuadExtF K r) :=
    fun u => Sum.elim u (Mᵀ.mulVec u)
  let toSymp : (Fin k → QuadExtF K r) →ₗ[K] Symp (Fin k ⊕ Fin k) K :=
    { toFun := fun u => Symp.mk (fun t => (encode u t).re) (fun t => (encode u t).im)
      map_add' := fun u v => by
        apply Symp.ext_xz <;> funext t <;> cases t with
        | inl i => simp [encode]
        | inr j => simp [encode, Matrix.mulVec_add]
      map_smul' := fun a u => by
        apply Symp.ext_xz <;> funext t <;> cases t with
        | inl i => simp [encode]
        | inr j =>
          have hmul : ∀ i : Fin k, M i j * (a • u i) = a • (M i j * u i) := fun i => by
            ext <;> (simp; ring)
          have hsum : (Mᵀ.mulVec (a • u)) j = a • (Mᵀ.mulVec u) j := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, hmul]
            rw [Finset.smul_sum]
          simp [encode, hsum] }
  have hinj : Function.Injective toSymp := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    funext i
    have hre : (u i).re = 0 := by simpa [toSymp, encode] using congrFun hu (Sum.inl (Sum.inl i))
    have him : (u i).im = 0 := by simpa [toSymp, encode] using congrFun hu (Sum.inr (Sum.inl i))
    exact QuadExtF.ext hre him
  have hdim_dom : finrank K (Fin k → QuadExtF K r) = 2 * k := by
    have : Module.Finite K (QuadExtF K r) :=
      Module.Finite.equiv (QuadExtF.linearEquivProd (K := K) (r := r)).symm
    have h2 : finrank K (QuadExtF K r) = 2 := by
      rw [(QuadExtF.linearEquivProd (K := K) (r := r)).finrank_eq, Module.finrank_prod,
        Module.finrank_self]
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, h2, mul_comm]
  have hiso : Symp.IsIsotropic (LinearMap.range toSymp) := by
    rw [Symp.isIsotropic_iff]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    have hherm : ∑ t : Fin k ⊕ Fin k, encode u t * (encode v t).conj = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [encode, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, QuadExtF.conj_sum, QuadExtF.conj_mul]
      have hrhs : ∑ j : Fin k, (∑ i : Fin k, M i j * u i) *
            ∑ l : Fin k, (M l j).conj * (v l).conj =
          -(∑ i : Fin k, u i * (v i).conj) := by
        calc ∑ j : Fin k, (∑ i : Fin k, M i j * u i) *
                ∑ l : Fin k, (M l j).conj * (v l).conj
            = ∑ j : Fin k, ∑ i : Fin k, ∑ l : Fin k,
                u i * (v l).conj * (M i j * (M l j).conj) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
          _ = ∑ i : Fin k, ∑ l : Fin k, u i * (v l).conj *
                ∑ j : Fin k, M i j * (M l j).conj := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
          _ = ∑ i : Fin k, ∑ l : Fin k, u i * (v l).conj * (if i = l then -1 else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
              rw [hunit i l]
          _ = -(∑ i : Fin k, u i * (v i).conj) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => by simp
      rw [hrhs, add_neg_cancel]
    have him0 : (∑ t : Fin k ⊕ Fin k, encode u t * (encode v t).conj).im = 0 := by
      rw [hherm, QuadExtF.zero_im]
    rw [QuadExtF.sum_im] at him0
    simp_rw [QuadExtF.mul_conj_im] at him0
    rw [Symp.form_apply]
    simp only [toSymp, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Symp.z_mk, dotProduct,
      ← Finset.sum_sub_distrib]
    exact him0
  have hwt : ∀ v ∈ LinearMap.range toSymp, v ≠ 0 → k + 1 ≤ Symp.weight v := by
    rintro _ ⟨u, rfl⟩ hne
    have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
    let S : Finset (Fin k) := Finset.univ.filter fun i => u i ≠ 0
    let T : Finset (Fin k) := Finset.univ.filter fun j => (Mᵀ.mulVec u) j ≠ 0
    have hwt_eq : Symp.weight (toSymp u) = S.card + T.card := by
      rw [Symp.weight, Symp.support]
      have hcard : (Finset.univ.filter fun t : Fin k ⊕ Fin k =>
          (toSymp u) (Sum.inl t) ≠ 0 ∨ (toSymp u) (Sum.inr t) ≠ 0).card =
          (Finset.univ.filter fun t : Fin k ⊕ Fin k => encode u t ≠ 0).card := by
        congr 1; ext t; rw [Finset.mem_filter, Finset.mem_filter]
        simp [toSymp, QuadExtF.ne_zero_iff]
      rw [hcard, Finset.card_filter, Fintype.sum_sum_type]
      simp only [encode, Sum.elim_inl, Sum.elim_inr, S, T, Finset.card_filter]
      rfl
    rw [hwt_eq]
    by_contra hlt
    have hSpos : 1 ≤ S.card := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
      exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have hSk : S.card ≤ k := by
      simpa using Finset.card_le_univ S
    have hTc_card : S.card ≤ Tᶜ.card := by
      have hsum : T.card + Tᶜ.card = k := by simp
      omega
    obtain ⟨R, hRTc, hRcard⟩ := Finset.exists_subset_card_eq hTc_card
    let cEmb : Fin S.card ↪o Fin k := S.orderEmbOfFin rfl
    let rEmb : Fin S.card ↪o Fin k := R.orderEmbOfFin hRcard
    have hsub_zero : (M.submatrix cEmb rEmb)ᵀ.mulVec (u ∘ cEmb) = 0 := by
      funext a
      have haR : rEmb a ∈ R := Finset.orderEmbOfFin_mem R hRcard a
      have haT : rEmb a ∉ T := Finset.mem_compl.1 (hRTc haR)
      have hv0 : (Mᵀ.mulVec u) (rEmb a) = 0 := by
        by_contra hne0
        exact haT (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne0⟩)
      simp only [Pi.zero_apply]
      rw [← hv0]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hiS => ?_]
      · exact Finset.sum_bij (fun (b : Fin S.card) _ => cEmb b)
          (fun b _ => Finset.orderEmbOfFin_mem S rfl b)
          (fun b₁ _ b₂ _ h => cEmb.injective h)
          (fun i hiS => by
            let eS := S.orderIsoOfFin rfl
            obtain ⟨b, hb⟩ := eS.surjective ⟨i, hiS⟩
            exact ⟨b, Finset.mem_univ _, congrArg Subtype.val hb⟩)
          fun _ _ => rfl
      · have hui : u i = 0 := by
          by_contra hne0
          exact hiS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne0⟩)
        rw [hui, mul_zero]
    have hu_sub0 : u ∘ cEmb = 0 := by
      let _ : Field (QuadExtF K r) := QuadExtF.fieldOfNonSquare hr
      exact mulVec_submatrix_transpose_eq_zero_of_allSubmatrixGaussInv M hmds hSpos hSk
        cEmb rEmb (u ∘ cEmb) hsub_zero
    have h0mem : cEmb ⟨0, hSpos⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, hSpos⟩
    have hne0 : u (cEmb ⟨0, hSpos⟩) ≠ 0 := (Finset.mem_filter.1 h0mem).2
    exact hne0 (congrFun hu_sub0 ⟨0, hSpos⟩)
  let eIdx : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    Fintype.equivOfCardEq (by simp [two_mul])
  obtain ⟨W', hiso', hdim', hwt'⟩ := EvenFieldStabCode.exists_selfDualSympF_equiv eIdx
    (LinearMap.range toSymp) hiso
    (by rw [LinearMap.finrank_range_of_inj hinj, hdim_dom, Fintype.card_sum, Fintype.card_fin,
      two_mul]) hwt
  exact ⟨W', hiso', by simpa using hdim', hwt'⟩

/-- Fast-Gaussian version of `exists_selfDualSympF_of_artinSchreierMDS` in characteristic `2`. -/
theorem exists_selfDualSympF_of_artinSchreierGaussMDS
    {K : Type*} [Field K] [DecidableEq K] [CharP K 2] {c : K}
    (hc : ∀ a : K, a * a + a ≠ c) {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (ArtinSchreier K c))
    (hunit : ∀ i j : Fin k, ∑ l : Fin k, M i l * (M j l).conj = if i = j then 1 else 0)
    (hmds : allSubmatrixGaussInv M = true) :
    ∃ W : Submodule K (Symp (Fin (2 * k)) K),
      Symp.IsIsotropic W ∧ finrank K W = 2 * k ∧
      ∀ v ∈ W, v ≠ 0 → k + 1 ≤ Symp.weight v := by
  let encode : (Fin k → ArtinSchreier K c) → (Fin k ⊕ Fin k → ArtinSchreier K c) :=
    fun u => Sum.elim u (Mᵀ.mulVec u)
  let toSymp : (Fin k → ArtinSchreier K c) →ₗ[K] Symp (Fin k ⊕ Fin k) K :=
    { toFun := fun u => Symp.mk (fun t => (encode u t).re) (fun t => (encode u t).im)
      map_add' := fun u v => by
        apply Symp.ext_xz <;> funext t <;> cases t with
        | inl i => simp [encode]
        | inr j => simp [encode, Matrix.mulVec_add]
      map_smul' := fun a u => by
        apply Symp.ext_xz <;> funext t <;> cases t with
        | inl i => simp [encode]
        | inr j =>
          have hmul : ∀ i : Fin k, M i j * (a • u i) = a • (M i j * u i) := fun i => by
            ext <;> (simp; ring)
          have hsum : (Mᵀ.mulVec (a • u)) j = a • (Mᵀ.mulVec u) j := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, hmul]
            rw [Finset.smul_sum]
          simp [encode, hsum] }
  have hinj : Function.Injective toSymp := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    funext i
    have hre : (u i).re = 0 := by simpa [toSymp, encode] using congrFun hu (Sum.inl (Sum.inl i))
    have him : (u i).im = 0 := by simpa [toSymp, encode] using congrFun hu (Sum.inr (Sum.inl i))
    exact ArtinSchreier.ext hre him
  have hdim_dom : finrank K (Fin k → ArtinSchreier K c) = 2 * k := by
    have : Module.Finite K (ArtinSchreier K c) :=
      Module.Finite.equiv (ArtinSchreier.linearEquivProd (K := K) (c := c)).symm
    have h2 : finrank K (ArtinSchreier K c) = 2 := by
      rw [(ArtinSchreier.linearEquivProd (K := K) (c := c)).finrank_eq, Module.finrank_prod,
        Module.finrank_self]
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, h2, mul_comm]
  have hiso : Symp.IsIsotropic (LinearMap.range toSymp) := by
    rw [Symp.isIsotropic_iff]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    have hherm : ∑ t : Fin k ⊕ Fin k, encode u t * (encode v t).conj = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [encode, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, ArtinSchreier.conj_sum, ArtinSchreier.conj_mul]
      have hrhs : ∑ j : Fin k, (∑ i : Fin k, M i j * u i) *
            ∑ l : Fin k, (M l j).conj * (v l).conj =
          ∑ i : Fin k, u i * (v i).conj := by
        calc ∑ j : Fin k, (∑ i : Fin k, M i j * u i) *
                ∑ l : Fin k, (M l j).conj * (v l).conj
            = ∑ j : Fin k, ∑ i : Fin k, ∑ l : Fin k,
                u i * (v l).conj * (M i j * (M l j).conj) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
          _ = ∑ i : Fin k, ∑ l : Fin k, u i * (v l).conj *
                ∑ j : Fin k, M i j * (M l j).conj := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
          _ = ∑ i : Fin k, ∑ l : Fin k, u i * (v l).conj * (if i = l then 1 else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
              rw [hunit i l]
          _ = ∑ i : Fin k, u i * (v i).conj := by
              refine Finset.sum_congr rfl fun i _ => by simp
      rw [hrhs]
      ext <;> simp [CharTwo.add_self_eq_zero]
    have him0 : (∑ t : Fin k ⊕ Fin k, encode u t * (encode v t).conj).im = 0 := by
      rw [hherm, ArtinSchreier.zero_im]
    rw [ArtinSchreier.sum_im] at him0
    simp_rw [ArtinSchreier.mul_conj_im] at him0
    rw [Symp.form_apply]
    simp only [toSymp, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Symp.z_mk, dotProduct,
      ← Finset.sum_sub_distrib]
    exact him0
  have hwt : ∀ v ∈ LinearMap.range toSymp, v ≠ 0 → k + 1 ≤ Symp.weight v := by
    rintro _ ⟨u, rfl⟩ hne
    have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
    let S : Finset (Fin k) := Finset.univ.filter fun i => u i ≠ 0
    let T : Finset (Fin k) := Finset.univ.filter fun j => (Mᵀ.mulVec u) j ≠ 0
    have hwt_eq : Symp.weight (toSymp u) = S.card + T.card := by
      rw [Symp.weight, Symp.support]
      have hcard : (Finset.univ.filter fun t : Fin k ⊕ Fin k =>
          (toSymp u) (Sum.inl t) ≠ 0 ∨ (toSymp u) (Sum.inr t) ≠ 0).card =
          (Finset.univ.filter fun t : Fin k ⊕ Fin k => encode u t ≠ 0).card := by
        congr 1; ext t; rw [Finset.mem_filter, Finset.mem_filter]
        simp [toSymp, ArtinSchreier.ne_zero_iff]
      rw [hcard, Finset.card_filter, Fintype.sum_sum_type]
      simp only [encode, Sum.elim_inl, Sum.elim_inr, S, T, Finset.card_filter]
      rfl
    rw [hwt_eq]
    by_contra hlt
    have hSpos : 1 ≤ S.card := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
      exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have hSk : S.card ≤ k := by simpa using Finset.card_le_univ S
    have hTc_card : S.card ≤ Tᶜ.card := by
      have hsum : T.card + Tᶜ.card = k := by simp
      omega
    obtain ⟨R, hRTc, hRcard⟩ := Finset.exists_subset_card_eq hTc_card
    let cEmb : Fin S.card ↪o Fin k := S.orderEmbOfFin rfl
    let rEmb : Fin S.card ↪o Fin k := R.orderEmbOfFin hRcard
    have hsub_zero : (M.submatrix cEmb rEmb)ᵀ.mulVec (u ∘ cEmb) = 0 := by
      funext a
      have haR : rEmb a ∈ R := Finset.orderEmbOfFin_mem R hRcard a
      have haT : rEmb a ∉ T := Finset.mem_compl.1 (hRTc haR)
      have hv0 : (Mᵀ.mulVec u) (rEmb a) = 0 := by
        by_contra hne0
        exact haT (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne0⟩)
      simp only [Pi.zero_apply]
      rw [← hv0]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hiS => ?_]
      · exact Finset.sum_bij (fun (b : Fin S.card) _ => cEmb b)
          (fun b _ => Finset.orderEmbOfFin_mem S rfl b)
          (fun b₁ _ b₂ _ h => cEmb.injective h)
          (fun i hiS => by
            let eS := S.orderIsoOfFin rfl
            obtain ⟨b, hb⟩ := eS.surjective ⟨i, hiS⟩
            exact ⟨b, Finset.mem_univ _, congrArg Subtype.val hb⟩)
          fun _ _ => rfl
      · have hui : u i = 0 := by
          by_contra hne0
          exact hiS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne0⟩)
        rw [hui, mul_zero]
    have hu_sub0 : u ∘ cEmb = 0 := by
      let _ : Field (ArtinSchreier K c) := ArtinSchreier.fieldOfIrred hc
      exact mulVec_submatrix_transpose_eq_zero_of_allSubmatrixGaussInv M hmds hSpos hSk
        cEmb rEmb (u ∘ cEmb) hsub_zero
    have h0mem : cEmb ⟨0, hSpos⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, hSpos⟩
    have hne0 : u (cEmb ⟨0, hSpos⟩) ≠ 0 := (Finset.mem_filter.1 h0mem).2
    exact hne0 (congrFun hu_sub0 ⟨0, hSpos⟩)
  let eIdx : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    Fintype.equivOfCardEq (by simp [two_mul])
  obtain ⟨W', hiso', hdim', hwt'⟩ := EvenFieldStabCode.exists_selfDualSympF_equiv eIdx
    (LinearMap.range toSymp) hiso
    (by rw [LinearMap.finrank_range_of_inj hinj, hdim_dom, Fintype.card_sum, Fintype.card_fin,
      two_mul]) hwt
  exact ⟨W', hiso', by simpa using hdim', hwt'⟩

/-! ### Explicit `AME(11, 4)` circulant graph state over `GF(4)` -/

private def row11GF4 : Fin 11 → EvenGF4
  | 0 => ⟨0⟩ | 1 => ⟨0⟩ | 2 => ⟨0⟩ | 3 => ⟨1⟩ | 4 => ⟨2⟩
  | 5 => ⟨2⟩ | 6 => ⟨2⟩ | 7 => ⟨2⟩ | 8 => ⟨1⟩ | 9 => ⟨0⟩ | 10 => ⟨0⟩

private theorem row11GF4_sym : ∀ i : Fin 11, row11GF4 (-i) = row11GF4 i := by decide

private theorem row11GF4_ame : circOffDiagGaussInv row11GF4 5 = true := by decide +kernel

/-! ### Explicit `AME(12, 5)` and `AME(11, 5)` over `GF(25)` -/

private abbrev GF25F := QuadExtF (ZMod 5) 2

private def gf25Blk : Fin 2 → Fin 2 → Fin 3 → GF25F
  | 0, 0, 0 => ⟨1, 1⟩ | 0, 0, 1 => ⟨2, 1⟩ | 0, 0, 2 => ⟨1, 0⟩
  | 0, 1, 0 => ⟨3, 0⟩ | 0, 1, 1 => ⟨2, 2⟩ | 0, 1, 2 => ⟨2, 1⟩
  | 1, 0, 0 => ⟨2, 3⟩ | 1, 0, 1 => ⟨0, 4⟩ | 1, 0, 2 => ⟨0, 1⟩
  | 1, 1, 0 => ⟨0, 4⟩ | 1, 1, 1 => ⟨1, 2⟩ | 1, 1, 2 => ⟨4, 0⟩

private def gf25Mat6 : Matrix (Fin 6) (Fin 6) GF25F :=
  fun i j =>
    gf25Blk ⟨i.val / 3, by omega⟩ ⟨j.val / 3, by omega⟩
      ⟨(j.val % 3 + 3 - i.val % 3) % 3, Nat.mod_lt _ (by decide)⟩

private theorem gf25Mat6_unitary :
    ∀ i j : Fin 6, ∑ l : Fin 6, gf25Mat6 i l * (gf25Mat6 j l).conj = if i = j then -1 else 0 := by
  decide +kernel

private theorem gf25Mat6_mds : allSubmatrixGaussInv gf25Mat6 = true := by decide +kernel

/-! ### Explicit `AME(12, 7)` and `AME(11, 7)` over `GF(49)` -/

private abbrev GF49F := QuadExtF (ZMod 7) 3

private def gf49A : Fin 3 → GF49F
  | 0 => ⟨1, 0⟩ | 1 => ⟨0, 1⟩ | 2 => ⟨0, 3⟩

private def gf49B : Fin 3 → GF49F
  | 0 => ⟨0, 3⟩ | 1 => ⟨5, 1⟩ | 2 => ⟨2, 4⟩

private def gf49Mat6 : Matrix (Fin 6) (Fin 6) GF49F :=
  fun i j =>
    let r := i.val % 3
    let c := j.val % 3
    match i.val / 3, j.val / 3 with
    | 0, 0 => gf49A ⟨(c + 3 - r) % 3, Nat.mod_lt _ (by decide)⟩
    | 0, 1 => gf49B ⟨(c + 3 - r) % 3, Nat.mod_lt _ (by decide)⟩
    | 1, 0 => -(gf49B ⟨(r + 3 - c) % 3, Nat.mod_lt _ (by decide)⟩).conj
    | _, _ => (gf49A ⟨(r + 3 - c) % 3, Nat.mod_lt _ (by decide)⟩).conj

private theorem gf49Mat6_unitary :
    ∀ i j : Fin 6, ∑ l : Fin 6, gf49Mat6 i l * (gf49Mat6 j l).conj = if i = j then -1 else 0 := by
  decide +kernel

private theorem gf49Mat6_mds : allSubmatrixGaussInv gf49Mat6 = true := by decide +kernel

/-! ### Explicit `AME(12, 8)` and `AME(11, 8)` over `GF(64)` -/

private abbrev GF64AS' := ArtinSchreier EvenGF8 ⟨1⟩

private def gf64A : Fin 3 → GF64AS'
  | 0 => ⟨⟨1⟩, ⟨0⟩⟩ | 1 => ⟨⟨0⟩, ⟨1⟩⟩ | 2 => ⟨⟨0⟩, ⟨2⟩⟩

private def gf64B : Fin 3 → GF64AS'
  | 0 => ⟨⟨6⟩, ⟨7⟩⟩ | 1 => ⟨⟨4⟩, ⟨0⟩⟩ | 2 => ⟨⟨6⟩, ⟨3⟩⟩

private def gf64Mat6 : Matrix (Fin 6) (Fin 6) GF64AS' :=
  fun i j =>
    let r := i.val % 3
    let c := j.val % 3
    match i.val / 3, j.val / 3 with
    | 0, 0 => gf64A ⟨(c + 3 - r) % 3, Nat.mod_lt _ (by decide)⟩
    | 0, 1 => gf64B ⟨(c + 3 - r) % 3, Nat.mod_lt _ (by decide)⟩
    | 1, 0 => (gf64B ⟨(r + 3 - c) % 3, Nat.mod_lt _ (by decide)⟩).conj
    | _, _ => (gf64A ⟨(r + 3 - c) % 3, Nat.mod_lt _ (by decide)⟩).conj

private theorem gf64Mat6_unitary :
    ∀ i j : Fin 6, ∑ l : Fin 6, gf64Mat6 i l * (gf64Mat6 j l).conj = if i = j then 1 else 0 := by
  decide +kernel

private theorem gf64Mat6_mds : allSubmatrixGaussInv gf64Mat6 = true := by decide +kernel

private theorem exists_selfDualSympF_twelve_quooct :
    ∃ W : Submodule EvenGF8 (Symp (Fin 12) EvenGF8),
      Symp.IsIsotropic W ∧ finrank EvenGF8 W = 12 ∧
      ∀ v ∈ W, v ≠ 0 → 7 ≤ Symp.weight v :=
  exists_selfDualSympF_of_artinSchreierGaussMDS gf64_irred gf64Mat6 gf64Mat6_unitary gf64Mat6_mds

/-! ### Explicit `GF(9)`, `GF(81)`, `AME(12, 9)`, and `AME(11, 9)` -/

private theorem zmod3_nonSquare_two' : ∀ a : ZMod 3, a * a ≠ (2 : ZMod 3) := by decide

private abbrev OddGF9 := QuadExtF (ZMod 3) 2

private instance : Fintype OddGF9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3)
    ⟨fun p => ⟨p.1, p.2⟩, fun x => (x.re, x.im), fun _ => rfl, fun _ => rfl⟩

private instance : Field OddGF9 :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  QuadExtF.fieldOfNonSquare zmod3_nonSquare_two'

private instance : CharP OddGF9 3 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_three).2 (by decide)

private instance : Algebra (ZMod 3) OddGF9 :=
  ZMod.algebra OddGF9 3

private theorem gf9_nonSquare_11 : ∀ a : OddGF9, a * a ≠ ⟨1, 1⟩ := by decide

private abbrev GF81F := QuadExtF OddGF9 ⟨1, 1⟩

private def gf81A : Fin 3 → GF81F
  | 0 => ⟨⟨1, 0⟩, ⟨0, 0⟩⟩ | 1 => ⟨⟨0, 0⟩, ⟨0, 1⟩⟩ | 2 => ⟨⟨0, 0⟩, ⟨0, 1⟩⟩

private def gf81B : Fin 3 → GF81F
  | 0 => ⟨⟨0, 1⟩, ⟨2, 1⟩⟩ | 1 => ⟨⟨1, 0⟩, ⟨0, 0⟩⟩ | 2 => ⟨⟨1, 2⟩, ⟨0, 2⟩⟩

private def gf81Mat6 : Matrix (Fin 6) (Fin 6) GF81F :=
  fun i j =>
    let r := i.val % 3
    let c := j.val % 3
    match i.val / 3, j.val / 3 with
    | 0, 0 => gf81A ⟨(c + 3 - r) % 3, Nat.mod_lt _ (by decide)⟩
    | 0, 1 => gf81B ⟨(c + 3 - r) % 3, Nat.mod_lt _ (by decide)⟩
    | 1, 0 => -(gf81B ⟨(r + 3 - c) % 3, Nat.mod_lt _ (by decide)⟩).conj
    | _, _ => (gf81A ⟨(r + 3 - c) % 3, Nat.mod_lt _ (by decide)⟩).conj

private theorem gf81Mat6_unitary :
    ∀ i j : Fin 6, ∑ l : Fin 6, gf81Mat6 i l * (gf81Mat6 j l).conj = if i = j then -1 else 0 := by
  decide +kernel

private theorem gf81Mat6_mds : allSubmatrixGaussInv gf81Mat6 = true := by decide +kernel

private theorem exists_selfDualSympF_twelve_qunine :
    ∃ W : Submodule OddGF9 (Symp (Fin 12) OddGF9),
      Symp.IsIsotropic W ∧ finrank OddGF9 W = 12 ∧
      ∀ v ∈ W, v ≠ 0 → 7 ≤ Symp.weight v :=
  exists_selfDualSympF_of_quadExtFMDS gf9_nonSquare_11 gf81Mat6 gf81Mat6_unitary gf81Mat6_mds

end QuditStabAME

/-! ### Explicit `AME(11, 4)`, `AME(12, 5/7/8/9)`, `AME(11, 5/7/8/9)`, and classifications -/

namespace QCode

private theorem exists_ame_cast_higher {n d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (h : d₁ = d₂)
    (hQ : ∃ Q : QCode (Fin n → ZMod d₁), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1)) :
    ∃ Q : QCode (Fin n → ZMod d₂), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) := by
  subst h; exact hQ

/-- **Existence of `AME(11, 4)` (`((11, 1, 6))_4`)** (IQOQI Open Problem 35): constructed as the
6-regular symmetric circulant graph state `(0, 0, 0, 1, ω, ω, ω, ω, 1, 0, 0)` over `GF(4)`. -/
theorem exists_ame_eleven_ququart :
    ∃ Q : QCode (Fin 11 → ZMod 4), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSympF_of_symmCircGraph
    (n := 11) (δ := 5) (by omega) (by omega) (by omega)
    QuditStabAME.row11GF4 QuditStabAME.row11GF4_sym QuditStabAME.row11GF4_ame
  have hcard : Fintype.card QuditStabAME.EvenGF4 = 4 :=
    (Fintype.card_congr ⟨QuditStabAME.EvenGF4.val, QuditStabAME.EvenGF4.mk,
      fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin 4)
  exact exists_ame_cast_higher (n := 11) hcard
    (EvenFieldStabCode.exists_isQuditPure_of_selfDualSympF W hiso (by simpa using hdim) hwt)

/-- **Existence of `AME(12, 5)` (`[[12, 0, 7]]_5`)** (Bevins–Bidav 2026): constructed from a
`ℤ₃`-invariant Hermitian self-dual `[12, 6, 7]_{25}` MDS code over `GF(25)`. -/
theorem exists_ame_twelve_ququint :
    ∃ Q : QCode (Fin 12 → ZMod 5), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSympF_of_quadExtFMDS
    QuditStabAME.zmod5_nonSquare_two QuditStabAME.gf25Mat6 QuditStabAME.gf25Mat6_unitary
    QuditStabAME.gf25Mat6_mds
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 5) W hiso
    (by simpa using hdim) hwt

/-- **Existence of `AME(11, 5)` (`[[11, 0, 6]]_5`)**: obtained by puncturing `AME(12, 5)`. -/
theorem exists_ame_eleven_ququint :
    ∃ Q : QCode (Fin 11 → ZMod 5), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSympF_of_quadExtFMDS
    QuditStabAME.zmod5_nonSquare_two QuditStabAME.gf25Mat6 QuditStabAME.gf25Mat6_unitary
    QuditStabAME.gf25Mat6_mds
  obtain ⟨W', hiso', hdim', hwt'⟩ :=
    QuditStabCode.exists_selfDualSymp_pred (n := 11) (d' := 6) (by omega) W hiso hdim hwt
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 5) W' hiso'
    (by simpa using hdim') hwt'

/-- **Existence of `AME(12, 7)` (`[[12, 0, 7]]_7`)**: constructed from a `ℤ₃`-block-circulant
Hermitian self-dual `[12, 6, 7]_{49}` MDS code over `GF(49)`. -/
theorem exists_ame_twelve_qusept :
    ∃ Q : QCode (Fin 12 → ZMod 7), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSympF_of_quadExtFMDS
    QuditStabAME.zmod7_nonSquare_three QuditStabAME.gf49Mat6 QuditStabAME.gf49Mat6_unitary
    QuditStabAME.gf49Mat6_mds
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 7) W hiso
    (by simpa using hdim) hwt

/-- **Existence of `AME(11, 7)` (`[[11, 0, 6]]_7`)**: obtained by puncturing `AME(12, 7)`. -/
theorem exists_ame_eleven_qusept :
    ∃ Q : QCode (Fin 11 → ZMod 7), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSympF_of_quadExtFMDS
    QuditStabAME.zmod7_nonSquare_three QuditStabAME.gf49Mat6 QuditStabAME.gf49Mat6_unitary
    QuditStabAME.gf49Mat6_mds
  obtain ⟨W', hiso', hdim', hwt'⟩ :=
    QuditStabCode.exists_selfDualSymp_pred (n := 11) (d' := 6) (by omega) W hiso hdim hwt
  exact QuditStabCode.exists_isQuditPure_of_selfDualSymp (by decide : Odd 7) W' hiso'
    (by simpa using hdim') hwt'

/-- **Existence of `AME(12, 8)` (`((12, 1, 7))_8`)**: constructed from a `ℤ₃`-block-circulant
Hermitian self-dual `[12, 6, 7]_{64}` MDS code over `GF(8)[t]/(t² + t + 1)`. -/
theorem exists_ame_twelve_quooct :
    ∃ Q : QCode (Fin 12 → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 := by
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSympF_twelve_quooct
  have hcard : Fintype.card QuditStabAME.EvenGF8 = 8 :=
    (Fintype.card_congr ⟨QuditStabAME.EvenGF8.val, QuditStabAME.EvenGF8.mk,
      fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin 8)
  exact exists_ame_cast_higher (n := 12) hcard
    (EvenFieldStabCode.exists_isQuditPure_of_selfDualSympF W hiso (by simpa using hdim) hwt)

/-- **Existence of `AME(11, 8)` (`((11, 1, 6))_8`)**: obtained by puncturing `AME(12, 8)`. -/
theorem exists_ame_eleven_quooct :
    ∃ Q : QCode (Fin 11 → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSympF_twelve_quooct
  obtain ⟨W', hiso', hdim', hwt'⟩ :=
    EvenFieldStabCode.exists_selfDualSympF_pred (n := 11) (d' := 6) (by omega) W hiso hdim hwt
  have hcard : Fintype.card QuditStabAME.EvenGF8 = 8 :=
    (Fintype.card_congr ⟨QuditStabAME.EvenGF8.val, QuditStabAME.EvenGF8.mk,
      fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin 8)
  exact exists_ame_cast_higher (n := 11) hcard
    (EvenFieldStabCode.exists_isQuditPure_of_selfDualSympF W' hiso' (by simpa using hdim') hwt')

/-- **Existence of `AME(12, 9)` (`((12, 1, 7))_9`)**: constructed from a `ℤ₃`-block-circulant
Hermitian self-dual `[12, 6, 7]_{81}` MDS code over `GF(9)[u]/(u² - (1 + i))`. -/
theorem exists_ame_twelve_qunine :
    ∃ Q : QCode (Fin 12 → ZMod 9), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSympF_twelve_qunine
  have hcard : Fintype.card QuditStabAME.OddGF9 = 9 := by
    have h1 := Fintype.card_congr
      (⟨fun x : QuditStabAME.OddGF9 => (x.re, x.im), fun p => ⟨p.1, p.2⟩,
        fun _ => rfl, fun _ => rfl⟩ : QuditStabAME.OddGF9 ≃ ZMod 3 × ZMod 3)
    simpa [Fintype.card_prod, ZMod.card] using h1
  exact exists_ame_cast_higher (n := 12) hcard
    (FieldStabCode.exists_isQuditPure_of_selfDualSympF (p := 3) (by decide : Odd 3) W hiso
      (by simpa using hdim) hwt)

/-- **Existence of `AME(11, 9)` (`((11, 1, 6))_9`)**: obtained by puncturing `AME(12, 9)`. -/
theorem exists_ame_eleven_qunine :
    ∃ Q : QCode (Fin 11 → ZMod 9), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨W, hiso, hdim, hwt⟩ := QuditStabAME.exists_selfDualSympF_twelve_qunine
  obtain ⟨W', hiso', hdim', hwt'⟩ :=
    EvenFieldStabCode.exists_selfDualSympF_pred (n := 11) (d' := 6) (by omega) W hiso hdim hwt
  have hcard : Fintype.card QuditStabAME.OddGF9 = 9 := by
    have h1 := Fintype.card_congr
      (⟨fun x : QuditStabAME.OddGF9 => (x.re, x.im), fun p => ⟨p.1, p.2⟩,
        fun _ => rfl, fun _ => rfl⟩ : QuditStabAME.OddGF9 ≃ ZMod 3 × ZMod 3)
    simpa [Fintype.card_prod, ZMod.card] using h1
  exact exists_ame_cast_higher (n := 11) hcard
    (FieldStabCode.exists_isQuditPure_of_selfDualSympF (p := 3) (by decide : Odd 3) W' hiso'
      (by simpa using hdim') hwt')

/-! ### Prime-power and composite classifications for `n = 9, 10, 11, 12` -/

private theorem primePow_ne_six_ten {p e : ℕ} (hp : p.Prime) : p ^ e ≠ 6 ∧ p ^ e ≠ 10 := by
  refine ⟨fun h6 => ?_, fun h10 => ?_⟩
  · have h2 : 2 ∣ p ^ e := by omega
    have h3 : 3 ∣ p ^ e := by omega
    have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2)
    have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)
    omega
  · have h2 : 2 ∣ p ^ e := by omega
    have h5 : 5 ∣ p ^ e := by omega
    have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2)
    have hp5 : 5 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5)
    omega

private theorem exists_ame_twelve_of_primePow_factors_ge_five_aux (d : ℕ) :
    ∀ [NeZero d],
      (∀ p : ℕ, p.Prime → p ∣ d → 5 ≤ p ^ (d.factorization p)) →
      ∃ Q : QCode (Fin 12 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 := by
  induction d using Nat.recOnPrimeCoprime with
  | zero =>
    intro h0 _; exact absurd rfl (NeZero.ne 0)
  | prime_pow p e hp =>
    intro hpe hfac
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact exists_ame_cast_higher (n := 12) (pow_zero p).symm
        (QCode.exists_ame_of_primePow_factors_ge (n := 12) (d := 1) fun q hq hq1 =>
          absurd hq1 hq.not_dvd_one)
    · have hge5 : 5 ≤ p ^ e := by
        have h := hfac p hp (dvd_pow_self p he.ne')
        rwa [hp.factorization_pow, Finsupp.single_eq_same] at h
      by_cases hge11 : 11 ≤ p ^ e
      · exact QCode.exists_ame_of_primePow_ge (n := 12) hp he (by omega)
      · obtain ⟨hne6, hne10⟩ := primePow_ne_six_ten (e := e) hp
        have hcases : p ^ e = 5 ∨ p ^ e = 7 ∨ p ^ e = 8 ∨ p ^ e = 9 := by omega
        rcases hcases with h5 | h7 | h8 | h9
        · exact exists_ame_cast_higher (n := 12) h5.symm exists_ame_twelve_ququint
        · exact exists_ame_cast_higher (n := 12) h7.symm exists_ame_twelve_qusept
        · exact exists_ame_cast_higher (n := 12) h8.symm exists_ame_twelve_quooct
        · exact exists_ame_cast_higher (n := 12) h9.symm exists_ame_twelve_qunine
  | coprime a b ha hb hab iha ihb =>
    intro _ hfac
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have : NeZero a := ⟨ha0⟩
    have : NeZero b := ⟨hb0⟩
    have hfa : ∀ p : ℕ, p.Prime → p ∣ a → 5 ≤ p ^ (a.factorization p) := by
      intro p hp hpa
      have h := hfac p hp (dvd_mul_of_dvd_left hpa b)
      have hnotb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hfb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotb
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfb0, add_zero] at h
      exact h
    have hfb : ∀ p : ℕ, p.Prime → p ∣ b → 5 ≤ p ^ (b.factorization p) := by
      intro p hp hpb
      have h := hfac p hp (dvd_mul_of_dvd_right hpb a)
      have hnota : ¬ p ∣ a := fun hpa => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hfa0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnota
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfa0, zero_add] at h
      exact h
    exact QCode.exists_isQuditPure_mul (iha hfa) (ihb hfb)

/-- **Composite existence of `AME(12, d)`**: a 12-qudit `AME(12, d)` state exists for every
positive integer `d` whose prime-power factors `p ^ e ∥ d` are all at least `5` (combining
`AME(12, 5)`, `AME(12, 7)`, `AME(12, 8)`, `AME(12, 9)`, extended Reed–Solomon `AME(12, q)` for
prime powers `q ≥ 11`, and tensor-product closure). -/
theorem exists_ame_twelve_of_primePow_factors_ge_five {d : ℕ} [NeZero d]
    (hfac : ∀ p : ℕ, p.Prime → p ∣ d → 5 ≤ p ^ (d.factorization p)) :
    ∃ Q : QCode (Fin 12 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7 :=
  exists_ame_twelve_of_primePow_factors_ge_five_aux d hfac

/-- **Complete prime-power classification of `AME(12, q)`**: for every prime `p` and `e ≥ 1`,
a 12-party AME state of local dimension `q = p ^ e` exists if and only if `5 ≤ p ^ e` (matching
the universal shadow lower bound `five_le_dim_of_ame_twelve`). -/
theorem exists_ame_twelve_primePow_iff {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    (∃ Q : QCode (Fin 12 → ZMod (p ^ e)), finrank ℂ Q = 1 ∧ Q.IsQuditPure 7) ↔ 5 ≤ p ^ e := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hge2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  constructor
  · rintro ⟨Q, hK, hpure⟩
    exact Q.five_le_dim_of_ame_twelve hge2 hK hpure (by simp)
  · intro hge5
    refine exists_ame_twelve_of_primePow_factors_ge_five fun q hq hqd => ?_
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqd)
    subst hqp
    rwa [hp.factorization_pow, Finsupp.single_eq_same]

private theorem exists_ame_eleven_of_primePow_factors_ge_four_aux (d : ℕ) :
    ∀ [NeZero d],
      (∀ p : ℕ, p.Prime → p ∣ d → 4 ≤ p ^ (d.factorization p)) →
      ∃ Q : QCode (Fin 11 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  induction d using Nat.recOnPrimeCoprime with
  | zero =>
    intro h0 _; exact absurd rfl (NeZero.ne 0)
  | prime_pow p e hp =>
    intro hpe hfac
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact exists_ame_cast_higher (n := 11) (pow_zero p).symm
        (QCode.exists_ame_of_primePow_factors_ge (n := 11) (d := 1) fun q hq hq1 =>
          absurd hq1 hq.not_dvd_one)
    · have hge4 : 4 ≤ p ^ e := by
        have h := hfac p hp (dvd_pow_self p he.ne')
        rwa [hp.factorization_pow, Finsupp.single_eq_same] at h
      by_cases hge11 : 11 ≤ p ^ e
      · exact QCode.exists_ame_of_primePow_ge (n := 11) hp he (by omega)
      · obtain ⟨hne6, hne10⟩ := primePow_ne_six_ten (e := e) hp
        have hcases : p ^ e = 4 ∨ p ^ e = 5 ∨ p ^ e = 7 ∨ p ^ e = 8 ∨ p ^ e = 9 := by omega
        rcases hcases with h4 | h5 | h7 | h8 | h9
        · exact exists_ame_cast_higher (n := 11) h4.symm exists_ame_eleven_ququart
        · exact exists_ame_cast_higher (n := 11) h5.symm exists_ame_eleven_ququint
        · exact exists_ame_cast_higher (n := 11) h7.symm exists_ame_eleven_qusept
        · exact exists_ame_cast_higher (n := 11) h8.symm exists_ame_eleven_quooct
        · exact exists_ame_cast_higher (n := 11) h9.symm exists_ame_eleven_qunine
  | coprime a b ha hb hab iha ihb =>
    intro _ hfac
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have : NeZero a := ⟨ha0⟩
    have : NeZero b := ⟨hb0⟩
    have hfa : ∀ p : ℕ, p.Prime → p ∣ a → 4 ≤ p ^ (a.factorization p) := by
      intro p hp hpa
      have h := hfac p hp (dvd_mul_of_dvd_left hpa b)
      have hnotb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hfb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotb
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfb0, add_zero] at h
      exact h
    have hfb : ∀ p : ℕ, p.Prime → p ∣ b → 4 ≤ p ^ (b.factorization p) := by
      intro p hp hpb
      have h := hfac p hp (dvd_mul_of_dvd_right hpb a)
      have hnota : ¬ p ∣ a := fun hpa => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hfa0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnota
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfa0, zero_add] at h
      exact h
    exact QCode.exists_isQuditPure_mul (iha hfa) (ihb hfb)

/-- **Composite existence of `AME(11, d)`**: an 11-qudit `AME(11, d)` state exists for every
positive integer `d` whose prime-power factors `p ^ e ∥ d` are all at least `4` (combining
`AME(11, 4)`, `AME(11, 5)`, `AME(11, 7)`, `AME(11, 8)`, `AME(11, 9)`, extended Reed–Solomon
`AME(11, q)` for prime powers `q ≥ 11`, and tensor-product closure). -/
theorem exists_ame_eleven_of_primePow_factors_ge_four {d : ℕ} [NeZero d]
    (hfac : ∀ p : ℕ, p.Prime → p ∣ d → 4 ≤ p ^ (d.factorization p)) :
    ∃ Q : QCode (Fin 11 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 :=
  exists_ame_eleven_of_primePow_factors_ge_four_aux d hfac

/-- **`AME(11, q)` exists for every prime power `q = p ^ e ≥ 4`**. -/
theorem exists_ame_eleven_of_primePow_ge_four {p e : ℕ} (hp : p.Prime)
    (h4 : 4 ≤ p ^ e) :
    haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    ∃ Q : QCode (Fin 11 → ZMod (p ^ e)), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  refine exists_ame_eleven_of_primePow_factors_ge_four fun q hq hqd => ?_
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqd)
  subst hqp
  rwa [hp.factorization_pow, Finsupp.single_eq_same]

private theorem primePow_mod_four_ne_two {p e : ℕ} (hp : p.Prime) (h3 : 3 ≤ p ^ e) :
    p ^ e % 4 ≠ 2 := by
  by_cases hp2 : p = 2
  · subst hp2
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he01 : e = 0 ∨ e = 1 := by omega
      rcases he01 with rfl | rfl <;> omega
    have h4 : 4 ∣ 2 ^ e := by
      have : 2 ^ 2 ∣ 2 ^ e := Nat.pow_dvd_pow 2 he2
      simpa using this
    omega
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    have hpow : Odd (p ^ e) := hodd.pow
    rw [Nat.odd_iff] at hpow
    omega

/-- **Complete prime-power classification of `AME(9, q)`**: for every prime `p` and `e ≥ 1`,
a 9-party AME state of local dimension `q = p ^ e` exists if and only if `3 ≤ p ^ e`. -/
theorem exists_ame_nine_primePow_iff {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    (∃ Q : QCode (Fin 9 → ZMod (p ^ e)), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5) ↔ 3 ≤ p ^ e := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hge2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  constructor
  · rintro ⟨Q, hK, hpure⟩
    exact Q.three_le_dim_of_ame_nine hge2 hK hpure (by simp)
  · intro h3
    exact QCode.exists_ame_nine_of_mod_four_ne_two h3 (primePow_mod_four_ne_two hp h3)

/-- **Complete prime-power classification of `AME(10, q)`**: for every prime `p` and `e ≥ 1`,
a 10-party AME state of local dimension `q = p ^ e` exists if and only if `3 ≤ p ^ e`. -/
theorem exists_ame_ten_primePow_iff {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    (∃ Q : QCode (Fin 10 → ZMod (p ^ e)), finrank ℂ Q = 1 ∧ Q.IsQuditPure 6) ↔ 3 ≤ p ^ e := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hge2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  constructor
  · rintro ⟨Q, hK, hpure⟩
    by_contra hlt
    have h2 : p ^ e = 2 := by omega
    have hQ2 : ∃ Q' : QCode (Fin 10 → ZMod 2), finrank ℂ Q' = 1 ∧ Q'.IsQuditPure 6 :=
      exists_ame_cast_higher (n := 10) h2 ⟨Q, hK, hpure⟩
    obtain ⟨Q', hK', hpure'⟩ := hQ2
    have hb := Q'.qubit_ame_card_bounds hK' (by simpa using hpure')
    simp at hb
  · intro h3
    exact QCode.exists_ame_ten_of_mod_four_ne_two h3 (primePow_mod_four_ne_two hp h3)

end QCode

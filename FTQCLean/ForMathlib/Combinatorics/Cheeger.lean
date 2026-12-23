/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cheeger's inequality, hard direction: sweep cuts of a test vector

Let `w : V → V → ℝ` be symmetric nonnegative edge weights on `V = Fin n`, with degrees
`d(u) = ∑_v w(u,v)`, volumes `vol S = ∑_{u ∈ S} d(u)` and edge boundaries
`∂S = ∑_{u ∈ S, v ∉ S} w(u,v)`. For a test vector `f : V → ℝ` write
`E(f) = ∑_{u,v} w(u,v) (f(u) - f(v))²` (each edge counted twice) and
`‖f‖²_d = ∑_u d(u) f(u)²`.

**Theorem** (`Cheeger.exists_sweep_cut`; Cheeger rounding). If `‖f‖²_d > 0`, some superlevel
set `S = {u : t ≤ f(u)²}` with `t > 0` is nonempty and has
`(∂S)² ‖f‖²_d ≤ E(f) (vol S)²`, i.e. conductance `∂S / vol S ≤ √(E(f)/‖f‖²_d)`.

**Corollary** (`Cheeger.cheeger`; Cheeger 1970, Alon–Milman 1985). If every nonempty set of at
most half the volume has `∂S ≥ h vol S`, and `f ≠ 0` is supported on at most half the volume,
then `h² ‖f‖²_d ≤ E(f)`. Applied to the positive part of a second eigenvector of the normalized
Laplacian, `E(f) / ‖f‖²_d ≤ 2 λ₂` (each edge is counted twice in `E`), giving `h² ≤ 2 λ₂`.

**Proof.** Sort the vertices by `g = f²`. The superlevel sets `S_j` give a layer-cake
decomposition `g = ∑ⱼ cⱼ 1_{S_j}` with `cⱼ ≥ 0` (`Cheeger.layer`), along which
`∑_{u,v} w |g(u) - g(v)| = 2 ∑ⱼ cⱼ ∂S_j` and `‖f‖²_d = ∑ⱼ cⱼ vol S_j` (discrete co-area).
By Cauchy–Schwarz,
`(∑ w |f(u)² - f(v)²|)² ≤ E(f) · ∑ w (|f(u)| + |f(v)|)² ≤ 4 E(f) ‖f‖²_d`.
So `∑ cⱼ ∂S_j ≤ √(E(f)/‖f‖²_d) ∑ cⱼ vol S_j`, and some `j` with `cⱼ > 0` satisfies the
bound termwise.

## References

* J. Cheeger, *A lower bound for the smallest eigenvalue of the Laplacian*, Problems in
  Analysis (1970).
* N. Alon and V. D. Milman, *λ₁, isoperimetric inequalities for graphs, and superconcentrators*,
  J. Combin. Theory Ser. B 38 (1985).
* F. Chung, *Spectral Graph Theory*, AMS (1997), §2.2.
-/

open Finset

namespace Cheeger

variable {n : ℕ} (w : Fin n → Fin n → ℝ)

/-- The weighted degree. -/
def deg (u : Fin n) : ℝ := ∑ v, w u v

/-- The volume of a set. -/
def vol (S : Finset (Fin n)) : ℝ := ∑ u ∈ S, deg w u

/-- The edge boundary of a set. -/
def bd (S : Finset (Fin n)) : ℝ := ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v

/-- The Dirichlet energy over ordered pairs (each edge counted twice). -/
def energy (f : Fin n → ℝ) : ℝ := ∑ u, ∑ v, w u v * (f u - f v) ^ 2

/-- The degree-weighted squared norm. -/
def volf (f : Fin n → ℝ) : ℝ := ∑ u, deg w u * f u ^ 2

/-- The indicator of a set. -/
def ind (S : Finset (Fin n)) (u : Fin n) : ℝ := if u ∈ S then 1 else 0

variable {w}

theorem sum_abs_ind (hs : ∀ u v, w u v = w v u) (S : Finset (Fin n)) :
    ∑ u, ∑ v, w u v * |ind S u - ind S v| = 2 * bd w S := by
  have h : ∀ u, ∑ v, w u v * |ind S u - ind S v| =
      (if u ∈ S then ∑ v ∈ Sᶜ, w u v else ∑ v ∈ S, w u v) := by
    intro u
    rw [← sum_add_sum_compl S]
    by_cases hu : u ∈ S
    · have e1 : ∑ v ∈ S, w u v * |ind S u - ind S v| = 0 :=
        sum_eq_zero fun v hv => by simp [ind, hu, hv]
      have e2 : ∑ v ∈ Sᶜ, w u v * |ind S u - ind S v| = ∑ v ∈ Sᶜ, w u v :=
        sum_congr rfl fun v hv => by simp [ind, hu, mem_compl.mp hv]
      rw [e1, e2]; simp [hu]
    · have e1 : ∑ v ∈ S, w u v * |ind S u - ind S v| = ∑ v ∈ S, w u v :=
        sum_congr rfl fun v hv => by simp [ind, hu, hv]
      have e2 : ∑ v ∈ Sᶜ, w u v * |ind S u - ind S v| = 0 :=
        sum_eq_zero fun v hv => by simp [ind, hu, mem_compl.mp hv]
      rw [e1, e2]; simp [hu]
  simp only [h]
  rw [← sum_add_sum_compl S]
  have e3 : ∑ u ∈ S, (if u ∈ S then ∑ v ∈ Sᶜ, w u v else ∑ v ∈ S, w u v) =
      ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v := sum_congr rfl fun u hu => by simp [hu]
  have e4 : ∑ u ∈ Sᶜ, (if u ∈ S then ∑ v ∈ Sᶜ, w u v else ∑ v ∈ S, w u v) =
      ∑ u ∈ Sᶜ, ∑ v ∈ S, w u v := sum_congr rfl fun u hu => by simp [mem_compl.mp hu]
  rw [e3, e4, sum_comm (s := Sᶜ) (t := S)]
  simp only [bd, two_mul]
  congr 1
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => hs v u

/-! ### The discrete layer-cake decomposition -/

section Layer

variable (g : Fin n → ℝ)

/-- The sorted values `H j = g(σ j)`. -/
noncomputable def H (j : ℕ) : ℝ := if hj : j < n then g (Tuple.sort g ⟨j, hj⟩) else 0

/-- `G (j + 1) = H j`, `G 0 = 0`. -/
noncomputable def G (j : ℕ) : ℝ := if j = 0 then 0 else H g (j - 1)

/-- The layer weights `cⱼ = H j - H (j - 1)`. -/
noncomputable def c (j : ℕ) : ℝ := G g (j + 1) - G g j

/-- The rank of a vertex in the sorted order. -/
noncomputable def rank (u : Fin n) : ℕ := ((Tuple.sort g).symm u : ℕ)

/-- The superlevel sets `S_j = {u : j ≤ rank u}`. -/
noncomputable def S (j : ℕ) : Finset (Fin n) := univ.filter fun u => j ≤ rank g u

theorem rank_lt (u : Fin n) : rank g u < n := ((Tuple.sort g).symm u).isLt

theorem H_rank (u : Fin n) : H g (rank g u) = g u := by
  simp [H, rank]

theorem H_mono {i j : ℕ} (hij : i ≤ j) (hj : j < n) : H g i ≤ H g j := by
  have hi : i < n := lt_of_le_of_lt hij hj
  simp only [H, hi, hj, ↓reduceDIte]
  exact Tuple.monotone_sort g (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)

theorem c_nonneg (hg : ∀ u, 0 ≤ g u) {j : ℕ} (hj : j < n) : 0 ≤ c g j := by
  simp only [c, G, Nat.add_sub_cancel, add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
  split_ifs with h0
  · subst h0; simp only [H, hj, ↓reduceDIte, sub_zero]; exact hg _
  · have := H_mono g (show j - 1 ≤ j by omega) hj; linarith

theorem sum_c (r : ℕ) : ∑ j ∈ range (r + 1), c g j = H g r := by
  rw [show ∑ j ∈ range (r + 1), c g j = G g (r + 1) - G g 0 from sum_range_sub (G g) (r + 1)]
  simp [G]

/-- **Layer cake**: `g = ∑ⱼ cⱼ 1_{S_j}`. -/
theorem layer (u : Fin n) : g u = ∑ j ∈ range n, c g j * ind (S g j) u := by
  rw [← H_rank g u, ← sum_c g (rank g u)]
  have hsub : range (rank g u + 1) ⊆ range n := range_subset_range.mpr (rank_lt g u)
  rw [← sum_subset hsub (fun j _ hj => by
    simp only [mem_range, not_lt] at hj
    have : ¬ j ≤ rank g u := by omega
    simp [ind, S, this])]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  simp [ind, S, show j ≤ rank g u by omega]

theorem ind_S_mono {u v : Fin n} (h : rank g u ≤ rank g v) (j : ℕ) :
    ind (S g j) u ≤ ind (S g j) v := by
  simp only [ind, S, mem_filter, mem_univ, true_and]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- **Discrete co-area**: `|g(u) - g(v)| = ∑ⱼ cⱼ |1_{S_j}(u) - 1_{S_j}(v)|`. -/
theorem abs_sub_eq (u v : Fin n) :
    |g u - g v| = ∑ j ∈ range n, c g j * |ind (S g j) u - ind (S g j) v| := by
  have key : ∀ a b : Fin n, rank g a ≤ rank g b →
      |g a - g b| = ∑ j ∈ range n, c g j * |ind (S g j) a - ind (S g j) b| := by
    intro a b hab
    have hsum : g b - g a = ∑ j ∈ range n, c g j * |ind (S g j) a - ind (S g j) b| := by
      rw [layer g a, layer g b, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ind_S_mono g hab j))]
      ring
    have hle : g a ≤ g b := by
      rw [← H_rank g a, ← H_rank g b]; exact H_mono g hab (rank_lt g b)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), hsum]
  rcases le_total (rank g u) (rank g v) with h | h
  · exact key u v h
  · rw [abs_sub_comm, key v u h]
    exact sum_congr rfl fun j _ => by rw [abs_sub_comm]

end Layer

/-! ### Cauchy–Schwarz -/

theorem sum_sq_add_le (hw : ∀ u v, 0 ≤ w u v) (hs : ∀ u v, w u v = w v u) (f : Fin n → ℝ) :
    ∑ u, ∑ v, w u v * (|f u| + |f v|) ^ 2 ≤ 4 * volf w f := by
  have h1 : ∀ u v, w u v * (|f u| + |f v|) ^ 2 ≤ 2 * (w u v * f u ^ 2) + 2 * (w u v * f v ^ 2) :=
    fun u v => by
      have := hw u v
      nlinarith [sq_nonneg (|f u| - |f v|), sq_abs (f u), sq_abs (f v)]
  have h2 : ∑ u, ∑ v, w u v * f v ^ 2 = volf w f := by
    rw [sum_comm, volf]
    refine sum_congr rfl fun v _ => ?_
    rw [deg, sum_mul]
    exact sum_congr rfl fun u _ => by rw [hs]
  have h3 : ∑ u, ∑ v, w u v * f u ^ 2 = volf w f := by
    rw [volf]
    exact sum_congr rfl fun u _ => by rw [deg, sum_mul]
  calc ∑ u, ∑ v, w u v * (|f u| + |f v|) ^ 2
      ≤ ∑ u, ∑ v, (2 * (w u v * f u ^ 2) + 2 * (w u v * f v ^ 2)) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => h1 u v
    _ = 4 * volf w f := by
        simp only [sum_add_distrib, ← mul_sum, h2, h3]; ring

theorem cs (hw : ∀ u v, 0 ≤ w u v) (hs : ∀ u v, w u v = w v u) (f : Fin n → ℝ) :
    (∑ u, ∑ v, w u v * |f u ^ 2 - f v ^ 2|) ^ 2 ≤ energy w f * (4 * volf w f) := by
  have hle : ∑ u, ∑ v, w u v * |f u ^ 2 - f v ^ 2| ≤
      ∑ u, ∑ v, w u v * (|f u - f v| * (|f u| + |f v|)) := by
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw u v)
    rw [show f u ^ 2 - f v ^ 2 = (f u - f v) * (f u + f v) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
  have h0 : 0 ≤ ∑ u, ∑ v, w u v * |f u ^ 2 - f v ^ 2| :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (hw u v) (abs_nonneg _)
  have hcs : (∑ u, ∑ v, w u v * (|f u - f v| * (|f u| + |f v|))) ^ 2 ≤
      energy w f * ∑ u, ∑ v, w u v * (|f u| + |f v|) ^ 2 := by
    simp only [energy, ← Fintype.sum_prod_type']
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _))
      (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _)) (fun p _ => le_of_eq ?_)
    rw [← sq_abs (f p.1 - f p.2)]; ring
  calc _ ≤ (∑ u, ∑ v, w u v * (|f u - f v| * (|f u| + |f v|))) ^ 2 :=
        pow_le_pow_left₀ h0 hle 2
    _ ≤ _ := hcs.trans (mul_le_mul_of_nonneg_left (sum_sq_add_le hw hs f)
        (sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (hw u v) (sq_nonneg _)))

/-! ### The sweep cut -/

theorem bd_nonneg (hw : ∀ u v, 0 ≤ w u v) (S : Finset (Fin n)) : 0 ≤ bd w S :=
  sum_nonneg fun u _ => sum_nonneg fun v _ => hw u v

theorem vol_nonneg (hw : ∀ u v, 0 ≤ w u v) (S : Finset (Fin n)) : 0 ≤ vol w S :=
  sum_nonneg fun u _ => sum_nonneg fun v _ => hw u v

/-- **Cheeger rounding**: some superlevel set of `f²` has conductance at most
`√(E(f)/‖f‖²_d)`. -/
theorem exists_sweep_cut (hw : ∀ u v, 0 ≤ w u v) (hs : ∀ u v, w u v = w v u) (f : Fin n → ℝ)
    (hB : 0 < volf w f) :
    ∃ t > 0, (univ.filter fun u => t ≤ f u ^ 2).Nonempty ∧
      bd w (univ.filter fun u => t ≤ f u ^ 2) ^ 2 * volf w f ≤
        energy w f * vol w (univ.filter fun u => t ≤ f u ^ 2) ^ 2 := by
  set g : Fin n → ℝ := fun u => f u ^ 2
  have hg : ∀ u, 0 ≤ g u := fun u => sq_nonneg _
  set E := energy w f
  set B := volf w f
  have hE : 0 ≤ E := sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (hw u v) (sq_nonneg _)
  -- co-area identities
  have hA : ∑ u, ∑ v, w u v * |f u ^ 2 - f v ^ 2| = 2 * ∑ j ∈ range n, c g j * bd w (S g j) := by
    have : ∀ u v, w u v * |f u ^ 2 - f v ^ 2| =
        ∑ j ∈ range n, c g j * (w u v * |ind (S g j) u - ind (S g j) v|) := by
      intro u v
      rw [show f u ^ 2 - f v ^ 2 = g u - g v from rfl, abs_sub_eq g u v, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp only [this]
    rw [sum_congr rfl fun u _ => sum_comm, sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [← mul_sum]
    rw [sum_abs_ind hs (S g j)]; ring
  have hV : B = ∑ j ∈ range n, c g j * vol w (S g j) := by
    have : ∀ u, deg w u * f u ^ 2 = ∑ j ∈ range n, c g j * (deg w u * ind (S g j) u) := by
      intro u
      rw [show f u ^ 2 = g u from rfl, layer g u, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp only [B, volf, this]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, vol]
    congr 1
    simp only [ind, mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, univ_inter]
  have hcs := cs hw hs f
  rw [hA] at hcs
  set A := ∑ j ∈ range n, c g j * bd w (S g j)
  have hA2 : A ^ 2 ≤ E * B := by nlinarith
  -- choose a good layer
  by_contra hcon
  push Not at hcon
  have hbad : ∀ j ∈ range n, 0 < c g j → E * vol w (S g j) ^ 2 < bd w (S g j) ^ 2 * B := by
    intro j hj hc
    have hjn : j < n := mem_range.mp hj
    -- `S_j` is the superlevel set `{H j ≤ g}` and `H j > 0`
    have hHpos : 0 < H g j := by
      rw [← sum_c g j, sum_range_succ]
      have : 0 ≤ ∑ i ∈ range j, c g i :=
        sum_nonneg fun i hi => c_nonneg g hg (by simp at hi; omega)
      linarith
    have hSeq : S g j = univ.filter fun u => H g j ≤ f u ^ 2 := by
      ext u
      simp only [S, mem_filter, mem_univ, true_and]
      constructor
      · intro h; rw [show f u ^ 2 = g u from rfl, ← H_rank g u]; exact H_mono g h (rank_lt g u)
      · intro h
        by_contra hlt
        push Not at hlt
        have hj0 : j ≠ 0 := by omega
        have h1 : H g (rank g u) ≤ H g (j - 1) := H_mono g (by omega) (by omega)
        have h2 : c g j = H g j - H g (j - 1) := by
          simp [c, G, hj0]
        rw [H_rank] at h1
        change H g j ≤ g u at h
        linarith
    have hne : (univ.filter fun u => H g j ≤ f u ^ 2).Nonempty := by
      rw [← hSeq]
      refine ⟨Tuple.sort g ⟨j, hjn⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have : (Tuple.sort g).symm (Tuple.sort g ⟨j, hjn⟩) = ⟨j, hjn⟩ :=
        Equiv.symm_apply_apply _ _
      simp only [rank, this, le_refl]
    have := hcon (H g j) hHpos hne
    rw [← hSeq] at this
    exact this
  set φ := Real.sqrt (E / B)
  have hφ : φ ^ 2 = E / B := Real.sq_sqrt (div_nonneg hE hB.le)
  have hφ0 : 0 ≤ φ := Real.sqrt_nonneg _
  have hterm : ∀ j ∈ range n, c g j * (φ * vol w (S g j)) ≤ c g j * bd w (S g j) := by
    intro j hj
    rcases (c_nonneg g hg (mem_range.mp hj)).lt_or_eq with hc | hc
    · refine mul_le_mul_of_nonneg_left ?_ hc.le
      have h := hbad j hj hc
      have h' : (φ * vol w (S g j)) ^ 2 < bd w (S g j) ^ 2 := by
        rw [mul_pow, hφ, div_mul_eq_mul_div, div_lt_iff₀ hB]; linarith
      exact (lt_of_pow_lt_pow_left₀ 2 (bd_nonneg hw _) h').le
    · rw [← hc]; simp
  have hex : ∃ j ∈ range n, 0 < c g j := by
    by_contra h
    push Not at h
    have : B = 0 := by
      rw [hV]
      exact sum_eq_zero fun j hj => by
        rw [le_antisymm (h j hj) (c_nonneg g hg (mem_range.mp hj)), zero_mul]
    linarith
  obtain ⟨j₀, hj₀, hc₀⟩ := hex
  have hstrict : φ * B < A := by
    rw [hV, mul_sum]
    refine sum_lt_sum (fun j hj => by
      have := hterm j hj; linarith [show φ * (c g j * vol w (S g j)) =
        c g j * (φ * vol w (S g j)) by ring]) ⟨j₀, hj₀, ?_⟩
    have h := hbad j₀ hj₀ hc₀
    have h' : (φ * vol w (S g j₀)) ^ 2 < bd w (S g j₀) ^ 2 := by
      rw [mul_pow, hφ, div_mul_eq_mul_div, div_lt_iff₀ hB]; linarith
    have := lt_of_pow_lt_pow_left₀ 2 (bd_nonneg hw _) h'
    nlinarith
  have hφB : 0 ≤ φ * B := mul_nonneg hφ0 hB.le
  have : (φ * B) ^ 2 < A ^ 2 := pow_lt_pow_left₀ hstrict hφB two_ne_zero
  rw [mul_pow, hφ, div_mul_eq_mul_div, div_lt_iff₀ hB] at this
  nlinarith

/-- **Cheeger's inequality** (hard direction): if sets of at most half the volume expand by
`h`, then every `f ≠ 0` supported on at most half the volume has `h² ‖f‖²_d ≤ E(f)`. -/
theorem cheeger (hw : ∀ u v, 0 ≤ w u v) (hs : ∀ u v, w u v = w v u) (hdeg : ∀ u, 0 < deg w u)
    {h : ℝ} (hh : 0 ≤ h)
    (hexp : ∀ S : Finset (Fin n), S.Nonempty → 2 * vol w S ≤ vol w univ → h * vol w S ≤ bd w S)
    (f : Fin n → ℝ) (hf : ∃ u, f u ≠ 0)
    (hsupp : 2 * vol w (univ.filter fun u => f u ≠ 0) ≤ vol w univ) :
    h ^ 2 * volf w f ≤ energy w f := by
  obtain ⟨u₀, hu₀⟩ := hf
  have hB : 0 < volf w f := by
    refine lt_of_lt_of_le ?_ (single_le_sum (fun u _ => mul_nonneg (hdeg u).le (sq_nonneg (f u)))
      (mem_univ u₀))
    exact mul_pos (hdeg u₀) (by positivity)
  obtain ⟨t, ht, hne, hbd⟩ := exists_sweep_cut hw hs f hB
  set S := univ.filter fun u => t ≤ f u ^ 2
  have hsub : S ⊆ univ.filter fun u => f u ≠ 0 := by
    intro u hu
    simp only [S, mem_filter, mem_univ, true_and] at hu ⊢
    intro h0; rw [h0] at hu; norm_num at hu; linarith
  have hvolS : 2 * vol w S ≤ vol w univ := by
    refine le_trans ?_ hsupp
    have := sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => (hdeg u).le)
    simp only [vol]; linarith
  have hexpS := hexp S hne hvolS
  have hvpos : 0 < vol w S := sum_pos (fun u _ => hdeg u) hne
  have h1 : (h * vol w S) ^ 2 ≤ bd w S ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hh hvpos.le) hexpS 2
  have h2 : h ^ 2 * volf w f * vol w S ^ 2 ≤ energy w f * vol w S ^ 2 := by
    calc h ^ 2 * volf w f * vol w S ^ 2 = (h * vol w S) ^ 2 * volf w f := by ring
      _ ≤ bd w S ^ 2 * volf w f := mul_le_mul_of_nonneg_right h1 hB.le
      _ ≤ _ := hbd
  exact le_of_mul_le_mul_right h2 (by positivity)

end Cheeger

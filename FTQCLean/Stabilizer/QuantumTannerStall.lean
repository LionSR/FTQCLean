/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.SingleShot
import FTQCLean.Stabilizer.QuantumTannerDecomp

/-!
# The stalled decoder has nothing left to correct

Leverrier–Zémor, decoder paper, Theorem 12: if no local dual-tensor flip lowers the weight of the
mismatch `Z` by a `(1 - ε)` fraction, and `Z` has a line decomposition of small norm, then
`Z = 0`.

Fix a minimum-norm decomposition. At a vertex `v`, write `y_v` for its own part and `o_v` for
its other part. A vertex is **heavy** if `ov(y_v, o_v) ≥ w`, with `w = ε ρ α Δ² / 2`.

* A vertex that is not heavy carries fewer than `α Δ` lines (`lnorm_lt_of_not_heavy`).
* Heavy vertices see `w` squares whose diagonal corner is active, so by mixing on the square
  graph they are few (`card_heavy_le`).
* A column of a light vertex `v` meets `o_v` in more than `m = ε d / 2 - α Δ` places. Each such
  place is an active row neighbour of the column neighbour `u` of `v`, so `u` lies in a small
  set `T` by mixing on the row graph (`lt_card_rowNbr`, `card_T_le`).
* Counting the light vertices through their columns and rows (`card_lightCol_le`) bounds the
  largest active set by a fraction `< 1` of itself (`eq_zero_of_stalled`).
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

/-! ### Generic counting -/

section Generic

variable {ι : Type*} [Fintype ι]

theorem hammingNorm_le_of_imp {x y : ι → F2} (h : ∀ p, x p ≠ 0 → y p ≠ 0) :
    hammingNorm x ≤ hammingNorm y := by
  unfold hammingNorm
  exact Finset.card_le_card fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact h p hp

theorem ov_congr_left {f g z : ι → F2} (h : ∀ p, z p ≠ 0 → f p = g p) : SingleShot.ov f z =
    SingleShot.ov g z := by
  unfold SingleShot.ov
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h p h2 ▸ h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(h p h2).symm ▸ h1, h2⟩

theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (T : Finset α)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    #{e : α × β | e.1 ∈ T ∧ P e.1 e.2} = ∑ u ∈ T, #{b | P u b} := by
  classical
  calc #{e : α × β | e.1 ∈ T ∧ P e.1 e.2}
        = ∑ u, ∑ b, if u ∈ T ∧ P u b then 1 else 0 := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
    _ = ∑ u, if u ∈ T then #{b | P u b} else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ T
          · simp only [hu, true_and, ↓reduceIte, Finset.card_filter]
          · simp [hu]
    _ = ∑ u ∈ T, #{b | P u b} := Finset.sum_ite_mem_eq _ _

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- The column `b` of an array, as an array. -/
def colPart (c : ι₁ × ι₂ → F2) (b : ι₂) : ι₁ × ι₂ → F2 := fun p => if p.2 = b then c p else 0

/-- The row `a` of an array, as an array. -/
def rowPart (c : ι₁ × ι₂ → F2) (a : ι₁) : ι₁ × ι₂ → F2 := fun p => if p.1 = a then c p else 0

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] in
theorem colPart_ne {c : ι₁ × ι₂ → F2} {b : ι₂} {p : ι₁ × ι₂} (hp : colPart c b p ≠ 0) :
    p.2 = b ∧ colPart c b p = c p := by
  unfold colPart at hp ⊢
  by_cases h : p.2 = b
  · simp [h]
  · simp [h] at hp

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] in
theorem rowPart_ne {c : ι₁ × ι₂ → F2} {a : ι₁} {p : ι₁ × ι₂} (hp : rowPart c a p ≠ 0) :
    p.1 = a ∧ rowPart c a p = c p := by
  unfold rowPart at hp ⊢
  by_cases h : p.1 = a
  · simp [h]
  · simp [h] at hp

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] in
theorem colPart_mem {C : LinearCode F2 ι₁} {c : ι₁ × ι₂ → F2} (hc : c ∈ productCode C ⊤)
    (b : ι₂) : colPart c b ∈ productCode C ⊤ := by
  refine ⟨fun _ => Submodule.mem_top, fun b' => ?_⟩
  by_cases hb : b' = b
  · subst hb
    convert hc.2 b' using 1
    funext a; simp [col, colPart]
  · convert C.zero_mem using 1
    funext a; simp [col, colPart, hb]

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] in
theorem rowPart_mem {C : LinearCode F2 ι₂} {c : ι₁ × ι₂ → F2} (hc : c ∈ productCode ⊤ C)
    (a : ι₁) : rowPart c a ∈ productCode ⊤ C := by
  refine ⟨fun a' => ?_, fun _ => Submodule.mem_top⟩
  by_cases ha : a' = a
  · subst ha
    convert hc.1 a' using 1
    funext b; simp [row, rowPart]
  · convert C.zero_mem using 1
    funext b; simp [row, rowPart, ha]

omit [DecidableEq ι₁] in
theorem hammingNorm_col_le_colPart (c : ι₁ × ι₂ → F2) (b : ι₂) :
    hammingNorm (col c b) ≤ hammingNorm (colPart c b) := by
  unfold hammingNorm
  refine Finset.card_le_card_of_injOn (fun a => (a, b)) (fun a ha => ?_)
    (fun a _ a' _ h => congrArg Prod.fst h)
  simp only [Finset.coe_filter, Finset.mem_univ, true_and] at ha ⊢
  simpa [colPart, col] using ha

omit [DecidableEq ι₂] in
theorem hammingNorm_row_le_rowPart (c : ι₁ × ι₂ → F2) (a : ι₁) :
    hammingNorm (row c a) ≤ hammingNorm (rowPart c a) := by
  unfold hammingNorm
  refine Finset.card_le_card_of_injOn (fun b => (a, b)) (fun b hb => ?_)
    (fun b _ b' _ h => congrArg Prod.snd h)
  simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hb ⊢
  simpa [rowPart, row] using hb

omit [DecidableEq ι₁] in
/-- A column meets at most `#rowSupp r` entries of `r`. -/
theorem ov_colPart_le (c r : ι₁ × ι₂ → F2) (b : ι₂) : SingleShot.ov (colPart c b) r ≤
    #(rowSupp r) := by
  unfold SingleShot.ov
  refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp
    simp only [rowSupp, Finset.coe_filter, Finset.mem_univ, true_and]
    intro h0
    exact hp.2 (by simpa [row] using congrFun h0 p.2)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
    exact Prod.ext h ((colPart_ne hp.1).1.trans (colPart_ne hp'.1).1.symm)

omit [DecidableEq ι₂] in
/-- A row meets at most `#colSupp c` entries of `c`. -/
theorem ov_rowPart_le (r c : ι₁ × ι₂ → F2) (a : ι₁) : SingleShot.ov (rowPart r a) c ≤
    #(colSupp c) := by
  unfold SingleShot.ov
  refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp
    simp only [colSupp, Finset.coe_filter, Finset.mem_univ, true_and]
    intro h0
    exact hp.2 (by simpa [col] using congrFun h0 p.1)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
    exact Prod.ext ((rowPart_ne hp.1).1.trans (rowPart_ne hp'.1).1.symm) h

end Generic

/-- The indicator of the squares whose `σ`-corner lies in `S`. -/
def ind (σ : Bool × Bool) (S : Finset G) : Sq A B → F2 :=
  fun q => if lab A B σ q ∈ S then 1 else 0

namespace Decomp

variable {Z : Sq A B → F2} (D : Decomp CA CB Z)

/-- The heavy vertices of type `σ`: their own and other parts overlap in at least `w` places. -/
noncomputable def heavy (w : ℝ) (σ : Bool × Bool) : Finset G :=
  {h | w ≤ (SingleShot.ov (D.own σ h) (D.oth σ h) : ℝ)}

variable {ε ρ α : ℝ} {Δ : ℕ}

/-- A vertex that is not heavy carries fewer than `α Δ` lines. -/
theorem lnorm_lt_of_not_heavy (hD : D.IsMin) (hs : Stalled CA CB Z ε) (hε : 0 < ε) (hρ : 0 < ρ)
    (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ) (hB : B.card = Δ)
    (hΔ : 0 < Δ) {σ : Bool × Bool} {h : G} (hh : h ∉ D.heavy (ε * ρ * α * Δ ^ 2 / 2) σ) :
    (D.lnorm σ h : ℝ) < α * Δ := by
  by_cases h0 : D.own σ h = 0
  · rw [D.lnorm_eq_zero_of_own hD h0, Nat.cast_zero]
    positivity
  have hh' : (SingleShot.ov (D.own σ h) (D.oth σ h) : ℝ) < ε * ρ * α * Δ ^ 2 / 2 := by
    simpa [heavy] using hh
  have h1 := D.stall_own hs h0
  have h2 := D.mul_lnorm_le hD hρ.le hpe hA hB σ h
  have h3 : (hammingNorm (D.own σ h) : ℝ) < ρ * α * Δ ^ 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hε.le]
  have hρΔ : 0 < ρ * Δ := by positivity
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul_of_nonneg_left hc hρΔ.le]

/-- The overlap at a vertex is bounded by the number of its squares with active diagonal corner.
-/
theorem ov_le_ind (σ : Bool × Bool) (h : G) :
    SingleShot.ov (D.own σ h) (D.oth σ h) ≤
      hammingNorm (vw σ h (ind (A := A) (B := B) (diag σ) (D.act (diag σ)))) := by
  rw [ov_comm]
  refine (ov_le_left _ _).trans (hammingNorm_le_of_imp fun p hp => ?_)
  rw [D.oth_eq_own_diag] at hp
  have hm : lab A B (diag σ) (chart σ h p) ∈ D.act (diag σ) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => hp (by simp [h0])⟩
  simp [vw_apply, ind, hm]

variable {lamA lamB : ℝ}

omit [DecidableEq G] in
/-- **Few heavy vertices** (mixing on the square graph). -/
theorem card_heavy_le (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    {w : ℝ} (hw : 0 ≤ w) (σ : Bool × Bool)
    (hmix : 2 * (A.card * B.card / Fintype.card G) * #(D.act (diag σ)) ≤ w) :
    w ^ 2 * #(D.heavy w σ) ≤ 4 * (lamA * lamB) ^ 2 * #(D.act (diag σ)) := by
  classical
  refine RobustComplex.sq_mul_le_of_mixing (E := #{q : Sq A B | lab A B σ q ∈ D.heavy w σ ∧
      lab A B (diag σ) q ∈ D.act (diag σ)}) (by positivity) (by positivity) hw ?_ ?_ hmix
  · have hsum := sum_hammingNorm_view (isChart_chart σ) (D.heavy w σ)
      (ind (A := A) (B := B) (diag σ) (D.act (diag σ)))
    have hfilt : #{q : Sq A B | lab A B σ q ∈ D.heavy w σ ∧
        ind (A := A) (B := B) (diag σ) (D.act (diag σ)) q ≠ 0} =
          #{q : Sq A B | lab A B σ q ∈ D.heavy w σ ∧ lab A B (diag σ) q ∈ D.act (diag σ)} := by
      congr 1; ext q; simp [ind]
    calc w * #(D.heavy w σ) = ∑ h ∈ D.heavy w σ, w := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ h ∈ D.heavy w σ,
            (hammingNorm (vw σ h (ind (A := A) (B := B) (diag σ) (D.act (diag σ)))) : ℝ) :=
          Finset.sum_le_sum fun h hh => (Finset.mem_filter.1 hh).2.trans
            (by exact_mod_cast D.ov_le_ind σ h)
      _ = _ := by
          rw [← hfilt, ← hsum]; push_cast; rfl
  · exact (card_diag_le hlamA hlamB hspA hspB σ _ _).trans_eq (by ring)

/-- **Lemma 14 for a column**: a column of a light vertex meets the other part in more than
`ε d / 2 - α Δ` places, each an active row neighbour of the column neighbour. -/
theorem lt_card_rowNbr (hs : Stalled CA CB Z ε) (hε : 0 ≤ ε) {d : ℕ}
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) {τ : Bool × Bool} {v : G}
    (hv : (D.lnorm τ v : ℝ) < α * Δ) {b : B} (hb : b ∈ colSupp (D.cl τ v)) :
    ε * d / 2 - α * Δ <
      #{a : A | rowNbr (flip2 τ) (colNbr τ v b) a ∈ D.act (diag τ)} := by
  set x := colPart (D.cl τ v) b
  have hxm : x ∈ productCode CA ⊤ := colPart_mem (D.cl_mem τ v) b
  have hx0 : x ≠ 0 := fun h0 => (Finset.mem_filter.1 hb).2 (by
    funext a
    have := congrFun h0 (a, b)
    simpa [x, colPart, col] using this)
  have h1 := hs.ov_lt τ v (Submodule.mem_sup_left hxm) hx0
  rw [D.vw_eq] at h1
  have hc : SingleShot.ov (D.own τ v + D.oth τ v) x = SingleShot.ov (x + D.rl τ v + D.oth τ v) x :=
    ov_congr_left fun p hp => by
      simp only [own, Pi.add_apply, (colPart_ne hp).2, x]
  rw [hc] at h1
  have h3 := ov_add3_ge x (D.rl τ v) (D.oth τ v)
  have h4 : SingleShot.ov x (D.rl τ v) ≤ D.lnorm τ v :=
    (ov_colPart_le _ _ b).trans (Nat.le_add_left _ _)
  have h5 : SingleShot.ov x (D.oth τ v) ≤
      #{a : A | rowNbr (flip2 τ) (colNbr τ v b) a ∈ D.act (diag τ)} := by
    unfold SingleShot.ov
    refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_)
      (fun p hp p' hp' h => ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨hpb, -⟩ := colPart_ne hp.1
      have := hp.2
      rcases p with ⟨a, b'⟩
      simp only at hpb ⊢
      subst hpb
      rw [D.oth_eq_own_corner] at this
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => this (by simp [h0])⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
      exact Prod.ext h ((colPart_ne hp.1).1.trans (colPart_ne hp'.1).1.symm)
  have h6 : d ≤ hammingNorm x := by
    have hcol : col (D.cl τ v) b ∈ CA := (D.cl_mem τ v).2 b
    have hne : col (D.cl τ v) b ≠ 0 := (Finset.mem_filter.1 hb).2
    exact (hdA _ hcol hne).trans (hammingNorm_col_le_colPart _ _)
  have h1' : 2 * (SingleShot.ov (x + D.rl τ v + D.oth τ v) x : ℝ) < (2 - ε) * hammingNorm x := h1
  have h3' : (hammingNorm x : ℝ) ≤ SingleShot.ov (x + D.rl τ v + D.oth τ v) x + SingleShot.ov x
    (D.rl τ v) +
      SingleShot.ov x (D.oth τ v) := by exact_mod_cast h3
  have h4' : (SingleShot.ov x (D.rl τ v) : ℝ) ≤ D.lnorm τ v := by exact_mod_cast h4
  have h5' : (SingleShot.ov x (D.oth τ v) : ℝ) ≤
      #{a : A | rowNbr (flip2 τ) (colNbr τ v b) a ∈ D.act (diag τ)} := by exact_mod_cast h5
  have h6' : ε * d ≤ ε * hammingNorm x := mul_le_mul_of_nonneg_left (by exact_mod_cast h6) hε
  linarith

/-- **Lemma 14 for a row**: a row of a light vertex meets the other part in more than
`ε d / 2 - α Δ` places, each an active column neighbour of the row neighbour. -/
theorem lt_card_colNbr (hs : Stalled CA CB Z ε) (hε : 0 ≤ ε) {d : ℕ}
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) {τ : Bool × Bool} {v : G}
    (hv : (D.lnorm τ v : ℝ) < α * Δ) {a : A} (ha : a ∈ rowSupp (D.rl τ v)) :
    ε * d / 2 - α * Δ <
      #{b : B | colNbr (flip1 τ) (rowNbr τ v a) b ∈ D.act (diag τ)} := by
  set x := rowPart (D.rl τ v) a
  have hxm : x ∈ productCode ⊤ CB := rowPart_mem (D.rl_mem τ v) a
  have hx0 : x ≠ 0 := fun h0 => (Finset.mem_filter.1 ha).2 (by
    funext b
    have := congrFun h0 (a, b)
    simpa [x, rowPart, row] using this)
  have h1 := hs.ov_lt τ v (Submodule.mem_sup_right hxm) hx0
  rw [D.vw_eq] at h1
  have hc : SingleShot.ov (D.own τ v + D.oth τ v) x = SingleShot.ov (x + D.cl τ v + D.oth τ v) x :=
    ov_congr_left fun p hp => by
      simp only [own, Pi.add_apply, (rowPart_ne hp).2, x]
      abel
  rw [hc] at h1
  have h3 := ov_add3_ge x (D.cl τ v) (D.oth τ v)
  have h4 : SingleShot.ov x (D.cl τ v) ≤ D.lnorm τ v :=
    (ov_rowPart_le _ _ a).trans (Nat.le_add_right _ _)
  have h5 : SingleShot.ov x (D.oth τ v) ≤
      #{b : B | colNbr (flip1 τ) (rowNbr τ v a) b ∈ D.act (diag τ)} := by
    unfold SingleShot.ov
    refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_)
      (fun p hp p' hp' h => ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨hpa, -⟩ := rowPart_ne hp.1
      have := hp.2
      rcases p with ⟨a', b⟩
      simp only at hpa ⊢
      subst hpa
      rw [D.oth_eq_own_corner'] at this
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => this (by simp [h0])⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
      exact Prod.ext ((rowPart_ne hp.1).1.trans (rowPart_ne hp'.1).1.symm) h
  have h6 : d ≤ hammingNorm x := by
    have hrow : row (D.rl τ v) a ∈ CB := (D.rl_mem τ v).1 a
    have hne : row (D.rl τ v) a ≠ 0 := (Finset.mem_filter.1 ha).2
    exact (hdB _ hrow hne).trans (hammingNorm_row_le_rowPart _ _)
  have h1' : 2 * (SingleShot.ov (x + D.cl τ v + D.oth τ v) x : ℝ) < (2 - ε) * hammingNorm x := h1
  have h3' : (hammingNorm x : ℝ) ≤ SingleShot.ov (x + D.cl τ v + D.oth τ v) x + SingleShot.ov x
    (D.cl τ v) +
      SingleShot.ov x (D.oth τ v) := by exact_mod_cast h3
  have h4' : (SingleShot.ov x (D.cl τ v) : ℝ) ≤ D.lnorm τ v := by exact_mod_cast h4
  have h5' : (SingleShot.ov x (D.oth τ v) : ℝ) ≤
      #{b : B | colNbr (flip1 τ) (rowNbr τ v a) b ∈ D.act (diag τ)} := by exact_mod_cast h5
  have h6' : ε * d ≤ ε * hammingNorm x := mul_le_mul_of_nonneg_left (by exact_mod_cast h6) hε
  linarith

end Decomp

/-! ### Mixing on the row and column graphs -/

/-- Vertices with more than `m` row neighbours in `Q` are few. -/
theorem card_rowT_le {lamA : ℝ} (hlamA : 0 ≤ lamA)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (τ : Bool × Bool) (Q : Finset G) {m : ℝ} (hm : 0 ≤ m)
    (hmix : 2 * (A.card / Fintype.card G) * #Q ≤ m) :
    m ^ 2 * #({u | m < #{a : A | rowNbr τ u a ∈ Q}} : Finset G) ≤ 4 * lamA ^ 2 * #Q := by
  set T : Finset G := {u | m < #{a : A | rowNbr τ u a ∈ Q}}
  refine RobustComplex.sq_mul_le_of_mixing (E := #{e : G × A | e.1 ∈ T ∧ rowNbr τ e.1 e.2 ∈ Q})
    (by positivity) (by positivity) hm ?_ ?_ hmix
  · rw [card_filter_prod T (fun u a => rowNbr τ u a ∈ Q)]
    push_cast
    calc m * #T = ∑ u ∈ T, m := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun u hu => (Finset.mem_filter.1 hu).2.le
  · exact (card_row_le hlamA hspA τ T Q).trans_eq (by ring)

/-- Vertices with more than `m` column neighbours in `Q` are few. -/
theorem card_colT_le {lamB : ℝ} (hlamB : 0 ≤ lamB)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (τ : Bool × Bool) (Q : Finset G) {m : ℝ} (hm : 0 ≤ m)
    (hmix : 2 * (B.card / Fintype.card G) * #Q ≤ m) :
    m ^ 2 * #({u | m < #{b : B | colNbr τ u b ∈ Q}} : Finset G) ≤ 4 * lamB ^ 2 * #Q := by
  set T : Finset G := {u | m < #{b : B | colNbr τ u b ∈ Q}}
  refine RobustComplex.sq_mul_le_of_mixing (E := #{e : G × B | e.1 ∈ T ∧ colNbr τ e.1 e.2 ∈ Q})
    (by positivity) (by positivity) hm ?_ ?_ hmix
  · rw [card_filter_prod T (fun u b => colNbr τ u b ∈ Q)]
    push_cast
    calc m * #T = ∑ u ∈ T, m := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun u hu => (Finset.mem_filter.1 hu).2.le
  · exact (card_col_le hlamB hspB τ T Q).trans_eq (by ring)

/-! ### Counting the light vertices -/

namespace Decomp

variable {Z : Sq A B → F2} (D : Decomp CA CB Z) {ε α w : ℝ} {Δ : ℕ}

/-- **Light vertices with a column.** Each column of a light vertex of type `τ` is a column of
a vertex of `T` (more than `m` active row neighbours); a light vertex of `T` carries fewer than
`α Δ` lines, a heavy one at most `Δ` columns. -/
theorem card_lightCol_le (hlight : ∀ σ h, h ∉ D.heavy w σ → (D.lnorm σ h : ℝ) < α * Δ)
    (hs : Stalled CA CB Z ε) (hε : 0 ≤ ε) {d : ℕ} (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x)
    (hB : B.card = Δ) (hα : 0 ≤ α) (τ : Bool × Bool) {m : ℝ} (hm : m ≤ ε * d / 2 - α * Δ) :
    (#({v | v ∉ D.heavy w τ ∧ D.cl τ v ≠ 0} : Finset G) : ℝ) ≤
      α * Δ * #({u | m < #{a : A | rowNbr (flip2 τ) u a ∈ D.act (diag τ)}} : Finset G) +
        Δ * #(D.heavy w (flip2 τ)) := by
  set L : Finset G := {v | v ∉ D.heavy w τ ∧ D.cl τ v ≠ 0}
  set T : Finset G := {u | m < #{a : A | rowNbr (flip2 τ) u a ∈ D.act (diag τ)}}
  set H := D.heavy w (flip2 τ)
  -- light vertices with their columns
  have h1 : #L ≤ #{e : G × B | e.1 ∈ L ∧ e.2 ∈ colSupp (D.cl τ e.1)} := by
    rw [card_filter_prod L (fun v b => b ∈ colSupp (D.cl τ v)), Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv => ?_
    have hne := (Finset.mem_filter.1 hv).2.2
    by_contra h0
    push Not at h0
    apply hne
    funext p
    refine eq_zero_of_not_mem_colSupp (fun hb => ?_) p.1
    have : 0 < #{b : B | b ∈ colSupp (D.cl τ v)} :=
      Finset.card_pos.2 ⟨p.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩
    omega
  -- move each column to its column neighbour
  have h2 : #{e : G × B | e.1 ∈ L ∧ e.2 ∈ colSupp (D.cl τ e.1)} ≤
      #{e : G × B | e.1 ∈ T ∧ e.2 ∈ colSupp (D.cl (flip2 τ) e.1)} := by
    refine Finset.card_le_card_of_injOn (fun e => (colNbr τ e.1 e.2, e.2)) (fun e he => ?_)
      (fun e he e' he' h => ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at he ⊢
      have hvL := Finset.mem_filter.1 he.1
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact lt_of_le_of_lt hm (D.lt_card_rowNbr hs hε hdA (hlight τ e.1 hvL.2.1) he.2)
      · have hb := he.2
        simp only [colSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rwa [← D.col_cl]
    · simp only [Prod.mk.injEq] at h
      have hb : e.2 = e'.2 := h.2
      have hv : e.1 = e'.1 := by
        have := congrArg (fun g => colNbr (flip2 τ) g e.2) h.1
        simp only [colNbr_colNbr] at this
        rw [this, hb, colNbr_colNbr]
      exact Prod.ext hv hb
  -- columns at the vertices of `T`
  have h3 : (#{e : G × B | e.1 ∈ T ∧ e.2 ∈ colSupp (D.cl (flip2 τ) e.1)} : ℝ) ≤
      α * Δ * #T + Δ * #H := by
    rw [card_filter_prod T (fun u b => b ∈ colSupp (D.cl (flip2 τ) u))]
    push_cast
    have hle : ∀ u ∈ T, (#{b : B | b ∈ colSupp (D.cl (flip2 τ) u)} : ℝ) ≤
        α * Δ + Δ * (if u ∈ H then 1 else 0) := by
      intro u _
      have hc : #{b : B | b ∈ colSupp (D.cl (flip2 τ) u)} ≤ #(colSupp (D.cl (flip2 τ) u)) :=
        Finset.card_le_card fun b hb => (Finset.mem_filter.1 hb).2
      by_cases hu : u ∈ H
      · have : #{b : B | b ∈ colSupp (D.cl (flip2 τ) u)} ≤ Δ := by
          calc _ ≤ Fintype.card B := Finset.card_le_univ _
            _ = Δ := by rw [Fintype.card_coe, hB]
        have hαΔ : 0 ≤ α * Δ := by positivity
        simp only [hu, ↓reduceIte, mul_one]
        have : (#{b : B | b ∈ colSupp (D.cl (flip2 τ) u)} : ℝ) ≤ Δ := by exact_mod_cast this
        linarith
      · have hl := hlight (flip2 τ) u hu
        have hc' : (#{b : B | b ∈ colSupp (D.cl (flip2 τ) u)} : ℝ) ≤ D.lnorm (flip2 τ) u := by
          exact_mod_cast hc.trans (Nat.le_add_right _ _)
        simp only [hu, ↓reduceIte, mul_zero, add_zero]
        linarith
    calc _ ≤ ∑ u ∈ T, (α * Δ + Δ * (if u ∈ H then 1 else 0) : ℝ) := Finset.sum_le_sum hle
      _ = α * Δ * #T + Δ * #(T.filter (· ∈ H)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            Finset.card_filter (fun u => u ∈ H) T]
          push_cast; ring
      _ ≤ α * Δ * #T + Δ * #H := by
          gcongr
          exact fun u hu => (Finset.mem_filter.1 hu).2
  calc (#L : ℝ) ≤ #{e : G × B | e.1 ∈ T ∧ e.2 ∈ colSupp (D.cl (flip2 τ) e.1)} := by
        exact_mod_cast h1.trans h2
    _ ≤ _ := h3


/-- **Light vertices with a row**: the row version of `card_lightRow_le`. -/
theorem card_lightRow_le (hlight : ∀ σ h, h ∉ D.heavy w σ → (D.lnorm σ h : ℝ) < α * Δ)
    (hs : Stalled CA CB Z ε) (hε : 0 ≤ ε) {d : ℕ} (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hA : A.card = Δ) (hα : 0 ≤ α) (τ : Bool × Bool) {m : ℝ} (hm : m ≤ ε * d / 2 - α * Δ) :
    (#({v | v ∉ D.heavy w τ ∧ D.rl τ v ≠ 0} : Finset G) : ℝ) ≤
      α * Δ * #({u | m < #{b : B | colNbr (flip1 τ) u b ∈ D.act (diag τ)}} : Finset G) +
        Δ * #(D.heavy w (flip1 τ)) := by
  set L : Finset G := {v | v ∉ D.heavy w τ ∧ D.rl τ v ≠ 0}
  set T : Finset G := {u | m < #{b : B | colNbr (flip1 τ) u b ∈ D.act (diag τ)}}
  set H := D.heavy w (flip1 τ)
  -- light vertices with their columns
  have h1 : #L ≤ #{e : G × A | e.1 ∈ L ∧ e.2 ∈ rowSupp (D.rl τ e.1)} := by
    rw [card_filter_prod L (fun v b => b ∈ rowSupp (D.rl τ v)), Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv => ?_
    have hne := (Finset.mem_filter.1 hv).2.2
    by_contra h0
    push Not at h0
    apply hne
    funext p
    refine eq_zero_of_not_mem_rowSupp (fun hb => ?_) p.2
    have : 0 < #{b : A | b ∈ rowSupp (D.rl τ v)} :=
      Finset.card_pos.2 ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩
    omega
  -- move each column to its column neighbour
  have h2 : #{e : G × A | e.1 ∈ L ∧ e.2 ∈ rowSupp (D.rl τ e.1)} ≤
      #{e : G × A | e.1 ∈ T ∧ e.2 ∈ rowSupp (D.rl (flip1 τ) e.1)} := by
    refine Finset.card_le_card_of_injOn (fun e => (rowNbr τ e.1 e.2, e.2)) (fun e he => ?_)
      (fun e he e' he' h => ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at he ⊢
      have hvL := Finset.mem_filter.1 he.1
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact lt_of_le_of_lt hm (D.lt_card_colNbr hs hε hdB (hlight τ e.1 hvL.2.1) he.2)
      · have hb := he.2
        simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rwa [← D.row_rl]
    · simp only [Prod.mk.injEq] at h
      have hb : e.2 = e'.2 := h.2
      have hv : e.1 = e'.1 := by
        have := congrArg (fun g => rowNbr (flip1 τ) g e.2) h.1
        simp only [rowNbr_rowNbr] at this
        rw [this, hb, rowNbr_rowNbr]
      exact Prod.ext hv hb
  -- columns at the vertices of `T`
  have h3 : (#{e : G × A | e.1 ∈ T ∧ e.2 ∈ rowSupp (D.rl (flip1 τ) e.1)} : ℝ) ≤
      α * Δ * #T + Δ * #H := by
    rw [card_filter_prod T (fun u b => b ∈ rowSupp (D.rl (flip1 τ) u))]
    push_cast
    have hle : ∀ u ∈ T, (#{b : A | b ∈ rowSupp (D.rl (flip1 τ) u)} : ℝ) ≤
        α * Δ + Δ * (if u ∈ H then 1 else 0) := by
      intro u _
      have hc : #{b : A | b ∈ rowSupp (D.rl (flip1 τ) u)} ≤ #(rowSupp (D.rl (flip1 τ) u)) :=
        Finset.card_le_card fun b hb => (Finset.mem_filter.1 hb).2
      by_cases hu : u ∈ H
      · have : #{b : A | b ∈ rowSupp (D.rl (flip1 τ) u)} ≤ Δ := by
          calc _ ≤ Fintype.card A := Finset.card_le_univ _
            _ = Δ := by rw [Fintype.card_coe, hA]
        have hαΔ : 0 ≤ α * Δ := by positivity
        simp only [hu, ↓reduceIte, mul_one]
        have : (#{b : A | b ∈ rowSupp (D.rl (flip1 τ) u)} : ℝ) ≤ Δ := by exact_mod_cast this
        linarith
      · have hl := hlight (flip1 τ) u hu
        have hc' : (#{b : A | b ∈ rowSupp (D.rl (flip1 τ) u)} : ℝ) ≤ D.lnorm (flip1 τ) u := by
          exact_mod_cast hc.trans (Nat.le_add_left _ _)
        simp only [hu, ↓reduceIte, mul_zero, add_zero]
        linarith
    calc _ ≤ ∑ u ∈ T, (α * Δ + Δ * (if u ∈ H then 1 else 0) : ℝ) := Finset.sum_le_sum hle
      _ = α * Δ * #T + Δ * #(T.filter (· ∈ H)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            Finset.card_filter (fun u => u ∈ H) T]
          push_cast; ring
      _ ≤ α * Δ * #T + Δ * #H := by
          gcongr
          exact fun u hu => (Finset.mem_filter.1 hu).2
  calc (#L : ℝ) ≤ #{e : G × A | e.1 ∈ T ∧ e.2 ∈ rowSupp (D.rl (flip1 τ) e.1)} := by
        exact_mod_cast h1.trans h2
    _ ≤ _ := h3

variable {ρ lamA lamB : ℝ}

omit [DecidableEq G] in
/-- With all active sets empty, the mismatch vanishes. -/
theorem eq_zero_of_act_empty (h0 : ∀ σ, D.act σ = ∅) : Z = 0 := by
  classical
  have hown : ∀ σ h, D.own σ h = 0 := fun σ h => by
    by_contra hne
    have : h ∈ D.act σ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
    rw [h0 σ] at this
    exact Finset.notMem_empty _ this
  rw [← sum_plc_vw (false, false) Z]
  refine Finset.sum_eq_zero fun h _ => ?_
  have : vw (false, false) h Z = 0 := by
    rw [D.vw_eq, hown, zero_add]
    funext p
    rw [D.oth_eq_own_diag, hown]
  rw [this, map_zero]

/-- **Leverrier–Zémor, Theorem 12.** If the decoder is stalled and the mismatch has a line
decomposition of small norm, the mismatch vanishes. Here `ρ` is the product-expansion constant,
`d` a lower bound on both local distances, `w = ε ρ α Δ² / 2`, and `m ≤ ε d / 2 - α Δ`. -/
theorem eq_zero_of_stalled (hD : D.IsMin) (hs : Stalled CA CB Z ε) (hε : 0 < ε) (hρ : 0 < ρ)
    (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ) (hB : B.card = Δ)
    (hΔ : 0 < Δ) {d : ℕ} (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ ε * d / 2 - α * Δ)
    (hNw : 2 * (Δ ^ 2 / Fintype.card G) * D.norm ≤ ε * ρ * α * Δ ^ 2 / 2)
    (hNm : 2 * (Δ / Fintype.card G) * D.norm ≤ m)
    (hK : 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 2) ^ 2 <
      (ε * ρ * α * Δ ^ 2 / 2) ^ 2 * m ^ 2) : Z = 0 := by
  set w := ε * ρ * α * Δ ^ 2 / 2 with hwdef
  have hw : 0 < w := by positivity
  obtain ⟨τ, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun σ => #(D.act σ))
    Finset.univ_nonempty
  set M := #(D.act τ)
  have hact : ∀ σ, (#(D.act σ) : ℝ) ≤ M := fun σ => by exact_mod_cast hmax σ (Finset.mem_univ _)
  have hactN : ∀ σ, (#(D.act σ) : ℝ) ≤ D.norm := fun σ => by exact_mod_cast D.card_act_le σ
  have hG : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  -- heavy vertices
  have hH : ∀ σ, w ^ 2 * #(D.heavy w σ) ≤ 4 * (lamA * lamB) ^ 2 * M := fun σ => by
    refine (D.card_heavy_le hlamA hlamB hspA hspB hw.le σ ?_).trans
      (mul_le_mul_of_nonneg_left (hact _) (by positivity))
    rw [hA, hB]
    calc 2 * ((Δ : ℝ) * Δ / Fintype.card G) * #(D.act (diag σ))
        ≤ 2 * ((Δ : ℝ) * Δ / Fintype.card G) * D.norm :=
          mul_le_mul_of_nonneg_left (hactN _) (by positivity)
      _ = 2 * (Δ ^ 2 / Fintype.card G) * D.norm := by ring
      _ ≤ w := hNw
  -- the sets `T`
  have hTc := card_rowT_le hlamA hspA (flip2 τ) (D.act (diag τ)) hm0 (by
    rw [hA]
    exact (mul_le_mul_of_nonneg_left (hactN _) (by positivity)).trans hNm)
  have hTr := card_colT_le hlamB hspB (flip1 τ) (D.act (diag τ)) hm0 (by
    rw [hB]
    exact (mul_le_mul_of_nonneg_left (hactN _) (by positivity)).trans hNm)
  -- light vertices
  have hlight : ∀ σ h, h ∉ D.heavy w σ → (D.lnorm σ h : ℝ) < α * Δ := fun σ h hh =>
    D.lnorm_lt_of_not_heavy hD hs hε hρ hα hpe hA hB hΔ hh
  have hLc := D.card_lightCol_le hlight hs hε.le hdA hB hα.le τ hm
  have hLr := D.card_lightRow_le hlight hs hε.le hdB hA hα.le τ hm
  -- every active vertex is heavy or light with a column or a row
  have hcover : (M : ℝ) ≤ #(D.heavy w τ) + #({v | v ∉ D.heavy w τ ∧ D.cl τ v ≠ 0} : Finset G) +
      #({v | v ∉ D.heavy w τ ∧ D.rl τ v ≠ 0} : Finset G) := by
    have hsub : D.act τ ⊆ D.heavy w τ ∪ ({v | v ∉ D.heavy w τ ∧ D.cl τ v ≠ 0} : Finset G) ∪
        ({v | v ∉ D.heavy w τ ∧ D.rl τ v ≠ 0} : Finset G) := by
      intro v hv
      have hne := (Finset.mem_filter.1 hv).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hh : v ∈ D.heavy w τ
      · exact Or.inl (Or.inl hh)
      · by_cases hc : D.cl τ v = 0
        · refine Or.inr ⟨hh, fun hr => hne ?_⟩
          rw [own, hc, hr, add_zero]
        · exact Or.inl (Or.inr ⟨hh, hc⟩)
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast this
  -- combine
  set H0 := (#(D.heavy w τ) : ℝ)
  set H1 := (#(D.heavy w (flip1 τ)) : ℝ)
  set H2 := (#(D.heavy w (flip2 τ)) : ℝ)
  set Tc := (#({u | m < #{a : A | rowNbr (flip2 τ) u a ∈ D.act (diag τ)}} : Finset G) : ℝ)
  set Tr := (#({u | m < #{b : B | colNbr (flip1 τ) u b ∈ D.act (diag τ)}} : Finset G) : ℝ)
  have hH0 := hH τ
  have hH1 := hH (flip1 τ)
  have hH2 := hH (flip2 τ)
  have hTc' : m ^ 2 * Tc ≤ 4 * lamA ^ 2 * M := hTc.trans
    (mul_le_mul_of_nonneg_left (hact _) (by positivity))
  have hTr' : m ^ 2 * Tr ≤ 4 * lamB ^ 2 * M := hTr.trans
    (mul_le_mul_of_nonneg_left (hact _) (by positivity))
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have hαΔ : 0 ≤ α * Δ := by positivity
  have key : w ^ 2 * m ^ 2 * M ≤ (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
      4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * w ^ 2) * M := by
    have e0 := mul_le_mul_of_nonneg_left hcover (mul_nonneg hw2 hm2)
    have e1 := mul_le_mul_of_nonneg_left hLc (mul_nonneg hw2 hm2)
    have e2 := mul_le_mul_of_nonneg_left hLr (mul_nonneg hw2 hm2)
    have f0 := mul_le_mul_of_nonneg_left hH0 hm2
    have f1 := mul_le_mul_of_nonneg_left hH1 (mul_nonneg (Nat.cast_nonneg Δ) hm2)
    have f2 := mul_le_mul_of_nonneg_left hH2 (mul_nonneg (Nat.cast_nonneg Δ) hm2)
    have g1 := mul_le_mul_of_nonneg_left hTc' (mul_nonneg hαΔ hw2)
    have g2 := mul_le_mul_of_nonneg_left hTr' (mul_nonneg hαΔ hw2)
    linear_combination e0 + e1 + e2 + f0 + f1 + f2 + g1 + g2
  have hM : (M : ℝ) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := mul_lt_mul_of_pos_right hK hpos
    linarith
  apply D.eq_zero_of_act_empty
  intro σ
  have h1 := hact σ
  have h2 : (#(D.act σ) : ℝ) ≤ 0 := h1.trans hM
  exact Finset.card_eq_zero.1 (by exact_mod_cast h2.antisymm (Nat.cast_nonneg _))

end Decomp

end QuantumTanner

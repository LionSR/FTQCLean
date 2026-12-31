/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerDecomp

/-!
# The stalled decoder has little left to correct

Leverrier–Zémor, decoder paper, Theorem 12: if no local dual-tensor flip lowers the weight of the
mismatch `W` by a `(1 - ε)` fraction, and `W` has a line decomposition of small norm, then
`W = 0`. The proof here allows noise: the decoder is stalled on `W + N` for an arbitrary `N`, and
the active sets of `W` are bounded in terms of `N`. The noiseless theorem is the case `N = 0`.
The consequences for noisy syndromes are in `FTQCLean.Stabilizer.QuantumTannerStallNoisy`.

Fix a minimum-norm decomposition of `W`. At a vertex `v`, write `y_v` for its own part, `o_v` for
its other part and `n_v` for its view of `N`. A vertex is **heavy** if `ov(y_v, o_v) ≥ w` and
**noisy** if `|n_v| > w'`, with `w + w' ≤ ε ρ α Δ² / 2`.

* A local dual-tensor word `x` that agrees with `W_v` up to `r` meets `r`, `o_v` and `n_v` in more
  than `ε |x| / 2` places (`stall_ov`, Lemma 14).
* So a vertex that is neither heavy nor noisy carries fewer than `α Δ` lines
  (`lnorm_lt_of_light`).
* Heavy vertices see `w` squares whose diagonal corner is active, so by mixing on the square
  graph they are few (`card_heavy_le`).
* A column of a light vertex `v` that meets `N` in at most `κ` places meets `o_v` in more than
  `m = ε d / 2 - α Δ - κ` places. Each such place is an active row neighbour of the column
  neighbour `u` of `v`, so `u` lies in a small set `T` by mixing on the row graph
  (`lt_card_rowNbr`, `card_rowT_le`).
* Counting the light vertices through their columns and rows (`card_lightCol_le`) bounds the
  largest active set by a fraction of itself and the noise (`mul_card_act_le_of_stalled`). Without
  noise the fraction is `< 1`, and `W = 0` (`eq_zero_of_stalled`).
-/

open Finset LinearCode

namespace QuantumTanner

open SingleShot (ov)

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

theorem ov_congr_left {f g z : ι → F2} (h : ∀ p, z p ≠ 0 → f p = g p) : ov f z = ov g z := by
  unfold ov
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
theorem ov_colPart_le (c r : ι₁ × ι₂ → F2) (b : ι₂) : ov (colPart c b) r ≤ #(rowSupp r) := by
  unfold ov
  refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp
    simp only [rowSupp, Finset.coe_filter, Finset.mem_univ, true_and]
    intro h0
    exact hp.2 (by simpa [row] using congrFun h0 p.2)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
    exact Prod.ext h ((colPart_ne hp.1).1.trans (colPart_ne hp'.1).1.symm)

omit [DecidableEq ι₂] in
/-- A row meets at most `#colSupp c` entries of `c`. -/
theorem ov_rowPart_le (r c : ι₁ × ι₂ → F2) (a : ι₁) : ov (rowPart r a) c ≤ #(colSupp c) := by
  unfold ov
  refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp
    simp only [colSupp, Finset.coe_filter, Finset.mem_univ, true_and]
    intro h0
    exact hp.2 (by simpa [col] using congrFun h0 p.1)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
    exact Prod.ext ((rowPart_ne hp.1).1.trans (rowPart_ne hp'.1).1.symm) h

theorem ov_add_le_right (x y z : ι → F2) : ov x (y + z) ≤ ov x y + ov x z := by
  classical
  unfold ov
  refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Pi.add_apply] at hp ⊢
  by_contra h
  push Not at h
  have hy := h.1 hp.1
  have hz := h.2 hp.1
  exact hp.2 (by rw [hy, hz, add_zero])

theorem ov_le_right (x y : ι → F2) : ov x y ≤ hammingNorm y := by
  rw [ov_comm]; exact ov_le_left y x

omit [DecidableEq ι₁] in
/-- A column meets `n` only inside the column `b` of `n`. -/
theorem ov_colPart_le_colPart (c n : ι₁ × ι₂ → F2) (b : ι₂) :
    ov (colPart c b) n ≤ hammingNorm (colPart n b) := by
  unfold ov hammingNorm
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have := (colPart_ne hp.1).1
  simpa [colPart, this] using hp.2

omit [DecidableEq ι₂] in
/-- A row meets `n` only inside the row `a` of `n`. -/
theorem ov_rowPart_le_rowPart (r n : ι₁ × ι₂ → F2) (a : ι₁) :
    ov (rowPart r a) n ≤ hammingNorm (rowPart n a) := by
  unfold ov hammingNorm
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have := (rowPart_ne hp.1).1
  simpa [rowPart, this] using hp.2

omit [DecidableEq ι₁] in
/-- The columns of an array partition its support. -/
theorem sum_hammingNorm_colPart (y : ι₁ × ι₂ → F2) :
    ∑ b, hammingNorm (colPart y b) = hammingNorm y := by
  unfold hammingNorm
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, colPart]
  by_cases h : p.2 = b <;> simp [h]

omit [DecidableEq ι₂] in
/-- The rows of an array partition its support. -/
theorem sum_hammingNorm_rowPart (y : ι₁ × ι₂ → F2) :
    ∑ a, hammingNorm (rowPart y a) = hammingNorm y := by
  unfold hammingNorm
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowPart]
  by_cases h : p.1 = a <;> simp [h]

end Generic

/-- **Moving lines to their neighbours.** Every vertex `v ∈ L` carries a line `i ∈ S v`. Outside a
set `Q` of pairs, `i` is also a line of the neighbour `nbr v i ∈ T`. A vertex carries at most `D`
lines, and at most `a` outside `H`. So `|L| ≤ |Q| + a |T| + D |H|`. -/
theorem card_le_of_lines {V ι : Type*} [Finite V] [Finite ι]
    {L T H : Finset V} {S S' : V → Finset ι} {Q : Finset (V × ι)} {nbr : V → ι → V} {a D : ℝ}
    (hinj : ∀ i, Function.Injective fun v => nbr v i) (hL : ∀ v ∈ L, (S v).Nonempty)
    (hmove : ∀ v ∈ L, ∀ i ∈ S v, (v, i) ∉ Q → nbr v i ∈ T ∧ i ∈ S' (nbr v i))
    (ha : 0 ≤ a) (hD0 : 0 ≤ D) (hlight : ∀ u ∉ H, (#(S' u) : ℝ) ≤ a) (hD : ∀ u, (#(S' u) : ℝ) ≤ D) :
    (#L : ℝ) ≤ #Q + a * #T + D * #H := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype ι
  set P : Finset (V × ι) := {e | e.1 ∈ L ∧ e.2 ∈ S e.1}
  set P' : Finset (V × ι) := {e | e.1 ∈ T ∧ e.2 ∈ S' e.1}
  have h1 : #L ≤ #P := by
    rw [card_filter_prod L (fun v i => i ∈ S v), Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv => Finset.card_pos.2 ?_
    simpa using hL v hv
  have h2 : #(P \ Q) ≤ #P' := by
    refine Finset.card_le_card_of_injOn (fun e => (nbr e.1 e.2, e.2)) (fun e he => ?_)
      fun e _ e' _ h => ?_
    · obtain ⟨hP, hQ⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 he)
      obtain ⟨hv, hi⟩ := (Finset.mem_filter.1 hP).2
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmove _ hv _ hi hQ⟩)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (hinj e.2 (by simpa [← h2] using h1)) h2
  have h3 : #P ≤ #Q + #(P \ Q) := by
    have := Finset.card_le_card_sdiff_add_card (s := P) (t := Q)
    omega
  have h4 : (#P' : ℝ) ≤ a * #T + D * #H := by
    have hT : ∀ u ∈ T, (#(S' u) : ℝ) ≤ a + if u ∈ H then D else 0 := fun u _ => by
      by_cases hu : u ∈ H
      · simpa [hu] using (hD u).trans (le_add_of_nonneg_left ha)
      · simpa [hu] using hlight u hu
    rw [card_filter_prod T (fun u i => i ∈ S' u)]
    simp only [Finset.filter_univ_mem]
    push_cast
    refine (Finset.sum_le_sum hT).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_comm a, mul_comm D]
    gcongr
    exact fun u hu => (Finset.mem_filter.1 hu).2
  have h5 : (#L : ℝ) ≤ #Q + #P' := by exact_mod_cast h1.trans (h3.trans (by omega))
  linarith

/-- The indicator of the squares whose `σ`-corner lies in `S`. -/
def ind (σ : Bool × Bool) (S : Finset G) : Sq A B → F2 :=
  fun q => if lab A B σ q ∈ S then 1 else 0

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

/-! ### The noise -/

theorem mul_card_filter_lt_le {β : Type*} [Fintype β] (f : β → ℕ) (κ : ℝ) :
    κ * #{e | κ < (f e : ℝ)} ≤ ∑ e, f e := by
  calc κ * #{e | κ < (f e : ℝ)} = ∑ e with κ < (f e : ℝ), κ := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ e with κ < (f e : ℝ), (f e : ℝ) :=
        Finset.sum_le_sum fun e he => (Finset.mem_filter.1 he).2.le
    _ ≤ ∑ e, (f e : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := (Nat.cast_sum _ _).symm

/-- The noisy vertices of type `σ`: their view of `N` has weight above `w`. -/
noncomputable def noisyV (N : Sq A B → F2) (w : ℝ) (σ : Bool × Bool) : Finset G :=
  {h | w < (hammingNorm (vw σ h N) : ℝ)}

/-- The noisy columns at the vertices of type `σ`: pairs `(h, b)` whose column `b` of the view of
`N` has weight above `κ`. -/
noncomputable def noisyCol (N : Sq A B → F2) (κ : ℝ) (σ : Bool × Bool) : Finset (G × B) :=
  {e | κ < (hammingNorm (colPart (vw σ e.1 N) e.2) : ℝ)}

/-- The noisy rows at the vertices of type `σ`. -/
noncomputable def noisyRow (N : Sq A B → F2) (κ : ℝ) (σ : Bool × Bool) : Finset (G × A) :=
  {e | κ < (hammingNorm (rowPart (vw σ e.1 N) e.2) : ℝ)}

omit [DecidableEq G] in
theorem card_noisyV_le (N : Sq A B → F2) (w : ℝ) (σ : Bool × Bool) :
    w * #(noisyV N w σ) ≤ hammingNorm N := by
  rw [← sum_univ_hammingNorm_view (isChart_chart σ) N]
  exact mul_card_filter_lt_le _ w

theorem card_noisyCol_le (N : Sq A B → F2) (κ : ℝ) (σ : Bool × Bool) :
    κ * #(noisyCol N κ σ) ≤ hammingNorm N := by
  refine (mul_card_filter_lt_le _ κ).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_hammingNorm_colPart]
  exact congrArg _ (sum_univ_hammingNorm_view (isChart_chart σ) N)

theorem card_noisyRow_le (N : Sq A B → F2) (κ : ℝ) (σ : Bool × Bool) :
    κ * #(noisyRow N κ σ) ≤ hammingNorm N := by
  refine (mul_card_filter_lt_le _ κ).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_hammingNorm_rowPart]
  exact congrArg _ (sum_univ_hammingNorm_view (isChart_chart σ) N)

namespace Decomp

variable {W N : Sq A B → F2} (D : Decomp CA CB W)

/-- The heavy vertices of type `σ`: their own and other parts overlap in at least `w` places. -/
noncomputable def heavy (w : ℝ) (σ : Bool × Bool) : Finset G :=
  {h | w ≤ (ov (D.own σ h) (D.oth σ h) : ℝ)}

variable {ε ρ α : ℝ} {Δ : ℕ}

/-- **Lemma 14.** Let the decoder be stalled on `W + N`, and let the own part of a vertex be
`x + r` on the support of the local dual-tensor word `x ≠ 0`. Then `x` meets `r`, the other part
and the noise in more than `ε |x| / 2` places. -/
theorem stall_ov (hs : Stalled CA CB (W + N) ε) {τ : Bool × Bool} {v : G} {x r : A × B → F2}
    (hx : x ∈ dualTensor CA CB) (hx0 : x ≠ 0) (hown : ∀ p, x p ≠ 0 → D.own τ v p = (x + r) p) :
    ε * hammingNorm x / 2 < ov x r + ov x (D.oth τ v) + ov x (vw τ v N) := by
  have h1 := hs.ov_lt τ v hx hx0
  have hc : ov (vw τ v (W + N)) x = ov (x + (r + (D.oth τ v + vw τ v N))) x :=
    ov_congr_left fun p hp => by
      simp only [vw_add, D.vw_eq, Pi.add_apply, hown p hp]
      abel
  rw [hc] at h1
  have h2 := ov_add_self x (r + (D.oth τ v + vw τ v N))
  have h3 := ov_add_le_right x r (D.oth τ v + vw τ v N)
  have h4 := ov_add_le_right x (D.oth τ v) (vw τ v N)
  have h2' : (hammingNorm x : ℝ) ≤ ov (x + (r + (D.oth τ v + vw τ v N))) x + (ov x r +
      ov x (D.oth τ v) + ov x (vw τ v N)) := by
    exact_mod_cast (show hammingNorm x ≤ _ by omega)
  linarith

/-- A vertex that is neither heavy nor noisy carries fewer than `α Δ` lines. -/
theorem lnorm_lt_of_light (hD : D.IsLocMin) (hs : Stalled CA CB (W + N) ε) (hε : 0 < ε)
    (hρ : 0 < ρ) (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ)
    (hB : B.card = Δ) (hΔ : 0 < Δ) {w w' : ℝ} (hw : w + w' ≤ ε * ρ * α * Δ ^ 2 / 2)
    {σ : Bool × Bool} {h : G} (hh : h ∉ D.heavy w σ) (hn : h ∉ noisyV N w' σ) :
    (D.lnorm σ h : ℝ) < α * Δ := by
  by_cases h0 : D.own σ h = 0
  · rw [D.lnorm_eq_zero_of_own hD h0, Nat.cast_zero]
    positivity
  have hh' : (ov (D.own σ h) (D.oth σ h) : ℝ) < w := by simpa [heavy] using hh
  have hn' : (hammingNorm (vw σ h N) : ℝ) ≤ w' := by simpa [noisyV] using hn
  have hov : (ov (D.own σ h) (vw σ h N) : ℝ) ≤ hammingNorm (vw σ h N) := by
    exact_mod_cast ov_le_right _ _
  have h1 := D.stall_ov (r := 0) hs (D.own_mem σ h) h0 fun p _ => by rw [add_zero]
  have hr : ov (D.own σ h) 0 = 0 := Nat.le_zero.1 ((ov_le_right _ _).trans_eq hammingNorm_zero)
  rw [hr, Nat.cast_zero, zero_add] at h1
  have h2 := D.mul_lnorm_le hD hρ.le hpe hA hB σ h
  have h3 : ε * hammingNorm (D.own σ h) < ε * (ρ * Δ * (α * Δ)) := by linarith
  exact lt_of_mul_lt_mul_left (h2.trans_lt (lt_of_mul_lt_mul_left h3 hε.le)) (by positivity)

/-- The overlap at a vertex is bounded by the number of its squares with active diagonal corner.
-/
theorem ov_le_ind (σ : Bool × Bool) (h : G) :
    ov (D.own σ h) (D.oth σ h) ≤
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
`ε d / 2 - α Δ` places, less the weight of the noise on it. Each place is an active row neighbour
of the column neighbour. -/
theorem lt_card_rowNbr (hs : Stalled CA CB (W + N) ε) (hε : 0 ≤ ε) {d : ℕ}
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) {τ : Bool × Bool} {v : G}
    (hv : (D.lnorm τ v : ℝ) < α * Δ) {b : B} (hb : b ∈ colSupp (D.cl τ v)) :
    ε * d / 2 - α * Δ - hammingNorm (colPart (vw τ v N) b) <
      #{a : A | rowNbr (flip2 τ) (colNbr τ v b) a ∈ D.act (diag τ)} := by
  have hne : col (D.cl τ v) b ≠ 0 := (Finset.mem_filter.1 hb).2
  have h6 : d ≤ hammingNorm (colPart (D.cl τ v) b) :=
    (hdA _ ((D.cl_mem τ v).2 b) hne).trans (hammingNorm_col_le_colPart _ _)
  have hx0 : colPart (D.cl τ v) b ≠ 0 := fun h0 => hne (by
    funext a
    simpa [colPart, col] using congrFun h0 (a, b))
  have h1 := D.stall_ov (τ := τ) (v := v) (r := D.rl τ v) hs
    (Submodule.mem_sup_left (colPart_mem (D.cl_mem τ v) b)) hx0 fun p hp => by
      simp only [own, Pi.add_apply, (colPart_ne hp).2]
  have h4 : ov (colPart (D.cl τ v) b) (D.rl τ v) ≤ D.lnorm τ v :=
    (ov_colPart_le _ _ b).trans (Nat.le_add_left _ _)
  have h5 : ov (colPart (D.cl τ v) b) (D.oth τ v) ≤
      #{a : A | rowNbr (flip2 τ) (colNbr τ v b) a ∈ D.act (diag τ)} := by
    unfold ov
    refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_)
      (fun p hp p' hp' h => ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨rfl, -⟩ := colPart_ne hp.1
      have := hp.2
      rw [D.oth_eq_own_corner] at this
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => this (by simp [h0])⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
      exact Prod.ext h ((colPart_ne hp.1).1.trans (colPart_ne hp'.1).1.symm)
  have h7 := ov_colPart_le_colPart (D.cl τ v) (vw τ v N) b
  have h8 : ε * d ≤ ε * hammingNorm (colPart (D.cl τ v) b) := by gcongr
  rify at h4 h5 h7
  linarith

/-- **Lemma 14 for a row**, the transpose of `lt_card_rowNbr`. -/
theorem lt_card_colNbr (hs : Stalled CA CB (W + N) ε) (hε : 0 ≤ ε) {d : ℕ}
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) {τ : Bool × Bool} {v : G}
    (hv : (D.lnorm τ v : ℝ) < α * Δ) {a : A} (ha : a ∈ rowSupp (D.rl τ v)) :
    ε * d / 2 - α * Δ - hammingNorm (rowPart (vw τ v N) a) <
      #{b : B | colNbr (flip1 τ) (rowNbr τ v a) b ∈ D.act (diag τ)} := by
  have hne : row (D.rl τ v) a ≠ 0 := (Finset.mem_filter.1 ha).2
  have h6 : d ≤ hammingNorm (rowPart (D.rl τ v) a) :=
    (hdB _ ((D.rl_mem τ v).1 a) hne).trans (hammingNorm_row_le_rowPart _ _)
  have hx0 : rowPart (D.rl τ v) a ≠ 0 := fun h0 => hne (by
    funext b
    simpa [rowPart, row] using congrFun h0 (a, b))
  have h1 := D.stall_ov (τ := τ) (v := v) (r := D.cl τ v) hs
    (Submodule.mem_sup_right (rowPart_mem (D.rl_mem τ v) a)) hx0 fun p hp => by
      simp only [own, Pi.add_apply, (rowPart_ne hp).2, add_comm]
  have h4 : ov (rowPart (D.rl τ v) a) (D.cl τ v) ≤ D.lnorm τ v :=
    (ov_rowPart_le _ _ a).trans (Nat.le_add_right _ _)
  have h5 : ov (rowPart (D.rl τ v) a) (D.oth τ v) ≤
      #{b : B | colNbr (flip1 τ) (rowNbr τ v a) b ∈ D.act (diag τ)} := by
    unfold ov
    refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_)
      (fun p hp p' hp' h => ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨rfl, -⟩ := rowPart_ne hp.1
      have := hp.2
      rw [D.oth_eq_own_corner'] at this
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => this (by simp [h0])⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
      exact Prod.ext ((rowPart_ne hp.1).1.trans (rowPart_ne hp'.1).1.symm) h
  have h7 := ov_rowPart_le_rowPart (D.rl τ v) (vw τ v N) a
  have h8 : ε * d ≤ ε * hammingNorm (rowPart (D.rl τ v) a) := by gcongr
  rify at h4 h5 h7
  linarith

/-! ### Counting the light vertices -/

/-- **Light vertices with a column.** Here `E σ` is any set of exceptional vertices of type `σ`
outside of which vertices carry fewer than `α Δ` lines. A column of a light vertex either is noisy
or is a column of a vertex with more than `m` active row neighbours. -/
theorem card_lightCol_le (E : Bool × Bool → Finset G)
    (hlight : ∀ σ h, h ∉ E σ → (D.lnorm σ h : ℝ) < α * Δ)
    (hs : Stalled CA CB (W + N) ε) (hε : 0 ≤ ε) {d : ℕ}
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hB : B.card = Δ) (hα : 0 ≤ α)
    (τ : Bool × Bool) {κ m : ℝ} (hm : m ≤ ε * d / 2 - α * Δ - κ) :
    (#({v | v ∉ E τ ∧ D.cl τ v ≠ 0} : Finset G) : ℝ) ≤ #(noisyCol N κ τ) +
      α * Δ * #({u | m < #{a : A | rowNbr (flip2 τ) u a ∈ D.act (diag τ)}} : Finset G) +
        Δ * #(E (flip2 τ)) := by
  refine card_le_of_lines (S := fun v => colSupp (D.cl τ v))
    (S' := fun u => colSupp (D.cl (flip2 τ) u)) (nbr := colNbr τ)
    (fun b => (Function.LeftInverse.injective (g := fun u => colNbr (flip2 τ) u b)
      fun v => colNbr_colNbr τ v b)) (fun v hv => ?_) (fun v hv b hb hQ => ⟨?_, ?_⟩)
    (by positivity) (Nat.cast_nonneg _) (fun u hu => ?_) (fun u => ?_)
  · rw [← Finset.ne_empty_iff_nonempty]
    refine fun h0 => (Finset.mem_filter.1 hv).2.2 (funext fun p => ?_)
    exact eq_zero_of_not_mem_colSupp (by rw [h0]; exact Finset.notMem_empty _) p.1
  · have hq : (hammingNorm (colPart (vw τ v N) b) : ℝ) ≤ κ := by simpa [noisyCol] using hQ
    have := D.lt_card_rowNbr hs hε hdA (hlight τ v (Finset.mem_filter.1 hv).2.1) hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩
  · simp only [colSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rwa [← D.col_cl]
  · refine le_trans ?_ (hlight _ u hu).le
    exact_mod_cast Nat.le_add_right _ _
  · exact_mod_cast (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_coe, hB])

/-- **Light vertices with a row**, the transpose of `card_lightCol_le`. -/
theorem card_lightRow_le (E : Bool × Bool → Finset G)
    (hlight : ∀ σ h, h ∉ E σ → (D.lnorm σ h : ℝ) < α * Δ)
    (hs : Stalled CA CB (W + N) ε) (hε : 0 ≤ ε) {d : ℕ}
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) (hA : A.card = Δ) (hα : 0 ≤ α)
    (τ : Bool × Bool) {κ m : ℝ} (hm : m ≤ ε * d / 2 - α * Δ - κ) :
    (#({v | v ∉ E τ ∧ D.rl τ v ≠ 0} : Finset G) : ℝ) ≤ #(noisyRow N κ τ) +
      α * Δ * #({u | m < #{b : B | colNbr (flip1 τ) u b ∈ D.act (diag τ)}} : Finset G) +
        Δ * #(E (flip1 τ)) := by
  refine card_le_of_lines (S := fun v => rowSupp (D.rl τ v))
    (S' := fun u => rowSupp (D.rl (flip1 τ) u)) (nbr := rowNbr τ)
    (fun a => (Function.LeftInverse.injective (g := fun u => rowNbr (flip1 τ) u a)
      fun v => rowNbr_rowNbr τ v a)) (fun v hv => ?_) (fun v hv a ha hQ => ⟨?_, ?_⟩)
    (by positivity) (Nat.cast_nonneg _) (fun u hu => ?_) (fun u => ?_)
  · rw [← Finset.ne_empty_iff_nonempty]
    refine fun h0 => (Finset.mem_filter.1 hv).2.2 (funext fun p => ?_)
    exact eq_zero_of_not_mem_rowSupp (by rw [h0]; exact Finset.notMem_empty _) p.2
  · have hq : (hammingNorm (rowPart (vw τ v N) a) : ℝ) ≤ κ := by simpa [noisyRow] using hQ
    have := D.lt_card_colNbr hs hε hdB (hlight τ v (Finset.mem_filter.1 hv).2.1) ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩
  · simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rwa [← D.row_rl]
  · refine le_trans ?_ (hlight _ u hu).le
    exact_mod_cast Nat.le_add_left _ _
  · exact_mod_cast (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_coe, hA])

omit [DecidableEq G] in
/-- With all active sets empty, the mismatch vanishes. -/
theorem eq_zero_of_act_empty (h0 : ∀ σ, D.act σ = ∅) : W = 0 := by
  classical
  have hown : ∀ σ h, D.own σ h = 0 := fun σ h => by
    by_contra hne
    have : h ∈ D.act σ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
    rw [h0 σ] at this
    exact Finset.notMem_empty _ this
  rw [← sum_plc_vw (false, false) W]
  refine Finset.sum_eq_zero fun h _ => ?_
  have : vw (false, false) h W = 0 := by
    rw [D.vw_eq, hown, zero_add]
    funext p
    rw [D.oth_eq_own_diag, hown]
  rw [this, map_zero]

/-! ### Theorem 12 -/

/-- **The counting in Leverrier–Zémor, Theorem 12**, with noise. The decoder is stalled on `W + N`,
and `W` has a minimum-norm decomposition of small norm. The heavy threshold `w` and the noise
threshold `w'` satisfy `w + w' ≤ ε ρ α Δ² / 2`, there are at most `ν` noisy vertices and at most
`μ` noisy columns and rows of each type, and `m ≤ ε d / 2 - α Δ - κ`. Then each active set is
bounded by a multiple of `(1 + 2 Δ) ν + 2 μ`. -/
theorem mul_card_act_le_of_stalled (hD : D.IsLocMin) (hs : Stalled CA CB (W + N) ε)
    (hε : 0 < ε) (hρ : 0 < ρ) (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ)
    (hB : B.card = Δ) (hΔ : 0 < Δ) {d : ℕ} (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    {w w' κ m ν μ : ℝ} (hw : 0 < w) (hww : w + w' ≤ ε * ρ * α * Δ ^ 2 / 2) (hm0 : 0 ≤ m)
    (hm : m ≤ ε * d / 2 - α * Δ - κ) (hV : ∀ σ, (#(noisyV N w' σ) : ℝ) ≤ ν)
    (hcol : ∀ σ, (#(noisyCol N κ σ) : ℝ) ≤ μ) (hrow : ∀ σ, (#(noisyRow N κ σ) : ℝ) ≤ μ)
    (hNw : 2 * (Δ ^ 2 / Fintype.card G) * D.norm ≤ w)
    (hNm : 2 * (Δ / Fintype.card G) * D.norm ≤ m) (σ : Bool × Bool) :
    (w ^ 2 * m ^ 2 - (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * w ^ 2)) * #(D.act σ) ≤
      w ^ 2 * m ^ 2 * ((1 + 2 * Δ) * ν + 2 * μ) := by
  obtain ⟨τ, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun σ => #(D.act σ))
    Finset.univ_nonempty
  set M := #(D.act τ)
  have hact : ∀ σ, (#(D.act σ) : ℝ) ≤ M := fun σ => by exact_mod_cast hmax σ (Finset.mem_univ _)
  have hactN : ∀ σ, (#(D.act σ) : ℝ) ≤ D.norm := fun σ => by exact_mod_cast D.card_act_le σ
  have hG : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  -- exceptional vertices
  set E : Bool × Bool → Finset G := fun σ => D.heavy w σ ∪ noisyV N w' σ
  have hH : ∀ σ, w ^ 2 * #(D.heavy w σ) ≤ 4 * (lamA * lamB) ^ 2 * M := fun σ => by
    refine (D.card_heavy_le hlamA hlamB hspA hspB hw.le σ ?_).trans
      (mul_le_mul_of_nonneg_left (hact _) (by positivity))
    rw [hA, hB]
    calc 2 * ((Δ : ℝ) * Δ / Fintype.card G) * #(D.act (diag σ))
        ≤ 2 * ((Δ : ℝ) * Δ / Fintype.card G) * D.norm :=
          mul_le_mul_of_nonneg_left (hactN _) (by positivity)
      _ = 2 * (Δ ^ 2 / Fintype.card G) * D.norm := by ring
      _ ≤ w := hNw
  have hE : ∀ σ, (#(E σ) : ℝ) ≤ #(D.heavy w σ) + ν := fun σ => by
    refine le_trans ?_ (add_le_add_right (hV σ) _)
    exact_mod_cast Finset.card_union_le _ _
  -- the sets `T`
  have hTc := card_rowT_le hlamA hspA (flip2 τ) (D.act (diag τ)) hm0 (by
    rw [hA]
    exact (mul_le_mul_of_nonneg_left (hactN _) (by positivity)).trans hNm)
  have hTr := card_colT_le hlamB hspB (flip1 τ) (D.act (diag τ)) hm0 (by
    rw [hB]
    exact (mul_le_mul_of_nonneg_left (hactN _) (by positivity)).trans hNm)
  -- light vertices
  have hlight : ∀ σ h, h ∉ E σ → (D.lnorm σ h : ℝ) < α * Δ := fun σ h hh => by
    simp only [E, Finset.mem_union, not_or] at hh
    exact D.lnorm_lt_of_light hD hs hε hρ hα hpe hA hB hΔ hww hh.1 hh.2
  have hLc := D.card_lightCol_le E hlight hs hε.le hdA hB hα.le τ hm
  have hLr := D.card_lightRow_le E hlight hs hε.le hdB hA hα.le τ hm
  -- every active vertex is exceptional or light with a column or a row
  have hcover : (M : ℝ) ≤ #(E τ) + #({v | v ∉ E τ ∧ D.cl τ v ≠ 0} : Finset G) +
      #({v | v ∉ E τ ∧ D.rl τ v ≠ 0} : Finset G) := by
    have hsub : D.act τ ⊆ E τ ∪ ({v | v ∉ E τ ∧ D.cl τ v ≠ 0} : Finset G) ∪
        ({v | v ∉ E τ ∧ D.rl τ v ≠ 0} : Finset G) := by
      intro v hv
      have hne := (Finset.mem_filter.1 hv).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hh : v ∈ E τ
      · exact Or.inl (Or.inl hh)
      · by_cases hc : D.cl τ v = 0
        · refine Or.inr ⟨hh, fun hr => hne ?_⟩
          rw [own, hc, hr, add_zero]
        · exact Or.inl (Or.inr ⟨hh, hc⟩)
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast this
  -- combine
  set Tc := (#({u | m < #{a : A | rowNbr (flip2 τ) u a ∈ D.act (diag τ)}} : Finset G) : ℝ)
  set Tr := (#({u | m < #{b : B | colNbr (flip1 τ) u b ∈ D.act (diag τ)}} : Finset G) : ℝ)
  have hTc' : m ^ 2 * Tc ≤ 4 * lamA ^ 2 * M := hTc.trans
    (mul_le_mul_of_nonneg_left (hact _) (by positivity))
  have hTr' : m ^ 2 * Tr ≤ 4 * lamB ^ 2 * M := hTr.trans
    (mul_le_mul_of_nonneg_left (hact _) (by positivity))
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have hαΔ : 0 ≤ α * Δ := by positivity
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have hK : (w ^ 2 * m ^ 2 - (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
      4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * w ^ 2)) * M ≤
      w ^ 2 * m ^ 2 * ((1 + 2 * Δ) * ν + 2 * μ) := by
    have e0 := mul_le_mul_of_nonneg_left hcover (mul_nonneg hw2 hm2)
    have e1 := mul_le_mul_of_nonneg_left hLc (mul_nonneg hw2 hm2)
    have e2 := mul_le_mul_of_nonneg_left hLr (mul_nonneg hw2 hm2)
    have k0 := mul_le_mul_of_nonneg_left (hE τ) (mul_nonneg hw2 hm2)
    have k1 := mul_le_mul_of_nonneg_left (hE (flip1 τ)) (mul_nonneg (mul_nonneg hΔ0 hw2) hm2)
    have k2 := mul_le_mul_of_nonneg_left (hE (flip2 τ)) (mul_nonneg (mul_nonneg hΔ0 hw2) hm2)
    have f0 := mul_le_mul_of_nonneg_left (hH τ) hm2
    have f1 := mul_le_mul_of_nonneg_left (hH (flip1 τ)) (mul_nonneg hΔ0 hm2)
    have f2 := mul_le_mul_of_nonneg_left (hH (flip2 τ)) (mul_nonneg hΔ0 hm2)
    have c1 := mul_le_mul_of_nonneg_left (hcol τ) (mul_nonneg hw2 hm2)
    have c2 := mul_le_mul_of_nonneg_left (hrow τ) (mul_nonneg hw2 hm2)
    have g1 := mul_le_mul_of_nonneg_left hTc' (mul_nonneg hαΔ hw2)
    have g2 := mul_le_mul_of_nonneg_left hTr' (mul_nonneg hαΔ hw2)
    linear_combination e0 + e1 + e2 + k0 + k1 + k2 + f0 + f1 + f2 + c1 + c2 + g1 + g2
  rcases le_total 0 (w ^ 2 * m ^ 2 - (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
      4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * w ^ 2)) with h | h
  · exact (mul_le_mul_of_nonneg_left (hact σ) h).trans hK
  · have hν : 0 ≤ ν := (Nat.cast_nonneg _).trans (hV σ)
    have hμ : 0 ≤ μ := (Nat.cast_nonneg _).trans (hcol σ)
    exact (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)).trans (by positivity)

/-- **Leverrier–Zémor, Theorem 12.** If the decoder is stalled and the mismatch has a line
decomposition of small norm, the mismatch vanishes. Here `ρ` is the product-expansion constant,
`d` a lower bound on both local distances, `w = ε ρ α Δ² / 2`, and `m ≤ ε d / 2 - α Δ`. -/
theorem eq_zero_of_stalled (hD : D.IsLocMin) (hs : Stalled CA CB W ε) (hε : 0 < ε) (hρ : 0 < ρ)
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
      (ε * ρ * α * Δ ^ 2 / 2) ^ 2 * m ^ 2) : W = 0 := by
  have hc : ∀ b : B, colPart (0 : A × B → F2) b = 0 := fun b => funext fun p => by simp [colPart]
  have hr : ∀ a : A, rowPart (0 : A × B → F2) a = 0 := fun a => funext fun p => by simp [rowPart]
  have hs' : Stalled CA CB (W + 0) ε := by rwa [add_zero]
  refine D.eq_zero_of_act_empty fun σ => Finset.card_eq_zero.1 ?_
  have h := D.mul_card_act_le_of_stalled hD hs' hε hρ hα hpe hA hB hΔ hdA hdB hlamA hlamB hspA hspB
    (w' := 0) (κ := 0) (ν := 0) (μ := 0) (by positivity) (add_zero _).le hm0 (by linarith)
    (fun σ => by simp [noisyV, vw_zero]) (fun σ => by simp [noisyCol, vw_zero, hc])
    (fun σ => by simp [noisyRow, vw_zero, hr])
    hNw hNm σ
  by_contra h0
  have : (0 : ℝ) < #(D.act σ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  nlinarith [mul_pos (sub_pos.2 hK) this]

end Decomp

/-! ### The mixing condition for large degree -/

/-- The square-graph term of the mixing condition of Theorem 12, for `λ² ≤ L Δ`. -/
theorem sq_term_le {L lamA lamB : ℝ} {Δ : ℕ} (hΔ : 0 < Δ) (hL : 0 ≤ L) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ) :
    4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) ≤ 12 * L ^ 2 * Δ ^ 3 := by
  have hΔr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h : (lamA * lamB) ^ 2 ≤ (L * Δ) ^ 2 := by
    rw [mul_pow, sq (L * Δ)]
    exact mul_le_mul hlA hlB (sq_nonneg _) (by positivity)
  calc 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) ≤ 4 * (L * Δ) ^ 2 * (3 * Δ) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = 12 * L ^ 2 * Δ ^ 3 := by ring

/-- The line-graph term of the mixing condition of Theorem 12, for `λ² ≤ L Δ`. -/
theorem line_term_le {ε α δ L lamA lamB : ℝ} {Δ : ℕ} (hα : 0 < α) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ) (hαL : 512 * L * α ≤ (ε * δ) ^ 2) :
    4 * α * Δ * (lamA ^ 2 + lamB ^ 2) ≤ (ε * δ * Δ / 4) ^ 2 / 4 := by
  calc 4 * α * Δ * (lamA ^ 2 + lamB ^ 2) ≤ 4 * α * Δ * (2 * L * Δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 512 * L * α * (Δ ^ 2 / 64) := by ring
    _ ≤ (ε * δ) ^ 2 * (Δ ^ 2 / 64) := mul_le_mul_of_nonneg_right hαL (by positivity)
    _ = (ε * δ * Δ / 4) ^ 2 / 4 := by ring

end QuantumTanner

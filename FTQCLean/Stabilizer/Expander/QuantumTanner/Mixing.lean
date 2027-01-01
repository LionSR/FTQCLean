/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.Expansion

/-!
# Mixing in the graphs of a left-right Cayley complex

The distance argument for quantum Tanner codes counts edges between small vertex sets in five
bipartite graphs on `G`:

* the four *line graphs* joining a vertex to the vertex across a row or a column of its local
  view, with edge sets `G × A` (`h ↦ a h`, `k ↦ a⁻¹ k`) and `G × B` (`h ↦ h b`, `k ↦ k b⁻¹`);
* the *square graph* `(L10, L01)` between the vertices of types `10` and `01`.

Each is a bipartite spectral expander when `Cay(G, A)` and `Cay(G, B)` are, and the expander
mixing lemma bounds the edge counts by the mean `d |P| |Q| / |G|` plus `λ √(|P| |Q|)`.

## Main results

* `Bipartite.card_le_mixing`: expander mixing in "mean plus fluctuation" form.
* `QuantumTanner.card_rowL_le`, `card_rowR_le`, `card_colL_le`, `card_colR_le`: the line graphs.
* `QuantumTanner.card_square_le`: the square graph between types `10` and `01`.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, Lemmas 3–4.
-/

open Finset

namespace Bipartite

variable {E X Y : Type*} [Fintype E] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- **Expander mixing, one-sided form**: the number of edges between `S` and `T` is at most the
mean `|E| |S| |T| / (|X| |Y|)` plus `λ √(|S| |T|)`. -/
theorem card_le_mixing [Nonempty X] [Nonempty Y] {f : E → X} {g : E → Y} {dX dY : ℕ}
    (hf : IsRegular f dX) (hg : IsRegular g dY) {lam : ℝ} (hlam : 0 ≤ lam)
    (hG : IsSpectral f g lam) (S : Finset X) (T : Finset Y) :
    (#{e | f e ∈ S ∧ g e ∈ T} : ℝ) ≤
      Fintype.card E * S.card * T.card / (Fintype.card X * Fintype.card Y) +
        lam * √(S.card * T.card) := by
  have h := mixing hf hg hG S T
  have h1 := Real.sqrt_le_sqrt h
  have e : √(lam ^ 2 * S.card * T.card) = lam * √(S.card * T.card) := by
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam]
  rw [Real.sqrt_sq_eq_abs, e] at h1
  linarith [le_abs_self ((#{e | f e ∈ S ∧ g e ∈ T} : ℝ) -
    Fintype.card E * S.card * T.card / (Fintype.card X * Fintype.card Y))]

end Bipartite

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}

/-! ### Regularity -/

omit [Group G] in
theorem isRegular_of_unique {α : Type*} [Fintype α] {φ : G × α → G}
    (hφ : ∀ a y, #{h : G | φ (h, a) = y} = 1) :
    Bipartite.IsRegular φ (Fintype.card α) := by
  intro y
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  simp only [← Finset.card_filter, hφ, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

omit [Group G] in
theorem isRegular_fst {α : Type*} [Fintype α] :
    Bipartite.IsRegular (fun e : G × α => e.1) (Fintype.card α) :=
  isRegular_of_unique (φ := fun e : G × α => e.1) fun _ y =>
    Finset.card_eq_one.2 ⟨y, by ext; simp⟩

theorem card_mul_left_eq (a y : G) : #{h : G | a * h = y} = 1 :=
  Finset.card_eq_one.2 ⟨a⁻¹ * y, by ext h; simp [eq_inv_mul_iff_mul_eq]⟩

theorem card_mul_right_eq (b y : G) : #{h : G | h * b = y} = 1 :=
  Finset.card_eq_one.2 ⟨y * b⁻¹, by ext h; simp [eq_mul_inv_iff_mul_eq]⟩

/-! ### Spectral bounds -/

omit [Group G] [DecidableEq G] in
/-- Cauchy–Schwarz against a vector of controlled norm. -/
theorem sq_sum_mul_le {u w v : G → ℝ} {lam : ℝ} (hw : ∑ g, w g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2) :
    (∑ g, u g * w g) ^ 2 ≤ lam ^ 2 * (∑ g, u g ^ 2) * ∑ g, v g ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  have : 0 ≤ ∑ g, u g ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

omit [DecidableEq G] in
theorem isSpectral_rowL {lamA : ℝ}
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2) :
    Bipartite.IsSpectral (fun e : G × A => e.1) (fun e => (e.2 : G) * e.1) lamA := by
  intro u v _ hv
  have : Bipartite.bil (fun e : G × A => e.1) (fun e => (e.2 : G) * e.1) u v =
      ∑ g, u g * leftOp A v g := by
    simp only [Bipartite.bil, leftOp, Fintype.sum_prod_type, Finset.mul_sum]
  rw [this]
  exact sq_sum_mul_le (hA v hv)

omit [DecidableEq G] in
theorem isSpectral_rowR {lamA : ℝ}
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2) :
    Bipartite.IsSpectral (fun e : G × A => e.1) (fun e => (e.2 : G)⁻¹ * e.1) lamA := by
  intro u v hu _
  have : Bipartite.bil (fun e : G × A => e.1) (fun e => (e.2 : G)⁻¹ * e.1) u v =
      ∑ g, v g * leftOp A u g := by
    simp only [Bipartite.bil, leftOp, Fintype.sum_prod_type_right, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_mul_left (fun h => u h * v ((a : G)⁻¹ * h)) (a : G)]
    simp only [inv_mul_cancel_left]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  rw [this]
  have := sq_sum_mul_le (u := v) (hA u hu)
  linarith

omit [DecidableEq G] in
theorem isSpectral_colL {lamB : ℝ}
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2) :
    Bipartite.IsSpectral (fun e : G × B => e.1) (fun e => e.1 * (e.2 : G)) lamB := by
  intro u v _ hv
  have : Bipartite.bil (fun e : G × B => e.1) (fun e => e.1 * (e.2 : G)) u v =
      ∑ g, u g * rightOp B v g := by
    simp only [Bipartite.bil, rightOp, Fintype.sum_prod_type, Finset.mul_sum]
  rw [this]
  exact sq_sum_mul_le (hB v hv)

omit [DecidableEq G] in
theorem isSpectral_colR {lamB : ℝ}
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2) :
    Bipartite.IsSpectral (fun e : G × B => e.1) (fun e => e.1 * (e.2 : G)⁻¹) lamB := by
  intro u v hu _
  have : Bipartite.bil (fun e : G × B => e.1) (fun e => e.1 * (e.2 : G)⁻¹) u v =
      ∑ g, v g * rightOp B u g := by
    simp only [Bipartite.bil, rightOp, Fintype.sum_prod_type_right, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight (b : G)) fun h => u h * v (h * (b : G)⁻¹)]
    simp only [Equiv.coe_mulRight]
    simp only [mul_inv_cancel_right]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  rw [this]
  have := sq_sum_mul_le (u := v) (hB u hu)
  linarith

omit [DecidableEq G] in
/-- The square graph between the types `10` and `01` is a `λ_A λ_B`-spectral expander: its
biadjacency form is `⟨L_A u, R_B v⟩`. -/
theorem isSpectral_square' {lamA lamB : ℝ}
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2) :
    Bipartite.IsSpectral (L10 A B) (L01 A B) (lamA * lamB) := by
  intro u v hu hv
  have : Bipartite.bil (L10 A B) (L01 A B) u v = ∑ g, leftOp A u g * rightOp B v g := by
    simp only [Bipartite.bil, leftOp, rightOp, Fintype.sum_prod_type, L10, L01,
      Finset.sum_mul_sum]
  rw [this]
  have h1 := hA u hu
  have h2 := hB v hv
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (leftOp A u) (rightOp B v)
  have h0 : 0 ≤ ∑ g, u g ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0' : 0 ≤ ∑ g, rightOp B v g ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ g, leftOp A u g * rightOp B v g) ^ 2
      ≤ (∑ g, leftOp A u g ^ 2) * ∑ g, rightOp B v g ^ 2 := h
    _ ≤ (lamA ^ 2 * ∑ g, u g ^ 2) * (lamB ^ 2 * ∑ g, v g ^ 2) :=
        mul_le_mul h1 h2 h0' (mul_nonneg (sq_nonneg _) h0)
    _ = (lamA * lamB) ^ 2 * (∑ g, u g ^ 2) * ∑ g, v g ^ 2 := by ring

/-! ### Edge counts -/

omit [DecidableEq G] in
theorem mean_eq {α : Type*} [Fintype α] (p q : ℝ) :
    ((Fintype.card (G × α) : ℕ) : ℝ) * p * q / (Fintype.card G * Fintype.card G) =
      Fintype.card α * p * q / Fintype.card G := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod]
  push_cast
  field_simp

/-- Edges `h → a h` between `P` and `Q`. -/
theorem card_rowL_le {lamA : ℝ} (hlamA : 0 ≤ lamA)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (P Q : Finset G) :
    (#{e : G × A | e.1 ∈ P ∧ (e.2 : G) * e.1 ∈ Q} : ℝ) ≤
      A.card * P.card * Q.card / Fintype.card G + lamA * √(P.card * Q.card) := by
  have h := Bipartite.card_le_mixing isRegular_fst
    (isRegular_of_unique (φ := fun e : G × A => (e.2 : G) * e.1)
      fun a y => card_mul_left_eq (a : G) y) hlamA (isSpectral_rowL hA) P Q
  rwa [mean_eq, Fintype.card_coe] at h

/-- Edges `k → a⁻¹ k` between `P` and `Q`. -/
theorem card_rowR_le {lamA : ℝ} (hlamA : 0 ≤ lamA)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (P Q : Finset G) :
    (#{e : G × A | e.1 ∈ P ∧ (e.2 : G)⁻¹ * e.1 ∈ Q} : ℝ) ≤
      A.card * P.card * Q.card / Fintype.card G + lamA * √(P.card * Q.card) := by
  have h := Bipartite.card_le_mixing isRegular_fst
    (isRegular_of_unique (φ := fun e : G × A => (e.2 : G)⁻¹ * e.1)
      fun a y => card_mul_left_eq ((a : G)⁻¹) y) hlamA (isSpectral_rowR hA)
    P Q
  rwa [mean_eq, Fintype.card_coe] at h

/-- Edges `h → h b` between `P` and `Q`. -/
theorem card_colL_le {lamB : ℝ} (hlamB : 0 ≤ lamB)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (P Q : Finset G) :
    (#{e : G × B | e.1 ∈ P ∧ e.1 * (e.2 : G) ∈ Q} : ℝ) ≤
      B.card * P.card * Q.card / Fintype.card G + lamB * √(P.card * Q.card) := by
  have h := Bipartite.card_le_mixing isRegular_fst
    (isRegular_of_unique (φ := fun e : G × B => e.1 * (e.2 : G))
      fun b y => card_mul_right_eq (b : G) y) hlamB (isSpectral_colL hB) P Q
  rwa [mean_eq, Fintype.card_coe] at h

/-- Edges `k → k b⁻¹` between `P` and `Q`. -/
theorem card_colR_le {lamB : ℝ} (hlamB : 0 ≤ lamB)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (P Q : Finset G) :
    (#{e : G × B | e.1 ∈ P ∧ e.1 * (e.2 : G)⁻¹ ∈ Q} : ℝ) ≤
      B.card * P.card * Q.card / Fintype.card G + lamB * √(P.card * Q.card) := by
  have h := Bipartite.card_le_mixing isRegular_fst
    (isRegular_of_unique (φ := fun e : G × B => e.1 * (e.2 : G)⁻¹)
      fun b y => card_mul_right_eq ((b : G)⁻¹) y) hlamB
    (isSpectral_colR hB) P Q
  rwa [mean_eq, Fintype.card_coe] at h

/-- Squares between `P` (type `10`) and `Q` (type `01`). -/
theorem card_square_le {lamA lamB : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (P Q : Finset G) :
    (#{q : Sq A B | L10 A B q ∈ P ∧ L01 A B q ∈ Q} : ℝ) ≤
      A.card * B.card * P.card * Q.card / Fintype.card G +
        lamA * lamB * √(P.card * Q.card) := by
  have h := Bipartite.card_le_mixing (card_filter_label isChart_10) (card_filter_label isChart_01)
    (mul_nonneg hlamA hlamB) (isSpectral_square' hA hB) P Q
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have e : ((Fintype.card (Sq A B) : ℕ) : ℝ) * P.card * Q.card /
      (Fintype.card G * Fintype.card G) = A.card * B.card * P.card * Q.card / Fintype.card G := by
    simp only [Sq, Fintype.card_prod, Fintype.card_coe]
    push_cast
    field_simp
  rwa [e] at h

end QuantumTanner

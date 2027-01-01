/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.GoodExpanderCodes
import FTQCLean.Classical.LDPC.Random
import FTQCLean.Codes.Bounds.CSSGilbertVarshamov
import FTQCLean.FT.Decoding.Window.Compiler
import FTQCLean.Stabilizer.ProductCodes.HGP.Parameters
import FTQCLean.Stabilizer.Concatenation.InterleavedConcatenation

/-!
# Positive-rate CSS families at the inverse-square obstruction

Start from a rectangular Tillich–Zémor product. Its two lengths are
chosen to compensate for the different distance multipliers of linked
windows. A fixed inner CSS code interleaved across copies of this product
adjusts the distance prefactor. The width bound is fixed before sending
the length to infinity. The construction only needs existence of the
classical and inner codes, supplied by counting.
-/

open Matrix Finset Module Filter

namespace WindowCode.Linked

variable {x y s u g t b M n w : ℕ} {p c : ℝ}

section Product

open LinearCode

/-- Extract independent rows of a Gallager check matrix. Column weights
can only decrease. We need just the primal part of `exists_good_config`. -/
theorem classical_block (hx : 0 < x) :
    ∃ (r : ℕ) (H : Matrix (Fin r) (Fin (400 * x)) F2),
      r ≤ 200 * x ∧ H.RowWeightLe 16 ∧ H.ColWeightLe 8 ∧ ofCheck Hᵀ = ⊥ ∧
      200 * x ≤ finrank F2 (ofCheck H) ∧
      (↑(2 * x : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (ofCheck H : Set (Fin (400 * x) → F2)) := by
  rw [show 400 * x = 16 * (25 * x) by ring]
  obtain ⟨σ, hs, _⟩ := exists_good_config (by omega : 1 ≤ 25 * x)
  obtain ⟨r, H, hi, he, hr, hc⟩ := exists_linearIndependent_rows (ldpcCheck σ)
  have ht := CSSCode.ofCheck_transpose_eq_bot_of_linearIndependent hi
  have h1 := finrank_ofCheck_add_rank Hᵀ
  rw [ht, finrank_bot, Matrix.rank_transpose, Fintype.card_fin] at h1
  have h2 := finrank_ofCheck_add_rank H
  rw [Fintype.card_fin] at h2
  have h3 := finrank_ofCheck_add_rank (ldpcCheck σ)
  rw [Fintype.card_fin, ← he] at h3
  have h4 := (ldpcCheck σ).rank_le_card_height
  rw [Fintype.card_fin] at h4
  refine ⟨r, H, by omega, fun i => ?_, fun j => (hc j).trans (ldpcCheck_colWeightLe σ j),
    ht, by omega, ?_⟩
  · obtain ⟨j, hj⟩ := hr i
    rw [hj]
    exact ldpcCheck_rowWeightLe σ j
  · rw [he, natCast_le_minDist_ofCheck_iff]
    exact fun v hv hw => hs v hv (by unfold ldpcDist; omega)

/-- Rectangular hypergraph product with a free aspect ratio. Compare
Tillich–Zémor, arXiv:0903.0566, Theorem 15 and the two sector bounds
`min_minDist_le_xDistance_hgp` and `min_minDist_le_zDistance_hgp`. -/
theorem rectangular (hx : 0 < x) (hy : 0 < y) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (C : CSSCode V),
      Sparse C 24 ∧ Fintype.card V ≤ 200000 * (x * y) ∧
      40000 * (x * y) ≤ C.toStabCode.numLogical ∧ C.XDistGE (2 * y) ∧ C.ZDistGE (2 * x) := by
  obtain ⟨r, A, hr, ha, ha', hat, hka, hda⟩ := classical_block hx
  obtain ⟨q, B, hq, hb, hb', hbt, hkb, hdb⟩ := classical_block hy
  refine ⟨_, inferInstance, inferInstance, CSSCode.hgp A B,
    ⟨_, _, inferInstance, inferInstance, hgpHX A B, hgpHZ A B, rfl, rfl,
      rowWeightLe_hgpHX ha hb', (colWeightLe_hgpHX ha' hb).mono (by decide),
      rowWeightLe_hgpHZ ha' hb, (colWeightLe_hgpHZ ha hb').mono (by decide)⟩,
      ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
    simp only [Fintype.card_fin]
    exact (Nat.add_le_add_left (Nat.mul_le_mul hr hq) _).trans_eq (by ring)
  · rw [CSSCode.numLogical_hgp, hat, finrank_bot, zero_mul, add_zero]
    exact (show 40000 * (x * y) = 200 * x * (200 * y) by ring).trans_le (Nat.mul_le_mul hka hkb)
  · rw [← CSSCode.le_xDistance_iff]
    refine le_trans ?_ (CSSCode.min_minDist_le_xDistance_hgp A B)
    rw [hat, minDist_bot, min_top_right]
    exact hdb
  · rw [← CSSCode.le_zDistance_iff]
    refine le_trans ?_ (CSSCode.min_minDist_le_zDistance_hgp A B)
    rw [hbt, minDist_bot, min_top_right]
    exact hda

end Product

/-- A binomial-volume estimate at relative distance `1/32`. -/
theorem volume (s : ℕ) : ∑ j ∈ range s, (32 * s).choose j ≤ 2 ^ (7 * s) := by
  apply le_of_mul_le_mul_right _ (show 0 < 16 ^ (31 * s) by positivity)
  calc
    _ ≤ ∑ j ∈ range (32 * s + 1),
        (1 : ℕ) ^ j * 16 ^ (32 * s - j) * ↑((32 * s).choose j) := by
      rw [sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset (range_mono (by omega : s ≤ 32 * s + 1)))
      refine sum_le_sum fun j hj => ?_
      rw [one_pow, one_mul, mul_comm ((32 * s).choose j)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by
        have := mem_range.mp hj; omega))
    _ = (17 ^ 32) ^ s := by
      rw [← pow_mul]
      simpa only [Nat.cast_id] using (add_pow (1 : ℕ) 16 (32 * s)).symm
    _ ≤ (2 ^ 7 * 16 ^ 31) ^ s := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

/-- A fixed rate-one-half inner code with linear distance. This uses the
finite CSS Gilbert–Varshamov bound of `CSSGilbertVarshamov.lean`,
following Nielsen–Chuang Section 10.4.2, equation (10.79). -/
theorem inner_block (hs : 0 < s) :
    ∃ B : CSSCode (Fin (32 * s)), B.toStabCode.numLogical = 16 * s ∧
      B.XDistGE s ∧ B.ZDistGE s := by
  have h : (∑ j ∈ range s, (32 * s).choose j) *
      (2 ^ (32 * s - 8 * s) + 2 ^ (32 * s - 8 * s)) ≤ 2 ^ (32 * s) := by
    refine (Nat.mul_le_mul_right _ (volume s)).trans ?_
    rw [← two_mul, ← pow_succ', ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨B, hk, hd⟩ := CSSCode.exists_distGE_of_gilbertVarshamov'
    (ι := Fin (32 * s)) (a := 8 * s) (b := 8 * s) (d := s)
    (by rw [Fintype.card_fin]; omega) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hk
  exact ⟨B, by omega, CSSCode.distGE_toStabCode_iff.mp hd⟩

/-! ## Check matrices of an interleaved concatenation -/

section Interleave

variable {V Y K X U : Type}
  {H : Matrix X V F2} {D : Matrix U Y F2} {f : K → Y → F2}

/-- Apply the outer check to the indicated inner logical operator. -/
def tensors (H : Matrix X V F2) (f : K → Y → F2) : Matrix (X × K) (V × Y) F2 :=
  Matrix.of fun a => LinearCode.tensor (H.row a.1) (f a.2)

variable [Fintype K] [Fintype X]

theorem tensors_eval (H : Matrix X V F2) (f : K → Y → F2) (c : X × K → F2) :
    c ᵥ* tensors H f = CSSCode.encode f (fun p => ((fun x => c (x, p.2)) ᵥ* H) p.1) := by
  funext ⟨v, y⟩
  simp only [vecMul, dotProduct, tensors, Matrix.of_apply, LinearCode.tensor, Matrix.row_apply,
    CSSCode.encode, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type_right,
    sum_mul, mul_assoc]

omit [Fintype X] in
theorem tensors_span [Finite X] (H : Matrix X V F2) (f : K → Y → F2) :
    LinearCode.ofGenerator (tensors H f) =
      (CSSCode.colCode K (LinearCode.ofGenerator H)).map (CSSCode.encode f) := by
  let := Fintype.ofFinite X
  ext e
  constructor
  · intro he
    obtain ⟨c, rfl⟩ := LinearCode.mem_ofGenerator.mp he
    rw [tensors_eval]
    exact ⟨fun p => ((fun x => c (x, p.2)) ᵥ* H) p.1,
      fun k => LinearCode.vecMul_mem_ofGenerator H (fun x => c (x, k)), rfl⟩
  · rintro ⟨e, he, rfl⟩
    choose c hc using fun k => LinearCode.mem_ofGenerator.mp (he k)
    refine LinearCode.mem_ofGenerator.mpr ⟨fun a => c a.2 a.1, ?_⟩
    rw [tensors_eval]
    exact congrArg (CSSCode.encode f) (funext fun p => congrFun (hc p.2) p.1)

omit [Fintype X] [Fintype K] in
theorem tensors_rows [Fintype V] [Fintype Y] (h : H.RowWeightLe u) (f : K → Y → F2) :
    (tensors H f).RowWeightLe (u * Fintype.card Y) := by
  rintro ⟨i, k⟩
  change hammingNorm (LinearCode.tensor (H.row i) (f k)) ≤ _
  rw [LinearCode.hammingNorm_tensor]
  exact Nat.mul_le_mul (h i) hammingNorm_le_card_fintype

theorem tensors_cols (h : H.ColWeightLe u) (f : K → Y → F2) :
    (tensors H f).ColWeightLe (u * Fintype.card K) := by
  rintro ⟨v, y⟩
  change hammingNorm (LinearCode.tensor (H.col v) (fun k => f k y)) ≤ _
  rw [LinearCode.hammingNorm_tensor]
  exact Nat.mul_le_mul (h v) hammingNorm_le_card_fintype

variable [Fintype V] [DecidableEq V] [Fintype Y] [Fintype U] {C : CSSCode V} {B : CSSCode Y}

def blockRows (H : Matrix X V F2) (D : Matrix U Y F2) (f : K → Y → F2) :=
  Matrix.fromRows (copies V D) (tensors H f)

omit [Fintype X] [Fintype U] [Fintype V] [Fintype Y] in
theorem blockRows_span [Finite X] [Finite U] [Finite V] (H : Matrix X V F2)
    (D : Matrix U Y F2) (f : K → Y → F2) :
    LinearCode.ofGenerator (blockRows H D f) = CSSCode.rowCode V (LinearCode.ofGenerator D) ⊔
      (CSSCode.colCode K (LinearCode.ofGenerator H)).map (CSSCode.encode f) := by
  rw [blockRows, fromRows_span, tensors_span]
  congr 1
  ext e
  exact copies_span D e

omit [Fintype X] [Fintype U] [Fintype K] in
theorem blockRows_rows (hH : H.RowWeightLe u) (hD : D.RowWeightLe s) (f : K → Y → F2) :
    (blockRows H D f).RowWeightLe (max s (u * Fintype.card Y)) := by
  rintro (i | i)
  · exact (copies_rows hD i).trans (le_max_left _ _)
  · exact (tensors_rows hH f i).trans (le_max_right _ _)

omit [Fintype Y] in
theorem blockRows_cols (hH : H.ColWeightLe u) (hD : D.ColWeightLe s) (f : K → Y → F2) :
    (blockRows H D f).ColWeightLe (s + u * Fintype.card K) :=
  stack_cols (copies_cols hD) (tensors_cols hH f)

/-- Any fixed inner code admits a width bound using bases of its two
check spaces. -/
theorem sparse_card (B : CSSCode Y) : Sparse B (Fintype.card Y) := by
  obtain ⟨A, _, ha⟩ := LinearCode.exists_generator B.C_X
  obtain ⟨D, _, hd⟩ := LinearCode.exists_generator B.C_Z
  have h := B.numLogical_toStabCode_add
  refine ⟨_, _, inferInstance, inferInstance, A, D, ha, hd,
    fun _ => hammingNorm_le_card_fintype, fun _ => hammingNorm_le_card_fintype.trans ?_,
    fun _ => hammingNorm_le_card_fintype, fun _ => hammingNorm_le_card_fintype.trans ?_⟩
  all_goals rw [Fintype.card_fin]; omega

omit [DecidableEq V] in
/-- Each site sees its inner checks and at most one copy of each
incident outer check per inner logical. -/
theorem Sparse.interleave {lx lz : K → Y → F2} (hC : Sparse C u)
    (hB : Sparse B s) (hb : B.IsLogicalBasis lx lz) :
    Sparse (C.interleave B hb)
      (max (max s (u * Fintype.card Y)) (s + u * Fintype.card K)) := by
  classical
  obtain ⟨X, Z, _, _, A, D, ha, hd, hr, hc, hr', hc'⟩ := hC
  obtain ⟨I, J, _, _, H, G, hh, hg, hi, hj, hi', hj'⟩ := hB
  refine ⟨_, _, inferInstance, inferInstance, blockRows A H lx, blockRows D G lz, ?_, ?_,
    (blockRows_rows hr hi lx).mono (le_max_left _ _),
    (blockRows_cols hc hj lx).mono (le_max_right _ _),
    (blockRows_rows hr' hi' lz).mono (le_max_left _ _),
    (blockRows_cols hc' hj' lz).mono (le_max_right _ _)⟩
  · rw [blockRows_span, ha, hh]; rfl
  · rw [blockRows_span, hd, hg]; rfl

end Interleave

/-- Arbitrarily asymmetric distances before linking. The fixed inner
code costs a factor of two in rate and improves the ratio of the
distance product to the length by a factor of at least `s/32`. -/
theorem outer (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (C : CSSCode V),
      Sparse C (768 * s) ∧ Fintype.card V ≤ 6400000 * (x * y) * s ∧
      640000 * (x * y) * s ≤ C.toStabCode.numLogical ∧
      C.XDistGE (2 * y * s) ∧ C.ZDistGE (2 * x * s) := by
  obtain ⟨V, fV, eV, C, hC, hn, hk, hd, hd'⟩ := rectangular hx hy
  obtain ⟨B, hb, hX, hZ⟩ := inner_block hs
  obtain ⟨lx, lz, hlx, hlz, he, hne⟩ := B.exists_logicalVectors
  have bB : B.IsLogicalBasis lx lz := CSSCode.IsLogicalBasis.ofPairing hlx hlz
    (by
      intro i j
      split
      · subst j; exact he i
      · exact hne i j ‹_›) (Fintype.card_fin _)
  refine ⟨_, inferInstance, inferInstance, C.interleave B bB, ?_, ?_, ?_,
    C.xDistGE_interleave bB hd hX, C.zDistGE_interleave bB hd' hZ⟩
  · have hu := hC.interleave (sparse_card B) bB
    simp only [Fintype.card_fin, hb] at hu
    rwa [show max (max (32 * s) (24 * (32 * s))) (32 * s + 24 * (16 * s)) = 768 * s by
      omega] at hu
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
  · rw [CSSCode.numLogical_interleave, hb]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ hk)

/-- A positive-rate family with arbitrarily many logical qubits and
distance at least `√(g N)`. The reciprocal rate bound `R` and the width
`w` are fixed before the length varies. Each channel hides all logical
phases simultaneously. -/
def Obstruction (w R g : ℕ) (p : ℝ) : Prop :=
  ∀ d₀ : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (C : CSSCode V)
      (d : ℕ) (ρ : Finset V → ℝ),
    Sparse C w ∧ d₀ ≤ d ∧ d ≤ C.toStabCode.numLogical ∧
    Fintype.card V ≤ R * C.toStabCode.numLogical ∧ g * Fintype.card V ≤ d ^ 2 ∧
    C.XDistGE d ∧ C.ZDistGE d ∧ IsLocalStochastic ρ (fun _ => p) ∧ Hidden C ρ

/-- Balance the two rectangular lengths against the known multipliers
of the linked code. -/
theorem obstruct [NeZero b] {R : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hg : 1600000 * g ≤ s) (hR : 10 * (n * b ^ M) ≤ R)
    (h : Transfer (768 * s) w b M n p) : Obstruction w R g p := by
  intro d₀
  let t := d₀ + 1
  let W := b ^ M
  have ht : 0 < t := Nat.succ_pos _
  have hW : 0 < W := pow_pos (NeZero.pos b) M
  obtain ⟨V, fV, eV, C, hC, hN, hK, hX, hZ⟩ :=
    outer (Nat.mul_pos hW ht) (Nat.mul_pos hn ht) hs
  obtain ⟨B, ρ, hB, he, hx, hz, hls, hh⟩ := h V C hC
  let d := 2 * (n * W) * t * s
  have hd0 : d₀ ≤ d := (Nat.le_succ _).trans
    ((Nat.le_mul_of_pos_left t (by positivity : 0 < 2 * (n * W))).trans
      (Nat.le_mul_of_pos_right _ hs))
  have hcard : Fintype.card (Wire V b M n) ≤
      6400000 * (W * t * (n * t)) * s * (n * W) := by
    rw [wire_card]
    exact Nat.mul_le_mul_right _ hN
  refine ⟨_, inferInstance, inferInstance, B, d, ρ, hB, hd0, ?_, ?_, ?_, ?_, ?_, hls, hh⟩
  · rw [he]
    calc
      _ ≤ d * (320000 * t) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = 640000 * (W * t * (n * t)) * s := by unfold d; ring
      _ ≤ _ := hK
  · rw [he]
    exact hcard.trans ((show 6400000 * (W * t * (n * t)) * s * (n * W) =
      10 * (n * W) * (640000 * (W * t * (n * t)) * s) by ring).trans_le
        (Nat.mul_le_mul hR hK))
  · calc
      _ ≤ g * (6400000 * (W * t * (n * t)) * s * (n * W)) := Nat.mul_le_mul_left _ hcard
      _ = 1600000 * g * (4 * (n * W) ^ 2 * t ^ 2 * s) := by ring
      _ ≤ s * (4 * (n * W) ^ 2 * t ^ 2 * s) := Nat.mul_le_mul_right _ hg
      _ = d ^ 2 := by unfold d; ring
  · rw [← CSSCode.le_xDistance_iff, hx, show d = 2 * (n * t) * s * b ^ M by unfold d W; ring,
      Nat.cast_mul]
    exact mul_le_mul_left (CSSCode.le_xDistance_iff.mpr hX) _
  · rw [← CSSCode.le_zDistance_iff, hz, show d = 2 * (W * t) * s * n by unfold d; ring,
      Nat.cast_mul]
    exact mul_le_mul_left (CSSCode.le_zDistance_iff.mpr hZ) _

/-- **Inverse-square local stochastic obstruction at positive rate.**
For any prescribed constant `g` the counterexamples have `d² ≥ g N`.
The width-independent constants can depend on `g` and `c`, so this does
not assert super-square-root growth at one fixed check width. -/
theorem positive_rate (g : ℕ) (hc : 1 < c) :
    ∃ M K : ℕ, ∀ᶠ w : ℕ in atTop, ∀ p : ℝ, c ≤ (w : ℝ) ^ 2 * p →
      Obstruction w (K * Nat.log 2 w * w ^ M) g p := by
  let s := 1600000 * g + 1
  have hs : 0 < s := Nat.succ_pos _
  obtain ⟨M, K, _, he⟩ := eventually_transfer (by positivity : 0 < 768 * s) hc
  refine ⟨M, 10 * K, ?_⟩
  filter_upwards [he] with w hw
  obtain ⟨b, n, hb, _, hn, _, hsize, ht⟩ := hw
  intro p hp
  exact obstruct hn hs (Nat.le_succ _) ((Nat.mul_le_mul_left 10 hsize).trans_eq (by ring))
    (ht p hp)

end WindowCode.Linked

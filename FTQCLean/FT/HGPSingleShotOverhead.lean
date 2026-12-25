/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCSSCircuit
import FTQCLean.FT.HGPSingleShotFamily

/-!
# Constant-overhead quantum memory with single-shot decoding

This file stores `W` logical qubits in `B` blocks of the hypergraph-product codes of
`FTQCLean.FT.HGPSingleShotFamily`. Each block is protected by the circuit-level CSS memory of
`FTQCLean.FT.HGPSingleShotCSSCircuit` (both check types measured in every round, hook errors,
Pauli-frame single-shot decoding).

## Results

* `sum_exists_block_le`: **the union bound over blocks.** If every block fails with probability at
  most `β` for every adversary, then some block of `B` fails with probability at most `B β`, for
  a joint adversary.
* `exists_css_constant_overhead_memory`: **a constant-overhead quantum memory.** Fix degrees
  `121 ≤ c < r`, a schedule depth `S` and a composite-fault structure `(s, K')`. Let the noise
  rate satisfy `p ≤ p_comp(r, S, s, K')`. Then for every polynomial `A W^β` and every `ε > 0`,
  all large `W` can be stored in `B` blocks, using at most `2 (r² + c²) / (r - c)² · W` data
  qubits, so that for every `T ≤ A W^β` rounds a logical error in some block has probability at
  most `ε`.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1 and Section 1.
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  HGPSSF

namespace SingleShotCSS

/-! ### Blocks -/

/-- The physical locations `(i, λ)` of block `i` act on the elementary locations `eff λ` of that
block; the locations of the other blocks act on none of them. -/
def effB {B : ℕ} {Λ L : Type*} (eff : Λ → Finset L) (i : Fin B) : Fin B × Λ → Finset L :=
  fun l => if l.1 = i then eff l.2 else ∅

theorem card_effB_le {B : ℕ} {Λ L : Type*} {eff : Λ → Finset L} {s : ℕ}
    (hs : ∀ l, #(eff l) ≤ s) (i : Fin B) (l : Fin B × Λ) : #(effB eff i l) ≤ s := by
  unfold effB
  split_ifs
  · exact hs _
  · simp

theorem card_touch_effB_le {B : ℕ} {Λ L : Type*} [Fintype Λ] [DecidableEq L]
    {eff : Λ → Finset L} {K' : ℕ} (hK : ∀ e, #(univ.filter fun l : Λ => e ∈ eff l) ≤ K')
    (i : Fin B) (e : L) : #(univ.filter fun l : Fin B × Λ => e ∈ effB eff i l) ≤ K' := by
  classical
  have hsub : (univ.filter fun l : Fin B × Λ => e ∈ effB eff i l) ⊆
      (univ.filter fun l : Λ => e ∈ eff l).image (fun l => (i, l)) := by
    intro l hl
    obtain ⟨j, μ⟩ := l
    have hl' := (mem_filter.mp hl).2
    unfold effB at hl'
    split_ifs at hl' with hj
    · simp only at hj
      exact mem_image.mpr ⟨μ, mem_filter.mpr ⟨mem_univ _, hl'⟩, by rw [hj]⟩
    · simp at hl'
  exact (card_le_card hsub).trans (card_image_le.trans (hK e))

theorem ite_exists_le {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    [Decidable (∃ i, P i)] {a : ℝ} (ha : 0 ≤ a) :
    (if ∃ i, P i then a else 0) ≤ ∑ i, if P i then a else 0 := by
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    calc a = if P i then a else 0 := by simp [hi]
      _ ≤ ∑ j, if P j then a else 0 :=
          single_le_sum (f := fun j => if P j then a else 0)
            (fun j _ => by split_ifs <;> simp [ha]) (mem_univ i)
  · exact sum_nonneg fun j _ => by split_ifs <;> simp [ha]

/-- The marginal of a joint kernel on the coordinate `i`. -/
theorem sum_ite_apply {Ω Y : Type*} {B : ℕ} [Fintype Y] [DecidableEq Y] (w : Ω → ℝ)
    (ad : Ω → (Fin B → Y) → ℝ) (P : Y → Prop) [DecidablePred P] (i : Fin B) (ω : Ω) :
    ∑ x : Fin B → Y, (if P (x i) then w ω * ad ω x else 0) =
      ∑ y, (if P y then w ω * ∑ x with x i = y, ad ω x else 0) := by
  rw [← sum_fiberwise univ (fun x : Fin B → Y => x i)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]]
  split_ifs <;> simp [mul_sum]

/-- **The union bound over blocks.** If block `i` fails with probability at most `β` under every
adversary kernel, then some block fails with probability at most `B β` under a joint
adversary. -/
theorem sum_exists_block_le {Ω Y : Type*} [Fintype Ω] [Fintype Y] {B : ℕ}
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {ad : Ω → (Fin B → Y) → ℝ} (had0 : ∀ ω x, 0 ≤ ad ω x)
    (had1 : ∀ ω, ∑ x, ad ω x = 1) (E : Fin B → Ω → Y → Prop) [∀ i ω, DecidablePred (E i ω)]
    {β : ℝ}
    (hblock : ∀ i (ad' : Ω → Y → ℝ), (∀ ω y, 0 ≤ ad' ω y) → (∀ ω, ∑ y, ad' ω y = 1) →
      ∑ ω, ∑ y, (if E i ω y then w ω * ad' ω y else 0) ≤ β) :
    ∑ ω, ∑ x : Fin B → Y, (if ∃ i, E i ω (x i) then w ω * ad ω x else 0) ≤ B * β := by
  classical
  calc ∑ ω, ∑ x : Fin B → Y, (if ∃ i, E i ω (x i) then w ω * ad ω x else 0)
      ≤ ∑ ω, ∑ x : Fin B → Y, ∑ i, (if E i ω (x i) then w ω * ad ω x else 0) :=
        sum_le_sum fun ω _ => sum_le_sum fun x _ =>
          ite_exists_le (fun i => E i ω (x i)) (mul_nonneg (hw ω) (had0 ω x))
    _ = ∑ ω, ∑ i, ∑ x : Fin B → Y, (if E i ω (x i) then w ω * ad ω x else 0) :=
        sum_congr rfl fun ω _ => sum_comm
    _ = ∑ i, ∑ ω, ∑ x : Fin B → Y, (if E i ω (x i) then w ω * ad ω x else 0) := sum_comm
    _ = ∑ i, ∑ ω, ∑ y, (if E i ω y then w ω * ∑ x with x i = y, ad ω x else 0) :=
        sum_congr rfl fun i _ => sum_congr rfl fun ω _ => sum_ite_apply w ad (E i ω) i ω
    _ ≤ ∑ _i : Fin B, β := sum_le_sum fun i _ => hblock i _
        (fun ω y => sum_nonneg fun x _ => had0 ω x)
        (fun ω => by rw [sum_fiberwise univ (fun x : Fin B → Y => x i), had1])
    _ = B * β := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### The number of logical qubits of a block -/

/-- The lower bound `k_m = (b_m (r - c))²` on the number of logical qubits of block `m`. -/
def famK (c r m : ℕ) : ℕ := (famB r m * (r - c)) ^ 2

theorem famK_pos {c r : ℕ} (hcr : c < r) (m : ℕ) : 0 < famK c r m := by
  have := famB_pos (r := r) (by omega) m
  unfold famK
  have : 0 < r - c := by omega
  positivity

theorem famB_mono (r : ℕ) {m m' : ℕ} (h : m ≤ m') : famB r m ≤ famB r m' := by
  unfold famB
  gcongr

theorem famK_mono {c r : ℕ} {m m' : ℕ} (h : m ≤ m') : famK c r m ≤ famK c r m' := by
  unfold famK
  have := famB_mono r h
  gcongr

theorem le_famK {c r : ℕ} (hcr : c < r) (m : ℕ) : m + 1 ≤ famK c r m := by
  have h1 : m + 1 ≤ famB r m := by
    unfold famB
    have : 0 < 4 * 36 ^ r * r ^ 2 * (11 + 10 * r) := by
      have : 0 < r := by omega
      positivity
    calc m + 1 ≤ 4 * 36 ^ r * r ^ 2 * (11 + 10 * r) * (m + 1) := Nat.le_mul_of_pos_left _ this
      _ = _ := by ring
  have h2 : famB r m ≤ famB r m * (r - c) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : famB r m * (r - c) ≤ (famB r m * (r - c)) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (famB_pos (by omega) m) (by omega))
  unfold famK
  omega

theorem famK_succ_le (c r m : ℕ) : famK c r (m + 1) ≤ 4 * famK c r m := by
  have h : famB r (m + 1) ≤ 2 * famB r m := by
    unfold famB
    nlinarith [Nat.zero_le (4 * 36 ^ r * r ^ 2 * (11 + 10 * r))]
  unfold famK
  calc (famB r (m + 1) * (r - c)) ^ 2 ≤ (2 * famB r m * (r - c)) ^ 2 := by gcongr
    _ = 4 * (famB r m * (r - c)) ^ 2 := by ring

/-- The physical qubits of block `m` per logical qubit: `N_m (r - c)² = k_m (r² + c²)`. -/
theorem famN_mul (c r m : ℕ) (hcr : c ≤ r) :
    (famN c r m : ℝ) * ((r : ℝ) - c) ^ 2 = (famK c r m : ℝ) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) := by
  unfold famN famK
  push_cast [Nat.cast_sub hcr]
  ring

/-! ### The memory -/

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **Every circuit on `B` blocks of `hgp H H` fails with probability at most `ε`.** Here
"every circuit" means: every pair of extraction schedules of depth `S`, every stopped
small-set-flip decoder, every physical circuit with locations `Fin B × Λ` (the same circuit
`effX`, `effZ` in each block, with at most `s` elementary locations per physical location and at
most `K'` physical locations per elementary location), every local stochastic law of rate `p` of
the faulty locations, and every joint adversary. Failure means a logical error in some block, in
either sector, after `T` noisy rounds and a final perfect round. -/
def MultiBlockBound {c b r : ℕ} (H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2)
    (S T B s K' : ℕ) (p ε : ℝ) : Prop :=
  ∀ (τX : KX c b r → QG c b r → Fin S) (τZ : KZ c b r → QG c b r → Fin S)
    (decS : (KX c b r → F2) → (KX c b r → F2) × (QG c b r → F2)),
    (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS σ)) →
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (QG c b r) (KX c b r) S T))
    (effZ : Λ → Finset (ExtLoc (QG c b r) (KZ c b r) S T)),
    (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
  ∀ (w : Finset (Fin B × Λ) → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (ad : Finset (Fin B × Λ) → (Fin B → (ExtLoc (QG c b r) (KX c b r) S T → F2) ×
      (ExtLoc (QG c b r) (KZ c b r) S T → F2)) → ℝ),
    (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
    ∑ ω, ∑ x, (if ∃ i, CircLogicalError (hgpHX H H) τX (stab H) decS
          (restrictTo (ω.biUnion (effB effX i)) (x i).1) ∨
        CircLogicalError (hgpHZ H H) τZ (stabZ H)
          (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS)
          (restrictTo (ω.biUnion (effB effZ i)) (x i).2)
        then w ω * ad ω x else 0) ≤ ε

theorem famK_le_famN (c r m : ℕ) : famK c r m ≤ famN c r m := by
  unfold famK famN
  have : famB r m * (r - c) ≤ famB r m * r := Nat.mul_le_mul_left _ (Nat.sub_le r c)
  have := Nat.pow_le_pow_left this 2
  omega

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **A constant-overhead quantum memory with single-shot decoding under circuit noise**
(Fawzi–Grospellier–Leverrier, Theorem 1). Let `121 ≤ c < r`. There are Gallager codes `H m` whose
hypergraph products have at least `k_m = (b_m (r - c))²` logical qubits and both distances
greater than `A_m`, such that the following holds. Fix a schedule depth `S`, a composite-fault
structure `(s, K')`, a rate `0 ≤ p ≤ p_comp(r, S, s, K')`, a polynomial `A W^β` and a target
`ε > 0`. Then every large number `W` of logical qubits fits in `B` blocks of some `hgp (H m) (H m)`,
`W ≤ B k_m`, with at most `2 (r² + c²) / (r - c)² · W` data qubits, and for every number
`T ≤ A W^β` of rounds every circuit on these blocks fails with probability at most `ε`
(`MultiBlockBound`). -/
theorem exists_css_constant_overhead_memory {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) :
    ∃ H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2,
      (∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r)) ∧
      (∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical) ∧
      (∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1)) ∧
      ∀ (S s K' : ℕ) {p A β ε : ℝ}, 1 ≤ s → 1 ≤ K' → 0 ≤ p → p ≤ pcomp r S s K' → 0 ≤ A →
        0 ≤ β → 0 < ε →
      ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (H m) (H m)).toStabCode.numLogical ∧
        ((B * famN c r m : ℕ) : ℝ) ≤ 2 * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (W : ℝ) ^ β → MultiBlockBound (H m) S T B s K' p ε := by
  have hr : 1 ≤ r := by omega
  have hex := fun m => exists_hgp_css_circuit_memory_threshold (b := famB r m) (A := famA r m)
    hc121 hcr.le (famA_le r m hr)
  choose H hcn hrn hrate hdX hdZ hmem using hex
  have hk : ∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical := fun m => by
    refine le_trans (le_of_eq ?_) (hrate m)
    unfold famK
    rw [Nat.mul_sub, mul_comm c]
  refine ⟨H, fun m => ⟨hcn m, hrn m⟩, hk, fun m => ⟨hdX m, hdZ m⟩,
    fun S s K' p A β ε hs1 hK1 hp0 hp hA hβ hε => ?_⟩
  -- The failure bound along the family.
  have hlim := (tendsto_fam_bound (c := c) (β := β) hr hA).const_mul ((8 : ℝ) * 4 ^ β)
  rw [mul_zero] at hlim
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hlim (Iic_mem_nhds hε))
  refine ⟨famK c r m₀, fun W hW => ?_⟩
  -- The block index: the largest `m` with `k_m ≤ W`.
  set m := Nat.findGreatest (fun m => famK c r m ≤ W) W with hm_def
  have hm₀W : m₀ ≤ W := (le_famK hcr m₀).trans' (Nat.le_succ _) |>.trans hW
  have hm₀m : m₀ ≤ m := Nat.le_findGreatest hm₀W hW
  have hkm : famK c r m ≤ W := Nat.findGreatest_spec (P := fun m => famK c r m ≤ W) hm₀W hW
  have hkm1 : W < famK c r (m + 1) := by
    by_cases h : m + 1 ≤ W
    · have := Nat.findGreatest_is_greatest (P := fun m => famK c r m ≤ W) (Nat.lt_succ_self m) h
      simpa using this
    · have := le_famK hcr (m + 1)
      omega
  have hk0 : 0 < famK c r m := famK_pos hcr m
  set k := famK c r m
  set B := W / k + 1
  have hBk : B * k ≤ 2 * W := by
    have := Nat.div_mul_le_self W k
    simp only [B, add_mul, one_mul]
    omega
  have hB4 : B ≤ 4 := by
    have : W / k < 4 := (Nat.div_lt_iff_lt_mul hk0).mpr (by
      have := famK_succ_le c r m
      omega)
    simp only [B]
    omega
  refine ⟨m, B, ?_, ?_, fun T hT => ?_⟩
  · -- Enough logical qubits.
    have h1 : W < W / k * k + k := Nat.lt_div_mul_add hk0
    calc W ≤ B * k := by simp only [B, add_mul, one_mul]; omega
      _ ≤ B * (CSSCode.hgp (H m) (H m)).toStabCode.numLogical := Nat.mul_le_mul_left _ (hk m)
  · -- Constant overhead.
    have hrc : (0 : ℝ) < ((r : ℝ) - c) ^ 2 := by
      have : (c : ℝ) < r := by exact_mod_cast hcr
      have : (0 : ℝ) < (r : ℝ) - c := by linarith
      positivity
    have hBk' : ((B * k : ℕ) : ℝ) ≤ 2 * W := by exact_mod_cast hBk
    rw [div_mul_eq_mul_div, le_div_iff₀ hrc]
    have hN := famN_mul c r m hcr.le
    push_cast at hBk' ⊢
    calc (B : ℝ) * famN c r m * ((r : ℝ) - c) ^ 2 = (B : ℝ) * k * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) := by
          rw [mul_assoc, hN]
          ring
      _ ≤ 2 * W * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) := by gcongr
      _ = 2 * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) * W := by ring
  · -- The failure probability.
    intro τX τZ decS hdecS Λ _ _ effX effZ hsX hsZ hKX hKZ w hw ad had0 had1
    refine (sum_exists_block_le hw.nonneg had0 had1 (fun i ω y =>
      CircLogicalError (hgpHX (H m) (H m)) τX (stab (H m)) decS
          (restrictTo (ω.biUnion (effB effX i)) y.1) ∨
        CircLogicalError (hgpHZ (H m) (H m)) τZ (stabZ (H m))
          (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS)
          (restrictTo (ω.biUnion (effB effZ i)) y.2))
      (fun i ad' h0 h1 => hmem m S (m + 1) T s K' (by omega) (famA_add_one r m).ge hs1 hK1
        τX τZ decS hdecS (Fin B × Λ) (effB effX i) (effB effZ i) (card_effB_le hsX i)
        (card_effB_le hsZ i) (card_touch_effB_le hKX i) (card_touch_effB_le hKZ i) w p hw hp0 hp
        ad' h0 h1)).trans ?_
    -- Bound the constant.
    set N : ℝ := (famN c r m : ℝ)
    have hN1 : (1 : ℝ) ≤ N := by
      have := famN_pos (c := c) hr m
      simp only [N]
      exact_mod_cast this
    have hN0 : (0 : ℝ) < N := by linarith
    have hW1 : (1 : ℝ) ≤ W := by
      have := famK_pos hcr m₀
      exact_mod_cast this.trans_le hW
    have hW4N : (W : ℝ) ≤ 4 * N := by
      have h1 := famK_succ_le c r m
      have h2 := famK_le_famN c r m
      have : W ≤ 4 * famN c r m := by omega
      simp only [N]
      exact_mod_cast this
    have hcard : (Fintype.card (QG c (famB r m) r ⊕ KX c (famB r m) r) : ℝ) ≤ 2 * N := by
      rw [card_noise]
      simp only [N, famN]
      push_cast
      nlinarith [sq_nonneg ((famB r m : ℝ) * r - c * famB r m)]
    have hdeg : (1 : ℝ) ≤ Real.exp 1 * (degG r : ℝ) := by
      have h1 : (1 : ℝ) ≤ degG r := by exact_mod_cast degG_pos hr
      have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      nlinarith
    have hWβ : (W : ℝ) ^ β ≤ 4 ^ β * N ^ β := by
      rw [← Real.mul_rpow (by norm_num) hN0.le]
      exact Real.rpow_le_rpow (by linarith) hW4N hβ
    have hT1 : (T : ℝ) + 1 ≤ (A + 1) * (4 ^ β * N ^ β) := by
      have h1 : (1 : ℝ) ≤ (W : ℝ) ^ β := Real.one_le_rpow hW1 hβ
      nlinarith
    have hC : 2 * (Fintype.card (QG c (famB r m) r ⊕ KX c (famB r m) r) : ℝ) /
        (Real.exp 1 * (degG r : ℝ)) ≤ 4 * N :=
      (div_le_self (by positivity) hdeg).trans (by linarith)
    have hh : (0 : ℝ) ≤ (1 / 2) ^ (m + 1) := by positivity
    have hB4' : (B : ℝ) ≤ 4 := by exact_mod_cast hB4
    have h4β : (0 : ℝ) < 4 ^ β := by positivity
    calc (B : ℝ) * (2 * (((T : ℝ) + 1) * (2 * (Fintype.card (QG c (famB r m) r ⊕
            KX c (famB r m) r) : ℝ) / (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ (m + 1))))
        ≤ 4 * (2 * (((A + 1) * (4 ^ β * N ^ β)) * (4 * N * (1 / 2) ^ (m + 1)))) := by
          gcongr
      _ = 8 * 4 ^ β * (4 * (A + 1) * N ^ (β + 1) * (1 / 2) ^ (m + 1)) := by
          rw [Real.rpow_add_one hN0.ne']
          ring
      _ ≤ ε := hm₀ m hm₀m

end SingleShotCSS

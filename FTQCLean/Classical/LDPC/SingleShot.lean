/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.SmallSetFlip
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Single-shot small-set-flip decoding with a noisy syndrome

The decoder sees the syndrome `HX e + D` of an error `e`, corrupted by a syndrome error `D`. It
repeatedly applies an **admissible** flip `F` (Fawzi–Grospellier–Leverrier, Algorithm 2): a small
flip whose syndrome is not too light, `|F| ≤ K |HX F|`, and which lowers the observed syndrome
weight by at least half the weight of `HX F`. It stops when no flip is admissible.

`round`: **if every reduced vector `x` of weight below `W` with nonzero syndrome contains a small
flip `F ⊆ x` with `|F| ≤ K |HX F|` whose syndrome lies mostly inside that of `x`
(`4 |HX F| + 5 |HX (x + F)| ≤ 5 |HX x|`, i.e. the drop is at least `4/5` of `|HX F|`), then every
stopped run leaves a residual error within `20 K |D|` of the stabilizers `S`.** With `D = 0` the
residual lies in `S`. The residual is bounded by the syndrome error alone, whatever the input
error: this is single-shot error correction (`round_preserves`).

The proof follows Fawzi–Grospellier–Leverrier, Proposition 14, Lemma 15 and Corollary 16.
Removing such flips one at a time decomposes a reduced `x` into disjoint flips `F_i` with
`4 ∑ |HX F_i| ≤ 5 |HX x|` (subvectors of reduced vectors are reduced, `Red.add`), and
`4 |x| ≤ 5 K |HX x|` (robustness). At a stopped state no `F_i` is admissible, so each meets the
observed syndrome in fewer than `3/4` of `HX F_i`; since the `HX F_i` cover `HX x`, this bounds
`|HX x|` by `16 |D|` (`claim`).

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, FOCS 2018, arXiv:1808.03821, Section 3.
-/

open Finset Matrix Relation

namespace SingleShot

/-! ### Overlaps -/

section Overlap

variable {α : Type*} [Fintype α]

/-- The number of coordinates where both vectors are nonzero. -/
def ov (s d : α → F2) : ℕ := #(univ.filter fun k => s k ≠ 0 ∧ d k ≠ 0)

theorem card_filter_eq_sum (p : α → Prop) [DecidablePred p] :
    #(univ.filter p) = ∑ k, if p k then 1 else 0 := Finset.card_filter p univ

theorem hammingNorm_add_add_two_mul_ov (s d : α → F2) :
    hammingNorm (s + d) + 2 * ov s d = hammingNorm s + hammingNorm d := by
  unfold hammingNorm ov
  simp only [card_filter_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases F2.eq_zero_or_eq_one (s k) with h | h <;>
    rcases F2.eq_zero_or_eq_one (d k) with h' | h' <;> simp [h, h', F2.add_self]

theorem ov_add_le (s a b : α → F2) : ov s (a + b) ≤ ov s a + ov s b := by
  unfold ov
  simp only [card_filter_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rcases F2.eq_zero_or_eq_one (s k) with h | h <;>
    rcases F2.eq_zero_or_eq_one (a k) with h' | h' <;>
    rcases F2.eq_zero_or_eq_one (b k) with h'' | h'' <;> simp [h, h', h'', F2.add_self]

theorem ov_comm (s d : α → F2) : ov s d = ov d s := by
  unfold ov; congr 1; ext; simp [and_comm]

theorem ov_le_hammingNorm_left (s d : α → F2) :
    ov s d ≤ hammingNorm s := by
  unfold ov hammingNorm
  refine card_le_card fun k hk => ?_
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact hk.1

/-- Overlap is always bounded by the weight of the right argument. -/
theorem ov_le_hammingNorm_right (s d : α → F2) :
    ov s d ≤ hammingNorm d := by
  unfold ov hammingNorm
  refine card_le_card fun k hk => ?_
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact hk.2

theorem hammingNorm_le_ov_add (x D : α → F2) : hammingNorm x ≤ ov (x + D) x + hammingNorm D := by
  unfold hammingNorm ov
  simp only [card_filter_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rcases F2.eq_zero_or_eq_one (x k) with h | h <;>
    rcases F2.eq_zero_or_eq_one (D k) with h' | h' <;> simp [h, h', F2.add_self]

theorem ov_zero_right (s : α → F2) : ov s 0 = 0 := by simp [ov]

/-- `F` is a subvector of `x`: its support lies in that of `x`. -/
def Sub (F x : α → F2) : Prop := ∀ k, F k ≠ 0 → x k ≠ 0

theorem Sub.ov_eq {F x : α → F2} (h : Sub F x) : ov x F = hammingNorm F := by
  unfold ov hammingNorm
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact h k

/-- Removing a subvector removes its weight. -/
theorem Sub.hammingNorm_add {F x : α → F2} (h : Sub F x) :
    hammingNorm (x + F) + hammingNorm F = hammingNorm x := by
  have := hammingNorm_add_add_two_mul_ov x F
  rw [h.ov_eq] at this
  omega

omit [Fintype α] in
theorem Sub.add_sub {F x : α → F2} (h : Sub F x) : Sub (x + F) x := by
  intro k hk hx
  have hF : F k ≠ 0 := by simpa [hx] using hk
  exact h k hF hx

omit [Fintype α] in
theorem Sub.trans {F x y : α → F2} (h : Sub F x) (h' : Sub x y) : Sub F y :=
  fun k hk => h' k (h k hk)

theorem ov_le_of_sub {x y : α → F2} (h : Sub y x) (z : α → F2) : ov y z ≤ ov x z := by
  unfold ov
  refine card_le_card fun k hk => ?_
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact ⟨h k hk.1, hk.2⟩

end Overlap

/-! ### Reduced vectors -/

variable {κ Q ι : Type*} [Fintype κ] [Fintype Q]

/-- `x` is **reduced** modulo `S`: no element of `S` lowers its weight. -/
def Red (S : Submodule F2 (Q → F2)) (x : Q → F2) : Prop :=
  ∀ z ∈ S, hammingNorm x ≤ hammingNorm (x + z)

/-- Subvectors of reduced vectors are reduced (Fawzi–Grospellier–Leverrier, Lemma 17). -/
theorem Red.of_sub {S : Submodule F2 (Q → F2)} {x y : Q → F2} (hx : Red S x) (h : Sub y x) :
    Red S y := by
  intro z hz
  have h1 := hammingNorm_add_add_two_mul_ov x z
  have h2 := hammingNorm_add_add_two_mul_ov y z
  have h3 := hx z hz
  have h4 := ov_le_of_sub h z
  omega

theorem Red.add {S : Submodule F2 (Q → F2)} {x F : Q → F2} (hx : Red S x) (h : Sub F x) :
    Red S (x + F) := hx.of_sub h.add_sub

theorem Red.eq_zero {S : Submodule F2 (Q → F2)} {x : Q → F2} (hx : Red S x) (hS : x ∈ S) :
    x = 0 := by
  have := hx x hS
  rw [F2.vec_add_self, hammingNorm_zero] at this
  exact hammingNorm_eq_zero.1 (Nat.le_zero.1 this)

/-- Every vector has a reduced representative. -/
theorem exists_red (S : Submodule F2 (Q → F2)) (x : Q → F2) :
    ∃ y ∈ S, Red S (x + y) ∧ hammingNorm (x + y) ≤ hammingNorm x := by
  classical
  obtain ⟨y, hy, hmin⟩ := (Set.toFinite (S : Set (Q → F2))).toFinset.exists_min_image
    (fun y => hammingNorm (x + y)) ⟨0, by simp⟩
  simp only [Set.Finite.mem_toFinset, SetLike.mem_coe] at hy hmin
  refine ⟨y, hy, fun z hz => ?_, by simpa using hmin 0 S.zero_mem⟩
  rw [add_assoc]
  exact hmin _ (S.add_mem hy hz)

/-! ### The decoder -/

/-- An **admissible flip** for the observed syndrome `s`: a small flip `F` with
`|F| ≤ K |HX F|` which lowers the weight of `s` by at least `|HX F| / 2`. -/
def Adm (HX : Matrix κ Q F2) (G : ι → Finset Q) (K : ℕ) (s : κ → F2) (F : Q → F2) : Prop :=
  SmallSetFlip.Small G F ∧ hammingNorm F ≤ K * hammingNorm (HX *ᵥ F) ∧
    hammingNorm (HX *ᵥ F) + 2 * hammingNorm (s + HX *ᵥ F) ≤ 2 * hammingNorm s

/-- **One round of the noisy-syndrome small-set-flip decoder** (Fawzi–Grospellier–Leverrier,
Algorithm 2): apply any admissible flip to the observed syndrome and the correction. -/
inductive Step (HX : Matrix κ Q F2) (G : ι → Finset Q) (K : ℕ) :
    (κ → F2) × (Q → F2) → (κ → F2) × (Q → F2) → Prop
  | flip (s : κ → F2) (C F : Q → F2) (h : Adm HX G K s F) :
      Step HX G K (s, C) (s + HX *ᵥ F, C + F)

/-- The decoder stops when no flip is admissible. -/
def Terminal (HX : Matrix κ Q F2) (G : ι → Finset Q) (K : ℕ) (s : (κ → F2) × (Q → F2)) :
    Prop :=
  ∀ F, ¬ Adm HX G K s.1 F

variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K : ℕ}

theorem Adm.lt {s : κ → F2} {F : Q → F2} (h : Adm HX G K s F) :
    hammingNorm (s + HX *ᵥ F) < hammingNorm s := by
  obtain ⟨⟨hF0, -⟩, hK, hd⟩ := h
  have h1 : 0 < hammingNorm F := hammingNorm_pos_iff.2 hF0
  have h2 : 0 < hammingNorm (HX *ᵥ F) := by
    rcases Nat.eq_zero_or_pos (hammingNorm (HX *ᵥ F)) with h | h
    · rw [h, mul_zero] at hK; omega
    · exact h
  omega

theorem exists_terminal (HX : Matrix κ Q F2) (G : ι → Finset Q) (K : ℕ)
    (s : (κ → F2) × (Q → F2)) : ∃ t, ReflTransGen (Step HX G K) s t ∧ Terminal HX G K t := by
  classical
  induction hn : hammingNorm s.1 using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : Terminal HX G K s
    · exact ⟨s, ReflTransGen.refl, hs⟩
    · simp only [Terminal, not_forall, not_not] at hs
      obtain ⟨F, hF⟩ := hs
      have hlt : hammingNorm (s.1 + HX *ᵥ F) < n := by rw [← hn]; exact hF.lt
      have hst : Step HX G K s (s.1 + HX *ᵥ F, s.2 + F) := Step.flip s.1 s.2 F hF
      obtain ⟨u, hu, hterm⟩ := ih _ hlt (s.1 + HX *ᵥ F, s.2 + F) rfl
      exact ⟨u, ReflTransGen.head hst hu, hterm⟩

/-- The state of a run from the noisy syndrome `HX e + D`: the observed syndrome is that of the
residual `e + C` plus `D`, and the correction weighs at most `2 K` times the drop of the observed
syndrome weight. -/
def Inv (HX : Matrix κ Q F2) (K : ℕ) (e : Q → F2) (D : κ → F2) (s : (κ → F2) × (Q → F2)) :
    Prop :=
  s.1 = HX *ᵥ (e + s.2) + D ∧
    hammingNorm s.2 + K * (2 * hammingNorm s.1) ≤ K * (2 * hammingNorm (HX *ᵥ e + D))

theorem inv_step {e : Q → F2} {D : κ → F2} {s t : (κ → F2) × (Q → F2)}
    (hst : Step HX G K s t) (hs : Inv HX K e D s) : Inv HX K e D t := by
  cases hst with
  | flip σ C F hF =>
    obtain ⟨hσ, hC⟩ := hs
    dsimp only at hσ hC
    refine ⟨?_, ?_⟩
    · change σ + HX *ᵥ F = HX *ᵥ (e + (C + F)) + D
      rw [hσ, ← add_assoc, mulVec_add HX (e + C) F, add_right_comm]
    · change hammingNorm (C + F) + K * (2 * hammingNorm (σ + HX *ᵥ F)) ≤ _
      obtain ⟨-, hK, hd⟩ := hF
      have h1 := hammingNorm_add_le C F
      have h2 := Nat.mul_le_mul_left K hd
      rw [mul_add] at h2
      omega

theorem inv_of_reflTransGen {e : Q → F2} {D : κ → F2} {s : (κ → F2) × (Q → F2)}
    (hrun : ReflTransGen (Step HX G K) (HX *ᵥ e + D, 0) s) : Inv HX K e D s := by
  induction hrun with
  | refl => exact ⟨by simp, by simp⟩
  | tail _ hst ih => exact inv_step hst ih

/-! ### The decomposition argument -/

/-- **The hypothesis of single-shot decoding**: every reduced vector of weight below `W` with
nonzero syndrome contains a small flip `F` with `|F| ≤ K |HX F|` whose syndrome lies mostly in
that of `x`: removing `F` lowers the syndrome weight by at least `4/5` of `|HX F|`. -/
def Key (HX : Matrix κ Q F2) (G : ι → Finset Q) (S : Submodule F2 (Q → F2)) (K W : ℕ) : Prop :=
  ∀ x : Q → F2, Red S x → hammingNorm x < W → HX *ᵥ x ≠ 0 → ∃ F, SmallSetFlip.Small G F ∧
    Sub F x ∧ hammingNorm F ≤ K * hammingNorm (HX *ᵥ F) ∧
    4 * hammingNorm (HX *ᵥ F) + 5 * hammingNorm (HX *ᵥ (x + F)) ≤ 5 * hammingNorm (HX *ᵥ x)

/-- No subvector of `x` is an admissible flip for `s`. -/
def NoAdm (HX : Matrix κ Q F2) (G : ι → Finset Q) (K : ℕ) (s : κ → F2) (x : Q → F2) : Prop :=
  ∀ F, Sub F x → ¬ Adm HX G K s F

theorem four_mul_ov_lt {s : κ → F2} {F : Q → F2} (h : ¬ (hammingNorm (HX *ᵥ F) +
    2 * hammingNorm (s + HX *ᵥ F) ≤ 2 * hammingNorm s)) :
    4 * ov s (HX *ᵥ F) < 3 * hammingNorm (HX *ᵥ F) := by
  have := hammingNorm_add_add_two_mul_ov s (HX *ᵥ F)
  omega

/-- **The decomposition claim** (Fawzi–Grospellier–Leverrier, proofs of Proposition 14 and
Lemma 15). For a reduced `x` of weight below `W` none of whose subvectors is admissible for the
syndrome `s`, there is a `T` (the total syndrome weight of a decomposition of `x` into good flips)
with `4 T ≤ 5 |HX x|` and `4 ov(s, HX x) ≤ 3 T`; moreover `4 |x| ≤ 5 K |HX x|`. -/
theorem claim {S : Submodule F2 (Q → F2)} {W : ℕ} (hdist : ∀ x, HX *ᵥ x = 0 →
    hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W) (s : κ → F2) :
    ∀ x : Q → F2, Red S x → hammingNorm x < W → NoAdm HX G K s x → ∃ T,
      4 * T ≤ 5 * hammingNorm (HX *ᵥ x) ∧ 4 * ov s (HX *ᵥ x) ≤ 3 * T ∧
      4 * hammingNorm x ≤ 5 * K * hammingNorm (HX *ᵥ x) := by
  intro x
  induction hn : hammingNorm x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hred hW hna
    subst hn
    by_cases hx : HX *ᵥ x = 0
    · have hx0 := hred.eq_zero (hdist x hx hW)
      subst hx0
      exact ⟨0, by simp, by simp [ov_zero_right], by simp⟩
    obtain ⟨F, hFs, hFx, hFK, hFd⟩ := hkey x hred hW hx
    have hw := hFx.hammingNorm_add
    have hF0 : 0 < hammingNorm F := hammingNorm_pos_iff.2 hFs.1
    obtain ⟨T', h1, h2, h3⟩ := ih (hammingNorm (x + F)) (by omega) (x + F) rfl
      (hred.add hFx) (by omega) fun F' hF' => hna F' (hF'.trans hFx.add_sub)
    have hσ : HX *ᵥ x = HX *ᵥ (x + F) + HX *ᵥ F := by
      rw [← mulVec_add, add_assoc, F2.vec_add_self, add_zero]
    have hov := ov_add_le s (HX *ᵥ (x + F)) (HX *ᵥ F)
    rw [← hσ] at hov
    have hadm : ¬ (hammingNorm (HX *ᵥ F) + 2 * hammingNorm (s + HX *ᵥ F) ≤
        2 * hammingNorm s) := fun h => hna F hFx ⟨hFs, hFK, h⟩
    have h4 := four_mul_ov_lt hadm
    refine ⟨T' + hammingNorm (HX *ᵥ F), by omega, by omega, ?_⟩
    have h5 := Nat.mul_le_mul_left 4 hFK
    have h6 := Nat.mul_le_mul_left K hFd
    calc 4 * hammingNorm x = 4 * hammingNorm (x + F) + 4 * hammingNorm F := by omega
      _ ≤ 5 * K * hammingNorm (HX *ᵥ (x + F)) + 4 * (K * hammingNorm (HX *ᵥ F)) :=
          Nat.add_le_add h3 h5
      _ = K * (4 * hammingNorm (HX *ᵥ F) + 5 * hammingNorm (HX *ᵥ (x + F))) := by ring
      _ ≤ K * (5 * hammingNorm (HX *ᵥ x)) := h6
      _ = 5 * K * hammingNorm (HX *ᵥ x) := by ring

/-- **Robustness** (Fawzi–Grospellier–Leverrier, Lemma 15): a reduced vector of weight below
`W` has `4 |x| ≤ 5 K |HX x|`. -/
theorem robust {S : Submodule F2 (Q → F2)} {W : ℕ} (hdist : ∀ x, HX *ᵥ x = 0 →
    hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W) {x : Q → F2} (hred : Red S x)
    (hW : hammingNorm x < W) : 4 * hammingNorm x ≤ 5 * K * hammingNorm (HX *ᵥ x) := by
  obtain ⟨T, -, -, h⟩ := claim (s := 0) hdist hkey x hred hW fun F _ hF => by
    obtain ⟨⟨hF0, -⟩, hK, hd⟩ := hF
    have h1 : 0 < hammingNorm F := hammingNorm_pos_iff.2 hF0
    have h2 : 0 < hammingNorm (HX *ᵥ F) := by
      rcases Nat.eq_zero_or_pos (hammingNorm (HX *ᵥ F)) with h | h
      · rw [h, mul_zero] at hK; omega
      · exact h
    simp only [zero_add, hammingNorm_zero, mul_zero] at hd
    omega
  exact h

/-! ### Single-shot decoding -/

/-- **Single-shot small-set-flip** (Fawzi–Grospellier–Leverrier, Corollary 16, with the
Hamming-weight version of their constants). Let `S` be a space of vectors with zero syndrome
containing every vector of weight below `W` with zero syndrome, and assume `Key`. Let the
observed syndrome be `HX e + D`, with `|e| + 2 K |HX e + D| < W`. Then the decoder stops, and
every stopped run leaves a residual `e + C` within `20 K |D|` of `S`. -/
theorem round [Finite ι] {S : Submodule F2 (Q → F2)} {W : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    {e : Q → F2} {D : κ → F2}
    (hsmall : hammingNorm e + K * (2 * hammingNorm (HX *ᵥ e + D)) < W) :
    (∃ s, ReflTransGen (Step HX G K) (HX *ᵥ e + D, 0) s ∧ Terminal HX G K s) ∧
      ∀ s, ReflTransGen (Step HX G K) (HX *ᵥ e + D, 0) s → Terminal HX G K s →
        ∃ y ∈ S, hammingNorm (e + s.2 + y) ≤ 20 * K * hammingNorm D := by
  refine ⟨exists_terminal HX G K _, fun s hrun hterm => ?_⟩
  obtain ⟨hσ, hC⟩ := inv_of_reflTransGen hrun
  obtain ⟨y, hy, hred, hle⟩ := exists_red S (e + s.2)
  set x := e + s.2 + y
  have hW : hammingNorm x < W := by
    have := hammingNorm_add_le e s.2
    omega
  have hσx : s.1 = HX *ᵥ x + D := by
    rw [hσ, mulVec_add HX (e + s.2) y, hS0 y hy, add_zero]
  obtain ⟨T, h1, h2, h3⟩ := claim hdist hkey s.1 x hred hW fun F _ hF => hterm F hF
  have h4 := hammingNorm_le_ov_add (HX *ᵥ x) D
  rw [← hσx] at h4
  refine ⟨y, hy, ?_⟩
  have h5 : hammingNorm (HX *ᵥ x) ≤ 16 * hammingNorm D := by omega
  have h6 := Nat.mul_le_mul_left (5 * K) h5
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 by norm_num)
  calc 4 * hammingNorm x ≤ 5 * K * hammingNorm (HX *ᵥ x) := h3
    _ ≤ 5 * K * (16 * hammingNorm D) := h6
    _ = 4 * (20 * K * hammingNorm D) := by ring

/-- **Single-shot decoding over many rounds.** If the residual error entering a round is within
`20 K B` of the stabilizers (`|e₀| ≤ 20 K B` for a representative), the round adds a fresh error
`n` with `|n| ≤ B'` and the syndrome error has `|D| ≤ B`, then every stopped run leaves a residual
again within `20 K B` of `S`, provided `(20 K B + B') + 2 K (Δ (20 K B + B') + B) < W` for a
column bound `Δ`. By induction the residual stays bounded through any number of rounds of noisy
syndrome measurement, each decoded once. -/
theorem round_preserves [Finite ι] {S : Submodule F2 (Q → F2)} {W Δ B B' : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ x : Q → F2, hammingNorm (HX *ᵥ x) ≤ Δ * hammingNorm x)
    (hW : (20 * K * B + B') + K * (2 * (Δ * (20 * K * B + B') + B)) < W)
    {e₀ n : Q → F2} {D : κ → F2} (he₀ : hammingNorm e₀ ≤ 20 * K * B)
    (hn : hammingNorm n ≤ B') (hD : hammingNorm D ≤ B) :
    (∃ s, ReflTransGen (Step HX G K) (HX *ᵥ (e₀ + n) + D, 0) s ∧ Terminal HX G K s) ∧
      ∀ s, ReflTransGen (Step HX G K) (HX *ᵥ (e₀ + n) + D, 0) s → Terminal HX G K s →
        ∃ y ∈ S, hammingNorm (e₀ + n + s.2 + y) ≤ 20 * K * B := by
  have he : hammingNorm (e₀ + n) ≤ 20 * K * B + B' :=
    (hammingNorm_add_le e₀ n).trans (Nat.add_le_add he₀ hn)
  have hs : hammingNorm (HX *ᵥ (e₀ + n) + D) ≤ Δ * (20 * K * B + B') + B :=
    (hammingNorm_add_le _ _).trans (Nat.add_le_add ((hcol _).trans
      (Nat.mul_le_mul_left Δ he)) hD)
  have hsmall : hammingNorm (e₀ + n) + K * (2 * hammingNorm (HX *ᵥ (e₀ + n) + D)) < W :=
    lt_of_le_of_lt (Nat.add_le_add he (Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 hs))) hW
  obtain ⟨h1, h2⟩ := round hS0 hdist hkey hsmall
  refine ⟨h1, fun s hrun hterm => ?_⟩
  obtain ⟨y, hy, hle⟩ := h2 s hrun hterm
  exact ⟨y, hy, hle.trans (Nat.mul_le_mul_left _ hD)⟩

end SingleShot

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.SingleShotRounds
import FTQCLean.Stabilizer.ProductCodes.HGP.GallagerSingleShot
import FTQCLean.Stabilizer.ProductCodes.HGP.SingleShotFGL

/-!
# FGL Proposition 14, Lemma 28, and unconditional parallel single-shot decoding

This module closes the main remaining gaps in Section 3 (Proposition 14) and Section 4 (Lemma 28
and discharging `SingleShot.Mass` for Algorithm 3) of Fawzi, Grospellier, and Leverrier,
*Constant overhead quantum fault-tolerance with quantum expander codes*, arXiv:1808.03821v1:

1. **Full sum bound of FGL Proposition 14** (`SingleShot.proposition14_of_key`, and at the paper's
   exact `δ < 1/16`, `0 < β < 1 - 16 δ` in `HGPSSF.FGL.proposition14_of_expansion`): any small
   error decomposes into pairwise disjoint flips whose valid/admissible subset has total syndrome
   weight at least `c₁ (|σ_X(x)| - c₂ |D ∩ σ_X(x)|)`.
2. **Discharging `SingleShot.Mass` from `SingleShot.Key`** (`SingleShot.mass_of_key`): keeping
   the flip of largest syndrome inside each generator (repairing the multi-flip-per-generator slip
   in FGL Lemma 32 documented in `docs/paper-gaps/fgl18_parallel_rounds.tex`) and averaging over
   any `χ`-colouring proves `SingleShot.Mass HX G K colour W (1 / (4 * w * χ)) 16` unconditionally
   from `SingleShot.Key`.
3. **Explicit chromatic bound for HGP generators** (`HGPSSF.exists_isParColoring_hgp`, FGL
   Lemma 28): for any parity-check matrix `H` of column weight `≤ c` and row weight `≤ r`, the
   `Z`-generators of `hgp H H` have syndrome neighbourhoods
   `N (a, b) = FlipDecoder.nbr H a ×ˢ rn H b` of size
   `≤ c * r` and admit a disjoint colouring with `(c * r)² + 1` colours.
4. **End-to-end unconditional logarithmic-sweep parallel single-shot decoding**
   (`HGPSSF.exists_parallel_single_shot_hgp`, `HGPSSF.exists_gallager_parallel_single_shot`):
   combining (2), (3), and `SingleShot.MaxRun.round` yields a parallel single-shot decoder for
   hypergraph-product quantum expander codes (and linear-size Gallager codes) that converges in
   `O(log |σ₀|)` parallel sweeps with no `Mass` or distance hypothesis.

## Main statements

* `SingleShot.proposition14_of_key`: full sum bound over disjoint admissible flips from `Key`.
* `SingleShot.mass_of_key`: discharges `SingleShot.Mass` from `SingleShot.Key` and any colouring.
* `HGPSSF.FGL.proposition14_of_expansion`: FGL Proposition 14 at exact `δ < 1/16`,
  `0 < β < 1 - 16 δ`.
* `HGPSSF.exists_isParColoring_hgp`: FGL Lemma 28 with explicit `χ = (c * r)² + 1` colours.
* `HGPSSF.exists_parallel_single_shot_hgp`: unconditional `O(log |σ₀|)`-sweep parallel
  single-shot decoding for HGP codes under `UniqA40`/`UniqB40`.
* `HGPSSF.exists_gallager_parallel_single_shot`: concrete linear-distance Gallager HGP codes
  with unconditional `O(log |σ₀|)`-sweep parallel single-shot decoding.
-/

open Finset Matrix

namespace SingleShot

section MassFromKey

variable {κ Q ι : Type*} [Fintype κ] [Fintype Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K : ℕ}

/-- Exact decomposition of `|x|` over `𝔽₂` into the overlap with `x + D` and the overlap with `D`:
`|x| = ov(x + D, x) + ov(D, x)`. -/
theorem hammingNorm_eq_ov_add_ov {α : Type*} [Fintype α] (x D : α → F2) :
    hammingNorm x = ov (x + D) x + ov D x := by
  unfold hammingNorm ov
  simp only [card_filter_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases F2.eq_zero_or_eq_one (x k) with h | h <;>
    rcases F2.eq_zero_or_eq_one (D k) with h' | h' <;> simp [h, h', F2.add_self]

/-- Overlap with a vector sum of a list is bounded by the sum of overlaps. -/
theorem ov_mulVec_list_sum_le (s : κ → F2) (L : List (Q → F2)) :
    ov s (HX *ᵥ L.sum) ≤ (L.map fun F => ov s (HX *ᵥ F)).sum := by
  induction L with
  | nil => simp [ov_zero_right]
  | cons F L ih =>
    rw [List.sum_cons, mulVec_add, List.map_cons, List.sum_cons]
    exact (ov_add_le s (HX *ᵥ F) (HX *ᵥ L.sum)).trans (Nat.add_le_add_left ih _)

/-- Decomposing a reduced vector `x` of weight `< W` into pairwise disjoint good flips via `Key`. -/
theorem exists_decomp_of_key {S : Submodule F2 (Q → F2)} {W : ℕ}
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S)
    (hkey : Key HX G S K W) :
    ∀ x : Q → F2, Red S x → hammingNorm x < W →
      ∃ L : List (Q → F2),
        (∀ F ∈ L, SmallSetFlip.Small G F ∧ hammingNorm F ≤ K * hammingNorm (HX *ᵥ F) ∧
          Sub F x) ∧
        L.Pairwise (fun F F' => ∀ q, F q ≠ 0 → F' q = 0) ∧
        L.sum = x ∧
        4 * (L.map fun F => hammingNorm (HX *ᵥ F)).sum ≤ 5 * hammingNorm (HX *ᵥ x) := by
  intro x
  induction hn : hammingNorm x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hred hW
    subst hn
    by_cases hx : HX *ᵥ x = 0
    · have hx0 := hred.eq_zero (hdist x hx hW)
      subst hx0
      exact ⟨[], by simp, List.Pairwise.nil, by simp, by simp⟩
    obtain ⟨F, hFs, hFx, hFK, hFd⟩ := hkey x hred hW hx
    have hw := hFx.hammingNorm_add
    have hF0 : 0 < hammingNorm F := hammingNorm_pos_iff.2 hFs.1
    obtain ⟨L', hL'mem, hL'pw, hL'sum, hL'bd⟩ := ih (hammingNorm (x + F)) (by omega) (x + F) rfl
      (hred.add hFx) (by omega)
    refine ⟨F :: L', ?_, ?_, ?_, ?_⟩
    · intro F' hF'
      rcases List.mem_cons.1 hF' with rfl | hF'
      · exact ⟨hFs, hFK, hFx⟩
      · obtain ⟨h1, h2, h3⟩ := hL'mem F' hF'
        exact ⟨h1, h2, h3.trans hFx.add_sub⟩
    · rw [List.pairwise_cons]
      refine ⟨fun F' hF' q hFq => ?_, hL'pw⟩
      have hsub := (hL'mem F' hF').2.2
      by_contra hF'q
      have hxf : (x + F) q ≠ 0 := hsub q hF'q
      have hxq : x q ≠ 0 := hFx q hFq
      rcases F2.eq_zero_or_eq_one (x q) with hx0 | hx1
      · exact hxq hx0
      · rcases F2.eq_zero_or_eq_one (F q) with hF0' | hF1'
        · exact hFq hF0'
        · simp [hx1, hF1', F2.add_self] at hxf
    · rw [List.sum_cons, hL'sum, add_comm, add_assoc, F2.vec_add_self, add_zero]
    · rw [List.map_cons, List.sum_cons]
      omega

/-- **FGL Proposition 14 (full sum bound over disjoint admissible flips, abstract `Key` form).**
For any error `x` of weight `< W` and syndrome error `D`, there is a list `L` of pairwise disjoint
admissible flips for `s = HX x + D` whose syndrome weights satisfy
`|HX x| ≤ 4 ∑_{F ∈ L} |HX F| + 16 ov(D, HX x)`. -/
theorem proposition14_of_key {S : Submodule F2 (Q → F2)} {W : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S)
    (hkey : Key HX G S K W) (x : Q → F2) (D : κ → F2) (hW : hammingNorm x < W) :
    ∃ L : List (Q → F2),
      (∀ F ∈ L, Adm HX G K (HX *ᵥ x + D) F) ∧
      L.Pairwise (fun F F' => ∀ q, F q ≠ 0 → F' q = 0) ∧
      hammingNorm (HX *ᵥ x) ≤
        4 * (L.map fun F => hammingNorm (HX *ᵥ F)).sum + 16 * ov D (HX *ᵥ x) := by
  classical
  obtain ⟨y, hy, hred, hle⟩ := exists_red S x
  set x' := x + y
  have hσeq : HX *ᵥ x' = HX *ᵥ x := by
    rw [mulVec_add, hS0 y hy, add_zero]
  obtain ⟨L, hLmem, hLpw, hLsum, hLbd⟩ :=
    exists_decomp_of_key hdist hkey x' hred (lt_of_le_of_lt hle hW)
  set s := HX *ᵥ x + D
  let p : (Q → F2) → Bool := fun F => decide (Adm HX G K s F)
  set Lgood := L.filter p
  set Lbad := L.filter (fun F => !p F)
  have hsplit_sum : ∀ (M : List (Q → F2)) (f : (Q → F2) → ℕ),
      (M.map f).sum = ((M.filter p).map f).sum + ((M.filter (fun F => !p F)).map f).sum := by
    intro M f
    induction M with
    | nil => simp
    | cons F M ih =>
      by_cases hp : p F = true
      · simp [hp, ih]; omega
      · have hp' : p F = false := Bool.eq_false_iff.2 hp
        simp [hp', ih]; omega
  have hov_x : hammingNorm (HX *ᵥ x) = ov s (HX *ᵥ x) + ov D (HX *ᵥ x) :=
    hammingNorm_eq_ov_add_ov (HX *ᵥ x) D
  have hov_L : ov s (HX *ᵥ x) ≤ (L.map fun F => ov s (HX *ᵥ F)).sum := by
    rw [← hσeq, ← hLsum]
    exact ov_mulVec_list_sum_le s L
  have hov_good : (Lgood.map fun F => ov s (HX *ᵥ F)).sum ≤
      (Lgood.map fun F => hammingNorm (HX *ᵥ F)).sum := by
    have aux : ∀ M : List (Q → F2),
        (M.map fun F => ov s (HX *ᵥ F)).sum ≤ (M.map fun F => hammingNorm (HX *ᵥ F)).sum := by
      intro M
      induction M with
      | nil => simp
      | cons F M ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (ov_le_hammingNorm_right _ _) ih
    exact aux Lgood
  have hov_bad : 4 * (Lbad.map fun F => ov s (HX *ᵥ F)).sum ≤
      3 * (Lbad.map fun F => hammingNorm (HX *ᵥ F)).sum := by
    have hbad_mem : ∀ F ∈ Lbad, 4 * ov s (HX *ᵥ F) ≤ 3 * hammingNorm (HX *ᵥ F) := by
      intro F hF
      obtain ⟨hFL, hFp⟩ := List.mem_filter.1 hF
      have hna : ¬ Adm HX G K s F := by simpa [p] using hFp
      obtain ⟨hFs, hFK, -⟩ := hLmem F hFL
      have hndrop : ¬ (hammingNorm (HX *ᵥ F) + 2 * hammingNorm (s + HX *ᵥ F) ≤
          2 * hammingNorm s) := fun hd => hna ⟨hFs, hFK, hd⟩
      exact (four_mul_ov_lt hndrop).le
    have aux : ∀ M : List (Q → F2),
        (∀ F ∈ M, 4 * ov s (HX *ᵥ F) ≤ 3 * hammingNorm (HX *ᵥ F)) →
        4 * (M.map fun F => ov s (HX *ᵥ F)).sum ≤
          3 * (M.map fun F => hammingNorm (HX *ᵥ F)).sum := by
      intro M hM
      induction M with
      | nil => simp
      | cons F M ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        exact Nat.add_le_add (hM F List.mem_cons_self)
          (ih fun F' hF' => hM F' (List.mem_cons_of_mem _ hF'))
    exact aux Lbad hbad_mem
  have h1 : (L.map fun F => ov s (HX *ᵥ F)).sum =
      (Lgood.map fun F => ov s (HX *ᵥ F)).sum + (Lbad.map fun F => ov s (HX *ᵥ F)).sum :=
    hsplit_sum L (fun F => ov s (HX *ᵥ F))
  have h2 : (L.map fun F => hammingNorm (HX *ᵥ F)).sum =
      (Lgood.map fun F => hammingNorm (HX *ᵥ F)).sum +
        (Lbad.map fun F => hammingNorm (HX *ᵥ F)).sum :=
    hsplit_sum L (fun F => hammingNorm (HX *ᵥ F))
  rw [hσeq] at hLbd
  refine ⟨Lgood, fun F hF => ?_, hLpw.filter _, ?_⟩
  · have hFp := (List.mem_filter.1 hF).2
    simpa [p] using hFp
  · omega

/-- **Discharging `SingleShot.Mass` from `SingleShot.Key`** (closing the gap documented in
`docs/paper-gaps/fgl18_parallel_rounds.tex`). If every generator has weight at most `w > 0`,
`colour : ι → Fin χ` is any colouring with `χ > 0` colours, and `Key HX G S K W` holds, then
`Mass HX G K colour W (1 / (4 * w * χ)) 16` holds unconditionally. -/
theorem mass_of_key {S : Submodule F2 (Q → F2)} {W w χ : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S)
    (hkey : Key HX G S K W)
    (hw : ∀ i, #(G i) ≤ w) (hw0 : 0 < w)
    (colour : ι → Fin χ) (hχ0 : 0 < χ) :
    Mass HX G K colour W (1 / (4 * (w : ℝ) * (χ : ℝ))) 16 := by
  classical
  intro x D hW
  obtain ⟨L, hLadm, hLpw, hLbd⟩ := proposition14_of_key hS0 hdist hkey x D hW
  -- Assign each flip in `L` to a generator containing its support.
  have hgen : ∀ F : Q → F2, F ∈ L → ∃ i : ι, ∀ q, F q ≠ 0 → q ∈ G i :=
    fun F hF => (hLadm F hF).1.2
  have hidx : ∀ k : Fin L.length, ∃ i : ι, ∀ q, L[k] q ≠ 0 → q ∈ G i :=
    fun k => hgen _ (List.getElem_mem k.isLt)
  choose genIdx hgenIdx using hidx
  set Aall : Finset ι := (Finset.univ : Finset (Fin L.length)).image genIdx
  -- For each generator `i ∈ Aall`, pick a flip in `L` assigned to `i` of maximal syndrome weight.
  have hpick_ex : ∀ i : ι, i ∈ Aall →
      ∃ k : Fin L.length, genIdx k = i ∧
        ∀ k' : Fin L.length, genIdx k' = i →
          hammingNorm (HX *ᵥ L[k']) ≤ hammingNorm (HX *ᵥ L[k]) := by
    intro i hi
    obtain ⟨k₀, -, hk₀⟩ := Finset.mem_image.1 hi
    have hne : ((Finset.univ : Finset (Fin L.length)).filter fun k => genIdx k = i).Nonempty :=
      ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₀⟩⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ (fun k => hammingNorm (HX *ᵥ L[k])) hne
    exact ⟨k, (Finset.mem_filter.1 hk).2, fun k' hk' =>
      hmax k' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'⟩)⟩
  let pick : ι → Q → F2 := fun i =>
    if hi : i ∈ Aall then L[(hpick_ex i hi).choose] else 0
  have hpick_prop : ∀ i ∈ Aall,
      (∀ q, pick i q ≠ 0 → q ∈ G i) ∧ Adm HX G K (HX *ᵥ x + D) (pick i) ∧
      ∀ k : Fin L.length, genIdx k = i →
        hammingNorm (HX *ᵥ L[k]) ≤ hammingNorm (HX *ᵥ pick i) := by
    intro i hi
    have hspec := (hpick_ex i hi).choose_spec
    simp only [pick, hi, dite_true]
    refine ⟨fun q hq => hspec.1 ▸ hgenIdx (hpick_ex i hi).choose q hq,
      hLadm _ (List.getElem_mem _), hspec.2⟩
  -- Bound `∑_{F ∈ L} |HX F|` by `w * ∑_{i ∈ Aall} |HX (pick i)|`.
  have hsum_L : (L.map fun F => hammingNorm (HX *ᵥ F)).sum =
      ∑ k : Fin L.length, hammingNorm (HX *ᵥ L[k]) := by
    rw [← List.sum_ofFn (f := fun k : Fin L.length => hammingNorm (HX *ᵥ L[k]))]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => by simp
  have hbucket : ∀ i ∈ Aall,
      (∑ k ∈ (Finset.univ : Finset (Fin L.length)).filter (fun k => genIdx k = i),
        hammingNorm (HX *ᵥ L[k])) ≤ w * hammingNorm (HX *ᵥ pick i) := by
    intro i hi
    set B := (Finset.univ : Finset (Fin L.length)).filter (fun k => genIdx k = i)
    have hle1 : ∑ k ∈ B, hammingNorm (HX *ᵥ L[k]) ≤ #B * hammingNorm (HX *ᵥ pick i) := by
      calc ∑ k ∈ B, hammingNorm (HX *ᵥ L[k])
          ≤ ∑ _k ∈ B, hammingNorm (HX *ᵥ pick i) :=
            Finset.sum_le_sum fun k hk => (hpick_prop i hi).2.2 k (Finset.mem_filter.1 hk).2
        _ = #B * hammingNorm (HX *ᵥ pick i) := by simp
    -- Bound `#B ≤ #(G i) ≤ w` by picking one nonzero coordinate from each flip in `B`.
    have hBcard : #B ≤ #(G i) := by
      have hcoord : ∀ k : B, ∃ q ∈ G i, L[k.val] q ≠ 0 := by
        intro k
        have hkB : k.val ∈ B := k.property
        have hgi : genIdx k.val = i := (Finset.mem_filter.1 hkB).2
        have hne0 : L[k.val] ≠ 0 := (hLadm _ (List.getElem_mem _)).1.1
        obtain ⟨q, hq⟩ : ∃ q, L[k.val] q ≠ 0 := by
          by_contra h; push Not at h; exact hne0 (funext h)
        exact ⟨q, hgi ▸ hgenIdx k.val q hq, hq⟩
      choose f hfG hfnz using hcoord
      have hinj : Function.Injective f := by
        intro k₁ k₂ hfeq
        by_contra hne
        have hvalne : k₁.val.val ≠ k₂.val.val := fun h => hne (Subtype.ext (Fin.ext h))
        rcases lt_or_gt_of_ne hvalne with hlt | hlt
        · have hd := (List.pairwise_iff_getElem.1 hLpw) k₁.val.val k₂.val.val
            k₁.val.isLt k₂.val.isLt hlt (f k₁) (hfnz k₁)
          rw [hfeq] at hd
          exact hfnz k₂ hd
        · have hd := (List.pairwise_iff_getElem.1 hLpw) k₂.val.val k₁.val.val
            k₂.val.isLt k₁.val.isLt hlt (f k₂) (hfnz k₂)
          rw [← hfeq] at hd
          exact hfnz k₁ hd
      calc #B = Fintype.card B := (Fintype.card_coe B).symm
        _ = #((Finset.univ : Finset B).image f) := by
            rw [Finset.card_image_of_injective _ hinj]; simp
        _ ≤ #(G i) := Finset.card_le_card fun q hq => by
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
            exact hfG k
    exact hle1.trans (Nat.mul_le_mul_right _ (hBcard.trans (hw i)))
  have hsum_all : (L.map fun F => hammingNorm (HX *ᵥ F)).sum ≤
      w * ∑ i ∈ Aall, hammingNorm (HX *ᵥ pick i) := by
    rw [hsum_L, Finset.mul_sum]
    have hpart : ∑ k : Fin L.length, hammingNorm (HX *ᵥ L[k]) =
        ∑ i ∈ Aall, ∑ k ∈ (Finset.univ : Finset (Fin L.length)).filter (fun k => genIdx k = i),
          hammingNorm (HX *ᵥ L[k]) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := genIdx)
        (fun k _ => Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)]
    rw [hpart]
    exact Finset.sum_le_sum hbucket
  -- Pigeonhole over the `χ` colours.
  have hcol_part : ∑ i ∈ Aall, hammingNorm (HX *ᵥ pick i) =
      ∑ a : Fin χ, ∑ i ∈ Aall.filter (fun i => colour i = a), hammingNorm (HX *ᵥ pick i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := colour) (fun _ _ => Finset.mem_univ _)]
  have hne_fin : (Finset.univ : Finset (Fin χ)).Nonempty := ⟨⟨0, hχ0⟩, Finset.mem_univ _⟩
  obtain ⟨a, -, hamax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin χ))
    (fun a => ∑ i ∈ Aall.filter (fun i => colour i = a), hammingNorm (HX *ᵥ pick i)) hne_fin
  have hpig : ∑ i ∈ Aall, hammingNorm (HX *ᵥ pick i) ≤
      χ * ∑ i ∈ Aall.filter (fun i => colour i = a), hammingNorm (HX *ᵥ pick i) := by
    rw [hcol_part]
    calc ∑ b : Fin χ, ∑ i ∈ Aall.filter (fun i => colour i = b), hammingNorm (HX *ᵥ pick i)
        ≤ ∑ _b : Fin χ, ∑ i ∈ Aall.filter (fun i => colour i = a), hammingNorm (HX *ᵥ pick i) :=
          Finset.sum_le_sum fun b _ => hamax b (Finset.mem_univ _)
      _ = χ * ∑ i ∈ Aall.filter (fun i => colour i = a), hammingNorm (HX *ᵥ pick i) := by simp
  refine ⟨a, Aall.filter (fun i => colour i = a), pick, fun i hi => ?_, ?_⟩
  · obtain ⟨hiA, hci⟩ := Finset.mem_filter.1 hi
    exact ⟨hci, (hpick_prop i hiA).1, (hpick_prop i hiA).2.1⟩
  · have hnat : hammingNorm (HX *ᵥ x) ≤
        4 * w * χ * ∑ i ∈ Aall.filter (fun i => colour i = a), hammingNorm (HX *ᵥ pick i) +
          16 * ov D (HX *ᵥ x) := by
      have h1 : (L.map fun F => hammingNorm (HX *ᵥ F)).sum ≤
          w * χ * ∑ i ∈ Aall.filter (fun i => colour i = a), hammingNorm (HX *ᵥ pick i) := by
        calc _ ≤ w * ∑ i ∈ Aall, hammingNorm (HX *ᵥ pick i) := hsum_all
          _ ≤ w * (χ * ∑ i ∈ Aall.filter (fun i => colour i = a), hammingNorm (HX *ᵥ pick i)) :=
              Nat.mul_le_mul_left w hpig
          _ = _ := by ring
      have h2 := Nat.mul_le_mul_left 4 h1
      have h3 : 4 * (w * χ *
          ∑ i ∈ Aall.filter (fun i => colour i = a), hammingNorm (HX *ᵥ pick i)) =
          4 * w * χ * ∑ i ∈ Aall.filter (fun i => colour i = a), hammingNorm (HX *ᵥ pick i) := by
        ring
      omega
    have hreal : (hammingNorm (HX *ᵥ x) : ℝ) ≤
        4 * (w : ℝ) * (χ : ℝ) *
            (∑ i ∈ Aall.filter (fun i => colour i = a), (hammingNorm (HX *ᵥ pick i) : ℝ)) +
          16 * (ov D (HX *ᵥ x) : ℝ) := by
      exact_mod_cast hnat
    have hpos : (0 : ℝ) < 4 * (w : ℝ) * (χ : ℝ) := by positivity
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hpos]
    linarith

end MassFromKey

end SingleShot

namespace HGPSSF

open SingleShot

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-! ## FGL Proposition 14 at exact `δ < 1/16`, `0 < β < 1 - 16 δ` -/

namespace FGL

/-- Decomposing a `‖·‖`-reduced vector `x` of weight `< W` into pairwise disjoint flips in `𝓕`
using FGL Lemma 18 at exact `δ < 1/16`. -/
theorem exists_decomp_of_lemma18 {W cA cB : ℕ} {δ : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcB : 0 < cB) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W) :
    ∀ x : Qb κ ι → F2, NRed H cA cB x → hammingNorm x < W →
      ∃ L : List (Qb κ ι → F2),
        (∀ F ∈ L, (∃ a b P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧ F
            = flipVec a b P Q) ∧
          cA * hammingNorm F ≤ 2 * hammingNorm (hgpHX H H *ᵥ F) ∧ Sub F x) ∧
        L.Pairwise (fun F F' => ∀ q, F q ≠ 0 → F' q = 0) ∧
        L.sum = x ∧
        ((L.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ) ≤
          (hammingNorm (hgpHX H H *ᵥ x) : ℝ) + 4 * δ * (nw cA cB x : ℝ) ∧
        (nw cA cB x : ℝ) ≤ 2 * ((L.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ) := by
  intro x
  induction hn : hammingNorm x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hred hW
    subst hn
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨[], by simp, List.Pairwise.nil, by simp, ?_, ?_⟩
      · have : nw cA cB (0 : Qb κ ι → F2) = 0 := by simp [nw]
        simp [this]
      · have : nw cA cB (0 : Qb κ ι → F2) = 0 := by simp [nw]
        simp [this]
    obtain ⟨F, ⟨a, b, P, Q, hP, hQ, hne, rfl⟩, hsub, hi, hii⟩ :=
      lemma18 hdegA hdegB hcA hcB hδ0 hA hB x hx0 hW hred
    set F := flipVec a b P Q
    have hw := hsub.hammingNorm_add
    have hnw := sub_nw_add (cA := cA) (cB := cB) hsub
    have hF0 : 0 < hammingNorm F := by rw [hammingNorm_flipVec]; exact hne
    obtain ⟨L', hL'mem, hL'pw, hL'sum, hL'1, hL'2⟩ := ih (hammingNorm (x + F)) (by omega)
      (x + F) rfl (hred.of_sub hsub.add_sub) (by omega)
    have hFflip : ∃ a b P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧ F
        = flipVec a b P Q :=
      ⟨a, b, P, Q, hP, hQ, hne, rfl⟩
    have hF𝓕 : cA * hammingNorm F ≤ 2 * hammingNorm (hgpHX H H *ᵥ F) :=
      (mul_hammingNorm_le_nw hcAB F).trans hi
    have hσ : hgpHX H H *ᵥ x + hgpHX H H *ᵥ F = hgpHX H H *ᵥ (x + F) := (mulVec_add _ _ _).symm
    rw [hσ] at hii
    refine ⟨F :: L', ?_, ?_, ?_, ?_, ?_⟩
    · intro F' hF'
      rcases List.mem_cons.1 hF' with rfl | hF'
      · exact ⟨hFflip, hF𝓕, hsub⟩
      · obtain ⟨h1, h2, h3⟩ := hL'mem F' hF'
        exact ⟨h1, h2, h3.trans hsub.add_sub⟩
    · rw [List.pairwise_cons]
      refine ⟨fun F' hF' q hFq => ?_, hL'pw⟩
      have hsub' := (hL'mem F' hF').2.2
      by_contra hF'q
      have hxf : (x + F) q ≠ 0 := hsub' q hF'q
      have hxq : x q ≠ 0 := hsub q hFq
      rcases F2.eq_zero_or_eq_one (x q) with hx0' | hx1'
      · exact hxq hx0'
      · rcases F2.eq_zero_or_eq_one (F q) with hF0' | hF1'
        · exact hFq hF0'
        · simp [hx1', hF1', F2.add_self] at hxf
    · rw [List.sum_cons, hL'sum, add_comm, add_assoc, F2.vec_add_self, add_zero]
    · simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hnwR : (nw cA cB x : ℝ) = (nw cA cB (x + F) : ℝ) + (nw cA cB F : ℝ) := by
        exact_mod_cast hnw.symm
      rw [hnwR]
      linarith
    · simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hnwR : (nw cA cB x : ℝ) = (nw cA cB (x + F) : ℝ) + (nw cA cB F : ℝ) := by
        exact_mod_cast hnw.symm
      have hiR : (nw cA cB F : ℝ) ≤ 2 * (hammingNorm (hgpHX H H *ᵥ F) : ℝ) := by exact_mod_cast hi
      linarith

/-- **FGL Proposition 14 (full sum over valid flips) at exact `δ < 1/16`, `0 < β < 1 - 16 δ`**
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Proposition 14). For every `‖·‖`-reduced error `x`
with `|x| < W` and every syndrome error `D`, there is a list `L` of pairwise disjoint flips valid
for `σ = σ_X(x) + D` (under Algorithm 2 with `𝓕` and `β`) whose syndrome weights satisfy
`(1 - 16 δ - β) |σ_X(x)| - 2 (1 - 8 δ) |D ∩ σ_X(x)| ≤ (1 - 8 δ)(1 - β) ∑_{F ∈ L} |σ_X(F)|`. -/
theorem proposition14_of_expansion {W cA cB : ℕ} {δ β : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a)
    = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ)
    (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W)
    {x : Qb κ ι → F2} (hred : NRed H cA cB x) (hW : hammingNorm x < W) (D : κ × ι → F2) :
    ∃ L : List (Qb κ ι → F2),
      (∀ F ∈ L, Valid H cA β (hgpHX H H *ᵥ x + D) F) ∧
      L.Pairwise (fun F F' => ∀ q, F q ≠ 0 → F' q = 0) ∧
      (1 - 16 * δ - β) * (hammingNorm (hgpHX H H *ᵥ x) : ℝ) -
          2 * (1 - 8 * δ) * (ov D (hgpHX H H *ᵥ x) : ℝ) ≤
        (1 - 8 * δ) * (1 - β) * ((L.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ) := by
  classical
  have hcB : 0 < cB := lt_of_lt_of_le hcA hcAB
  obtain ⟨L, hLmem, hLpw, hLsum, hL1, hL2⟩ :=
    exists_decomp_of_lemma18 hdegA hdegB hcA hcB hcAB hδ0 hA hB x hred hW
  set s := hgpHX H H *ᵥ x + D
  let p : (Qb κ ι → F2) → Bool := fun F => decide (Valid H cA β s F)
  set Lgood := L.filter p
  set Lbad := L.filter (fun F => !p F)
  have hsplit_sum : ∀ (M : List (Qb κ ι → F2)) (f : (Qb κ ι → F2) → ℕ),
      (M.map f).sum = ((M.filter p).map f).sum + ((M.filter (fun F => !p F)).map f).sum := by
    intro M f
    induction M with
    | nil => simp
    | cons F M ih =>
      by_cases hp : p F = true
      · simp [hp, ih]; omega
      · have hp' : p F = false := Bool.eq_false_iff.2 hp
        simp [hp', ih]; omega
  have hov_x : (hammingNorm (hgpHX H H *ᵥ x) : ℝ) =
      (ov s (hgpHX H H *ᵥ x) : ℝ) + (ov D (hgpHX H H *ᵥ x) : ℝ) := by
    exact_mod_cast hammingNorm_eq_ov_add_ov (hgpHX H H *ᵥ x) D
  have hov_L : (ov s (hgpHX H H *ᵥ x) : ℝ) ≤
      ((L.map fun F => ov s (hgpHX H H *ᵥ F)).sum : ℝ) := by
    rw [← hLsum]
    exact_mod_cast ov_mulVec_list_sum_le (HX := hgpHX H H) s L
  have hov_good : ((Lgood.map fun F => ov s (hgpHX H H *ᵥ F)).sum : ℝ) ≤
      ((Lgood.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ) := by
    have aux : ∀ M : List (Qb κ ι → F2),
        (M.map fun F => ov s (hgpHX H H *ᵥ F)).sum ≤
          (M.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum := by
      intro M
      induction M with
      | nil => simp
      | cons F M ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (ov_le_hammingNorm_right _ _) ih
    exact_mod_cast aux Lgood
  have hov_bad : 2 * ((Lbad.map fun F => ov s (hgpHX H H *ᵥ F)).sum : ℝ) ≤
      (1 + β) * ((Lbad.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ) := by
    have hbad_mem : ∀ F ∈ Lbad,
        2 * (ov s (hgpHX H H *ᵥ F) : ℝ) ≤ (1 + β) * (hammingNorm (hgpHX H H *ᵥ F) : ℝ) := by
      intro F hF
      obtain ⟨hFL, hFp⟩ := List.mem_filter.1 hF
      have hnv : ¬ Valid H cA β s F := by simpa [p] using hFp
      obtain ⟨⟨a, b, P, Q, hP, hQ, hne, rfl⟩, hF𝓕, -⟩ := hLmem F hFL
      rw [hammingNorm_flipVec] at hF𝓕
      have hndrop : ¬ (β * (hammingNorm (hgpHX H H *ᵥ flipVec a b P Q) : ℝ) +
          (hammingNorm (s + hgpHX H H *ᵥ flipVec a b P Q) : ℝ) ≤ (hammingNorm s : ℝ)) :=
        fun hd => hnv ⟨a, b, P, Q, hP, hQ, hne, rfl, hF𝓕, by linarith⟩
      have hadd : (hammingNorm (s + hgpHX H H *ᵥ flipVec a b P Q) : ℝ) +
            2 * (ov s (hgpHX H H *ᵥ flipVec a b P Q) : ℝ) =
          (hammingNorm s : ℝ) + (hammingNorm (hgpHX H H *ᵥ flipVec a b P Q) : ℝ) := by
        exact_mod_cast hammingNorm_add_add_two_mul_ov s (hgpHX H H *ᵥ flipVec a b P Q)
      linarith
    have aux : ∀ M : List (Qb κ ι → F2),
        (∀ F ∈ M, 2 * (ov s (hgpHX H H *ᵥ F) : ℝ) ≤
          (1 + β) * (hammingNorm (hgpHX H H *ᵥ F) : ℝ)) →
        2 * ((M.map fun F => ov s (hgpHX H H *ᵥ F)).sum : ℝ) ≤
          (1 + β) * ((M.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ) := by
      intro M hM
      induction M with
      | nil => simp
      | cons F M ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have h1 := hM F List.mem_cons_self
        have h2 := ih fun F' hF' => hM F' (List.mem_cons_of_mem _ hF')
        linarith
    exact aux Lbad hbad_mem
  have h1 : ((L.map fun F => ov s (hgpHX H H *ᵥ F)).sum : ℝ) =
      ((Lgood.map fun F => ov s (hgpHX H H *ᵥ F)).sum : ℝ) +
      ((Lbad.map fun F => ov s (hgpHX H H *ᵥ F)).sum : ℝ) := by
    exact_mod_cast hsplit_sum L (fun F => ov s (hgpHX H H *ᵥ F))
  have h2 : ((L.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ) =
      ((Lgood.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ) +
      ((Lbad.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ) := by
    exact_mod_cast hsplit_sum L (fun F => hammingNorm (hgpHX H H *ᵥ F))
  refine ⟨Lgood, fun F hF => by simpa [p] using (List.mem_filter.1 hF).2, hLpw.filter _, ?_⟩
  set T := ((L.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ)
  set Tg := ((Lgood.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ)
  set Tb := ((Lbad.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ)
  set Sx := (hammingNorm (hgpHX H H *ᵥ x) : ℝ)
  set OD := (ov D (hgpHX H H *ᵥ x) : ℝ)
  have hTle : (1 - 8 * δ) * T ≤ Sx := by nlinarith
  have hcomb_eq : (1 - β) * Tg + (1 + β) * T = 2 * Tg + (1 + β) * Tb := by rw [h2]; ring
  have hov_comb : 2 * (Sx - OD) ≤ (1 - β) * Tg + (1 + β) * T := by linarith
  have hmul := mul_le_mul_of_nonneg_left hov_comb (by linarith : (0 : ℝ) ≤ 1 - 8 * δ)
  have hmul2 := mul_le_mul_of_nonneg_left hTle (by linarith : (0 : ℝ) ≤ 1 + β)
  nlinarith

end FGL

/-! ## FGL Lemma 28: explicit chromatic bound for HGP generators -/

/-- The syndrome neighbourhood `Γ_X(Γ_Z(a, b)) = FlipDecoder.nbr H a ×ˢ rn H b` of the `Z`-generator
`(a, b)`. -/
def hgpSyndromeNbhd (H : Matrix κ ι F2) (g : ι × κ) : Finset (κ × ι) :=
  FlipDecoder.nbr H g.1 ×ˢ rn H g.2

/-- Every flip supported in `gen H g` has its syndrome inside `hgpSyndromeNbhd H g`. -/
theorem mulVec_mem_hgpSyndromeNbhd (g : ι × κ) (F : Qb κ ι → F2)
    (hF : ∀ q, F q ≠ 0 → q ∈ gen H g) (k : κ × ι) (hk : (hgpHX H H *ᵥ F) k ≠ 0) :
    k ∈ hgpSyndromeNbhd H g := by
  obtain ⟨a, b⟩ := g
  obtain ⟨i, j⟩ := k
  rw [hgpHX_mulVec_apply] at hk
  have hne : (∑ j₁, H i j₁ * F (Sum.inl (j₁, j))) ≠ 0 ∨
      (∑ i₂, H i₂ j * F (Sum.inr (i, i₂))) ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (by simp [h.1, h.2])
  simp only [hgpSyndromeNbhd, mem_product, FlipDecoder.nbr, rn, mem_filter, mem_univ, true_and]
  rcases hne with h1 | h2
  · obtain ⟨j₁, -, hj₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hH : H i j₁ ≠ 0 := left_ne_zero_of_mul hj₁
    have hFq : F (Sum.inl (j₁, j)) ≠ 0 := right_ne_zero_of_mul hj₁
    have hmem := hF _ hFq
    simp only [gen, mem_filter, mem_univ, true_and, hgpHZ_apply_inl] at hmem
    split_ifs at hmem with ha
    · subst ha
      exact ⟨hH, hmem⟩
    · exact absurd rfl hmem
  · obtain ⟨i₂, -, hi₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hH : H i₂ j ≠ 0 := left_ne_zero_of_mul hi₂
    have hFq : F (Sum.inr (i, i₂)) ≠ 0 := right_ne_zero_of_mul hi₂
    have hmem := hF _ hFq
    simp only [gen, mem_filter, mem_univ, true_and, hgpHZ_apply_inr] at hmem
    split_ifs at hmem with hb
    · subst hb
      exact ⟨hmem, hH⟩
    · exact absurd rfl hmem

/-- Cardinality of a `Z`-generator of `hgp H H`:
`#(gen H (a, b)) ≤ #(FlipDecoder.nbr H a) + #(rn H b)`. -/
theorem card_gen_le_add (H : Matrix κ ι F2) (g : ι × κ) :
    #(gen H g) ≤ #(FlipDecoder.nbr H g.1) + #(rn H g.2) := by
  obtain ⟨a, b⟩ := g
  have hsub : gen H (a, b) ⊆
      ((rn H b).image fun j => Sum.inl (a, j)) ∪ ((FlipDecoder.nbr H a).image fun i => Sum.inr (i,
          b)) := by
    intro q hq
    simp only [gen, mem_filter, mem_univ, true_and] at hq
    simp only [mem_union, mem_image, rn, FlipDecoder.nbr, mem_filter, mem_univ, true_and]
    rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
    · simp only [hgpHZ_apply_inl] at hq
      split_ifs at hq with ha
      · subst ha; exact Or.inl ⟨j₂, hq, rfl⟩
      · exact absurd rfl hq
    · simp only [hgpHZ_apply_inr] at hq
      split_ifs at hq with hb
      · subst hb; exact Or.inr ⟨i₁, hq, rfl⟩
      · exact absurd rfl hq
  calc #(gen H (a, b))
      ≤ #(((rn H b).image fun j => Sum.inl (a, j)) ∪ ((FlipDecoder.nbr H a).image fun i => Sum.inr
          (i, b))) :=
        card_le_card hsub
    _ ≤ #((rn H b).image fun j => Sum.inl (a, j)) + #((FlipDecoder.nbr H a).image fun i => Sum.inr
        (i, b)) :=
        card_union_le _ _
    _ ≤ #(rn H b) + #(FlipDecoder.nbr H a) := Nat.add_le_add card_image_le card_image_le
    _ = #(FlipDecoder.nbr H a) + #(rn H b) := add_comm _ _

/-- **FGL Lemma 28 (explicit chromatic bound for HGP generators).** If every column of `H` has
weight at most `c` and every row has weight at most `r`, then the `Z`-generators of `hgp H H`
admit a parallel colouring with `(c * r)² + 1` colours whose syndrome neighbourhoods have size at
most `c * r`. -/
theorem exists_isParColoring_hgp {c r : ℕ} (hcn : ∀ a, #(FlipDecoder.nbr H a) ≤ c) (hrn : ∀ b,
    #(rn H b) ≤ r) :
    ∃ colour : (ι × κ) → Fin ((c * r) ^ 2 + 1),
      IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H) ∧
      (∀ g, #(hgpSyndromeNbhd H g) ≤ c * r) ∧
      (∀ g, #(gen H g) ≤ c + r) := by
  have hdeg : ∀ g ∈ (Finset.univ : Finset (ι × κ)),
      ((Finset.univ : Finset (ι × κ)).filter fun g' =>
        g' ≠ g ∧ (hgpSyndromeNbhd H g ∩ hgpSyndromeNbhd H g').Nonempty).card ≤ (c * r) ^ 2 := by
    intro ⟨a, b⟩ _
    set Aset : Finset ι := (FlipDecoder.nbr H a).biUnion (rn H)
    set Bset : Finset κ := (rn H b).biUnion (FlipDecoder.nbr H)
    have hsub : ((Finset.univ : Finset (ι × κ)).filter fun g' =>
        g' ≠ (a, b) ∧ (hgpSyndromeNbhd H (a, b) ∩ hgpSyndromeNbhd H g').Nonempty) ⊆
        Aset ×ˢ Bset := by
      rintro ⟨a', b'⟩ hmem
      simp only [mem_filter, mem_univ, true_and] at hmem
      obtain ⟨-, ⟨i, j⟩, hij⟩ := hmem
      simp only [mem_inter, hgpSyndromeNbhd, mem_product, FlipDecoder.nbr, rn, mem_filter, mem_univ,
        true_and] at hij
      refine mem_product.2 ⟨mem_biUnion.2 ⟨i, ?_, ?_⟩, mem_biUnion.2 ⟨j, ?_, ?_⟩⟩
      · simpa [FlipDecoder.nbr] using hij.1.1
      · simpa [rn] using hij.2.1
      · simpa [rn] using hij.1.2
      · simpa [FlipDecoder.nbr] using hij.2.2
    have hA : #Aset ≤ c * r := by
      calc #Aset ≤ ∑ i ∈ FlipDecoder.nbr H a, #(rn H i) := card_biUnion_le
        _ ≤ ∑ _i ∈ FlipDecoder.nbr H a, r := Finset.sum_le_sum fun i _ => hrn i
        _ = #(FlipDecoder.nbr H a) * r := by simp
        _ ≤ c * r := Nat.mul_le_mul_right r (hcn a)
    have hB : #Bset ≤ r * c := by
      calc #Bset ≤ ∑ j ∈ rn H b, #(FlipDecoder.nbr H j) := card_biUnion_le
        _ ≤ ∑ _j ∈ rn H b, c := Finset.sum_le_sum fun j _ => hcn j
        _ = #(rn H b) * c := by simp
        _ ≤ r * c := Nat.mul_le_mul_right c (hrn b)
    calc _ ≤ #(Aset ×ˢ Bset) := card_le_card hsub
      _ = #Aset * #Bset := card_product _ _
      _ ≤ (c * r) * (r * c) := Nat.mul_le_mul hA hB
      _ = (c * r) ^ 2 := by ring
  obtain ⟨colour, hcol⟩ :=
    (Finset.univ : Finset (ι × κ)).exists_disjoint_coloring_of_card_filter_le
      (hgpSyndromeNbhd H) hdeg
  refine ⟨colour, ⟨fun g F hF k hk => mulVec_mem_hgpSyndromeNbhd g F hF k hk,
    fun g₁ g₂ hne hc => hcol g₁ (mem_univ _) g₂ (mem_univ _) hne hc⟩,
    fun g => ?_, fun g => (card_gen_le_add H g).trans (Nat.add_le_add (hcn g.1) (hrn g.2))⟩
  rw [hgpSyndromeNbhd, card_product]
  exact Nat.mul_le_mul (hcn g.1) (hrn g.2)

/-! ## Unconditional logarithmic-sweep parallel single-shot decoding for HGP codes -/

/-- **Unconditional parallel single-shot decoding of HGP quantum expander codes** (closing the
scope restriction of `SingleShotRounds.lean` for `UniqA40`/`UniqB40` expanders: no `Mass`
hypothesis and no distance hypothesis). Given `39/40`-unique-neighbour expansion below `W` and
degree bounds `0 < c`, `0 < r`, there exist an explicit `χ = (c * r)² + 1`-colouring `colour` and
geometric contraction factor `0 < η < 1` such that for every `e, D` with
`|e| + 10 |HX e + D| < W` and every `n > log_{1/η} |HX e + D|`, a maximal parallel run of `n`
sweeps through all colours exists and every such run leaves syndrome weight `≤ 18 |D|` and
residual within `475/4 · |D|` of a `Z`-stabilizer. -/
theorem exists_parallel_single_shot_hgp {W c r : ℕ} (hc0 : 0 < c) (hr0 : 0 < r)
    (hcn : ∀ a, #(FlipDecoder.nbr H a) ≤ c) (hrn : ∀ b, #(rn H b) ≤ r)
    (hA : UniqA40 H W) (hB : UniqB40 H W) :
    ∃ (colour : (ι × κ) → Fin ((c * r) ^ 2 + 1)) (η : ℝ),
      IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H) ∧
      0 < η ∧ η < 1 ∧
      ∀ (e : Qb κ ι → F2) (D : κ × ι → F2),
        hammingNorm e + 5 * (2 * hammingNorm (hgpHX H H *ᵥ e + D)) < W →
        ∀ n : ℕ, Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ e + D)) < n →
          (∃ Ls, MaxRun (hgpHX H H) (gen H) 5 colour (hgpHX H H *ᵥ e + D)
              (List.replicate n (Finset.univ : Finset (Fin ((c * r) ^ 2 + 1))).toList).flatten Ls) ∧
          ∀ Ls, MaxRun (hgpHX H H) (gen H) 5 colour (hgpHX H H *ᵥ e + D)
              (List.replicate n (Finset.univ : Finset (Fin ((c * r) ^ 2 + 1))).toList).flatten Ls →
            (hammingNorm (hgpHX H H *ᵥ e + D + hgpHX H H *ᵥ Ls.flatten.sum) : ℝ) ≤
                18 * hammingNorm D ∧
              ∃ y ∈ stab H, 4 * (hammingNorm (e + Ls.flatten.sum + y) : ℝ) ≤
                475 * hammingNorm D := by
  obtain ⟨colour, hcol, hNcard, hgencard⟩ := exists_isParColoring_hgp hcn hrn
  have hdist := zDistGE_of_uniq hA.exists_uniq hB.exists_uniq
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  have hkey := key40 hA hB
  let χ : ℕ := (c * r) ^ 2 + 1
  let w : ℕ := c + r
  let b : ℕ := c * r
  have hw0 : 0 < w := by omega
  have hb0 : 0 < b := Nat.mul_pos hc0 hr0
  have hχ0 : 0 < χ := Nat.succ_pos _
  have hmass : Mass (hgpHX H H) (gen H) 5 colour W (1 / (4 * (w : ℝ) * (χ : ℝ))) 16 :=
    mass_of_key (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist hkey hgencard hw0 colour hχ0
  set m : ℝ := 1 / (4 * (w : ℝ) * (χ : ℝ))
  set η : ℝ := 1 - m * ((18 : ℝ) - 1 - 16) / (2 * (b : ℝ) * 18)
  have hm_pos : 0 < m := by positivity
  have hdenom : (2 : ℝ) ≤ 4 * (w : ℝ) * (χ : ℝ) * (2 * (b : ℝ) * 18) := by
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw0
    have hχ1 : (1 : ℝ) ≤ χ := by exact_mod_cast hχ0
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
    have hwχ : (1 : ℝ) ≤ (w : ℝ) * (χ : ℝ) := one_le_mul_of_one_le_of_one_le hw1 hχ1
    nlinarith
  have hη_eq : η = 1 - 1 / (4 * (w : ℝ) * (χ : ℝ) * (2 * (b : ℝ) * 18)) := by
    simp only [η, m]
    field_simp
    ring
  have hη0 : 0 < η := by
    rw [hη_eq]
    have hlt : 1 / (4 * (w : ℝ) * (χ : ℝ) * (2 * (b : ℝ) * 18)) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hη1 : η < 1 := by
    rw [hη_eq]
    have hpos : 0 < 1 / (4 * (w : ℝ) * (χ : ℝ) * (2 * (b : ℝ) * 18)) :=
      div_pos one_pos (by linarith)
    linarith
  refine ⟨colour, η, hcol, hη0, hη1, fun e D hsmall n hn => ?_⟩
  refine ⟨exists_maxRun hcol _ _, fun Ls hLs => ?_⟩
  have hcyc : ∀ a : Fin χ, a ∈ (Finset.univ : Finset (Fin χ)).toList := fun a =>
    Finset.mem_toList.2 (Finset.mem_univ a)
  have hres := hLs.round hcol hNcard hb0 (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist hkey
    hmass hm_pos.le (by norm_num) (by norm_num) le_rfl hη0 hη1 hcyc hsmall hn
  refine ⟨hres.1, ?_⟩
  obtain ⟨y, hy, hybd⟩ := hres.2
  refine ⟨y, hy, ?_⟩
  calc 4 * (hammingNorm (e + Ls.flatten.sum + y) : ℝ)
      ≤ 5 * (5 : ℕ) * (18 + 1) * (hammingNorm D : ℝ) := hybd
    _ = 475 * (hammingNorm D : ℝ) := by norm_num

/-- **Linear-distance Gallager HGP codes with unconditional `O(log |σ₀|)`-sweep parallel
single-shot decoding.** For `121 ≤ c ≤ r` and `4 · 36^r · r² · A ≤ n = b r`, some Gallager code
`H` gives a quantum expander code `hgp H H` with at least `(n - c b)²` logical qubits, both
distances `> A`, and an explicit `((c * r)² + 1)`-coloured parallel single-shot decoder
converging in `O(log |σ₀|)` sweeps. -/
theorem exists_gallager_parallel_single_shot {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ (H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2)
      (colour : ((Fin b × Fin r) × (Fin c × Fin b)) → Fin ((c * r) ^ 2 + 1)) (η : ℝ),
      (∀ q, #(FlipDecoder.nbr H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H) ∧
      0 < η ∧ η < 1 ∧
      ∀ (e : Qb (Fin c × Fin b) (Fin b × Fin r) → F2)
        (D : (Fin c × Fin b) × (Fin b × Fin r) → F2),
        hammingNorm e + 5 * (2 * hammingNorm (hgpHX H H *ᵥ e + D)) ≤ A →
        ∀ n : ℕ, Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ e + D)) < n →
          (∃ Ls, MaxRun (hgpHX H H) (gen H) 5 colour (hgpHX H H *ᵥ e + D)
              (List.replicate n (Finset.univ : Finset (Fin ((c * r) ^ 2 + 1))).toList).flatten Ls) ∧
          ∀ Ls, MaxRun (hgpHX H H) (gen H) 5 colour (hgpHX H H *ᵥ e + D)
              (List.replicate n (Finset.univ : Finset (Fin ((c * r) ^ 2 + 1))).toList).flatten Ls →
            (hammingNorm (hgpHX H H *ᵥ e + D + hgpHX H H *ᵥ Ls.flatten.sum) : ℝ) ≤
                18 * hammingNorm D ∧
              ∃ y ∈ stab H, 4 * (hammingNorm (e + Ls.flatten.sum + y) : ℝ) ≤
                475 * hammingNorm D := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdistZ, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  obtain ⟨colour, η, hcol, hη0, hη1, hpar⟩ :=
    exists_parallel_single_shot_hgp (by omega) (by omega)
      (fun a => (hcn a).le) (fun i => (hrn i).le) hUA40 hUB40
  exact ⟨H, colour, η, hcn, hrn, hrate, hdistX, hdistZ, hcol, hη0, hη1,
    fun e D hle n hn => hpar e D (Nat.lt_succ_of_le hle) n hn⟩

end HGPSSF

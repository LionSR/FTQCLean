/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded

/-!
# The small-set-flip decoder

Let `HX` be a binary check matrix on the qubits `Q`, and let `G i ⊆ Q` be a family of sets, the
supports of the generators of the other type. A **small flip** is a nonzero vector `f`
supported in one `G i`. The **small-set-flip decoder** of Leverrier, Tillich and Zémor keeps a
syndrome `σ` and a correction `C`. While some small flip lowers the syndrome weight, it applies
the one with the largest ratio `(|σ| - |σ + HX f|) / |f|` (`SmallSetFlip.Step`).

`decodes`: **suppose every vector `x` of weight less than `W` with a nonzero syndrome admits a
small flip `f` with `|f| ≤ β (|HX x| - |HX (x + f)|)`, the syndrome weight is at most `D` times
the error weight, and every vector of weight less than `W` with zero syndrome lies in `S` (for
example, the stabilizers). Then for every error `e` with `(1 + β D) |e| < W`, the decoder stops,
and when it stops the correction `C` satisfies `e + C ∈ S`.**

The proof follows LTZ, Lemma 10. The ratio rule makes every flip satisfy `|f| ≤ β Δ`, where `Δ`
is the drop of the syndrome weight, so the total correction weight is at most `β |HX e|` and
the residual error `e + C` stays below weight `(1 + β D) |e| < W`. When the decoder stops, the
residual has zero syndrome, since otherwise the hypothesis supplies a flip.

This file contains the decoder and the reduction. The geometric input, the existence of good
small flips for hypergraph-product codes of expanders, is the subject of LTZ, Lemmas 7 and 8.

Source: A. Leverrier, J.-P. Tillich and G. Zémor, *Quantum expander codes*, FOCS 2015,
arXiv:1504.00822, Section 3 and Lemma 10.
-/

open Finset Matrix Relation

namespace SmallSetFlip

variable {κ Q ι : Type*} [Fintype κ] [Fintype Q]

/-- A small flip: a nonzero vector supported in one of the sets `G i`. -/
def Small (G : ι → Finset Q) (f : Q → F2) : Prop :=
  f ≠ 0 ∧ ∃ i, ∀ q, f q ≠ 0 → q ∈ G i

/-- The drop of the syndrome weight when the flip `f` is applied to the syndrome `σ`. -/
def drop (HX : Matrix κ Q F2) (σ : κ → F2) (f : Q → F2) : ℕ :=
  hammingNorm σ - hammingNorm (σ + HX *ᵥ f)

/-- **One round of the small-set-flip decoder**: apply a small flip that lowers the syndrome
weight and has the largest ratio of drop to weight. -/
inductive Step (HX : Matrix κ Q F2) (G : ι → Finset Q) :
    (κ → F2) × (Q → F2) → (κ → F2) × (Q → F2) → Prop
  | flip (σ : κ → F2) (C f : Q → F2) (hf : Small G f)
      (hlt : hammingNorm (σ + HX *ᵥ f) < hammingNorm σ)
      (hmax : ∀ f', Small G f' → hammingNorm (σ + HX *ᵥ f') < hammingNorm σ →
        drop HX σ f' * hammingNorm f ≤ drop HX σ f * hammingNorm f') :
      Step HX G (σ, C) (σ + HX *ᵥ f, C + f)

/-- The decoder has stopped: no small flip lowers the syndrome weight. -/
def Terminal (HX : Matrix κ Q F2) (G : ι → Finset Q) (s : (κ → F2) × (Q → F2)) : Prop :=
  ∀ f, Small G f → hammingNorm s.1 ≤ hammingNorm (s.1 + HX *ᵥ f)

variable {HX : Matrix κ Q F2} {G : ι → Finset Q}

theorem hammingNorm_step_lt {s t : (κ → F2) × (Q → F2)} (h : Step HX G s t) :
    hammingNorm t.1 < hammingNorm s.1 := by
  cases h with
  | flip σ C f hf hlt hmax => exact hlt

/-- **The decoder stops**: from every state a stopped state is reachable. -/
theorem exists_terminal [Finite ι] (HX : Matrix κ Q F2) (G : ι → Finset Q)
    (s : (κ → F2) × (Q → F2)) : ∃ t, ReflTransGen (Step HX G) s t ∧ Terminal HX G t := by
  classical
  have := Fintype.ofFinite ι
  induction hn : hammingNorm s.1 using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : Terminal HX G s
    · exact ⟨s, ReflTransGen.refl, hs⟩
    · simp only [Terminal, not_forall, not_le] at hs
      -- the candidate flips, and one of maximal ratio
      set cand := univ.filter fun f : Q → F2 =>
        Small G f ∧ hammingNorm (s.1 + HX *ᵥ f) < hammingNorm s.1
      obtain ⟨f₀, hf₀, hlt₀⟩ := hs
      have hne : cand.Nonempty := ⟨f₀, mem_filter.2 ⟨mem_univ _, hf₀, hlt₀⟩⟩
      -- maximize the ratio `drop / weight` as a rational number
      obtain ⟨f, hfc, hfmax⟩ := cand.exists_max_image
        (fun f => (drop HX s.1 f : ℚ) / hammingNorm f) hne
      obtain ⟨hf, hlt⟩ := (mem_filter.1 hfc).2
      have hpos : ∀ g, Small G g → (0 : ℚ) < hammingNorm g := fun g hg => by
        exact_mod_cast hammingNorm_pos_iff.2 hg.1
      have hmax : ∀ f', Small G f' → hammingNorm (s.1 + HX *ᵥ f') < hammingNorm s.1 →
          drop HX s.1 f' * hammingNorm f ≤ drop HX s.1 f * hammingNorm f' := by
        intro f' hf' hlt'
        have h := hfmax f' (mem_filter.2 ⟨mem_univ _, hf', hlt'⟩)
        rw [div_le_div_iff₀ (hpos f' hf') (hpos f hf)] at h
        exact_mod_cast h
      have hst : Step HX G s (s.1 + HX *ᵥ f, s.2 + f) := Step.flip s.1 s.2 f hf hlt hmax
      obtain ⟨u, hu, hterm⟩ := ih _ (hn ▸ hammingNorm_step_lt hst) _ rfl
      exact ⟨u, ReflTransGen.head hst hu, hterm⟩

/-! ### Correctness -/

/-- The state of a run from the syndrome of `e`: the syndrome is that of the residual `e + C`,
and the correction weighs at most `β` times the drop of the syndrome weight so far. -/
def Inv (HX : Matrix κ Q F2) (β : ℕ) (e : Q → F2) (s : (κ → F2) × (Q → F2)) : Prop :=
  s.1 = HX *ᵥ (e + s.2) ∧ hammingNorm s.1 ≤ hammingNorm (HX *ᵥ e) ∧
    hammingNorm s.2 + β * hammingNorm s.1 ≤ β * hammingNorm (HX *ᵥ e)

/-- The hypotheses of the decoding theorem: good small flips exist below weight `W`, the
syndrome weight is at most `D` times the weight, and the error is small. -/
structure Hyp (HX : Matrix κ Q F2) (G : ι → Finset Q) (β D W : ℕ) (e : Q → F2) : Prop where
  key : ∀ x : Q → F2, HX *ᵥ x ≠ 0 → hammingNorm x < W → ∃ f, Small G f ∧
    hammingNorm (HX *ᵥ x + HX *ᵥ f) < hammingNorm (HX *ᵥ x) ∧
    hammingNorm f ≤ β * drop HX (HX *ᵥ x) f
  col : ∀ x : Q → F2, hammingNorm (HX *ᵥ x) ≤ D * hammingNorm x
  small : (1 + β * D) * hammingNorm e < W

theorem residual_lt {β D W : ℕ} {e : Q → F2} (h : Hyp HX G β D W e)
    {s : (κ → F2) × (Q → F2)} (hs : Inv HX β e s) : hammingNorm (e + s.2) < W := by
  obtain ⟨-, -, hC⟩ := hs
  have h1 := hammingNorm_add_le e s.2
  have h2 := h.col e
  have h3 := h.small
  have h4 : β * hammingNorm (HX *ᵥ e) ≤ β * (D * hammingNorm e) := Nat.mul_le_mul_left β h2
  have h5 : (1 + β * D) * hammingNorm e = hammingNorm e + β * (D * hammingNorm e) := by ring
  omega

theorem inv_step {β D W : ℕ} {e : Q → F2} (h : Hyp HX G β D W e)
    {s t : (κ → F2) × (Q → F2)} (hst : Step HX G s t) (hs : Inv HX β e s) : Inv HX β e t := by
  have hres := residual_lt h hs
  cases hst with
  | flip σ C f hf hlt hmax =>
    obtain ⟨hσ, hσle, hC⟩ := hs
    dsimp only at hσ hσle hC hres
    refine ⟨?_, hlt.le.trans hσle, ?_⟩
    · change σ + HX *ᵥ f = HX *ᵥ (e + (C + f))
      rw [hσ, ← add_assoc, mulVec_add HX (e + C) f]
    · change hammingNorm (C + f) + β * hammingNorm (σ + HX *ᵥ f) ≤ β * hammingNorm (HX *ᵥ e)
      -- the good flip at the residual bounds the ratio of the chosen flip
      have hσ0 : HX *ᵥ (e + C) ≠ 0 := by
        intro h0
        rw [← hσ] at h0
        rw [h0, hammingNorm_zero] at hlt
        exact Nat.not_lt_zero _ hlt
      obtain ⟨f', hf', hlt', hle'⟩ := h.key _ hσ0 hres
      rw [← hσ] at hlt' hle'
      have hm := hmax f' hf' hlt'
      have hdpos : 0 < drop HX σ f' := Nat.sub_pos_of_lt hlt'
      -- `drop' · |f| ≤ drop · |f'| ≤ drop · β drop'`, hence `|f| ≤ β drop`
      have hf_le : hammingNorm f ≤ β * drop HX σ f := by
        have h1 : drop HX σ f' * hammingNorm f ≤ drop HX σ f * (β * drop HX σ f') :=
          hm.trans (Nat.mul_le_mul_left _ hle')
        have h2 : drop HX σ f * (β * drop HX σ f') = drop HX σ f' * (β * drop HX σ f) := by
          ring
        rw [h2] at h1
        exact Nat.le_of_mul_le_mul_left h1 hdpos
      have hdrop : drop HX σ f + hammingNorm (σ + HX *ᵥ f) = hammingNorm σ := by
        unfold drop; omega
      have hadd := hammingNorm_add_le C f
      have : β * drop HX σ f + β * hammingNorm (σ + HX *ᵥ f) = β * hammingNorm σ := by
        rw [← mul_add, hdrop]
      omega

theorem inv_of_reflTransGen {β D W : ℕ} {e : Q → F2} (h : Hyp HX G β D W e)
    {s : (κ → F2) × (Q → F2)} (hrun : ReflTransGen (Step HX G) (HX *ᵥ e, 0) s) :
    Inv HX β e s := by
  induction hrun with
  | refl => exact ⟨by simp, le_rfl, by simp⟩
  | tail _ hst ih => exact inv_step h hst ih

/-- **The small-set-flip decoder corrects every small error** (LTZ, Lemma 10, from the
existence of good small flips). Every run from the syndrome of `e` that stops has a correction
`C` with `e + C ∈ S`, where `S` contains every vector of weight less than `W` with zero
syndrome. -/
theorem corrects {β D W : ℕ} {e : Q → F2} (h : Hyp HX G β D W e) {S : Set (Q → F2)}
    (hS : ∀ x : Q → F2, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S)
    {s : (κ → F2) × (Q → F2)} (hrun : ReflTransGen (Step HX G) (HX *ᵥ e, 0) s)
    (hterm : Terminal HX G s) : e + s.2 ∈ S := by
  have hinv := inv_of_reflTransGen h hrun
  have hres := residual_lt h hinv
  refine hS _ ?_ hres
  by_contra h0
  obtain ⟨f, hf, hlt, -⟩ := h.key _ h0 hres
  have := hterm f hf
  rw [hinv.1] at this
  omega

/-- **Decoding theorem for small-set-flip**: under `Hyp`, a stopped state is reachable from the
syndrome of `e`, and every stopped state corrects `e` up to `S`. -/
theorem decodes [Finite ι] {β D W : ℕ} {e : Q → F2} (h : Hyp HX G β D W e)
    {S : Set (Q → F2)} (hS : ∀ x : Q → F2, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) :
    (∃ s, ReflTransGen (Step HX G) (HX *ᵥ e, 0) s ∧ Terminal HX G s) ∧
      ∀ s, ReflTransGen (Step HX G) (HX *ᵥ e, 0) s → Terminal HX G s → e + s.2 ∈ S :=
  ⟨exists_terminal HX G _, fun _ hrun hterm => corrects h hS hrun hterm⟩

/-- **Soundness**: under `Hyp`, `e` lies within `β |HX e|` of `S`: some `C` of weight at most
`β` times the syndrome weight of `e` has `e + C ∈ S`. The decoder's output is such a `C`. -/
theorem sound [Finite ι] {β D W : ℕ} {e : Q → F2} (h : Hyp HX G β D W e)
    {S : Set (Q → F2)} (hS : ∀ x : Q → F2, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) :
    ∃ C, e + C ∈ S ∧ hammingNorm C ≤ β * hammingNorm (HX *ᵥ e) := by
  obtain ⟨s, hrun, hterm⟩ := exists_terminal HX G (HX *ᵥ e, 0)
  have hinv := inv_of_reflTransGen h hrun
  exact ⟨s.2, corrects h hS hrun hterm, by have := hinv.2.2; omega⟩

end SmallSetFlip

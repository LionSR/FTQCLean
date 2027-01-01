/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.BlockTeleport
import FTQCLean.FT.Threshold.Fibonacci.Tests

/-!
# The errors of block teleportation

If the errors of the input pairs of level `j` are quasi-independent with the strengths `x m l`,
then those of the output of a block teleportation are quasi-independent as well. A subblock of an
output block carries the errors of one or two halves of input pairs and of one location; the logical
error of an output block is the error of a decoded block without a flag, each subblock of which
carries the errors of three or four halves and of four locations.

A logical error on both output blocks has no effect on a Bell pair, so the errors are written
without it, by a change of the common value. Hence no pattern asks for errors of the same source
twice.

## Main definitions

* `FibonacciScheme.Src`: the sources of errors, for one picture.
* `FibonacciScheme.blockNoise'`: the errors of the output without a common logical error.

## Main statements

* `FibonacciScheme.isBell_blockStage'`: the output is a Bell pair with these errors.
* `FibonacciScheme.dom_outN'`, `FibonacciScheme.dom_testN_flag`: the errors of the output blocks
  and the flags of a teleportation whose sources have quasi-independent errors.
* `FibonacciScheme.good_blockStage`: their strengths, and the probability of rejection.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section IV B; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 13.1.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace FibonacciScheme

/-! ### The sources of errors -/

/-- The kinds of errors made by single locations: the `CNOT` of a pair of blocks, and for every
teleportation the `CNOT` (`false`) and the measurement (`true`). -/
abbrev LeafS : Type := Fin 3 ⊕ (Bool × Bool)

/-- **The sources of errors** in one picture: the halves of the input pairs, and the kinds of
errors made by single locations on the four subblocks. -/
abbrev Src : Type := (InPair × Bool) ⊕ (LeafS × Fin 4)

/-- The halves of input pairs whose errors are on the subblock `k` of the block `(e, β)`. -/
def pairSrc (m : Bool) (e : Fin 3) (β : Bool) (k : Fin 4) : List Src :=
  .inl ((e, β, grp β k), hlf β k) ::
    bif β == m then [] else [.inl ((e, !β, grp (!β) k), hlf (!β) k)]

/-- The sources of the errors on the subblock `k` of the block `(e, β)`. -/
def blockSrc (m : Bool) (e : Fin 3) (β : Bool) (k : Fin 4) : List Src :=
  .inr (.inl e, k) :: pairSrc m e β k

/-- The sources of the errors on the subblock `k` of the test `h`. -/
def testSrc (o m h : Bool) (k : Fin 4) : List Src :=
  .inr (.inr (h, false), k) :: .inr (.inr (h, true), k) ::
    (blockSrc m 0 h k ++ blockSrc m (via h) (!o) k)

/-- The sources of the errors on the subblock `k` of the output block `h`. -/
def outSrc (o m h : Bool) (k : Fin 4) : List Src := blockSrc m (via h) o k

instance : DecidableEq Src := instDecidableEqSum

theorem testSrc_nodup : ∀ o m h k, (testSrc o m h k).Nodup := by decide +kernel

theorem outSrc_nodup : ∀ o m h k, (outSrc o m h k).Nodup := by decide +kernel

theorem testSrc_disjoint : ∀ o m h k l, k ≠ l →
    Disjoint (testSrc o m h k).toFinset (testSrc o m h l).toFinset := by decide +kernel

theorem outSrc_disjoint : ∀ o m, ∀ a b : Bool × Fin 4, a ≠ b →
    Disjoint (outSrc o m a.1 a.2).toFinset (outSrc o m b.1 b.2).toFinset := by decide +kernel

theorem testSrc_outSrc_disjoint : ∀ o m h k l,
    Disjoint (testSrc o m h k).toFinset (outSrc o m (!h) l).toFinset := by decide +kernel

/-- The number of input pairs with errors on a subblock of an output block. -/
def cOut (o m : Bool) : ℕ := bif o == m then 1 else 2

/-- The number of halves of input pairs with errors on a subblock of the test `h`. -/
def cTest (o m h : Bool) : ℕ := (bif h == m then 1 else 2) + bif (!o) == m then 1 else 2

theorem cTest_le : ∀ o m h, cTest o m h ≤ 5 - cOut o m := by decide

section Strength

variable {q : LeafS → ℝ≥0∞} {z : ℕ → ℝ≥0∞}

/-- **The strengths of the sources**: `z` for the halves of input pairs, and `q s` for the errors of
the kind `s` made by single locations. -/
def srcX (q : LeafS → ℝ≥0∞) (z : ℕ → ℝ≥0∞) : Src → ℕ → ℝ≥0∞
  | .inl _ => z
  | .inr s => leafStr (q s.1)

theorem sum_blockSrc (m : Bool) (e : Fin 3) (β : Bool) (k : Fin 4) (l : ℕ) :
    ((blockSrc m e β k).map fun i => srcX q z i l).sum =
      (bif β == m then 1 else 2 : ℕ) * z l + leafStr (q (.inl e)) l := by
  rw [blockSrc, pairSrc]
  cases β == m
  · simp only [Bool.cond_false, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, srcX]
    push_cast
    ring
  · simp only [Bool.cond_true, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, srcX]
    push_cast
    ring

/-- **The strength of a subblock of the test `h`.** -/
theorem sum_testSrc (o m h : Bool) (k : Fin 4) (l : ℕ) :
    ∑ i ∈ (testSrc o m h k).toFinset, srcX q z i l = cTest o m h * z l +
      leafStr (q (.inr (h, false)) + q (.inr (h, true)) + q (.inl 0) + q (.inl (via h))) l := by
  rw [List.sum_toFinset _ (testSrc_nodup o m h k), testSrc, List.map_cons, List.sum_cons,
    List.map_cons, List.sum_cons, List.map_append, List.sum_append, sum_blockSrc, sum_blockSrc,
    leafStr_add, leafStr_add, leafStr_add, cTest, Nat.cast_add]
  simp only [srcX]
  ring

/-- **The strength of a subblock of the output block `h`.** -/
theorem sum_outSrc (o m h : Bool) (k : Fin 4) (l : ℕ) :
    ∑ i ∈ (outSrc o m h k).toFinset, srcX q z i l =
      cOut o m * z l + leafStr (q (.inl (via h))) l := by
  rw [List.sum_toFinset _ (outSrc_nodup o m h k), outSrc, sum_blockSrc, cOut]

end Strength

/-! ### The errors of the sources -/

section Data

variable {j M : ℕ} {L : Type}

/-- The errors of a kind made by single locations; the bit `σ e` says which side of the `CNOT` of
the pair `e` is read. -/
def leafB (m : Bool) (σ : Fin 3 → Bool) : LeafS → Fault → Bool
  | .inl e, f => sideF (σ e) (pic m f)
  | .inr (_, false), f => sideF (!m) (pic m f)
  | .inr (_, true), f => (pic m f).2

/-- The label of the location of a kind of errors. -/
def leafL (m : Bool) : LeafS → PlaceL
  | .inl e => .inl e
  | .inr (h, false) => .inr (h, 0)
  | .inr (h, true) => readL m h

theorem leafL_injective (m : Bool) : Function.Injective (leafL m) := by
  revert m
  decide

/-- **The errors of the sources.** -/
def srcN (m : Bool) (σ : Fin 3 → Bool) (N : InPair → Bool → Bool → Noise j)
    (Fl : Addr (j + 1) × PlaceL → Fault) : Src → Noise j
  | .inl (i, h) => N i m h
  | .inr (s, k) => leafN fun a => leafB m σ s (Fl (Addr.cons k a, leafL m s))

theorem Noise.ext {n n' : Noise (j + 1)} (h : n.top = n'.top) (h' : ∀ k, n.sub k = n'.sub k) :
    n = n' :=
  Prod.ext h (funext h')

variable (m : Bool) (σ : Fin 3 → Bool) (N : InPair → Bool → Bool → Noise j)
  (Fl : Addr (j + 1) × PlaceL → Fault)

theorem sub_blockN (e : Fin 3) (β : Bool) (hσ : σ e = β) (k : Fin 4) :
    (blockN N Fl m e β).sub k = ((blockSrc m e β k).map (srcN m σ N Fl)).sum := by
  subst hσ
  have h1 : (blockN N Fl m e (σ e)).sub k = mixP N m e (σ e) k +
      srcN m σ N Fl (.inr (.inl e, k)) := rfl
  rw [h1, blockSrc, pairSrc, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mixP]
  cases hm : σ e == m
  · simp only [Bool.cond_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    exact (add_comm _ _).trans (by rw [add_zero]; rfl)
  · simp only [Bool.cond_true, List.map_nil, List.sum_nil]
    exact add_comm _ _

/-- The errors of a measured block, by sources. -/
theorem testN_eq (o h : Bool) (h0 : σ 0 = h) (h1 : σ (via h) = !o) : testN o N Fl m h =
    Noise.node 0 fun k => ∑ i ∈ (testSrc o m h k).toFinset, srcN m σ N Fl i := by
  refine Noise.ext rfl fun k => ?_
  rw [Noise.sub_node, List.sum_toFinset _ (testSrc_nodup o m h k), testSrc, List.map_cons,
    List.sum_cons, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    ← sub_blockN m σ N Fl 0 h h0, ← sub_blockN m σ N Fl (via h) (!o) h1]
  change (blockN N Fl m 0 h).sub k + (blockN N Fl m (via h) (!o)).sub k +
    srcN m σ N Fl (.inr (.inr (h, false), k)) + srcN m σ N Fl (.inr (.inr (h, true), k)) = _
  abel

/-- The errors of a subblock of an output block, by sources. -/
theorem sub_outN (o h : Bool) (h1 : σ (via h) = o) (k : Fin 4) : (outN o N Fl m h).sub k =
    ∑ i ∈ (outSrc o m h k).toFinset, srcN m σ N Fl i := by
  rw [List.sum_toFinset _ (outSrc_nodup o m h k), outSrc, ← sub_blockN m σ N Fl (via h) o h1]
  exact add_zero _

/-- **The errors of the sources are quasi-independent.** -/
theorem qi_srcN {acc : (L → Fault) → Bool} {n : (L → Fault) → Bool → Bool → Noise j}
    {q ρ γ : ℝ≥0∞} {x : Bool → ℕ → ℝ≥0∞} (hn : Good q x ρ acc n) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) :
    QI (Sites fun l => {F : BlockL j M L → Fault | F l ≠ 0}) (fun S => q ^ #S) 1
      {F | ∀ i, acc (partGot (fun _ => acc) F F i) = true}
      (fun F => srcN m σ (inN acc n F) fun l => F (.inr l))
        (srcX (fun _ => q) fun l => γ * x m l) := by
  intro p
  have hE := cov_leaves (K := Addr (j + 1) × PlaceL) (J := LeafS × Fin 4) (j := j) q
    (fun s => (Addr.cons s.1.2 s.2, leafL m s.1.1)) (fun s t h => by
      obtain ⟨⟨s, k⟩, a⟩ := s
      obtain ⟨⟨t, l⟩, b⟩ := t
      have h1 := leafL_injective m (congrArg Prod.snd h)
      have h2 : Addr.cons k a = Addr.cons l b := congrArg Prod.fst h
      have h3 := Addr.cons_inj h2
      have h4 : a = b := congrArg Addr.snd h2
      exact Prod.ext (Prod.ext h1 h3) h4) (fun s => leafB m σ s.1) (fun s => by
        rcases s with ⟨e | ⟨h, b⟩, k⟩
        · change sideF (σ e) (pic m 0) = false
          cases m <;> cases σ e <;> rfl
        · cases b <;> cases m <;> rfl) fun s => p (.inr s)
  refine (cov_parts (ι := InPair) (lev := fun _ => j) (R := fun _ => L) (M := M)
    (fun _ => hn) (fun _ => hγ1) (fun _ => hγ) m (fun i h => p (.inl (i, h))) hE).mono
      (fun F hF => ⟨fun i => ⟨hF.1 i, fun h => hF.2 (.inl (i, h))⟩, fun s => hF.2 (.inr s)⟩)
        (le_of_eq ?_)
  rw [one_mul, famWt, Fintype.prod_sum_type]
  exact congrArg (· * _) (Fintype.prod_prod_type fun a : InPair × Bool =>
    Pat.wt (fun l => γ * x m l) (p (.inl a))).symm

end Data

/-! ### The errors of a teleportation -/

section Core

variable {Ω β' : Type*} {B : β' → Set Ω} {w : β' → ℝ≥0∞} {A : Set Ω} {a : ℝ≥0∞} {j : ℕ}
  {N : Ω → InPair → Bool → Bool → Noise j} {Fl : Ω → Addr (j + 1) × PlaceL → Fault}
  {X : Src → ℕ → ℝ≥0∞} {x' : ℕ → ℝ≥0∞} {y : Bool → ℕ → ℝ≥0∞}

/-- The logical error of the decoded test `h`. -/
def tstV (o : Bool) (N : InPair → Bool → Bool → Noise j) (Fl : Addr (j + 1) × PlaceL → Fault)
    (m h : Bool) : Bool := (decN m (testN o N Fl m h)).2

/-- **The errors of the output blocks** of a teleportation, without a common logical error of both
blocks. -/
def outN' (o : Bool) (N : InPair → Bool → Bool → Noise j) (Fl : Addr (j + 1) × PlaceL → Fault)
    (m h : Bool) : Noise (j + 1) :=
  outN o N Fl m h + Noise.node (tstV o N Fl m false * tstV o N Fl m true) 0

theorem top_outN' (o : Bool) (N : InPair → Bool → Bool → Noise j)
    (Fl : Addr (j + 1) × PlaceL → Fault) (m h : Bool) : (outN' o N Fl m h).top =
      tstV o N Fl m h + tstV o N Fl m false * tstV o N Fl m true := by
  have h1 : (outN' o N Fl m h).top =
    false + false + tstV o N Fl m h + tstV o N Fl m false * tstV o N Fl m true := rfl
  rw [h1]
  grind

theorem sub_outN' (o : Bool) (N : InPair → Bool → Bool → Noise j)
    (Fl : Addr (j + 1) × PlaceL → Fault) (m h : Bool) (k : Fin 4) :
    (outN' o N Fl m h).sub k = (outN o N Fl m h).sub k := add_zero _

/-- **The output blocks of a teleportation** whose sources have quasi-independent errors with the
strengths `X`: a subblock of an output block has the strengths `x'`, and a logical error has that of
an error without a flag for a decoded block with the strengths `y h`. -/
theorem dom_outN' (o m : Bool)
    (hQI : ∀ σ : Fin 3 → Bool, QI B w a A (fun ω => srcN m σ (N ω) (Fl ω)) X)
    (hT : ∀ h k, ∀ l ≤ j, ∑ i ∈ (testSrc o m h k).toFinset, X i l ≤ y h l)
    (hO : ∀ h k, ∀ l ≤ j, ∑ i ∈ (outSrc o m h k).toFinset, X i l ≤ x' l)
    (ht : ∀ h, (decW (y h) (j + 1)).2.2 ≤ x' (j + 1)) (p : Bool → Pat (j + 1)) :
    Dom B w (A ∩ {ω | (∀ h, (decN m (testN o (N ω) (Fl ω) m h)).1 = false) ∧
      ∀ h, (p h).Match (outN' o (N ω) (Fl ω) m h)}) (a * ∏ h, (p h).wt x') := by
  -- the event of a logical error on the block `h` and of a pattern on the other block
  have one : ∀ (h : Bool) (c : Fin 4 → Pat j), Dom B w
      (A ∩ {ω | (∀ h, (decN m (testN o (N ω) (Fl ω) m h)).1 = false) ∧
        (outN' o (N ω) (Fl ω) m h).top = true ∧
          ∀ k, (c k).Match ((outN' o (N ω) (Fl ω) m (!h)).sub k)})
        (a * (x' (j + 1) * ∏ k, (c k).wt x')) := by
    intro h c
    let σ : Fin 3 → Bool := fun e => if e = 0 then h else if e = via h then !o else o
    have hσ0 : σ 0 = h := rfl
    have hσ1 : σ (via h) = !o := by
      cases h <;> rfl
    have hσ2 : σ (via !h) = o := by
      cases h <;> rfl
    let E : Bool → Set (Src → Noise j) := fun b => bif b
      then {S | ∀ k, (c k).Match (∑ i ∈ (outSrc o m (!h) k).toFinset, S i)}
      else {S | (Noise.node 0 fun k => ∑ i ∈ (testSrc o m h k).toFinset, S i) ∈
        {n : Noise (j + 1) | (decN m n).1 = false ∧ (decN m n).2 = true}}
    have hT := test_inter (x := X) (κ := Bool)
      (fun b => bif b then univ.biUnion fun k => (outSrc o m (!h) k).toFinset
        else univ.biUnion fun k => (testSrc o m h k).toFinset) (fun a b hab => by
          have h1 : Disjoint (univ.biUnion fun k => (testSrc o m h k).toFinset)
              (univ.biUnion fun k => (outSrc o m (!h) k).toFinset) :=
            (disjoint_biUnion_left _ _ _).mpr fun k _ => (disjoint_biUnion_right _ _ _).mpr
              fun l _ => testSrc_outSrc_disjoint o m h k l
          cases a <;> cases b
          · exact absurd rfl hab
          · exact h1
          · exact h1.symm
          · exact absurd rfl hab) (E := E)
        (v := fun b => bif b then ∏ k, (c k).wt x' else (decW (y h) (j + 1)).2.2)
        (fun b => by
          cases b
          · exact test_block_of_sums _ (fun k l hkl => testSrc_disjoint o m h k l hkl)
              (hT h) (decN_test m (y h) (j + 1)).2.2
          · exact test_sums_le _ (fun k l hkl => outSrc_disjoint o m (!h, k) (!h, l)
              fun h => hkl (congrArg Prod.snd h)) (hO (!h)) c)
        fun b N N' hNN hN => by
          cases b
          · change (Noise.node 0 fun k => ∑ i ∈ (testSrc o m h k).toFinset, N' i) ∈
              {n : Noise (j + 1) | (decN m n).1 = false ∧ (decN m n).2 = true}
            rw [show (fun k => ∑ i ∈ (testSrc o m h k).toFinset, N' i) =
              fun k => ∑ i ∈ (testSrc o m h k).toFinset, N i from funext fun k =>
                sum_congr rfl fun i hi => (hNN i (mem_biUnion.mpr ⟨k, mem_univ k, hi⟩)).symm]
            exact hN
          · intro k
            rw [show ∑ i ∈ (outSrc o m (!h) k).toFinset, N' i =
              ∑ i ∈ (outSrc o m (!h) k).toFinset, N i from
                sum_congr rfl fun i hi => (hNN i (mem_biUnion.mpr ⟨k, mem_univ k, hi⟩)).symm]
            exact hN k
    refine Dom.mono ((hQI σ).test hT) (fun ω hω => ?_) ?_
    · obtain ⟨hA, hA2, hF1, hF2⟩ := hω
      rw [top_outN'] at hF1
      refine ⟨hA, fun b => ?_⟩
      cases b
      · change (Noise.node 0 fun k => ∑ i ∈ (testSrc o m h k).toFinset,
          srcN m σ (N ω) (Fl ω) i) ∈
            {n : Noise (j + 1) | (decN m n).1 = false ∧ (decN m n).2 = true}
        rw [← testN_eq m σ _ _ o h hσ0 hσ1]
        refine ⟨hA2 h, ?_⟩
        change tstV o (N ω) (Fl ω) m h = true
        revert hF1
        cases h <;> cases tstV o (N ω) (Fl ω) m false <;> cases tstV o (N ω) (Fl ω) m true <;>
          decide
      · intro k
        have := hF2 k
        rw [sub_outN', sub_outN m σ _ _ o (!h) hσ2] at this
        exact this
    · rw [Fintype.prod_bool, mul_comm (x' (j + 1))]
      exact mul_le_mul_right (mul_le_mul_right (ht h) _) a
  rcases hp0 : p false with _ | c0 <;> rcases hp1 : p true with _ | c1
  · refine Dom.empty.mono (fun ω hω => ?_) le_rfl
    have h0 := hω.2.2 false
    have h1 := hω.2.2 true
    rw [hp0] at h0
    rw [hp1] at h1
    change (outN' o (N ω) (Fl ω) m false).top = true at h0
    change (outN' o (N ω) (Fl ω) m true).top = true at h1
    rw [top_outN'] at h0 h1
    have key : ∀ a b : Bool, a + a * b = true → b + a * b = true → False := by decide
    exact key _ _ h0 h1
  · refine (one false c1).mono (fun ω hω => ⟨hω.1, hω.2.1, ?_, ?_⟩) (le_of_eq ?_)
    · have h0 := hω.2.2 false
      rw [hp0] at h0
      exact h0
    · have h1 := hω.2.2 true
      rw [hp1] at h1
      exact h1
    · rw [Fintype.prod_bool, hp0, hp1, mul_comm (Pat.wt (j := j + 1) x' (some c1))]
      rfl
  · refine (one true c0).mono (fun ω hω => ⟨hω.1, hω.2.1, ?_, ?_⟩) (le_of_eq ?_)
    · have h0 := hω.2.2 true
      rw [hp1] at h0
      exact h0
    · have h1 := hω.2.2 false
      rw [hp0] at h1
      exact h1
    · rw [Fintype.prod_bool, hp0, hp1]
      rfl
  · let c : Bool × Fin 4 → Pat j := fun a => bif a.1 then c1 a.2 else c0 a.2
    have hT := test_sums_le (x := X)
      (fun a : Bool × Fin 4 => (outSrc o m a.1 a.2).toFinset) (outSrc_disjoint o m)
        (fun a => hO a.1 a.2) c
    refine Dom.mono ((hQI fun _ => o).test hT) (fun ω hω => ?_) (le_of_eq ?_)
    · refine ⟨hω.1, fun a => ?_⟩
      obtain ⟨h, k⟩ := a
      have h1 := hω.2.2 h
      cases h
      · rw [hp0] at h1
        have := h1 k
        rwa [sub_outN', sub_outN m (fun _ => o) _ _ o false rfl] at this
      · rw [hp1] at h1
        have := h1 k
        rwa [sub_outN', sub_outN m (fun _ => o) _ _ o true rfl] at this
    · rw [Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool, hp0, hp1]
      rfl

/-- **A flag of the test `h`** of a teleportation whose sources have quasi-independent errors. -/
theorem dom_testN_flag (o m h : Bool)
    (hQI : ∀ σ : Fin 3 → Bool, QI B w a A (fun ω => srcN m σ (N ω) (Fl ω)) X) {y : ℕ → ℝ≥0∞}
    (hT : ∀ k, ∀ l ≤ j, ∑ i ∈ (testSrc o m h k).toFinset, X i l ≤ y l) :
    Dom B w (A ∩ {ω | (decN m (testN o (N ω) (Fl ω) m h)).1 = true})
      (a * (decW y (j + 1)).1) := by
  let σ : Fin 3 → Bool := fun e => if e = 0 then h else !o
  have hT := test_block_of_sums (x := X) (fun k => (testSrc o m h k).toFinset)
    (fun k l hkl => testSrc_disjoint o m h k l hkl) hT (decN_test m y (j + 1)).1
  refine Dom.mono ((hQI σ).test hT) (fun ω hω => ⟨hω.1, ?_⟩) le_rfl
  change (decN m (Noise.node 0 fun k => ∑ i ∈ (testSrc o m h k).toFinset,
    srcN m σ (N ω) (Fl ω) i)).1 = true
  rw [← testN_eq m σ _ _ o h rfl (by cases h <;> rfl)]
  exact hω.2

end Core

/-! ### The errors of the output -/

section Out

variable {j M : ℕ} {L : Type}

/-- The logical error of the decoded test `h`. -/
def testV (o : Bool) (acc : (L → Fault) → Bool) (n : (L → Fault) → Bool → Bool → Noise j)
    (F : BlockL j M L → Fault) (m h : Bool) : Bool :=
  tstV o (inN acc n F) (fun l => F (.inr l)) m h

/-- **The errors of the output** of a block teleportation, without a common logical error of both
blocks. -/
def blockNoise' (o : Bool) (acc : (L → Fault) → Bool) (n : (L → Fault) → Bool → Bool → Noise j)
    (F : BlockL j M L → Fault) (m h : Bool) : Noise (j + 1) :=
  outN' o (inN acc n F) (fun l => F (.inr l)) m h

/-- **Block teleportation prepares a Bell pair of level `j + 1`** with the errors
`FibonacciScheme.blockNoise'`. -/
theorem isBell_blockStage' (o : Bool) (M : ℕ) {B : SelectCircuit (Bool × Frame j)}
    {out : Bool × Addr j → B.Q} {acc : (B.L → Fault) → Bool}
    {n : (B.L → Fault) → Bool → Bool → Noise j} {cb : (B.L → Fault) → (B.L → Bool) → Bool → Bool}
    (hB : IsBell B out acc n cb) :
    IsBell (blockStage o M B out) (blockOut o) (blockAcc o acc n) (blockNoise' o acc n)
      fun F ω m => blockVal acc cb F ω 0 m + testV o acc n F m false * testV o acc n F m true :=
  (isBell_blockStage o M hB).congr (fun F m => testV o acc n F m false * testV o acc n F m true)
    fun _ _ _ _ _ h => h.addTop _

variable {acc : (L → Fault) → Bool} {n : (L → Fault) → Bool → Bool → Noise j} {q ρ γ ρ' : ℝ≥0∞}
  {x x' y : Bool → ℕ → ℝ≥0∞}

/-- **The errors of a block teleportation**: quasi-independent errors of the input pairs with the
strengths `x` give quasi-independent errors of the output. The strength at a level `l ≤ j` is that
of one or two input pairs, and the strength of a logical error is that of an error without a flag
for a decoded block with the strengths `y`. -/
theorem good_blockStage (o : Bool) (hn : Good q x ρ acc n) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ)
    (hy : ∀ m, ∀ l ≤ j, (5 - cOut o m : ℕ) * (γ * x m l) + 4 * leafStr q l ≤ y m l)
    (hx : ∀ m, ∀ l ≤ j, cOut o m * (γ * x m l) + leafStr q l ≤ x' m l)
    (ht : ∀ m, (decW (y m) (j + 1)).2.2 ≤ x' m (j + 1))
    (hρ : 12 * ρ ^ (M + 1) + ∑ m, 2 * (decW (y m) (j + 1)).1 ≤ ρ') :
    Good (L := BlockL j M L) q x' ρ' (blockAcc o acc n) (blockNoise' o acc n) := by
  have hsumT : ∀ m h k, ∀ l ≤ j, ∑ i ∈ (testSrc o m h k).toFinset,
      srcX (fun _ => q) (fun l => γ * x m l) i l ≤ y m l := fun m h k l hl => by
    refine le_trans ?_ (hy m l hl)
    rw [sum_testSrc, leafStr_add, leafStr_add, leafStr_add]
    refine add_le_add (mul_le_mul_left (Nat.cast_le.mpr (cTest_le o m h)) _) (le_of_eq ?_)
    ring
  have hsumO : ∀ m h k, ∀ l ≤ j, ∑ i ∈ (outSrc o m h k).toFinset,
      srcX (fun _ => q) (fun l => γ * x m l) i l ≤ x' m l := fun m h k l hl =>
    (sum_outSrc o m h k l).le.trans (hx m l hl)
  have hQ := fun m σ => qi_srcN m σ hn hγ1 hγ
  refine ⟨fun m p => ?_, ?_⟩
  · refine (dom_outN' (y := fun _ => y m) o m (hQ m) (hsumT m) (hsumO m) (fun _ => ht m) p).mono
      (fun F hF => ?_) (one_mul _).le
    have hA := hF.1
    rw [blockAcc, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hA
    exact ⟨hA.1, hA.2 m, hF.2⟩
  · have hex := cov_parts_exhaust (ι := InPair) (R := fun _ => L) (K := Addr (j + 1) × PlaceL)
      (M := M) (acc := fun _ => acc) (ρ := fun _ => ρ) (q := q) fun _ => hn.2
    have hfl : ∀ a : Bool × Bool, Cov q {F : BlockL j M L → Fault |
        (∀ i, acc (partGot (fun _ => acc) F F i) = true) ∧
          (decN a.1 (testN o (inN acc n F) (fun l => F (.inr l)) a.1 a.2)).1 = true}
            (decW (y a.1) (j + 1)).1 := fun a =>
      (dom_testN_flag o a.1 a.2 (hQ a.1) (hsumT a.1 a.2)).mono (fun F hF => hF) (one_mul _).le
    refine (hex.union (Dom.iUnion hfl)).mono (fun F hF => ?_) (le_trans (le_of_eq ?_) hρ)
    · by_cases h1 : ∀ i, acc (partGot (fun _ => acc) F F i) = true
      · right
        by_contra h2
        refine Bool.false_ne_true (hF.symm.trans ?_)
        rw [blockAcc, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        refine ⟨h1, fun m h => ?_⟩
        by_contra h3
        exact h2 (Set.mem_iUnion.mpr ⟨(m, h), h1, Bool.not_eq_false _ ▸ h3⟩)
      · left
        obtain ⟨i, hi⟩ := not_forall.mp h1
        exact ⟨i, Bool.not_eq_true _ ▸ hi⟩
    · refine congrArg₂ (· + ·) ?_ ?_
      · simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_fin]
        norm_num
      · rw [Fintype.sum_prod_type]
        simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]

end Out

end FibonacciScheme

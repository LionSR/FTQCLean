/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.DirectBlock
import FTQCLean.FT.Threshold.BiasedDirect.StageNoise

/-!
# The errors of block teleportation by parity measurements

The equivalent faults of `BiasedDirect.dirBlock` have their causes in different basic events of
the stage: the error of the decoded record of a block in the Z picture, the marks of the blocks of a
pair and the wrong rounds of a parity in the X picture. Hence the sources of errors of the block
teleportation of the Fibonacci scheme are quasi-independent, with the strengths
`BiasedDirect.dirQ`, and its analysis applies (`FibonacciScheme.dom_outN'`).

## Main statements

* `BiasedDirect.repGood_dirBlock`: the quality of the output from that of the input pairs.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V and Appendix D; P. Aliferis and J. Preskill, *Fibonacci scheme for
fault-tolerant quantum computation*, arXiv:0809.5063, Section IV; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset WeightedCover
open scoped ENNReal

namespace BiasedDirect

open CSSTower FibonacciScheme

/-! ### Causes at different places -/

/-- **Different errors have different causes**: an error is given by its place and its type, and the
causes of errors of different types at a place are different. -/
theorem causes_disjoint {J A T Z X : Type*} {pl : J → A} {ty : J → T}
    (hinj : ∀ s s', pl s = pl s' → ty s = ty s' → s = s') {g : A → Z ↪ X}
    (hg : ∀ a a' z z', g a z = g a' z' → a = a' ∧ z = z') {c : T → Finset Z}
    (hc : ∀ i i', i ≠ i' → Disjoint (c i) (c i')) (s s' : J) (h : s ≠ s') :
    Disjoint ((c (ty s)).map (g (pl s))) ((c (ty s')).map (g (pl s'))) := by
  rw [disjoint_left]
  intro y hy hy'
  obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
  obtain ⟨z', hz', h1⟩ := mem_map.mp hy'
  obtain ⟨h2, h3⟩ := hg _ _ _ _ h1
  refine disjoint_left.mp (hc (ty s) (ty s') fun h4 => h (hinj s s' h2.symm h4)) hz ?_
  rwa [← h3]

/-- A block at a place. -/
def atZ {A Z : Type*} (a : A) : Z ↪ A × Z := ⟨Prod.mk a, Prod.mk_right_injective a⟩

/-- A block, or a parity, at a place. -/
def atX {A Z Z' : Type*} (a : A) : Z ⊕ Z' ↪ (A × Z) ⊕ (A × Z') :=
  ⟨Sum.map (Prod.mk a) (Prod.mk a), Sum.map_injective.mpr
    ⟨Prod.mk_right_injective a, Prod.mk_right_injective a⟩⟩

theorem atZ_eq {A Z : Type*} (a a' : A) (z z' : Z) (h : atZ a z = atZ a' z') : a = a' ∧ z = z' :=
  Prod.ext_iff.mp h

theorem atX_eq {A Z Z' : Type*} (a a' : A) (z z' : Z ⊕ Z') (h : atX a z = atX a' z') :
    a = a' ∧ z = z' := by
  rcases z with z | z <;> rcases z' with z' | z'
  · have h1 := Prod.ext_iff.mp (Sum.inl_injective h)
    exact ⟨h1.1, congrArg Sum.inl h1.2⟩
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h1 := Prod.ext_iff.mp (Sum.inr_injective h)
    exact ⟨h1.1, congrArg Sum.inr h1.2⟩

/-! ### Causes of the equivalent faults -/

/-- The measured block that causes an error in the Z picture. -/
def causeZ : LeafS → Finset PlaceQ
  | .inl e => {(e, true)}
  | .inr (false, false) => {(0, false)}
  | .inr _ => ∅

/-- The marks and the parity that cause an error in the X picture. -/
def causeX : LeafS → Finset (PlaceQ ⊕ Bool)
  | .inl e => {.inl (e, false), .inl (e, true)}
  | .inr (h, true) => {.inr h}
  | .inr (_, false) => ∅

theorem causeZ_disjoint : ∀ s s', s ≠ s' → Disjoint (causeZ s) (causeZ s') := by decide

theorem causeX_disjoint : ∀ s s', s ≠ s' → Disjoint (causeX s) (causeX s') := by decide

section Causes

variable {t u : ℕ} (F : DirL t u → Fault) (e : PlaceQ → LErr (2 * t + 1)) (σ : Fin 3 → Bool)

/-- **The causes in the Z picture.** -/
theorem exists_causeZ (s : LeafS) (h : leafB true σ s (eqF F e (leafL true s)) = true) :
    ∃ b ∈ causeZ s, blkMx b = true ∧ Bad blkP (fun _ => false) F b (e b) := by
  have h1 : ∀ b a, bErr F e b + a = true → (¬Mark blkP F b → a = 0) →
      Bad blkP (fun _ => false) F b (e b) := fun b a h1 h2 => by
    by_cases hm : Mark blkP F b
    · exact Or.inr (Or.inl hm)
    · rw [h2 hm, add_zero] at h1
      exact Or.inr (Or.inr h1)
  have h2 : ∀ b z, ¬Mark blkP F b → ancZ blkP F z b = 0 := fun b z h => ancZ_eq_zero F h z
  have h3 : ∀ b, bErr F e b = true → Bad blkP (fun _ => false) F b (e b) := fun b h =>
    Or.inr (Or.inr h)
  rcases s with i | ⟨h', a⟩
  · refine ⟨(i, true), mem_singleton_self _, by rw [blkMx, Bool.or_true], ?_⟩
    change sideF (σ i) _ = true at h
    revert h
    generalize σ i = a
    fin_cases i <;> cases a
    · exact h3 _
    · exact fun h => h1 _ _ h (h2 _ _)
    · exact fun h => h1 _ _ h (h2 _ _)
    · exact h3 _
    · exact fun h => h1 _ _ h (h2 _ _)
    · exact h3 _
  · cases a
    · cases h'
      · refine ⟨(0, false), mem_singleton_self _, rfl, h1 (0, false) _
          ((add_assoc _ _ _).symm.trans h) fun hm => ?_⟩
        rw [h2 _ _ hm, h2 _ _ hm]
        rfl
      · exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true

open scoped Classical in
/-- **The causes in the X picture.** -/
theorem exists_causeX (s : LeafS) (h : leafB false σ s (eqF F e (leafL false s)) = true) :
    ∃ b ∈ causeX s, Sum.elim (fun b => Mark blkP F b)
      (fun z => u + 1 ≤ #{k | Hit blkP F z k}) b := by
  have h1 : ∀ i : Fin 3, mkP F i = true → ∃ b ∈ causeX (.inl i), Sum.elim (fun b => Mark blkP F b)
      (fun z => u + 1 ≤ #{k | Hit blkP F z k}) b := fun i hi => by
    obtain ⟨b, hb⟩ := of_decide_eq_true hi
    refine ⟨.inl (i, b), ?_, hb⟩
    cases b
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
  have h2 : ∀ i : Fin 3, outX blkP F (i, false) = true →
      ∃ b ∈ causeX (.inl i), Sum.elim (fun b => Mark blkP F b)
        (fun z => u + 1 ≤ #{k | Hit blkP F z k}) b := fun i hi =>
    ⟨.inl (i, false), mem_insert_self _ _, by_contra fun hm =>
      Bool.false_ne_true ((outX_eq_zero F hm).symm.trans hi)⟩
  rcases s with i | ⟨h', a⟩
  · change sideF (σ i) _ = true at h
    revert h
    generalize σ i = a
    fin_cases i <;> cases a
    · exact fun h => h1 _ (Bool.and_eq_true_iff.mp h).1
    · exact fun h => h1 _ (Bool.and_eq_true_iff.mp h).1
    · exact h2 _
    · exact fun h => h1 _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
    · exact h2 _
    · exact fun h => h1 _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  · cases a
    · exact absurd h Bool.false_ne_true
    · refine ⟨.inr h', mem_singleton_self _, ?_⟩
      have h0 : (!mkP F 0 && (!mkP F (via h') && voteX blkP F h')) = true := h
      have h3 := Bool.and_eq_true_iff.mp h0
      have h4 := Bool.and_eq_true_iff.mp h3.2
      have h5 : ∀ i, (!mkP F i) = true → ∀ b, ¬Mark blkP F (i, b) := fun i hi b hb =>
        of_decide_eq_false ((Bool.not_eq_true' _).mp hi) ⟨b, hb⟩
      refine (exists_of_voteX h4.2).resolve_left ?_
      rintro ⟨⟨i, b⟩, hz, hb⟩
      have h6 : ∀ (h' : Bool) (i : Fin 3) (b : Bool), blkP h' (i, b) = true →
          i = 0 ∨ i = via h' := by decide
      rcases h6 h' i b hz with rfl | rfl
      · exact h5 _ h3.1 b hb
      · exact h5 _ h4.1 b hb

end Causes

/-! ### The strengths -/

/-- The weight of a bad block that takes part in `c` parities, each measured `r` times. -/
noncomputable def badC (t r : ℕ) (q : Bool → ℝ≥0∞) (β g lam : ℝ≥0∞) (c : ℕ) : ℝ≥0∞ :=
  β + ((c * r * (2 * t + 1) : ℕ) * q true + ((2 * t + 1).choose (t + 1) : ℕ) *
    (g * (lam + (c * r + 1 : ℕ) * q false) ^ (t + 1)))

/-- The weight of a wrong majority of `2 u + 1` measurements of the parity of `c` blocks. -/
noncomputable def voteC (n u : ℕ) (q : Bool → ℝ≥0∞) (c : ℕ) : ℝ≥0∞ :=
  ((2 * u + 1).choose (u + 1) : ℕ) * (((c * n + 2 : ℕ) : ℝ≥0∞) * q false) ^ (u + 1)

/-- **The strengths of the sources made by the stage.** -/
noncomputable def dirQ (t u : ℕ) (q : Bool → ℝ≥0∞) (β g lam : ℝ≥0∞) (m : Bool) : LeafS → ℝ≥0∞
  | .inl e => bif m then badC t (2 * u + 1) q β g lam 1
      else ((bif e == 0 then 3 else 2) * (2 * u + 1) * (2 * t + 1) : ℕ) * q true
  | .inr (h, a) => bif m then (bif h || a then 0 else badC t (2 * u + 1) q β g lam 2)
      else bif a then voteC (2 * t + 1) u q (bif h then 4 else 3) else 0

theorem badW_eq {β κ : Type} [Fintype κ] {t r : ℕ} {S : κ → β → Bool} {q : Bool → ℝ≥0∞}
    {β₀ g lam : ℝ≥0∞} (b : β) :
    badW t S (fun _ => false) r q β₀ g lam b = badC t r q β₀ g lam (cntB S b) := rfl

theorem voteW_eq {β κ : Type} [Fintype β] {n u : ℕ} {S : κ → β → Bool} {q : Bool → ℝ≥0∞} (z : κ) :
    voteW S n (2 * u + 1) q (u + 1) z = voteC n u q (cntZ S z) := rfl

theorem cntB_blkP : ∀ b : PlaceQ, cntB blkP b = bif b == (0, false) then 2 else 1 := by decide

theorem cntZ_blkP : ∀ h, cntZ blkP h = bif h then 4 else 3 := by decide

/-! ### Quasi-independent sources -/

section Noise

variable {j M t u : ℕ} {L : Type} {K : L → Bool → Set Fault} {q : Bool → ℝ≥0∞}
  {x : Bool → ℕ → ℝ≥0∞} {β g lam ρ γ : ℝ≥0∞} {acc : (L → Fault) → Bool}
  {n : (L → Fault) → Bool → Bool → Noise j} {e : (L → Fault) → Bool × Addr j → LErr (2 * t + 1)}

/-- **The kinds of faults of the stage.** -/
def dirK (K : L → Bool → Set Fault) : DirBL j M t u L → Bool → Set Fault :=
  stageK (M := M) (fun _ : InPair => K) fun l => parK blkP (fun _ => false) blkMx l.2

theorem cons_ext {k k' : Fin 4} {a a' : Addr j} (h : Addr.cons k a = Addr.cons k' a') :
    k = k' ∧ a = a' := ⟨Addr.cons_inj h, congrArg Addr.snd h⟩

theorem leaf_ext (s s' : (LeafS × Fin 4) × Addr j)
    (h1 : Addr.cons s.1.2 s.2 = Addr.cons s'.1.2 s'.2) (h2 : s.1.1 = s'.1.1) : s = s' := by
  obtain ⟨h3, h4⟩ := cons_ext h1
  exact Prod.ext (Prod.ext h2 h3) h4

theorem famWt_src (p : Src → Pat j) (Q : LeafS → ℝ≥0∞) (z : ℕ → ℝ≥0∞) :
    famWt (srcX Q z) p = (∏ i, ∏ h, (p (.inl (i, h))).wt z) *
      ∏ s : LeafS × Fin 4, (p (.inr s)).wt (leafStr (Q s.1)) := by
  rw [famWt, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

/-- **The sources in the Z picture**, together with the errors of the blocks of the output. -/
theorem qi_dirBlock_z (h : RepGood K q x β g lam ρ acc n e) (hg : 1 ≤ g) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (σ : Fin 3 → Bool)
    (s : Bool × Addr (j + 1) → LPat (2 * t + 1)) :
    QI (Sites fun c : DirBL j M t u L × Bool =>
        {F : DirBL j M t u L → Fault | F c.1 ∈ dirK K c.1 c.2}) (fun S => ∏ c ∈ S, q c.2)
      (∏ y, (s y).wt (γ * β + ((2 * u + 1) * (2 * t + 1) : ℕ) * q true) (γ * g)
        (lam + (2 * u + 1 : ℕ) * q false))
      ({F | ∀ i, acc (partGot (fun _ => acc) F F i) = true} ∩
        {F | ∀ y, (s y).Match (dirEo acc e F y)})
      (fun F => srcN true σ (inN acc n F) (dirF acc e F))
        (srcX (dirQ t u q (γ * β) (γ * g) lam true) fun l => γ * x true l) := by
  intro p
  let s' : Addr (j + 1) × PlaceQ → LPat (2 * t + 1) := fun y => s (y.2.1 == 2, y.1)
  have hb := stage_base (B := fun _ : InPair => K)
    (B' := fun l : Addr (j + 1) × DirL t u => parK blkP (fun _ => false) blkMx l.2) (q := q)
    (acc := fun _ => acc) (e := fun _ => e) (bs := pairSlot) (M := M) pairSlot_injective
    (Ev := fun i => {G | ∀ h, (p (.inl (i, h))).Match (n G true h)})
    (v := fun i => ∏ h, (p (.inl (i, h))).wt fun l => γ * x true l)
    (β₀ := fun _ => γ * β) (g₀ := fun _ => γ * g) (l₀ := fun _ => lam)
    (W := fun _ s => s.wt (γ * β) (γ * g) lam)
    (fun i s => h.first_z hγ1 hγ (fun h => p (.inl (i, h))) s) (fun _ _ _ => le_rfl)
    fun _ s hs => (LPat.wt_of_match_zero hs).ge
  have ha := stage_atoms_z (P := blkP) (fr := fun _ => false) (mxd := blkMx)
    (F := fun (F : DirBL j M t u L → Fault) l => F (.inr l)) (E := dirE acc e)
    (βf := fun _ => γ * β) (gf := fun _ => γ * g) (lf := fun _ => lam)
    (fun _ => one_le_mul hγ1 hg) hb s'
  have hl := dom_leaves ha
    (V := fun F (s : LeafS × Fin 4) a =>
      leafB true σ s.1 (dirF acc e F (Addr.cons s.2 a, leafL true s.1)))
    (fun s => (causeZ s.1.1).map (atZ (Addr.cons s.1.2 s.2)))
    (causes_disjoint (ty := fun s : (LeafS × Fin 4) × Addr j => s.1.1) leaf_ext atZ_eq
      causeZ_disjoint)
    (fun F _ s a hV => by
      obtain ⟨b, h1, h2⟩ := exists_causeZ _ _ σ s.1 hV
      exact ⟨(Addr.cons s.2 a, b), mem_map_of_mem _ h1, h2⟩)
    (q := fun s => dirQ t u q (γ * β) (γ * g) lam true s.1) (fun s a => by
      rw [sum_map]
      refine (sum_congr rfl fun b _ => (badW_eq b).trans
        (congrArg (badC t (2 * u + 1) q (γ * β) (γ * g) lam) (cntB_blkP b))).trans_le ?_
      obtain ⟨i | ⟨h', a'⟩, k⟩ := s
      · refine (sum_singleton _ _).trans_le (le_of_eq ?_)
        fin_cases i <;> rfl
      · cases h' <;> cases a'
        · exact (sum_singleton _ _).le
        · exact sum_empty.le
        · exact sum_empty.le
        · exact sum_empty.le)
    fun s => p (.inr s)
  refine hl.mono (fun F hF => ⟨⟨fun i => ⟨hF.1.1 i, fun h => hF.2 (.inl (i, h))⟩, fun y hy => ?_⟩,
    fun s => hF.2 (.inr s)⟩) (le_of_eq ?_)
  · obtain ⟨α, i, b⟩ := y
    have h1 : ∀ (i : Fin 3) (b : Bool), blkMx (i, b) = false → (via (i == 2), false) = (i, b) := by
      decide
    have h2 := hF.1.2 (i == 2, α)
    rw [dirEo, h1 i b hy] at h2
    exact h2
  · rw [famWt_src, ← mul_assoc]
    refine congrArg (· * _) ((mul_comm _ _).trans (congrArg (· * _) ?_))
    have h1 : ∀ h, markW blkP (2 * t + 1) (2 * u + 1) q (via h, false) =
        ((2 * u + 1) * (2 * t + 1) : ℕ) * q true := fun h => by
      rw [markW, cntB_blkP]
      cases h <;> simp [via]
    have h2 : ∀ h, flipW blkP (fun _ => false) (2 * u + 1) q (via h, false) false =
        (2 * u + 1 : ℕ) * q false := fun h => by
      rw [flipW, cntF, cntB_blkP]
      cases h <;> simp [via]
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type_right]
    refine prod_congr rfl fun α _ => ?_
    rw [Fintype.prod_prod_type, Fin.prod_univ_three]
    simp only [Fintype.prod_bool]
    refine Eq.trans (b := 1 * 1 * (1 * (s (false, α)).wt _ _ _) * (1 * (s (true, α)).wt _ _ _)) ?_
      (by rw [one_mul, one_mul, one_mul, one_mul, mul_comm])
    rw [← h1 false, ← h2 false]
    refine congrArg₂ (· * ·) rfl (congrArg (1 * ·) ?_)
    rw [h1 false, h2 false, ← h1 true, ← h2 true]
    rfl

open scoped Classical in
/-- **The sources in the X picture.** -/
theorem qi_dirBlock_x (h : RepGood K q x β g lam ρ acc n e) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (σ : Fin 3 → Bool) (β' g' lam' : ℝ≥0∞) :
    QI (Sites fun c : DirBL j M t u L × Bool =>
        {F : DirBL j M t u L → Fault | F c.1 ∈ dirK K c.1 c.2}) (fun S => ∏ c ∈ S, q c.2) 1
      {F | ∀ i, acc (partGot (fun _ => acc) F F i) = true}
      (fun F => srcN false σ (inN acc n F) (dirF acc e F))
        (srcX (dirQ t u q β' g' lam' false) fun l => γ * x false l) := by
  intro p
  have hb := stage_base_x (B := fun _ : InPair => K)
    (B' := fun l : Addr (j + 1) × DirL t u => parK blkP (fun _ => false) blkMx l.2) (q := q)
    (acc := fun _ => acc) (M := M)
    (Ev := fun i => {G | ∀ h, (p (.inl (i, h))).Match (n G false h)})
    (v := fun i => ∏ h, (p (.inl (i, h))).wt fun l => γ * x false l)
    (fun i => h.first_x hγ1 hγ fun h => p (.inl (i, h)))
  have ha := stage_atoms_x (P := blkP) (fr := fun _ => false) (mxd := blkMx)
    (F := fun (F : DirBL j M t u L → Fault) l => F (.inr l)) hb (u + 1)
  have hl := dom_leaves ha
    (V := fun F (s : LeafS × Fin 4) a =>
      leafB false σ s.1 (dirF acc e F (Addr.cons s.2 a, leafL false s.1)))
    (fun s => (causeX s.1.1).map (atX (Addr.cons s.1.2 s.2)))
    (causes_disjoint (ty := fun s : (LeafS × Fin 4) × Addr j => s.1.1) leaf_ext atX_eq
      causeX_disjoint)
    (fun F _ s a hV => by
      obtain ⟨b, h1, h2⟩ := exists_causeX _ _ σ s.1 hV
      refine ⟨atX (Addr.cons s.2 a) b, mem_map_of_mem _ h1, ?_⟩
      rcases b with b | b
      · exact h2
      · exact h2)
    (q := fun s => dirQ t u q β' g' lam' false s.1) (fun s a => by
      rw [sum_map]
      obtain ⟨i | ⟨h', a'⟩, k⟩ := s
      · refine (sum_pair (by simp)).trans_le (le_of_eq ?_)
        change markW blkP (2 * t + 1) (2 * u + 1) q (i, false) +
          markW blkP (2 * t + 1) (2 * u + 1) q (i, true) = _
        rw [markW, markW, cntB_blkP, cntB_blkP, ← add_mul, ← Nat.cast_add, ← add_mul, ← add_mul]
        fin_cases i <;> rfl
      · cases a'
        · exact sum_empty.le
        · refine (sum_singleton _ _).trans_le (le_of_eq ?_)
          exact (voteW_eq h').trans (congrArg (voteC _ u q) (cntZ_blkP h')))
    fun s => p (.inr s)
  refine hl.mono (fun F hF => ⟨fun i => ⟨hF.1 i, fun h => hF.2 (.inl (i, h))⟩,
    fun s => hF.2 (.inr s)⟩) (le_of_eq ?_)
  rw [famWt_src, one_mul]

/-! ### The quality of the output -/

/-- The strength of the single locations on a subblock of the test `h`. -/
noncomputable def dirT (t u : ℕ) (q : Bool → ℝ≥0∞) (β g lam : ℝ≥0∞) (m h : Bool) : ℝ≥0∞ :=
  dirQ t u q β g lam m (.inr (h, false)) + dirQ t u q β g lam m (.inr (h, true)) +
    dirQ t u q β g lam m (.inl 0) + dirQ t u q β g lam m (.inl (via h))

variable {x' : Bool → ℕ → ℝ≥0∞} {y : Bool → Bool → ℕ → ℝ≥0∞} {ρ' : ℝ≥0∞}

/-- **The quality of a pair prepared by block teleportation.** -/
theorem repGood_dirBlock (h : RepGood K q x β g lam ρ acc n e) (hg : 1 ≤ g) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ)
    (hy : ∀ m h, ∀ l ≤ j, cTest false m h * (γ * x m l) +
      leafStr (dirT t u q (γ * β) (γ * g) lam m h) l ≤ y m h l)
    (hx : ∀ m h, ∀ l ≤ j, cOut false m * (γ * x m l) +
      leafStr (dirQ t u q (γ * β) (γ * g) lam m (.inl (via h))) l ≤ x' m l)
    (ht : ∀ m h, (decW (y m h) (j + 1)).2.2 ≤ x' m (j + 1))
    (hρ : 12 * ρ ^ (M + 1) + ∑ m, ∑ h, (decW (y m h) (j + 1)).1 ≤ ρ') :
    RepGood (L := DirBL j M t u L) (dirK K) q x'
      (γ * β + ((2 * u + 1) * (2 * t + 1) : ℕ) * q true) (γ * g) (lam + (2 * u + 1 : ℕ) * q false)
        ρ' (dirAcc acc n e) (dirN acc n e) (dirEo acc e) := by
  have hT : ∀ m h k, ∀ l ≤ j, ∑ i ∈ (testSrc false m h k).toFinset,
      srcX (dirQ t u q (γ * β) (γ * g) lam m) (fun l => γ * x m l) i l ≤ y m h l :=
    fun m h k l hl => (sum_testSrc false m h k l).trans_le (hy m h l hl)
  have hO : ∀ m h k, ∀ l ≤ j, ∑ i ∈ (outSrc false m h k).toFinset,
      srcX (dirQ t u q (γ * β) (γ * g) lam m) (fun l => γ * x m l) i l ≤ x' m l :=
    fun m h k l hl => (sum_outSrc false m h k l).trans_le (hx m h l hl)
  have hqz := fun σ s => qi_dirBlock_z (u := u) h hg hγ1 hγ σ s
  have hqx := fun σ => qi_dirBlock_x (u := u) h hγ1 hγ σ (γ * β) (γ * g) lam
  have hacc : ∀ F : DirBL j M t u L → Fault, dirAcc acc n e F = true →
      (∀ i, acc (partGot (fun _ => acc) F F i) = true) ∧
        ∀ m h, (decN m (testN false (inN acc n F) (dirF acc e F) m h)).1 = false := fun F hF => by
    rw [dirAcc, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hF
    exact hF
  refine ⟨fun p => ?_, fun p s => ?_, ?_⟩
  · exact (dom_outN' false false hqx (hT false) (hO false) (ht false) p).mono
      (fun F hF => ⟨(hacc F hF.1).1, (hacc F hF.1).2 false, hF.2⟩) (one_mul _).le
  · exact (dom_outN' false true (fun σ => hqz σ s) (hT true) (hO true) (ht true) p).mono
      (fun F hF => ⟨⟨(hacc F hF.1).1, hF.2.2⟩, (hacc F hF.1).2 true, hF.2.1⟩) (mul_comm _ _).le
  · have hex := covK_parts_exhaust (ι := InPair) (R := fun _ => L) (M := M)
      (B := fun _ => K) (B' := fun l : Addr (j + 1) × DirL t u =>
        parK blkP (fun _ => false) blkMx l.2) (acc := fun _ => acc) (ρ := fun _ => ρ) (q := q)
      fun _ => h.reject
    have hfl : ∀ a : Bool × Bool, CovK (dirK K) q {F : DirBL j M t u L → Fault |
        (∀ i, acc (partGot (fun _ => acc) F F i) = true) ∧
          (decN a.1 (testN false (inN acc n F) (dirF acc e F) a.1 a.2)).1 = true}
            (decW (y a.1 a.2) (j + 1)).1 := by
      rintro ⟨_ | _, h'⟩
      · exact (dom_testN_flag false false h' hqx (hT false h')).mono (fun F hF => hF)
          (one_mul _).le
      · refine (dom_testN_flag false true h' (fun σ => hqz σ fun _ => some ∅) (hT true h')).mono
          (fun F hF => ⟨⟨hF.1, fun y => LPat.match_empty _⟩, hF.2⟩) (le_of_eq ?_)
        rw [prod_congr rfl fun y _ => LPat.wt_empty, prod_const_one, one_mul]
    refine (hex.union (Dom.iUnion hfl)).mono (fun F hF => ?_) (le_trans (le_of_eq ?_) hρ)
    · by_cases h1 : ∀ i, acc (partGot (fun _ => acc) F F i) = true
      · right
        by_contra h2
        refine Bool.false_ne_true (hF.symm.trans ?_)
        rw [dirAcc, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        refine ⟨h1, fun m h => ?_⟩
        by_contra h3
        exact h2 (Set.mem_iUnion.mpr ⟨(m, h), h1, Bool.not_eq_false _ ▸ h3⟩)
      · left
        obtain ⟨i, hi⟩ := not_forall.mp h1
        exact ⟨i, Bool.not_eq_true _ ▸ hi⟩
    · refine congrArg₂ (· + ·) ?_ (Fintype.sum_prod_type _)
      simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Fintype.card_prod,
        Fintype.card_fin]
      norm_num

/-- **The kinds of faults of the circuit.** -/
theorem circK_dirBlock {B : SelectCircuit (Bool × Frame j)}
    {out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q} :
    circK (dirBlock M u B out).toCircuit = dirK (circK B.toCircuit) := by
  refine circK_compose.trans (congrArg (stageK (M := M) _) (funext fun l => ?_))
  exact (circK_transversal _ _ l).trans (congrFun (circK_parCirc _ _) l.2)

end Noise

end BiasedDirect

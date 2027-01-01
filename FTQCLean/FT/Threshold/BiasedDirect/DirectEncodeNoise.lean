/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.DirectEncode
import FTQCLean.FT.Threshold.BiasedDirect.DirectBlockNoise

/-!
# The noise of the circuit simulated with direct parity measurements

Under noise with two kinds of faults (`BiasedDirect.circK`), the locations of `D` with a fault in
the run simulated by `BiasedDirect.directEncode` are locally stochastic
(`BiasedDirect.covK_directTrack`). The errors of a test at one place come from a bad block or a
wrong majority of a parity at this place (`BiasedDirect.exists_slot_bad`,
`BiasedDirect.exists_cell_vote`); they and the errors of the Bell pairs are quasi-independent, and
the general theorem on the simulated noise applies (`FibonacciScheme.dom_track`).

## Main definitions

* `BiasedDirect.encK`: the kinds of faults of the encoded circuit.
* `BiasedDirect.cellQ`: the weights of the errors of a test at one place.

## Main statements

* `BiasedDirect.covK_directTrack`: the simulated noise.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V and Appendix D; P. Aliferis and J. Preskill, *Fibonacci scheme for
fault-tolerant quantum computation*, arXiv:0809.5063, Section IV; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace BiasedDirect

open FibonacciScheme

/-! ### Bell pairs without accepted attempt -/

section Hat

variable {j n : ℕ} {L : Type} {K : L → Bool → Set Fault} {q : Bool → ℝ≥0∞} {x : Bool → ℕ → ℝ≥0∞}
  {β g lam ρ γ : ℝ≥0∞} {acc : (L → Fault) → Bool} {N : (L → Fault) → Bool → Bool → Noise j}
  {e : (L → Fault) → Bool × Addr j → LErr n} {M : ℕ}

/-- The errors of the blocks of a pair, and none if the pair is not accepted. -/
def hatE (acc : (L → Fault) → Bool) (e : (L → Fault) → Bool × Addr j → LErr n) (F : L → Fault)
    (y : Bool × Addr j) : LErr n := if acc F = true then e F y else 0

/-- **The errors of the chosen attempt in the X picture**, and none without accepted attempt. -/
theorem RepGood.hat_x (h : RepGood K q x β g lam ρ acc N e) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (p : Bool → Pat j) :
    CovK (fun l : Fin (M + 1) × L => K l.2) q {F | ∀ h, (p h).Match
      (if acc (got acc F) = true then N (got acc F) false h else 0)}
        (∏ h, (p h).wt fun l => γ * x false l) := by
  by_cases h0 : ∀ h, (p h).Match 0
  · rw [prod_eq_one fun h _ => Pat.wt_eq_one_of_match_zero (h0 h) _]
    exact CovK.one
  · refine (h.first_x hγ1 hγ p).mono (fun F hF => ?_) le_rfl
    by_cases ha : acc (got acc F) = true
    · exact ⟨ha, fun h => by simpa only [ha, ite_true] using hF h⟩
    · refine absurd (fun h => ?_) h0
      have h1 := hF h
      rwa [ite_eq_right ha] at h1

/-- **The errors of the chosen attempt in the Z picture**, and none without accepted attempt. -/
theorem RepGood.hat_z (h : RepGood K q x β g lam ρ acc N e) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (p : Bool → Pat j) (s : Bool × Addr j → LPat n) :
    CovK (fun l : Fin (M + 1) × L => K l.2) q {F |
      (∀ h, (p h).Match (if acc (got acc F) = true then N (got acc F) true h else 0)) ∧
        ∀ y, (s y).Match (hatE acc e (got acc F) y)}
          ((∏ h, (p h).wt fun l => γ * x true l) * ∏ y, (s y).wt (γ * β) (γ * g) lam) := by
  by_cases h0 : (∀ h, (p h).Match 0) ∧ ∀ y, (s y).Match 0
  · rw [prod_eq_one fun h _ => Pat.wt_eq_one_of_match_zero (h0.1 h) _,
      prod_eq_one fun y _ => LPat.wt_of_match_zero (h0.2 y), one_mul]
    exact CovK.one
  · refine (h.first_z hγ1 hγ p s).mono (fun F hF => ?_) le_rfl
    by_cases ha : acc (got acc F) = true
    · refine ⟨ha, fun h => by simpa only [ha, ite_true] using hF.1 h, fun y => ?_⟩
      have h1 := hF.2 y
      rwa [hatE, ite_eq_left ha] at h1
    · refine absurd ⟨fun h => ?_, fun y => ?_⟩ h0
      · have h1 := hF.1 h
        rwa [ite_eq_right ha] at h1
      · have h1 := hF.2 y
        rwa [hatE, ite_eq_right ha] at h1

end Hat

/-! ### The causes of an error of a test -/

section Cell

variable {t u : ℕ} (F : CellL t u → Fault)

/-- **The causes in the Z picture**: one of the slots that matter has a bad block. -/
theorem exists_slot_bad {Q : Type} {op : Op Q} {b s : Bool} (h : active op (!b) s = true)
    {e : Slot → LErr (2 * t + 1)}
    (hs : ((testPos op (!b) s).map fun p => slotErr F e (slotOf op b p)).sum = true) :
    ∃ x ∈ zSlots op b s, Bad cellPar (fun _ => false) F x (e x) := by
  by_contra! hc
  refine Bool.false_ne_true ((List.sum_eq_zero fun y hy => ?_).symm.trans hs)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  obtain ⟨h3, h4⟩ := mem_zSlots h hp
  have h1 : failZ cellPar (fun _ => false) F (slotOf op b p) (e (slotOf op b p)) = 0 :=
    Bool.not_eq_true _ ▸ fun h2 => hc _ h3 (Or.inr (Or.inr h2))
  rw [slotErr, h1, zero_add]
  refine sum_eq_zero fun z _ => ?_
  cases hz : cellPar z (slotOf op b p)
  · exact zero_mul _
  · rw [pre_eq_zero (fun x _ => ?_), mul_zero]
    cases hx : cellPar z x
    · rw [ancZ, hx]
      rfl
    · exact ancZ_eq_zero F (fun hm => hc x (h4 z hz x hx) (Or.inr (Or.inl hm))) z

open scoped Classical in
/-- **The causes in the X picture**: a marked block, or several rounds of the parity with dephasing
faults. -/
theorem exists_cell_vote {z : Bool} (h : voteX cellPar F z = true) :
    ∃ x ∈ actSlots.disjSum {z}, Sum.elim (fun b => Mark cellPar F b)
      (fun z => u + 1 ≤ #{k | Hit cellPar F z k}) x := by
  rcases exists_of_voteX h with ⟨b, hb, hm⟩ | h
  · exact ⟨.inl b, inl_mem_disjSum.mpr (cellPar_mem hb), hm⟩
  · exact ⟨.inr z, inr_mem_disjSum.mpr (mem_singleton_self z), h⟩

end Cell

/-! ### The errors of the sources -/

/-- **The weight of an error of a test at one place**, in the picture `m`. -/
noncomputable def cellQ (t u : ℕ) (q : Bool → ℝ≥0∞) (β g lam : ℝ≥0∞) (m : Bool) : ℝ≥0∞ :=
  bif m then badC t (2 * u + 1) q β g lam 2 + 3 * badC t (2 * u + 1) q β g lam 1
  else (5 * (2 * u + 1) * (2 * t + 1) : ℕ) * q true + voteC (2 * t + 1) u q 3

theorem sum_cntB {X : Type*} [AddCommMonoid X] (f : ℕ → X) :
    ∑ b ∈ actSlots, f (cntB cellPar b) = f 2 + 3 • f 1 := by
  have h : actSlots = {(true, (0, false)), (true, (0, true)), (true, (1, false)),
      (true, (1, true))} := by decide
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    show cntB cellPar (true, (0, false)) = 2 by decide,
    show cntB cellPar (true, (0, true)) = 1 by decide,
    show cntB cellPar (true, (1, false)) = 1 by decide,
    show cntB cellPar (true, (1, true)) = 1 by decide, succ_nsmul, two_nsmul, add_assoc]

/-- The weight of the bad blocks that matter for a test. -/
theorem sum_zSlots_le {Q : Type} (op : Op Q) (b s : Bool) (t r : ℕ) (q : Bool → ℝ≥0∞)
    (β g lam : ℝ≥0∞) : ∑ x ∈ zSlots op b s, badC t r q β g lam (cntB cellPar x) ≤
      badC t r q β g lam 2 + 3 * badC t r q β g lam 1 := by
  rcases zSlots_cases op b s with h | h | ⟨x, h, hx⟩ <;> rw [h]
  · rw [sum_empty]
    exact zero_le
  · rw [sum_cntB, nsmul_eq_mul]
    exact le_rfl
  · have h0 : cntB cellPar x = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun z _ =>
      (hx z).symm ▸ Bool.false_ne_true)
    rw [sum_singleton, h0]
    refine le_add_right ?_
    unfold badC
    gcongr <;> simp

theorem cntZ_cellPar_le : ∀ z, cntZ cellPar z ≤ 3 := by decide

section Noise

variable {Out : Type} (D : Circuit Out) {j M t u : ℕ} {L : Type} {K : L → Bool → Set Fault}
  {q : Bool → ℝ≥0∞} {x : Bool → ℕ → ℝ≥0∞} {β g lam ρ γ : ℝ≥0∞} {acc : (L → Fault) → Bool}
  {n : (L → Fault) → Bool → Bool → Noise j} {e : (L → Fault) → Bool × Addr j → LErr (2 * t + 1)}

/-- **The kinds of faults of the encoded circuit.** -/
def encK (K : L → Bool → Set Fault) : DirEncL D j M t u L → Bool → Set Fault :=
  stageK (M := M) (fun _ : D.L × Bool => K)
    fun l => parK cellPar (fun _ => false) (fun _ => true) l.2

/-- The slots of a place. -/
def atSlot (s : (D.L × Unit) × Addr j) : Slot ↪ (Addr j × D.L) × Slot :=
  ⟨fun b => ((s.2, s.1.1), b), fun _ _ h => (Prod.ext_iff.mp h).2⟩

/-- The slots and the parities of a place. -/
def atSlotX (s : (D.L × Unit) × Addr j) :
    Slot ⊕ Bool ↪ ((Addr j × D.L) × Slot) ⊕ ((Addr j × D.L) × Bool) :=
  ⟨Sum.map (fun b => ((s.2, s.1.1), b)) fun z => ((s.2, s.1.1), z),
    Sum.map_injective.mpr ⟨fun _ _ h => (Prod.ext_iff.mp h).2, fun _ _ h => (Prod.ext_iff.mp h).2⟩⟩

theorem famWt_errSrc (z : ℕ → ℝ≥0∞) (v : Unit → ℕ → ℝ≥0∞) (p : ErrSrc D Unit → Pat j)
    (h0 : ∀ u : D.Q, (p (.inl (.inl u))).Match 0) : famWt (errSrcStr D z v) p =
      (∏ i : D.L × Bool, ∏ h, (p (.inl (.inr (i, h)))).wt z) *
        ∏ s : D.L × Unit, (p (.inr s)).wt (v s.2) := by
  rw [famWt, Fintype.prod_sum_type, Fintype.prod_sum_type,
    prod_eq_one fun u _ => Pat.wt_eq_one_of_match_zero (h0 u) _, one_mul]
  exact congrArg (· * _) (Fintype.prod_prod_type fun s : (D.L × Bool) × Bool =>
    (p (.inl (.inr s))).wt z)

/-- The errors of the tests at the places, without errors from Bell pairs that are not accepted. -/
noncomputable def hatV (acc : (L → Fault) → Bool)
    (e : (L → Fault) → Bool × Addr j → LErr (2 * t + 1)) (F : DirEncL D j M t u L → Fault)
    (m : Bool) (l : D.L) (s : Bool) (_ : Unit) : Noise j :=
  leafN (cellBit D (fun x => F (Sum.inr x)) (encE D acc (hatE acc e) F) m l s)

/-- The errors of the tests whose Bell pairs are accepted. -/
theorem cellBit_hatE (F : DirEncL D j M t u L → Fault) (m : Bool) (l : D.L) (s : Bool)
    (ha : ∀ i h, Sum.inr (i, h) ∈ testBlk (cellAt D l) (D.basis l ^^ m) s →
      acc (partGot (fun _ => acc) F F i) = true) :
    cellBit D (fun x => F (Sum.inr x)) (encE D acc e F) m l s =
      cellBit D (fun x => F (Sum.inr x)) (encE D acc (hatE acc e) F) m l s := by
  funext a
  cases m
  · rfl
  rw [cellBit, cellBit]
  refine congrArg (active _ _ _ && ·) (congrArg List.sum (List.map_congr_left fun p hp => ?_))
  have h1 : encE D acc e F ((a, l), slotOf (cellAt D l).2.1 (D.basis l) p) =
      encE D acc (hatE acc e) F ((a, l), slotOf (cellAt D l).2.1 (D.basis l) p) := by
    by_cases hr : ∃ y, encSlot D y = ((a, l), slotOf (cellAt D l).2.1 (D.basis l) p)
    · obtain ⟨⟨i, h, a'⟩, hy⟩ := hr
      have h2 := Prod.ext_iff.mp hy
      have h3 := blkAt_of_homeOf D hp (v := (i, h))
        (Prod.ext (Prod.ext_iff.mp h2.1).2 h2.2)
      have h4 := ha i h (by
        rw [testBlk_eq_map]
        exact List.mem_map.mpr ⟨p, hp, h3⟩)
      rw [← hy, encE, encE, stageE, stageE, (encSlot_injective D).extend_apply,
        (encSlot_injective D).extend_apply]
      exact (ite_eq_left h4).symm
    · rw [encE, encE, stageE, stageE]
      exact (Function.extend_apply' _ _ _ hr).trans (Function.extend_apply' _ _ _ hr).symm
  rw [slotErr, slotErr, h1]

/-- **The errors of the sources in the Z picture.** -/
theorem covK_sources_z (h : RepGood K q x β g lam ρ acc n e) (hg : 1 ≤ g) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (s : D.L → Bool) (p : ErrSrc D Unit → Pat j) :
    CovK (encK D K) q {F : DirEncL D j M t u L → Fault | ∀ c, (p c).Match (errSrcN D
      (fun F i => acc (partGot (fun _ => acc) F F i)) (fun F i => n (partGot (fun _ => acc) F F i))
        (hatV D acc e) F true s c)}
      (famWt (errSrcStr D (fun l => γ * x true l) fun _ =>
        leafStr (cellQ t u q (γ * β) (γ * g) lam true)) p) := by
  by_cases h0 : ∀ u : D.Q, (p (.inl (.inl u))).Match 0
  swap
  · exact CovK.empty.mono (fun F hF => h0 fun u => hF (.inl (.inl u))) le_rfl
  have hb := stage_base_ev (B := fun _ : D.L × Bool => K)
    (B' := fun l : (Addr j × D.L) × CellL t u =>
      parK cellPar (fun _ => false) (fun _ => true) l.2) (q := q)
    (acc := fun _ => acc) (e := fun _ => hatE acc e) (bs := encSlot D) (M := M)
    (encSlot_injective D)
    (Ev := fun i => {G | ∀ h, (p (.inl (.inr (i, h)))).Match
      (if acc G = true then n G true h else 0)})
    (v := fun i => ∏ h, (p (.inl (.inr (i, h)))).wt fun l => γ * x true l)
    (β₀ := fun _ => γ * β) (g₀ := fun _ => γ * g) (l₀ := fun _ => lam)
    (W := fun _ s => s.wt (γ * β) (γ * g) lam)
    (fun i s => h.hat_z hγ1 hγ (fun h => p (.inl (.inr (i, h)))) s) (fun _ _ _ => le_rfl)
    fun _ s hs => (LPat.wt_of_match_zero hs).ge
  have ha := stage_atoms_z (P := cellPar) (fr := fun _ => false) (mxd := fun _ => true)
    (F := fun (F : DirEncL D j M t u L → Fault) l => F (.inr l)) (E := encE D acc (hatE acc e))
    (βf := fun _ => γ * β) (gf := fun _ => γ * g) (lf := fun _ => lam)
    (fun _ => one_le_mul hγ1 hg) hb fun _ => some ∅
  have hl := dom_leaves ha
    (V := fun F (c : D.L × Unit) a =>
      cellBit D (fun x => F (.inr x)) (encE D acc (hatE acc e) F) true c.1 (s c.1) a)
    (fun c => (zSlots (cellAt D c.1.1).2.1 (D.basis c.1.1) (s c.1.1)).map (atSlot D c))
    (fun c c' hc => by
      rw [disjoint_left]
      intro y hy hy'
      obtain ⟨b, -, rfl⟩ := mem_map.mp hy
      obtain ⟨b', -, hb⟩ := mem_map.mp hy'
      have h1 := Prod.ext_iff.mp (Prod.ext_iff.mp hb).1
      exact hc (Prod.ext (Prod.ext h1.2.symm rfl) h1.1.symm))
    (fun F _ c a hV => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hV
      rw [Bool.xor_true] at h1
      change ((testPos _ (D.basis c.1 ^^ true) _).map _).sum = true at h2
      rw [Bool.xor_true] at h2
      obtain ⟨b, hb, h3⟩ := exists_slot_bad _ h1 h2
      exact ⟨((a, c.1), b), mem_map_of_mem (atSlot D (c, a)) hb, rfl, h3⟩)
    (q := fun _ => cellQ t u q (γ * β) (γ * g) lam true) (fun c a => by
      rw [sum_map]
      exact (sum_congr rfl fun b _ => badW_eq b).trans_le (sum_zSlots_le _ _ _ _ _ _ _ _ _))
    fun c => p (.inr c)
  refine hl.mono (fun F hF => ⟨⟨fun i h => hF (.inl (.inr (i, h))), fun y hy => ?_⟩,
    fun c => hF (.inr c)⟩) (le_of_eq ?_)
  · exact LPat.match_empty _
  · rw [famWt_errSrc D _ _ p h0]
    simp only [ite_true, prod_const_one, mul_one]

open scoped Classical in
/-- **The errors of the sources in the X picture.** -/
theorem covK_sources_x (h : RepGood K q x β g lam ρ acc n e) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (β' g' lam' : ℝ≥0∞) (s : D.L → Bool)
    (p : ErrSrc D Unit → Pat j) :
    CovK (encK D K) q {F : DirEncL D j M t u L → Fault | ∀ c, (p c).Match (errSrcN D
      (fun F i => acc (partGot (fun _ => acc) F F i)) (fun F i => n (partGot (fun _ => acc) F F i))
        (hatV D acc e) F false s c)}
      (famWt (errSrcStr D (fun l => γ * x false l) fun _ =>
        leafStr (cellQ t u q β' g' lam' false)) p) := by
  by_cases h0 : ∀ u : D.Q, (p (.inl (.inl u))).Match 0
  swap
  · exact CovK.empty.mono (fun F hF => h0 fun u => hF (.inl (.inl u))) le_rfl
  have hb := stage_base_x_ev (B := fun _ : D.L × Bool => K)
    (B' := fun l : (Addr j × D.L) × CellL t u =>
      parK cellPar (fun _ => false) (fun _ => true) l.2) (q := q) (M := M)
    (Ev := fun i => {F | ∀ h, (p (.inl (.inr (i, h)))).Match
      (if acc (got acc F) = true then n (got acc F) false h else 0)})
    (v := fun i => ∏ h, (p (.inl (.inr (i, h)))).wt fun l => γ * x false l)
    (fun i => h.hat_x hγ1 hγ fun h => p (.inl (.inr (i, h))))
  have ha := stage_atoms_x (P := cellPar) (fr := fun _ => false) (mxd := fun _ => true)
    (F := fun (F : DirEncL D j M t u L → Fault) l => F (.inr l)) hb (u + 1)
  have hl := dom_leaves ha
    (V := fun F (c : D.L × Unit) a =>
      cellBit D (fun x => F (.inr x)) (encE D acc (hatE acc e) F) false c.1 (s c.1) a)
    (fun c => (actSlots.disjSum {parLab (cellAt D c.1.1).2.1 (D.basis c.1.1) (s c.1.1)}).map
      (atSlotX D c))
    (fun c c' hc => by
      rw [disjoint_left]
      intro y hy hy'
      obtain ⟨b, -, rfl⟩ := mem_map.mp hy
      obtain ⟨b', -, hb⟩ := mem_map.mp hy'
      have h1 : ((c'.2, c'.1.1) : Addr j × D.L) = (c.2, c.1.1) := by
        rcases b with b | b <;> rcases b' with b' | b'
        · exact (Prod.ext_iff.mp (Sum.inl.inj hb)).1
        · exact absurd hb.symm Sum.inl_ne_inr
        · exact absurd hb Sum.inl_ne_inr
        · exact (Prod.ext_iff.mp (Sum.inr.inj hb)).1
      have h2 := Prod.ext_iff.mp h1
      exact hc (Prod.ext (Prod.ext h2.2.symm rfl) h2.1.symm))
    (fun F _ c a hV => by
      obtain ⟨b, hb, h3⟩ := exists_cell_vote _ (Bool.and_eq_true_iff.mp hV).2
      refine ⟨atSlotX D (c, a) b, mem_map_of_mem _ hb, ?_⟩
      rcases b with b | b
      · exact h3
      · exact h3)
    (q := fun _ => cellQ t u q β' g' lam' false) (fun c a => by
      rw [sum_map, sum_disjSum, sum_singleton]
      refine add_le_add ?_ ?_
      · change ∑ b ∈ actSlots, markW cellPar (2 * t + 1) (2 * u + 1) q b ≤ _
        refine (sum_cntB fun c => ((c * (2 * u + 1) * (2 * t + 1) : ℕ) : ℝ≥0∞) * q true).trans_le
          (le_of_eq ?_)
        rw [nsmul_eq_mul]
        push_cast
        ring
      · change voteW cellPar (2 * t + 1) (2 * u + 1) q (u + 1) _ ≤ _
        rw [voteW_eq, voteC, voteC]
        gcongr
        exact cntZ_cellPar_le _)
    fun c => p (.inr c)
  refine hl.mono (fun F hF => ⟨fun i h => hF (.inl (.inr (i, h))), fun c => hF (.inr c)⟩)
    (le_of_eq ?_)
  rw [famWt_errSrc D _ _ p h0]

/-- **Bell pairs without accepted attempt**, different ones for the locations of `S`. -/
theorem covK_exhausted (h : CovK K q {F | acc F = false} ρ) (i : D.L → D.L × Bool) (S : Finset D.L)
    (hi : Set.InjOn i S) : CovK (encK D K) q {F : DirEncL D j M t u L → Fault | ∀ l ∈ S,
      acc (partGot (fun _ => acc) F F (i l)) = false} ((ρ ^ (M + 1)) ^ #S) := by
  refine (CovK.iInter_regions (V := Fault) (q := q) (L := DirEncL D j M t u L) (ι := S)
    (B := encK D K) (R := fun _ => Fin (M + 1) × L) (fun l a => Sum.inl ⟨i l, a⟩)
    (fun l => Sum.inl_injective.comp (sigma_mk_injective
      (β := fun _ : D.L × Bool => Fin (M + 1) × L)))
    (fun l l' a b hab => Subtype.ext (hi l.property l'.property
      (congrArg Sigma.fst (Sum.inl.inj hab))))
    fun _ => covK_exhaust (M := M) h).mono (fun F hF l => hF l l.property) (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_coe]

/-- **The noise of the circuit simulated by the encoded circuit**: the locations of `D` with a fault
are locally stochastic. -/
theorem covK_directTrack {δ : ℝ≥0∞} (h : RepGood K q x β g lam ρ acc n e) (hg : 1 ≤ g)
    (hγ1 : 1 ≤ γ) (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ)
    (hx : ∀ m, (decW (testStr (fun l => γ * x m l) fun _ : Unit =>
      leafStr (cellQ t u q (γ * β) (γ * g) lam m)) j).2.1 +
        (decW (testStr (fun l => γ * x m l) fun _ : Unit =>
          leafStr (cellQ t u q (γ * β) (γ * g) lam m)) j).2.2 ≤ δ ^ 4)
    (hρ : ρ ^ (M + 1) ≤ δ ^ 4) (hδ : δ ≤ 1) (S : Finset D.L) :
    CovK (encK D K) q {F : DirEncL D j M t u L → Fault | ∀ l ∈ S, trackF D (errAt D
      (fun i => n (partGot (fun _ => acc) F F i)) fun m l s =>
        leafN (cellBit D (fun x => F (Sum.inr x)) (encE D acc e F) m l s)) l ≠ 0}
        ((8 * δ) ^ #S) := by
  refine dom_track D (ok := fun F i => acc (partGot (fun _ => acc) F F i))
    (N := fun F i => n (partGot (fun _ => acc) F F i)) (V := hatV D acc e)
    (z := fun m l => γ * x m l)
    (v := fun m _ => leafStr (cellQ t u q (γ * β) (γ * g) lam m)) (fun F m l s ha => ?_)
    (fun m s p => ?_) (fun i S hi => covK_exhausted D h.reject i S hi) hx hρ hδ S
  · rw [Fintype.sum_unique, hatV]
    exact congrArg leafN (cellBit_hatE D F m l s ha)
  · cases m
    · exact covK_sources_x D h hγ1 hγ _ _ _ s p
    · exact covK_sources_z D h hg hγ1 hγ s p

end Noise

end BiasedDirect

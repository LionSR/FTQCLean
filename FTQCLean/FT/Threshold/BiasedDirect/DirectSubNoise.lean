/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.DirectBlockNoise
import FTQCLean.FT.Threshold.BiasedDirect.DirectSub

/-!
# The errors of subblock teleportation by parity measurements

The error of a decoded record of `BiasedDirect.dirSub` needs a bad block in the Z picture, and a
marked block or a majority of wrong rounds in the X picture. Hence the analysis of the subblock
teleportation of the Fibonacci scheme applies (`FibonacciScheme.dom_subOutN`).

## Main statements

* `BiasedDirect.repGood_dirSub`: the quality of the output from that of the inputs.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V and Appendix D; P. Aliferis and J. Preskill, *Fibonacci scheme for
fault-tolerant quantum computation*, arXiv:0809.5063, Section IV; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset WeightedCover
open scoped ENNReal

namespace BiasedDirect

open CSSTower FibonacciScheme

/-! ### Causes -/

/-- The measured blocks that cause an error of the record. -/
def causeS (s : Bool) : Finset (Fin 3) := bif s then {0, 1} else ∅

/-- The marks and the parity that cause an error of the record in the X picture. -/
def causeT (s : Bool) : Finset (Fin 3 ⊕ Unit) := bif s then {.inl 0, .inl 1, .inr ()} else ∅

theorem causeS_disjoint : ∀ s s', s ≠ s' → Disjoint (causeS s) (causeS s') := by decide

theorem causeT_disjoint : ∀ s s', s ≠ s' → Disjoint (causeT s) (causeT s') := by decide

section Causes

variable {t u : ℕ} (F : DirS t u → Fault) (e : Fin 3 → LErr (2 * t + 1))

/-- **The causes in the Z picture.** -/
theorem exists_causeS (h : subErr F e = true) :
    ∃ b ∈ causeS true, subMx b = true ∧ Bad subP (fun _ => false) F b (e b) := by
  by_contra! hc
  have h0 : ¬Bad subP (fun _ => false) F 0 (e 0) := hc 0 (by decide) rfl
  have h1 : ¬Bad subP (fun _ => false) F 1 (e 1) := hc 1 (by decide) rfl
  have h2 : ∀ b, ¬Bad subP (fun _ => false) F b (e b) →
      failZ subP (fun _ => false) F b (e b) = 0 := fun b hb =>
    (Bool.not_eq_true _).mp fun h => hb (Or.inr (Or.inr h))
  refine Bool.false_ne_true (Eq.trans (Eq.symm ?_) h)
  rw [subErr, h2 0 h0, h2 1 h1, ancZ_eq_zero F fun hm => h0 (Or.inr (Or.inl hm))]
  rfl

open scoped Classical in
/-- **The causes in the X picture.** -/
theorem exists_causeT (h : voteX subP F () = true) :
    ∃ b ∈ causeT true, Sum.elim (fun b => Mark subP F b)
      (fun z => u + 1 ≤ #{k | Hit subP F z k}) b := by
  rcases exists_of_voteX h with ⟨b, hz, hb⟩ | h1
  · have h2 : ∀ b, subP () b = true → Sum.inl b ∈ causeT true := by decide
    exact ⟨.inl b, h2 b hz, hb⟩
  · exact ⟨.inr (), by decide, h1⟩

end Causes

/-! ### The strengths -/

/-- **The strengths of the errors made by the stage**: `bad` is that of the two measured blocks in
the Z picture. -/
noncomputable def subQ (t u : ℕ) (q : Bool → ℝ≥0∞) (bad : ℝ≥0∞) (m s : Bool) : ℝ≥0∞ :=
  bif s then (bif m then bad else
    (2 * ((2 * u + 1) * (2 * t + 1)) : ℕ) * q true + voteC (2 * t + 1) u q 2) else 0

theorem cntB_subP : ∀ b : Fin 3, cntB subP b = bif b == 2 then 0 else 1 := by decide

theorem cntZ_subP : cntZ subP () = 2 := by decide

section Noise

variable {j M t u : ℕ} {P : SelectCircuit (Bool × Frame (j + 1))}
  {B : SelectCircuit (Bool × Frame j)} {KP : P.L → Bool → Set Fault} {KB : B.L → Bool → Set Fault}
  {aP : (P.L → Fault) → Bool} {aB : (B.L → Fault) → Bool}
  {nP : (P.L → Fault) → Bool → Bool → Noise (j + 1)} {nB : (B.L → Fault) → Bool → Bool → Noise j}
  {eP : (P.L → Fault) → Bool × Addr (j + 1) → LErr (2 * t + 1)}
  {eB : (B.L → Fault) → Bool × Addr j → LErr (2 * t + 1)} {q : Bool → ℝ≥0∞}
  {xP x : Bool → ℕ → ℝ≥0∞} {βP gP lP ρP β g lam ρ γP γ : ℝ≥0∞}

/-- The kinds of faults of the inputs. -/
def subK (KP : P.L → Bool → Set Fault) (KB : B.L → Bool → Set Fault) :
    ∀ i : SubIn, (subPart P B i).L → Bool → Set Fault
  | .inl _ => KP
  | .inr _ => KB

/-- **The kinds of faults of the stage.** -/
def dirSubK (KP : P.L → Bool → Set Fault) (KB : B.L → Bool → Set Fault) :
    DirSL M t u P B → Bool → Set Fault :=
  stageK (M := M) (subK KP KB) fun l => parK subP (fun _ => false) subMx l.2

theorem subLeaf_ext (s s' : ((Bool × Fin 4) × Bool) × Addr j)
    (h1 : (s.1.1.1, Addr.cons s.1.1.2 s.2) = (s'.1.1.1, Addr.cons s'.1.1.2 s'.2))
    (h2 : s.1.2 = s'.1.2) : s = s' := by
  obtain ⟨h3, h4⟩ := Prod.ext_iff.mp h1
  obtain ⟨h5, h6⟩ := cons_ext h4
  exact Prod.ext (Prod.ext (Prod.ext h3 h5) h2) h6

/-- The weight of the two measured blocks in the Z picture. -/
noncomputable def subBad (t u : ℕ) (q : Bool → ℝ≥0∞) (βP gP lP β g lam : ℝ≥0∞) : ℝ≥0∞ :=
  badC t (2 * u + 1) q βP gP lP 1 + badC t (2 * u + 1) q β g lam 1

/-- **The sources in the Z picture**, together with the errors of the blocks of the output. -/
theorem qi_dirSub_z (hP : RepGood KP q xP βP gP lP ρP aP nP eP)
    (hB : RepGood KB q x β g lam ρ aB nB eB) (hgP : 1 ≤ gP) (hg : 1 ≤ g) (hP1 : 1 ≤ γP)
    (hPγ : ∑ k ∈ range (M + 1), ρP ^ k ≤ γP) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (s : Bool × Addr (j + 1) → LPat (2 * t + 1))
    (τ : Bool → Bool) :
    QI (Sites fun c : DirSL M t u P B × Bool =>
        {F : DirSL M t u P B → Fault | F c.1 ∈ dirSubK KP KB c.1 c.2}) (fun S => ∏ c ∈ S, q c.2)
      ((∏ y, (s y).wt (γ * β) (γ * g) lam) * ∏ h, bif τ h then γP * xP true (j + 1) else 1)
      (({F | ∀ i, subA aP aB i (partGot (subA aP aB) F F i) = true} ∩
        {F | ∀ y, (s y).Match (dirSubEo aP aB eP eB F y)}) ∩
          {F | ∀ h, τ h = true → (subPre aP aB nP F true h).top = true})
      (fun F => subS true τ (subPre aP aB nP F) (subFresh aP aB nB F) (dirSubF aP aB eP eB F))
        (subX (subQ t u q (subBad t u q (γP * βP) (γP * gP) lP (γ * β) (γ * g) lam) true)
          (fun l => γP * xP true l) fun l => γ * x true l) := by
  refine qi_subS true (n := fun F => subPre aP aB nP F) (N := fun F => subFresh aP aB nB F)
    (Fl := fun F => dirSubF aP aB eP eB F) (zP := fun l => γP * xP true l) (fun Q pl => ?_) τ
  let s' : (Bool × Addr (j + 1)) × Fin 3 → LPat (2 * t + 1) := fun y => s y.1
  have hb := stage_base (B := subK KP KB)
    (B' := fun l : (Bool × Addr (j + 1)) × DirS t u => parK subP (fun _ => false) subMx l.2)
    (q := q) (acc := subA aP aB) (e := subE eP eB) (bs := subSlot) (M := M) subSlot_injective
    (Ev := fun i => {G | ∀ h, (Q i h).Match (subN nP nB i G true h)})
    (v := fun i => ∏ h, (Q i h).wt (Sum.elim (fun _ l => γP * xP true l)
      (fun _ l => γ * x true l) i))
    (β₀ := Sum.elim (fun _ => γP * βP) fun _ => γ * β)
    (g₀ := Sum.elim (fun _ => γP * gP) fun _ => γ * g) (l₀ := Sum.elim (fun _ => lP) fun _ => lam)
    (W := fun y s => s.wt (bif y.2 == 0 then γP * βP else γ * β)
      (bif y.2 == 0 then γP * gP else γ * g) (bif y.2 == 0 then lP else lam))
    (fun i s => by
      rcases i with i | i
      · exact hP.first_z hP1 hPγ (fun h => Q (.inl i) h) s
      · exact hB.first_z hγ1 hγ (fun h => Q (.inr i) h) s) (fun i y s => by
      rcases i with i | i
      · exact le_rfl
      · obtain ⟨a, y⟩ := y
        cases a <;> exact le_rfl)
    fun _ s hs => (LPat.wt_of_match_zero hs).ge
  have ha := stage_atoms_z (P := subP) (fr := fun _ => false) (mxd := subMx)
    (F := fun (F : DirSL M t u P B → Fault) l => F (.inr l)) (E := dirSubE aP aB eP eB)
    (βf := fun y => bif y.2 == 0 then γP * βP else γ * β)
    (gf := fun y => bif y.2 == 0 then γP * gP else γ * g)
    (lf := fun y => bif y.2 == 0 then lP else lam) (fun y => by
      cases y.2 == 0
      · exact one_le_mul hγ1 hg
      · exact one_le_mul hP1 hgP) hb s'
  have hl := dom_leaves ha
    (V := fun F (s : (Bool × Fin 4) × Bool) a => subLeaf true (dirSubF aP aB eP eB F) s a)
    (fun s => (causeS s.1.2).map (atZ (s.1.1.1, Addr.cons s.1.1.2 s.2)))
    (causes_disjoint (ty := fun s : ((Bool × Fin 4) × Bool) × Addr j => s.1.2)
      (pl := fun s => (s.1.1.1, Addr.cons s.1.1.2 s.2)) subLeaf_ext atZ_eq causeS_disjoint)
    (fun F _ s a hV => by
      obtain ⟨i, _ | _⟩ := s
      · exact absurd hV Bool.false_ne_true
      · obtain ⟨b, h1, h2⟩ := exists_causeS (fun l => F (.inr ((i.1, Addr.cons i.2 a), l)))
          (fun b => dirSubE aP aB eP eB F ((i.1, Addr.cons i.2 a), b)) hV
        exact ⟨((i.1, Addr.cons i.2 a), b), mem_map_of_mem _ h1, h2⟩)
    (q := fun s => subQ t u q (subBad t u q (γP * βP) (γP * gP) lP (γ * β) (γ * g) lam) true s.2)
    (fun s a => by
      rw [sum_map]
      obtain ⟨i, _ | _⟩ := s
      · exact sum_empty.le
      · refine (sum_pair (by decide)).trans_le (le_of_eq ?_)
        refine congrArg₂ (· + ·) ((badW_eq (0 : Fin 3)).trans ?_)
          ((badW_eq (1 : Fin 3)).trans ?_)
        · rw [cntB_subP]
          rfl
        · rw [cntB_subP]
          rfl) pl
  refine hl.mono (fun F hF => ⟨⟨fun i => ⟨hF.1.1 i, ?_⟩, fun y hy => ?_⟩, hF.2.2⟩) (le_of_eq ?_)
  · rcases i with ⟨⟩ | i
    · exact hF.2.1.1
    · exact hF.2.1.2 i
  · obtain ⟨y, b⟩ := y
    have h1 : ∀ b, subMx b = false → b = 2 := by decide
    obtain rfl := h1 b hy
    exact hF.1.2 y
  · rw [← mul_assoc]
    refine congrArg (· * _) ((mul_comm _ _).trans (congrArg (· * _) ?_))
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun y _ => ?_
    rw [Fin.prod_univ_three]
    refine Eq.trans (b := 1 * 1 * _) ?_ ((congrArg (· * _) (one_mul 1)).trans (one_mul _))
    refine congrArg (1 * 1 * ·) ?_
    change LPat.wt (γ * β + markW subP (2 * t + 1) (2 * u + 1) q 2) (γ * g)
      (lam + flipW subP (fun _ => false) (2 * u + 1) q 2 false) (s y) = _
    rw [markW, flipW, cntF, cntB_subP]
    simp

open scoped Classical in
/-- **The sources in the X picture.** -/
theorem qi_dirSub_x (hP : RepGood KP q xP βP gP lP ρP aP nP eP)
    (hB : RepGood KB q x β g lam ρ aB nB eB) (hP1 : 1 ≤ γP)
    (hPγ : ∑ k ∈ range (M + 1), ρP ^ k ≤ γP) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (bad : ℝ≥0∞) (τ : Bool → Bool) :
    QI (Sites fun c : DirSL M t u P B × Bool =>
        {F : DirSL M t u P B → Fault | F c.1 ∈ dirSubK KP KB c.1 c.2}) (fun S => ∏ c ∈ S, q c.2)
      (1 * ∏ h, bif τ h then γP * xP false (j + 1) else 1)
      ({F | ∀ i, subA aP aB i (partGot (subA aP aB) F F i) = true} ∩
          {F | ∀ h, τ h = true → (subPre aP aB nP F false h).top = true})
      (fun F => subS false τ (subPre aP aB nP F) (subFresh aP aB nB F) (dirSubF aP aB eP eB F))
        (subX (subQ t u q bad false) (fun l => γP * xP false l) fun l => γ * x false l) := by
  refine qi_subS false (n := fun F => subPre aP aB nP F) (N := fun F => subFresh aP aB nB F)
    (Fl := fun F => dirSubF aP aB eP eB F) (zP := fun l => γP * xP false l) (fun Q pl => ?_) τ
  have hb := stage_base_x (B := subK KP KB)
    (B' := fun l : (Bool × Addr (j + 1)) × DirS t u => parK subP (fun _ => false) subMx l.2)
    (q := q) (acc := subA aP aB) (M := M)
    (Ev := fun i => {G | ∀ h, (Q i h).Match (subN nP nB i G false h)})
    (v := fun i => ∏ h, (Q i h).wt (Sum.elim (fun _ l => γP * xP false l)
      (fun _ l => γ * x false l) i))
    (fun i => by
      rcases i with i | i
      · exact hP.first_x hP1 hPγ fun h => Q (.inl i) h
      · exact hB.first_x hγ1 hγ fun h => Q (.inr i) h)
  have ha := stage_atoms_x (P := subP) (fr := fun _ => false) (mxd := subMx)
    (F := fun (F : DirSL M t u P B → Fault) l => F (.inr l)) hb (u + 1)
  have hl := dom_leaves ha
    (V := fun F (s : (Bool × Fin 4) × Bool) a => subLeaf false (dirSubF aP aB eP eB F) s a)
    (fun s => (causeT s.1.2).map (atX (s.1.1.1, Addr.cons s.1.1.2 s.2)))
    (causes_disjoint (ty := fun s : ((Bool × Fin 4) × Bool) × Addr j => s.1.2)
      (pl := fun s => (s.1.1.1, Addr.cons s.1.1.2 s.2)) subLeaf_ext atX_eq causeT_disjoint)
    (fun F _ s a hV => by
      obtain ⟨i, _ | _⟩ := s
      · exact absurd hV Bool.false_ne_true
      · obtain ⟨b, h1, h2⟩ := exists_causeT (fun l => F (.inr ((i.1, Addr.cons i.2 a), l))) hV
        refine ⟨atX (i.1, Addr.cons i.2 a) b, mem_map_of_mem _ h1, ?_⟩
        rcases b with b | b
        · exact h2
        · exact h2)
    (q := fun s => subQ t u q bad false s.2) (fun s a => by
      rw [sum_map]
      obtain ⟨i, _ | _⟩ := s
      · exact sum_empty.le
      · refine (sum_insert (by decide)).trans_le ?_
        refine (congrArg (_ + ·) (sum_pair (by decide))).trans_le (le_of_eq ?_)
        rw [← add_assoc]
        refine congrArg₂ (· + ·) ?_
          ((voteW_eq ()).trans (congrArg (voteC _ u q) cntZ_subP))
        change markW subP (2 * t + 1) (2 * u + 1) q 0 +
          markW subP (2 * t + 1) (2 * u + 1) q 1 = _
        rw [markW, markW, cntB_subP, cntB_subP, ← add_mul, ← Nat.cast_add]
        refine congrArg (fun c : ℕ => (c : ℝ≥0∞) * q true) ?_
        change 1 * (2 * u + 1) * (2 * t + 1) + 1 * (2 * u + 1) * (2 * t + 1) = _
        ring) pl
  refine hl.mono (fun F hF => ⟨fun i => ⟨hF.1 i, ?_⟩, hF.2.2⟩) (le_of_eq (one_mul _).symm)
  rcases i with ⟨⟩ | i
  · exact hF.2.1.1
  · exact hF.2.1.2 i

/-! ### The quality of the output -/

variable {x' y : Bool → ℕ → ℝ≥0∞} {ρ' : ℝ≥0∞}

/-- **The quality of a pair after subblock teleportation.** -/
theorem repGood_dirSub (hP : RepGood KP q xP βP gP lP ρP aP nP eP)
    (hB : RepGood KB q x β g lam ρ aB nB eB) (hgP : 1 ≤ gP) (hg : 1 ≤ g) (hP1 : 1 ≤ γP)
    (hPγ : ∑ k ∈ range (M + 1), ρP ^ k ≤ γP) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ)
    (hy : ∀ m, ∀ l ≤ j, γP * xP m l + γ * x m l + leafStr (subQ t u q
      (subBad t u q (γP * βP) (γP * gP) lP (γ * β) (γ * g) lam) m true) l ≤ y m l)
    (hx : ∀ m, ∀ l < j, γ * x m l ≤ x' m l)
    (hj : ∀ m, γ * x m j + (decW (y m) j).2.2 ≤ x' m j)
    (ht : ∀ m, γP * xP m (j + 1) ≤ x' m (j + 1))
    (hρ : ρP ^ (M + 1) + 8 * ρ ^ (M + 1) + ∑ m, 8 * (decW (y m) j).1 ≤ ρ') :
    RepGood (L := DirSL M t u P B) (dirSubK KP KB) q x' (γ * β) (γ * g) lam ρ'
      (dirSubAcc aP aB nP nB eP eB) (dirSubN aP aB nP nB eP eB) (dirSubEo aP aB eP eB) := by
  set bad := subBad t u q (γP * βP) (γP * gP) lP (γ * β) (γ * g) lam with hbad
  have hsum : ∀ m i, ∀ l ≤ j, ∑ s ∈ (subTestSrc i).toFinset,
      subX (subQ t u q bad m) (fun l => γP * xP m l) (fun l => γ * x m l) s l ≤ y m l :=
    fun m i l hl => by
      refine le_trans (le_of_eq ?_) (hy m l hl)
      rw [sum_subTestSrc, show subQ t u q bad m false = 0 from rfl, zero_add]
  have hqz := fun s => qi_dirSub_z (u := u) hP hB hgP hg hP1 hPγ hγ1 hγ s
  have hqx := qi_dirSub_x (u := u) hP hB hP1 hPγ hγ1 hγ bad
  have hacc : ∀ F : DirSL M t u P B → Fault, dirSubAcc aP aB nP nB eP eB F = true →
      (∀ i, subA aP aB i (partGot (subA aP aB) F F i) = true) ∧
        ∀ m h k, (decN m (subTestN (subPre aP aB nP F) (subFresh aP aB nB F)
          (dirSubF aP aB eP eB F) m h k)).1 = false := fun F hF => by
    rw [dirSubAcc, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hF
    exact hF
  refine ⟨fun p => ?_, fun p s => ?_, ?_⟩
  · exact (dom_subOutN false hqx (hsum false) (fun _ => hx false) (fun _ => hj false) (ht false)
      p).mono (fun F hF => ⟨(hacc F hF.1).1, (hacc F hF.1).2 false, hF.2⟩) (one_mul _).le
  · exact (dom_subOutN true (hqz s) (hsum true) (fun _ => hx true) (fun _ => hj true) (ht true)
      p).mono (fun F hF => ⟨⟨(hacc F hF.1).1, hF.2.2⟩, (hacc F hF.1).2 true, hF.2.1⟩)
        (mul_comm _ _).le
  · have hex := covK_parts_exhaust (ι := SubIn) (R := fun i => (subPart P B i).L) (M := M)
      (B := subK KP KB) (B' := fun l : (Bool × Addr (j + 1)) × DirS t u =>
        parK subP (fun _ => false) subMx l.2) (acc := subA aP aB)
      (ρ := Sum.elim (fun _ => ρP) fun _ => ρ) (q := q) fun i => by
        rcases i with i | i
        · exact hP.reject
        · exact hB.reject
    have hfl : ∀ a : Bool × Bool × Fin 4, CovK (dirSubK KP KB) q {F : DirSL M t u P B → Fault |
        (∀ i, subA aP aB i (partGot (subA aP aB) F F i) = true) ∧
          (decN a.1 (subTestN (subPre aP aB nP F) (subFresh aP aB nB F) (dirSubF aP aB eP eB F)
            a.1 a.2.1 a.2.2)).1 = true} (decW (y a.1) j).1 := by
      rintro ⟨_ | _, h', k⟩
      · exact (dom_subTestN_flag false h' k hqx (hsum false)).mono (fun F hF => hF)
          (one_mul _).le
      · refine (dom_subTestN_flag true h' k (hqz fun _ => some ∅) (hsum true)).mono
          (fun F hF => ⟨⟨hF.1, fun y => LPat.match_empty _⟩, hF.2⟩) (le_of_eq ?_)
        rw [prod_congr rfl fun y _ => LPat.wt_empty, prod_const_one, one_mul]
    refine (hex.union (Dom.iUnion hfl)).mono (fun F hF => ?_) (le_trans (le_of_eq ?_) hρ)
    · by_cases h1 : ∀ i, subA aP aB i (partGot (subA aP aB) F F i) = true
      · right
        by_contra h2
        refine Bool.false_ne_true (hF.symm.trans ?_)
        rw [dirSubAcc, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        refine ⟨h1, fun m h k => ?_⟩
        by_contra h3
        exact h2 (Set.mem_iUnion.mpr ⟨(m, h, k), h1, Bool.not_eq_false _ ▸ h3⟩)
      · left
        obtain ⟨i, hi⟩ := not_forall.mp h1
        exact ⟨i, Bool.not_eq_true _ ▸ hi⟩
    · refine congrArg₂ (· + ·) ?_ ?_
      · rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_bool,
          nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
        norm_num
      · rw [Fintype.sum_prod_type]
        simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_fin]
        norm_num

/-- **The kinds of faults of the circuit.** -/
theorem circK_dirSub {oP : (Bool × Addr (j + 1)) × Fin (2 * t + 1) → P.Q}
    {oB : (Bool × Addr j) × Fin (2 * t + 1) → B.Q} :
    circK (dirSub M u P oP B oB).toCircuit = dirSubK (circK P.toCircuit) (circK B.toCircuit) := by
  refine circK_compose.trans (congrArg₂ (stageK (M := M)) (funext fun i => ?_)
    (funext fun l => ?_))
  · rcases i with i | i <;> rfl
  · exact (circK_transversal _ _ l).trans (congrFun (circK_parCirc _ _) l.2)

end Noise

end BiasedDirect

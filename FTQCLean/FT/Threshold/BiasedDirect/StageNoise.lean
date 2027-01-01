/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.StageBits

/-!
# The noise of a stage of parity measurements

For a stage (`BiasedDirect.stage_bits`) the basic events are, in the Z picture, that a measured
block is bad, and in the X picture, that a block is marked and that several rounds of a parity have
a dephasing fault. They are independent of each other and of the errors of the codewords of the
chosen parts (`BiasedDirect.stage_atoms_z`, `BiasedDirect.stage_atoms_x`), because they belong to
different locations.

If every error on a place of a codeword has its causes among such events, and different places have
different causes, then these errors are quasi-independent, with the sum of the weights of the causes
as their strength (`BiasedDirect.dom_leaves`).

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V and Appendix D; P. Aliferis and J. Preskill, *Fibonacci scheme for
fault-tolerant quantum computation*, arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset WeightedCover
open scoped ENNReal

namespace BiasedDirect

open CSSTower FibonacciScheme

/-! ### Errors with causes -/

section Causes

variable {Ω β' X J : Type*} [Fintype J] {B : β' → Set Ω} {w : β' → ℝ≥0∞} {A : Set Ω} {a : ℝ≥0∞}
  {Ev : X → Set Ω} {v : X → ℝ≥0∞} {j : ℕ}

/-- **Errors on the places of codewords with different causes** are quasi-independent: the events
`Ev` are independent on `A`, and an error of the source `s` on the place `a` needs one of the events
of `C (s, a)`. -/
theorem dom_leaves (hatom : ∀ R : Finset X, Dom B w (A ∩ Sites Ev R) (a * ∏ x ∈ R, v x))
    (V : Ω → J → Addr j → Bool) (C : J × Addr j → Finset X)
    (hC : ∀ s s', s ≠ s' → Disjoint (C s) (C s'))
    (hV : ∀ ω ∈ A, ∀ s a, V ω s a = true → ∃ x ∈ C (s, a), ω ∈ Ev x) {q : J → ℝ≥0∞}
    (hq : ∀ s a, ∑ x ∈ C (s, a), v x ≤ q s) (p : J → Pat j) :
    Dom B w (A ∩ {ω | ∀ s, (p s).Match (leafN (V ω s))}) (a * ∏ s, (p s).wt (leafStr (q s))) := by
  classical
  by_cases h : ∃ s, ∀ v, ¬ (p s).Match (leafN v)
  · obtain ⟨s, hs⟩ := h
    exact Dom.empty.mono (fun ω hω => hs _ (hω.2 s)) le_rfl
  · have h' : ∀ s, ∃ S : Finset (Addr j), (p s).wt (leafStr (q s)) = q s ^ #S ∧
        ∀ v, (p s).Match (leafN v) → ∀ a ∈ S, v a = true := fun s =>
      (leaf_cases (q s) (p s)).resolve_right fun hs => h ⟨s, hs⟩
    choose S hS using h'
    have h1 := dom_local_sites (B := B) (w := w) (P := Unit) (X := univ.sigma S)
      (A := A) (a := a) (on := Ev) (q := v) (pt := fun _ _ => Set.univ) (W := fun _ _ => 1)
      (σ := fun x => C (x.val.1, x.val.2)) (fun x t => t.val) (fun x t t' h => Subtype.ext h)
      (fun x y t t' hxy => by
        by_contra hne
        refine disjoint_left.mp (hC (x.val.1, x.val.2) (y.val.1, y.val.2) fun h => hne ?_)
          t.property (hxy ▸ t'.property)
        exact Subtype.ext (Sigma.ext (Prod.ext_iff.mp h).1 (heq_of_eq (Prod.ext_iff.mp h).2)))
      (fun s T => (hatom T).mono (fun ω hω => ⟨hω.1, hω.2.2⟩) (by rw [prod_const_one, one_mul]))
      (E := fun x => {ω | ∃ t ∈ (univ : Finset (C (x.val.1, x.val.2))), ω ∈ Ev t})
      (v := fun x => ∑ t ∈ (univ : Finset (C (x.val.1, x.val.2))), v t)
      (fun x => locDom_site (p₀ := ()) rfl rfl univ)
    refine h1.mono (fun ω hω => ⟨hω.1, fun x => ?_⟩) (mul_le_mul_right ?_ a)
    · obtain ⟨t, ht, h2⟩ := hV ω hω.1 x.val.1 x.val.2
        ((hS x.val.1).2 _ (hω.2 x.val.1) x.val.2 (mem_sigma.mp x.property).2)
      exact ⟨⟨t, ht⟩, mem_univ _, h2⟩
    · calc ∏ x : univ.sigma S, ∑ t ∈ (univ : Finset (C (x.val.1, x.val.2))), v t
          ≤ ∏ x : univ.sigma S, q x.val.1 := prod_le_prod fun x _ =>
            (sum_coe_sort (C (x.val.1, x.val.2)) v).le.trans (hq x.val.1 x.val.2)
        _ = ∏ x ∈ univ.sigma S, q x.1 := prod_coe_sort (univ.sigma S) fun x => q x.1
        _ = ∏ s, (p s).wt (leafStr (q s)) := by
          rw [prod_sigma]
          exact prod_congr rfl fun s _ => (prod_const _).trans (hS s).1.symm

end Causes

/-! ### The basic events of a stage -/

section Atoms

variable {A β κ : Type} [Fintype β] [Fintype κ] {n r t : ℕ} {P : κ → β → Bool}
  {fr mxd : β → Bool} {Ω β' : Type*} {B : β' → Set Ω} {w : β' → ℝ≥0∞} {A' : Set Ω} {a : ℝ≥0∞}
  {q : Bool → ℝ≥0∞}

/-- The sites of the locations of the circuits of parity measurements: a location, and a kind of
faults. -/
def locOn (P : κ → β → Bool) (fr mxd : β → Bool) (F : Ω → A × Lab β κ n r → Fault)
    (c : (A × Lab β κ n r) × Bool) : Set Ω := {ω | F ω c.1 ∈ parK P fr mxd c.1.2 c.2}

/-- The faults at one place. -/
abbrev atP (F : A × Lab β κ n r → Fault) (α : A) : Lab β κ n r → Fault := fun l => F (α, l)

/-- **The basic events in the Z picture**: measured blocks are bad. They are independent of each
other, and of the errors of the other blocks after the parity measurements. -/
theorem stage_atoms_z [Fintype A] {F : Ω → A × Lab β κ (2 * t + 1) r → Fault}
    {E : Ω → A × β → LErr (2 * t + 1)} {βf gf lf : A × β → ℝ≥0∞} (hg : ∀ x, 1 ≤ gf x)
    (hbase : ∀ (s : A × β → LPat (2 * t + 1)) (T : Finset ((A × Lab β κ (2 * t + 1) r) × Bool)),
      Dom B w (A' ∩ ((⋂ x, {ω | (s x).Match (E ω x)}) ∩ Sites (locOn P fr mxd F) T))
        (a * ((∏ x, (s x).wt (βf x) (gf x) (lf x)) * ∏ c ∈ T, q c.2)))
    (s : A × β → LPat (2 * t + 1)) (R : Finset (A × β)) :
    Dom B w ((A' ∩ {ω | ∀ x, mxd x.2 = false →
        (s x).Match (errZ P fr (atP (F ω) x.1) x.2 (E ω x))}) ∩
          Sites (fun x => {ω | mxd x.2 = true ∧ Bad P fr (atP (F ω) x.1) x.2 (E ω x)}) R)
      ((a * ∏ x, if mxd x.2 then 1 else (s x).wt (βf x + markW P (2 * t + 1) r q x.2) (gf x)
        (lf x + flipW P fr r q x.2 false)) *
          ∏ x ∈ R, badW t P fr r q (βf x) (gf x) (lf x) x.2) := by
  classical
  by_cases hR : ∃ x ∈ R, mxd x.2 = false
  · obtain ⟨x, hx, hm⟩ := hR
    refine Dom.empty.mono (fun ω hω => ?_) le_rfl
    exact Bool.false_ne_true (hm.symm.trans (hω.2 x hx).1)
  · have hR' : ∀ x ∈ R, mxd x.2 = true := fun x hx =>
      (Bool.not_eq_false _).mp fun h => hR ⟨x, hx, h⟩
    have hon : ∀ (x : A × β) (y : BSite κ (2 * t + 1) r) (k : Bool) (ω : Ω),
        atP (F ω) x.1 (siteB x.2 y) ∈ parK P fr mxd (siteB x.2 y) k →
          ω ∈ locOn P fr mxd F ((x.1, siteB x.2 y), k) := fun _ _ _ _ h => h
    have h1 := dom_local_sites (B := B) (w := w) (P := LPat (2 * t + 1)) (X := A × β) (A := A')
      (a := a) (on := locOn P fr mxd F) (q := fun c => q c.2)
      (pt := fun x p => {ω | p.Match (E ω x)}) (W := fun x p => p.wt (βf x) (gf x) (lf x))
      (σ := fun _ => BSite κ (2 * t + 1) r × Bool) (fun x y => ((x.1, siteB x.2 y.1), y.2))
      (fun x y y' h => by
        have h2 := Prod.ext_iff.mp h
        exact Prod.ext (siteB_injective (Prod.ext_iff.mp h2.1).2).2 h2.2)
      (fun x x' y y' h => by
        have h2 := Prod.ext_iff.mp (Prod.ext_iff.mp h).1
        exact Prod.ext h2.1 (siteB_injective h2.2).1) hbase
      (E := fun x => if mxd x.2 then (if x ∈ R then {ω | Bad P fr (atP (F ω) x.1) x.2 (E ω x)}
        else Set.univ) else {ω | (s x).Match (errZ P fr (atP (F ω) x.1) x.2 (E ω x))})
      (v := fun x => if mxd x.2 then (if x ∈ R then badW t P fr r q (βf x) (gf x) (lf x) x.2
        else 1) else (s x).wt (βf x + markW P (2 * t + 1) r q x.2) (gf x)
          (lf x + flipW P fr r q x.2 false)) fun x => by
        cases hm : mxd x.2
        · exact locDom_errZ (F := fun ω => atP (F ω) x.1) (hg x) x.2 (hon x) (s x)
        · by_cases hx : x ∈ R
          · simp only [hx, ite_true]
            exact locDom_bad (F := fun ω => atP (F ω) x.1) (hg x) x.2 (hon x)
          · simp only [hx, ite_true, ite_false]
            exact locDom_univ (p₀ := some ∅)
              (Set.eq_univ_of_forall fun ω => LPat.match_empty (E ω x)) LPat.wt_empty
    refine h1.mono (fun ω hω => ⟨hω.1.1, fun x => ?_⟩) (le_of_eq ?_)
    · cases hm : mxd x.2
      · exact hω.1.2 x hm
      · by_cases hx : x ∈ R
        · simp only [hx, ite_true]
          exact (hω.2 x hx).2
        · simp only [hx, ite_true, ite_false]
          exact Set.mem_univ ω
    · rw [mul_assoc]
      refine congrArg (a * ·) ?_
      rw [← prod_ite_mem_eq R, ← prod_mul_distrib]
      refine prod_congr rfl fun x _ => ?_
      by_cases hx : x ∈ R
      · simp [hx, hR' x hx]
      · cases hm : mxd x.2 <;> simp [hx]

open scoped Classical in
/-- **The basic events in the X picture**: a block is marked, and at least `m` rounds of a parity
have a dephasing fault. -/
theorem stage_atoms_x [Finite A] {F : Ω → A × Lab β κ n r → Fault}
    (hbase : ∀ T : Finset ((A × Lab β κ n r) × Bool),
      Dom B w (A' ∩ Sites (locOn P fr mxd F) T) (a * ∏ c ∈ T, q c.2)) (m : ℕ)
    (R : Finset ((A × β) ⊕ (A × κ))) :
    Dom B w (A' ∩ Sites (Sum.elim (fun x => {ω | Mark P (atP (F ω) x.1) x.2})
        fun z => {ω | m ≤ #{k | Hit P (atP (F ω) z.1) z.2 k}}) R)
      (a * ∏ x ∈ R, Sum.elim (fun x : A × β => markW P n r q x.2)
        (fun z : A × κ => voteW P n r q m z.2) x) := by
  have := Fintype.ofFinite A
  let σ : (A × β) ⊕ (A × κ) → Type :=
    Sum.elim (fun _ => κ × Fin r × Fin n) fun _ => Fin r × (Bool ⊕ (β × Fin n))
  let g : ∀ x, σ x → (A × Lab β κ n r) × Bool := fun x => match x with
    | .inl x => fun y => ((x.1, .cpl y.1 y.2.1 x.2 y.2.2), true)
    | .inr z => fun y => ((z.1, siteZ z.2 y), false)
  have h1 := dom_local_sites (B := B) (w := w) (P := Unit) (X := (A × β) ⊕ (A × κ)) (A := A')
    (a := a) (on := locOn P fr mxd F) (q := fun c => q c.2)
    (pt := fun _ _ => Set.univ) (W := fun _ _ => 1) (σ := σ) g
    (fun x y y' h => by
      rcases x with x | z
      · have h2 := Prod.ext_iff.mp (Prod.ext_iff.mp h).1
        obtain ⟨z, k, i⟩ := y
        obtain ⟨z', k', i'⟩ := y'
        obtain ⟨rfl, rfl, -, rfl⟩ := Lab.cpl.inj h2.2
        rfl
      · exact (siteZ_injective (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2).2)
    (fun x x' y y' h => by
      rcases x with x | z <;> rcases x' with x' | z'
      · have h2 := Prod.ext_iff.mp (Prod.ext_iff.mp h).1
        exact congrArg Sum.inl (Prod.ext h2.1 (Lab.cpl.inj h2.2).2.2.1)
      · exact absurd (Prod.ext_iff.mp h).2.symm Bool.false_ne_true
      · exact absurd (Prod.ext_iff.mp h).2 Bool.false_ne_true
      · have h2 := Prod.ext_iff.mp (Prod.ext_iff.mp h).1
        exact congrArg Sum.inr (Prod.ext h2.1 (siteZ_injective h2.2).1))
    (fun s T => (hbase T).mono (fun ω hω => ⟨hω.1, hω.2.2⟩) (by rw [prod_const_one, one_mul]))
    (E := fun x => if x ∈ R then Sum.elim (fun x => {ω | Mark P (atP (F ω) x.1) x.2})
        (fun z => {ω | m ≤ #{k | Hit P (atP (F ω) z.1) z.2 k}}) x else Set.univ)
    (v := fun x => if x ∈ R then Sum.elim (fun x : A × β => markW P n r q x.2)
        (fun z : A × κ => voteW P n r q m z.2) x else 1) fun x => by
      by_cases hx : x ∈ R
      · simp only [hx, ite_true]
        rcases x with x | z
        · exact locDom_mark (F := fun ω => atP (F ω) x.1) (p₀ := ()) rfl rfl x.2
            (Function.Embedding.refl _) (fun y ω h => h) fun _ => rfl
        · exact locDom_vote (F := fun ω => atP (F ω) z.1) (p₀ := ()) rfl rfl z.2
            (Function.Embedding.refl _) (fun y ω h => h) (fun _ => rfl) m
      · simp only [hx, ite_false]
        exact locDom_univ (p₀ := ()) rfl rfl
  refine h1.mono (fun ω hω => ⟨hω.1, fun x => ?_⟩) (le_of_eq (congrArg (a * ·) ?_))
  · by_cases hx : x ∈ R
    · simp only [hx, ite_true]
      exact hω.2 x hx
    · simp only [hx, ite_false]
      exact Set.mem_univ ω
  · exact prod_ite_mem_eq R _

end Atoms

/-! ### The chosen parts of a stage -/

section Base

variable {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, Fintype (Y i)] {R : ι → Type}
  {A β C K : Type} [Fintype A] [Fintype β] {M n : ℕ} {B : ∀ i, R i → K → Set Fault}
  {B' : C → K → Set Fault} {q : K → ℝ≥0∞} {acc : ∀ i, (R i → Fault) → Bool}
  {e : ∀ i, (R i → Fault) → Y i → LErr n} {bs : (Σ i, Y i) → A × β}
  {Ev : ∀ i, Set (R i → Fault)} {v : ι → ℝ≥0∞}

/-- **The chosen parts and the own locations of a stage**: the events `Ev` and the patterns of the
blocks of the parts, and the sites of the own locations. -/
theorem stage_base_ev (hbs : Function.Injective bs) {β₀ g₀ l₀ : ι → ℝ≥0∞}
    {W : A × β → LPat n → ℝ≥0∞} (h : ∀ i (s : Y i → LPat n),
      CovK (fun l : Fin (M + 1) × R i => B i l.2) q {F |
        got (acc i) F ∈ Ev i ∧ ∀ y, (s y).Match (e i (got (acc i) F) y)}
          (v i * ∏ y, (s y).wt (β₀ i) (g₀ i) (l₀ i)))
    (hW : ∀ i y s, s.wt (β₀ i) (g₀ i) (l₀ i) ≤ W (bs ⟨i, y⟩) s)
    (hW1 : ∀ x s, s.Match 0 → 1 ≤ W x s) (s : A × β → LPat n) (T : Finset (C × K)) :
    Dom (Sites fun s : ((Σ i, Fin (M + 1) × R i) ⊕ C) × K =>
        {F | F s.1 ∈ stageK (M := M) B B' s.1 s.2}) (fun S => ∏ s ∈ S, q s.2)
      ({F | ∀ i, partGot acc F F i ∈ Ev i} ∩
        ((⋂ x, {F | (s x).Match (stageE bs acc e F x)}) ∩
          Sites (fun c : C × K => {F | F (.inr c.1) ∈ B' c.1 c.2}) T))
      ((∏ i, v i) * ((∏ x, W x (s x)) * ∏ c ∈ T, q c.2)) := by
  classical
  by_cases h0 : ∃ x, x ∉ Set.range bs ∧ ¬(s x).Match 0
  · obtain ⟨x, hx, hs⟩ := h0
    refine Dom.empty.mono (fun F hF => hs ?_) le_rfl
    have h1 := Set.mem_iInter.mp hF.2.1 x
    have h2 : stageE bs acc e F x = 0 := Function.extend_apply' _ _ _ hx
    change (s x).Match (stageE bs acc e F x) at h1
    rwa [h2] at h1
  · have h0' : ∀ x, x ∉ Set.range bs → 1 ≤ W x (s x) := fun x hx =>
      hW1 x _ (by_contra fun h1 => h0 ⟨x, hx, h1⟩)
    have hE : CovK B' q {F : C → Fault | F ∈ Sites (fun c : C × K =>
        {F : C → Fault | F c.1 ∈ B' c.1 c.2}) T} (∏ c ∈ T, q c.2) :=
      Dom.base (B := Sites fun s : C × K => {F : C → Fault | F s.1 ∈ B' s.1 s.2})
        (w := fun S => ∏ s ∈ S, q s.2) T
    have hd : ∀ (i i' : ι) (a : Fin (M + 1) × R i) (b : Fin (M + 1) × R i'),
        (⟨i, a⟩ : Σ i, Fin (M + 1) × R i) = ⟨i', b⟩ → i = i' := fun _ _ _ _ h =>
      congrArg Sigma.fst h
    have hP := CovK.iInter_regions (V := Fault) (q := q) (L := Σ i, Fin (M + 1) × R i)
      (B := fun x => B x.1 x.2.2) (R := fun i => Fin (M + 1) × R i) (fun i a => ⟨i, a⟩)
      (fun i => sigma_mk_injective (β := fun i => Fin (M + 1) × R i)) hd
        fun i => h i fun y => s (bs ⟨i, y⟩)
    refine Dom.mono (CovK.inter_sum (B := stageK (M := M) B B') hP hE)
      (fun F hF => ⟨fun i => ⟨hF.1 i, fun y => ?_⟩, hF.2.2⟩) ?_
    · have h1 := Set.mem_iInter.mp hF.2.1 (bs ⟨i, y⟩)
      change (s _).Match (stageE bs acc e F (bs ⟨i, y⟩)) at h1
      rwa [stageE, hbs.extend_apply] at h1
    · rw [prod_mul_distrib, mul_assoc]
      refine mul_le_mul_right (mul_le_mul_left ?_ _) _
      calc ∏ i, ∏ y, (s (bs ⟨i, y⟩)).wt (β₀ i) (g₀ i) (l₀ i)
          ≤ ∏ i, ∏ y, W (bs ⟨i, y⟩) (s (bs ⟨i, y⟩)) :=
            prod_le_prod fun i _ => prod_le_prod fun y _ => hW i y _
        _ = ∏ p : Σ i, Y i, W (bs p) (s (bs p)) :=
            (Fintype.prod_sigma fun p : Σ i, Y i => W (bs p) (s (bs p))).symm
        _ = ∏ x ∈ univ.map ⟨bs, hbs⟩, W x (s x) := (prod_map univ ⟨bs, hbs⟩ fun x => W x (s x)).symm
        _ ≤ ∏ x, W x (s x) := prod_le_prod_of_subset_of_one_le (subset_univ _) fun x _ hx =>
            h0' x fun ⟨p, hp⟩ => hx (mem_map.mpr ⟨p, mem_univ p, hp⟩)

/-- **The chosen parts and the own locations of a stage**: the events `Ev` and the patterns of the
blocks of the parts, and the sites of the own locations. -/
theorem stage_base (hbs : Function.Injective bs) {β₀ g₀ l₀ : ι → ℝ≥0∞}
    {W : A × β → LPat n → ℝ≥0∞} (h : ∀ i (s : Y i → LPat n),
      CovK (fun l : Fin (M + 1) × R i => B i l.2) q {F | acc i (got (acc i) F) = true ∧
        got (acc i) F ∈ {F | F ∈ Ev i ∧ ∀ y, (s y).Match (e i F y)}}
          (v i * ∏ y, (s y).wt (β₀ i) (g₀ i) (l₀ i)))
    (hW : ∀ i y s, s.wt (β₀ i) (g₀ i) (l₀ i) ≤ W (bs ⟨i, y⟩) s)
    (hW1 : ∀ x s, s.Match 0 → 1 ≤ W x s) (s : A × β → LPat n) (T : Finset (C × K)) :
    Dom (Sites fun s : ((Σ i, Fin (M + 1) × R i) ⊕ C) × K =>
        {F | F s.1 ∈ stageK (M := M) B B' s.1 s.2}) (fun S => ∏ s ∈ S, q s.2)
      ({F | ∀ i, acc i (partGot acc F F i) = true ∧ partGot acc F F i ∈ Ev i} ∩
        ((⋂ x, {F | (s x).Match (stageE bs acc e F x)}) ∩
          Sites (fun c : C × K => {F | F (.inr c.1) ∈ B' c.1 c.2}) T))
      ((∏ i, v i) * ((∏ x, W x (s x)) * ∏ c ∈ T, q c.2)) := by
  refine (stage_base_ev (B := B) (acc := acc) (Ev := fun i => {F | acc i F = true ∧ F ∈ Ev i}) hbs
    (fun i s => (h i s).mono (fun F hF => ⟨hF.1.1, hF.1.2, hF.2⟩) le_rfl) hW hW1 s T)

/-- Events of the attempts at the parts and the own locations of a stage, without conditions on the
blocks. -/
theorem stage_base_x_ev {Ev : ∀ i, Set (Fin (M + 1) × R i → Fault)}
    (h : ∀ i, CovK (fun l : Fin (M + 1) × R i => B i l.2) q (Ev i) (v i)) (T : Finset (C × K)) :
    Dom (Sites fun s : ((Σ i, Fin (M + 1) × R i) ⊕ C) × K =>
        {F : (Σ i, Fin (M + 1) × R i) ⊕ C → Fault | F s.1 ∈ stageK (M := M) B B' s.1 s.2})
      (fun S => ∏ s ∈ S, q s.2) ({F | ∀ i, (fun l => F (.inl ⟨i, l⟩)) ∈ Ev i} ∩
        Sites (fun c : C × K => {F | F (.inr c.1) ∈ B' c.1 c.2}) T)
      ((∏ i, v i) * ∏ c ∈ T, q c.2) := by
  have hE : CovK B' q {F : C → Fault | F ∈ Sites (fun c : C × K =>
      {F : C → Fault | F c.1 ∈ B' c.1 c.2}) T} (∏ c ∈ T, q c.2) :=
    Dom.base (B := Sites fun s : C × K => {F : C → Fault | F s.1 ∈ B' s.1 s.2})
      (w := fun S => ∏ s ∈ S, q s.2) T
  have hd : ∀ (i i' : ι) (a : Fin (M + 1) × R i) (b : Fin (M + 1) × R i'),
      (⟨i, a⟩ : Σ i, Fin (M + 1) × R i) = ⟨i', b⟩ → i = i' := fun _ _ _ _ h => congrArg Sigma.fst h
  have hP := CovK.iInter_regions (V := Fault) (q := q) (L := Σ i, Fin (M + 1) × R i)
    (B := fun x => B x.1 x.2.2) (R := fun i => Fin (M + 1) × R i) (fun i a => ⟨i, a⟩)
    (fun i => sigma_mk_injective (β := fun i => Fin (M + 1) × R i)) hd h
  exact Dom.mono (CovK.inter_sum (B := stageK (M := M) B B') hP hE) (fun F hF => ⟨hF.1, hF.2⟩)
    le_rfl

/-- The chosen parts and the own locations of a stage, without conditions on the blocks. -/
theorem stage_base_x (h : ∀ i, CovK (fun l : Fin (M + 1) × R i => B i l.2) q
      {F | acc i (got (acc i) F) = true ∧ got (acc i) F ∈ Ev i} (v i)) (T : Finset (C × K)) :
    Dom (Sites fun s : ((Σ i, Fin (M + 1) × R i) ⊕ C) × K =>
        {F | F s.1 ∈ stageK (M := M) B B' s.1 s.2}) (fun S => ∏ s ∈ S, q s.2)
      ({F | ∀ i, acc i (partGot acc F F i) = true ∧ partGot acc F F i ∈ Ev i} ∩
        Sites (fun c : C × K => {F | F (.inr c.1) ∈ B' c.1 c.2}) T)
      ((∏ i, v i) * ∏ c ∈ T, q c.2) :=
  stage_base_x_ev h T

end Base

end BiasedDirect

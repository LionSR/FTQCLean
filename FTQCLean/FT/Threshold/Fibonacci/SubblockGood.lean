/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.SubblockTeleport
import FTQCLean.FT.Threshold.Fibonacci.Tests

/-!
# The errors of subblock teleportation

After the teleportation of its subblocks a Bell pair of level `j + 1` has on every subblock the
errors of a half of a fresh pair of level `j` and the logical error of a decoded subblock. The
logical errors of the pair itself remain. The errors of the output are quasi-independent when those
of the inputs are.

## Main definitions

* `FibonacciScheme.SubSrc`: the sources of errors, for one picture.

## Main statements

* `FibonacciScheme.good_subStage`: the strengths of the errors of the output, and the probability of
  rejection.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section IV B; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 13.1.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace FibonacciScheme

/-! ### The sources of errors -/

/-- **The sources of errors** in one picture: the subblocks of the pair of level `j + 1`, the
halves of the fresh pairs, and for every subblock the errors made by the `CNOT`s (`false`) and by
the measurements (`true`). -/
abbrev SubSrc : Type :=
  (Bool × Fin 4) ⊕ (((Bool × Fin 4) × Bool) ⊕ ((Bool × Fin 4) × Bool))

/-- The sources of the errors of a measured subblock. -/
def subTestSrc (i : Bool × Fin 4) : List SubSrc :=
  [.inl i, .inr (.inl (i, false)), .inr (.inr (i, false)), .inr (.inr (i, true))]

/-- The sources of the errors of a subblock and of its measurement. -/
def subAllSrc (i : Bool × Fin 4) : List SubSrc := .inr (.inl (i, true)) :: subTestSrc i

theorem subTestSrc_nodup : ∀ i, (subTestSrc i).Nodup := by decide +kernel

theorem subAllSrc_disjoint : ∀ i i', i ≠ i' →
    Disjoint (subAllSrc i).toFinset (subAllSrc i').toFinset := by decide +kernel

/-- The strengths of the sources. -/
def subX (q : ℝ≥0∞) (zP z : ℕ → ℝ≥0∞) : SubSrc → ℕ → ℝ≥0∞
  | .inl _ => zP
  | .inr (.inl _) => z
  | .inr (.inr _) => leafStr q

theorem sum_subTestSrc (q : ℝ≥0∞) (zP z : ℕ → ℝ≥0∞) (i : Bool × Fin 4) (l : ℕ) :
    ∑ s ∈ (subTestSrc i).toFinset, subX q zP z s l = zP l + z l + 2 * leafStr q l := by
  rw [List.sum_toFinset _ (subTestSrc_nodup i)]
  change zP l + (z l + (leafStr q l + (leafStr q l + 0))) = _
  ring

/-! ### Patterns and logical errors -/

/-- A pattern is that of a logical error, or it does not see logical errors. -/
theorem Pat.full_or {j : ℕ} (c : Pat j) : c = Pat.full j ∨
    (∀ (n : Noise j) (s : Bool), c.Match (n + ofTop j s) → c.Match n) ∧
      ∀ x x' : ℕ → ℝ≥0∞, (∀ l < j, x l ≤ x' l) → c.wt x ≤ c.wt x' := by
  cases j with
  | zero =>
    cases c with
    | false => exact Or.inr ⟨fun n s _ h => absurd h Bool.false_ne_true, fun _ _ _ => le_rfl⟩
    | true => exact Or.inl rfl
  | succ j =>
    cases c with
    | none => exact Or.inl rfl
    | some f =>
      refine Or.inr ⟨fun n s h k => ?_, fun x x' h => prod_le_prod fun k _ =>
        Pat.wt_mono (fun l hl => h l (Nat.lt_succ_of_le hl)) (f k)⟩
      have h1 : (n + ofTop (j + 1) s).sub k = n.sub k := add_zero _
      exact h1 ▸ h k

section Data

variable {j M : ℕ} {P : SelectCircuit (Bool × Frame (j + 1))} {B : SelectCircuit (Bool × Frame j)}
  {aP : (P.L → Fault) → Bool} {aB : (B.L → Fault) → Bool}
  {nP : (P.L → Fault) → Bool → Bool → Noise (j + 1)} {nB : (B.L → Fault) → Bool → Bool → Noise j}
  {q ρP ρ γP γ ρ' : ℝ≥0∞} {xP x x' y : Bool → ℕ → ℝ≥0∞}

/-- **The errors of the sources**; those of the pair of level `j + 1` are left out for the halves
in `t`. -/
def subS (m : Bool) (t : Bool → Bool) (n : Bool → Bool → Noise (j + 1))
    (N : Bool × Fin 4 → Bool → Bool → Noise j) (Fl : (Bool × Addr (j + 1)) × Fin 3 → Fault) :
    SubSrc → Noise j
  | .inl i => bif t i.1 then 0 else (n m i.1).sub i.2
  | .inr (.inl i) => N i.1 m i.2
  | .inr (.inr i) => leafN fun a => bif i.2
      then (pic m (Fl ((i.1.1, Addr.cons i.1.2 a), readT m))).2
      else teleF m (pic m (Fl ((i.1.1, Addr.cons i.1.2 a), 0)))

/-- The errors of a measured subblock, by sources. -/
theorem subTestN_eq (m : Bool) (t : Bool → Bool) (n : Bool → Bool → Noise (j + 1))
    (N : Bool × Fin 4 → Bool → Bool → Noise j) (Fl : (Bool × Addr (j + 1)) × Fin 3 → Fault)
    (h : Bool) (k : Fin 4) (ht : t h = false) : subTestN n N Fl m h k =
      ∑ i ∈ (subTestSrc (h, k)).toFinset, subS m t n N Fl i := by
  rw [List.sum_toFinset _ (subTestSrc_nodup (h, k))]
  have h1 : subS m t n N Fl (.inl (h, k)) = (n m h).sub k := by
    change (bif t h then 0 else (n m h).sub k) = _
    rw [ht, Bool.cond_false]
  change _ = subS m t n N Fl (.inl (h, k)) + (N (h, k) m false + (_ + (_ + 0)))
  rw [h1, add_zero, ← add_assoc, ← add_assoc]
  rfl

/-- **The errors of the sources are quasi-independent**, together with the logical errors of the
pair of level `j + 1` on the halves in `t`. -/
theorem qi_subS (hP : Good q xP ρP aP nP) (hB : Good q x ρ aB nB) (hP1 : 1 ≤ γP)
    (hPγ : ∑ k ∈ range (M + 1), ρP ^ k ≤ γP) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (m : Bool) (t : Bool → Bool) :
    QI (Sites fun l => {F : SubL M P B → Fault | F l ≠ 0}) (fun S => q ^ #S)
      (∏ h, bif t h then γP * xP m (j + 1) else 1)
      {F | (∀ i, subA aP aB i (partGot (subA aP aB) F F i) = true) ∧
        ∀ h, t h = true → (subPre aP aB nP F m h).top = true}
      (fun F => subS m t (subPre aP aB nP F) (subFresh aP aB nB F) fun l => F (.inr l))
      (subX q (fun l => γP * xP m l) fun l => γ * x m l) := by
  intro p
  by_cases h0 : ∃ h k, t h = true ∧ ¬ (p (.inl (h, k))).Match 0
  · obtain ⟨h, k, h1, h2⟩ := h0
    refine Cov.empty.mono (fun F hF => h2 ?_) le_rfl
    have h3 := hF.2 (.inl (h, k))
    change (p (.inl (h, k))).Match (bif t h then 0 else _) at h3
    rwa [h1, Bool.cond_true] at h3
  · have h0' : ∀ h k, t h = true → (p (.inl (h, k))).Match 0 := fun h k h1 => by
      by_contra h2
      exact h0 ⟨h, k, h1, h2⟩
    have hE := cov_leaves (K := (Bool × Addr (j + 1)) × Fin 3) (J := (Bool × Fin 4) × Bool)
      (j := j) q (fun s => ((s.1.1.1, Addr.cons s.1.1.2 s.2), bif s.1.2 then readT m else 0))
        (fun s s' hs => by
          obtain ⟨⟨⟨h, k⟩, b⟩, a⟩ := s
          obtain ⟨⟨⟨h', k'⟩, b'⟩, a'⟩ := s'
          have h1 : h = h' := congrArg (fun z => z.1.1) hs
          have h2 : Addr.cons k a = Addr.cons k' a' := congrArg (fun z => z.1.2) hs
          have h3 : (bif b then readT m else 0) = bif b' then readT m else 0 := congrArg Prod.snd hs
          have h4 : b = b' := by
            revert h3
            cases b <;> cases b' <;> cases m <;> decide
          have h5 := Addr.cons_inj h2
          have h6 : a = a' := congrArg Addr.snd h2
          exact Prod.ext (Prod.ext (Prod.ext h1 h5) h4) h6)
        (fun s f => bif s.2 then (pic m f).2 else teleF m (pic m f)) (fun s => by
          rcases s with ⟨i, b⟩
          cases b <;> cases m <;> rfl) fun s => p (.inr (.inr s))
    have hC := cov_parts (ι := SubIn) (lev := subLev j) (R := fun i => (subPart P B i).L) (M := M)
      (q := q) (x := Sum.elim (fun _ => xP) fun _ => x) (ρ := Sum.elim (fun _ => ρP) fun _ => ρ)
      (γ := Sum.elim (fun _ => γP) fun _ => γ) (acc := subA aP aB) (n := subN nP nB)
      (fun i => by
        rcases i with i | i
        · exact hP
        · exact hB) (fun i => by
        rcases i with i | i
        · exact hP1
        · exact hγ1) (fun i => by
        rcases i with i | i
        · exact hPγ
        · exact hγ) m (fun i => match i with
          | .inl _ => fun h => bif t h then none else some fun k => p (.inl (h, k))
          | .inr i => fun h => p (.inr (.inl (i, h)))) hE
    refine hC.mono (fun F hF => ⟨fun i => ⟨hF.1.1 i, ?_⟩, fun s => ?_⟩) (le_of_eq ?_)
    · rcases i with ⟨⟩ | i
      · intro h
        change Pat.Match (j := j + 1) (bif t h then none else some fun k => p (.inl (h, k)))
          (subPre aP aB nP F m h)
        cases ht : t h
        · intro k
          have h3 := hF.2 (.inl (h, k))
          change (p (.inl (h, k))).Match (bif t h then 0 else _) at h3
          rw [ht, Bool.cond_false] at h3
          exact h3
        · exact hF.1.2 h ht
      · exact fun h => hF.2 (.inr (.inl (i, h)))
    · have h3 := hF.2 (.inr (.inr s))
      obtain ⟨i, b⟩ := s
      cases b
      · exact h3
      · exact h3
    · have h3 : ∏ h, Pat.wt (j := j + 1) (fun l => γP * xP m l)
          (bif t h then none else some fun k => p (.inl (h, k))) =
            (∏ h, bif t h then γP * xP m (j + 1) else 1) *
              ∏ i : Bool × Fin 4, (p (.inl i)).wt fun l => γP * xP m l := by
        rw [Fintype.prod_prod_type, ← prod_mul_distrib]
        refine prod_congr rfl fun h _ => ?_
        cases ht : t h
        · exact (one_mul _).symm
        · rw [Bool.cond_true, prod_congr rfl fun k _ =>
            Pat.wt_eq_one_of_match_zero (h0' h k ht) _, prod_const_one, mul_one]
          rfl
      have h4 : ∏ i : Bool × Fin 4, ∏ h, (p (.inr (.inl (i, h)))).wt (fun l => γ * x m l) =
          ∏ i : (Bool × Fin 4) × Bool, (p (.inr (.inl i))).wt fun l => γ * x m l :=
        (Fintype.prod_prod_type fun i : (Bool × Fin 4) × Bool =>
          (p (.inr (.inl i))).wt fun l => γ * x m l).symm
      rw [famWt, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
        ← mul_assoc, ← mul_assoc]
      exact congrArg (· * _) (congrArg₂ (· * ·) ((Fintype.prod_unique _).trans h3) h4)

/-! ### The errors of the output -/

/-- **The errors of a subblock teleportation**: quasi-independent errors of the inputs, with the
strengths `xP` for the pair of level `j + 1` and `x` for the fresh pairs of level `j`, give
quasi-independent errors of the output. The strength of a logical error of a subblock is that of
the fresh pair plus that of an error without a flag for a decoded subblock with the strengths
`y`. -/
theorem good_subStage (hP : Good q xP ρP aP nP) (hB : Good q x ρ aB nB) (hP1 : 1 ≤ γP)
    (hPγ : ∑ k ∈ range (M + 1), ρP ^ k ≤ γP) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ)
    (hy : ∀ m, ∀ l ≤ j, γP * xP m l + γ * x m l + 2 * leafStr q l ≤ y m l)
    (hx : ∀ m, ∀ l < j, γ * x m l ≤ x' m l)
    (hj : ∀ m, γ * x m j + (decW (y m) j).2.2 ≤ x' m j)
    (ht : ∀ m, γP * xP m (j + 1) ≤ x' m (j + 1))
    (hρ : ρP ^ (M + 1) + 8 * ρ ^ (M + 1) + ∑ m, 8 * (decW (y m) j).1 ≤ ρ') :
    Good (L := SubL M P B) q x' ρ' (subAcc aP aB nP nB) (subNoise aP aB nP nB) := by
  have hsum : ∀ m i, ∀ l ≤ j, ∑ s ∈ (subTestSrc i).toFinset,
      subX q (fun l => γP * xP m l) (fun l => γ * x m l) s l ≤ y m l := fun m i l hl =>
    (sum_subTestSrc q _ _ i l).le.trans (hy m l hl)
  refine ⟨fun m p => ?_, ?_⟩
  · let t : Bool → Bool := fun h => Option.isNone (p h)
    let T : (SubSrc → Noise j) → Bool × Fin 4 → Noise j := fun S i =>
      ∑ s ∈ (subTestSrc i).toFinset, S s
    let E : Bool × Fin 4 → Set (SubSrc → Noise j) := fun i => {S | ∀ c, p i.1 = some c →
      (decN m (T S i)).1 = false ∧
        (c i.2).Match (S (.inr (.inl (i, true))) + ofTop j (decN m (T S i)).2)}
    have hT := test_inter (x := subX q (fun l => γP * xP m l) fun l => γ * x m l)
      (fun i => (subAllSrc i).toFinset) subAllSrc_disjoint (E := E)
      (v := fun i => match p i.1 with
        | none => 1
        | some c => (c i.2).wt (x' m)) (fun i => by
          cases hp : p i.1 with
          | none => exact test_univ.mono (Set.subset_univ _) le_rfl
          | some c =>
            rcases (c i.2).full_or with hc | ⟨h1, h2⟩
            · have h3 := (test_single (x := subX q (fun l => γP * xP m l) fun l => γ * x m l)
                (.inr (.inl (i, true))) (Pat.full j)).union
                  (test_of_sum (subTestSrc i).toFinset (hsum m i) (decN_test m (y m) j).2.2)
              refine Dom.mono h3 (fun S hS => ?_) ?_
              · obtain ⟨h4, h5⟩ := hS c hp
                rw [hc, Pat.match_full, Noise.top_add] at h5
                cases h6 : (S (.inr (.inl (i, true)))).top
                · right
                  refine ⟨h4, ?_⟩
                  rw [h6] at h5
                  have h7 : ∀ s, (ofTop j s).top = s := by cases j <;> exact fun _ => rfl
                  rw [h7] at h5
                  exact (zero_add _).symm.trans h5
                · left
                  exact (Pat.match_full _).mpr h6
              · change _ ≤ (c i.2).wt (x' m)
                rw [hc, Pat.wt_full, Pat.wt_full]
                exact hj m
            · refine Dom.mono (test_single (x := subX q (fun l => γP * xP m l) fun l =>
                γ * x m l) (.inr (.inl (i, true))) (c i.2)) (fun S hS => ?_) (h2 _ _ (hx m))
              exact h1 _ _ (hS c hp).2) fun i S S' hSS hS => by
        have h1 : T S' i = T S i := sum_congr rfl fun s hs => (hSS s (by
          rw [List.mem_toFinset] at hs ⊢
          exact List.mem_cons_of_mem _ hs)).symm
        have h2 : S' (.inr (.inl (i, true))) = S (.inr (.inl (i, true))) :=
          (hSS _ (List.mem_toFinset.mpr List.mem_cons_self)).symm
        intro c hc
        rw [h1, h2]
        exact hS c hc
    refine Dom.mono ((qi_subS hP hB hP1 hPγ hγ1 hγ m t).test hT) (fun F hF => ?_) ?_
    · have hA := hF.1
      rw [subAcc, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hA
      refine ⟨⟨hA.1, fun h hh => ?_⟩, fun i c hc => ?_⟩
      · have h1 := hF.2 h
        rw [Option.isNone_iff_eq_none.mp hh] at h1
        exact h1
      · obtain ⟨h, k⟩ := i
        have ht : t h = false := by
          change Option.isNone (p h) = false
          rw [show p h = some c from hc]
          rfl
        have h1 := subTestN_eq m t (subPre aP aB nP F) (subFresh aP aB nB F)
          (fun l => F (.inr l)) h k ht
        change (decN m (∑ s ∈ (subTestSrc (h, k)).toFinset, _)).1 = false ∧
          (c k).Match (_ + ofTop j (decN m (∑ s ∈ (subTestSrc (h, k)).toFinset, _)).2)
        rw [← h1]
        refine ⟨hA.2 m h k, ?_⟩
        have h2 := hF.2 h
        rw [show p h = some c from hc] at h2
        exact h2 k
    · rw [Fintype.prod_prod_type, ← prod_mul_distrib]
      refine prod_le_prod fun h _ => ?_
      change (bif Option.isNone (p h) then _ else 1) * ∏ k, (match p h with
        | none => 1
        | some c => (c k).wt (x' m)) ≤ _
      cases p h with
      | none =>
        rw [prod_const_one, mul_one]
        exact ht m
      | some c =>
        exact (one_mul _).le
  · have hex := cov_parts_exhaust (ι := SubIn)
      (R := fun i => (subPart P B i).L) (K := (Bool × Addr (j + 1)) × Fin 3)
      (M := M) (acc := subA aP aB) (ρ := Sum.elim (fun _ => ρP) fun _ => ρ) (q := q) fun i => by
        rcases i with i | i
        · exact hP.2
        · exact hB.2
    have hfl : ∀ a : Bool × Bool × Fin 4, Cov q {F : SubL M P B → Fault |
        (∀ i, subA aP aB i (partGot (subA aP aB) F F i) = true) ∧
          (decN a.1 (subTestN (subPre aP aB nP F) (subFresh aP aB nB F) (fun l => F (.inr l)) a.1
            a.2.1 a.2.2)).1 = true} (decW (y a.1) j).1 := by
      rintro ⟨m, h, k⟩
      have hT := test_of_sum (x := subX q (fun l => γP * xP m l) fun l => γ * x m l)
        (subTestSrc (h, k)).toFinset (hsum m (h, k)) (decN_test m (y m) j).1
      refine Dom.mono ((qi_subS hP hB hP1 hPγ hγ1 hγ m fun _ => false).test hT)
        (fun F hF => ⟨⟨hF.1, fun h hh => absurd hh Bool.false_ne_true⟩, ?_⟩) (le_of_eq ?_)
      · have h1 := subTestN_eq m (fun _ => false) (subPre aP aB nP F) (subFresh aP aB nB F)
          (fun l => F (.inr l)) h k rfl
        change (decN m (∑ s ∈ (subTestSrc (h, k)).toFinset, _)).1 = true
        rw [← h1]
        exact hF.2
      · simp only [Bool.cond_false, prod_const_one, one_mul]
    refine (hex.union (Dom.iUnion hfl)).mono (fun F hF => ?_) (le_trans (le_of_eq ?_) hρ)
    · by_cases h1 : ∀ i, subA aP aB i (partGot (subA aP aB) F F i) = true
      · right
        by_contra h2
        refine Bool.false_ne_true (hF.symm.trans ?_)
        rw [subAcc, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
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

end Data

end FibonacciScheme

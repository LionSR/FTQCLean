/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.DirectEncodeNoise
import FTQCLean.FT.Threshold.BiasedDirect.InjectEncode

/-!
# The noise of an injection

The fault at a location where a bare qubit is taken into the code has a probability that does not
decrease with the level of the code: the bare qubit and the first qubit of its block have no
protection. The decoder of `FTQCLean.FT.Threshold.BiasedDirect.PathDecode` sees the errors of the
blocks on the path to the first qubit, the error of the record at the first address and the errors
of the decoded subblocks beside the path. The weight of these events is
`BiasedDirect.injStr` (`BiasedDirect.covK_injVal`).

## Main definitions

* `BiasedDirect.OneL`, `BiasedDirect.oneK`: the locations of an injection, with the kinds of their
  faults.
* `BiasedDirect.orgQ`, `BiasedDirect.sideQ`, `BiasedDirect.injStr`: the weights.

## Main statements

* `BiasedDirect.covK_injVal`: the weight of an error of one injection.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V (injection by teleportation); D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Sections 13.4 and 15.5.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace BiasedDirect

open FibonacciScheme

/-! ### Causes of an error at the first address -/

section Cell

variable {t u : ℕ} (F : CellL t u → Fault)

/-- **The causes of an error at the first address in the Z picture**: the half of the Bell pair is
bad, a block in a parity has a mark, or the first qubit of the slot of the bare qubit has a
dephasing fault. -/
theorem exists_org_bad {e : Slot → LErr (2 * t + 1)}
    (h : slotErr F e (true, (1, true)) + rawErr F = true) :
    Bad cellPar (fun _ => false) F (true, (1, true)) (e (true, (1, true))) ∨
      (∃ b ∈ actSlots, Mark cellPar F b) ∨
        (∃ k, F (.cpl true k rawSlot 0) ∈ cplK false) ∨ F (.mx rawSlot 0) ∈ endK false := by
  by_contra hc
  simp only [not_or, not_exists, not_and] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have h5 : ∀ z b, pre (ancZ cellPar F z) (univ : Finset Slot).toList b = 0 := fun z b =>
    pre_eq_zero (fun x _ => by
      cases hx : cellPar z x
      · rw [ancZ, hx]
        rfl
      · exact ancZ_eq_zero F (h2 x (cellPar_mem hx)) z) b
  have h6 : failZ cellPar (fun _ => false) F (true, (1, true)) (e (true, (1, true))) = 0 :=
    Bool.not_eq_true _ ▸ fun h6 => h1 (Or.inr (Or.inr h6))
  have h7 : devZ cellPar F rawSlot 0 = 0 := Bool.not_eq_true _ ▸ fun h7 => by
    obtain ⟨z, k, hz, hk⟩ := exists_of_devZ F (h2 rawSlot (by decide)) h7
    cases z
    · exact Bool.false_ne_true hz
    · exact h3 k hk
  have h8 : F (.mx rawSlot 0) = 0 := by_contra fun h8 => h4 (endK_of_ne h8)
  rw [slotErr, rawErr, h6, h7, h8] at h
  simp only [h5, mul_zero, sum_const_zero] at h
  exact Bool.false_ne_true h

end Cell

/-! ### One injection -/

section One

variable {j M t u : ℕ} {L : Type} {K : L → Bool → Set Fault} {q : Bool → ℝ≥0∞}
  {x : Bool → ℕ → ℝ≥0∞} {β g lam ρ γ : ℝ≥0∞} {acc : (L → Fault) → Bool}
  {n : (L → Fault) → Bool → Bool → Noise j} {e : (L → Fault) → Bool × Addr j → LErr (2 * t + 1)}

/-- **The locations of an injection**: the attempts at its Bell pair, and its places. -/
abbrev OneL (j M t u : ℕ) (L : Type) : Type := (Σ _ : Unit, Fin (M + 1) × L) ⊕ (Addr j × CellL t u)

/-- The kinds of faults of the locations of an injection. -/
def oneK (K : L → Bool → Set Fault) : OneL j M t u L → Bool → Set Fault :=
  stageK (M := M) (fun _ : Unit => K) fun l => parK cellPar (fun _ => false) (fun _ => true) l.2

/-- The errors of the measured half of the Bell pair, and none if no attempt is accepted. -/
def oneN (acc : (L → Fault) → Bool) (n : (L → Fault) → Bool → Bool → Noise j)
    (G : OneL j M t u L → Fault) (m : Bool) : Noise j :=
  if acc (partGot (fun _ => acc) G G ()) = true then n (partGot (fun _ => acc) G G ()) m false
  else 0

/-- The errors of the records at the places, without errors of blocks that are not accepted. -/
noncomputable def oneV (acc : (L → Fault) → Bool)
    (e : (L → Fault) → Bool × Addr j → LErr (2 * t + 1)) (G : OneL j M t u L → Fault) (m : Bool)
    (a : Addr j) : Bool :=
  injBit (fun x => G (.inr (a, x))) (hatE acc e (partGot (fun _ => acc) G G ()) (false, a)) m a

/-- The errors beside the path. -/
def besides {j : ℕ} (m : Bool) (v : Addr j → Bool) (a : Addr j) : Bool :=
  if lead a = prt m then v a else 0

/-- **The weight of an error of a record beside the path.** -/
noncomputable def sideQ (t u : ℕ) (q : Bool → ℝ≥0∞) (β g lam : ℝ≥0∞) (m : Bool) : ℝ≥0∞ :=
  bif m then badC t (2 * u + 1) q β g lam 0
  else (5 * (2 * u + 1) * (2 * t + 1) : ℕ) * q true + voteC (2 * t + 1) u q 2

/-- **The weight of an error of the record at the first address.** -/
noncomputable def orgQ (t u : ℕ) (q : Bool → ℝ≥0∞) (β g lam : ℝ≥0∞) (m : Bool) : ℝ≥0∞ :=
  bif m then badC t (2 * u + 1) q β g lam 1 + ((5 * (2 * u + 1) * (2 * t + 1) : ℕ) * q true +
    (2 * u + 2 : ℕ) * q false)
  else (5 * (2 * u + 1) * (2 * t + 1) : ℕ) * q true + voteC (2 * t + 1) u q 3

/-- The place of the half of the Bell pair at an address. -/
def oneSlot (p : Σ _ : Unit, Addr j) : Addr j × Slot := (p.2, injHalf p.2)

theorem oneSlot_injective : Function.Injective (oneSlot (j := j)) := by
  rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, a'⟩ h
  obtain rfl : a = a' := (Prod.ext_iff.mp h).1
  rfl

/-- **The basic events in the Z picture.** -/
theorem one_atoms_z (h : RepGood K q x β g lam ρ acc n e) (hg : 1 ≤ g) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (p : Pat j) (R : Finset (Addr j × Slot)) :
    CovK (oneK K) q ({G : OneL j M t u L → Fault | p.Match (oneN acc n G true)} ∩
        Sites (fun x => {G | Bad cellPar (fun _ => false) (fun l => G (.inr (x.1, l))) x.2
          (stageE oneSlot (fun _ => acc) (fun _ F a => hatE acc e F (false, a)) G x)}) R)
      (p.wt (fun l => γ * x true l) *
        ∏ x ∈ R, badC t (2 * u + 1) q (γ * β) (γ * g) lam (cntB cellPar x.2)) := by
  have hb := stage_base_ev (B := fun _ : Unit => K)
    (B' := fun l : Addr j × CellL t u => parK cellPar (fun _ => false) (fun _ => true) l.2) (q := q)
    (acc := fun _ => acc) (e := fun _ F a => hatE acc e F (false, a)) (bs := oneSlot (j := j))
    (M := M) oneSlot_injective
    (Ev := fun _ => {G | p.Match (if acc G = true then n G true false else 0)})
    (v := fun _ => p.wt fun l => γ * x true l)
    (β₀ := fun _ => γ * β) (g₀ := fun _ => γ * g) (l₀ := fun _ => lam)
    (W := fun _ s => s.wt (γ * β) (γ * g) lam)
    (fun i s => (h.hat_z hγ1 hγ (fun h => bif h then Pat.triv j else p)
      fun y => if y.1 = false then s y.2 else some ∅).mono (fun F hF => ⟨fun h => by
        cases h
        · exact hF.1
        · exact Pat.match_triv _, fun y => by
        split_ifs with hy
        · obtain ⟨b, a⟩ := y
          obtain rfl : b = false := hy
          exact hF.2 a
        · exact LPat.match_empty _⟩) (le_of_eq (by
          rw [Fintype.prod_bool, Fintype.prod_prod_type, Fintype.prod_bool]
          simp [LPat.wt_empty]))) (fun _ _ _ => le_rfl)
    fun _ s hs => (LPat.wt_of_match_zero hs).ge
  have ha := stage_atoms_z (P := cellPar) (fr := fun _ => false) (mxd := fun _ => true)
    (F := fun (F : OneL j M t u L → Fault) l => F (.inr l))
    (E := stageE oneSlot (fun _ => acc) fun _ F a => hatE acc e F (false, a))
    (βf := fun _ => γ * β) (gf := fun _ => γ * g) (lf := fun _ => lam)
    (fun _ => one_le_mul hγ1 hg) hb (fun _ => some ∅) R
  refine Dom.mono ha (fun F hF => ⟨⟨fun _ => hF.1, fun _ h => absurd h (by decide)⟩,
    fun x hx => ⟨rfl, hF.2 x hx⟩⟩) (le_of_eq ?_)
  simp only [ite_true, prod_const_one, mul_one, Fintype.prod_unique]
  rfl

open scoped Classical in
/-- **The basic events in the X picture.** -/
theorem one_atoms_x (h : RepGood K q x β g lam ρ acc n e) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (p : Pat j) (R : Finset ((Addr j × Slot) ⊕
      (Addr j × Bool))) :
    CovK (oneK K) q ({G : OneL j M t u L → Fault | p.Match (oneN acc n G false)} ∩
        Sites (Sum.elim (fun x => {G | Mark cellPar (fun l => G (.inr (x.1, l))) x.2})
          fun z => {G | u + 1 ≤ #{k | Hit cellPar (fun l => G (.inr (z.1, l))) z.2 k}}) R)
      (p.wt (fun l => γ * x false l) * ∏ x ∈ R, Sum.elim
        (fun x : Addr j × Slot => markW cellPar (2 * t + 1) (2 * u + 1) q x.2)
          (fun z : Addr j × Bool => voteC (2 * t + 1) u q (cntZ cellPar z.2)) x) := by
  have hb := stage_base_x_ev (B := fun _ : Unit => K)
    (B' := fun l : Addr j × CellL t u => parK cellPar (fun _ => false) (fun _ => true) l.2) (q := q)
    (M := M) (Ev := fun _ => {F | p.Match (if acc (got acc F) = true then n (got acc F) false false
      else 0)}) (v := fun _ => p.wt fun l => γ * x false l)
    (fun i => (h.hat_x hγ1 hγ fun h => bif h then Pat.triv j else p).mono (fun F hF h => by
      cases h
      · exact hF
      · exact Pat.match_triv _) (le_of_eq (by simp)))
  refine Dom.mono (stage_atoms_x (P := cellPar) (fr := fun _ => false) (mxd := fun _ => true)
    (F := fun (F : OneL j M t u L → Fault) l => F (.inr l)) hb (u + 1) R)
      (fun F hF => ⟨fun _ => hF.1, hF.2⟩) (le_of_eq ?_)
  rw [Fintype.prod_unique]
  rfl

/-- The blocks of the Bell pair at their places. -/
theorem stageE_oneSlot (e : (L → Fault) → Addr j → LErr (2 * t + 1)) (G : OneL j M t u L → Fault)
    (a : Addr j) : stageE oneSlot (fun _ => acc) (fun _ => e) G (a, injHalf a) =
      e (partGot (fun _ => acc) G G ()) a :=
  (oneSlot_injective (j := j)).extend_apply _ _ ⟨(), a⟩

/-- **The errors of the records beside the path** are quasi-independent of each other and of the
errors of the block. -/
theorem covK_besides (h : RepGood K q x β g lam ρ acc n e) (hg : 1 ≤ g) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (m : Bool) (p p' : Pat j) :
    CovK (oneK K) q {G : OneL j M t u L → Fault | p.Match (oneN acc n G m) ∧
        p'.Match (leafN (besides m (oneV acc e G m)))}
      (p.wt (fun l => γ * x m l) * p'.wt (leafStr (sideQ t u q (γ * β) (γ * g) lam m))) := by
  classical
  cases m
  · have hl := dom_leaves (J := Unit) (one_atoms_x h hγ1 hγ p)
      (V := fun (G : OneL j M t u L → Fault) _ => besides false (oneV acc e G false))
      (fun c => if lead c.2 = prt false then (actSlots.disjSum {false}).map
        ⟨Sum.map (fun b => (c.2, b)) fun z => (c.2, z), Sum.map_injective.mpr
          ⟨Prod.mk_right_injective _, Prod.mk_right_injective _⟩⟩ else ∅)
      (fun c c' hc => by
        rw [disjoint_left]
        intro y hy hy'
        split_ifs at hy hy' <;>
          try first | exact notMem_empty _ hy | exact notMem_empty _ hy'
        obtain ⟨b, -, rfl⟩ := mem_map.mp hy
        obtain ⟨b', -, hb⟩ := mem_map.mp hy'
        refine hc (Prod.ext rfl ?_)
        rcases b with b | b <;> rcases b' with b' | b'
        · exact ((Prod.ext_iff.mp (Sum.inl.inj hb)).1).symm
        · exact absurd hb Sum.inr_ne_inl
        · exact absurd hb Sum.inl_ne_inr
        · exact ((Prod.ext_iff.mp (Sum.inr.inj hb)).1).symm)
      (fun G _ c a hV => by
        change (if lead a = prt false then _ else 0) = true at hV
        split_ifs at hV with h1
        have h2 : ¬a = org := fun h => prt_ne_zero false (h1.symm.trans (h ▸ lead_org))
        change voteX cellPar _ (decide (a = org)) = true at hV
        rw [decide_eq_false h2] at hV
        obtain ⟨b, hb, h3⟩ := exists_cell_vote _ hV
        refine ⟨Sum.map (fun b => (a, b)) (fun z => (a, z)) b, ?_, ?_⟩
        · rw [ite_eq_left h1]
          exact mem_map_of_mem _ hb
        · rcases b with b | b <;> exact h3)
      (q := fun _ => sideQ t u q (γ * β) (γ * g) lam false) (fun c a => by
        split_ifs
        · rw [sum_map, sum_disjSum, sum_singleton]
          refine add_le_add ((sum_cntB fun c => ((c * (2 * u + 1) * (2 * t + 1) : ℕ) : ℝ≥0∞) *
            q true).trans_le (le_of_eq ?_)) (le_of_eq rfl)
          rw [nsmul_eq_mul]
          push_cast
          ring
        · exact zero_le) fun _ => p'
    exact Dom.mono hl (fun G hG => ⟨hG.1, fun _ => hG.2⟩) (le_of_eq (by simp))
  · have hl := dom_leaves (J := Unit) (one_atoms_z h hg hγ1 hγ p)
      (V := fun (G : OneL j M t u L → Fault) _ => besides true (oneV acc e G true))
      (fun c => if lead c.2 = prt true then {(c.2, injHalf c.2)} else ∅)
      (fun c c' hc => by
        rw [disjoint_left]
        intro y hy hy'
        split_ifs at hy hy' <;>
          try first | exact notMem_empty _ hy | exact notMem_empty _ hy'
        exact hc (Prod.ext rfl (Prod.ext_iff.mp ((mem_singleton.mp hy).symm.trans
          (mem_singleton.mp hy'))).1))
      (fun G _ c a hV => by
        change (if lead a = prt true then _ else 0) = true at hV
        split_ifs at hV with h1
        have h2 : ¬a = org := fun h => prt_ne_zero true (h1.symm.trans (h ▸ lead_org))
        have h4 : injHalf a = (false, (1, false)) := by
          rw [injHalf, h1]
          rfl
        have h6 : ∀ z, cellPar z (false, (1, false)) = (0 : Bool) := by decide
        refine ⟨(a, injHalf a), by rw [ite_eq_left h1]; exact mem_singleton_self _, ?_⟩
        change Bad (t := t) _ _ _ (injHalf a) _
        rw [stageE_oneSlot fun F a => hatE acc e F (false, a)]
        change slotErr _ _ (injHalf a) + (if a = org then _ else 0) = true at hV
        rw [ite_eq_right h2, add_zero, slotErr, h4] at hV
        simp only [h6, zero_mul, sum_const_zero, add_zero] at hV
        rw [h4]
        exact Or.inr (Or.inr hV))
      (q := fun _ => sideQ t u q (γ * β) (γ * g) lam true) (fun c a => by
        split_ifs with h1
        · have h4 : injHalf a = (false, (1, false)) := by
            rw [injHalf, h1]
            rfl
          rw [sum_singleton, h4]
          exact le_of_eq rfl
        · exact zero_le) fun _ => p'
    exact Dom.mono hl (fun G hG => ⟨hG.1, fun _ => hG.2⟩) (le_of_eq (by simp))

/-- **An error of the record at the first address.** -/
theorem covK_org (h : RepGood K q x β g lam ρ acc n e) (hg : 1 ≤ g) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (m : Bool) :
    CovK (oneK K) q {G : OneL j M t u L → Fault | oneV acc e G m org = true}
      (orgQ t u q (γ * β) (γ * g) lam m) := by
  classical
  have hmark : ∀ b, CovK (oneK K) q {G : OneL j M t u L → Fault |
      Mark cellPar (fun l => G (.inr (org, l))) b} (markW cellPar (2 * t + 1) (2 * u + 1) q b) :=
    fun b => Dom.mono (one_atoms_x h hγ1 hγ (Pat.triv j) {.inl (org, b)})
      (fun G hG => ⟨Pat.match_triv _, fun x hx => by
        rw [mem_singleton.mp hx]
        exact hG⟩) (le_of_eq (by simp))
  have hmarks : CovK (oneK K) q {G : OneL j M t u L → Fault |
      ∃ b ∈ actSlots, Mark cellPar (fun l => G (.inr (org, l))) b}
        ((5 * (2 * u + 1) * (2 * t + 1) : ℕ) * q true) := by
    refine Dom.mono (Dom.biUnion actSlots fun b _ => hmark b) (fun G hG => ?_)
      ((sum_cntB fun c => ((c * (2 * u + 1) * (2 * t + 1) : ℕ) : ℝ≥0∞) * q true).trans_le
        (le_of_eq ?_))
    · obtain ⟨b, hb, h1⟩ := hG
      exact Set.mem_iUnion₂.mpr ⟨b, hb, h1⟩
    · rw [nsmul_eq_mul]
      push_cast
      ring
  cases m
  · have hv : CovK (oneK K) q {G : OneL j M t u L → Fault |
        u + 1 ≤ #{k | Hit cellPar (fun l => G (.inr (org, l))) true k}}
          (voteC (2 * t + 1) u q 3) :=
      Dom.mono (one_atoms_x h hγ1 hγ (Pat.triv j) {.inr (org, true)})
        (fun G hG => ⟨Pat.match_triv _, fun x hx => by
          rw [mem_singleton.mp hx]
          exact hG⟩) (le_of_eq (by
            rw [Pat.wt_triv, one_mul, prod_singleton]
            rfl))
    refine Dom.mono (Dom.union hmarks hv) (fun G hG => ?_) le_rfl
    change voteX cellPar _ (decide (org = org)) = true at hG
    rw [decide_eq_true rfl] at hG
    obtain ⟨b, hb, h3⟩ := exists_cell_vote _ hG
    rcases b with b | b
    · exact Or.inl ⟨b, inl_mem_disjSum.mp hb, h3⟩
    · rw [mem_singleton.mp (inr_mem_disjSum.mp hb)] at h3
      exact Or.inr h3
  · have hs : ∀ (l : CellL t u) (k : Bool), CovK (oneK K) q {G : OneL j M t u L → Fault |
        G (.inr (org, l)) ∈ parK cellPar (fun _ => false) (fun _ => true) l k} (q k) := fun l k =>
      (Dom.base (B := Sites fun s : OneL j M t u L × Bool => {F : OneL j M t u L → Fault |
        F s.1 ∈ oneK K s.1 s.2}) (w := fun S => ∏ s ∈ S, q s.2) {(.inr (org, l), k)}).mono
          (fun G hG s hs => by
            rw [mem_singleton.mp hs]
            exact hG) (le_of_eq (prod_singleton _ _))
    have hb : CovK (oneK K) q {G : OneL j M t u L → Fault | Bad cellPar (fun _ => false)
        (fun l => G (.inr (org, l))) (true, (1, true))
          (hatE acc e (partGot (fun _ => acc) G G ()) (false, org))}
            (badC t (2 * u + 1) q (γ * β) (γ * g) lam 1) :=
      Dom.mono (one_atoms_z h hg hγ1 hγ (Pat.triv j) {(org, (true, (1, true)))})
        (fun G hG => ⟨Pat.match_triv _, fun x hx => by
          rw [mem_singleton.mp hx]
          have h1 := stageE_oneSlot (fun F a => hatE acc e F (false, a)) G org (acc := acc)
          rw [show injHalf (org : Addr j) = (true, (1, true)) from ite_eq_left lead_org] at h1
          change Bad _ _ _ (true, (1, true)) _
          rw [h1]
          exact hG⟩) (le_of_eq (by
            rw [Pat.wt_triv, one_mul, prod_singleton]
            rfl))
    have hq : ∀ k : Fin (2 * u + 1), CovK (oneK K) q {G : OneL j M t u L → Fault |
        G (.inr (org, .cpl true k rawSlot 0)) ∈ cplK false} (q false) := fun k =>
      (hs (.cpl true k rawSlot 0) false).mono (fun G hG => by
        rw [Set.mem_ofPred_eq, parK_cpl (by decide)]
        exact hG) le_rfl
    refine Dom.mono (Dom.union hb (Dom.union hmarks (Dom.union (Dom.iUnion hq)
      (hs (.mx rawSlot 0) false)))) (fun G hG => ?_) (le_of_eq ?_)
    · change slotErr _ _ (injHalf org) + (if org = org then _ else 0) = true at hG
      rw [show injHalf (org : Addr j) = (true, (1, true)) from ite_eq_left lead_org,
        ite_eq_left rfl] at hG
      rcases exists_org_bad _ hG with h1 | h1 | ⟨k, h1⟩ | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨k, h1⟩)))
      · exact Or.inr (Or.inr (Or.inr h1))
    · rw [orgQ, Bool.cond_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- The weight of an error of the decoded value of an injection with an accepted Bell pair. -/
noncomputable def pathStr (t u : ℕ) (q : Bool → ℝ≥0∞) (y : ℕ → ℝ≥0∞) (β g lam : ℝ≥0∞) (j : ℕ)
    (m : Bool) : ℝ≥0∞ :=
  (∑ l ∈ range (j + 1), y l + orgQ t u q β g lam m) +
    sideW (fun l => y l + leafStr (sideQ t u q β g lam m) l) j

/-- **An error of the decoded value**, without the bare qubit. -/
theorem covK_path (h : RepGood K q x β g lam ρ acc n e) (hg : 1 ≤ g) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (m : Bool) :
    CovK (oneK K) q {G : OneL j M t u L → Fault |
        pathTop (oneN acc n G m) + oneV acc e G m org +
          sideN m (oneN acc n G m + leafN (oneV acc e G m)) = true}
      (pathStr t u q (fun l => γ * x m l) (γ * β) (γ * g) lam j m) := by
  have h1 : CovK (oneK K) q {G : OneL j M t u L → Fault | pathTop (oneN acc n G m) = true}
      (∑ l ∈ range (j + 1), γ * x m l) :=
    Dom.comap' (B' := fun p : Pat j => {n | p.Match n}) (w' := Pat.wt fun l => γ * x m l)
      (fun G : OneL j M t u L → Fault => oneN acc n G m)
      (fun p : Pat j => Dom.mono (covK_besides h hg hγ1 hγ m p (Pat.triv j))
        (fun _ hG => ⟨hG, Pat.match_triv _⟩) (by rw [Pat.wt_triv, mul_one]))
      (pathTop_test (fun l => γ * x m l) j)
  have h2 : ∀ p : Bool → Pat j, CovK (oneK K) q {G : OneL j M t u L → Fault | ∀ i, (p i).Match
      (bif i then oneN acc n G m else leafN (besides m (oneV acc e G m)))}
        (famWt (fun i l => bif i then γ * x m l
          else leafStr (sideQ t u q (γ * β) (γ * g) lam m) l) p) := fun p =>
    Dom.mono (covK_besides h hg hγ1 hγ m (p true) (p false))
      (fun _ hG => ⟨hG true, hG false⟩) (by rw [famWt, Fintype.prod_bool]; rfl)
  have h3 : CovK (oneK K) q {G : OneL j M t u L → Fault |
      sideN m (oneN acc n G m + leafN (oneV acc e G m)) = true}
        (sideW (fun l => γ * x m l + leafStr (sideQ t u q (γ * β) (γ * g) lam m) l) j) := by
    refine Dom.mono (Dom.comap' (fun (G : OneL j M t u L → Fault) (i : Bool) =>
      bif i then oneN acc n G m else leafN (besides m (oneV acc e G m))) h2
        (Test1.comap (sideN_test m _ j) (fun N : Bool → Noise j => ∑ i, N i)
          fun p => test_sum p)) (fun G hG => ?_) (le_of_eq ?_)
    · change sideN m (∑ i : Bool, _) = true
      rw [Fintype.sum_bool]
      refine (sideN_congr m _ fun a ha => ?_).trans hG
      exact ite_eq_left ha
    · simp only [Fintype.sum_bool]
      rfl
  refine Dom.mono (Dom.union (Dom.union h1 (covK_org h hg hγ1 hγ m)) h3) (fun G hG => ?_) le_rfl
  rcases bool_or_of_add hG with hG | hG
  · rcases bool_or_of_add hG with hG | hG
    · exact Or.inl (Or.inl hG)
    · exact Or.inl (Or.inr hG)
  · exact Or.inr hG

/-- The kinds of faults of an injection with its bare qubit. -/
def injOneK (K : L → Bool → Set Fault) : OneL j M t u L ⊕ Unit → Bool → Set Fault :=
  Sum.elim (oneK K) fun _ => waitK

/-- **The weight of an error of an injection** in the picture `m`. -/
noncomputable def injStr (t u M : ℕ) (q : Bool → ℝ≥0∞) (y : ℕ → ℝ≥0∞) (β g lam ρ : ℝ≥0∞) (j : ℕ)
    (m : Bool) : ℝ≥0∞ :=
  ρ ^ (M + 1) + ((bif m then q false + q true else q true) + pathStr t u q y β g lam j m)

/-- **The weight of an error of one injection**, with the fault of the bare qubit. -/
theorem covK_injVal (h : RepGood K q x β g lam ρ acc n e) (hg : 1 ≤ g) (hγ1 : 1 ≤ γ)
    (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (m : Bool) :
    CovK (injOneK K) q {G : OneL j M t u L ⊕ Unit → Fault | injVal (pic m (G (.inr ()))).1.1
      (n (partGot (fun _ => acc) (G ∘ Sum.inl) (G ∘ Sum.inl) ()) m false)
        (fun a => injBit (fun x => G (.inl (.inr (a, x))))
          (e (partGot (fun _ => acc) (G ∘ Sum.inl) (G ∘ Sum.inl) ()) (false, a)) m a) m = true}
      (injStr t u M q (fun l => γ * x m l) (γ * β) (γ * g) lam ρ j m) := by
  have h1 : CovK (injOneK K) q {G : OneL j M t u L ⊕ Unit → Fault |
      acc (partGot (fun _ => acc) (G ∘ Sum.inl) (G ∘ Sum.inl) ()) = false} (ρ ^ (M + 1)) :=
    CovK.region (B := injOneK K) (g := Sum.inl) Sum.inl_injective
      (covK_part_exhaust (B := fun _ : Unit => K) (ρ := fun _ => ρ) (fun _ => h.reject) ())
  have h2 : CovK (injOneK K) q {G : OneL j M t u L ⊕ Unit → Fault |
      pathTop (oneN acc n (G ∘ Sum.inl) m) + oneV acc e (G ∘ Sum.inl) m org +
        sideN m (oneN acc n (G ∘ Sum.inl) m + leafN (oneV acc e (G ∘ Sum.inl) m)) = true} _ :=
    CovK.region (B := injOneK K) (g := Sum.inl) Sum.inl_injective (covK_path h hg hγ1 hγ m)
  have hs : ∀ k, CovK (injOneK K) q {G : OneL j M t u L ⊕ Unit → Fault | G (.inr ()) ∈ waitK k}
      (q k) := fun k =>
    (Dom.base (B := Sites fun s : (OneL j M t u L ⊕ Unit) × Bool =>
      {F : OneL j M t u L ⊕ Unit → Fault | F s.1 ∈ injOneK K s.1 s.2})
        (w := fun S => ∏ s ∈ S, q s.2) {(.inr (), k)}).mono
          (fun G hG s hs => by
            rw [mem_singleton.mp hs]
            exact hG) (le_of_eq (prod_singleton _ _))
  have h3 : CovK (injOneK K) q {G : OneL j M t u L ⊕ Unit → Fault |
      (pic m (G (.inr ()))).1.1 = true} (bif m then q false + q true else q true) := by
    cases m
    · refine (hs true).mono (fun G hG => ⟨fun h0 => ?_, ?_⟩) le_rfl
      · rw [Set.mem_ofPred_eq, h0] at hG
        exact Bool.false_ne_true hG
      · have h4 : (G (.inr ())).1.1.1 = true := hG
        simp [h4]
    · refine Dom.mono (Dom.union (hs false) (hs true)) (fun G hG => ?_) le_rfl
      have h0 : G (.inr ()) ≠ 0 := fun h0 => by
        rw [Set.mem_ofPred_eq, h0] at hG
        exact Bool.false_ne_true hG
      by_cases h4 : (G (.inr ())).1.1.1 = 0
      · exact Or.inl ⟨h0, by simp [h4]⟩
      · exact Or.inr ⟨h0, by simpa using h4⟩
  refine Dom.mono (Dom.union h1 (Dom.union h3 h2)) (fun G hG => ?_) le_rfl
  by_cases ha : acc (partGot (fun _ => acc) (G ∘ Sum.inl) (G ∘ Sum.inl) ()) = true
  · have h4 : oneN acc n (G ∘ Sum.inl) m =
        n (partGot (fun _ => acc) (G ∘ Sum.inl) (G ∘ Sum.inl) ()) m false := ite_eq_left ha
    have h5 : oneV acc e (G ∘ Sum.inl) m = fun a => injBit (fun x => G (.inl (.inr (a, x))))
        (e (partGot (fun _ => acc) (G ∘ Sum.inl) (G ∘ Sum.inl) ()) (false, a)) m a :=
      funext fun a => congrArg (fun e => injBit _ e m a) (ite_eq_left ha)
    cases hx : (pic m (G (.inr ()))).1.1
    · refine Or.inr (Or.inr ?_)
      rw [Set.mem_ofPred_eq, injVal, hx] at hG
      rw [Set.mem_ofPred_eq, h4, h5]
      refine Eq.trans ?_ hG
      exact congrArg (· + _) (add_zero _).symm
    · exact Or.inr (Or.inl hx)
  · exact Or.inl ((Bool.not_eq_true _).mp ha)

end One

end BiasedDirect

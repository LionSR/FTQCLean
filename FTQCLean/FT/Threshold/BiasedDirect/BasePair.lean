/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.StageNoise

/-!
# The physical Bell pair of two blocks

Two blocks of `2 t + 1` qubits are prepared in `|+⟩`, and the parity `Z ⊗ Z` of the blocks is
measured `2 u + 1` times. The pair is accepted if at most `a` rounds differ from the majority
(`BiasedDirect.basePair`).

The common value of the two blocks in the X picture is that of the first block; an error of the
second block relative to it needs a mark of a block, or `2 u + 1 - a` rounds with a dephasing fault,
since otherwise the pair is rejected (`BiasedDirect.repGood_basePair`). In the Z picture the blocks
have no relative error.

## Main statements

* `BiasedDirect.isRepBell_basePair`: the circuit prepares a Bell pair of level `0`.
* `BiasedDirect.repGood_basePair`: its quality.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Appendix D; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 15.5.
-/

open Finset WeightedCover
open scoped ENNReal

namespace BiasedDirect

open CSSTower FibonacciScheme

variable {t u a : ℕ}

/-- The labels of the circuit of the physical Bell pair. -/
abbrev BaseL (t u : ℕ) : Type := Lab Bool Unit (2 * t + 1) (2 * u + 1)

/-- The parity of both blocks. -/
def baseP (_ : Unit) (_ : Bool) : Bool := 1

/-- The majority of the records. -/
def baseV (r : BaseL t u → Bool) : Bool := BitTower.maj u fun k => r (.read () k)

/-- **The readout**: at most `a` rounds differ from the majority, and the majority is the frame of
the second block in the X picture. -/
def baseRead (a : ℕ) (r : BaseL t u → Bool) : Bool × Frame 0 :=
  (decide (#{k : Fin (2 * u + 1) | r (.read () k) ≠ baseV r} ≤ a),
    fun h m _ => bif m then 0 else bif h then baseV r else 0)

/-- The circuit of parity measurements of the two blocks. -/
noncomputable abbrev baseCirc (t u : ℕ) : Circuit Unit :=
  parCirc (2 * t + 1) (2 * u + 1) baseP (fun _ => true) (fun _ => false) [false, true] (by decide)
    (by decide)

/-- **The physical Bell pair of two blocks.** -/
noncomputable abbrev basePair (t u a : ℕ) : SelectCircuit (Bool × Frame 0) where
  toCircuit := { baseCirc t u with readout := baseRead a }
  sel _ := []

/-- The output qubits. -/
def baseOut (x : (Bool × Addr 0) × Fin (2 * t + 1)) : (basePair t u a).Q := Qb.data x.1.1 x.2

variable (F : BaseL t u → Fault)

/-- The acceptance. -/
noncomputable def baseAcc (a : ℕ) (F : BaseL t u → Fault) : Bool :=
  decide (#{k | roundX baseP F () k ≠ voteX baseP F ()} ≤ a)

/-- The error of the second block relative to the first one, in the X picture. -/
noncomputable def baseErr : Bool := outX baseP F false + outX baseP F true + voteX baseP F ()

/-- The errors of the pair. -/
noncomputable def baseN (m h : Bool) : Noise 0 := (!m && (h && baseErr F) : Bool)

/-- The errors of the blocks. In the Z picture a fault on the ancilla at the first block flips the
second one; it is written as a flip of all bits of the first block. -/
noncomputable def baseE (y : Bool × Addr 0) : LErr (2 * t + 1) :=
  ((errZ baseP (fun _ => true) F y.1 0).1, fun i => (errZ baseP (fun _ => true) F y.1 0).2 i +
    bif y.1 then 0 else ancZ baseP F () false)

/-- The common value of the two blocks. -/
def baseC (ω : BaseL t u → Bool) (m : Bool) : Bool :=
  bif m then tapeZ F ω () + ancZ baseP F () false
  else valX (fun _ => true) F ω 0 false + outX baseP F false

/-- The run of the circuit. -/
theorem run_basePair (ω : BaseL t u → Bool) : (basePair t u a).run F ω =
    (picRun (baseCirc t u) false F ω 0, picRun (baseCirc t u) true F ω 0) :=
  SelectCircuit.foldl_stepBoth_of_sel_nil (basePair t u a) F ω (basePair t u a).prog
    (fun _ _ => rfl) (0, 0)

/-- **The circuit prepares a Bell pair of level `0`.** -/
theorem isRepBell_basePair (t u a : ℕ) :
    IsRepBell (basePair t u a) baseOut (baseAcc a) baseN baseC baseE := by
  have hx := fun (F : BaseL t u → Fault) (ω : BaseL t u → Bool) =>
    place_x (S := baseP) (fr := fun _ => true) (mxd := fun _ => false) (ord := [false, true])
      (by decide) (by decide) F ω 0
  have hz := fun (F : BaseL t u → Fault) (ω : BaseL t u → Bool) =>
    place_z (S := baseP) (fr := fun _ => true) (mxd := fun _ => false) (ord := [false, true])
      (by decide) (by decide) F ω 0 (w := fun _ => 0) (e := fun _ => 0) (fun _ _ => rfl)
        fun _ h => absurd h.symm Bool.false_ne_true
  have hrec : ∀ F ω k, (basePair t u a).recOf ((basePair t u a).run F ω) (.read () k) =
      valX (fun _ => true) F ω 0 true + valX (fun _ => true) F ω 0 false +
        roundX baseP F () k := fun F ω k => by
    rw [run_basePair]
    refine ((hx F ω).1 () k).trans (congrArg (· + _) ?_)
    rw [Fintype.sum_bool]
    exact congrArg₂ (· + ·) (one_mul _) (one_mul _)
  have hV : ∀ F ω, baseV ((basePair t u a).recOf ((basePair t u a).run F ω)) =
      valX (fun _ => true) F ω 0 true + valX (fun _ => true) F ω 0 false +
        voteX baseP F () := fun F ω => by
    rw [baseV, voteX, ← BiasedRep.maj_const_add]
    exact congrArg (BitTower.maj u) (funext fun k => hrec F ω k)
  refine ⟨fun h => ?_, fun F ω => ?_, fun F ω => ?_, fun F m => ?_⟩
  · have h1 := (basePair t u a).complete (.anc () 0 : BaseL t u)
    rw [h] at h1
    exact List.not_mem_nil h1
  · change decide (#{k : Fin (2 * u + 1) | (basePair t u a).recOf ((basePair t u a).run F ω)
      (.read () k) ≠ baseV ((basePair t u a).recOf ((basePair t u a).run F ω))} ≤ a) = _
    rw [baseAcc, hV]
    simp only [hrec, ne_eq, add_right_inj]
  · refine ⟨fun m y => bif m then baseC F ω true
      else valX (fun _ => true) F ω 0 y.1 + outX baseP F y.1, ⟨fun y => ?_, fun y i => ?_⟩,
        fun m h => ?_⟩
    · rw [run_basePair]
      exact (hx F ω).2 y.1 rfl
    · rw [run_basePair]
      refine ((hz F ω).2 y.1 rfl i).trans ?_
      change 0 + shiftZ baseP [false, true] F ω y.1 + _ =
        tapeZ F ω () + ancZ baseP F () false + (_ + bif y.1 then 0 else ancZ baseP F () false)
      have h1 : shiftZ baseP [false, true] F ω y.1 =
          tapeZ F ω () + bif y.1 then ancZ baseP F () false else 0 := by
        rw [shiftZ, Fintype.sum_unique]
        refine (one_mul _).trans (congrArg (_ + ·) ?_)
        cases y.1
        · rfl
        · exact add_zero _
      rw [h1]
      generalize (errZ baseP (fun _ => true) F y.1 0).2 i = c
      cases y.1
      · simp only [Bool.cond_false]
        grind
      · simp only [Bool.cond_true]
        grind
    · refine ⟨fun _ => baseC F ω m, rfl, fun b => ?_⟩
      change _ + (bif m then 0 else bif h then
        baseV ((basePair t u a).recOf ((basePair t u a).run F ω)) else 0) =
          (!m && (h && baseErr F) : Bool) + baseC F ω m
      rw [hV]
      cases m
      · cases h
        · exact add_comm _ _
        · change valX _ F ω 0 true + outX baseP F true + (valX _ F ω 0 true +
            valX _ F ω 0 false + voteX baseP F ()) = (outX baseP F false + outX baseP F true +
              voteX baseP F ()) + (valX _ F ω 0 false + outX baseP F false)
          grind
      · exact add_comm _ _
  · cases m
    · refine ⟨fun l => if l = .fresh false 0 then 1 else 0, fun ω => ?_⟩
      change valX (fun _ => true) F _ 0 false + _ = valX (fun _ => true) F ω 0 false + _ + 1
      have h1 : valX (fun _ => true) F (ω + fun l => if l = .fresh false 0 then 1 else 0) 0 false =
          valX (fun _ => true) F ω 0 false + 1 := by
        simp only [valX, ite_true, Pi.add_apply, Lab.fresh.injEq, true_and]
        rw [sum_congr rfl fun i _ => add_right_comm (ω (.fresh false i)) _ _, sum_add_distrib,
          sum_ite_eq' univ (0 : Fin (2 * t + 1)) fun _ => (1 : Bool)]
        simp
      rw [h1]
      exact add_right_comm _ _ _
    · refine ⟨fun l => if l = .anc () 0 then 1 else 0, fun ω => ?_⟩
      change tapeZ F _ () + _ = tapeZ F ω () + _ + 1
      have h1 : tapeZ F (ω + fun l => if l = .anc () 0 then 1 else 0) () = tapeZ F ω () + 1 := by
        simp only [tapeZ, Pi.add_apply, Lab.anc.injEq, true_and]
        rw [sum_congr rfl fun i _ => add_right_comm (ω (.anc () i)) _ _, sum_add_distrib,
          sum_ite_eq' univ (0 : Fin (2 * u + 1)) fun _ => (1 : Bool)]
        simp
      rw [h1]
      exact add_right_comm _ _ _

/-! ### The quality -/

/-- The weight of a mark of one of the two blocks. -/
noncomputable def baseM (t u : ℕ) (q : Bool → ℝ≥0∞) : ℝ≥0∞ :=
  (2 * ((2 * u + 1) * (2 * t + 1)) : ℕ) * q true

/-- The weight of `m` rounds with a dephasing fault. -/
noncomputable def baseW (t u : ℕ) (q : Bool → ℝ≥0∞) (m : ℕ) : ℝ≥0∞ :=
  ((2 * u + 1).choose m : ℕ) * (((2 * (2 * t + 1) + 2 : ℕ) : ℝ≥0∞) * q false) ^ m

/-- The kinds of faults of the circuit. -/
abbrev baseK (t u : ℕ) : BaseL t u → Bool → Set Fault :=
  parK baseP (fun _ => true) fun _ => false

open scoped Classical in
/-- **A mark, or several rounds with a dephasing fault.** -/
theorem covK_base (q : Bool → ℝ≥0∞) (m : ℕ) :
    CovK (baseK t u) q {F | (∃ b, Mark baseP F b) ∨ m ≤ #{k | Hit baseP F () k}}
      (baseM t u q + baseW t u q m) := by
  have hb : ∀ T : Finset ((Unit × BaseL t u) × Bool),
      Dom (Sites fun s : BaseL t u × Bool => {F : BaseL t u → Fault | F s.1 ∈ baseK t u s.1 s.2})
        (fun S => ∏ s ∈ S, q s.2) (Set.univ ∩ Sites (locOn baseP (fun _ => true) (fun _ => false)
          fun (F : BaseL t u → Fault) l => F l.2) T) (1 * ∏ c ∈ T, q c.2) := fun T => by
    have hinj : Set.InjOn (fun c : (Unit × BaseL t u) × Bool => (c.1.2, c.2)) T :=
      fun c _ c' _ h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        exact Prod.ext (Prod.ext rfl h1) h2
    refine (Dom.base (T.image fun c => (c.1.2, c.2))).mono (fun F hF s hs => ?_) (le_of_eq ?_)
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp hs
      exact hF.2 c hc
    · rw [prod_image hinj, one_mul]
  have ha := stage_atoms_x hb m
  refine ((Dom.iUnion fun b : Bool => ha {.inl ((), b)}).union (ha {.inr ((), ())})).mono
    (fun F hF => ?_) (le_of_eq ?_)
  · rcases hF with ⟨b, hb⟩ | hF
    · refine Or.inl (Set.mem_iUnion.mpr ⟨b, Set.mem_univ _, fun x hx => ?_⟩)
      rw [mem_singleton.mp hx]
      exact hb
    · refine Or.inr ⟨Set.mem_univ _, fun x hx => ?_⟩
      rw [mem_singleton.mp hx]
      exact hF
  · simp only [prod_singleton, Sum.elim_inl, Sum.elim_inr, one_mul, Fintype.sum_bool]
    have h1 : ∀ b, cntB baseP b = 1 := by decide
    have h2 : ∀ b, cntZ baseP b = 2 := by decide
    rw [markW, markW, h1, h1, voteW, h2, baseM, baseW, ← add_mul, ← Nat.cast_add]
    refine congrArg (fun c : ℕ => (c : ℝ≥0∞) * q true + _) ?_
    ring

/-- **The errors of the blocks.** -/
theorem covK_baseE (q : Bool → ℝ≥0∞) (s : Bool × Addr 0 → LPat (2 * t + 1)) :
    CovK (baseK t u) q {F | ∀ y, (s y).Match (baseE F y)}
      (∏ y, (s y).wt (((2 * u + 1) * (2 * t + 1) : ℕ) * q true) 1
        ((2 * u + 2 : ℕ) * q false)) := by
  classical
  have hb : ∀ (s : Unit × Bool → LPat (2 * t + 1)) (T : Finset ((Unit × BaseL t u) × Bool)),
      Dom (Sites fun s : BaseL t u × Bool => {F : BaseL t u → Fault | F s.1 ∈ baseK t u s.1 s.2})
        (fun S => ∏ s ∈ S, q s.2) (Set.univ ∩ ((⋂ x, {_F | (s x).Match 0}) ∩
          Sites (locOn baseP (fun _ => true) (fun _ => false)
            fun (F : BaseL t u → Fault) l => F l.2) T))
              (1 * ((∏ x, (s x).wt 0 1 0) * ∏ c ∈ T, q c.2)) := fun s T => by
    have hinj : Set.InjOn (fun c : (Unit × BaseL t u) × Bool => (c.1.2, c.2)) T :=
      fun c _ c' _ h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        exact Prod.ext (Prod.ext rfl h1) h2
    by_cases h0 : ∀ x, (s x).Match 0
    · refine (Dom.base (T.image fun c => (c.1.2, c.2))).mono (fun F hF s hs => ?_) (le_of_eq ?_)
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp hs
        exact hF.2.2 c hc
      · rw [prod_image hinj, one_mul, prod_congr rfl fun x _ => LPat.wt_of_match_zero (h0 x),
          prod_const_one, one_mul]
    · refine Dom.empty.mono (fun F hF => h0 fun x => ?_) le_rfl
      exact Set.mem_iInter.mp hF.2.1 x
  have ha := stage_atoms_z (E := fun _ _ => 0) (βf := fun _ => 0) (gf := fun _ => 1)
    (lf := fun _ => 0) (fun _ => le_rfl) hb (fun x => s (x.2, ())) ∅
  refine ha.mono (fun F hF => ⟨⟨Set.mem_univ _, fun x _ => ?_⟩, fun x hx =>
    absurd hx (notMem_empty x)⟩) (le_of_eq ?_)
  · have h1 := hF (x.2, ())
    have h2 : ∀ c : LPat (2 * t + 1), c.Match (baseE F (x.2, ())) →
        c.Match (errZ baseP (fun _ => true) F x.2 0) := by
      intro c hc
      rcases c with _ | c
      · exact hc
      · intro i hi
        obtain ⟨h3, h4⟩ := hc i hi
        refine ⟨h3, Eq.trans (Eq.symm ?_) h4⟩
        have h6 : (false || decide (Mark baseP F x.2)) = false := h3
        have h5 : ¬Mark baseP F x.2 := of_decide_eq_false (Bool.or_eq_false_iff.mp h6).2
        refine (congrArg (_ + ·) ?_).trans (add_zero _)
        cases hx : x.2
        · rw [hx] at h5
          exact ancZ_eq_zero F h5 ()
        · rfl
    exact h2 _ h1
  · have h1 : ∀ b, cntB baseP b = 1 := by decide
    have h2 : ∀ f : Bool × Addr 0 → ℝ≥0∞, ∏ y, f y = ∏ b, f (b, ()) := fun f => by
      rw [Fintype.prod_prod_type]
      exact prod_congr rfl fun b _ => Fintype.prod_unique (ι := Unit) fun a => f (b, a)
    rw [prod_empty, mul_one, one_mul, h2, Fintype.prod_prod_type, Fintype.prod_unique]
    refine prod_congr rfl fun b _ => ?_
    change LPat.wt (0 + markW baseP (2 * t + 1) (2 * u + 1) q b) 1
      (0 + flipW baseP (fun _ => true) (2 * u + 1) q b false) (s (b, ())) = _
    rw [markW, flipW, cntF, h1, zero_add, zero_add, one_mul]
    rfl

theorem pat_zero (c : Pat 0) : c = Pat.full 0 ∨ c = Pat.triv 0 := by
  cases c
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **The quality of the physical Bell pair.** -/
theorem repGood_basePair (q : Bool → ℝ≥0∞) (ha : a ≤ u) :
    RepGood (baseK t u) q (fun m _ => bif m then 0 else baseM t u q + baseW t u q (2 * u + 1 - a))
      (((2 * u + 1) * (2 * t + 1) : ℕ) * q true) 1 ((2 * u + 2 : ℕ) * q false)
        (baseM t u q + baseW t u q (a + 1)) (baseAcc a) baseN baseE := by
  classical
  -- rounds without marks
  have hit : ∀ F : BaseL t u → Fault, ¬(∃ b, Mark baseP F b) → ∀ k,
      roundX baseP F () k = true → Hit baseP F () k := fun F hm k hk =>
    hit_of_roundX F (fun b _ hb => hm ⟨b, hb⟩) hk
  have hcard : ∀ F : BaseL t u → Fault, #{k | roundX baseP F () k = false} +
      #{k | roundX baseP F () k = true} = 2 * u + 1 := fun F => by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * u + 1))))
      fun k => roundX baseP F () k = false
    simp only [Bool.not_eq_false, card_univ, Fintype.card_fin] at h1
    exact h1
  refine ⟨fun p => ?_, fun p s => ?_, ?_⟩
  · rcases pat_zero (p false) with h0 | h0
    · refine CovK.empty.mono (fun F hF => ?_) le_rfl
      have h1 := hF.2 false
      rw [h0, Pat.match_full] at h1
      exact Bool.false_ne_true h1
    · rw [Fintype.prod_bool, h0, Pat.wt_triv, mul_one]
      rcases pat_zero (p true) with h1 | h1
      · rw [h1, Pat.wt_full]
        refine (covK_base q (2 * u + 1 - a)).mono (fun F hF => ?_) le_rfl
        by_cases hm : ∃ b, Mark baseP F b
        · exact Or.inl hm
        · right
          have h2 : baseErr F = true := by
            have h3 := hF.2 true
            rw [h1, Pat.match_full] at h3
            exact h3
          have h3 : ∀ b, outX baseP F b = 0 := fun b =>
            outX_eq_zero F fun hb => hm ⟨b, hb⟩
          rw [baseErr, h3, h3, add_zero, zero_add] at h2
          have h4 := of_decide_eq_true hF.1
          rw [h2] at h4
          simp only [ne_eq, Bool.not_eq_true] at h4
          have h5 := card_le_card (s := ({k | roundX baseP F () k = true} : Finset _))
            (t := ({k | Hit baseP F () k} : Finset _)) fun k hk =>
              mem_filter.mpr ⟨mem_univ k, hit F hm k (mem_filter.mp hk).2⟩
          have h6 := hcard F
          omega
      · rw [h1, Pat.wt_triv]
        exact CovK.one
  · by_cases h0 : ∃ h, p h = Pat.full 0
    · obtain ⟨h, h0⟩ := h0
      refine CovK.empty.mono (fun F hF => ?_) le_rfl
      have h1 := hF.2.1 h
      rw [h0, Pat.match_full] at h1
      exact Bool.false_ne_true h1
    · refine (covK_baseE q s).mono (fun F hF => hF.2.2) (le_of_eq ?_)
      refine (one_mul _).symm.trans (congrArg (· * _) (prod_eq_one fun h _ => ?_).symm)
      rw [(pat_zero (p h)).resolve_left fun h1 => h0 ⟨h, h1⟩, Pat.wt_triv]
  · refine (covK_base q (a + 1)).mono (fun F hF => ?_) le_rfl
    by_cases hm : ∃ b, Mark baseP F b
    · exact Or.inl hm
    · right
      have h1 : ¬#{k | roundX baseP F () k ≠ voteX baseP F ()} ≤ a := of_decide_eq_false hF
      have h5 := card_le_card (s := ({k | roundX baseP F () k = true} : Finset _))
        (t := ({k | Hit baseP F () k} : Finset _)) fun k hk =>
          mem_filter.mpr ⟨mem_univ k, hit F hm k (mem_filter.mp hk).2⟩
      cases h2 : voteX baseP F ()
      · rw [h2] at h1
        simp only [ne_eq, Bool.not_eq_false] at h1
        omega
      · have h3 := BiasedRep.le_card_of_maj_ne (v := fun k => roundX baseP F () k) fun h =>
          Bool.false_ne_true (h.symm.trans h2)
        have h4 : #{k | roundX baseP F () k ≠ 0} = #{k | roundX baseP F () k = true} :=
          congrArg card (filter_congr fun k _ => iff_of_eq (Bool.not_eq_false _))
        omega

theorem circK_basePair : circK (basePair t u a).toCircuit = baseK t u := by
  funext l
  exact circK_eq (basePair t u a).toCircuit (x := (l, parOp baseP (fun _ => true) _ l))
    (List.mem_map_of_mem (mem_labList (by decide) l))

end BiasedDirect

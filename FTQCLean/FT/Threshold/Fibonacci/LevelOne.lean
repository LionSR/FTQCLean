/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.LevelOneTriples

/-!
# Bell pairs of level one

The preparation of a Bell pair of level one from twelve physical pairs, by block teleportation, with
the errors of an accepted pair in the normal form of
`FTQCLean.FT.Threshold.Fibonacci.LevelOneCodes`. The strengths of the errors follow from the
numbers of the assignments of one, two and three faults, and from the numbers of all sets of three
and four locations for the rest: to first order an output qubit has the errors of one location in
the X picture and of two in the Z picture.

## Main definitions

* `FibonacciScheme.normN`: the normal form of the errors.
* `FibonacciScheme.noise₁`: the errors of a pair of level one.

## Main statements

* `FibonacciScheme.isBell_one`: the output is a Bell pair of level one with these errors.
* `FibonacciScheme.good_one`: their strengths, and the probability of rejection.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section IV C (the improved bound at level one); D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Section 13.1.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace FibonacciScheme

/-! ### The bits of an assignment of faults -/

section Bits

variable {M : ℕ} (m : Bool)

/-- The bits of a source with the fault `f`. -/
def srcVal : Src → Fault → Bool × Bool
  | .inl (_, h), f => (if h = m then (pic m f).1.1 else (pic m f).1.1 + (pic m f).1.2, false)
  | .inr (.inl _, _), f => (pic m f).1
  | .inr (.inr s, _), f => (leafB m (fun _ => false) (.inr s) f, false)

/-- The location of a source. -/
def srcLoc : Src → BlockL 0 M (Fin 3)
  | .inl (i, h) =>
    .inl ⟨i, firstOk fun _ => true, if h = m then (if m then 0 else 1) else 2⟩
  | .inr (s, k) => .inr (Addr.cons k (), leafL m s)

theorem srcLoc_injective : Function.Injective (srcLoc (M := M) m) := by
  rintro (⟨i, h⟩ | ⟨s, k⟩) (⟨i', h'⟩ | ⟨s', k'⟩) hs
  · have h1 := Sum.inl_injective hs
    have h2 : i = i' := congrArg Sigma.fst h1
    subst h2
    have h3 := sigma_mk_injective (β := fun _ : InPair => Fin (M + 1) × Fin 3) h1
    have h4 : (if h = m then (if m then 0 else 1) else 2 : Fin 3) =
      if h' = m then (if m then 0 else 1) else 2 := congrArg Prod.snd h3
    have h5 : ∀ m h h' : Bool, (if h = m then (if m then 0 else 1) else 2 : Fin 3) =
      (if h' = m then (if m then 0 else 1) else 2) → h = h' := by decide
    rw [h5 m h h' h4]
  · exact absurd hs Sum.inl_ne_inr
  · exact absurd hs Sum.inr_ne_inl
  · have h1 := Sum.inr_injective hs
    have h2 : k = k' := Addr.cons_inj (congrArg Prod.fst h1)
    rw [leafL_injective m (congrArg Prod.snd h1), h2]

/-- The contribution of a source with a fault to the code word. -/
def srcC (s : Src) (f : Fault) : ℕ := srcCode m s (srcVal m s f)

/-- **The bits** of an assignment of faults. -/
def bitsOf (F : BlockL 0 M (Fin 3) → Fault) : ℕ → Bool :=
  (faultCode (srcC m) (F ∘ srcLoc m) srcList).testBit

theorem codeBit_add (R R' O O' : Bool → Fin 4 → Bool) :
    codeBit m (R + R') (O + O') = codeBit m R O + codeBit m R' O' := by
  funext i
  fin_cases i
  · exact par_add _ _
  · exact par_add _ _
  · exact par_add _ _
  · exact par_add _ _
  · exact (congrArg₂ (· + ·) (lg_add m _ _) (lg_add m _ _)).trans (add_add_add_comm _ _ _ _)
  · exact (congrArg₂ (· + ·) (lg_add m _ _) (lg_add m _ _)).trans (add_add_add_comm _ _ _ _)
  all_goals rfl

/-- The bits are those of the sums of the contributions to the records and the output blocks. -/
theorem testBit_faultCode (G : Src → Fault) (i : Fin 14) : ∀ L : List Src,
    (faultCode (srcC m) G L).testBit i =
      codeBit m (L.map fun s => recC m s (srcVal m s (G s))).sum
        (L.map fun s => outC m s (srcVal m s (G s))).sum i
  | [] => by
    change (0 : ℕ).testBit i = codeBit m 0 0 i
    rw [Nat.zero_testBit]
    revert i
    cases m <;> decide
  | s :: L => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, codeBit_add, Pi.add_apply,
      ← testBit_faultCode G i L]
    change (srcCode m s (srcVal m s (G s)) ^^^ faultCode (srcC m) G L).testBit i = _
    rw [Nat.testBit_xor, srcCode, Nat.testBit_ofBits_lt _ _ i.isLt]
    rfl

/-- The errors of a source are its bit, on the side that is read. -/
theorem srcN_one (σ : Fin 3 → Bool) (F : BlockL 0 M (Fin 3) → Fault) (s : Src) :
    srcN m σ (inN (fun _ => true) noise₀ F) (fun l => F (.inr l)) s =
      sideV σ s (srcVal m s (F (srcLoc m s))) := by
  rcases s with ⟨i, h⟩ | ⟨e | ⟨h, b⟩, k⟩
  · change noise₀ _ m h = if h = m then _ else _
    by_cases hm : h = m
    · rw [noise₀, ite_eq_left hm, ite_eq_left hm]
      simp only [srcLoc, hm, ite_true]
      rfl
    · rw [noise₀, ite_eq_right hm, ite_eq_right hm]
      simp only [srcLoc, hm, ite_false]
      rfl
  · change sideF (σ e) _ = bif σ e then _ else _
    cases σ e <;> rfl
  · cases b <;> rfl

/-- The errors of the measured block `h`. -/
def recN (F : BlockL 0 M (Fin 3) → Fault) (h : Bool) : Noise 1 :=
  testN false (inN (fun _ => true) noise₀ F) (fun l => F (.inr l)) m h

/-- The errors of the output block `h`. -/
def outN₀ (F : BlockL 0 M (Fin 3) → Fault) (h : Bool) : Noise 1 :=
  outN false (inN (fun _ => true) noise₀ F) (fun l => F (.inr l)) m h

theorem sum_srcList (L : List Src) (f : Src → Bool) :
    ∑ i ∈ L.toFinset, f i = (srcList.map fun s => decide (s ∈ L.toFinset) && f s).sum := by
  rw [← List.sum_toFinset _ srcList_nodup, show srcList.toFinset = univ from
    eq_univ_of_forall mem_srcList, ← sum_filter_add_sum_filter_not univ (· ∈ L.toFinset)]
  have h1 : ∑ s ∈ univ.filter (¬ · ∈ L.toFinset), (decide (s ∈ L.toFinset) && f s) = 0 :=
    sum_eq_zero fun s hs => by rw [decide_eq_false (mem_filter.mp hs).2, Bool.false_and]; rfl
  rw [h1, add_zero, filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun s hs => by rw [decide_eq_true hs, Bool.true_and]

theorem sum_apply₂ (L : List Src) (f : Src → Bool → Fin 4 → Bool) (h : Bool) (k : Fin 4) :
    (L.map f).sum h k = (L.map fun s => f s h k).sum := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    rfl

/-- **The bits of an assignment** are those of the errors of the measured and the output blocks. -/
theorem bitsOf_eq (F : BlockL 0 M (Fin 3) → Fault) (i : Fin 14) : bitsOf m F i =
    codeBit m (fun h k => (recN m F h).sub k) (fun h k => (outN₀ m F h).sub k) i := by
  rw [bitsOf, testBit_faultCode]
  refine congrFun (congrArg₂ (codeBit m) ?_ ?_) i
  · funext h k
    rw [recN, testN_eq m (sideT h) _ _ false h rfl (by cases h <;> rfl), Noise.sub_node,
      sum_apply₂]
    refine Eq.trans ?_ (sum_srcList _ _).symm
    refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
    rw [srcN_one]
    rfl
  · funext h k
    rw [outN₀, sub_outN m (fun _ => false) _ _ false h rfl, sum_apply₂]
    refine Eq.trans ?_ (sum_srcList _ _).symm
    refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
    rw [srcN_one]
    rfl

end Bits

/-! ### The normal form of the errors -/

section Normal

variable {M : ℕ} {m : Bool}

/-- **The normal form** of the errors of the output block `h`. -/
def normN (m : Bool) (b : ℕ → Bool) (h : Bool) : Noise 1 :=
  Noise.node (j := 0) (isTop b h) fun k => isLeaf m b h k

/-- The common change of the value by the normal form. -/
def normS (b : ℕ → Bool) : Bool :=
  bif b 2 && b 3 then 0 else bif b 2 then b 5 else bif b 3 then b 4 else b 4 && b 5

/-- Errors of level one can be changed by a codeword. -/
theorem Carries.change {w : Addr 1 → Bool} {n n' : Noise 1} {u : Bool} (h : Carries m w n u)
    (hp : par (fun k => (n.sub k).top + (n'.sub k).top + (n.top + n'.top) * lv m k) = 0) :
    Carries m w n' (u + lg m fun k => (n.sub k).top + (n'.sub k).top +
      (n.top + n'.top) * lv m k) := by
  obtain ⟨c, hc, h1⟩ := h
  have h2 : IsCw m (fun a : Addr 1 => (n.sub a.fst).top + (n'.sub a.fst).top +
      (n.top + n'.top) * lv m a.fst) (lg m fun k => (n.sub k).top + (n'.sub k).top +
        (n.top + n'.top) * lv m k) := ⟨_, hp, rfl, fun k => rfl⟩
  refine ⟨_, hc.add h2, fun a => ?_⟩
  rw [h1]
  change (n.sub a.fst).top + n.top * (lv m a.fst * 1) + c a =
    (n'.sub a.fst).top + n'.top * (lv m a.fst * 1) + (c a + _)
  grind

theorem leafAt_spec : ∀ (m c : Bool) (O : Fin 4 → Bool), par (fun k => leafAt m c O == k) = 1 ∧
    lg m (fun k => leafAt m c O == k) = c := by
  decide +kernel

/-- The checks and the logical value of the normal form. -/
theorem par_isLeaf (b : ℕ → Bool) (h : Bool) :
    par (isLeaf m b h) = b (bif h then 3 else 2) ∧
      lg m (isLeaf m b h) = (b (bif h then 3 else 2) && leafC b h) := by
  have h1 : isLeaf m b h = fun k => b (bif h then 3 else 2) &&
    (leafAt m (leafC b h) (fun k => b ((bif h then 10 else 6) + k)) == k) := rfl
  obtain ⟨h2, h3⟩ := leafAt_spec m (leafC b h) fun k => b ((bif h then 10 else 6) + k)
  rw [h1]
  cases b (bif h then 3 else 2)
  · cases m <;> exact ⟨rfl, rfl⟩
  · exact ⟨h2, h3⟩

theorem rule_zero : ∀ (m : Bool) (v : Fin 4 → Bool),
    ruleF m (fun _ => false) v = par v ∧ ruleV m (fun _ => false) v = lg m v := by
  decide +kernel

/-- The decoder at level one. -/
theorem decN_one (n : Noise 1) : decN m n =
    (par fun k => (n.sub k).top, lg m (fun k => (n.sub k).top) + n.top) := by
  obtain ⟨h1, h2⟩ := rule_zero m fun k => (n.sub k).top
  exact Prod.ext h1 (congrArg (· + n.top) h2)

/-- **The normal form is equivalent to the errors** of an accepted pair, up to a common change of
the value. -/
theorem carries_normN (F : BlockL 0 M (Fin 3) → Fault) (hok : okBits (bitsOf m F) = true)
    {w : Addr 1 → Bool} {u : Bool} (h : Bool)
    (hw : Carries m w (blockNoise false (fun _ => true) noise₀ F m h) u) :
    Carries m w (normN m (bitsOf m F) h) (u + normS (bitsOf m F)) := by
  set b := bitsOf m F with hb
  obtain ⟨O, hOd⟩ : ∃ O : Fin 4 → Bool, O = (outN₀ m F h).sub := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : Fin 4 → Bool, R = (recN m F h).sub := ⟨_, rfl⟩
  have hO : par O = b (bif h then 3 else 2) := by
    rw [hb, hOd]
    cases h
    · exact (bitsOf_eq m F 2).symm
    · exact (bitsOf_eq m F 3).symm
  have hL : lg m R + lg m O = b (bif h then 5 else 4) := by
    rw [hb, hOd, hRd]
    cases h
    · exact (bitsOf_eq m F 4).symm
    · exact (bitsOf_eq m F 5).symm
  have ht : (blockNoise false (fun _ => true) noise₀ F m h).top = lg m R := by
    change false + false + (decN m (recN m F h)).2 = _
    rw [decN_one, hRd]
    change false + false + (lg m (recN m F h).sub + (false + false + false + false)) = _
    grind
  obtain ⟨h1, h2⟩ := par_isLeaf (m := m) b h
  have h3 : (fun k => ((blockNoise false (fun _ => true) noise₀ F m h).sub k).top +
      ((normN m b h).sub k).top + ((blockNoise false (fun _ => true) noise₀ F m h).top +
        (normN m b h).top) * lv m k) =
      (O + isLeaf m b h) + fun k => (lg m R + isTop b h) * lv m k := by
    funext k
    rw [ht, hOd]
    rfl
  have h4 : ∀ t : Bool, par (fun k => t * lv m k) = 0 ∧ lg m (fun k => t * lv m k) = t := by
    cases m <;> decide
  have h5 := hw.change (n' := normN m b h) (by
    rw [h3, par_add, par_add, (h4 _).1, hO, h1]
    grind)
  refine h5.congr (fun _ => rfl) rfl ?_
  rw [h3, lg_add, lg_add, (h4 _).2, h2]
  have h6 : ∀ x y z : Bool, y + z + (x + isTop b h) = x + y + z + isTop b h := fun x y z => by ring
  rw [h6, hL]
  have h7 : ∀ b2 b3 b4 b5 : Bool,
      (bif b2 && b3 then 0 else bif b2 then b5 else bif b3 then b4 else b4 && b5) =
        b4 + (b2 && (bif b2 && b3 then b4 else b4 ^^ b5)) + (!b2 && !b3 && b4 && !b5) ∧
      (bif b2 && b3 then 0 else bif b2 then b5 else bif b3 then b4 else b4 && b5) =
        b5 + (b3 && (bif b2 && b3 then b5 else b4 ^^ b5)) + (!b2 && !b3 && b5 && !b4) := by
    decide
  cases h
  · exact congrArg (u + ·) (h7 (b 2) (b 3) (b 4) (b 5)).1
  · exact congrArg (u + ·) (h7 (b 2) (b 3) (b 4) (b 5)).2

/-- **The errors of a pair of level one**: the normal form when the checks of the records vanish. -/
def noise₁ (F : BlockL 0 M (Fin 3) → Fault) (m h : Bool) : Noise 1 :=
  bif okBits (bitsOf m F) then normN m (bitsOf m F) h
  else blockNoise false (fun _ => true) noise₀ F m h

/-- **The preparation of a Bell pair of level one.** -/
theorem isBell_one (M : ℕ) : IsBell (blockStage false M bell₀ Prod.fst) (blockOut false)
    (blockAcc false (fun _ => true) noise₀) noise₁ fun F ω m =>
      blockVal (fun _ => true) value₀ F ω 0 m +
        bif okBits (bitsOf m F) then normS (bitsOf m F) else 0 := by
  refine (isBell_blockStage false M isBell_bell₀).congr
    (fun F m => bif okBits (bitsOf m F) then normS (bitsOf m F) else 0) fun F m h w u hw => ?_
  change Carries m w (bif okBits (bitsOf m F) then _ else _) _
  cases hok : okBits (bitsOf m F)
  · exact hw.congr (fun _ => rfl) rfl (add_zero u)
  · exact carries_normN F hok h hw

end Normal

/-! ### The strengths of the errors -/

section Strengths

variable {M : ℕ} {q : ℝ≥0∞}

theorem srcCode_zero : ∀ m s, srcCode m s (false, false) = 0 := by decide +kernel

theorem srcC_mem (m : Bool) (s : Src) (f : Fault) (h : srcC m s f ≠ 0) :
    srcC m s f ∈ srcCodes m s := by
  have one : ∀ b : Bool, srcCode m s (b, false) ≠ 0 →
      srcCode m s (b, false) ∈ [srcCode m s (true, false)] := fun b hb => by
    cases b
    · exact absurd (srcCode_zero m s) hb
    · exact List.mem_singleton_self _
  rcases s with ⟨i, h'⟩ | ⟨e | s, k⟩
  · exact one _ h
  · change srcCode m _ (pic m f).1 ≠ 0 at h
    change srcCode m _ (pic m f).1 ∈ [_, _, _]
    rcases h0 : (pic m f).1 with ⟨a, b⟩
    rw [h0] at h
    cases a <;> cases b
    · exact absurd (srcCode_zero m _) h
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact one _ h

theorem srcC_zero (m : Bool) (s : Src) : srcC m s 0 = 0 := by
  have h : srcVal m s 0 = (false, false) := by
    rcases s with ⟨i, h⟩ | ⟨e | ⟨h, b⟩, k⟩
    · cases m <;> cases h <;> rfl
    · cases m <;> rfl
    · cases m <;> cases b <;> rfl
  rw [srcC, h, srcCode_zero]

/-- **The probability of an event of the bits**, from the numbers of assignments of few faults. -/
theorem cov_code (m : Bool) (E : ℕ → Bool) (D : ℕ) :
    Cov q {F : BlockL 0 M (Fin 3) → Fault |
      E (faultCode (srcC m) (F ∘ srcLoc m) srcList) = true}
      ((∑ d ∈ range D, (faultCount E (srcTable m) d 0 : ℝ≥0∞) * q ^ d) +
        (Nat.choose 52 D : ℝ≥0∞) * q ^ D) := by
  have h := cov_faultCode (E := E) (V := Fault) srcList_nodup (srcC_mem m) (srcC_zero m) D q
  rw [length_srcList, map_srcCodes] at h
  exact h.region (srcLoc_injective m)

/-- A logical error in the normal form. -/
theorem cov_top (m h : Bool) : Cov q {F : BlockL 0 M (Fin 3) → Fault |
    okBits (bitsOf m F) = true ∧ isTop (bitsOf m F) h = true}
      ((bif m then 116 else 148 : ℕ) * q ^ 2 + 22100 * q ^ 3) := by
  obtain ⟨h0, h1, h2⟩ := count_topEv m h
  refine (cov_code m (topEv h) 3).mono (fun F hF => ?_) ?_
  · exact Bool.and_eq_true_iff.mpr hF
  · rw [sum_range_succ, sum_range_succ, sum_range_one, h0, h1, Nat.cast_zero, zero_mul, zero_mul,
      zero_add, zero_add, show Nat.choose 52 3 = 22100 by decide +kernel]
    gcongr
    norm_num

/-- An error on one qubit in the normal form. -/
theorem cov_leaf (m h : Bool) (k : Fin 4) : Cov q {F : BlockL 0 M (Fin 3) → Fault |
    okBits (bitsOf m F) = true ∧ isLeaf m (bitsOf m F) h k = true}
      ((bif m then 2 else 1 : ℕ) * q + 75 * q ^ 2 + 22100 * q ^ 3) := by
  obtain ⟨h0, h1, h2⟩ := count_leafEv m h k
  refine (cov_code m (leafEv m h k) 3).mono (fun F hF => ?_) ?_
  · exact Bool.and_eq_true_iff.mpr hF
  · rw [sum_range_succ, sum_range_succ, sum_range_one, h0, h1, Nat.cast_zero, zero_mul,
      zero_add, pow_one, show Nat.choose 52 3 = 22100 by decide +kernel]
    gcongr
    · exact_mod_cast h2
    · norm_num

theorem and_fifteen {x : ℕ} (h0 : x.testBit 0 = false) (h1 : x.testBit 1 = false)
    (h2 : x.testBit 2 = true) (h3 : x.testBit 3 = true) : x &&& 15 = 12 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and]
  match i with
  | 0 => rw [h0]; rfl
  | 1 => rw [h1]; rfl
  | 2 => rw [h2]; rfl
  | 3 => rw [h3]; rfl
  | i + 4 =>
    have h4 : ∀ y < 16, Nat.testBit y (i + 4) = false := fun y hy =>
      Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (n := 2) (by decide)
        (Nat.le_add_left 4 i)))
    rw [h4 15 (by decide), h4 12 (by decide), Bool.and_false]

/-- Errors on one qubit of each block in the normal form. -/
theorem cov_both (m : Bool) (k l : Fin 4) : Cov q {F : BlockL 0 M (Fin 3) → Fault |
    okBits (bitsOf m F) = true ∧ isLeaf m (bitsOf m F) false k = true ∧
      isLeaf m (bitsOf m F) true l = true}
      ((bif m then 4 else 1 : ℕ) * q ^ 2 + (bif m then 356 else 274 : ℕ) * q ^ 3 +
        270725 * q ^ 4) := by
  obtain ⟨h0, h1, h2⟩ := count_bothEv m k l
  refine (cov_code m (bothEv m k l) 4).mono (fun F hF => ?_) ?_
  · obtain ⟨h4, h5, h6⟩ := hF
    have h7 := Bool.and_eq_true_iff.mp h4
    have h8 : (faultCode (srcC m) (F ∘ srcLoc m) srcList) &&& 15 = 12 :=
      and_fifteen ((Bool.not_eq_true' _).mp h7.1) ((Bool.not_eq_true' _).mp h7.2)
        (Bool.and_eq_true_iff.mp h5).1 (Bool.and_eq_true_iff.mp h6).1
    change (Nat.beq _ 12 && (isLeaf m (bitsOf m F) false k && isLeaf m (bitsOf m F) true l)) = true
    rw [h8, h5, h6]
    rfl
  · rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, h0, h1, h2, Nat.cast_zero,
      zero_mul, zero_mul, zero_add, zero_add, show Nat.choose 52 4 = 270725 by decide +kernel]
    gcongr
    · exact count_bothEv_three m k l
    · norm_num

/-- The patterns of errors of level one: a logical error, nothing, an error on one qubit, or a
pattern that the normal form does not contain. -/
theorem pat_one (m : Bool) (x : ℕ → ℝ≥0∞) (p : Pat 1) :
    (p.wt x = x 1 ∧ ∀ b h, p.Match (normN m b h) → isTop b h = true) ∨ p.wt x = 1 ∨
      (∃ k, p.wt x = x 0 ∧ ∀ b h, p.Match (normN m b h) → isLeaf m b h k = true) ∨
        ∀ b h, ¬ p.Match (normN m b h) := by
  rcases p with _ | c
  · exact Or.inl ⟨rfl, fun b h hp => hp⟩
  · right
    let c' : Fin 4 → Bool := c
    have hw : Pat.wt (j := 1) x (some c) = ∏ k, bif c' k then x 0 else 1 := rfl
    have hm : ∀ b h, Pat.Match (j := 1) (some c) (normN m b h) → ∀ k, c' k = true →
        isLeaf m b h k = true := fun b h hp k hk => hp k hk
    by_cases h0 : ∃ k, c' k = true
    · right
      obtain ⟨k, hk⟩ := h0
      by_cases h1 : ∃ l, l ≠ k ∧ c' l = true
      · right
        obtain ⟨l, hl, hl'⟩ := h1
        intro b h hp
        have h2 := (Bool.and_eq_true_iff.mp (hm b h hp k hk)).2
        have h3 := (Bool.and_eq_true_iff.mp (hm b h hp l hl')).2
        exact hl ((beq_iff_eq.mp h3).symm.trans (beq_iff_eq.mp h2))
      · refine Or.inl ⟨k, ?_, fun b h hp => hm b h hp k hk⟩
        rw [hw, prod_eq_single k (fun l _ hl => ?_) fun h => absurd (mem_univ k) h, hk,
          Bool.cond_true]
        have : c' l = false := by
          by_contra h2
          exact h1 ⟨l, hl, Bool.not_eq_false _ ▸ h2⟩
        rw [this, Bool.cond_false]
    · left
      rw [hw]
      refine prod_eq_one fun k _ => ?_
      have : c' k = false := by
        by_contra h2
        exact h0 ⟨k, Bool.not_eq_false _ ▸ h2⟩
      rw [this, Bool.cond_false]

/-- The checks of the records of an accepted pair vanish. -/
theorem okBits_of_blockAcc {F : BlockL 0 M (Fin 3) → Fault}
    (hF : blockAcc false (fun _ => true) noise₀ F = true) (m : Bool) :
    okBits (bitsOf m F) = true := by
  change (_ && decide (∀ m h, (decN m (recN m F h)).1 = false)) = true at hF
  have h : ∀ h, par (recN m F h).sub = false := fun h => by
    have := of_decide_eq_true (Bool.and_eq_true_iff.mp hF).2 m h
    rw [decN_one] at this
    exact this
  have h0 : bitsOf m F 0 = false := (bitsOf_eq m F 0).trans (h false)
  have h1 : bitsOf m F 1 = false := (bitsOf_eq m F 1).trans (h true)
  rw [okBits, h0, h1]
  rfl

/-- **The errors of a pair of level one**: quasi-independent, with the strengths `x`, and the
probability of rejection. -/
theorem good_one {x : Bool → ℕ → ℝ≥0∞} {ρ : ℝ≥0∞}
    (h0 : ∀ m, (bif m then 2 else 1 : ℕ) * q + 75 * q ^ 2 + 22100 * q ^ 3 ≤ x m 0)
    (h00 : ∀ m, (bif m then 4 else 1 : ℕ) * q ^ 2 + (bif m then 356 else 274 : ℕ) * q ^ 3 +
      270725 * q ^ 4 ≤ x m 0 ^ 2)
    (h1 : ∀ m, (bif m then 116 else 148 : ℕ) * q ^ 2 + 22100 * q ^ 3 ≤ x m 1)
    (hρ : 120 * q ≤ ρ) : Good (L := BlockL 0 M (Fin 3)) q x ρ
      (blockAcc false (fun _ => true) noise₀) noise₁ := by
  refine ⟨fun m p => ?_, ?_⟩
  · have hn : ∀ F : BlockL 0 M (Fin 3) → Fault, blockAcc false (fun _ => true) noise₀ F = true →
        ∀ h, noise₁ F m h = normN m (bitsOf m F) h := fun F hF h => by
      rw [noise₁, okBits_of_blockAcc hF m, Bool.cond_true]
    -- a pattern on one block and any pattern on the other
    have one : ∀ h, (p (!h)).wt (x m) = 1 → Cov q {F : BlockL 0 M (Fin 3) → Fault |
        blockAcc false (fun _ => true) noise₀ F = true ∧ ∀ h, (p h).Match (noise₁ F m h)}
          ((p h).wt (x m) * (p (!h)).wt (x m)) := by
      intro h hw
      rw [hw, mul_one]
      rcases pat_one m (x m) (p h) with ⟨h2, h3⟩ | h2 | ⟨k, h2, h3⟩ | h2
      · rw [h2]
        exact (cov_top m h).mono (fun F hF => ⟨okBits_of_blockAcc hF.1 m, h3 _ _ (by
          rw [← hn F hF.1]
          exact hF.2 h)⟩) (h1 m)
      · rw [h2]
        exact Cov.one
      · rw [h2]
        exact (cov_leaf m h k).mono (fun F hF => ⟨okBits_of_blockAcc hF.1 m, h3 _ _ (by
          rw [← hn F hF.1]
          exact hF.2 h)⟩) (h0 m)
      · exact Cov.empty.mono (fun F hF => h2 _ h (by
          rw [← hn F hF.1]
          exact hF.2 h)) le_rfl
    rw [Fintype.prod_bool]
    rcases pat_one m (x m) (p false) with ⟨h2, h3⟩ | h2 | ⟨k, h2, h3⟩ | h2
    · rcases pat_one m (x m) (p true) with ⟨h4, h5⟩ | h4 | ⟨l, h4, h5⟩ | h4
      · refine Cov.empty.mono (fun F hF => ?_) le_rfl
        have h6 := h3 _ false (hn F hF.1 false ▸ hF.2 false)
        have h7 := h5 _ true (hn F hF.1 true ▸ hF.2 true)
        simp only [isTop, Bool.and_eq_true, Bool.not_eq_true'] at h6 h7
        exact Bool.false_ne_true (h7.2.symm.trans h6.1.2)
      · rw [mul_comm]
        exact one false h4
      · refine Cov.empty.mono (fun F hF => ?_) le_rfl
        have h6 := h3 _ false (hn F hF.1 false ▸ hF.2 false)
        have h7 := h5 _ true (hn F hF.1 true ▸ hF.2 true)
        simp only [isTop, isLeaf, Bool.and_eq_true, Bool.not_eq_true'] at h6 h7
        exact Bool.false_ne_true (h6.1.1.2.symm.trans h7.1)
      · exact Cov.empty.mono (fun F hF => h4 _ true (hn F hF.1 true ▸ hF.2 true)) le_rfl
    · exact one true h2
    · rcases pat_one m (x m) (p true) with ⟨h4, h5⟩ | h4 | ⟨l, h4, h5⟩ | h4
      · refine Cov.empty.mono (fun F hF => ?_) le_rfl
        have h6 := h3 _ false (hn F hF.1 false ▸ hF.2 false)
        have h7 := h5 _ true (hn F hF.1 true ▸ hF.2 true)
        simp only [isTop, isLeaf, Bool.and_eq_true, Bool.not_eq_true'] at h6 h7
        exact Bool.false_ne_true (h7.1.1.1.symm.trans h6.1)
      · rw [mul_comm]
        exact one false h4
      · rw [h2, h4, ← pow_two]
        exact (cov_both m k l).mono (fun F hF => ⟨okBits_of_blockAcc hF.1 m,
          h3 _ false (hn F hF.1 false ▸ hF.2 false), h5 _ true (hn F hF.1 true ▸ hF.2 true)⟩)
            (h00 m)
      · exact Cov.empty.mono (fun F hF => h4 _ true (hn F hF.1 true ▸ hF.2 true)) le_rfl
    · exact Cov.empty.mono (fun F hF => h2 _ false (hn F hF.1 false ▸ hF.2 false)) le_rfl
  · refine ((good_blockStage (M := M) (γ := 1) (x' := fun _ _ => ⊤)
      (y := fun m _ => (bif m then 7 else 8 : ℕ) * q) (ρ' := 120 * q) false (good_bell₀ q) le_rfl
        ?_ (fun m l _ => ?_) (fun _ _ _ => le_top) (fun _ => le_top) ?_).2).mono (fun F hF => hF) hρ
    · rw [sum_range_succ', sum_eq_zero fun k _ => zero_pow (Nat.succ_ne_zero k), pow_zero, zero_add]
    · have h2 : leafStr q l ≤ q := by
        rw [leafStr]
        split_ifs
        · exact le_rfl
        · exact zero_le
      calc _ ≤ ((5 - cOut false m : ℕ) : ℝ≥0∞) * (1 * q) + 4 * q := by gcongr
        _ = _ := by
          cases m <;> norm_num [cOut] <;> ring
    · simp only [decW, Fintype.sum_bool]
      rw [zero_pow (Nat.succ_ne_zero M)]
      refine le_of_eq ?_
      norm_num
      ring

end Strengths

end FibonacciScheme

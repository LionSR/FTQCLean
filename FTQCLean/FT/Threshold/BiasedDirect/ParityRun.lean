/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.ParityCircuit

/-!
# The run of repeated parity measurements

The two pictures of a circuit of repeated parity measurements (`BiasedDirect.parCirc`) with
arbitrary Pauli faults and an arbitrary input.

In the X picture a block has the parity of its bits as its value. The record of a round of the
parity `z` is the sum of the values of the blocks of `z`, of the errors made in this round on the
ancilla (`BiasedDirect.ancX`) and of the flips of the blocks in earlier rounds
(`BiasedDirect.flipX`); only a fault that is not dephasing flips a block.

In the Z picture the bits of a block should all be equal. A round of the parity `z` adds the bit of
its ancilla, the same one to all qubits of the blocks of `z` (`BiasedDirect.tapeZ`). A fault on the
ancilla in the middle of the round changes this bit for the later blocks (`BiasedDirect.ancZ`), and
only for a part of the qubits of the block coupled at that time; this part and the flips of the
qubits themselves are the errors of the block (`BiasedDirect.devZ`).

## Main statements

* `BiasedDirect.picRun_parCirc_x`: the record of the ancilla and the output in the X picture.
* `BiasedDirect.picRun_parCirc_z`: the record of the blocks and the output in the Z picture.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section III and Appendix D; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset

namespace BiasedDirect

open CSSTower FibonacciScheme

section PreSum

variable {α : Type} [DecidableEq α]

theorem pre_add (g h : α → Bool) (C : List α) (y : α) :
    pre (fun c => g c + h c) C y = pre g C y + pre h C y := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    simp only [pre, ih]
    split_ifs
    · rfl
    · ring

theorem pre_sum {τ : Type} (s : Finset τ) (g : τ → α → Bool) (C : List α) (y : α) :
    pre (fun c => ∑ t ∈ s, g t c) C y = ∑ t ∈ s, pre (g t) C y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact pre_eq_zero (fun _ _ => rfl) y
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [pre_add, ih]

theorem pre_mul (a : Bool) (g : α → Bool) (C : List α) (y : α) :
    pre (fun c => a * g c) C y = a * pre g C y := by
  cases a
  · exact (pre_eq_zero (fun _ _ => Bool.false_and _) y).trans (Bool.false_and _).symm
  · exact (congrArg (pre · C y) (funext fun _ => Bool.true_and _)).trans (Bool.true_and _).symm

omit [DecidableEq α] in
theorem sum_ord [Fintype α] {ord : List α} (hn : ord.Nodup) (ho : ∀ b, b ∈ ord) (g : α → Bool) :
    (ord.map g).sum = ∑ b, g b := by
  classical
  rw [← List.sum_toFinset g hn, show ord.toFinset = univ from
    eq_univ_iff_forall.mpr fun b => List.mem_toFinset.mpr (ho b)]

end PreSum

variable {β κ : Type} [DecidableEq β] [DecidableEq κ] {n r : ℕ} {S : κ → β → Bool}
  {fr mxd : β → Bool} {f : Lab β κ n r → PF} {ω : Lab β κ n r → Bool}

/-- A part of the program. -/
def prg (S : κ → β → Bool) (fr mxd : β → Bool) (P : List (Lab β κ n r)) :
    List (Lab β κ n r × Op (Qb β n)) :=
  P.map fun g => (g, parOp S fr mxd g)

/-- The X picture of a part of the program. -/
abbrev runX (S : κ → β → Bool) (fr mxd : β → Bool) (P : List (Lab β κ n r))
    (f : Lab β κ n r → PF) (ω : Lab β κ n r → Bool) (s : PSt (Qb β n) (Lab β κ n r)) :
    PSt (Qb β n) (Lab β κ n r) :=
  run parBasis (prg S fr mxd P) f ω s

/-- The Z picture of a part of the program. -/
abbrev runZ (S : κ → β → Bool) (fr mxd : β → Bool) (P : List (Lab β κ n r))
    (f : Lab β κ n r → PF) (ω : Lab β κ n r → Bool) (s : PSt (Qb β n) (Lab β κ n r)) :
    PSt (Qb β n) (Lab β κ n r) :=
  run (fun g => !parBasis g) (prg S fr mxd P) f ω s

theorem runX_append (P P' : List (Lab β κ n r)) (s : PSt (Qb β n) (Lab β κ n r)) :
    runX S fr mxd (P ++ P') f ω s = runX S fr mxd P' f ω (runX S fr mxd P f ω s) := by
  simp only [runX, prg, List.map_append, run_append]

theorem runZ_append (P P' : List (Lab β κ n r)) (s : PSt (Qb β n) (Lab β κ n r)) :
    runZ S fr mxd (P ++ P') f ω s = runZ S fr mxd P' f ω (runZ S fr mxd P f ω s) := by
  simp only [runZ, prg, List.map_append, run_append]

omit [DecidableEq β] [DecidableEq κ] in
theorem notMem_prg {g : Lab β κ n r} {P : List (Lab β κ n r)} (h : g ∉ P) :
    g ∉ (prg S fr mxd P).map Prod.fst := by
  simpa [prg] using h

omit [DecidableEq β] [DecidableEq κ] in
theorem parOp_cpl_pos {z : κ} {b : β} (h : S z b = true) (k : Fin r) (i : Fin n) :
    parOp S fr mxd (.cpl z k b i) = .cnot (.data b i) .anc (by simp) := ite_eq_left h

omit [DecidableEq β] [DecidableEq κ] in
theorem parOp_cpl_neg {z : κ} {b : β} (h : S z b = false) (k : Fin r) (i : Fin n) :
    parOp S fr mxd (.cpl z k b i) = .prep (.spare true) := ite_eq_right (by simp [h])

/-! ### The couplings of a round -/

theorem runX_cpls (w : κ × Fin r) {C : List (β × Fin n)} (hC : C.Nodup)
    (s : PSt (Qb β n) (Lab β κ n r)) :
    (∀ y ∈ C, (runX S fr mxd (C.map fun y => .cpl w.1 w.2 y.1 y.2) f ω s).v (.data y.1 y.2) =
      s.v (.data y.1 y.2) + S w.1 y.1 * (f (.cpl w.1 w.2 y.1 y.2)).1.1) ∧
    (runX S fr mxd (C.map fun y => .cpl w.1 w.2 y.1 y.2) f ω s).v .anc = s.v .anc +
      (C.map fun y => S w.1 y.1 *
        (s.v (.data y.1 y.2) + (f (.cpl w.1 w.2 y.1 y.2)).1.2)).sum := by
  induction C generalizing s with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, (add_zero _).symm⟩
  | cons y C ih =>
    rw [List.nodup_cons] at hC
    set s₁ := step false (Lab.cpl w.1 w.2 y.1 y.2) (parOp S fr mxd (.cpl w.1 w.2 y.1 y.2))
      (f (.cpl w.1 w.2 y.1 y.2)) (ω (.cpl w.1 w.2 y.1 y.2)) s with hs₁
    have h1 : ∀ y' : β × Fin n, y' ≠ y → s₁.v (.data y'.1 y'.2) = s.v (.data y'.1 y'.2) := by
      intro y' hy
      refine step_v_of_notMem ?_
      cases hS : S w.1 y.1
      · simp [parOp_cpl_neg hS, Op.supp]
      · simpa [parOp_cpl_pos hS, Op.supp, Prod.ext_iff] using hy
    have h2 : s₁.v (.data y.1 y.2) =
        s.v (.data y.1 y.2) + S w.1 y.1 * (f (.cpl w.1 w.2 y.1 y.2)).1.1 := by
      cases hS : S w.1 y.1
      · rw [hs₁, parOp_cpl_neg hS]
        exact (step_v_of_notMem (by simp [Op.supp])).trans (Bool.xor_false _).symm
      · rw [hs₁, parOp_cpl_pos hS, BiasedRep.step_cnot_false_fst]
        rfl
    have h3 : s₁.v .anc = s.v .anc +
        S w.1 y.1 * (s.v (.data y.1 y.2) + (f (.cpl w.1 w.2 y.1 y.2)).1.2) := by
      cases hS : S w.1 y.1
      · rw [hs₁, parOp_cpl_neg hS]
        exact (step_v_of_notMem (by simp [Op.supp])).trans (Bool.xor_false _).symm
      · rw [hs₁, parOp_cpl_pos hS, BiasedRep.step_cnot_false_snd, add_assoc]
        rfl
    obtain ⟨h4, h5⟩ := ih hC.2 s₁
    refine ⟨fun y' hy' => ?_, h5.trans ?_⟩
    · by_cases hy : y' = y
      · subst hy
        refine Eq.trans ?_ h2
        refine run_v_of_notMem (fun x hx hm => hC.1 ?_) s₁
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        obtain ⟨y'', hy'', rfl⟩ := List.mem_map.mp hg
        have : y' = y'' := by
          cases hS : S w.1 y''.1
          · simp [parOp_cpl_neg hS, Op.supp] at hm
          · simpa [parOp_cpl_pos hS, Op.supp, Prod.ext_iff] using hm
        rwa [this]
      · exact (h4 y' ((List.mem_cons.mp hy').resolve_left hy)).trans (by rw [h1 y' hy])
    · rw [h3, List.map_cons, List.sum_cons, add_assoc]
      refine congrArg (fun t => _ + (_ + List.sum t)) (List.map_congr_left fun y' hy' => ?_)
      rw [h1 y' fun h => hC.1 (h ▸ hy')]

theorem runZ_cpls (w : κ × Fin r) {C : List (β × Fin n)} (hC : C.Nodup)
    (s : PSt (Qb β n) (Lab β κ n r)) :
    ∀ y ∈ C, (runZ S fr mxd (C.map fun y => .cpl w.1 w.2 y.1 y.2) f ω s).v (.data y.1 y.2) =
      s.v (.data y.1 y.2) + S w.1 y.1 * (s.v .anc +
        pre (fun y => S w.1 y.1 * (f (.cpl w.1 w.2 y.1 y.2)).1.2) C y +
          (f (.cpl w.1 w.2 y.1 y.2)).1.1) := by
  induction C generalizing s with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons y C ih =>
    rw [List.nodup_cons] at hC
    set s₁ := step true (Lab.cpl w.1 w.2 y.1 y.2) (parOp S fr mxd (.cpl w.1 w.2 y.1 y.2))
      (f (.cpl w.1 w.2 y.1 y.2)) (ω (.cpl w.1 w.2 y.1 y.2)) s with hs₁
    have h1 : ∀ y' : β × Fin n, y' ≠ y → s₁.v (.data y'.1 y'.2) = s.v (.data y'.1 y'.2) := by
      intro y' hy
      refine step_v_of_notMem ?_
      cases hS : S w.1 y.1
      · simp [parOp_cpl_neg hS, Op.supp]
      · simpa [parOp_cpl_pos hS, Op.supp, Prod.ext_iff] using hy
    have h2 : s₁.v (.data y.1 y.2) = s.v (.data y.1 y.2) +
        S w.1 y.1 * (s.v .anc + (f (.cpl w.1 w.2 y.1 y.2)).1.1) := by
      cases hS : S w.1 y.1
      · rw [hs₁, parOp_cpl_neg hS]
        exact (step_v_of_notMem (by simp [Op.supp])).trans (Bool.xor_false _).symm
      · rw [hs₁, parOp_cpl_pos hS, BiasedRep.step_cnot_true_fst, add_assoc]
        rfl
    have h3 : s₁.v .anc = s.v .anc + S w.1 y.1 * (f (.cpl w.1 w.2 y.1 y.2)).1.2 := by
      cases hS : S w.1 y.1
      · rw [hs₁, parOp_cpl_neg hS]
        exact (step_v_of_notMem (by simp [Op.supp])).trans (Bool.xor_false _).symm
      · rw [hs₁, parOp_cpl_pos hS, BiasedRep.step_cnot_true_snd]
        rfl
    intro y' hy'
    by_cases hy : y' = y
    · subst hy
      refine Eq.trans ?_ (h2.trans ?_)
      · change (run (fun g => !parBasis g) (prg S fr mxd (C.map
          fun y => .cpl w.1 w.2 y.1 y.2)) f ω s₁).v _ = _
        refine run_v_of_notMem (fun x hx hm => hC.1 ?_) s₁
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        obtain ⟨y'', hy'', rfl⟩ := List.mem_map.mp hg
        have : y' = y'' := by
          cases hS : S w.1 y''.1
          · simp [parOp_cpl_neg hS, Op.supp] at hm
          · simpa [parOp_cpl_pos hS, Op.supp, Prod.ext_iff] using hm
        rwa [this]
      · rw [pre, ite_eq_left rfl, add_zero]
    · refine (ih hC.2 s₁ y' ((List.mem_cons.mp hy').resolve_left hy)).trans ?_
      rw [h1 y' hy, h3, pre, ite_eq_right (Ne.symm hy)]
      ring

/-! ### One round -/

section Rounds

variable {ord : List β}

theorem runX_round [Fintype β] (hn : ord.Nodup) (ho : ∀ b, b ∈ ord) (w : κ × Fin r)
    (s : PSt (Qb β n) (Lab β κ n r)) :
    (∀ b i, (runX S fr mxd (roundList ord w) f ω s).v (.data b i) =
      s.v (.data b i) + S w.1 b * (f (.cpl w.1 w.2 b i)).1.1) ∧
    (runX S fr mxd (roundList ord w) f ω s).r (.read w.1 w.2) = (f (.anc w.1 w.2)).1.1 +
      ∑ b, S w.1 b * ∑ i, (s.v (.data b i) + (f (.cpl w.1 w.2 b i)).1.2) +
        (f (.read w.1 w.2)).2 := by
  have hl : (lexList ord (List.finRange n)).Nodup := nodup_lexList hn (List.nodup_finRange n)
  set s₁ := step false (Lab.anc w.1 w.2) (.prep .anc) (f (.anc w.1 w.2))
    (ω (.anc w.1 w.2)) s with hs₁
  have h0 : ∀ b i, s₁.v (.data b i) = s.v (.data b i) := fun b i =>
    step_v_of_notMem (by simp [Op.supp])
  have h0' : s₁.v .anc = (f (.anc w.1 w.2)).1.1 :=
    (BiasedRep.step_prep_v false).trans (zero_add _)
  obtain ⟨h1, h2⟩ := runX_cpls (S := S) (fr := fr) (mxd := mxd) (f := f) (ω := ω) w hl s₁
  set s₂ := runX S fr mxd ((lexList ord (List.finRange n)).map
    fun y => .cpl w.1 w.2 y.1 y.2) f ω s₁ with hs₂
  have hr : runX S fr mxd (roundList ord w) f ω s = step false (Lab.read w.1 w.2) (.meas .anc)
      (f (.read w.1 w.2)) (ω (.read w.1 w.2)) s₂ := by
    change runX S fr mxd (cplList ord w ++ [Lab.read w.1 w.2]) f ω s₁ = _
    rw [runX_append]
    rfl
  rw [hr]
  refine ⟨fun b i => ?_, ?_⟩
  · refine Eq.trans (?_ : _ = s₂.v (.data b i)) ?_
    · exact step_v_of_notMem (by simp [Op.supp])
    · rw [h1 (b, i) (mem_lexList.mpr ⟨ho b, List.mem_finRange i⟩), h0]
  · refine BiasedRep.step_meas_false_r.trans ?_
    rw [h2, h0', sum_lexList, sum_ord hn ho]
    refine congrArg (fun t => _ + t + _) (sum_congr rfl fun b _ => ?_)
    rw [mul_sum, ← List.ofFn_eq_map, List.sum_ofFn]
    simp only [h0]

theorem runZ_round (hn : ord.Nodup) (ho : ∀ b, b ∈ ord) (w : κ × Fin r)
    (s : PSt (Qb β n) (Lab β κ n r)) (b : β) (i : Fin n) :
    (runZ S fr mxd (roundList ord w) f ω s).v (.data b i) = s.v (.data b i) +
      S w.1 b * (ω (.anc w.1 w.2) + (f (.anc w.1 w.2)).1.1 +
        pre (fun b => S w.1 b * ∑ i, (f (.cpl w.1 w.2 b i)).1.2) ord b +
          ((f (.cpl w.1 w.2 b i)).1.1 +
            pre (fun i => (f (.cpl w.1 w.2 b i)).1.2) (List.finRange n) i)) := by
  have hl : (lexList ord (List.finRange n)).Nodup := nodup_lexList hn (List.nodup_finRange n)
  set s₁ := step true (Lab.anc w.1 w.2) (.prep .anc) (f (.anc w.1 w.2))
    (ω (.anc w.1 w.2)) s with hs₁
  have h0 : ∀ b i, s₁.v (.data b i) = s.v (.data b i) := fun b i =>
    step_v_of_notMem (by simp [Op.supp])
  have h0' : s₁.v .anc = ω (.anc w.1 w.2) + (f (.anc w.1 w.2)).1.1 :=
    BiasedRep.step_prep_v true
  have h1 := runZ_cpls (S := S) (fr := fr) (mxd := mxd) (f := f) (ω := ω) w hl s₁
  set s₂ := runZ S fr mxd ((lexList ord (List.finRange n)).map
    fun y => .cpl w.1 w.2 y.1 y.2) f ω s₁ with hs₂
  have hr : runZ S fr mxd (roundList ord w) f ω s = step true (Lab.read w.1 w.2) (.meas .anc)
      (f (.read w.1 w.2)) (ω (.read w.1 w.2)) s₂ := by
    change runZ S fr mxd (cplList ord w ++ [Lab.read w.1 w.2]) f ω s₁ = _
    rw [runZ_append]
    rfl
  rw [hr]
  refine Eq.trans (?_ : _ = s₂.v (.data b i)) ?_
  · exact step_v_of_notMem (by simp [Op.supp])
  · rw [h1 (b, i) (mem_lexList.mpr ⟨ho b, List.mem_finRange i⟩), h0, h0',
      pre_lexList hn _ (ho b) (List.mem_finRange i)]
    have h3 := pre_mul (S w.1 b) (fun i => (f (.cpl w.1 w.2 b i)).1.2) (List.finRange n) i
    have h2 : (fun c => ((List.finRange n).map fun d =>
        S w.1 c * (f (.cpl w.1 w.2 c d)).1.2).sum) =
          fun b => S w.1 b * ∑ i, (f (.cpl w.1 w.2 b i)).1.2 := funext fun c => by
      rw [mul_sum, ← List.ofFn_eq_map, List.sum_ofFn]
    simp only [h2, h3]
    cases S w.1 b
    · rfl
    · change _ + (true && _) = _ + (true && _)
      simp only [Bool.true_and]
      change _ + (_ + (_ + (true && _)) + _) = _
      simp only [Bool.true_and]
      ring

/-! ### All rounds -/

theorem runX_rounds [Fintype β] (hn : ord.Nodup) (ho : ∀ b, b ∈ ord)
    {D : List (κ × Fin r)} (hD : D.Nodup)
    (s : PSt (Qb β n) (Lab β κ n r)) :
    (∀ b i, (runX S fr mxd (D.flatMap (roundList ord)) f ω s).v (.data b i) = s.v (.data b i) +
      (D.map fun w => S w.1 b * (f (.cpl w.1 w.2 b i)).1.1).sum) ∧
    ∀ w ∈ D, (runX S fr mxd (D.flatMap (roundList ord)) f ω s).r (.read w.1 w.2) =
      (f (.anc w.1 w.2)).1.1 + ∑ b, S w.1 b * ∑ i, (s.v (.data b i) +
        pre (fun w => S w.1 b * (f (.cpl w.1 w.2 b i)).1.1) D w +
          (f (.cpl w.1 w.2 b i)).1.2) + (f (.read w.1 w.2)).2 := by
  induction D generalizing s with
  | nil => exact ⟨fun _ _ => (add_zero _).symm, fun _ h => absurd h List.not_mem_nil⟩
  | cons w D ih =>
    rw [List.nodup_cons] at hD
    obtain ⟨h1, h2⟩ := runX_round (S := S) (fr := fr) (mxd := mxd) (f := f) (ω := ω) hn ho w s
    obtain ⟨h3, h4⟩ := ih hD.2 (runX S fr mxd (roundList ord w) f ω s)
    have hr : runX S fr mxd ((w :: D).flatMap (roundList ord)) f ω s =
        runX S fr mxd (D.flatMap (roundList ord)) f ω
          (runX S fr mxd (roundList ord w) f ω s) := by
      rw [List.flatMap_cons, runX_append]
    rw [hr]
    refine ⟨fun b i => ?_, fun w' hw' => ?_⟩
    · rw [h3, h1, List.map_cons, List.sum_cons, add_assoc]
    · by_cases hw : w' = w
      · subst hw
        rw [runX, run_r_of_notMem (notMem_prg fun hm => hD.1 ?_), h2]
        · refine congrArg (fun t => _ + t + _) (sum_congr rfl fun b _ => ?_)
          refine congrArg (_ * ·) (sum_congr rfl fun i _ => ?_)
          rw [pre, ite_eq_left rfl, add_zero]
        · obtain ⟨w'', hw'', hm⟩ := List.mem_flatMap.mp hm
          unfold roundList cplList at hm
          have : w' = w'' := by simpa [Prod.ext_iff] using hm
          rwa [this]
      · rw [h4 w' ((List.mem_cons.mp hw').resolve_left hw)]
        refine congrArg (fun t => _ + t + _) (sum_congr rfl fun b _ => ?_)
        refine congrArg (_ * ·) (sum_congr rfl fun i _ => ?_)
        rw [h1, pre, ite_eq_right (Ne.symm hw)]
        ring

theorem runZ_rounds (hn : ord.Nodup) (ho : ∀ b, b ∈ ord) (D : List (κ × Fin r))
    (s : PSt (Qb β n) (Lab β κ n r)) (b : β) (i : Fin n) :
    (runZ S fr mxd (D.flatMap (roundList ord)) f ω s).v (.data b i) = s.v (.data b i) +
      (D.map fun w => S w.1 b * (ω (.anc w.1 w.2) + (f (.anc w.1 w.2)).1.1 +
        pre (fun b => S w.1 b * ∑ i, (f (.cpl w.1 w.2 b i)).1.2) ord b +
          ((f (.cpl w.1 w.2 b i)).1.1 +
            pre (fun i => (f (.cpl w.1 w.2 b i)).1.2) (List.finRange n) i))).sum := by
  induction D generalizing s with
  | nil => exact (add_zero _).symm
  | cons w D ih =>
    have hr : runZ S fr mxd ((w :: D).flatMap (roundList ord)) f ω s =
        runZ S fr mxd (D.flatMap (roundList ord)) f ω
          (runZ S fr mxd (roundList ord w) f ω s) := by
      rw [List.flatMap_cons, runZ_append]
    rw [hr, ih, runZ_round hn ho, List.map_cons, List.sum_cons, add_assoc]

end Rounds

/-! ### The preparations and the measurements of the blocks -/

omit [DecidableEq β] [DecidableEq κ] in
theorem notMem_fresh {y y' : β × Fin n} (h : y' ≠ y) :
    Qb.data y'.1 y'.2 ∉ (parOp S fr mxd (.fresh y.1 y.2 : Lab β κ n r)).supp := by
  cases hf : fr y.1
  · simp [parOp, hf, Op.supp]
  · simpa [parOp, hf, Op.supp, Prod.ext_iff] using h

omit [DecidableEq β] [DecidableEq κ] in
theorem notMem_mx {y y' : β × Fin n} (h : y' ≠ y) :
    Qb.data y'.1 y'.2 ∉ (parOp S fr mxd (.mx y.1 y.2 : Lab β κ n r)).supp := by
  cases hf : mxd y.1
  · simp [parOp, hf, Op.supp]
  · simpa [parOp, hf, Op.supp, Prod.ext_iff] using h

theorem run_freshs (B : Lab β κ n r → Bool) {C : List (β × Fin n)} (hC : C.Nodup)
    (s : PSt (Qb β n) (Lab β κ n r)) : ∀ y ∈ C,
      (run B (prg S fr mxd (C.map fun y => .fresh y.1 y.2)) f ω s).v (.data y.1 y.2) =
        if fr y.1 then (if B (.fresh y.1 y.2) then ω (.fresh y.1 y.2) else 0) +
          (f (.fresh y.1 y.2)).1.1 else s.v (.data y.1 y.2) := by
  induction C generalizing s with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons y C ih =>
    rw [List.nodup_cons] at hC
    intro y' hy'
    set s₁ := step (B (.fresh y.1 y.2)) (Lab.fresh y.1 y.2) (parOp S fr mxd (.fresh y.1 y.2))
      (f (.fresh y.1 y.2)) (ω (.fresh y.1 y.2)) s with hs₁
    by_cases hy : y' = y
    · subst hy
      refine Eq.trans (?_ : _ = s₁.v (.data y'.1 y'.2)) ?_
      · refine run_v_of_notMem (fun x hx hm => hC.1 ?_) s₁
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        obtain ⟨y'', hy'', rfl⟩ := List.mem_map.mp hg
        have : y' = y'' := by
          simp only [parOp] at hm
          split_ifs at hm
          · simpa [Op.supp, Prod.ext_iff] using hm
          · simp [Op.supp] at hm
        rwa [this]
      · by_cases h : fr y'.1 = true
        · rw [ite_eq_left h, hs₁, parOp, ite_eq_left h]
          exact BiasedRep.step_prep_v _
        · rw [ite_eq_right h, hs₁, parOp, ite_eq_right h]
          exact step_v_of_notMem (by simp [Op.supp])
    · refine (ih hC.2 s₁ y' ((List.mem_cons.mp hy').resolve_left hy)).trans ?_
      have h1 : s₁.v (.data y'.1 y'.2) = s.v (.data y'.1 y'.2) := by
        exact step_v_of_notMem (notMem_fresh (r := r) hy)
      rw [h1]

theorem run_mxs_r {C : List (β × Fin n)} (hC : C.Nodup) (s : PSt (Qb β n) (Lab β κ n r)) :
    ∀ y ∈ C, mxd y.1 = true →
      (runZ S fr mxd (C.map fun y => .mx y.1 y.2) f ω s).r (.mx y.1 y.2) =
        s.v (.data y.1 y.2) + (f (.mx y.1 y.2)).2 := by
  induction C generalizing s with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons y C ih =>
    rw [List.nodup_cons] at hC
    intro y' hy' hm
    set s₁ := step false (Lab.mx y.1 y.2) (parOp S fr mxd (.mx y.1 y.2))
      (f (.mx y.1 y.2)) (ω (.mx y.1 y.2)) s with hs₁
    by_cases hy : y' = y
    · subst hy
      refine Eq.trans (?_ : _ = s₁.r (.mx y'.1 y'.2)) ?_
      · change (run (fun g => !parBasis g) (prg S fr mxd (C.map
          fun y => .mx y.1 y.2)) f ω s₁).r _ = _
        refine run_r_of_notMem (notMem_prg fun hx => hC.1 ?_) s₁
        obtain ⟨y'', hy'', h⟩ := List.mem_map.mp hx
        have : y' = y'' := by simpa [Prod.ext_iff, eq_comm] using h
        rwa [this]
      · rw [hs₁, parOp, ite_eq_left hm]
        exact BiasedRep.step_meas_false_r
    · refine (ih hC.2 s₁ y' ((List.mem_cons.mp hy').resolve_left hy) hm).trans ?_
      have h1 : s₁.v (.data y'.1 y'.2) = s.v (.data y'.1 y'.2) := by
        exact step_v_of_notMem (notMem_mx (r := r) hy)
      rw [h1]

theorem run_mxs_v (B : Lab β κ n r → Bool) (C : List (β × Fin n))
    (s : PSt (Qb β n) (Lab β κ n r)) {b : β} (hb : mxd b = false) (i : Fin n) :
    (run B (prg S fr mxd (C.map fun y => .mx y.1 y.2)) f ω s).v (.data b i) =
      s.v (.data b i) := by
  refine run_v_of_notMem (fun x hx hm => ?_) s
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
  simp only [parOp] at hm
  split_ifs at hm with h
  · have : b = y.1 ∧ i = y.2 := by simpa [Op.supp] using hm
    rw [this.1, h] at hb
    exact Bool.false_ne_true hb.symm
  · simp [Op.supp] at hm

/-! ### The errors in the two pictures -/

section Errors

variable [Fintype β] [Fintype κ]

/-- **The errors of a round on the ancilla** in the X picture. -/
def ancX (S : κ → β → Bool) (F : Lab β κ n r → Fault) (w : κ × Fin r) : Bool :=
  (F (.anc w.1 w.2)).1.1.1 + ∑ b, S w.1 b * ∑ i, (F (.cpl w.1 w.2 b i)).1.1.2 +
    (F (.read w.1 w.2)).1.2

/-- **The flips of the value of the block `b`** in the rounds before the round `w`, in the X
picture. -/
noncomputable def flipX (S : κ → β → Bool) (F : Lab β κ n r → Fault) (w : κ × Fin r) (b : β) :
    Bool :=
  ∑ i, pre (fun w => S w.1 b * (F (.cpl w.1 w.2 b i)).1.1.1) (rounds κ r) w

/-- The flips of the value of the block `b` in all rounds, in the X picture. -/
def outX (S : κ → β → Bool) (F : Lab β κ n r → Fault) (b : β) : Bool :=
  ∑ i, ∑ z, S z b * ∑ k, (F (.cpl z k b i)).1.1.1

/-- **The bit that the rounds of the parity `z` add** to the qubits of its blocks, in the Z
picture. -/
def tapeZ (F : Lab β κ n r → Fault) (ω : Lab β κ n r → Bool) (z : κ) : Bool :=
  ∑ k, (ω (.anc z k) + (F (.anc z k)).2.1.1)

/-- **The errors on the ancilla of the parity `z` made at the block `b`**, in the Z picture: a
change of the bit added to the later blocks. -/
def ancZ (S : κ → β → Bool) (F : Lab β κ n r → Fault) (z : κ) (b : β) : Bool :=
  S z b * ∑ k, ∑ i, (F (.cpl z k b i)).2.1.2

/-- **The error of the qubit `i` of the block `b`** made by the couplings, in the Z picture. -/
def devZ (S : κ → β → Bool) (F : Lab β κ n r → Fault) (b : β) (i : Fin n) : Bool :=
  ∑ z, S z b * ∑ k, ((F (.cpl z k b i)).2.1.1 +
    pre (fun i => (F (.cpl z k b i)).2.1.2) (List.finRange n) i)

omit [DecidableEq κ] in
theorem sum_rounds (g : κ × Fin r → Bool) :
    ((rounds κ r).map g).sum = ∑ z, ∑ k, g (z, k) := by
  rw [rounds, sum_map_toList, Fintype.sum_prod_type]

variable {ord : List β} (hn : ord.Nodup) (ho : ∀ b, b ∈ ord) (F : Lab β κ n r → Fault)
  (x : Qb β n → Bool)

/-- **The run in the X picture**: the records of the ancilla, and the values of the blocks that
are not measured. -/
theorem picRun_parCirc_x :
    (∀ w : κ × Fin r, (picRun (parCirc n r S fr mxd ord hn ho) false F ω x).r (.read w.1 w.2) =
      ∑ b, S w.1 b * (∑ i, (if fr b then ω (.fresh b i) + (F (.fresh b i)).1.1.1
        else x (.data b i)) + flipX S F w b) + ancX S F w) ∧
    ∀ b, mxd b = false →
      ∑ i, (picRun (parCirc n r S fr mxd ord hn ho) false F ω x).v (.data b i) =
        ∑ i, (if fr b then ω (.fresh b i) + (F (.fresh b i)).1.1.1 else x (.data b i)) +
          outX S F b := by
  have hl : (lexList ord (List.finRange n)).Nodup := nodup_lexList hn (List.nodup_finRange n)
  have hm : ∀ b i, (b, i) ∈ lexList ord (List.finRange n) := fun b i =>
    mem_lexList.mpr ⟨ho b, List.mem_finRange i⟩
  set f : Lab β κ n r → PF := fun l => pic false (F l) with hf
  set s₁ := runX S fr mxd ((lexList ord (List.finRange n)).map fun y => .fresh y.1 y.2) f ω
    ⟨x, 0⟩ with hs₁
  set s₂ := runX S fr mxd ((rounds κ r).flatMap (roundList ord)) f ω s₁ with hs₂
  have h1 : ∀ b i, s₁.v (.data b i) =
      if fr b then ω (.fresh b i) + (F (.fresh b i)).1.1.1 else x (.data b i) := fun b i =>
    run_freshs parBasis hl ⟨x, 0⟩ (b, i) (hm b i)
  obtain ⟨h2, h3⟩ := runX_rounds (S := S) (fr := fr) (mxd := mxd) (f := f) (ω := ω) hn ho
    (nodup_toList (univ : Finset (κ × Fin r))) s₁
  have hr : picRun (parCirc n r S fr mxd ord hn ho) false F ω x =
      runX S fr mxd ((lexList ord (List.finRange n)).map fun y => .mx y.1 y.2) f ω s₂ := by
    change runX S fr mxd (labList n r κ ord) f ω ⟨x, 0⟩ = _
    rw [labList, runX_append, runX_append]
  rw [hr]
  refine ⟨fun w => ?_, fun b hb => ?_⟩
  · rw [runX, run_r_of_notMem (notMem_prg (by simp))]
    refine (h3 w (mem_toList.mpr (mem_univ w))).trans ?_
    have h4 : ∀ b, S w.1 b * ∑ i, (s₁.v (.data b i) +
        pre (fun w => S w.1 b * (f (.cpl w.1 w.2 b i)).1.1) (rounds κ r) w +
          (f (.cpl w.1 w.2 b i)).1.2) = S w.1 b * (∑ i, (if fr b then ω (.fresh b i) +
            (F (.fresh b i)).1.1.1 else x (.data b i)) + flipX S F w b) +
              S w.1 b * ∑ i, (F (.cpl w.1 w.2 b i)).1.1.2 := fun b => by
      rw [sum_add_distrib, sum_add_distrib, ← mul_add]
      simp only [h1]
      rfl
    refine (congrArg (fun t => _ + t + _) ((sum_congr rfl fun b _ => h4 b).trans
      sum_add_distrib)).trans ?_
    rw [ancX]
    change (F (.anc w.1 w.2)).1.1.1 + _ + (F (.read w.1 w.2)).1.2 = _
    ring
  · have h4 : ∀ i, (runX S fr mxd ((lexList ord (List.finRange n)).map
        fun y => .mx y.1 y.2) f ω s₂).v (.data b i) = s₂.v (.data b i) := fun i =>
      run_mxs_v parBasis _ s₂ hb i
    simp only [h4]
    rw [outX, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← h1]
    refine (h2 b i).trans (congrArg (_ + ·) ?_)
    refine (sum_rounds _).trans (sum_congr rfl fun z _ => ?_)
    rw [mul_sum]
    rfl

/-- **The run in the Z picture**: the bits of the blocks at the end, and the records of the
blocks that are measured. -/
theorem picRun_parCirc_z :
    ∃ v : β → Fin n → Bool,
      (∀ b i, v b i = (if fr b then (F (.fresh b i)).2.1.1 else x (.data b i)) +
        ∑ z, S z b * (tapeZ F ω z + pre (ancZ S F z) ord b) + devZ S F b i) ∧
      (∀ b i, mxd b = true → (picRun (parCirc n r S fr mxd ord hn ho) true F ω x).r (.mx b i) =
        v b i + (F (.mx b i)).2.2) ∧
      ∀ b i, mxd b = false →
        (picRun (parCirc n r S fr mxd ord hn ho) true F ω x).v (.data b i) = v b i := by
  have hl : (lexList ord (List.finRange n)).Nodup := nodup_lexList hn (List.nodup_finRange n)
  have hm : ∀ b i, (b, i) ∈ lexList ord (List.finRange n) := fun b i =>
    mem_lexList.mpr ⟨ho b, List.mem_finRange i⟩
  set f : Lab β κ n r → PF := fun l => pic true (F l) with hf
  set s₁ := runZ S fr mxd ((lexList ord (List.finRange n)).map fun y => .fresh y.1 y.2) f ω
    ⟨x, 0⟩ with hs₁
  set s₂ := runZ S fr mxd ((rounds κ r).flatMap (roundList ord)) f ω s₁ with hs₂
  have h1 : ∀ b i, s₁.v (.data b i) =
      if fr b then (F (.fresh b i)).2.1.1 else x (.data b i) := fun b i => by
    refine (run_freshs (fun g => !parBasis g) hl ⟨x, 0⟩ (b, i) (hm b i)).trans ?_
    exact congrArg (fun t => if fr b then t else _) (zero_add _)
  have hr : picRun (parCirc n r S fr mxd ord hn ho) true F ω x =
      runZ S fr mxd ((lexList ord (List.finRange n)).map fun y => .mx y.1 y.2) f ω s₂ := by
    change runZ S fr mxd (labList n r κ ord) f ω ⟨x, 0⟩ = _
    rw [labList, runZ_append, runZ_append]
  rw [hr]
  refine ⟨fun b i => s₂.v (.data b i), fun b i => ?_, fun b i hb => ?_, fun b i hb => ?_⟩
  · refine (runZ_rounds (S := S) (fr := fr) (mxd := mxd) (f := f) (ω := ω) hn ho
      (rounds κ r) s₁ b i).trans ?_
    rw [h1, devZ, add_assoc, ← sum_add_distrib]
    refine congrArg (_ + ·) ((sum_rounds _).trans (sum_congr rfl fun z _ => ?_))
    have h2 : pre (ancZ S F z) ord b =
        ∑ k, pre (fun b => S z b * ∑ i, (F (.cpl z k b i)).2.1.2) ord b := by
      rw [← pre_sum]
      refine congrArg (fun g => pre g ord b) (funext fun b => ?_)
      rw [ancZ, mul_sum]
    have h5 : ∀ t : Fin r → Bool, ∑ k, S z b * t k = S z b * ∑ k, t k := fun t =>
      (mul_sum univ t (S z b)).symm
    refine (h5 _).trans ?_
    rw [← mul_add, h2, tapeZ, ← sum_add_distrib, ← sum_add_distrib]
    rfl
  · exact run_mxs_r hl s₂ (b, i) (hm b i) hb
  · exact run_mxs_v _ _ s₂ hb i

end Errors

end BiasedDirect

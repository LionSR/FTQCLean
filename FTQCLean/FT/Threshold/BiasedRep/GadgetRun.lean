/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedRep.Gadget

/-!
# The runs of the gadgets of the repetition code

The gadget of a location (`BiasedRep.gadList`, `BiasedRep.gop`) in the two pictures, with faults at
the couplings that are dephasing:

* in the X picture (`BiasedRep.runX_gadget`) the couplings read the qubits of the blocks and do not
  change them, so the record of an ancilla is the parity of the blocks of its measurement and of the
  flips of the ancilla;
* in the Z picture (`BiasedRep.runZ_gadget`) the ancilla is random and every coupling adds its bit
  to the qubit of the block, so that a measurement of a parity acts on all qubits of a block in the
  same way, and the record of an `X` measurement is the bit of the qubit with these additions.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Sections 12.1, 15.5.
-/

open Finset

namespace BiasedRep

open CSSTower (Op PF Fault PSt step run run_append run_cons run_nil run_v_of_notMem
  run_r_of_notMem step_v_of_notMem step_r_of_ne)

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {t u : ℕ}

/-- The locations of the labels of a gadget. -/
def gprog (l : L) (b : Bool) (op : Op Q) (P : List (Lab t u)) :
    List ((L × Lab t u) × Op (Qb Q t)) :=
  P.map fun g => ((l, g), gop b op g)

omit [DecidableEq Q] [DecidableEq L] in
theorem gprog_append (l : L) (b : Bool) (op : Op Q) (P P' : List (Lab t u)) :
    gprog l b op (P ++ P') = gprog l b op P ++ gprog l b op P' :=
  List.map_append

omit [DecidableEq Q] [DecidableEq L] in
theorem notMem_gprog {l : L} {b : Bool} {op : Op Q} {P : List (Lab t u)} {g : Lab t u}
    (h : g ∉ P) : (l, g) ∉ (gprog l b op P).map Prod.fst := by
  simpa [gprog] using h

/-- The X picture of the gadget. -/
abbrev runX (l : L) (b : Bool) (op : Op Q) (P : List (Lab t u)) (f : L × Lab t u → PF)
    (ω : L × Lab t u → Bool) (s : PSt (Qb Q t) (L × Lab t u)) : PSt (Qb Q t) (L × Lab t u) :=
  run (fun y => gbasis y.2) (gprog l b op P) f ω s

/-- The Z picture of the gadget. -/
abbrev runZ (l : L) (b : Bool) (op : Op Q) (P : List (Lab t u)) (f : L × Lab t u → PF)
    (ω : L × Lab t u → Bool) (s : PSt (Qb Q t) (L × Lab t u)) : PSt (Qb Q t) (L × Lab t u) :=
  run (fun y => !gbasis y.2) (gprog l b op P) f ω s

variable {l : L} {b : Bool} {op : Op Q} {f : L × Lab t u → PF} {ω : L × Lab t u → Bool}

/-! ### The values after one location -/

section Values

variable {Q' L' : Type} [DecidableEq Q'] [DecidableEq L'] {l' : L'} {a c : Q'} {g : PF} {w : Bool}
  {s : PSt Q' L'}

theorem step_prep_v (β : Bool) :
    (step β l' (.prep a) g w s).v a = (if β then w else 0) + g.1.1 :=
  Function.update_self ..

theorem step_cnot_false_fst (h : a ≠ c) :
    (step false l' (.cnot a c h) g w s).v a = s.v a + g.1.1 := by
  simp [step, h]

theorem step_cnot_false_snd (h : a ≠ c) :
    (step false l' (.cnot a c h) g w s).v c = s.v c + s.v a + g.1.2 := by
  simp [step]

theorem step_cnot_true_fst (h : a ≠ c) :
    (step true l' (.cnot a c h) g w s).v a = s.v a + s.v c + g.1.1 := by
  simp [step, h]

theorem step_cnot_true_snd (h : a ≠ c) :
    (step true l' (.cnot a c h) g w s).v c = s.v c + g.1.2 := by
  simp [step]

theorem step_meas_false_r : (step false l' (.meas a) g w s).r l' = s.v a + g.2 :=
  Function.update_self ..

end Values

/-! ### The couplings of a measurement of a parity -/

theorem runX_cpls {z : Bool} {k : Fin (2 * u + 1)}
    (hf : ∀ s i, inc b op z s = true → (f (l, .cpl z k s i)).1.1 = 0)
    (C : List ((Bool × Bool) × Fin (2 * t + 1)))
    (s : PSt (Qb Q t) (L × Lab t u)) :
    (∀ x, x ≠ .anc → x ≠ .spare true →
      (runX l b op (C.map fun y => .cpl z k y.1 y.2) f ω s).v x = s.v x) ∧
    (runX l b op (C.map fun y => .cpl z k y.1 y.2) f ω s).v .anc = s.v .anc +
      (C.map fun y => if inc b op z y.1 then
        s.v (src op y.1 y.2) + (f (l, .cpl z k y.1 y.2)).1.2 else 0).sum := by
  induction C generalizing s with
  | nil => exact ⟨fun _ _ _ => rfl, (add_zero _).symm⟩
  | cons y C ih =>
    have h1 : ∀ x, x ≠ .anc → x ≠ .spare true → (step false (l, Lab.cpl z k y.1 y.2)
        (gop b op (.cpl z k y.1 y.2)) (f (l, .cpl z k y.1 y.2)) (ω (l, .cpl z k y.1 y.2)) s).v x =
          s.v x := by
      intro x hx hx'
      by_cases h : inc b op z y.1 = true
      · rw [gop_cpl_pos h]
        by_cases he : x = src op y.1 y.2
        · rw [he, step_cnot_false_fst, hf _ _ h, add_zero]
        · exact step_v_of_notMem (by simp [Op.supp, he, hx])
      · rw [gop_cpl_neg h]
        exact step_v_of_notMem (by simpa [Op.supp] using hx')
    have h2 : (step false (l, Lab.cpl z k y.1 y.2) (gop b op (.cpl z k y.1 y.2))
        (f (l, .cpl z k y.1 y.2)) (ω (l, .cpl z k y.1 y.2)) s).v .anc = s.v .anc +
          if inc b op z y.1 then s.v (src op y.1 y.2) + (f (l, .cpl z k y.1 y.2)).1.2 else 0 := by
      by_cases h : inc b op z y.1 = true
      · rw [gop_cpl_pos h, ite_eq_left h]
        rw [step_cnot_false_snd, add_assoc]
      · rw [gop_cpl_neg h, ite_eq_right h, add_zero]
        exact step_v_of_notMem (by simp [Op.supp])
    obtain ⟨h3, h4⟩ := ih (step false (l, Lab.cpl z k y.1 y.2) (gop b op (.cpl z k y.1 y.2))
      (f (l, .cpl z k y.1 y.2)) (ω (l, .cpl z k y.1 y.2)) s)
    refine ⟨fun x hx hx' => (h3 x hx hx').trans (h1 x hx hx'), h4.trans ?_⟩
    rw [h2, List.map_cons, List.sum_cons, ← add_assoc]
    congr 2
    refine List.map_congr_left fun y' _ => ?_
    rw [h1 _ (src_ne_anc _ _ _) (src_ne_spare _ _ _ _)]

theorem runZ_cpls {z : Bool} {k : Fin (2 * u + 1)}
    (hf : ∀ s i, inc b op z s = true → (f (l, .cpl z k s i)).1.2 = 0)
    (C : List ((Bool × Bool) × Fin (2 * t + 1)))
    (s : PSt (Qb Q t) (L × Lab t u)) :
    (runZ l b op (C.map fun y => .cpl z k y.1 y.2) f ω s).v .anc = s.v .anc ∧
    ∀ x, x ≠ .anc → x ≠ .spare true →
      (runZ l b op (C.map fun y => .cpl z k y.1 y.2) f ω s).v x = s.v x +
        (C.map fun y => if inc b op z y.1 ∧ src op y.1 y.2 = x then
          s.v .anc + (f (l, .cpl z k y.1 y.2)).1.1 else 0).sum := by
  induction C generalizing s with
  | nil => exact ⟨rfl, fun _ _ _ => (add_zero _).symm⟩
  | cons y C ih =>
    have h1 : (step true (l, Lab.cpl z k y.1 y.2) (gop b op (.cpl z k y.1 y.2))
        (f (l, .cpl z k y.1 y.2)) (ω (l, .cpl z k y.1 y.2)) s).v .anc = s.v .anc := by
      by_cases h : inc b op z y.1 = true
      · rw [gop_cpl_pos h]
        rw [step_cnot_true_snd, hf _ _ h, add_zero]
      · rw [gop_cpl_neg h]
        exact step_v_of_notMem (by simp [Op.supp])
    have h2 : ∀ x, x ≠ .anc → x ≠ .spare true → (step true (l, Lab.cpl z k y.1 y.2)
        (gop b op (.cpl z k y.1 y.2)) (f (l, .cpl z k y.1 y.2)) (ω (l, .cpl z k y.1 y.2)) s).v x =
          s.v x + if inc b op z y.1 ∧ src op y.1 y.2 = x then
            s.v .anc + (f (l, .cpl z k y.1 y.2)).1.1 else 0 := by
      intro x hx hx'
      by_cases h : inc b op z y.1 = true
      · rw [gop_cpl_pos h]
        by_cases h' : src op y.1 y.2 = x
        · rw [ite_eq_left ⟨h, h'⟩, ← h', step_cnot_true_fst, add_assoc]
        · rw [ite_eq_right fun he => h' he.2, add_zero]
          exact step_v_of_notMem (by simp [Op.supp, Ne.symm h', hx])
      · rw [gop_cpl_neg h, ite_eq_right fun he => h he.1, add_zero]
        exact step_v_of_notMem (by simpa [Op.supp] using hx')
    obtain ⟨h3, h4⟩ := ih (step true (l, Lab.cpl z k y.1 y.2) (gop b op (.cpl z k y.1 y.2))
      (f (l, .cpl z k y.1 y.2)) (ω (l, .cpl z k y.1 y.2)) s)
    refine ⟨h3.trans h1, fun x hx hx' => (h4 x hx hx').trans ?_⟩
    rw [h2 x hx hx', h1, List.map_cons, List.sum_cons, ← add_assoc]

/-! ### The measurements of the parities -/

theorem runX_oneRound (w : Bool × Fin (2 * u + 1))
    (hf : ∀ s i, inc b op w.1 s = true → (f (l, .cpl w.1 w.2 s i)).1.1 = 0)
    (s : PSt (Qb Q t) (L × Lab t u)) :
    (∀ x, x ≠ .anc → x ≠ .spare true → (runX l b op (oneRound w) f ω s).v x = s.v x) ∧
    (runX l b op (oneRound w) f ω s).r (l, .read w.1 w.2) = (f (l, .anc w.1 w.2)).1.1 +
      (∑ y : (Bool × Bool) × Fin (2 * t + 1), if inc b op w.1 y.1 then
        s.v (src op y.1 y.2) + (f (l, .cpl w.1 w.2 y.1 y.2)).1.2 else 0) +
      (f (l, .read w.1 w.2)).2 := by
  unfold oneRound
  set s₁ := step false (l, Lab.anc w.1 w.2) (gop b op (.anc w.1 w.2)) (f (l, .anc w.1 w.2))
    (ω (l, .anc w.1 w.2)) s with hs₁
  have h0 : ∀ x, x ≠ .anc → s₁.v x = s.v x := fun x hx =>
    step_v_of_notMem (by simpa [gop, Op.supp] using hx)
  have h0' : s₁.v .anc = (f (l, .anc w.1 w.2)).1.1 :=
    (step_prep_v false).trans (zero_add _)
  obtain ⟨h1, h2⟩ := runX_cpls (l := l) (b := b) (op := op) (ω := ω) hf
    (univ : Finset ((Bool × Bool) × Fin (2 * t + 1))).toList s₁
  set s₂ := runX l b op ((univ : Finset ((Bool × Bool) × Fin (2 * t + 1))).toList.map
    fun y => .cpl w.1 w.2 y.1 y.2) f ω s₁ with hs₂
  have hr : runX l b op (Lab.anc w.1 w.2 :: (cpls w.1 w.2 ++ [Lab.read w.1 w.2])) f ω s =
      step false (l, Lab.read w.1 w.2) (.meas .anc) (f (l, .read w.1 w.2))
        (ω (l, .read w.1 w.2)) s₂ := by
    change runX l b op (cpls w.1 w.2 ++ [Lab.read w.1 w.2]) f ω s₁ = _
    unfold runX
    rw [gprog_append, run_append]
    rfl
  rw [hr]
  refine ⟨fun x hx hx' => ?_, ?_⟩
  · refine Eq.trans (?_ : _ = s₂.v x) ((h1 x hx hx').trans (h0 x hx))
    exact step_v_of_notMem (by simpa [Op.supp] using hx)
  · refine Eq.trans (?_ : _ = s₂.v .anc + (f (l, .read w.1 w.2)).2) ?_
    · exact step_meas_false_r
    · rw [h2, h0', sum_map_toList]
      congr 2
      refine sum_congr rfl fun y _ => ?_
      rw [h0 _ (src_ne_anc _ _ _)]

theorem runZ_oneRound (w : Bool × Fin (2 * u + 1))
    (hf : ∀ s i, inc b op w.1 s = true → (f (l, .cpl w.1 w.2 s i)).1.2 = 0)
    (s : PSt (Qb Q t) (L × Lab t u)) :
    ∀ x, x ≠ .anc → x ≠ .spare true → (runZ l b op (oneRound w) f ω s).v x = s.v x +
      ∑ y : (Bool × Bool) × Fin (2 * t + 1), if inc b op w.1 y.1 ∧ src op y.1 y.2 = x then
        ω (l, .anc w.1 w.2) + (f (l, .anc w.1 w.2)).1.1 +
          (f (l, .cpl w.1 w.2 y.1 y.2)).1.1 else 0 := by
  unfold oneRound
  set s₁ := step true (l, Lab.anc w.1 w.2) (gop b op (.anc w.1 w.2)) (f (l, .anc w.1 w.2))
    (ω (l, .anc w.1 w.2)) s with hs₁
  have h0 : ∀ x, x ≠ .anc → s₁.v x = s.v x := fun x hx =>
    step_v_of_notMem (by simpa [gop, Op.supp] using hx)
  have h0' : s₁.v .anc = ω (l, .anc w.1 w.2) + (f (l, .anc w.1 w.2)).1.1 :=
    step_prep_v true
  obtain ⟨-, h2⟩ := runZ_cpls (l := l) (b := b) (op := op) (ω := ω) hf
    (univ : Finset ((Bool × Bool) × Fin (2 * t + 1))).toList s₁
  set s₂ := runZ l b op ((univ : Finset ((Bool × Bool) × Fin (2 * t + 1))).toList.map
    fun y => .cpl w.1 w.2 y.1 y.2) f ω s₁ with hs₂
  have hr : runZ l b op (Lab.anc w.1 w.2 :: (cpls w.1 w.2 ++ [Lab.read w.1 w.2])) f ω s =
      step true (l, Lab.read w.1 w.2) (.meas .anc) (f (l, .read w.1 w.2))
        (ω (l, .read w.1 w.2)) s₂ := by
    change runZ l b op (cpls w.1 w.2 ++ [Lab.read w.1 w.2]) f ω s₁ = _
    unfold runZ
    rw [gprog_append, run_append]
    rfl
  intro x hx hx'
  rw [hr]
  refine Eq.trans (?_ : _ = s₂.v x) ?_
  · exact step_v_of_notMem (by simpa [Op.supp] using hx)
  · rw [h2 x hx hx', h0 x hx, h0', sum_map_toList]

theorem runX_rounds (hf : ∀ z k s i, inc b op z s = true → (f (l, .cpl z k s i)).1.1 = 0)
    (D : List (Bool × Fin (2 * u + 1))) (s : PSt (Qb Q t) (L × Lab t u)) :
    (∀ x, x ≠ .anc → x ≠ .spare true →
      (runX l b op (D.flatMap oneRound) f ω s).v x = s.v x) ∧
    ∀ w ∈ D, (runX l b op (D.flatMap oneRound) f ω s).r (l, .read w.1 w.2) =
      (f (l, .anc w.1 w.2)).1.1 +
        (∑ y : (Bool × Bool) × Fin (2 * t + 1), if inc b op w.1 y.1 then
          s.v (src op y.1 y.2) + (f (l, .cpl w.1 w.2 y.1 y.2)).1.2 else 0) +
        (f (l, .read w.1 w.2)).2 := by
  induction D generalizing s with
  | nil => exact ⟨fun _ _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons w D ih =>
    obtain ⟨h1, h2⟩ := runX_oneRound (b := b) (op := op) (ω := ω) w (hf w.1 w.2) s
    obtain ⟨h3, h4⟩ := ih (runX l b op (oneRound w) f ω s)
    have hr : runX l b op ((w :: D).flatMap oneRound) f ω s =
        runX l b op (D.flatMap oneRound) f ω (runX l b op (oneRound w) f ω s) := by
      unfold runX
      rw [List.flatMap_cons, gprog_append, run_append]
    rw [hr]
    refine ⟨fun x hx hx' => (h3 x hx hx').trans (h1 x hx hx'), fun w' hw' => ?_⟩
    by_cases hD : w' ∈ D
    · rw [h4 w' hD]
      congr 2
      refine sum_congr rfl fun y _ => ?_
      rw [h1 _ (src_ne_anc _ _ _) (src_ne_spare _ _ _ _)]
    · obtain rfl : w' = w := (List.mem_cons.mp hw').resolve_right hD
      rw [runX, run_r_of_notMem (notMem_gprog fun hm => hD ?_), h2]
      obtain ⟨w'', hw'', hm⟩ := List.mem_flatMap.mp hm
      unfold oneRound cpls at hm
      have : w' = w'' := by simpa [Prod.ext_iff] using hm
      rwa [this]

theorem runZ_rounds (hf : ∀ z k s i, inc b op z s = true → (f (l, .cpl z k s i)).1.2 = 0)
    (D : List (Bool × Fin (2 * u + 1))) (s : PSt (Qb Q t) (L × Lab t u)) :
    ∀ x, x ≠ .anc → x ≠ .spare true → (runZ l b op (D.flatMap oneRound) f ω s).v x = s.v x +
      (D.map fun w => ∑ y : (Bool × Bool) × Fin (2 * t + 1),
        if inc b op w.1 y.1 ∧ src op y.1 y.2 = x then
          ω (l, .anc w.1 w.2) + (f (l, .anc w.1 w.2)).1.1 +
            (f (l, .cpl w.1 w.2 y.1 y.2)).1.1 else 0).sum := by
  induction D generalizing s with
  | nil => exact fun _ _ _ => (add_zero _).symm
  | cons w D ih =>
    intro x hx hx'
    have hr : runZ l b op ((w :: D).flatMap oneRound) f ω s =
        runZ l b op (D.flatMap oneRound) f ω (runZ l b op (oneRound w) f ω s) := by
      unfold runZ
      rw [List.flatMap_cons, gprog_append, run_append]
    rw [hr, ih _ x hx hx', runZ_oneRound w (hf w.1 w.2) s x hx hx', List.map_cons, List.sum_cons,
      add_assoc]

/-! ### The preparations and the measurements of the blocks -/

theorem run_freshs (β : L × Lab t u → Bool) (D : List (Bool × Fin (2 * t + 1)))
    (s : PSt (Qb Q t) (L × Lab t u)) : ∀ y ∈ D,
      (run β (gprog l b op (D.map fun y => .fresh y.1 y.2)) f ω s).v (.fresh y.1 y.2) =
        (if β (l, .fresh y.1 y.2) then ω (l, .fresh y.1 y.2) else 0) +
          (f (l, .fresh y.1 y.2)).1.1 := by
  induction D generalizing s with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons y D ih =>
    intro y' hy'
    by_cases hD : y' ∈ D
    · exact ih _ y' hD
    · obtain rfl : y' = y := (List.mem_cons.mp hy').resolve_right hD
      change (run β (gprog l b op (D.map fun y => .fresh y.1 y.2)) f ω
        (step (β (l, .fresh y'.1 y'.2)) (l, Lab.fresh y'.1 y'.2)
          (.prep (.fresh y'.1 y'.2)) _ _ s)).v _ = _
      refine (run_v_of_notMem (fun x hx hm => hD ?_) _).trans (step_prep_v _)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      obtain ⟨y'', hy'', rfl⟩ := List.mem_map.mp hg
      have : y' = y'' := by simpa [gop, Op.supp, Prod.ext_iff] using hm
      rwa [this]

omit [DecidableEq Q] in
/-- The active input positions have distinct qubits. -/
theorem qubit_inj {j j' : Bool} (h : mxOn b op j = true)
    (h' : mxOn b op j' = true ∨ ∃ z, inc b op z (false, j') = true)
    (he : op.qubit j' = op.qubit j) : j' = j := by
  cases op with
  | cnot a c hac =>
    cases j <;> cases j' <;> first | rfl | exact absurd he hac | exact absurd he.symm hac
  | _ => cases j <;> cases j' <;> simp_all [mxOn, inc]

theorem runZ_mxs (D : List (Bool × Fin (2 * t + 1))) (hD : D.Nodup)
    (s : PSt (Qb Q t) (L × Lab t u)) : ∀ y ∈ D, mxOn b op y.1 = true →
      (runZ l b op (D.map fun y => .mx y.1 y.2) f ω s).r (l, .mx y.1 y.2) =
        s.v (.data (op.qubit y.1) y.2) + (f (l, .mx y.1 y.2)).2 := by
  induction D generalizing s with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons y D ih =>
    intro y' hy' hon
    rw [List.nodup_cons] at hD
    rcases List.mem_cons.mp hy' with rfl | hm
    · have hne : (Lab.mx y'.1 y'.2 : Lab t u) ∉ D.map fun y => .mx y.1 y.2 := by
        intro hm
        obtain ⟨y'', hy'', he⟩ := List.mem_map.mp hm
        have : y'' = y' := by simpa [Prod.ext_iff] using he
        exact hD.1 (this ▸ hy'')
      change (runZ l b op (D.map fun y => .mx y.1 y.2) f ω (step false (l, Lab.mx y'.1 y'.2)
        (gop b op (.mx y'.1 y'.2 : Lab t u)) _ _ s)).r _ = _
      rw [runZ, run_r_of_notMem (notMem_gprog hne)]
      rw [gop_mx_pos hon]
      exact step_meas_false_r
    · refine (ih hD.2 _ y' hm hon).trans ?_
      congr 1
      refine step_v_of_notMem ?_
      change Qb.data (op.qubit y'.1) y'.2 ∉ (gop b op (.mx y.1 y.2 : Lab t u)).supp
      by_cases h : mxOn b op y.1 = true
      · rw [gop_mx_pos h]
        simp only [Op.supp, List.mem_singleton, Qb.data.injEq]
        rintro ⟨h1, h2⟩
        exact hD.1 ((Prod.ext (qubit_inj h (Or.inl hon) h1) h2 : y' = y) ▸ hm)
      · rw [gop_mx_neg h]
        simp [Op.supp]

/-! ### The gadget -/

omit [DecidableEq Q] [DecidableEq L] in
theorem notMem_supp_mxs {p : Bool} {i : Fin (2 * t + 1)} {D : List (Bool × Fin (2 * t + 1))} :
    ∀ x ∈ gprog l b op ((D.map fun y => .mx y.1 y.2) ++ [.close] : List (Lab t u)),
      Qb.fresh p i ∉ x.2.supp := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hg
    by_cases h : mxOn b op y.1 = true
    · rw [gop_mx_pos h]
      simp [Op.supp]
    · rw [gop_mx_neg h]
      simp [Op.supp]
  · obtain rfl := List.mem_singleton.mp hg
    simp [gop, Op.supp]

theorem notMem_rounds_mxs {w : Bool × Fin (2 * u + 1)} {D : List (Bool × Fin (2 * t + 1))} :
    (.read w.1 w.2 : Lab t u) ∉ (D.map fun y => .mx y.1 y.2) ++ [.close] := by
  simp

/-- **The X picture of a gadget with dephasing faults at the couplings**: a fresh block holds the
tape of its preparation, and the record of the ancilla of a parity is the sum of the bits of the
blocks in it and of the flips of the ancilla. -/
theorem runX_gadget (hf : ∀ z k s i, inc b op z s = true → (f (l, .cpl z k s i)).1.1 = 0)
    (s : PSt (Qb Q t) (L × Lab t u)) :
    (∀ p i, (runX l b op (gadList t u) f ω s).v (.fresh p i) =
      ω (l, .fresh p i) + (f (l, .fresh p i)).1.1) ∧
    ∀ z k, (runX l b op (gadList t u) f ω s).r (l, .read z k) = (f (l, .anc z k)).1.1 +
      (∑ y : (Bool × Bool) × Fin (2 * t + 1), if inc b op z y.1 then
        (if y.1.1 then ω (l, .fresh y.1.2 y.2) + (f (l, .fresh y.1.2 y.2)).1.1
          else s.v (.data (op.qubit y.1.2) y.2)) + (f (l, .cpl z k y.1 y.2)).1.2 else 0) +
      (f (l, .read z k)).2 := by
  set s₁ := runX l b op ((univ : Finset (Bool × Fin (2 * t + 1))).toList.map
    fun y => .fresh y.1 y.2) f ω s with hs₁
  have h1 : ∀ p i, s₁.v (.fresh p i) = ω (l, .fresh p i) + (f (l, .fresh p i)).1.1 := fun p i =>
    run_freshs (fun y => gbasis y.2) _ s (p, i) (mem_toList.mpr (mem_univ _))
  have h1' : ∀ q i, s₁.v (.data q i) = s.v (.data q i) := fun q i => by
    refine run_v_of_notMem (fun x hx => ?_) s
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hg
    simp [gop, Op.supp]
  obtain ⟨h2, h3⟩ := runX_rounds (b := b) (op := op) (ω := ω) hf
    (univ : Finset (Bool × Fin (2 * u + 1))).toList s₁
  set s₂ := runX l b op ((univ : Finset (Bool × Fin (2 * u + 1))).toList.flatMap oneRound) f ω s₁
    with hs₂
  have hr : runX l b op (gadList t u) f ω s =
      runX l b op (((univ : Finset (Bool × Fin (2 * t + 1))).toList.map
        fun y => .mx y.1 y.2) ++ [.close]) f ω s₂ := by
    unfold runX gadList
    rw [gprog_append, run_append, gprog_append, run_append]
  rw [hr]
  refine ⟨fun p i => ?_, fun z k => ?_⟩
  · refine (run_v_of_notMem notMem_supp_mxs _).trans ?_
    rw [h2 _ (by simp) (by simp), h1]
  · refine (run_r_of_notMem (notMem_gprog (notMem_rounds_mxs (w := (z, k)))) _).trans ?_
    rw [h3 (z, k) (mem_toList.mpr (mem_univ _))]
    congr 2
    refine sum_congr rfl fun y _ => ?_
    obtain ⟨⟨o, j⟩, i⟩ := y
    cases o
    · exact congrArg (fun a => if inc b op z (false, j) then a + _ else 0) (h1' _ _)
    · exact congrArg (fun a => if inc b op z (true, j) then a + _ else 0) (h1 _ _)

/-- **The Z picture of a gadget with dephasing faults at the couplings**: every measurement of a
parity adds the random bit of its ancilla to every qubit of the blocks in the parity, up to the
faults at the couplings; the record of an `X` measurement is the bit of the qubit. -/
theorem runZ_gadget (hf : ∀ z k s i, inc b op z s = true → (f (l, .cpl z k s i)).1.2 = 0)
    (s : PSt (Qb Q t) (L × Lab t u)) :
    (∀ p i, (runZ l b op (gadList t u) f ω s).v (.fresh p i) = (f (l, .fresh p i)).1.1 +
      ∑ w : Bool × Fin (2 * u + 1), if inc b op w.1 (true, p) then
        ω (l, .anc w.1 w.2) + (f (l, .anc w.1 w.2)).1.1 +
          (f (l, .cpl w.1 w.2 (true, p) i)).1.1 else 0) ∧
    ∀ j i, mxOn b op j = true → (runZ l b op (gadList t u) f ω s).r (l, .mx j i) =
      s.v (.data (op.qubit j) i) + (∑ w : Bool × Fin (2 * u + 1), if inc b op w.1 (false, j) then
        ω (l, .anc w.1 w.2) + (f (l, .anc w.1 w.2)).1.1 +
          (f (l, .cpl w.1 w.2 (false, j) i)).1.1 else 0) + (f (l, .mx j i)).2 := by
  set s₁ := runZ l b op ((univ : Finset (Bool × Fin (2 * t + 1))).toList.map
    fun y => .fresh y.1 y.2) f ω s with hs₁
  have h1 : ∀ p i, s₁.v (.fresh p i) = (f (l, .fresh p i)).1.1 := fun p i =>
    (run_freshs (fun y => !gbasis y.2) _ s (p, i) (mem_toList.mpr (mem_univ _))).trans (zero_add _)
  have h1' : ∀ q i, s₁.v (.data q i) = s.v (.data q i) := fun q i => by
    refine run_v_of_notMem (fun x hx => ?_) s
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hg
    simp [gop, Op.supp]
  have h2 := runZ_rounds (b := b) (op := op) (ω := ω) hf
    (univ : Finset (Bool × Fin (2 * u + 1))).toList s₁
  set s₂ := runZ l b op ((univ : Finset (Bool × Fin (2 * u + 1))).toList.flatMap oneRound) f ω s₁
    with hs₂
  have hr : runZ l b op (gadList t u) f ω s =
      runZ l b op (((univ : Finset (Bool × Fin (2 * t + 1))).toList.map
        fun y => .mx y.1 y.2) ++ [.close]) f ω s₂ := by
    unfold runZ gadList
    rw [gprog_append, run_append, gprog_append, run_append]
  rw [hr]
  refine ⟨fun p i => ?_, fun j i hj => ?_⟩
  · refine (run_v_of_notMem notMem_supp_mxs _).trans ?_
    rw [h2 _ (by simp) (by simp), h1, sum_map_toList]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    rw [sum_eq_single ((true, p), i)]
    · exact if_congr (and_iff_left rfl) rfl rfl
    · rintro ⟨⟨o, j⟩, i'⟩ - hne
      refine ite_eq_right fun h => hne ?_
      cases o
      · exact absurd h.2 (by simp [src])
      · simpa [src, Prod.ext_iff] using h.2
    · exact fun h => absurd (mem_univ _) h
  · unfold runZ
    rw [gprog_append, run_append]
    refine (run_r_of_notMem (notMem_gprog (by simp)) _).trans ?_
    refine (runZ_mxs _ (nodup_toList _) s₂ (j, i) (mem_toList.mpr (mem_univ _)) hj).trans ?_
    rw [h2 _ (by simp) (by simp), h1', sum_map_toList]
    congr 2
    refine sum_congr rfl fun w _ => ?_
    rw [sum_eq_single ((false, j), i)]
    · exact if_congr (and_iff_left rfl) rfl rfl
    · rintro ⟨⟨o, j'⟩, i'⟩ - hne
      refine ite_eq_right fun h => hne ?_
      cases o
      · obtain ⟨h3, h4⟩ : op.qubit j' = op.qubit j ∧ i' = i := by simpa [src] using h.2
        rw [qubit_inj hj (Or.inr ⟨_, h.1⟩) h3, h4]
      · exact absurd h.2 (by simp [src])
    · exact fun h => absurd (mem_univ _) h

omit [DecidableEq Q] [DecidableEq L] in
/-- The gadget of a location acts on the blocks of its qubits only. -/
theorem notMem_supp_gadget {q : Q} (hq : q ∉ op.supp) (i : Fin (2 * t + 1))
    (P : List (Lab t u)) : ∀ x ∈ gprog l b op P, Qb.data q i ∉ x.2.supp := by
  have hne : ∀ j, op.qubit j ≠ q := fun j h => hq (by
    cases op <;> cases j <;> simp_all [Op.qubit, Op.supp])
  intro x hx
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
  cases g with
  | cpl z k s i' =>
    by_cases h : inc b op z s = true
    · rw [gop_cpl_pos h]
      unfold src
      split_ifs <;> simp [Op.supp, Ne.symm (hne _)]
    · rw [gop_cpl_neg h]
      simp [Op.supp]
  | mx j i' =>
    by_cases h : mxOn b op j = true
    · rw [gop_mx_pos h]
      simp [Op.supp, Ne.symm (hne _)]
    · rw [gop_mx_neg h]
      simp [Op.supp]
  | _ => simp [gop, Op.supp]

end BiasedRep

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.Machine
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.PlaneStep

/-!
# The sweeping machine on the torus `(ℤ/L)²`

The levels `k = 0, …, m` of `PlaneLevel.lean`, with the widths `160 · 128^k + 2`, are run on top of
each other, as in `Machine.lean`. This is an `InvariantMachine` for one type of errors of the toric
code (`planeSweeper`): all sites have the same initial state and the same rule, and there is no
clock. All counters are bounded by `N = 960 · 128^m + 20` (`card_planeState`).

`planeSweeper_corrects`: if the points of the faults have a hierarchy of isolated points up to the
level `m`, then errors and corrections together have no syndrome and do not wind around the torus.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Sweep

open Torus Memory Memory.Invariant

variable {L : ℕ}

/-! ### Bounded counters -/

/-- The states of the first half with counters up to `N`. -/
abbrev GCode (N : ℕ) : Type :=
  (F2 × Fin (N + 1) × F2) × (Option (F2 × Fin (N + 1)) × Option (Fin (N + 1)) ×
    Option (Fin (N + 1))) × (Fin (N + 1) × Fin (N + 1) × Fin (N + 1))

/-- The state with stopped counters. -/
def genc (N : ℕ) (s : GCell) : GCode N :=
  ((s.q, cap N s.age, s.o), (s.car.map fun a => (a.1, cap N a.2), s.up.map (cap N),
    s.dn.map (cap N)), (cap N s.u, cap N s.d, cap N s.h))

/-- The state of a code. -/
def gdec {N : ℕ} (c : GCode N) : GCell where
  q := c.1.1
  age := c.1.2.1
  car := c.2.1.1.map fun a => (a.1, (a.2 : ℕ))
  up := c.2.1.2.1.map Fin.val
  dn := c.2.1.2.2.map Fin.val
  u := c.2.2.1
  d := c.2.2.2.1
  h := c.2.2.2.2
  o := c.1.2.2

theorem carStep_dec {w N : ℕ} (hN : w ≤ N) (s : GCell) :
    carStep w (gdec (genc N s)).car = carStep w s.car := by
  change carStep w (Option.map _ (Option.map _ s.car)) = _
  rcases s.car with _ | ⟨b, n⟩
  · rfl
  · simp only [Option.map_some, carStep, cap]
    by_cases h : n < w
    · rw [ite_eq_left (by omega), ite_eq_left h, min_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right h]

theorem seedStep_dec {w N : ℕ} (hN : w ≤ N) (c : Option ℕ) :
    seedStep w ((c.map (cap N)).map Fin.val) = seedStep w c := by
  rcases c with _ | n
  · rfl
  · simp only [Option.map_some, seedStep, cap]
    by_cases h : n < w
    · rw [ite_eq_left (by omega), ite_eq_left h, min_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right h]

theorem gmoving_dec {w N : ℕ} (hN : w ≤ N) (s : GCell) :
    gmoving w (gdec (genc N s)) = gmoving w s := by
  rw [gmoving_eq, gmoving_eq, carStep_dec hN]

theorem see_cap {P : Prop} [Decidable P] {N n n' : ℕ} (h : n' = min n N) :
    min (see P n') N = min (see P n) N := by
  unfold see
  split_ifs
  · rfl
  · omega

/-- **The rule does not notice that the counters are stopped.** -/
theorem genc_gnext {w N : ℕ} (hN : 6 * w + 1 ≤ N) (a : F2) (s l b t : GCell) :
    genc N (gnext w a (gdec (genc N s)) (gdec (genc N l)) (gdec (genc N b)) (gdec (genc N t))) =
      genc N (gnext w a s l b t) := by
  have hcar := carStep_dec (show w ≤ N by omega) l
  have hup : seedStep w (gdec (genc N b)).up = seedStep w b.up := seedStep_dec (by omega) _
  have hdn : seedStep w (gdec (genc N t)).dn = seedStep w t.dn := seedStep_dec (by omega) _
  have harr : Arrives w (gdec (genc N l)) (gdec (genc N b)) (gdec (genc N t)) ↔
      Arrives w l b t := by unfold Arrives; rw [hcar, hup, hdn]
  have hq : (gdec (genc N s)).q = s.q := rfl
  have hbq : (gdec (genc N b)).q = b.q := rfl
  have htq : (gdec (genc N t)).q = t.q := rfl
  have hcol : Col w (gdec (genc N l)) ↔ Col w l := by
    unfold Col
    have h1 : (gdec (genc N l)).u ≤ w ↔ l.u ≤ w := by change min l.u N ≤ w ↔ _; omega
    have h2 : (gdec (genc N l)).d ≤ w ↔ l.d ≤ w := by change min l.d N ≤ w ↔ _; omega
    rw [h1, h2]
    exact Iff.rfl
  have hage : min (gAge a (gdec (genc N s))) N = min (gAge a s) N := by
    unfold gAge
    split_ifs
    · change min (min s.age N + 1) N = _; omega
    · rfl
  have hu : min (see (b.q = 1) (gdec (genc N b)).u) N = min (see (b.q = 1) b.u) N := see_cap rfl
  have hd : min (see (t.q = 1) (gdec (genc N t)).d) N = min (see (t.q = 1) t.d) N := see_cap rfl
  have hh : min (see (Col w l) (gdec (genc N l)).h) N = min (see (Col w l) l.h) N := see_cap rfl
  have hcolEq : ∀ n, see (Col w (gdec (genc N l))) n = see (Col w l) n := fun n => by
    unfold see; simp only [hcol]
  have hfree : Free₂ w (gdec (genc N l)) (gdec (genc N b)) ↔ Free₂ w l b := by
    unfold Free₂
    rw [hcolEq]
    simp only [hbq]
    omega
  have h3 : 3 * w ≤ gAge a (gdec (genc N s)) ↔ 3 * w ≤ gAge a s := by omega
  have h6 : 6 * w + 1 ≤ gAge a (gdec (genc N s)) ↔ 6 * w + 1 ≤ gAge a s := by omega
  have cu := cap_congr hu
  have cd := cap_congr hd
  have ch := cap_congr hh
  have ca := cap_congr hage
  generalize gdec (genc N s) = s' at *
  generalize gdec (genc N l) = l' at *
  generalize gdec (genc N b) = b' at *
  generalize gdec (genc N t) = t' at *
  unfold gnext
  simp only [harr, hq, hbq, htq, hfree, h3, h6, hcar, hup, hdn, hcolEq]
  split_ifs
  · simp only [genc, cu, cd, ch]
  · simp only [genc, cu, cd, ch]
  · simp only [genc, cu, cd, ch]
  · simp only [genc, cu, cd, ch, ca]

/-! ### The machine -/

/-- The bound for all counters of the levels `0, …, m`. -/
def bound₂ (m : ℕ) : ℕ := 960 * 128 ^ m + 20

theorem width₂_le {k m : ℕ} (h : k ≤ m) : 6 * width₂ k + 1 ≤ bound₂ m := by
  have := Nat.pow_le_pow_right (show 0 < 128 by norm_num) h
  unfold width₂ bound₂
  omega

/-- The new states of the levels in one round. The arguments are the insertion and the states of the
levels at the site, on its left, below and above. -/
def cascade₂ (a : F2) (s l b t : ℕ → GCell × Cell) : ℕ → GCell × Cell
  | 0 =>
    let g := gnext (width₂ 0) a (s 0).1 (l 0).1 (b 0).1 (t 0).1
    (g, next (width₂ 0) g.o (s 0).2 (b 0).2)
  | k + 1 =>
    let g := gnext (width₂ (k + 1)) (cascade₂ a s l b t k).2.o (s (k + 1)).1 (l (k + 1)).1
      (b (k + 1)).1 (t (k + 1)).1
    (g, next (width₂ (k + 1)) g.o (s (k + 1)).2 (b (k + 1)).2)

/-- The state of a site: the coded states of the levels, and the last outcome. -/
abbrev PlaneState (m : ℕ) : Type := (Fin (m + 1) → GCode (bound₂ m) × Code (bound₂ m)) × F2

/-- The state of a level. -/
def level₂ {m : ℕ} (s : PlaneState m) (k : ℕ) : GCell × Cell :=
  if h : k < m + 1 then (gdec (s.1 ⟨k, h⟩).1, dec (s.1 ⟨k, h⟩).2) else (gempty 0, empty 0)

/-- The coded state of a level. -/
def enc₂ (N : ℕ) (s : GCell × Cell) : GCode N × Code N := (genc N s.1, enc N s.2)

/-- **The sweeping machine on the torus** with the levels `0, …, m`. -/
def planeSweeper (m : ℕ) : InvariantMachine 2 (PlaneState m) where
  init := (fun _ => enc₂ (bound₂ m) (gempty (bound₂ m), empty (bound₂ m)), 0)
  rule a s β := (fun k => enc₂ (bound₂ m) (cascade₂ (a + s.2) (level₂ s) (level₂ (β (0, false)))
    (level₂ (β (1, false))) (level₂ (β (1, true))) k), a)
  out s i := if i = 0 then ∑ k : Fin (m + 1), gmoving (width₂ k) (gdec (s.1 k).1)
    else ∑ k : Fin (m + 1), moving (width₂ k) (dec (s.1 k).2)

/-- The number of coded states of a level. -/
theorem card_codes (N : ℕ) : Fintype.card (GCode N × Code N) =
    64 * (N + 1) ^ 7 * (2 * (N + 1) + 1) * (N + 2) ^ 2 := by
  have h2 : Fintype.card F2 = 2 := ZMod.card 2
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_option, h2]
  ring

/-- The number of states. -/
theorem card_planeState (m : ℕ) : Fintype.card (PlaneState m) =
    (64 * (bound₂ m + 1) ^ 7 * (2 * (bound₂ m + 1) + 1) * (bound₂ m + 2) ^ 2) ^ (m + 1) * 2 := by
  have h2 : Fintype.card F2 = 2 := ZMod.card 2
  rw [Fintype.card_prod, Fintype.card_fun, card_codes, Fintype.card_fin, h2]

/-- The states of a level in the run. -/
def levelCells (N : ℕ) (I : Fn L) (k t : ℕ) (x y : ZMod L) : GCell × Cell :=
  (gcells (width₂ k) N (input₂ N I k) t x y,
    cells (width₂ k) N (fun t y => gout (width₂ k) N (input₂ N I k) t x y) t y)

/-- The input on the torus. -/
def planeInput (o : ℕ → Site 2 L → F2) : Fn L := fun t x y => change o t ![x, y]

/-- The states of the levels. -/
theorem run_planeSweeper (m : ℕ) (o : ℕ → Site 2 L → F2) (t : ℕ) : ∀ x : Site 2 L,
    (planeSweeper m).run o t x =
      (fun k : Fin (m + 1) => enc₂ (bound₂ m)
          (levelCells (bound₂ m) (planeInput o) k t (x 0) (x 1)),
        if t = 0 then 0 else o (t - 1) x) := by
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
    intro x
    change (planeSweeper m).rule (o t x) _ _ = _
    simp only [ih]
    have hvec : (![x 0, x 1] : Site 2 L) = x := by
      funext i; fin_cases i <;> rfl
    refine Prod.ext (funext fun k => ?_) (by simp [planeSweeper])
    set N := bound₂ m with hN
    set I : Fn L := planeInput o with hI
    have hstep : ∀ k ≤ m, ∀ s l b u : ℕ → GCell × Cell,
        (∀ j ≤ m, s j = (gdec (genc N (levelCells N I j t (x 0) (x 1)).1),
          dec (enc N (levelCells N I j t (x 0) (x 1)).2))) →
        (∀ j ≤ m, l j = (gdec (genc N (levelCells N I j t (x 0 - 1) (x 1)).1),
          dec (enc N (levelCells N I j t (x 0 - 1) (x 1)).2))) →
        (∀ j ≤ m, b j = (gdec (genc N (levelCells N I j t (x 0) (x 1 - 1)).1),
          dec (enc N (levelCells N I j t (x 0) (x 1 - 1)).2))) →
        (∀ j ≤ m, u j = (gdec (genc N (levelCells N I j t (x 0) (x 1 + 1)).1),
          dec (enc N (levelCells N I j t (x 0) (x 1 + 1)).2))) →
        enc₂ N (cascade₂ (I t (x 0) (x 1)) s l b u k) =
          enc₂ N (levelCells N I k (t + 1) (x 0) (x 1)) := by
      -- one level
      have hone : ∀ k ≤ m, ∀ s l b u : ℕ → GCell × Cell,
          s k = (gdec (genc N (levelCells N I k t (x 0) (x 1)).1),
            dec (enc N (levelCells N I k t (x 0) (x 1)).2)) →
          l k = (gdec (genc N (levelCells N I k t (x 0 - 1) (x 1)).1),
            dec (enc N (levelCells N I k t (x 0 - 1) (x 1)).2)) →
          b k = (gdec (genc N (levelCells N I k t (x 0) (x 1 - 1)).1),
            dec (enc N (levelCells N I k t (x 0) (x 1 - 1)).2)) →
          u k = (gdec (genc N (levelCells N I k t (x 0) (x 1 + 1)).1),
            dec (enc N (levelCells N I k t (x 0) (x 1 + 1)).2)) →
          enc₂ N (gnext (width₂ k) (input₂ N I k t (x 0) (x 1)) (s k).1 (l k).1 (b k).1 (u k).1,
            next (width₂ k) (gnext (width₂ k) (input₂ N I k t (x 0) (x 1)) (s k).1 (l k).1
              (b k).1 (u k).1).o (s k).2 (b k).2) =
              enc₂ N (levelCells N I k (t + 1) (x 0) (x 1)) := by
        intro k hk s l b u hs hl hb hu
        have hw := width₂_le hk
        rw [hs, hl, hb, hu]
        dsimp only
        have h1 := genc_gnext (N := N) hw (input₂ N I k t (x 0) (x 1))
          (levelCells N I k t (x 0) (x 1)).1 (levelCells N I k t (x 0 - 1) (x 1)).1
          (levelCells N I k t (x 0) (x 1 - 1)).1 (levelCells N I k t (x 0) (x 1 + 1)).1
        have h2 := congrArg (fun c : GCode N => c.1.2.2) h1
        have h3 := enc_next (w := width₂ k) (N := N) (by omega)
          (gnext (width₂ k) (input₂ N I k t (x 0) (x 1)) (levelCells N I k t (x 0) (x 1)).1
            (levelCells N I k t (x 0 - 1) (x 1)).1 (levelCells N I k t (x 0) (x 1 - 1)).1
              (levelCells N I k t (x 0) (x 1 + 1)).1).o
          (levelCells N I k t (x 0) (x 1)).2 (levelCells N I k t (x 0) (x 1 - 1)).2
        refine Prod.ext h1 ?_
        refine Eq.trans ?_ h3
        change enc N (next _ (gnext _ _ _ _ _ _).o _ _) = enc N (next _ (gnext _ _ _ _ _ _).o _ _)
        have h2' : (gnext (width₂ k) (input₂ N I k t (x 0) (x 1))
            (gdec (genc N (levelCells N I k t (x 0) (x 1)).1))
            (gdec (genc N (levelCells N I k t (x 0 - 1) (x 1)).1))
            (gdec (genc N (levelCells N I k t (x 0) (x 1 - 1)).1))
            (gdec (genc N (levelCells N I k t (x 0) (x 1 + 1)).1))).o =
            (gnext (width₂ k) (input₂ N I k t (x 0) (x 1)) (levelCells N I k t (x 0) (x 1)).1
              (levelCells N I k t (x 0 - 1) (x 1)).1 (levelCells N I k t (x 0) (x 1 - 1)).1
                (levelCells N I k t (x 0) (x 1 + 1)).1).o := h2
        rw [h2']
      intro k
      induction k with
      | zero =>
        intro hk s l b u hs hl hb hu
        exact hone 0 hk s l b u (hs 0 hk) (hl 0 hk) (hb 0 hk) (hu 0 hk)
      | succ k ihk =>
        intro hk s l b u hs hl hb hu
        have h1 := ihk (by omega) s l b u hs hl hb hu
        have h2 : (cascade₂ (I t (x 0) (x 1)) s l b u k).2.o = input₂ N I (k + 1) t (x 0) (x 1) :=
          congrArg (fun c : GCode N × Code N => c.2.2.2.2.2.2.2) h1
        have h3 := hone (k + 1) hk s l b u (hs _ hk) (hl _ hk) (hb _ hk) (hu _ hk)
        unfold cascade₂
        rw [h2]
        exact h3
    have hin : o t x + (if t = 0 then 0 else o (t - 1) x) = I t (x 0) (x 1) := by
      rw [hI]; unfold planeInput; rw [hvec]; rfl
    have n1 : nbSite x (0, false) 0 = x 0 - 1 := by simp [nbSite]
    have n2 : nbSite x (0, false) 1 = x 1 := by simp [nbSite]
    have n3 : nbSite x (1, false) 0 = x 0 := by simp [nbSite]
    have n4 : nbSite x (1, false) 1 = x 1 - 1 := by simp [nbSite]
    have n5 : nbSite x (1, true) 0 = x 0 := by simp [nbSite]
    have n6 : nbSite x (1, true) 1 = x 1 + 1 := by simp [nbSite]
    change enc₂ N (cascade₂ (o t x + (if t = 0 then 0 else o (t - 1) x)) _ _ _ _ k) = _
    rw [hin]
    refine hstep k (Nat.lt_succ_iff.1 k.isLt) _ _ _ _ (fun j hj => ?_) (fun j hj => ?_)
      (fun j hj => ?_) fun j hj => ?_
    · exact dite_eq_left (Nat.lt_succ_of_le hj)
    · refine (dite_eq_left (Nat.lt_succ_of_le hj)).trans ?_
      simp only [n1, n2]
      rfl
    · refine (dite_eq_left (Nat.lt_succ_of_le hj)).trans ?_
      simp only [n3, n4]
      rfl
    · refine (dite_eq_left (Nat.lt_succ_of_le hj)).trans ?_
      simp only [n5, n6]
      rfl

/-- The corrections of a round. -/
theorem out_planeSweeper (m : ℕ) (o : ℕ → Site 2 L → F2) (t : ℕ) (x : Site 2 L) :
    (planeSweeper m).out ((planeSweeper m).run o (t + 1) x) 0 = ∑ k ∈ range (m + 1),
        (lines₂ (bound₂ m) (planeInput o) k).h₁ t (x 0) (x 1) ∧
      (planeSweeper m).out ((planeSweeper m).run o (t + 1) x) 1 = ∑ k ∈ range (m + 1),
        (lines₂ (bound₂ m) (planeInput o) k).h₂ t (x 0) (x 1) := by
  rw [run_planeSweeper]
  constructor
  · rw [← Fin.sum_univ_eq_sum_range
      (fun k => (lines₂ (bound₂ m) (planeInput o) k).h₁ t (x 0) (x 1)) (m + 1)]
    change ∑ k : Fin (m + 1), gmoving (width₂ k) (gdec (genc (bound₂ m) _)) = _
    refine sum_congr rfl fun k _ => ?_
    have := width₂_le (Nat.lt_succ_iff.1 k.isLt)
    exact (gmoving_dec (by omega) _).trans (add_zero _).symm
  · rw [← Fin.sum_univ_eq_sum_range
      (fun k => (lines₂ (bound₂ m) (planeInput o) k).h₂ t (x 0) (x 1)) (m + 1)]
    change ∑ k : Fin (m + 1), moving (width₂ k) (dec (enc (bound₂ m) _)) = _
    refine sum_congr rfl fun k _ => ?_
    have := width₂_le (Nat.lt_succ_iff.1 k.isLt)
    exact (moving_dec_enc (by omega) _).trans (zero_add _).symm

/-! ### Correctness -/

variable {T : ℕ}

/-- The faults as a chain. -/
def faultChain (z : Fault 2 L T → F2) : Chain₂ L where
  h₁ t x y := errAt z t (![x, y], 0)
  h₂ t x y := errAt z t (![x, y], 1)
  v t x y := flipAt z t ![x, y]

/-- The changes of the outcomes are the boundary of the faults. -/
theorem bdy_faultChain [NeZero L] (z : Fault 2 L T → F2) (t : ℕ) (x y : ZMod L) :
    (faultChain z).bdy t x y = planeInput (outcomes z) t x y := by
  unfold planeInput
  rw [change_outcomes, relBd_torus, Fin.sum_univ_two]
  have h1 : (![x, y] : Site 2 L) - Pi.single 0 1 = ![x - 1, y] := by
    funext i; fin_cases i <;> simp
  have h2 : (![x, y] : Site 2 L) - Pi.single 1 1 = ![x, y - 1] := by
    funext i; fin_cases i <;> simp
  rw [h1, h2]
  exact (add_assoc _ _ _).symm

/-- A trivial cycle in the notation of the torus. -/
theorem trivial_mem [NeZero L] {a b : ZMod L → ZMod L → F2} (h : Trivial₂ a b)
    {w : Site 2 L × Fin 2 → F2} (h0 : ∀ x, w (x, 0) = a (x 0) (x 1))
    (h1 : ∀ x, w (x, 1) = b (x 0) (x 1)) : relBd ends noOpen w = 0 ∧ w ∈ noWinding 2 L := by
  constructor
  · funext x
    rw [relBd_torus, Fin.sum_univ_two, h0, h0, h1, h1]
    simpa using h.closed (x 0) (x 1)
  · intro i
    unfold flux
    fin_cases i
    · refine Eq.trans ?_ h.flux₁
      refine sum_bij' (fun x _ => x 1) (fun y _ => ![0, y]) (fun _ _ => mem_univ _)
        (fun y _ => by simp) (fun x hx => ?_) (fun y _ => by simp) fun x hx => ?_
      · have h2 : x 0 = 0 := (mem_filter.1 hx).2
        funext i; fin_cases i
        · exact h2.symm
        · rfl
      · have h2 : x 0 = 0 := (mem_filter.1 hx).2
        exact (h0 x).trans (by rw [h2])
    · refine Eq.trans ?_ h.flux₂
      refine sum_bij' (fun x _ => x 0) (fun y _ => ![y, 0]) (fun _ _ => mem_univ _)
        (fun y _ => by simp) (fun x hx => ?_) (fun y _ => by simp) fun x hx => ?_
      · have h2 : x 1 = 0 := (mem_filter.1 hx).2
        funext i; fin_cases i
        · rfl
        · exact h2.symm
      · have h2 : x 1 = 0 := (mem_filter.1 hx).2
        exact (h1 x).trans (by rw [h2])

/-- **The sweeping machine corrects hierarchical faults.** -/
theorem planeSweeper_corrects [NeZero L] {m : ℕ} (hL : 5000 * 128 ^ m ≤ L)
    {z : Fault 2 L T → F2} {E : ℕ → Finset (Pt₂ L)} (hE : Hierarchy₂ E m)
    (hz : ∀ p, (faultChain z).On p → p ∈ E 0) (hT : ∀ v ∈ E 0, v.1 ≤ T) :
    ¬ RunFails (planeSweeper m) (2000 * 128 ^ m + 30) z := by
  set S := T + 1 + (2000 * 128 ^ m + 30) with hS
  set I := planeInput (outcomes z) with hI
  have hN : width₂ m < bound₂ m := by have := width₂_le (le_refl m); omega
  obtain ⟨-, c', -, h2, h3⟩ := levels_step₂ hL hN hE (bdy_faultChain z) hz (S := S)
    (fun v hv => by have := hT v hv; omega) (k := m + 1) le_rfl
  have h4 : ∀ p : Pt₂ L, ¬ c'.On p := fun p h => by
    obtain ⟨v, hv, -⟩ := h2 p h
    rw [hE.final] at hv
    exact absurd hv (notMem_empty _)
  have h5 : ∀ x y, total₁ S c' x y = 0 ∧ total₂ S c' x y = 0 := fun x y =>
    ⟨sum_eq_zero fun t _ => (Chain₂.eq_zero_of_not_on (h4 (t, x, y))).1,
      sum_eq_zero fun t _ => (Chain₂.eq_zero_of_not_on (h4 (t, x, y))).2.1⟩
  simp only [(h5 _ _).1, (h5 _ _).2, zero_add] at h3
  have hvec : ∀ x : Site 2 L, (![x 0, x 1] : Site 2 L) = x := fun x => by
    funext i; fin_cases i <;> rfl
  have herr : ∀ e : Site 2 L × Fin 2, accum z T e = ∑ t ∈ range S, errAt z t e := by
    intro e
    rw [accum_eq_sum, Finset.sum_apply]
    refine sum_subset (range_subset_range.2 (by omega)) fun t _ ht => ?_
    have : errAt z t = 0 := dite_eq_right fun h => ht (mem_range.2 h)
    rw [this]; rfl
  unfold RunFails
  refine not_not.2 (trivial_mem h3 (fun x => ?_) fun x => ?_)
  · rw [herr, sum_congr rfl fun t _ => (out_planeSweeper m (outcomes z) t x).1, sum_comm]
    unfold total₁ faultChain
    simp only [hvec]
    rfl
  · rw [herr, sum_congr rfl fun t _ => (out_planeSweeper m (outcomes z) t x).2, sum_comm]
    unfold total₂ faultChain
    simp only [hvec]
    rfl

end LocalDecoder.Sweep

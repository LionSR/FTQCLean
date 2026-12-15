/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LocalCP.Sched

/-!
# Every level of the tower on two lines has nearest-neighbour gates

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): with qubits on two lines and gates between nearest neighbours
only, concatenated protocols still work, the blocks of a level sitting side by side and the
transversal gates done by moving qubits next to each other.

A scheduled circuit with sites is **placed on two lines** (`LSpec.Placed`) when

1. every `CNOT` acts on neighbours of two lines (`LadderAdj`), and
2. two distinct qubits are never at the same site while both are in use (`QSpec.Live`): a site
   holds one qubit at a time; after the last location of a qubit, or before a preparation that
   resets it, the site may be used by another qubit.

Every level of the tower on two lines is placed if the level `0` is (`placed_ltower`), and the
level `0` of a circuit whose qubits are at distinct columns, with lanes long enough for its
`CNOT`s, is placed (`placed_lbase`).

The second condition is what makes the qubits of a level physical qubits at fixed sites: a qubit
of the circuit is a physical qubit between a preparation and the last location before the next
preparation; the lane ancillas of a walk are prepared at its start and are free after it.

## Main definitions

* `QSpec.Live`: the steps at which a qubit is in use.
* `LSpec.Placed`: nearest-neighbour `CNOT`s and one qubit in use per site.

## Main statements

* `mqIdx_lt`, `mqIdx_injective`, `sIdx_injective`: the columns of a level are distinct.
* `QSpec.ladderAdj_lconv`: the `CNOT`s of the conversion act on neighbours when the lanes are
  long enough.
* `QSpec.live_of_live_wfill`: wait locations do not extend the steps a qubit is in use.
* `placed_lbase`, `LSpec.placed_next`, `placed_ltower`: every level is placed on two lines.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

/-- `mqIdx` takes the values `0, …, 48`. -/
theorem mqIdx_lt (x : MQ) : mqIdx x < 49 := by
  rcases x with ⟨a, b⟩ | ⟨c, d, e⟩
  · have := a.isLt
    have := b.isLt
    simp only [mqIdx]
    omega
  · have := c.isLt
    have := d.isLt
    have := e.isLt
    simp only [mqIdx]
    omega

/-- The qubits of a block have distinct indices. -/
theorem mqIdx_injective : Function.Injective mqIdx := by
  rintro (⟨a, b⟩ | ⟨c, d, e⟩) (⟨a', b'⟩ | ⟨c', d', e'⟩) h <;> simp only [mqIdx] at h
  · have := a.isLt; have := b.isLt; have := a'.isLt; have := b'.isLt
    rw [show a = a' from Fin.ext (by omega), show b = b' from Fin.ext (by omega)]
  · have := a.isLt; have := b.isLt
    omega
  · have := a'.isLt; have := b'.isLt
    omega
  · have := c.isLt; have := d.isLt; have := e.isLt
    have := c'.isLt; have := d'.isLt; have := e'.isLt
    rw [show c = c' from Fin.ext (by omega), show d = d' from Fin.ext (by omega),
      show e = e' from Fin.ext (by omega)]

/-- Distinct sites have distinct numbers. -/
theorem sIdx_injective : Function.Injective sIdx := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  unfold sIdx at h
  cases b <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
  · rw [show a = c by omega]
  · omega
  · omega
  · rw [show a = c by omega]

/-! ### The sites of a walk -/

section Walk

variable {Q : Type} {R : ℕ}

/-- The positions of the lane used by a walk of `k` steps are `0, …, min k R - 1`, in order. -/
theorem map_val_walkLanes (R k : ℕ) : (walkLanes R k).map Fin.val = List.range (min k R) := by
  induction R with
  | zero => simp [walkLanes]
  | succ R ih =>
    have h : (walkLanes (R + 1) k).map Fin.val = (walkLanes R k).map Fin.val ++
        if R < k then [R] else [] := by
      simp only [walkLanes, List.finRange_succ_last, List.filter_append, List.filter_map,
        List.map_append, List.map_map]
      split_ifs <;> simp_all [Function.comp_def]
    rw [h, ih]
    split_ifs with hR
    · rw [show min k (R + 1) = R + 1 by omega, show min k R = R by omega, List.range_succ]
    · rw [show min k (R + 1) = min k R by omega, List.append_nil]

/-- A walk of `k` steps uses `min k R` positions of its lane. -/
theorem length_walkLanes (R k : ℕ) : (walkLanes R k).length = min k R := by
  rw [← List.length_map (f := Fin.val), map_val_walkLanes, List.length_range]

/-- The position `m` of the lane used by a walk is the ancilla `m`. -/
theorem val_getElem_walkLanes {k m : ℕ} (hm : m < (walkLanes R k).length) :
    ((walkLanes R k)[m]).val = m := by
  have h := congrArg (fun l => l[m]?) (map_val_walkLanes R k)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hm, List.getElem?_range
    (show m < min k R by rwa [← length_walkLanes]), Option.map_some, Option.some.injEq] at h
  exact h

/-- The site of the ancilla `i` of a lane of direction `d`. -/
theorem lsite_some (col : Q → ℕ) (q : Q) (d : Bool) (i : Fin R) :
    lsite col (q, some (d, i)) = (if d then col q + i.val else col q - i.val, true) := by
  cases d <;> rfl

/-- Neighbours on two lines are a symmetric relation. -/
theorem LadderAdj.symm {u v : ℕ × Bool} (h : LadderAdj u v) : LadderAdj v u := by
  unfold LadderAdj Geometry.LineAdj at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2, h1, h3.symm⟩

/-- The qubit `m + 1` of the path of a walk is the ancilla `m` of its lane. -/
theorem getElem_walkPath_succ {d : Bool} {k : ℕ} {b : Q} {p : List (LQ Q R)}
    (hp : walkPath R d k b = p) {m : ℕ} (hm : m + 1 < p.length) :
    ∃ i : Fin R, i.val = m ∧ p[m + 1] = (b, some (d, i)) := by
  subst hp
  have hm' : m < (walkLanes R k).length := by simpa [walkPath] using hm
  exact ⟨_, val_getElem_walkLanes hm', by simp [walkPath]⟩

/-- The path of a walk of `k` steps has `min k R + 1` qubits. -/
theorem length_walkPath (d : Bool) (k : ℕ) (b : Q) :
    (walkPath R d k b).length = min k R + 1 := by
  simp [walkPath, length_walkLanes]

/-- **Consecutive qubits of the path of a walk are neighbours on two lines.** -/
theorem ladderAdj_of_mem_zip_walkPath (col : Q → ℕ) {a b : Q} {e : LQ Q R × LQ Q R}
    (he : e ∈ (walkPath R (decide (col b < col a)) (walkDist col a b + 1) b).zip
      (walkPath R (decide (col b < col a)) (walkDist col a b + 1) b).tail) :
    LadderAdj (lsite col e.1) (lsite col e.2) := by
  have hlen := length_walkPath (R := R) (decide (col b < col a)) (walkDist col a b + 1) b
  generalize hp : walkPath R (decide (col b < col a)) (walkDist col a b + 1) b = p at he hlen
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 he
  have hm' : m + 1 < p.length := by
    simp only [List.length_zip, List.length_tail] at hm
    omega
  simp only [List.getElem_zip, List.getElem_tail]
  obtain ⟨i, hi, hpi⟩ := getElem_walkPath_succ hp hm'
  rw [hpi, lsite_some]
  have hd : (col b < col a → col b + walkDist col a b = col a) ∧
      (¬ col b < col a → walkDist col a b + col a = col b) := by
    unfold walkDist
    constructor <;> intro h <;> simp only [h, ↓reduceIte] <;> omega
  cases m with
  | zero =>
    have h0 : p[0] = (b, none) := by subst hp; rfl
    rw [h0]
    left
    refine ⟨?_, by simp [lsite]⟩
    split_ifs <;> simp [lsite, hi]
  | succ m =>
    obtain ⟨i', hi', hpi'⟩ := getElem_walkPath_succ hp (m := m) (by omega)
    rw [hpi', lsite_some]
    right
    unfold Geometry.LineAdj
    by_cases hab : col b < col a <;> simp only [hab, decide_true, decide_false,
      ↓reduceIte, Bool.false_eq_true, true_and] <;> omega

/-- **The last qubit of the path of a walk sits above `a`** when the lane is long enough. -/
theorem lsite_getLast_walkPath (col : Q → ℕ) {a b : Q} (h : walkDist col a b + 1 ≤ R) :
    lsite col ((walkPath R (decide (col b < col a)) (walkDist col a b + 1) b).getLast?.getD
      (b, none)) = (col a, true) := by
  have hlen := length_walkPath (R := R) (decide (col b < col a)) (walkDist col a b + 1) b
  generalize hp : walkPath R (decide (col b < col a)) (walkDist col a b + 1) b = p at hlen
  have hd : (col b < col a → col b + walkDist col a b = col a) ∧
      (¬ col b < col a → walkDist col a b + col a = col b) := by
    unfold walkDist
    constructor <;> intro h <;> simp only [h, ↓reduceIte] <;> omega
  rw [List.getLast?_eq_getElem?]
  obtain ⟨i, hi, hpi⟩ := getElem_walkPath_succ hp (m := walkDist col a b) (by omega)
  rw [show p.length - 1 = walkDist col a b + 1 by omega, List.getElem?_eq_getElem (by omega),
    Option.getD_some, hpi, lsite_some]
  by_cases hab : col b < col a <;> simp only [hab, decide_true, decide_false, ↓reduceIte,
    Bool.false_eq_true, Prod.mk.injEq, and_true] <;> omega

/-- **The `CNOT`s of a walk act on neighbours on two lines** when the lane is long enough. -/
theorem ladderAdj_of_mem_walkKs (col : Q → ℕ) {a b : Q} (h : walkDist col a b + 1 ≤ R)
    {x x' : LQ Q R} (hx : QK.cx x x' ∈ walkKs col R a b) :
    LadderAdj (lsite col x) (lsite col x') := by
  have hz := fun e (he : e ∈ (walkPath R (decide (col b < col a)) (walkDist col a b + 1) b).zip
      (walkPath R (decide (col b < col a)) (walkDist col a b + 1) b).tail) =>
    ladderAdj_of_mem_zip_walkPath col he
  have hl := lsite_getLast_walkPath col h
  unfold walkKs at hx
  generalize walkPath R (decide (col b < col a)) (walkDist col a b + 1) b = p at hx hz hl
  have hsw : ∀ e ∈ p.zip p.tail, QK.cx x x' ∈ swapKs e.1 e.2 →
      LadderAdj (lsite col x) (lsite col x') := by
    rintro ⟨e₁, e₂⟩ he hxe
    have := hz _ he
    simp only [swapKs, List.mem_cons, QK.cx.injEq, List.not_mem_nil, or_false] at hxe
    rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · exact this.symm
    · exact this
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_reverse,
    List.mem_singleton] at hx
  rcases hx with ((⟨y, -, hy⟩ | ⟨e, he, hxe⟩) | hc) | ⟨e, he, hxe⟩
  · cases hy
  · exact hsw e he hxe
  · rw [QK.cx.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [hl]
    exact Or.inl ⟨rfl, by simp [lsite]⟩
  · exact hsw e he hxe

/-- **The qubits of the path of a walk**: its data qubit and the ancillas of its lane before
the position `k`. -/
theorem mem_walkPath_iff {d : Bool} {k : ℕ} {b : Q} {x : LQ Q R} :
    x ∈ walkPath R d k b ↔ x = (b, none) ∨ ∃ i : Fin R, i.val < k ∧ x = (b, some (d, i)) := by
  simp [walkPath, walkLanes, eq_comm]

/-- **The qubits of a walk on a lane** are qubits of the path of the walk. -/
theorem mem_walkPath_of_mem_walkKs [DecidableEq Q] {col : Q → ℕ} {a b : Q} {c : QK (LQ Q R)}
    (hc : c ∈ walkKs col R a b) {z : LQ Q R} (hz : z ∈ c.supp) (hz2 : z.2 ≠ none) :
    z ∈ walkPath R (decide (col b < col a)) (walkDist col a b + 1) b := by
  unfold walkKs at hc
  generalize walkPath R (decide (col b < col a)) (walkDist col a b + 1) b = p at hc ⊢
  have hsw : ∀ e ∈ p.zip p.tail, c ∈ swapKs e.1 e.2 → z ∈ p := by
    rintro ⟨e₁, e₂⟩ he hce
    have h1 := (List.of_mem_zip he).1
    have h2 := List.mem_of_mem_tail (List.of_mem_zip he).2
    simp only [swapKs, List.mem_cons, List.not_mem_nil, or_false] at hce
    rcases hce with rfl | rfl | rfl <;>
      simp only [QK.supp, QK.op, QOp.supp, Finset.mem_insert, Finset.mem_singleton] at hz <;>
      rcases hz with rfl | rfl <;> assumption
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_reverse,
    List.mem_singleton] at hc
  rcases hc with ((⟨y, hy, rfl⟩ | ⟨e, he, hce⟩) | rfl) | ⟨e, he, hce⟩
  · simp only [QK.supp, QK.op, QOp.supp, Finset.mem_singleton] at hz
    subst hz
    exact List.mem_of_mem_tail hy
  · exact hsw e he hce
  · simp only [QK.supp, QK.op, QOp.supp, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact absurd rfl hz2
    · cases h : p.getLast? with
      | none => simp [h] at hz2
      | some y =>
        rw [Option.getD_some]
        exact List.mem_of_getLast? h
  · exact hsw e he hce

/-- The two directions of the walk: towards larger columns by `walkDist`, or towards smaller
ones. -/
theorem walkDist_spec (col : Q → ℕ) (a b : Q) :
    (col b < col a → col b + walkDist col a b = col a) ∧
      (¬ col b < col a → walkDist col a b + col a = col b) := by
  unfold walkDist
  constructor <;> intro h <;> simp only [h, ↓reduceIte] <;> omega

/-- **Distinct qubits of the path of a walk are at distinct sites.** -/
theorem lsite_injOn_walkPath (col : Q → ℕ) {a b : Q} {x x' : LQ Q R}
    (hx : x ∈ walkPath R (decide (col b < col a)) (walkDist col a b + 1) b)
    (hx' : x' ∈ walkPath R (decide (col b < col a)) (walkDist col a b + 1) b)
    (h : lsite col x = lsite col x') : x = x' := by
  have hd := walkDist_spec col a b
  rcases mem_walkPath_iff.1 hx with rfl | ⟨i, hi, rfl⟩ <;>
    rcases mem_walkPath_iff.1 hx' with rfl | ⟨i', hi', rfl⟩
  · rfl
  · rw [lsite_some] at h
    simp [lsite] at h
  · rw [lsite_some] at h
    simp [lsite] at h
  · rw [lsite_some, lsite_some, Prod.mk.injEq] at h
    have : i = i' := by
      apply Fin.ext
      by_cases hab : col b < col a <;> simp only [hab, decide_true, decide_false, ↓reduceIte,
        Bool.false_eq_true] at h <;> omega
    rw [this]

/-- **The qubits of the path of a walk sit between the columns of `a` and `b`.** -/
theorem lsite_mem_walkPath_le (col : Q → ℕ) {a b : Q} {x : LQ Q R}
    (hx : x ∈ walkPath R (decide (col b < col a)) (walkDist col a b + 1) b) :
    min (col a) (col b) ≤ (lsite col x).1 ∧ (lsite col x).1 ≤ max (col a) (col b) := by
  have hd := walkDist_spec col a b
  rcases mem_walkPath_iff.1 hx with rfl | ⟨i, hi, rfl⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · rw [lsite_some]
    by_cases hab : col b < col a <;> simp only [hab, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true] <;> omega

end Walk

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **The qubit `q` is in use at the step `t`**: `t` lies between the steps of two locations on
`q`, no location between them (the second included) resetting `q`. -/
def Live (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (q : Q) (t : ℕ) : Prop :=
  ∃ i j, i ≤ j ∧ q ∈ A.blk i ∧ q ∈ A.blk j ∧ τ i ≤ t ∧ t ≤ τ j ∧
    ∀ k, i < k → k ≤ j → q ∈ A.blk k → ¬ (A.kind k).IsReset

/-- **The `CNOT`s of the conversion act on neighbours of two lines** when every lane is long
enough for the walk it carries: the `SWAP`s join a data qubit to the first ancilla of its lane
(same column) and consecutive ancillas (neighbouring columns of the top line); the `CNOT` of a
walk joins the last ancilla, above `a`, to `a`. -/
theorem ladderAdj_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    (hR : ∀ j a b, A.kind j = .cx a b → walkDist col a b + 1 ≤ R) (y : Fin (A.ln col R + 2))
    (x x' : LQ Q R) (hy : (A.lconv col R).kind y = .cx x x') :
    LadderAdj (lsite col x) (lsite col x') := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (A.lEq col R).surjective y
  have hm := A.lconv_kind_mem col R ⟨i, s⟩
  rw [hy] at hm
  cases i using Fin.cases with
  | zero =>
    obtain ⟨q, l, he⟩ := exists_of_mem_lanePrefix hm
    cases he
  | succ j =>
    change QK.cx x x' ∈ lblock col R (A.kind j) at hm
    cases hk : A.kind j with
    | cx a b =>
      rw [hk] at hm
      exact ladderAdj_of_mem_walkKs col (hR j a b hk) hm
    | _ =>
      rw [hk] at hm
      simp [lblock, QK.lift] at hm

/-- **Wait locations do not extend the use of a qubit**: a qubit in use at a step of the filled
circuit is in use at that step of the circuit. -/
theorem live_of_live_wfill {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) {q : Q}
    {t : ℕ} (hl : (A.wfill τ).Live (A.wtime τ) q t) : A.Live τ q t := by
  have _ := h
  obtain ⟨y₁, y₂, hle, h₁, h₂, ht₁, ht₂, hnr⟩ := hl
  obtain ⟨⟨j₁, t₁⟩, rfl⟩ := (A.wEq τ).surjective y₁
  obtain ⟨⟨j₂, t₂⟩, rfl⟩ := (A.wEq τ).surjective y₂
  rw [wtime_wEq] at ht₁ ht₂
  have hj : j₁ ≤ j₂ := by
    rcases hle.lt_or_eq with hlt | he
    · rcases (A.wEq_lt_iff τ).1 hlt with hlt | ⟨he, -⟩
      · exact hlt.le
      · exact he.le
    · exact (congrArg Sigma.fst ((A.wEq τ).injective he)).le
  have hlater : ∀ k, j₁ < k → k ≤ j₂ → q ∈ A.blk k → ¬ (A.kind k).IsReset := by
    intro k hk hk₂ hq hr
    have hle' : A.wEq τ ⟨k, A.wlast τ k⟩ ≤ A.wEq τ ⟨j₂, t₂⟩ := by
      rcases hk₂.lt_or_eq with hk₂ | rfl
      · exact ((A.wEq_lt_iff τ).2 (Or.inl hk₂)).le
      · have := A.wlen_of_isReset τ hr
        unfold wlen at this
        rw [A.eq_wlast_of_not_lt τ (t := t₂) (by omega)]
    refine hnr _ ((A.wEq_lt_iff τ).2 (Or.inl hk)) hle' ?_ ?_
    · rw [blk, wfill_kind_last]
      exact hq
    · rw [wfill_kind_last]
      exact hr
  have hq₂ : q ∈ A.blk j₂ := A.blk_wfill_subset τ j₂ t₂ h₂
  have hτ₂ := A.wstep_le τ j₂ t₂
  by_cases hw : t₁.val < (A.wcells τ j₁).length
  · obtain ⟨c, hc⟩ : ∃ c, (A.wcells τ j₁)[t₁.val] = c := ⟨_, rfl⟩
    have hcm := A.mem_wcells.1 (hc ▸ List.getElem_mem hw)
    rw [blk, A.wfill_kind_wait τ j₁ t₁ hw, hc, QK.supp_idle, mem_singleton] at h₁
    rw [A.wstep_wait hw, hc] at ht₁
    subst h₁
    obtain ⟨hnr₁, i, hi, -, hgi⟩ := A.exists_prev_of_gap_pos (by omega : 0 < A.gap τ j₁ c.1)
    obtain ⟨hij, hqi, hmax⟩ := A.prev_eq_some_iff.1 hi
    refine ⟨i, j₂, (hij.trans_le hj).le, hqi, hq₂, by omega, by omega, fun k hk hk₂ hqk => ?_⟩
    rcases lt_trichotomy k j₁ with hk₁ | rfl | hk₁
    · exact absurd (hmax k hk₁ hqk) (not_le.2 hk)
    · exact hnr₁
    · exact hlater k hk₁ hk₂ hqk
  · obtain rfl := A.eq_wlast_of_not_lt τ hw
    rw [blk, wfill_kind_last] at h₁
    rw [wstep_last] at ht₁
    exact ⟨j₁, j₂, hj, h₁, hq₂, ht₁, by omega, hlater⟩

/-- **The `CNOT`s of the filled circuit are those of the circuit**: the waits are phase
gates. -/
theorem exists_kind_eq_cx_of_wfill {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ}
    {y : Fin (A.wn τ + 2)} {x x' : Q} (hy : (A.wfill τ).kind y = .cx x x') :
    ∃ j, A.kind j = .cx x x' := by
  obtain ⟨⟨j, t⟩, rfl⟩ := (A.wEq τ).surjective y
  by_cases ht : t.val < (A.wcells τ j).length
  · rw [A.wfill_kind_wait τ j t ht] at hy
    simp [QK.idle] at hy
  · rw [A.eq_wlast_of_not_lt τ ht, wfill_kind_last] at hy
    exact ⟨j, hy⟩

/-- **The order of the converted circuit**, non-strict form: by block, then within the
block. -/
theorem lEq_le_iff (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    {p p' : Σ i : Fin (n + 3), Fin (A.lblockI col R i).length} :
    A.lEq col R p ≤ A.lEq col R p' ↔ p.1 < p'.1 ∨ p.1 = p'.1 ∧ p.2.val ≤ p'.2.val := by
  rw [← not_lt, A.lEq_lt_iff]
  obtain ⟨i, s⟩ := p
  obtain ⟨i', s'⟩ := p'
  simp only
  constructor
  · intro h
    rcases lt_trichotomy i i' with hi | rfl | hi
    · exact Or.inl hi
    · simp only [lt_irrefl, true_and, false_or, not_lt] at h
      exact Or.inr ⟨rfl, h⟩
    · exact absurd (Or.inl hi) h
  · rintro (hi | ⟨rfl, hs⟩) (hi' | ⟨he, hs'⟩)
    · exact lt_asymm hi hi'
    · exact hi.ne he.symm
    · exact lt_irrefl _ hi'
    · omega

/-- **A lane qubit is prepared in its block before it is used**: a location of the converted
circuit acting on a lane qubit `x` is preceded in its block by the preparation of `x`, which in
the prefix is the location itself. -/
theorem exists_prep_of_mem_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {x : LQ Q R}
    (hx : x.2 ≠ none) {i : Fin (n + 3)} {s : Fin (A.lblockI col R i).length}
    (hs : x ∈ (A.lconv col R).blk (A.lEq col R ⟨i, s⟩)) :
    ∃ k : Fin (A.lblockI col R i).length, k.val ≤ s.val ∧
      (A.lconv col R).kind (A.lEq col R ⟨i, k⟩) = .prep x ∧ (i = 0 → k = s) := by
  change x ∈ ((A.lconv col R).kind _).supp at hs
  cases i using Fin.cases with
  | zero =>
    obtain ⟨q, l, he⟩ := A.lconv_kind_zero col R s
    rw [he] at hs
    simp only [QK.supp, QK.op, QOp.supp, Finset.mem_singleton] at hs
    exact ⟨s, le_rfl, by rw [he, hs], fun _ => rfl⟩
  | succ j =>
    obtain ⟨a, b, hab⟩ := exists_cx_of_mem_lblock (A.lconv_kind_mem_succ col R j s) hs hx
    obtain ⟨P, M, hPM, hM⟩ := exists_walkKs_eq col R a b
    have hL : A.lblockI col R j.succ = P.map QK.prep ++ M := by
      change lblock col R (A.kind j) = _
      rw [hab]
      exact hPM
    rw [lconv_kind] at hs
    have key : ∀ m (hm : m < (A.lblockI col R j.succ).length),
        x ∈ (A.lblockI col R j.succ)[m].supp →
        ∃ k, ∃ hk : k < (A.lblockI col R j.succ).length, k ≤ m ∧
          (A.lblockI col R j.succ)[k] = .prep x := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm hxm
        rcases prep_or_earlier_of_eq_append (S := fun x => x.2 ≠ none) hL hM hx hm hxm with
          h | ⟨m', hm', hxm'⟩
        · exact ⟨m, hm, le_rfl, h⟩
        · obtain ⟨k, hk, hkm, he⟩ := ih m' hm' _ hxm'
          exact ⟨k, hk, hkm.trans hm'.le, he⟩
    obtain ⟨k, hk, hks, he⟩ := key s.val s.isLt hs
    exact ⟨⟨k, hk⟩, hks, by rw [lconv_kind]; exact he, fun h => absurd h (Fin.succ_ne_zero j)⟩

/-- **A lane qubit is in use within one block only**: in the prefix at the single step of its
preparation, or within the walk of a `CNOT` of `A` onto its owner, as a qubit of the path of
the walk, during the steps of the block of that `CNOT`. -/
theorem lane_of_live_lconv {A : QSpec Q n Out} {col : Q → ℕ} {R : ℕ} {τ : Fin (n + 2) → ℕ}
    {x : LQ Q R} (hx : x.2 ≠ none) {t : ℕ}
    (hl : (A.lconv col R).Live (A.ltime col R τ) x t) :
    (∃ s : Fin (A.lblockI col R 0).length, t = s.val ∧
      (A.lconv col R).kind (A.lEq col R ⟨0, s⟩) = .prep x) ∨
    ∃ j a, A.kind j = .cx a x.1 ∧
      x ∈ walkPath R (decide (col x.1 < col a)) (walkDist col a x.1 + 1) x.1 ∧
      (lanePrefix Q R).length ≤ t ∧ (t - (lanePrefix Q R).length) / (7 * R + 1) = τ j := by
  obtain ⟨y₁, y₂, hle, h₁, h₂, ht₁, ht₂, hnr⟩ := hl
  obtain ⟨⟨i₁, s₁⟩, rfl⟩ := (A.lEq col R).surjective y₁
  obtain ⟨⟨i₂, s₂⟩, rfl⟩ := (A.lEq col R).surjective y₂
  obtain ⟨k, hks, hk, hk0⟩ := A.exists_prep_of_mem_lconv col R hx h₂
  have hky : A.lEq col R ⟨i₂, k⟩ ≤ A.lEq col R ⟨i₁, s₁⟩ := by
    refine le_of_not_gt fun hc => hnr _ hc ((A.lEq_le_iff col R).2 (Or.inr ⟨rfl, hks⟩)) ?_ ?_
    · change x ∈ ((A.lconv col R).kind _).supp
      rw [hk]
      simp [QK.supp, QK.op, QOp.supp]
    · rw [hk]
      trivial
  rw [A.lEq_le_iff col R] at hle hky
  simp only at hle hky
  obtain rfl : i₁ = i₂ := by
    rcases hle with h | ⟨h, -⟩
    · rcases hky with h' | ⟨h', -⟩
      · exact absurd h (lt_asymm h')
      · exact absurd h (h' ▸ lt_irrefl _)
    · exact h
  simp only [lt_irrefl, true_and, false_or] at hle hky
  cases i₁ using Fin.cases with
  | zero =>
    obtain rfl := hk0 rfl
    rw [ltime_lEq_zero] at ht₁ ht₂
    exact Or.inl ⟨k, by omega, hk⟩
  | succ j =>
    have hm := A.lconv_kind_mem_succ col R j s₂
    obtain ⟨a, b, hab⟩ := exists_cx_of_mem_lblock hm h₂ hx
    rw [hab] at hm
    have hp := mem_walkPath_of_mem_walkKs hm h₂ hx
    obtain rfl : x.1 = b := fst_of_mem_walkPath hp
    have hlen : s₂.val < 7 * R + 1 :=
      s₂.isLt.trans_le (length_lblock_le col R (A.kind j))
    rw [ltime_lEq_succ] at ht₁ ht₂
    refine Or.inr ⟨j, a, hab, hp, by omega, Nat.div_eq_of_lt_le ?_ ?_⟩
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, one_mul, Nat.mul_comm]
      omega

/-- **Two lane qubits in use at one step at one site** are qubits of the walks of two distinct
`CNOT`s of `A` run at the same step: the preparations of the prefix run one at a time, and two
distinct qubits of one walk are at distinct sites. -/
theorem exists_walks_of_live_lconv {A : QSpec Q n Out} {col : Q → ℕ} {R : ℕ}
    {τ : Fin (n + 2) → ℕ} {x x' : LQ Q R} (hne : x ≠ x') (hx : x.2 ≠ none) (hx' : x'.2 ≠ none)
    {t : ℕ} (hl : (A.lconv col R).Live (A.ltime col R τ) x t)
    (hl' : (A.lconv col R).Live (A.ltime col R τ) x' t) (hs : lsite col x = lsite col x') :
    ∃ j j' a a', j ≠ j' ∧ τ j = τ j' ∧ A.kind j = .cx a x.1 ∧ A.kind j' = .cx a' x'.1 ∧
      x ∈ walkPath R (decide (col x.1 < col a)) (walkDist col a x.1 + 1) x.1 ∧
      x' ∈ walkPath R (decide (col x'.1 < col a')) (walkDist col a' x'.1 + 1) x'.1 := by
  rcases lane_of_live_lconv hx hl with ⟨s, hts, hks⟩ | ⟨j, a, hj, hmem, hL, hjt⟩ <;>
    rcases lane_of_live_lconv hx' hl' with ⟨s', hts', hks'⟩ | ⟨j', a', hj', hmem', hL', hjt'⟩
  · obtain rfl : s = s' := Fin.ext (by omega)
    rw [hks] at hks'
    exact absurd (QK.prep.inj hks') hne
  · have : s.val < (lanePrefix Q R).length := s.isLt
    omega
  · have : s'.val < (lanePrefix Q R).length := s'.isLt
    omega
  · refine ⟨j, j', a, a', fun hjj => hne ?_, by rw [← hjt, ← hjt'], hj, hj', hmem, hmem'⟩
    subst hjj
    rw [hj] at hj'
    obtain ⟨rfl, he⟩ := QK.cx.inj hj'
    rw [he] at hmem
    exact lsite_injOn_walkPath col hmem hmem' hs

end QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}

/-- **A scheduled circuit placed on two lines** (Section 15.2.2): every `CNOT` acts on
neighbours, and two distinct qubits in use at the same step are at distinct sites. -/
def LSpec.Placed (T : LSpec Q Out) : Prop :=
  (∀ j q q', T.spec.kind j = .cx q q' → LadderAdj (T.site q) (T.site q')) ∧
    ∀ q q' t, q ≠ q' → T.spec.Live T.time q t → T.spec.Live T.time q' t → T.site q ≠ T.site q'

/-- **The level `0` is placed on two lines**: the qubits of `A` at distinct columns, lanes long
enough for its `CNOT`s, one location of `A` at a time. -/
theorem placed_lbase {n : ℕ} (A : QSpec Q n Out) (col : Q → ℕ) (hcol : Function.Injective col)
    (R : ℕ) (hR : ∀ j a b, A.kind j = .cx a b → walkDist col a b + 1 ≤ R) :
    (lbase A col R).Placed := by
  have hS := QSpec.isSched_ltime A.isSched_val col R
  refine ⟨fun y x x' hy => ?_, fun X X' t hne hX hX' hs => ?_⟩
  · obtain ⟨j, hj⟩ := QSpec.exists_kind_eq_cx_of_wfill hy
    exact QSpec.ladderAdj_lconv A col R hR j x x' hj
  replace hX := QSpec.live_of_live_wfill hS hX
  replace hX' := QSpec.live_of_live_wfill hS hX'
  change lsite col X = lsite col X' at hs
  rcases X with ⟨q, _ | ⟨d, i⟩⟩ <;> rcases X' with ⟨q', _ | ⟨d', i'⟩⟩
  · simp only [lsite, Prod.mk.injEq, and_true] at hs
    exact hne (by rw [hcol hs])
  · rw [lsite_some] at hs
    simp [lsite] at hs
  · rw [lsite_some] at hs
    simp [lsite] at hs
  · obtain ⟨j, j', -, -, hjj, hτ, -⟩ :=
      QSpec.exists_walks_of_live_lconv hne (by simp) (by simp) hX hX' hs
    exact hjj (Fin.ext hτ)

-- SKEL unit=g15.lcp_geom size=L route=(i) dist ≤ 146; (ii) phases and live projection
/-- **One level keeps the circuit placed on two lines.** `CNOT`s: the qubits of a segment are
blocks of neighbouring sites, so the columns of a compiled `CNOT` differ by at most `146` and the
lanes of `147` ancillas suffice. Sites: a compiled data qubit in use is in a block of a qubit in
use at the level below (resets of the level below reset the whole block); a lane ancilla is in
use within one walk only; walks run at the same time belong to segments of the same phase, whose
sites are three apart at the level below, so that their columns do not meet. -/
theorem LSpec.placed_next {T : LSpec Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) (hP : T.Placed) : T.next.Placed := by
  sorry

/-- **Every level of the tower on two lines is placed on two lines**, if the level `0` is. -/
theorem placed_ltower {T : LSpec Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) (hP : T.Placed) : ∀ k, (ltower T k).Placed
  | 0 => hP
  | k + 1 => LSpec.placed_next (isSched_ltower hS k) (isFull_ltower hS hF k)
      (placed_ltower hS hF hP k)

end MemTower

end HilbertMB

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParTower
import FTQCSkel.FT.LocalCP.Walk

/-!
# The tower on two lines: schedules, levels and sizes

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): concatenation on two lines, each level placed so that the blocks of
the next level sit side by side, with the parallelism of Definition 10.1 (Section 15.5.1).

One level of the tower on two lines (`LSpec.next`) is

1. the Steane compilation `compile` of the scheduled circuit of the level below, scheduled by
   windows of `3 · 459` steps (`QSpec.pctime`): the segment of a location `j` runs in the third
   `lphase j` of the window of its step, `lphase j` being the smallest site of its qubits
   modulo `3`, so that segments run at the same time are three sites apart;
2. the conversion to two lines `lconv` (`FTQCSkel.FT.LocalCP.Walk`), the qubit `(q, x)` of a
   block at the column `49 sIdx (site q) + mqIdx x` and lanes of `147` ancillas, every block of
   `1030` steps run in the time of one step of the compiled circuit (`QSpec.ltime`);
3. the filling of the idle steps with wait locations (`wfill`).

The level `0` (`lbase`) is the conversion of a circuit with its qubits at arbitrary columns, one
location at a time, filled with wait locations.

## Main definitions

* `QSpec.pctime`, `QSpec.ltime`: the schedules of the compiled and converted circuits.
* `LSpec`, `mqIdx`, `ncol`, `lphase`, `LSpec.next`, `lbase`, `ltowerQ`, `ltower`: the scheduled
  circuits with sites, one level, the level `0`, the tower.
* `lD`, `lF`: the largest number of locations one location of the converted circuit stands for
  (waits and itself), and the factor of the size per level.

## Main statements

* `QSpec.isSched_pctime`, `QSpec.gap_pctime_le`, `QSpec.isSched_ltime`,
  `QSpec.wlen_ltime_le`, `QSpec.ln_add_two_le`: validity of the schedules, idle steps, sizes.
* `isSched_ltower`, `isFull_ltower`, `resetFirst_ltower`: every level is a circuit in time steps
  without idle steps, resetting every qubit before using it.
* `LSpec.wlen_next_le`, `ltower_card_le`: the bounds used by the level reduction and the size.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

/-! ### The locations of a block -/

section Blocks

/-- **Preparations followed by locations on prepared qubits**: in a list of preparations of the
qubits `P` followed by locations whose qubits with the property `S` are in `P`, a location acting
on a qubit `x` with `S x` is the preparation of `x` or comes after a location acting on `x`. -/
theorem prep_or_earlier_of_eq_append {β : Type} [DecidableEq β] {S : β → Prop}
    {L M : List (QK β)} {P : List β} (hL : L = P.map QK.prep ++ M)
    (hM : ∀ c ∈ M, ∀ x ∈ c.supp, S x → x ∈ P) {x : β} (hx : S x) {t : ℕ}
    (ht : t < L.length) (hm : x ∈ L[t].supp) :
    L[t] = .prep x ∨ ∃ s, ∃ hs : s < t, x ∈ (L[s]'(hs.trans ht)).supp := by
  subst hL
  rcases lt_or_ge t (P.map QK.prep).length with h | h
  · left
    rw [List.getElem_append_left h] at hm ⊢
    simp only [List.getElem_map, QK.supp, QK.op, QOp.supp, Finset.mem_singleton] at hm ⊢
    rw [hm]
  · right
    rw [List.getElem_append_right h] at hm
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (hM _ (List.getElem_mem _) x hm hx)
    have hk' : k < (P.map QK.prep).length := by simpa using hk
    refine ⟨k, by omega, ?_⟩
    rw [List.getElem_append_left hk']
    simp [QK.supp, QK.op, QOp.supp]

variable {Q : Type} [DecidableEq Q] {R : ℕ}

/-- **A walk prepares its lane first**: it is the preparations of the ancillas of its lane,
followed by locations whose ancillas are those of the lane. -/
theorem exists_walkKs_eq (col : Q → ℕ) (R : ℕ) (a b : Q) :
    ∃ (P : List (LQ Q R)) (M : List (QK (LQ Q R))), walkKs col R a b = P.map QK.prep ++ M ∧
      ∀ c ∈ M, ∀ x ∈ c.supp, x.2 ≠ none → x ∈ P := by
  have htail : ∀ y ∈ walkPath R (decide (col b < col a)) (walkDist col a b + 1) b,
      y.2 ≠ none → y ∈ (walkPath R (decide (col b < col a)) (walkDist col a b + 1) b).tail := by
    rintro y hy h
    simp only [walkPath, List.mem_cons, List.tail_cons] at hy ⊢
    rcases hy with rfl | hy
    · exact absurd rfl h
    · exact hy
  unfold walkKs
  generalize walkPath R (decide (col b < col a)) (walkDist col a b + 1) b = p at htail ⊢
  refine ⟨p.tail, (p.zip p.tail).flatMap (fun x => swapKs x.1 x.2) ++
    ([.cx (a, none) (p.getLast?.getD (b, none))] ++
      (p.zip p.tail).reverse.flatMap fun x => swapKs x.1 x.2),
    by simp only [List.append_assoc], ?_⟩
  intro c hc x hx hx2
  have hsw : ∀ e ∈ p.zip p.tail, c ∈ swapKs e.1 e.2 → x ∈ p.tail := by
    rintro ⟨e₁, e₂⟩ he hce
    have h1 := (List.of_mem_zip he).1
    have h2 := (List.of_mem_zip he).2
    simp only [swapKs, List.mem_cons, List.not_mem_nil, or_false] at hce
    rcases hce with rfl | rfl | rfl <;>
      simp only [QK.supp, QK.op, QOp.supp, Finset.mem_insert, Finset.mem_singleton] at hx <;>
      rcases hx with rfl | rfl
    all_goals first | exact htail _ h1 hx2 | exact h2
  simp only [List.mem_append, List.mem_flatMap, List.mem_reverse, List.mem_singleton] at hc
  rcases hc with ⟨e, he, hce⟩ | rfl | ⟨e, he, hce⟩
  · exact hsw e he hce
  · simp only [QK.supp, QK.op, QOp.supp, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact absurd rfl hx2
    · cases h : p.getLast? with
      | none =>
        rw [h] at hx2
        exact absurd rfl hx2
      | some y =>
        rw [h] at hx2
        exact htail y (List.mem_of_getLast? h) hx2
  · exact hsw e he hce

/-- **A block acting on an ancilla is a walk**: the lifted locations act on data qubits only. -/
theorem exists_cx_of_mem_lblock {col : Q → ℕ} {a : QK Q} {c : QK (LQ Q R)}
    (hc : c ∈ lblock col R a) {x : LQ Q R} (hx : x ∈ c.supp) (hx2 : x.2 ≠ none) :
    ∃ a' b, a = .cx a' b := by
  cases a with
  | cx a' b => exact ⟨a', b, rfl⟩
  | _ =>
    obtain rfl := List.mem_singleton.1 hc
    rw [← QK.mem_qs, qs_lift] at hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact absurd rfl hx2

omit [DecidableEq Q] in
/-- **The slots written by a location of a block** are the data slots written by its
location. -/
theorem wr_of_mem_lblock {col : Q → ℕ} {a : QK Q} {c : QK (LQ Q R)} (hc : c ∈ lblock col R a)
    {x : LQ Q R} (hx : x ∈ c.wr) : x.1 ∈ a.wr ∧ x.2 = none := by
  cases a with
  | cx a b =>
    rcases walkKs_cases hc with ⟨y, -, rfl⟩ | ⟨y, y', -, -, -, rfl⟩ | ⟨y, -, rfl⟩ <;>
      simp [QK.wr] at hx
  | measZ q =>
    obtain rfl := List.mem_singleton.1 hc
    simp only [QK.lift, QK.wr, Finset.mem_singleton] at hx
    subst hx
    simp [QK.wr]
  | measX q =>
    obtain rfl := List.mem_singleton.1 hc
    simp only [QK.lift, QK.wr, Finset.mem_singleton] at hx
    subst hx
    simp [QK.wr]
  | _ =>
    obtain rfl := List.mem_singleton.1 hc
    simp [QK.lift, QK.wr] at hx

omit [DecidableEq Q] in
/-- **The block of a reset is a reset.** -/
theorem isReset_of_mem_lblock {col : Q → ℕ} {a : QK Q} (ha : a.IsReset) {c : QK (LQ Q R)}
    (hc : c ∈ lblock col R a) : c.IsReset := by
  cases a with
  | prep q =>
    obtain rfl := List.mem_singleton.1 hc
    trivial
  | inj q =>
    obtain rfl := List.mem_singleton.1 hc
    trivial
  | _ => exact ha.elim

variable [Fintype Q]

/-- **A location of a block reads the data slots its location reads**, and no other slot. -/
theorem readsOn_of_mem_lblock {col : Q → ℕ} {a : QK Q} {c : QK (LQ Q R)}
    (hc : c ∈ lblock col R a) {S : Set Q} (ha : a.ReadsOn S) :
    c.ReadsOn {x | x.1 ∈ S ∧ x.2 = none} := by
  have hres : ∀ m m' : LQ Q R → F2, (∀ x ∈ {x : LQ Q R | x.1 ∈ S ∧ x.2 = none}, m x = m' x) →
      ∀ x ∈ S, lres m x = lres m' x := fun m m' hm x hx => hm (x, none) ⟨hx, rfl⟩
  cases a with
  | cx a b =>
    rcases walkKs_cases hc with ⟨y, -, rfl⟩ | ⟨y, y', -, -, -, rfl⟩ | ⟨y, -, rfl⟩
    · exact QK.readsOn_prep _ _
    · exact QK.readsOn_cx _ _ _
    · exact QK.readsOn_cx _ _ _
  | pauli q f =>
    obtain rfl := List.mem_singleton.1 hc
    exact QK.readsOn_pauli _ fun m m' hm => pauli_eq_of_gate_eq rfl (ha _ _ (hres m m' hm))
  | phase q f =>
    obtain rfl := List.mem_singleton.1 hc
    exact QK.readsOn_phase _ fun m m' hm => phase_eq_of_gate_eq rfl (ha _ _ (hres m m' hm))
  | _ =>
    obtain rfl := List.mem_singleton.1 hc
    exact fun _ _ _ => rfl

/-- **Two blocks read no slot the other writes** if their locations do. -/
theorem readsOn_lblock_compl {col : Q → ℕ} {a b : QK Q} {c d : QK (LQ Q R)}
    (hc : c ∈ lblock col R a) (hd : d ∈ lblock col R b) (h : a.ReadsOn {x | x ∉ b.wr}) :
    c.ReadsOn {x | x ∉ d.wr} :=
  (readsOn_of_mem_lblock hc h).mono fun _ hx hxw => hx.1 (wr_of_mem_lblock hd hxw).1

end Blocks

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-! ### The schedule of the compiled circuit, in three phases -/

/-- **The phased schedule of the compiled circuit**: the location `t` of the segment of `j` at
the step `1377 τ j + 459 ph j + t`. -/
def pctime (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (ph : Fin (n + 2) → Fin 3)
    (y : Fin (A.nc + 2)) : ℕ :=
  1377 * τ (A.locEq.symm y).1 + 459 * (ph (A.locEq.symm y).1).val + (A.locEq.symm y).2.val

/-- The step of the location `t` of the segment of `j`. -/
theorem pctime_locEq (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (ph : Fin (n + 2) → Fin 3)
    (j : Fin (n + 2)) (t : Fin (A.kind j).len) :
    A.pctime τ ph (A.locEq ⟨j, t⟩) = 1377 * τ j + 459 * (ph j).val + t.val := by
  unfold pctime
  rw [Equiv.symm_apply_apply]

/-- **The phased schedule is valid** for every choice of the phases. -/
theorem isSched_pctime {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ)
    (ph : Fin (n + 2) → Fin 3) : A.compile.IsSched (A.pctime τ ph) := by
  intro y₁ y₂ hlt hle
  obtain ⟨⟨j₁, t₁⟩, rfl⟩ := A.locEq.surjective y₁
  obtain ⟨⟨j₂, t₂⟩, rfl⟩ := A.locEq.surjective y₂
  obtain ⟨hj, ht⟩ := A.locEq_lt hlt
  rw [pctime_locEq, pctime_locEq] at hle
  have hj' : j₁ < j₂ := lt_of_le_of_ne hj fun e => by
    subst e
    have := ht rfl
    simp only at this
    omega
  have hτ : τ j₂ ≤ τ j₁ := by
    have := t₁.isLt
    have := QK.len_le (A.kind j₁)
    have := (ph j₁).isLt
    omega
  obtain ⟨hd, h₁, h₂⟩ := h j₁ j₂ hj' hτ
  simp only [QSpec.blk, compile_kind]
  refine ⟨disjoint_left.2 fun x hx₁ hx₂ => disjoint_left.1 hd (segOp_supp _ _ x hx₁)
    (segOp_supp _ _ x hx₂), segOp_readsOn_compl hd h₁ _ _,
    segOp_readsOn_compl hd.symm h₂ _ _⟩

/-- **A qubit of the phased compiled circuit is idle at most `2754` steps** between two of its
locations, if the circuit is a valid schedule without idle steps. -/
theorem gap_pctime_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ)
    (hF : A.IsFull τ) (ph : Fin (n + 2) → Fin 3) (y : Fin (A.nc + 2)) {x : Q × MQ}
    (hx : x ∈ A.compile.blk y) : A.compile.gap (A.pctime τ ph) y x ≤ 2754 := by
  obtain ⟨⟨j, t⟩, rfl⟩ := A.locEq.surjective y
  obtain ⟨q, μ⟩ := x
  unfold gap
  split_ifs with hres
  · omega
  rcases hp : A.compile.prev (A.locEq ⟨j, t⟩) (q, μ) with _ | y'
  · simp
  obtain ⟨⟨j', t'⟩, rfl⟩ := A.locEq.surjective y'
  simp only [Option.elim, pctime_locEq]
  obtain ⟨⟨hlt, hx'⟩, hmax⟩ := A.compile.prev_eq_some_iff_forall_not.1 hp
  obtain ⟨hjj, -⟩ := A.locEq_lt hlt
  have htl : t.val < 459 := t.isLt.trans_le (QK.len_le _)
  have hph := (ph j).isLt
  have hph' := (ph j').isLt
  rcases lt_or_eq_of_le hjj with hj | rfl
  swap
  · simp only at htl ⊢
    omega
  simp only [QSpec.blk, compile_kind] at hx hx' hres
  have hbet : ∀ k (s : Fin (A.kind k).len), j' < k → A.locEq ⟨k, s⟩ < A.locEq ⟨j, t⟩ →
      (q, μ) ∉ (segOp (A.kind k) s).supp := fun k s hk hks hm =>
    hmax _ (A.locEq_lt_of_lt t' s hk) ⟨hks, by simpa [QSpec.blk, compile_kind] using hm⟩
  have hearly : ∀ s < t.val, (q, μ) ∉ (segOp (A.kind j) s).supp := fun s hs =>
    hbet j ⟨s, hs.trans t.isLt⟩ hj (A.locEq_lt_same (t' := ⟨s, hs.trans t.isLt⟩) hs)
  obtain ⟨i, rfl⟩ : ∃ i, μ = dq i := by
    rcases eq_dq_or_eq_jV μ with h | ⟨κ, p, rfl⟩
    · exact h
    rcases segOp_ws_prep_or_earlier t.isLt hx with h | ⟨s, hs, hm⟩
    · exact absurd (by rw [h]; trivial) hres
    · exact absurd hm (hearly s hs)
  have hq : q ∈ A.blk j := segOp_supp _ _ _ hx
  have hprev : A.prev j q = some j' := by
    refine A.prev_eq_some_iff_forall_not.2 ⟨⟨hj, segOp_supp _ _ _ hx'⟩, fun k hk ⟨hkj, hqk⟩ => ?_⟩
    obtain ⟨s, hs, hm⟩ := segOp_touch_data hqk i
    exact hbet k ⟨s, hs⟩ hk (A.locEq_lt_of_lt _ _ hkj) hm
  have hnr : ¬ (A.kind j).IsReset := by
    intro hr
    obtain ⟨t₀, -, hk₀, hs₀⟩ := segOp_first_reset (QK.eq_reset_of_mem_supp hr hq) (dq i)
    have hm₀ : (q, dq i) ∈ (segOp (A.kind j) t₀).supp := by
      rcases hk₀ with h | h <;> rw [h] <;> simp [QK.supp, QK.op, QOp.supp]
    rcases lt_trichotomy t.val t₀ with h | h | h
    · exact hs₀ _ h hx
    · subst h
      rcases hk₀ with h | h <;> rw [h] at hres <;> exact hres trivial
    · exact hearly _ h hm₀
  have hτ : τ j' < τ j := lt_of_not_ge fun hle =>
    disjoint_left.1 (hS j' j hj hle).1 (segOp_supp _ _ _ hx') hq
  have := hF j q hq hnr j' hprev
  omega

/-! ### The schedule of the converted circuit -/

/-- **The schedule of the converted circuit**: the preparation `t` of the prefix at the step
`t`; the location `t` of the block of `j` at the step `P + (7 R + 1) τ j + t`, `P` the length of
the prefix. Every block has at most `7 R + 1` locations. -/
noncomputable def ltime (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (τ : Fin (n + 2) → ℕ)
    (y : Fin (A.ln col R + 2)) : ℕ :=
  if h : ((A.lEq col R).symm y).1 = 0 then ((A.lEq col R).symm y).2.val
  else (lanePrefix Q R).length + (7 * R + 1) * τ (((A.lEq col R).symm y).1.pred h) +
    ((A.lEq col R).symm y).2.val

/-- The preparation `t` of the prefix runs at the step `t`. -/
theorem ltime_lEq_zero (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (τ : Fin (n + 2) → ℕ)
    (t : Fin (A.lblockI col R 0).length) : A.ltime col R τ (A.lEq col R ⟨0, t⟩) = t.val := by
  unfold ltime
  rw [Equiv.symm_apply_apply, dite_eq_left rfl]

/-- The location `t` of the block of `j` runs at the step `P + (7 R + 1) τ j + t`. -/
theorem ltime_lEq_succ (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (τ : Fin (n + 2) → ℕ)
    (j : Fin (n + 2)) (t : Fin (A.lblockI col R j.succ).length) :
    A.ltime col R τ (A.lEq col R ⟨j.succ, t⟩) =
      (lanePrefix Q R).length + (7 * R + 1) * τ j + t.val := by
  unfold ltime
  rw [Equiv.symm_apply_apply, dite_eq_right (Fin.succ_ne_zero j), Fin.pred_succ]

/-- **The schedule of the converted circuit is valid** if that of `A` is: blocks run at the same
time come from locations of `A` on disjoint qubits, and act on these qubits and their lanes. -/
theorem isSched_ltime {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ)
    (col : Q → ℕ) (R : ℕ) : (A.lconv col R).IsSched (A.ltime col R τ) := by
  intro y₁ y₂ hlt hle
  obtain ⟨⟨i₁, t₁⟩, rfl⟩ := (A.lEq col R).surjective y₁
  obtain ⟨⟨i₂, t₂⟩, rfl⟩ := (A.lEq col R).surjective y₂
  have hi := (A.lEq_lt_iff col R).1 hlt
  simp only at hi
  cases i₂ using Fin.cases with
  | zero =>
    rcases hi with hi | ⟨rfl, ht⟩
    · exact absurd hi (Fin.not_lt_zero _)
    · rw [ltime_lEq_zero, ltime_lEq_zero] at hle
      omega
  | succ j₂ =>
    cases i₁ using Fin.cases with
    | zero =>
      rw [ltime_lEq_zero, ltime_lEq_succ] at hle
      have : t₁.val < (lanePrefix Q R).length := t₁.isLt
      omega
    | succ j₁ =>
      rw [ltime_lEq_succ, ltime_lEq_succ] at hle
      have hb₁ : t₁.val < 7 * R + 1 := t₁.isLt.trans_le (length_lblock_le col R (A.kind j₁))
      rcases hi with hi | ⟨he, ht⟩
      · have hj : j₁ < j₂ := Fin.succ_lt_succ_iff.1 hi
        have hτ : τ j₂ ≤ τ j₁ := by
          by_contra hc
          have := Nat.mul_le_mul_left (7 * R + 1) (Nat.succ_le_of_lt (lt_of_not_ge hc))
          rw [Nat.mul_succ] at this
          omega
        obtain ⟨hd, hr₁, hr₂⟩ := h j₁ j₂ hj hτ
        have hm₁ := A.lconv_kind_mem_succ col R j₁ t₁
        have hm₂ := A.lconv_kind_mem_succ col R j₂ t₂
        exact ⟨disjoint_left.2 fun x hx₁ hx₂ => disjoint_left.1 hd
          (fst_mem_supp_of_mem_lblock hm₁ hx₁) (fst_mem_supp_of_mem_lblock hm₂ hx₂),
          readsOn_lblock_compl hm₁ hm₂ hr₁, readsOn_lblock_compl hm₂ hm₁ hr₂⟩
      · obtain rfl := Fin.succ_injective _ he
        omega

/-- **A qubit of the converted circuit is idle at most `(7 R + 1) (G + 2)` steps** before a
location acting on it, if no qubit of `A` is idle more than `G` steps: an ancilla is prepared in
the block before its use, and the previous location on a data qubit `(q, none)` is in the same
block or in the block of the previous location on `q`. -/
theorem gap_ltime_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ) {G : ℕ}
    (hG : ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G) (col : Q → ℕ) (R : ℕ)
    (y : Fin (A.ln col R + 2)) {x : LQ Q R} (hx : x ∈ (A.lconv col R).blk y) :
    (A.lconv col R).gap (A.ltime col R τ) y x ≤ (7 * R + 1) * (G + 2) := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (A.lEq col R).surjective y
  unfold gap
  split_ifs with hres
  · exact Nat.zero_le _
  rcases hp : (A.lconv col R).prev (A.lEq col R ⟨i, t⟩) x with _ | y'
  · exact Nat.zero_le _
  obtain ⟨⟨i', t'⟩, rfl⟩ := (A.lEq col R).surjective y'
  simp only [Option.elim]
  obtain ⟨hlt, hx', hmax⟩ := (A.lconv col R).prev_eq_some_iff.1 hp
  have hK : 7 * R + 1 ≤ (7 * R + 1) * (G + 2) := Nat.le_mul_of_pos_right _ (by omega)
  cases i using Fin.cases with
  | zero =>
    obtain ⟨q, l, he⟩ := A.lconv_kind_zero col R t
    exact absurd (by rw [he]; trivial) hres
  | succ j =>
    have htK : t.val < 7 * R + 1 := t.isLt.trans_le (length_lblock_le col R (A.kind j))
    rcases (A.lEq_lt_iff col R).1 hlt with hi | ⟨he, ht⟩
    swap
    · simp only at he ht
      subst he
      rw [ltime_lEq_succ, ltime_lEq_succ]
      omega
    simp only at hi
    have hm := A.lconv_kind_mem_succ col R j t
    obtain ⟨q, o⟩ := x
    cases o with
    | some l =>
      exfalso
      obtain ⟨a', b, hab⟩ := exists_cx_of_mem_lblock hm hx (by simp)
      obtain ⟨P, M, hPM, hM⟩ := exists_walkKs_eq col R a' b
      have hL : A.lblockI col R j.succ = P.map QK.prep ++ M := by
        change lblock col R (A.kind j) = _
        rw [hab]
        exact hPM
      have hx0 : (q, some l) ∈ (A.lblockI col R j.succ)[t.val].supp := by
        rw [← lconv_kind]
        exact hx
      rcases prep_or_earlier_of_eq_append (S := fun x => x.2 ≠ none) hL hM (by simp) t.isLt hx0
        with h | ⟨s, hs, hms⟩
      · exact hres (by rw [lconv_kind, h]; trivial)
      · have h1 : A.lEq col R ⟨j.succ, ⟨s, hs.trans t.isLt⟩⟩ < A.lEq col R ⟨j.succ, t⟩ :=
          (A.lEq_lt_iff col R).2 (Or.inr ⟨rfl, hs⟩)
        have h2 := hmax _ h1 (by
          change _ ∈ ((A.lconv col R).kind _).supp
          rw [lconv_kind]
          exact hms)
        have h3 : A.lEq col R ⟨i', t'⟩ < A.lEq col R ⟨j.succ, ⟨s, hs.trans t.isLt⟩⟩ :=
          (A.lEq_lt_iff col R).2 (Or.inl hi)
        exact absurd h2 (not_le.2 h3)
    | none =>
      cases i' using Fin.cases with
      | zero =>
        obtain ⟨q', l', he⟩ := A.lconv_kind_zero col R t'
        change (q, none) ∈ ((A.lconv col R).kind _).supp at hx'
        rw [he] at hx'
        simp [QK.supp, QK.op, QOp.supp] at hx'
      | succ j' =>
        have hj : j' < j := Fin.succ_lt_succ_iff.1 hi
        have hqj : q ∈ A.blk j := A.fst_mem_blk_of_lpar col R (A.lpar_lEq_succ col R j t) hx
        have hqj' : q ∈ A.blk j' :=
          A.fst_mem_blk_of_lpar col R (A.lpar_lEq_succ col R j' t') hx'
        have hprev : A.prev j q = some j' := by
          refine A.prev_eq_some_iff.2 ⟨hj, hqj', fun k hk hqk => ?_⟩
          obtain ⟨y'', hy'', hq''⟩ := A.exists_lpar_mem_blk col R hqk
          obtain ⟨⟨i'', t''⟩, rfl⟩ := (A.lEq col R).surjective y''
          obtain rfl := (A.lpar_lEq_eq_some_iff col R).1 hy''
          have h1 := hmax _ ((A.lEq_lt_iff col R).2 (Or.inl (Fin.succ_lt_succ_iff.2 hk))) hq''
          rcases h1.lt_or_eq with h1 | h1
          · rcases (A.lEq_lt_iff col R).1 h1 with h1 | ⟨h1, -⟩
            · exact (Fin.succ_lt_succ_iff.1 h1).le
            · exact (Fin.succ_injective _ h1).le
          · exact (Fin.succ_injective _ (congrArg Sigma.fst ((A.lEq col R).injective h1))).le
        have hnr : ¬ (A.kind j).IsReset := fun hr => hres (isReset_of_mem_lblock hr hm)
        have hg := hG j q hqj
        simp only [QSpec.gap, hnr, ite_false, hprev, Option.elim] at hg
        have hτ : τ j' < τ j := lt_of_not_ge fun hle =>
          disjoint_left.1 (hS j' j hj hle).1 hqj' hqj
        obtain ⟨d, hd⟩ : ∃ d, τ j = τ j' + 1 + d := ⟨τ j - (τ j' + 1), by omega⟩
        have h1 : (7 * R + 1) * τ j = (7 * R + 1) * τ j' + (7 * R + 1) * (1 + d) := by
          rw [hd]
          ring
        have h2 : (7 * R + 1) * (1 + d) ≤ (7 * R + 1) * (G + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h3 : (7 * R + 1) * (G + 2) = (7 * R + 1) * (G + 1) + (7 * R + 1) := by ring
        rw [ltime_lEq_succ, ltime_lEq_succ]
        omega

/-- **The waits before a location of the converted circuit**: if no qubit of `A` is idle more
than `G` steps, a location of the converted circuit has at most `2 (7 R + 1) (G + 2)` waits. -/
theorem wlen_ltime_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ) {G : ℕ}
    (hG : ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G) (col : Q → ℕ) (R : ℕ)
    (y : Fin (A.ln col R + 2)) :
    (A.lconv col R).wlen (A.ltime col R τ) y ≤ 2 * (7 * R + 1) * (G + 2) + 1 := by
  unfold wlen wcells
  rw [List.length_flatMap]
  have hs := List.sum_le_length_nsmul
    (((A.lconv col R).kind y).qs.map fun q =>
      ((List.range ((A.lconv col R).gap (A.ltime col R τ) y q)).map fun s =>
        (q, A.ltime col R τ y - (A.lconv col R).gap (A.ltime col R τ) y q + s)).length)
    ((7 * R + 1) * (G + 2))
    (fun g hg => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
      rw [List.length_map, List.length_range]
      exact gap_ltime_le hS hG col R y (QK.mem_supp_of_mem_qs hq))
  have hl := Nat.mul_le_mul_right ((7 * R + 1) * (G + 2))
    (QK.length_qs_le ((A.lconv col R).kind y))
  rw [List.length_map, smul_eq_mul] at hs
  rw [mul_assoc]
  omega

omit [DecidableEq Q] in
/-- **The prefix has `2 R` preparations per qubit**, one for each lane qubit. -/
theorem length_lanePrefix (R : ℕ) : (lanePrefix Q R).length = 2 * R * Fintype.card Q := by
  simp only [lanePrefix, List.length_map, Finset.length_toList, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- **The size of the converted circuit.** -/
theorem ln_add_two_le (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) :
    A.ln col R + 2 ≤ 2 * R * Fintype.card Q + (7 * R + 1) * (n + 2) := by
  have h2 := A.two_le_ltot col R
  have hs : A.ltot col R =
      (lanePrefix Q R).length + ∑ j : Fin (n + 2), (lblock col R (A.kind j)).length := by
    unfold ltot
    rw [Fin.sum_univ_succ]
    rfl
  have hb : ∑ j : Fin (n + 2), (lblock col R (A.kind j)).length ≤ (7 * R + 1) * (n + 2) := by
    have := Finset.sum_le_card_nsmul univ _ (7 * R + 1) fun j _ => length_lblock_le col R (A.kind j)
    simpa [mul_comm] using this
  rw [length_lanePrefix] at hs
  unfold ln
  omega

end QSpec

/-! ### The levels -/

/-- **A scheduled circuit on two lines**: a scheduled circuit with a site for every qubit. -/
structure LSpec (Q : Type) [Fintype Q] [DecidableEq Q] (Out : Type) extends TSpec Q Out where
  /-- The column and the line (`true` the top line) of each qubit. -/
  site : Q → ℕ × Bool

/-- The index of a qubit of a block: `0, …, 48`. -/
def mqIdx : MQ → ℕ
  | .inl p => 7 * p.1.val + p.2.val
  | .inr p => 21 + 14 * p.1.val + 7 * p.2.1.val + p.2.2.val

/-- **The columns of the compiled qubits**: the block of a qubit at the site `s` occupies the
columns `49 sIdx s, …, 49 sIdx s + 48` of the bottom line. -/
def ncol {Q : Type} (site : Q → ℕ × Bool) (x : Q × MQ) : ℕ :=
  49 * sIdx (site x.1) + mqIdx x.2

/-- **The phase of a location**: its smallest site in the numbering `sIdx`, modulo `3`. -/
def lphase {Q : Type} (site : Q → ℕ × Bool) (a : QK Q) : Fin 3 :=
  ⟨((a.qs.map fun q => sIdx (site q)).min?.getD 0) % 3, Nat.mod_lt _ (by norm_num)⟩

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}

/-- The steps of the phased compiled circuit of a level. -/
def LSpec.ptime (T : LSpec Q Out) : Fin (T.spec.nc + 2) → ℕ :=
  T.spec.pctime T.time fun j => lphase T.site (T.spec.kind j)

/-- **One level of the tower on two lines**: the Steane compilation in phased windows, converted
to two lines with lanes of `147` ancillas, filled with wait locations. -/
noncomputable def LSpec.next (T : LSpec Q Out) : LSpec (LQ (Q × MQ) 147) Out where
  n := (T.spec.compile.lconv (ncol T.site) 147).wn (T.spec.compile.ltime (ncol T.site) 147 T.ptime)
  spec := (T.spec.compile.lconv (ncol T.site) 147).wfill
    (T.spec.compile.ltime (ncol T.site) 147 T.ptime)
  time := (T.spec.compile.lconv (ncol T.site) 147).wtime
    (T.spec.compile.ltime (ncol T.site) 147 T.ptime)
  site := lsite (ncol T.site)

/-- **The level `0`**: the conversion of `A`, its qubits at the columns `col`, with lanes of `R`
ancillas, one location at a time, filled with wait locations. -/
noncomputable def lbase {n : ℕ} (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) :
    LSpec (LQ Q R) Out where
  n := (A.lconv col R).wn (A.ltime col R fun j => j.val)
  spec := (A.lconv col R).wfill (A.ltime col R fun j => j.val)
  time := (A.lconv col R).wtime (A.ltime col R fun j => j.val)
  site := lsite col

/-- The qubits of the level `k` of the tower on two lines. -/
def ltowerQ (Q : Type) : ℕ → Type
  | 0 => Q
  | k + 1 => LQ (ltowerQ Q k × MQ) 147

instance ltowerQ.instFintype (Q : Type) [Fintype Q] : ∀ k, Fintype (ltowerQ Q k)
  | 0 => inferInstanceAs (Fintype Q)
  | k + 1 =>
    letI := ltowerQ.instFintype Q k
    inferInstanceAs (Fintype (LQ (ltowerQ Q k × MQ) 147))

instance ltowerQ.instDecidableEq (Q : Type) [DecidableEq Q] : ∀ k, DecidableEq (ltowerQ Q k)
  | 0 => inferInstanceAs (DecidableEq Q)
  | k + 1 =>
    letI := ltowerQ.instDecidableEq Q k
    inferInstanceAs (DecidableEq (LQ (ltowerQ Q k × MQ) 147))

instance ltowerQ.instNonempty (Q : Type) [Nonempty Q] : ∀ k, Nonempty (ltowerQ Q k)
  | 0 => inferInstanceAs (Nonempty Q)
  | k + 1 =>
    letI := ltowerQ.instNonempty Q k
    inferInstanceAs (Nonempty (LQ (ltowerQ Q k × MQ) 147))

/-- **The tower on two lines**: the scheduled circuit with sites after `k` levels. -/
noncomputable def ltower (T : LSpec Q Out) : ∀ k, LSpec (ltowerQ Q k) Out
  | 0 => T
  | k + 1 => (ltower T k).next

theorem LSpec.isSched_next {T : LSpec Q Out} (h : T.spec.IsSched T.time) :
    T.next.spec.IsSched T.next.time := by
  dsimp only [LSpec.next]
  exact QSpec.isSched_wfill (QSpec.isSched_ltime (τ := T.ptime)
    (QSpec.isSched_pctime h fun j => lphase T.site (T.spec.kind j)) (ncol T.site) 147)

theorem LSpec.isFull_next {T : LSpec Q Out} (h : T.spec.IsSched T.time) :
    T.next.spec.IsFull T.next.time := by
  dsimp only [LSpec.next]
  exact QSpec.isFull_wfill (QSpec.isSched_ltime (τ := T.ptime)
    (QSpec.isSched_pctime h fun j => lphase T.site (T.spec.kind j)) (ncol T.site) 147)

theorem LSpec.resetFirst_next {T : LSpec Q Out} (h : T.spec.ResetFirst) :
    T.next.spec.ResetFirst :=
  QSpec.resetFirst_wfill (QSpec.resetFirst_lconv h.compile (ncol T.site) 147)
    (T.spec.compile.ltime (ncol T.site) 147 T.ptime)

/-- **Every level of the tower on two lines is a valid schedule.** -/
theorem isSched_ltower {T : LSpec Q Out} (h : T.spec.IsSched T.time) :
    ∀ k, (ltower T k).spec.IsSched (ltower T k).time
  | 0 => h
  | k + 1 => LSpec.isSched_next (isSched_ltower h k)

/-- **No qubit of a level above the level `0` is idle.** -/
theorem isFull_ltower {T : LSpec Q Out} (h : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) : ∀ k, (ltower T k).spec.IsFull (ltower T k).time
  | 0 => hF
  | k + 1 => LSpec.isFull_next (isSched_ltower h k)

/-- **Every level resets every qubit before using it**, if the level `0` does. -/
theorem resetFirst_ltower {T : LSpec Q Out} (h : T.spec.ResetFirst) :
    ∀ k, (ltower T k).spec.ResetFirst
  | 0 => h
  | k + 1 => LSpec.resetFirst_next (resetFirst_ltower h k)

/-- **The number of locations a location of the converted circuit of a level stands for**:
`2 (7 · 147 + 1) (2754 + 2) + 1`, its waits and itself. -/
def lD : ℕ := 2 * 1030 * 2756 + 1

/-- **The factor of the size per level**: the number of locations and the number of qubits are
together multiplied by at most `lF`. -/
def lF : ℕ := 472770 * lD + 14455

/-- **The waits of one level**: a location of the converted circuit of a level stands for at
most `lD` locations of the filled circuit. -/
theorem LSpec.wlen_next_le {T : LSpec Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) (y : Fin (T.spec.compile.ln (ncol T.site) 147 + 2)) :
    (T.spec.compile.lconv (ncol T.site) 147).wlen
      (T.spec.compile.ltime (ncol T.site) 147 T.ptime) y ≤ lD :=
  QSpec.wlen_ltime_le (τ := T.ptime)
    (QSpec.isSched_pctime hS fun j => lphase T.site (T.spec.kind j))
    (fun y _ hx => QSpec.gap_pctime_le hS hF (fun j => lphase T.site (T.spec.kind j)) y hx)
    (ncol T.site) 147 y

/-- **One level multiplies the number of locations plus the number of qubits by at most
`lF`.** -/
theorem LSpec.next_card_le {T : LSpec Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) :
    T.next.n + 2 + Fintype.card (LQ (Q × MQ) 147) ≤ lF * (T.n + 2 + Fintype.card Q) := by
  change (T.spec.compile.lconv (ncol T.site) 147).wn
    (T.spec.compile.ltime (ncol T.site) 147 T.ptime) + 2 + _ ≤ _
  rw [QSpec.wn_add_two]
  have h1 := Finset.sum_le_card_nsmul Finset.univ _ lD fun y _ => LSpec.wlen_next_le hS hF y
  have h2 := T.spec.compile.ln_add_two_le (ncol T.site) 147
  have h3 := T.spec.nc_add_two_le
  have hc : Fintype.card (LQ (Q × MQ) 147) = 14455 * Fintype.card Q := by
    simp only [LQ, Lane, Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_sum, MQ]
    ring
  have hc' : Fintype.card (Q × MQ) = 49 * Fintype.card Q := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, MQ]
    ring
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [hc', ← mul_assoc] at h2
  rw [hc]
  unfold lF lD at *
  nlinarith

/-- **The size of the level `l` of the tower on two lines.** -/
theorem ltower_card_le {T : LSpec Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) :
    ∀ l, (ltower T l).n + 2 + Fintype.card (ltowerQ Q l) ≤ lF ^ l * (T.n + 2 + Fintype.card Q)
  | 0 => le_of_eq (by rw [pow_zero, one_mul]; rfl)
  | l + 1 => by
    have h := LSpec.next_card_le (isSched_ltower hS l) (isFull_ltower hS hF l)
    have ih := ltower_card_le hS hF l
    calc (ltower T (l + 1)).n + 2 + Fintype.card (ltowerQ Q (l + 1))
        ≤ lF * ((ltower T l).n + 2 + Fintype.card (ltowerQ Q l)) := h
      _ ≤ lF * (lF ^ l * (T.n + 2 + Fintype.card Q)) := Nat.mul_le_mul_left _ ih
      _ = lF ^ (l + 1) * (T.n + 2 + Fintype.card Q) := by ring

end MemTower

end HilbertMB

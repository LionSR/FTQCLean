/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Routed.Route

/-!
# The schedule of a routed circuit

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): the routed gates of one step take a bounded number of steps, and the
qubits wait until the slowest is done. With Definition 10.1 (circuits in time steps, no idle
qubit).

The routed circuit `QSpec.rconv` (`FTQCLean.FT.NearestNeighbor.Routed.Route`) runs the prefix one
preparation at a time, then the block of the location `j` from the step `P + (7 K + 1) τ j` on, `P`
the length of the prefix.

## Main definitions

* `QSpec.rtime`: the schedule of the routed circuit.

## Main statements

* `QSpec.isSched_rtime`, `QSpec.wlen_rtime_le`, `QSpec.wn_rconv_add_two_le`: the schedule is valid,
  a location has at most `2 (7 K + 1) (G + 2)` waits, and the size of the filled routed circuit.
* `adj_of_mem_routeKs`: the `CNOT`s of a routed gate act on neighbours if its path is a walk that
  ends next to the control.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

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

variable {Q : Type} [DecidableEq Q] {R K : ℕ}

/-- **A routed gate prepares its path first**: it is the preparations of the ancillas of its path,
followed by locations whose ancillas are those of the path. -/
theorem exists_routeKs_eq (rt : Routes Q R K) (a b : Q) :
    ∃ (P : List (LQ Q R)) (M : List (QK (LQ Q R))), routeKs rt a b = P.map QK.prep ++ M ∧
      ∀ c ∈ M, ∀ x ∈ c.supp, x.2 ≠ none → x ∈ P := by
  have htail : ∀ y ∈ routePath rt a b, y.2 ≠ none → y ∈ (routePath rt a b).tail := by
    rintro y hy h
    simp only [routePath, List.mem_cons, List.tail_cons] at hy ⊢
    rcases hy with rfl | hy
    · exact absurd rfl h
    · exact hy
  unfold routeKs
  generalize routePath rt a b = p at htail ⊢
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

/-- **A block acting on an ancilla is a routed gate**: the lifted locations act on data qubits
only. -/
theorem exists_cx_of_mem_rblock {rt : Routes Q R K} {a : QK Q} {c : QK (LQ Q R)}
    (hc : c ∈ rblock rt a) {x : LQ Q R} (hx : x ∈ c.supp) (hx2 : x.2 ≠ none) :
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
theorem wr_of_mem_rblock {rt : Routes Q R K} {a : QK Q} {c : QK (LQ Q R)} (hc : c ∈ rblock rt a)
    {x : LQ Q R} (hx : x ∈ c.wr) : x.1 ∈ a.wr ∧ x.2 = none := by
  cases a with
  | cx a b =>
    rcases routeKs_cases hc with ⟨y, -, rfl⟩ | ⟨y, y', -, -, -, rfl⟩ | ⟨y, -, rfl⟩ <;>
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
theorem isReset_of_mem_rblock {rt : Routes Q R K} {a : QK Q} (ha : a.IsReset) {c : QK (LQ Q R)}
    (hc : c ∈ rblock rt a) : c.IsReset := by
  cases a with
  | prep q =>
    obtain rfl := List.mem_singleton.1 hc
    trivial
  | inj q =>
    obtain rfl := List.mem_singleton.1 hc
    trivial
  | _ => exact ha.elim

/-- **The ancillas of a routed gate** are those of its path. -/
theorem mem_routePath_of_mem_routeKs {rt : Routes Q R K} {a b : Q} {c : QK (LQ Q R)}
    (hc : c ∈ routeKs rt a b) {z : LQ Q R} (hz : z ∈ c.supp) (hz2 : z.2 ≠ none) :
    z ∈ routePath rt a b := by
  unfold routeKs at hc
  generalize routePath rt a b = p at hc ⊢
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

omit [DecidableEq Q] in
/-- **The `CNOT`s of a routed gate act on neighbours** if consecutive qubits of its path are
neighbours and the last one is a neighbour of `a`. -/
theorem adj_of_mem_routeKs {S : Type*} {Adj : S → S → Prop} (hsymm : ∀ u v, Adj u v → Adj v u)
    (site : LQ Q R → S) {rt : Routes Q R K} {a b : Q}
    (hz : ∀ e ∈ (routePath rt a b).zip (routePath rt a b).tail, Adj (site e.1) (site e.2))
    (hl : Adj (site (a, none)) (site ((routePath rt a b).getLast?.getD (b, none))))
    {x x' : LQ Q R} (hx : .cx x x' ∈ routeKs rt a b) : Adj (site x) (site x') := by
  unfold routeKs at hx
  generalize routePath rt a b = p at hx hz hl
  have hsw : ∀ e ∈ p.zip p.tail, QK.cx x x' ∈ swapKs e.1 e.2 → Adj (site x) (site x') := by
    rintro ⟨e₁, e₂⟩ he hxe
    have := hz _ he
    simp only [swapKs, List.mem_cons, QK.cx.injEq, List.not_mem_nil, or_false] at hxe
    rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · exact hsymm _ _ this
    · exact this
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_reverse,
    List.mem_singleton] at hx
  rcases hx with ((⟨y, -, hy⟩ | ⟨e, he, hxe⟩) | hc) | ⟨e, he, hxe⟩
  · cases hy
  · exact hsw e he hxe
  · rw [QK.cx.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact hl
  · exact hsw e he hxe

variable [Fintype Q]

/-- **A location of a block reads the data slots its location reads**, and no other slot. -/
theorem readsOn_of_mem_rblock {rt : Routes Q R K} {a : QK Q} {c : QK (LQ Q R)}
    (hc : c ∈ rblock rt a) {S : Set Q} (ha : a.ReadsOn S) :
    c.ReadsOn {x | x.1 ∈ S ∧ x.2 = none} := by
  have hres : ∀ m m' : LQ Q R → F2, (∀ x ∈ {x : LQ Q R | x.1 ∈ S ∧ x.2 = none}, m x = m' x) →
      ∀ x ∈ S, lres m x = lres m' x := fun m m' hm x hx => hm (x, none) ⟨hx, rfl⟩
  cases a with
  | cx a b =>
    rcases routeKs_cases hc with ⟨y, -, rfl⟩ | ⟨y, y', -, -, -, rfl⟩ | ⟨y, -, rfl⟩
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
theorem readsOn_rblock_compl {rt : Routes Q R K} {a b : QK Q} {c d : QK (LQ Q R)}
    (hc : c ∈ rblock rt a) (hd : d ∈ rblock rt b) (h : a.ReadsOn {x | x ∉ b.wr}) :
    c.ReadsOn {x | x ∉ d.wr} :=
  (readsOn_of_mem_rblock hc h).mono fun _ hx hxw => hx.1 (wr_of_mem_rblock hd hxw).1

end Blocks

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} {R K : ℕ}

/-! ### The schedule of the routed circuit -/

/-- **The schedule of the routed circuit**: the preparation `t` of the prefix at the step
`t`; the location `t` of the block of `j` at the step `P + (7 K + 1) τ j + t`, `P` the length of
the prefix. Every block has at most `7 K + 1` locations. -/
noncomputable def rtime (A : QSpec Q n Out) (rt : Routes Q R K) (τ : Fin (n + 2) → ℕ)
    (y : Fin (A.rn rt + 2)) : ℕ :=
  if h : ((A.rEq rt).symm y).1 = 0 then ((A.rEq rt).symm y).2.val
  else (lanePrefix Q R).length + (7 * K + 1) * τ (((A.rEq rt).symm y).1.pred h) +
    ((A.rEq rt).symm y).2.val

/-- The preparation `t` of the prefix runs at the step `t`. -/
theorem rtime_rEq_zero (A : QSpec Q n Out) (rt : Routes Q R K) (τ : Fin (n + 2) → ℕ)
    (t : Fin (A.rblockI rt 0).length) : A.rtime rt τ (A.rEq rt ⟨0, t⟩) = t.val := by
  unfold rtime
  rw [Equiv.symm_apply_apply, dite_eq_left rfl]

/-- The location `t` of the block of `j` runs at the step `P + (7 K + 1) τ j + t`. -/
theorem rtime_rEq_succ (A : QSpec Q n Out) (rt : Routes Q R K) (τ : Fin (n + 2) → ℕ)
    (j : Fin (n + 2)) (t : Fin (A.rblockI rt j.succ).length) :
    A.rtime rt τ (A.rEq rt ⟨j.succ, t⟩) =
      (lanePrefix Q R).length + (7 * K + 1) * τ j + t.val := by
  unfold rtime
  rw [Equiv.symm_apply_apply, dite_eq_right (Fin.succ_ne_zero j), Fin.pred_succ]

/-- **The schedule of the routed circuit is valid** if that of `A` is: blocks run at the same
time come from locations of `A` on disjoint qubits, and act on these qubits and their ancillas. -/
theorem isSched_rtime {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ)
    (rt : Routes Q R K) : (A.rconv rt).IsSched (A.rtime rt τ) := by
  intro y₁ y₂ hlt hle
  obtain ⟨⟨i₁, t₁⟩, rfl⟩ := (A.rEq rt).surjective y₁
  obtain ⟨⟨i₂, t₂⟩, rfl⟩ := (A.rEq rt).surjective y₂
  have hi := (A.rEq_lt_iff rt).1 hlt
  simp only at hi
  cases i₂ using Fin.cases with
  | zero =>
    rcases hi with hi | ⟨rfl, ht⟩
    · exact absurd hi (Fin.not_lt_zero _)
    · rw [rtime_rEq_zero, rtime_rEq_zero] at hle
      omega
  | succ j₂ =>
    cases i₁ using Fin.cases with
    | zero =>
      rw [rtime_rEq_zero, rtime_rEq_succ] at hle
      have : t₁.val < (lanePrefix Q R).length := t₁.isLt
      omega
    | succ j₁ =>
      rw [rtime_rEq_succ, rtime_rEq_succ] at hle
      have hb₁ : t₁.val < 7 * K + 1 := t₁.isLt.trans_le (length_rblock_le rt (A.kind j₁))
      rcases hi with hi | ⟨he, ht⟩
      · have hj : j₁ < j₂ := Fin.succ_lt_succ_iff.1 hi
        have hτ : τ j₂ ≤ τ j₁ := by
          by_contra hc
          have := Nat.mul_le_mul_left (7 * K + 1) (Nat.succ_le_of_lt (lt_of_not_ge hc))
          rw [Nat.mul_succ] at this
          omega
        obtain ⟨hd, hr₁, hr₂⟩ := h j₁ j₂ hj hτ
        have hm₁ := A.rconv_kind_mem_succ rt j₁ t₁
        have hm₂ := A.rconv_kind_mem_succ rt j₂ t₂
        exact ⟨disjoint_left.2 fun x hx₁ hx₂ => disjoint_left.1 hd
          (fst_mem_supp_of_mem_rblock hm₁ hx₁) (fst_mem_supp_of_mem_rblock hm₂ hx₂),
          readsOn_rblock_compl hm₁ hm₂ hr₁, readsOn_rblock_compl hm₂ hm₁ hr₂⟩
      · obtain rfl := Fin.succ_injective _ he
        omega

/-- **A qubit of the routed circuit is idle at most `(7 K + 1) (G + 2)` steps** before a
location acting on it, if no qubit of `A` is idle more than `G` steps: an ancilla is prepared in
the block before its use, and the previous location on a data qubit `(q, none)` is in the same
block or in the block of the previous location on `q`. -/
theorem gap_rtime_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ) {G : ℕ}
    (hG : ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G) (rt : Routes Q R K)
    (y : Fin (A.rn rt + 2)) {x : LQ Q R} (hx : x ∈ (A.rconv rt).blk y) :
    (A.rconv rt).gap (A.rtime rt τ) y x ≤ (7 * K + 1) * (G + 2) := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (A.rEq rt).surjective y
  unfold gap
  split_ifs with hres
  · exact Nat.zero_le _
  rcases hp : (A.rconv rt).prev (A.rEq rt ⟨i, t⟩) x with _ | y'
  · exact Nat.zero_le _
  obtain ⟨⟨i', t'⟩, rfl⟩ := (A.rEq rt).surjective y'
  simp only [Option.elim]
  obtain ⟨hlt, hx', hmax⟩ := (A.rconv rt).prev_eq_some_iff.1 hp
  have hKG : 7 * K + 1 ≤ (7 * K + 1) * (G + 2) := Nat.le_mul_of_pos_right _ (by omega)
  cases i using Fin.cases with
  | zero =>
    obtain ⟨q, l, he⟩ := A.rconv_kind_zero rt t
    exact absurd (by rw [he]; trivial) hres
  | succ j =>
    have htK : t.val < 7 * K + 1 := t.isLt.trans_le (length_rblock_le rt (A.kind j))
    rcases (A.rEq_lt_iff rt).1 hlt with hi | ⟨he, ht⟩
    swap
    · simp only at he ht
      subst he
      rw [rtime_rEq_succ, rtime_rEq_succ]
      omega
    simp only at hi
    have hm := A.rconv_kind_mem_succ rt j t
    obtain ⟨q, o⟩ := x
    cases o with
    | some l =>
      exfalso
      obtain ⟨a', b, hab⟩ := exists_cx_of_mem_rblock hm hx (by simp)
      obtain ⟨P, M, hPM, hM⟩ := exists_routeKs_eq rt a' b
      have hL : A.rblockI rt j.succ = P.map QK.prep ++ M := by
        change rblock rt (A.kind j) = _
        rw [hab]
        exact hPM
      have hx0 : (q, some l) ∈ (A.rblockI rt j.succ)[t.val].supp := by
        rw [← rconv_kind]
        exact hx
      rcases prep_or_earlier_of_eq_append (S := fun x => x.2 ≠ none) hL hM (by simp) t.isLt hx0
        with h | ⟨s, hs, hms⟩
      · exact hres (by rw [rconv_kind, h]; trivial)
      · have h1 : A.rEq rt ⟨j.succ, ⟨s, hs.trans t.isLt⟩⟩ < A.rEq rt ⟨j.succ, t⟩ :=
          (A.rEq_lt_iff rt).2 (Or.inr ⟨rfl, hs⟩)
        have h2 := hmax _ h1 (by
          change _ ∈ ((A.rconv rt).kind _).supp
          rw [rconv_kind]
          exact hms)
        have h3 : A.rEq rt ⟨i', t'⟩ < A.rEq rt ⟨j.succ, ⟨s, hs.trans t.isLt⟩⟩ :=
          (A.rEq_lt_iff rt).2 (Or.inl hi)
        exact absurd h2 (not_le.2 h3)
    | none =>
      cases i' using Fin.cases with
      | zero =>
        obtain ⟨q', l', he⟩ := A.rconv_kind_zero rt t'
        change (q, none) ∈ ((A.rconv rt).kind _).supp at hx'
        rw [he] at hx'
        simp [QK.supp, QK.op, QOp.supp] at hx'
      | succ j' =>
        have hj : j' < j := Fin.succ_lt_succ_iff.1 hi
        have hqj : q ∈ A.blk j := A.fst_mem_blk_of_rpar rt (A.rpar_rEq_succ rt j t) hx
        have hqj' : q ∈ A.blk j' :=
          A.fst_mem_blk_of_rpar rt (A.rpar_rEq_succ rt j' t') hx'
        have hprev : A.prev j q = some j' := by
          refine A.prev_eq_some_iff.2 ⟨hj, hqj', fun k hk hqk => ?_⟩
          obtain ⟨y'', hy'', hq''⟩ := A.exists_rpar_mem_blk rt hqk
          obtain ⟨⟨i'', t''⟩, rfl⟩ := (A.rEq rt).surjective y''
          obtain rfl := (A.rpar_rEq_eq_some_iff rt).1 hy''
          have h1 := hmax _ ((A.rEq_lt_iff rt).2 (Or.inl (Fin.succ_lt_succ_iff.2 hk))) hq''
          rcases h1.lt_or_eq with h1 | h1
          · rcases (A.rEq_lt_iff rt).1 h1 with h1 | ⟨h1, -⟩
            · exact (Fin.succ_lt_succ_iff.1 h1).le
            · exact (Fin.succ_injective _ h1).le
          · exact (Fin.succ_injective _ (congrArg Sigma.fst ((A.rEq rt).injective h1))).le
        have hnr : ¬ (A.kind j).IsReset := fun hr => hres (isReset_of_mem_rblock hr hm)
        have hg := hG j q hqj
        simp only [QSpec.gap, hnr, ite_false, hprev, Option.elim] at hg
        have hτ : τ j' < τ j := lt_of_not_ge fun hle =>
          disjoint_left.1 (hS j' j hj hle).1 hqj' hqj
        obtain ⟨d, hd⟩ : ∃ d, τ j = τ j' + 1 + d := ⟨τ j - (τ j' + 1), by omega⟩
        have h1 : (7 * K + 1) * τ j = (7 * K + 1) * τ j' + (7 * K + 1) * (1 + d) := by
          rw [hd]
          ring
        have h2 : (7 * K + 1) * (1 + d) ≤ (7 * K + 1) * (G + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h3 : (7 * K + 1) * (G + 2) = (7 * K + 1) * (G + 1) + (7 * K + 1) := by ring
        rw [rtime_rEq_succ, rtime_rEq_succ]
        omega

/-- **The waits before a location of the routed circuit**: if no qubit of `A` is idle more
than `G` steps, a location of the routed circuit has at most `2 (7 K + 1) (G + 2)` waits. -/
theorem wlen_rtime_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ) {G : ℕ}
    (hG : ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G) (rt : Routes Q R K)
    (y : Fin (A.rn rt + 2)) :
    (A.rconv rt).wlen (A.rtime rt τ) y ≤ 2 * (7 * K + 1) * (G + 2) + 1 := by
  rw [mul_assoc]
  exact (A.rconv rt).wlen_le_of_gap_le _ fun _ hq => gap_rtime_le hS hG rt y hq

omit [DecidableEq Q] in
/-- **The prefix has `2 R` preparations per qubit**, one for each lane qubit. -/
theorem length_lanePrefix (R : ℕ) : (lanePrefix Q R).length = 2 * R * Fintype.card Q := by
  simp only [lanePrefix, List.length_map, Finset.length_toList, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- **The size of a filled routed circuit**: one location for every preparation of the prefix, and
at most `D` for every location of a block, if a location has at most `D - 1` waits. -/
theorem wn_rconv_add_two_le (A : QSpec Q n Out) (rt : Routes Q R K)
    (τ : Fin (A.rn rt + 2) → ℕ) {D : ℕ} (hD : ∀ y, (A.rconv rt).wlen τ y ≤ D) :
    (A.rconv rt).wn τ + 2 ≤ 2 * R * Fintype.card Q + (n + 2) * ((7 * K + 1) * D) := by
  rw [wn_add_two, ← (A.rEq rt).sum_comp, Fintype.sum_sigma, Fin.sum_univ_succ]
  refine Nat.add_le_add ?_ ?_
  · have h1 : ∀ t : Fin (A.rblockI rt 0).length, (A.rconv rt).wlen τ (A.rEq rt ⟨0, t⟩) = 1 := by
      intro t
      obtain ⟨q, l, he⟩ := A.rconv_kind_zero rt t
      exact (A.rconv rt).wlen_of_isReset τ (by rw [he]; trivial)
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact (length_lanePrefix R).le
  · have h2 : ∀ j : Fin (n + 2), ∑ t : Fin (A.rblockI rt j.succ).length,
        (A.rconv rt).wlen τ (A.rEq rt ⟨j.succ, t⟩) ≤ (7 * K + 1) * D := by
      intro j
      refine (Finset.sum_le_card_nsmul _ _ D fun t _ => hD _).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (length_rblock_le rt (A.kind j))
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end QSpec

end MemTower

end HilbertMB

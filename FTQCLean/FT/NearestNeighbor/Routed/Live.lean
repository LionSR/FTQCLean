/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Routed.Time
import FTQCLean.FT.Universal.Schedule.ParWindow

/-!
# The steps at which the qubits of a circuit are in use

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): a site of the computer holds one qubit at a time. A qubit is in use
(`QSpec.Live`) between two locations on it with no preparation of it in between; after the last
location of a qubit, or before a preparation that resets it, its site may be used by another qubit.
This file follows the use of the qubits through the three steps of a level: the compilation, the
routing of the `CNOT`s (`FTQCLean.FT.NearestNeighbor.Routed.Route`), and the filling with wait
locations.

## Main definitions

* `QSpec.Live`: the steps at which a qubit is in use.

## Main statements

* `QSpec.live_of_live_wfill`: wait locations do not extend the steps a qubit is in use.
* `QSpec.adj_rconv`: the `CNOT`s of the routed circuit act on neighbours if the paths are walks.
* `QSpec.lane_of_live_rconv`: an ancilla is in use in the prefix at the step of its preparation, or
  within the routed gate of one `CNOT` onto its owner, as a qubit of the path.
* `QSpec.exists_routes_of_live_rconv`: two ancillas in use at one step belong to the paths of two
  distinct `CNOT`s run at the same step, unless they are ancillas of one path.
* `QSpec.live_of_live_rconv`, `QSpec.live_of_live_pctime`: a data qubit in use in the routed
  circuit, or a qubit in use in the compiled circuit, comes from a qubit in use one level below.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} {R K : ℕ}

/-- **The qubit `q` is in use at the step `t`**: `t` lies between the steps of two locations on
`q`, no location between them (the second included) resetting `q`. -/
def Live (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (q : Q) (t : ℕ) : Prop :=
  ∃ i j, i ≤ j ∧ q ∈ A.blk i ∧ q ∈ A.blk j ∧ τ i ≤ t ∧ t ≤ τ j ∧
    ∀ k, i < k → k ≤ j → q ∈ A.blk k → ¬ (A.kind k).IsReset

/-- The qubits of a location are in use at its step. -/
theorem live_of_mem_blk {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} {j : Fin (n + 2)} {q : Q}
    (h : q ∈ A.blk j) : A.Live τ q (τ j) :=
  ⟨j, j, le_rfl, h, h, le_rfl, le_rfl, fun _ h₁ h₂ => absurd (h₁.trans_le h₂) (lt_irrefl _)⟩

/-- **Wait locations do not extend the use of a qubit**: a qubit in use at a step of the filled
circuit is in use at that step of the circuit. -/
theorem live_of_live_wfill {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} {q : Q} {t : ℕ}
    (hl : (A.wfill τ).Live (A.wtime τ) q t) : A.Live τ q t := by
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

/-- **The `CNOT`s of the routed circuit act on neighbours** if, for every `CNOT` of the circuit,
consecutive qubits of its path are neighbours and the last one is a neighbour of the control. -/
theorem adj_rconv {S : Type*} {Adj : S → S → Prop} (hsymm : ∀ u v, Adj u v → Adj v u)
    (site : LQ Q R → S) (A : QSpec Q n Out) (rt : Routes Q R K)
    (h : ∀ j a b, A.kind j = .cx a b → rt.IsWalk site Adj a b)
    (y : Fin (A.rn rt + 2)) (x x' : LQ Q R) (hy : (A.rconv rt).kind y = .cx x x') :
    Adj (site x) (site x') := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (A.rEq rt).surjective y
  have hm := A.rconv_kind_mem rt ⟨i, s⟩
  rw [hy] at hm
  cases i using Fin.cases with
  | zero =>
    obtain ⟨q, l, he⟩ := exists_of_mem_lanePrefix hm
    cases he
  | succ j =>
    change QK.cx x x' ∈ rblock rt (A.kind j) at hm
    cases hk : A.kind j with
    | cx a b =>
      rw [hk] at hm
      exact adj_of_mem_routeKs hsymm site (h j a b hk).1 (h j a b hk).2 hm
    | _ =>
      rw [hk] at hm
      simp [rblock, QK.lift] at hm

/-- **The order of the routed circuit**, non-strict form: by block, then within the
block. -/
theorem rEq_le_iff (A : QSpec Q n Out) (rt : Routes Q R K)
    {p p' : Σ i : Fin (n + 3), Fin (A.rblockI rt i).length} :
    A.rEq rt p ≤ A.rEq rt p' ↔ p.1 < p'.1 ∨ p.1 = p'.1 ∧ p.2.val ≤ p'.2.val := by
  rw [← not_lt, A.rEq_lt_iff]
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

/-- **An ancilla is prepared in its block before it is used**: a location of the routed
circuit acting on an ancilla `x` is preceded in its block by the preparation of `x`, which in
the prefix is the location itself. -/
theorem exists_prep_of_mem_rconv (A : QSpec Q n Out) (rt : Routes Q R K) {x : LQ Q R}
    (hx : x.2 ≠ none) {i : Fin (n + 3)} {s : Fin (A.rblockI rt i).length}
    (hs : x ∈ (A.rconv rt).blk (A.rEq rt ⟨i, s⟩)) :
    ∃ k : Fin (A.rblockI rt i).length, k.val ≤ s.val ∧
      (A.rconv rt).kind (A.rEq rt ⟨i, k⟩) = .prep x ∧ (i = 0 → k = s) := by
  change x ∈ ((A.rconv rt).kind _).supp at hs
  cases i using Fin.cases with
  | zero =>
    obtain ⟨q, l, he⟩ := A.rconv_kind_zero rt s
    rw [he] at hs
    simp only [QK.supp, QK.op, QOp.supp, Finset.mem_singleton] at hs
    exact ⟨s, le_rfl, by rw [he, hs], fun _ => rfl⟩
  | succ j =>
    obtain ⟨a, b, hab⟩ := exists_cx_of_mem_rblock (A.rconv_kind_mem_succ rt j s) hs hx
    obtain ⟨P, M, hPM, hM⟩ := exists_routeKs_eq rt a b
    have hL : A.rblockI rt j.succ = P.map QK.prep ++ M := by
      change rblock rt (A.kind j) = _
      rw [hab]
      exact hPM
    rw [rconv_kind] at hs
    have key : ∀ m (hm : m < (A.rblockI rt j.succ).length),
        x ∈ (A.rblockI rt j.succ)[m].supp →
        ∃ k, ∃ hk : k < (A.rblockI rt j.succ).length, k ≤ m ∧
          (A.rblockI rt j.succ)[k] = .prep x := by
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
    exact ⟨⟨k, hk⟩, hks, by rw [rconv_kind]; exact he, fun h => absurd h (Fin.succ_ne_zero j)⟩

/-- **An ancilla is in use within one block only**: in the prefix at the single step of its
preparation, or within the walk of a `CNOT` of `A` onto its owner, as a qubit of the path of
the walk, during the steps of the block of that `CNOT`. -/
theorem lane_of_live_rconv {A : QSpec Q n Out} {rt : Routes Q R K} {τ : Fin (n + 2) → ℕ}
    {x : LQ Q R} (hx : x.2 ≠ none) {t : ℕ}
    (hl : (A.rconv rt).Live (A.rtime rt τ) x t) :
    (∃ s : Fin (A.rblockI rt 0).length, t = s.val ∧
      (A.rconv rt).kind (A.rEq rt ⟨0, s⟩) = .prep x) ∨
    ∃ j a, A.kind j = .cx a x.1 ∧
      x ∈ routePath rt a x.1 ∧
      (lanePrefix Q R).length ≤ t ∧ (t - (lanePrefix Q R).length) / (7 * K + 1) = τ j := by
  obtain ⟨y₁, y₂, hle, h₁, h₂, ht₁, ht₂, hnr⟩ := hl
  obtain ⟨⟨i₁, s₁⟩, rfl⟩ := (A.rEq rt).surjective y₁
  obtain ⟨⟨i₂, s₂⟩, rfl⟩ := (A.rEq rt).surjective y₂
  obtain ⟨k, hks, hk, hk0⟩ := A.exists_prep_of_mem_rconv rt hx h₂
  have hky : A.rEq rt ⟨i₂, k⟩ ≤ A.rEq rt ⟨i₁, s₁⟩ := by
    refine le_of_not_gt fun hc => hnr _ hc ((A.rEq_le_iff rt).2 (Or.inr ⟨rfl, hks⟩)) ?_ ?_
    · change x ∈ ((A.rconv rt).kind _).supp
      rw [hk]
      simp [QK.supp, QK.op, QOp.supp]
    · rw [hk]
      trivial
  rw [A.rEq_le_iff rt] at hle hky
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
    rw [rtime_rEq_zero] at ht₁ ht₂
    exact Or.inl ⟨k, by omega, hk⟩
  | succ j =>
    have hm := A.rconv_kind_mem_succ rt j s₂
    obtain ⟨a, b, hab⟩ := exists_cx_of_mem_rblock hm h₂ hx
    rw [hab] at hm
    have hp := mem_routePath_of_mem_routeKs hm h₂ hx
    obtain rfl : x.1 = b := fst_of_mem_routePath hp
    have hlen : s₂.val < 7 * K + 1 :=
      s₂.isLt.trans_le (length_rblock_le rt (A.kind j))
    rw [rtime_rEq_succ] at ht₁ ht₂
    refine Or.inr ⟨j, a, hab, hp, by omega, Nat.div_eq_of_lt_le ?_ ?_⟩
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, one_mul, Nat.mul_comm]
      omega

/-- **Two ancillas in use at one step** are qubits of the paths of two distinct `CNOT`s of `A` run
at the same step, unless they are qubits of one path: the preparations of the prefix run one at a
time. -/
theorem exists_routes_of_live_rconv {A : QSpec Q n Out} {rt : Routes Q R K}
    {τ : Fin (n + 2) → ℕ} {x x' : LQ Q R} (hne : x ≠ x') (hx : x.2 ≠ none) (hx' : x'.2 ≠ none)
    (hp : ∀ a, x ∈ routePath rt a x.1 → x' ∉ routePath rt a x.1) {t : ℕ}
    (hl : (A.rconv rt).Live (A.rtime rt τ) x t) (hl' : (A.rconv rt).Live (A.rtime rt τ) x' t) :
    ∃ j j' a a', j ≠ j' ∧ τ j = τ j' ∧ A.kind j = .cx a x.1 ∧
      A.kind j' = .cx a' x'.1 ∧ x ∈ routePath rt a x.1 ∧ x' ∈ routePath rt a' x'.1 := by
  rcases lane_of_live_rconv hx hl with ⟨s, hts, hks⟩ | ⟨j, a, hj, hmem, hL, hjt⟩ <;>
    rcases lane_of_live_rconv hx' hl' with ⟨s', hts', hks'⟩ | ⟨j', a', hj', hmem', hL', hjt'⟩
  · obtain rfl : s = s' := Fin.ext (by omega)
    rw [hks] at hks'
    exact absurd (QK.prep.inj hks') hne
  · have : s.val < (lanePrefix Q R).length := s.isLt
    omega
  · have : s'.val < (lanePrefix Q R).length := s'.isLt
    omega
  · refine ⟨j, j', a, a', fun hjj => hp a hmem ?_, by rw [← hjt, ← hjt'], hj, hj', hmem, hmem'⟩
    subst hjj
    rw [hj] at hj'
    obtain ⟨rfl, he⟩ := QK.cx.inj hj'
    rwa [he]

/-- **A data qubit in use in the routed circuit is in use in `A`**: at a step `t`, which comes
after the prefix, `(q, none)` in use means `q` in use at the step of `A` whose blocks run at `t`,
since the block of a reset of `q` is the lifted reset alone. -/
theorem live_of_live_rconv {A : QSpec Q n Out} {rt : Routes Q R K} {τ : Fin (n + 2) → ℕ}
    {q : Q} {t : ℕ} (hl : (A.rconv rt).Live (A.rtime rt τ) (q, none) t) :
    (lanePrefix Q R).length ≤ t ∧
      A.Live τ q ((t - (lanePrefix Q R).length) / (7 * K + 1)) := by
  obtain ⟨y₁, y₂, hle, h₁, h₂, ht₁, ht₂, hnr⟩ := hl
  obtain ⟨⟨i₁, s₁⟩, rfl⟩ := (A.rEq rt).surjective y₁
  obtain ⟨⟨i₂, s₂⟩, rfl⟩ := (A.rEq rt).surjective y₂
  have hdata : ∀ {i : Fin (n + 3)} {s : Fin (A.rblockI rt i).length},
      (q, none) ∈ (A.rconv rt).blk (A.rEq rt ⟨i, s⟩) → ∃ j : Fin (n + 2), i = j.succ := by
    intro i s hs
    cases i using Fin.cases with
    | zero =>
      obtain ⟨q', l, he⟩ := A.rconv_kind_zero rt s
      change (q, none) ∈ ((A.rconv rt).kind _).supp at hs
      rw [he] at hs
      simp [QK.supp, QK.op, QOp.supp] at hs
    | succ j => exact ⟨j, rfl⟩
  obtain ⟨j₁, rfl⟩ := hdata h₁
  obtain ⟨j₂, rfl⟩ := hdata h₂
  have hs₁ : s₁.val < 7 * K + 1 := s₁.isLt.trans_le (length_rblock_le rt (A.kind j₁))
  have hs₂ : s₂.val < 7 * K + 1 := s₂.isLt.trans_le (length_rblock_le rt (A.kind j₂))
  rw [rtime_rEq_succ] at ht₁ ht₂
  have hj : j₁ ≤ j₂ := by
    rcases (A.rEq_le_iff rt).1 hle with h | ⟨h, -⟩
    · exact (Fin.succ_lt_succ_iff.1 h).le
    · exact (Fin.succ_injective _ h).le
  refine ⟨by omega, j₁, j₂, hj, A.fst_mem_blk_of_rpar rt (A.rpar_rEq_succ rt j₁ s₁) h₁,
    A.fst_mem_blk_of_rpar rt (A.rpar_rEq_succ rt j₂ s₂) h₂,
    (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega), ?_,
    fun k hk hk₂ hqk hr => ?_⟩
  · have h := (Nat.div_lt_iff_lt_mul (k := 7 * K + 1) (x := t - (lanePrefix Q R).length)
      (y := τ j₂ + 1) (by omega)).2 (by rw [Nat.mul_comm, Nat.mul_succ]; omega)
    omega
  obtain ⟨y, hy, hqy⟩ := A.exists_rpar_mem_blk rt hqk
  obtain ⟨⟨i, s⟩, rfl⟩ := (A.rEq rt).surjective y
  obtain rfl := (A.rpar_rEq_eq_some_iff rt).1 hy
  refine hnr _ ((A.rEq_lt_iff rt).2 (Or.inl (Fin.succ_lt_succ_iff.2 hk)))
    ((A.rEq_le_iff rt).2 ?_) hqy (isReset_of_mem_rblock hr (A.rconv_kind_mem_succ rt k s))
  rcases hk₂.lt_or_eq with hk₂ | rfl
  · exact Or.inl (Fin.succ_lt_succ_iff.2 hk₂)
  · refine Or.inr ⟨rfl, ?_⟩
    have h1 : (rblock rt (A.kind k)).length = 1 := by
      rcases QK.eq_reset_of_mem_supp hr hqk with h | h <;> rw [h] <;> rfl
    have h2 : s.val < (rblock rt (A.kind k)).length := s.isLt
    change s.val ≤ s₂.val
    omega

/-- **A qubit in use in the compiled circuit is in use in `A`**: if the segments run in windows of
`P` steps, `(q, μ)` in use at the step `u` means `q` in use at the step `u / P` of `A`, since the
segment of a reset of `q` resets `(q, μ)` before any other location on it. -/
theorem live_of_live_pctime {A : QSpec Q n Out} {P : ℕ} {τ o : Fin (n + 2) → ℕ}
    (ho : ∀ j, o j + 459 ≤ P) {q : Q} {μ : MQ} {u : ℕ}
    (hl : A.compile.Live (A.pctime P τ o) (q, μ) u) : A.Live τ q (u / P) := by
  obtain ⟨y₁, y₂, hle, h₁, h₂, ht₁, ht₂, hnr⟩ := hl
  obtain ⟨⟨j₁, s₁⟩, rfl⟩ := A.locEq.surjective y₁
  obtain ⟨⟨j₂, s₂⟩, rfl⟩ := A.locEq.surjective y₂
  simp only [QSpec.blk, compile_kind] at h₁ h₂
  rw [pctime_locEq] at ht₁ ht₂
  have hs₂ : s₂.val < 459 := s₂.isLt.trans_le (QK.len_le _)
  have ho₂ := ho j₂
  have hj : j₁ ≤ j₂ := by
    rcases hle.lt_or_eq with h | h
    · exact (A.locEq_lt h).1
    · exact (congrArg Sigma.fst (A.locEq.injective h)).le
  refine ⟨j₁, j₂, hj, segOp_supp _ _ _ h₁, segOp_supp _ _ _ h₂,
    (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega), ?_,
    fun k hk hk₂ hqk hr => ?_⟩
  · have h := (Nat.div_lt_iff_lt_mul (k := P) (x := u) (y := τ j₂ + 1) (by omega)).2
      (by rw [Nat.mul_comm, Nat.mul_succ]; omega)
    omega
  obtain ⟨t₀, ht₀, hk₀, hs₀⟩ := segOp_first_reset (QK.eq_reset_of_mem_supp hr hqk) μ
  refine hnr (A.locEq ⟨k, ⟨t₀, ht₀⟩⟩) (A.locEq_lt_of_lt _ _ hk) ?_ ?_ ?_
  · rcases hk₂.lt_or_eq with hk₂ | rfl
    · exact (A.locEq_lt_of_lt _ _ hk₂).le
    · have h : t₀ ≤ s₂.val := le_of_not_gt fun h => hs₀ _ h h₂
      rw [Fin.le_def, A.locEq_val, A.locEq_val]
      exact Nat.add_le_add_left h _
  · simp only [QSpec.blk, compile_kind]
    rcases hk₀ with h | h <;> rw [h] <;> simp [QK.supp, QK.op, QOp.supp]
  · rw [compile_kind]
    rcases hk₀ with h | h <;> rw [h] <;> trivial

end QSpec

end MemTower

end HilbertMB

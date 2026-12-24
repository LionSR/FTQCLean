/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.RoutedCP.Tower

/-!
# Every level of a tower of routed circuits is placed

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): with gates between neighbouring sites only, concatenated protocols
still work, the blocks of a level sitting side by side.

A layout of the levels keeps a circuit placed (`LevelLayout.placed_next`) if it satisfies the
geometric conditions `LevelLayout.Fits`:

* the path of a `CNOT` between two blocks of equal or neighbouring sites is a walk on sites away
  from the data;
* the site of a data qubit determines the site of its block and its place in the block;
* the paths of two `CNOT`s of segments that run at the same time and act on blocks of distinct sites
  do not meet.

The rest is about circuits: a segment acts on the blocks of one qubit or of two neighbours of the
level below; a compiled data qubit in use is in the block of a qubit in use at the level below,
since the resets of the level below reset the whole block; an ancilla is in use within one routed
gate only; and the segments that run at the same time act on disjoint blocks of qubits in use, hence
at distinct sites.

## Main definitions

* `LevelLayout.Fits`: the geometric conditions on a layout.
* `LevelLayout.IsSelfSimilar`: the sites that replace a site scale by a constant factor.

## Main statements

* `LevelLayout.placed_next`, `LevelLayout.placed_tower`: every level is placed if the level `0` is.
* `LevelLayout.IsSelfSimilar.site_tower_bounds`: **the self-similar layout after `k` levels**
  (Figures 15.2 and 15.3).
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

variable {S : Type} {R K G : ℕ}

/-- **The geometric conditions on the layout of a level** for the neighbour relation `Adj`. -/
structure LevelLayout.Fits (E : LevelLayout S R K G) (Adj : S → S → Prop) : Prop where
  /-- Being neighbours is symmetric. -/
  symm : ∀ u v, Adj u v → Adj v u
  /-- The paths are on distinct sites away from the data. -/
  onSites : ∀ {Q : Type} (s : Q → S), (E.routes s).OnSites (E.site s)
  /-- The path of a `CNOT` between two blocks of equal or neighbouring sites is a walk. -/
  isWalk : ∀ {Q : Type} (s : Q → S) {a b : Q × MQ}, s a.1 = s b.1 ∨ Adj (s a.1) (s b.1) →
    (E.routes s).IsWalk (E.site s) Adj a b
  /-- The site of a data qubit determines the site of its block and its place in the block. -/
  data : ∀ {Q : Type} (s : Q → S) {a b : Q × MQ}, E.site s (a, none) = E.site s (b, none) →
    s a.1 = s b.1 ∧ a.2 = b.2
  /-- The paths of segments that run at the same time on blocks of distinct sites do not meet. -/
  separated : ∀ {Q : Type} [DecidableEq Q] (s : Q → S) {k k' : QK Q},
    (∀ q ∈ k.supp, ∀ q' ∈ k.supp, s q = s q' ∨ Adj (s q) (s q')) →
    (∀ q ∈ k'.supp, ∀ q' ∈ k'.supp, s q = s q' ∨ Adj (s q) (s q')) →
    (∀ q ∈ k.supp, ∀ q' ∈ k'.supp, s q ≠ s q') →
    ∀ {u u' : ℕ}, u < 459 → u' < 459 → E.start s k + u = E.start s k' + u' →
    ∀ {a a' : Q × MQ} {x x' : LQ (Q × MQ) R}, a.1 ∈ k.supp → x.1.1 ∈ k.supp → a'.1 ∈ k'.supp →
      x'.1.1 ∈ k'.supp → x ∈ routePath (E.routes s) a x.1 → x' ∈ routePath (E.routes s) a' x'.1 →
      x.2 ≠ none → x'.2 ≠ none → E.site s x ≠ E.site s x'

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type} {Adj : S → S → Prop}

/-- **The qubits of a location of a placed circuit** are at the same site or at neighbouring
sites. -/
theorem SiteSpec.Placed.near {T : SiteSpec S Q Out} (hP : T.Placed Adj)
    (hsymm : ∀ u v, Adj u v → Adj v u) {J : Fin (T.n + 2)} {q q' : Q} (hq : q ∈ T.spec.blk J)
    (hq' : q' ∈ T.spec.blk J) : T.site q = T.site q' ∨ Adj (T.site q) (T.site q') := by
  by_cases hne : q = q'
  · exact Or.inl (by rw [hne])
  rw [QSpec.blk, ← QK.mem_qs] at hq hq'
  cases hk : T.spec.kind J with
  | cx a b =>
    have hadj := hP.1 J a b hk
    rw [hk] at hq hq'
    simp only [QK.qs, List.mem_cons, List.not_mem_nil, or_false] at hq hq'
    rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inr hadj
    · exact Or.inr (hsymm _ _ hadj)
    · exact absurd rfl hne
  | _ =>
    rw [hk] at hq hq'
    simp only [QK.qs, List.mem_singleton] at hq hq'
    exact absurd (hq.trans hq'.symm) hne

/-- **The blocks of a compiled `CNOT`** are blocks of qubits of its location. -/
theorem QSpec.fst_mem_blk_of_compile_cx {n : ℕ} {A : QSpec Q n Out} {J : Fin (n + 2)}
    {s : Fin (A.kind J).len} {a b : Q × MQ} (h : A.compile.kind (A.locEq ⟨J, s⟩) = .cx a b) :
    a.1 ∈ A.blk J ∧ b.1 ∈ A.blk J := by
  rw [QSpec.compile_kind] at h
  constructor
  · exact segOp_supp_fst (A.kind J) s (y := a) (by rw [h]; simp [QK.supp, QK.op, QOp.supp])
  · exact segOp_supp_fst (A.kind J) s (y := b) (by rw [h]; simp [QK.supp, QK.op, QOp.supp])

namespace LevelLayout

variable {E : LevelLayout S R K G}

/-- **One level keeps the circuit placed**, if the layout satisfies the geometric conditions. -/
theorem placed_next (hE : E.Fits Adj) {T : SiteSpec S Q Out} (hS : T.spec.IsSched T.time)
    (hP : T.Placed Adj) : (E.next T).Placed Adj := by
  refine QSpec.placed_routed hE.symm (hE.onSites _) (fun j a b hj => ?_)
    (fun a b t hab ha hb he => ?_) ?_
  · obtain ⟨⟨J, s⟩, rfl⟩ := T.spec.locEq.surjective j
    obtain ⟨ha, hb⟩ := QSpec.fst_mem_blk_of_compile_cx hj
    exact hE.isWalk _ (hP.near hE.symm ha hb)
  · obtain ⟨hs, hμ⟩ := hE.data _ he
    exact hP.2 a.1 b.1 _ (fun h => hab (Prod.ext h hμ))
      (QSpec.live_of_live_pctime (fun _ => E.start_add_le _ _) ha)
      (QSpec.live_of_live_pctime (fun _ => E.start_add_le _ _) hb) hs
  intro j j' a a' x x' hjj hτ hj hj' hm hm' h1 h2
  obtain ⟨⟨J, s⟩, rfl⟩ := T.spec.locEq.surjective j
  obtain ⟨⟨J', s'⟩, rfl⟩ := T.spec.locEq.surjective j'
  unfold segTime at hτ
  rw [QSpec.pctime_locEq, QSpec.pctime_locEq, add_assoc, add_assoc] at hτ
  have hs₁ : s.val < 459 := s.isLt.trans_le (QK.len_le _)
  have hs₂ : s'.val < 459 := s'.isLt.trans_le (QK.len_le _)
  have ho₁ := E.start_add_le T.site (T.spec.kind J)
  have ho₂ := E.start_add_le T.site (T.spec.kind J')
  have hT : T.time J = T.time J' := by
    have h := congrArg (· / E.window) hτ
    simpa only [Nat.mul_add_div (show 0 < E.window by omega), Nat.div_eq_of_lt
      (show E.start T.site (T.spec.kind J) + s.val < E.window by omega), Nat.div_eq_of_lt
      (show E.start T.site (T.spec.kind J') + s'.val < E.window by omega), add_zero] using h
  rw [hT] at hτ
  have hu := Nat.add_left_cancel hτ
  have hJ : J ≠ J' := by
    rintro rfl
    exact hjj (by rw [show s = s' from Fin.ext (by omega)])
  have hdis : Disjoint (T.spec.blk J) (T.spec.blk J') := by
    rcases lt_or_gt_of_ne hJ with h | h
    · exact (hS J J' h hT.ge).1
    · exact (hS J' J h hT.le).1.symm
  obtain ⟨ha, hb⟩ := QSpec.fst_mem_blk_of_compile_cx hj
  obtain ⟨ha', hb'⟩ := QSpec.fst_mem_blk_of_compile_cx hj'
  exact hE.separated T.site (fun _ h _ h' => hP.near hE.symm h h')
    (fun _ h _ h' => hP.near hE.symm h h')
    (fun q hq q' hq' => hP.2 q q' _ (fun h => disjoint_left.1 hdis hq (h ▸ hq'))
      (QSpec.live_of_mem_blk hq) (by rw [hT]; exact QSpec.live_of_mem_blk hq'))
    hs₁ hs₂ hu ha hb ha' hb' hm hm' h1 h2

/-- **Every level of the tower is placed**, if the level `0` is. -/
theorem placed_tower (hE : E.Fits Adj) {T : SiteSpec S Q Out} (hS : T.spec.IsSched T.time)
    (hP : T.Placed Adj) : ∀ k, (E.tower T k).Placed Adj
  | 0 => hP
  | k + 1 => placed_next hE (E.isSched_tower hS k) (placed_tower hE hS hP k)

/-! ### Self-similar layouts -/

/-- **A layout is self-similar in a coordinate `c` of the sites with the factor `b`** (Figures 15.2
and 15.3): the qubits that replace a qubit at the coordinate `x`, data and ancillas, are at
coordinates `x'` with `b (x - u) < x' - u + 1` and `x' + v ≤ b (x + v)`. -/
def IsSelfSimilar (E : LevelLayout S R K G) (c : S → ℕ) (b u v : ℕ) : Prop :=
  ∀ {Q : Type} (s : Q → S) (X : LQ (Q × MQ) R),
    b * c (s X.1.1) + u ≤ c (E.site s X) + u * b ∧ c (E.site s X) + v ≤ b * (c (s X.1.1) + v)

/-- **The self-similar layout after `k` levels** (Figures 15.2 and 15.3): the qubits that descend
from a qubit at the coordinate `x`, in use or not, are at coordinates `x'` with
`b ^ k (x - u) < x' - u + 1` and `x' + v ≤ b ^ k (x + v)`. So they fill a region whose side grows by
the factor `b` per level, and a circuit in a region of side `W` becomes one in a region of side
`b ^ k (W + v)`. -/
theorem IsSelfSimilar.site_tower_bounds {E : LevelLayout S R K G} {c : S → ℕ} {b u v : ℕ}
    (hE : E.IsSelfSimilar c b u v) (T : SiteSpec S Q Out) : ∀ (k : ℕ) (X : rtowerQ R Q k),
    b ^ k * c (T.site (rtowerOwner R Q k X)) + u ≤ c ((E.tower T k).site X) + u * b ^ k ∧
      c ((E.tower T k).site X) + v ≤ b ^ k * (c (T.site (rtowerOwner R Q k X)) + v)
  | 0, X => by
    simp only [pow_zero, one_mul, mul_one]
    exact ⟨le_rfl, le_rfl⟩
  | k + 1, X => by
    obtain ⟨h1, h2⟩ := hE (E.tower T k).site X
    obtain ⟨i1, i2⟩ := site_tower_bounds hE T k
      (Prod.fst (Prod.fst (show LQ (rtowerQ R Q k × MQ) R from X)))
    have key : ∀ {a s s' : ℕ}, b * s + u ≤ s' + u * b → s' + v ≤ b * (s + v) →
        b ^ k * a + u ≤ s + u * b ^ k → s + v ≤ b ^ k * (a + v) →
        b ^ (k + 1) * a + u ≤ s' + u * b ^ (k + 1) ∧ s' + v ≤ b ^ (k + 1) * (a + v) := by
      intro a s s' h1 h2 h3 h4
      have h5 := Nat.mul_le_mul_left b h3
      have h6 := Nat.mul_le_mul_left b h4
      constructor
      · have e1 : b * (b ^ k * a + u) = b ^ (k + 1) * a + u * b := by ring
        have e2 : b * (s + u * b ^ k) = b * s + u * b ^ (k + 1) := by ring
        omega
      · exact h2.trans (h6.trans (le_of_eq (by ring)))
    exact key h1 h2 i1 i2

end LevelLayout

end MemTower

end HilbertMB

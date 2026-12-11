/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLiftKit
import FTQCSkel.FT.Hamiltonian.WaitFill

/-!
# Spacetime stabilizers of a circuit with its waiting steps

Lemma 15.7 is proved in the library through spacetime stabilizers avoiding the fault paths
(`QCoh.Stab`) and their binary symplectic shadows (`QCoh.SPath`). This file carries them from a
scheduled circuit to the circuit with its waiting steps as locations (`QHam.wfill`): a stabilizer
avoiding a set `Ψ` of locations gives a stabilizer of the filled circuit avoiding every set of
its locations attributed to `Ψ`. A wait attributed to a location of `Ψ` sits on a qubit on which
the stabilizer is trivial after that location, and stays trivial until the next location on the
qubit.

## Main statements

* `QHam.spath_wfill`: the statement for binary symplectic paths.
* `QHam.stab_wfill`: the statement for spacetime stabilizers, with the same flips of the cells
  of the circuit.
* `QHam.regRec_wfill`: the register of the filled circuit restricts to that of the circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), for the locations of Definition 15.2 (p. 308).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

section Local

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- A symplectic step depends only on the bits on the qubits of its location: it can be
transplanted to bits agreeing with the input there, with an output equal to the new input
elsewhere and to the old output there. -/
theorem sstep_local {β h p : Bool} {op : Op Q} {u u' v v' : (Q → F2) × (Q → F2)} {a : Bool}
    (hs : SStep β h p op u u' a)
    (h1 : ∀ j ∈ opSupp op, v.1 j = u.1 j ∧ v.2 j = u.2 j)
    (h2 : ∀ j ∉ opSupp op, v'.1 j = v.1 j ∧ v'.2 j = v.2 j)
    (h3 : ∀ j ∈ opSupp op, v'.1 j = u'.1 j ∧ v'.2 j = u'.2 j) : SStep β h p op v v' a := by
  cases op with
  | prep q =>
    obtain ⟨ha, -, hq⟩ := hs
    obtain ⟨e1, e2⟩ := h1 q (by simp [opSupp])
    obtain ⟨f1, f2⟩ := h3 q (by simp [opSupp])
    refine ⟨by rw [ha, e1, e2], fun j hj => h2 j (by simp [opSupp, hj]), ?_⟩
    rw [f1, f2]
    exact hq
  | meas q =>
    obtain ⟨ha, -, hq⟩ := hs
    obtain ⟨e1, e2⟩ := h1 q (by simp [opSupp])
    obtain ⟨f1, f2⟩ := h3 q (by simp [opSupp])
    refine ⟨by rw [ha, e1, e2], fun j hj => h2 j (by simp [opSupp, hj]), ?_⟩
    rw [f1, f2, e1, e2]
    exact hq
  | cnot c t hct =>
    obtain ⟨ha, rfl⟩ := hs
    obtain ⟨c1, c2⟩ := h1 c (by simp [opSupp])
    obtain ⟨t1, t2⟩ := h1 t (by simp [opSupp])
    refine ⟨ha, Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩ <;>
    · by_cases hj : j ∈ opSupp (Op.cnot c t hct)
      · have hj' : j = c ∨ j = t := by simpa [opSupp] using hj
        simp only [(h3 j hj).1, (h3 j hj).2]
        rcases hj' with rfl | rfl <;> cases β <;> simp [cxz, Function.update_apply, c1, c2, t1, t2]
      · have hc : j ≠ c := fun e => hj (by simp [opSupp, e])
        have ht : j ≠ t := fun e => hj (by simp [opSupp, e])
        simp only [(h2 j hj).1, (h2 j hj).2]
        cases β <;> simp [cxz, hc, ht]
  | wait q =>
    obtain ⟨ha, rfl⟩ := hs
    obtain ⟨e1, e2⟩ := h1 q (by simp [opSupp])
    refine ⟨ha, Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩ <;>
    · by_cases hj : j = q
      · subst hj
        obtain ⟨f1, f2⟩ := h3 j (by simp [opSupp])
        simp only [f1, f2]
        cases p <;> cases h <;> simp [sxz, hxz, e1, e2]
      · obtain ⟨f1, f2⟩ := h2 j (by simp [opSupp, hj])
        simp only [f1, f2]
        cases p <;> cases h <;> simp [sxz, hxz, hj]


/-- **One location of a path avoiding `A`**: at a location of `A`, no flip, bits vanishing on its
qubits and no change; elsewhere a symplectic step. -/
def LStep (β h p : L → Bool) (A : Finset L) (F : L → Bool) (y : L × Op Q)
    (w w' : (Q → F2) × (Q → F2)) : Prop :=
  if y.1 ∈ A then F y.1 = false ∧ ZeroOn w y.2 ∧ w' = w
  else SStep (β y.1) (h y.1) (p y.1) y.2 w w' (F y.1)

variable {β h p : L → Bool} {A : Finset L} {F : L → Bool}

/-- A path through a nonempty program is a step through its first location followed by a path
through the others. -/
theorem spath_cons_iff {y : L × Op Q} {P : List (L × Op Q)} {w w' : (Q → F2) × (Q → F2)} :
    SPath β h p A (y :: P) w w' F ↔ ∃ w₁, LStep β h p A F y w w₁ ∧ SPath β h p A P w₁ w' F := by
  simp only [SPath, LStep]
  by_cases hy : y.1 ∈ A
  · simp only [hy, ↓reduceIte]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨w, ⟨h1, h2, rfl⟩, h3⟩
    · rintro ⟨w₁, ⟨h1, h2, rfl⟩, h3⟩
      exact ⟨h1, h2, h3⟩
  · simp only [hy, ↓reduceIte]

/-- A step of a path changes no bit outside the qubits of its location. -/
theorem lstep_frame {y : L × Op Q} {w w' : (Q → F2) × (Q → F2)}
    (hs : LStep β h p A F y w w') (j : Q) (hj : j ∉ opSupp y.2) :
    w'.1 j = w.1 j ∧ w'.2 j = w.2 j := by
  unfold LStep at hs
  split_ifs at hs
  · rw [hs.2.2]
    exact ⟨rfl, rfl⟩
  · exact sstep_frame hs j hj

/-- A step of a path depends only on the bits on the qubits of its location. -/
theorem lstep_local {y : L × Op Q} {u u' v v' : (Q → F2) × (Q → F2)}
    (hs : LStep β h p A F y u u')
    (h1 : ∀ j ∈ opSupp y.2, v.1 j = u.1 j ∧ v.2 j = u.2 j)
    (h2 : ∀ j ∉ opSupp y.2, v'.1 j = v.1 j ∧ v'.2 j = v.2 j)
    (h3 : ∀ j ∈ opSupp y.2, v'.1 j = u'.1 j ∧ v'.2 j = u'.2 j) : LStep β h p A F y v v' := by
  unfold LStep at hs ⊢
  split_ifs at hs ⊢
  · obtain ⟨hF, hz, rfl⟩ := hs
    refine ⟨hF, fun j hj => ?_, Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
    · rw [(h1 j hj).1, (h1 j hj).2]
      exact hz j hj
    · by_cases hj : j ∈ opSupp y.2
      · rw [(h3 j hj).1, (h1 j hj).1]
      · exact (h2 j hj).1
    · by_cases hj : j ∈ opSupp y.2
      · rw [(h3 j hj).2, (h1 j hj).2]
      · exact (h2 j hj).2
  · exact sstep_local hs h1 h2 h3

/-- **Two steps on disjoint qubits commute.** -/
theorem lstep_swap {x y : L × Op Q} (hd : Disjoint (opSupp x.2) (opSupp y.2))
    {w w₁ w₂ : (Q → F2) × (Q → F2)} (hx : LStep β h p A F x w w₁)
    (hy : LStep β h p A F y w₁ w₂) :
    ∃ v, LStep β h p A F y w v ∧ LStep β h p A F x v w₂ := by
  refine ⟨(fun j => if j ∈ opSupp x.2 then w.1 j else w₂.1 j,
    fun j => if j ∈ opSupp x.2 then w.2 j else w₂.2 j), ?_, ?_⟩
  · refine lstep_local hy (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · have hjx : j ∉ opSupp x.2 := fun h' => Finset.disjoint_left.mp hd h' hj
      obtain ⟨e1, e2⟩ := lstep_frame hx j hjx
      exact ⟨e1.symm, e2.symm⟩
    · by_cases hjx : j ∈ opSupp x.2
      · simp [hjx]
      · obtain ⟨e1, e2⟩ := lstep_frame hx j hjx
        obtain ⟨f1, f2⟩ := lstep_frame hy j hj
        simp [hjx, e1, e2, f1, f2]
    · have hjx : j ∉ opSupp x.2 := fun h' => Finset.disjoint_left.mp hd h' hj
      simp [hjx]
  · refine lstep_local hx (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · simp [hj]
    · simp [hj]
    · have hjy : j ∉ opSupp y.2 := fun h' => Finset.disjoint_left.mp hd hj h'
      exact lstep_frame hy j hjy

/-- **A location moves to the front past locations on disjoint qubits.** -/
theorem spath_bubble (y : L × Op Q) (P₂ : List (L × Op Q)) (w' : (Q → F2) × (Q → F2)) :
    ∀ (P₁ : List (L × Op Q)) (w : (Q → F2) × (Q → F2)),
      (∀ z ∈ P₁, Disjoint (opSupp z.2) (opSupp y.2)) →
      SPath β h p A (P₁ ++ y :: P₂) w w' F → SPath β h p A (y :: (P₁ ++ P₂)) w w' F
  | [], _, _, hP => hP
  | z :: P₁, w, hd, hP => by
    rw [List.cons_append, spath_cons_iff] at hP
    obtain ⟨w₁, hz, hr⟩ := hP
    have ih := spath_bubble y P₂ w' P₁ w₁ (fun u hu => hd u (List.mem_cons_of_mem _ hu)) hr
    rw [spath_cons_iff] at ih
    obtain ⟨w₂, hy, hr'⟩ := ih
    obtain ⟨v, hy', hz'⟩ := lstep_swap (hd z List.mem_cons_self) hz hy
    rw [spath_cons_iff]
    refine ⟨v, hy', ?_⟩
    rw [List.cons_append, spath_cons_iff]
    exact ⟨w₂, hz', hr'⟩

/-- **Paths along two schedules of the same locations**: a path along a program is a path along
every permutation of it that is ordered by the same schedule. -/
theorem spath_perm (τ : L → ℕ) :
    ∀ (P' P : List (L × Op Q)) (w w' : (Q → F2) × (Q → F2)), P.Perm P' → IsSched P τ →
      IsSched P' τ → SPath β h p A P w w' F → SPath β h p A P' w w' F
  | [], P, _, _, hperm, _, _, hP => by
    rw [List.perm_nil] at hperm
    subst hperm
    exact hP
  | y :: P', P, w, w', hperm, hs, hs', hP => by
    obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem (hperm.symm.subset List.mem_cons_self)
    have hperm' : (P₁ ++ P₂).Perm P' := (List.perm_middle.symm.trans hperm).cons_inv
    have hd : ∀ z ∈ P₁, Disjoint (opSupp z.2) (opSupp y.2) := by
      intro z hz
      by_contra hc
      have e1 : τ z.1 < τ y.1 :=
        (List.pairwise_append.mp hs).2.2 z hz y List.mem_cons_self hc
      have e2 : τ y.1 < τ z.1 := (List.pairwise_cons.mp hs').1 z
        (hperm'.subset (List.mem_append_left _ hz)) fun h' => hc h'.symm
      omega
    have hb := spath_bubble y P₂ w' P₁ w hd hP
    rw [spath_cons_iff] at hb ⊢
    obtain ⟨w₁, hy, hr⟩ := hb
    exact ⟨w₁, hy, spath_perm τ P' (P₁ ++ P₂) w₁ w' hperm'
      (hs.sublist ((List.sublist_cons_self y P₂).append_left P₁))
      (List.pairwise_cons.mp hs').2 hr⟩

/-- **Paths split** along concatenated programs. -/
theorem spath_split :
    ∀ (P P' : List (L × Op Q)) (w w'' : (Q → F2) × (Q → F2)),
      SPath β h p A (P ++ P') w w'' F → ∃ w', SPath β h p A P w w' F ∧ SPath β h p A P' w' w'' F
  | [], _, w, _, hP => ⟨w, rfl, hP⟩
  | y :: P, P', w, w'', hP => by
    rw [List.cons_append, spath_cons_iff] at hP
    obtain ⟨w₁, hy, hr⟩ := hP
    obtain ⟨w', h1, h2⟩ := spath_split P P' w₁ w'' hr
    exact ⟨w', spath_cons_iff.mpr ⟨w₁, hy, h1⟩, h2⟩

/-- **The bits on a qubit vanish after a stretch whose locations on it are all avoided**, if they
vanish before it or some location of the stretch acts on the qubit. -/
theorem spath_zero_of_avoid (q : Q) :
    ∀ (P : List (L × Op Q)) (w w' : (Q → F2) × (Q → F2)), SPath β h p A P w w' F →
      (∀ y ∈ P, q ∈ opSupp y.2 → y.1 ∈ A) → ((w.1 q = 0 ∧ w.2 q = 0) ∨ ∃ y ∈ P, q ∈ opSupp y.2) →
      w'.1 q = 0 ∧ w'.2 q = 0
  | [], w, w', hP, _, hz => by
    change w' = w at hP
    subst hP
    rcases hz with hz | ⟨y, hy, -⟩
    · exact hz
    · exact absurd hy List.not_mem_nil
  | y :: P, w, w', hP, hA, hz => by
    rw [spath_cons_iff] at hP
    obtain ⟨w₁, hy, hr⟩ := hP
    refine spath_zero_of_avoid q P w₁ w' hr (fun z hz => hA z (List.mem_cons_of_mem _ hz)) ?_
    by_cases hq : q ∈ opSupp y.2
    · have hyA := hA y List.mem_cons_self hq
      simp only [LStep, hyA, ↓reduceIte] at hy
      obtain ⟨-, hzr, rfl⟩ := hy
      exact Or.inl (hzr q hq)
    · obtain ⟨e1, e2⟩ := lstep_frame hy q hq
      rcases hz with ⟨z1, z2⟩ | ⟨z, hz, hqz⟩
      · exact Or.inl ⟨e1.trans z1, e2.trans z2⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hqz hq
        · exact Or.inr ⟨z, hz, hqz⟩

end Local


section Fill

variable {L C Q : Type} [DecidableEq L] [DecidableEq C] [DecidableEq Q]

/-- **Relabelled locations keep their steps**: a path is, with the same flips, a path along the
program with the labels `Sum.inl l`, at locations avoided only if the original ones are. -/
theorem spath_map_inl {β h p : L → Bool} (β' h' p' : C → Bool) {A : Finset (L ⊕ C)}
    {Ψ : Finset L} {Fl : L → Bool} (Fl' : C → Bool) :
    ∀ (P : List (L × Op Q)) (m m' : (Q → F2) × (Q → F2)),
      (∀ y ∈ P, Sum.inl y.1 ∈ A → y.1 ∈ Ψ) → SPath β h p Ψ P m m' Fl →
      SPath (Sum.elim β β') (Sum.elim h h') (Sum.elim p p') A
        (P.map fun x => (Sum.inl x.1, x.2)) m m' (Sum.elim Fl Fl')
  | [], _, _, _, h => h
  | y :: P, m, m', hA, h => by
    rw [List.map_cons, spath_cons_iff]
    rw [spath_cons_iff] at h
    obtain ⟨m₁, hy, hr⟩ := h
    refine ⟨m₁, ?_, spath_map_inl β' h' p' Fl' P m₁ m'
      (fun z hz => hA z (List.mem_cons_of_mem _ hz)) hr⟩
    simp only [LStep] at hy ⊢
    by_cases hΨ : y.1 ∈ Ψ
    · simp only [hΨ, ↓reduceIte] at hy
      obtain ⟨hF, hz, rfl⟩ := hy
      by_cases hyA : (Sum.inl y.1 : L ⊕ C) ∈ A
      · simp only [hyA, ↓reduceIte, Sum.elim_inl]
        exact ⟨hF, hz, trivial⟩
      · simp only [hyA, ↓reduceIte, Sum.elim_inl, hF]
        exact sstep_of_zero _ _ _ _ _ hz
    · have hyA : (Sum.inl y.1 : L ⊕ C) ∉ A := fun h' => hΨ (hA y List.mem_cons_self h')
      simp only [hΨ, hyA, ↓reduceIte, Sum.elim_inl] at hy ⊢
      exact hy

/-- **Plain waits pass any bits unchanged**, with no flip, if at the avoided waits the bits
vanish on the qubit of the wait. -/
theorem spath_waits (β : L ⊕ C → Bool) (h p : L → Bool) {A : Finset (L ⊕ C)} (Fl : L → Bool)
    (g : C → Q) :
    ∀ (cs : List C) (m : (Q → F2) × (Q → F2)),
      (∀ c ∈ cs, Sum.inr c ∈ A → m.1 (g c) = 0 ∧ m.2 (g c) = 0) →
      SPath β (Sum.elim h fun _ => false) (Sum.elim p fun _ => false) A
        (cs.map fun c => (Sum.inr c, Op.wait (g c))) m m (Sum.elim Fl fun _ => false)
  | [], _, _ => rfl
  | c :: cs, m, hA => by
    rw [List.map_cons, spath_cons_iff]
    refine ⟨m, ?_, spath_waits β h p Fl g cs m fun d hd => hA d (List.mem_cons_of_mem _ hd)⟩
    simp only [LStep]
    by_cases hc : (Sum.inr c : L ⊕ C) ∈ A
    · simp only [hc, ↓reduceIte, Sum.elim_inr]
      refine ⟨trivial, fun q hq => ?_, trivial⟩
      rw [show q = g c by simpa [opSupp] using hq]
      exact hA c List.mem_cons_self hc
    · simp only [hc, ↓reduceIte, Sum.elim_inr]
      exact ⟨rfl, rfl⟩

end Fill

section Layers

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

omit [DecidableEq L] [Fintype Q] [DecidableEq Q] in
/-- The locations of the steps `0, …, N - 1` of a schedule, step after step, are a permutation of
the program. -/
theorem perm_flatMap_filter (P : List (L × Op Q)) (τ : L → ℕ) :
    ((List.range (wsteps τ)).flatMap fun j => P.filter fun x => τ x.1 = j).Perm P := by
  classical
  rw [List.perm_iff_count]
  intro a
  have hc : ∀ j, (P.filter fun x => τ x.1 = j).count a =
      if τ a.1 = j then P.count a else 0 := by
    intro j
    split_ifs with h
    · exact List.count_filter (by simpa using h)
    · exact List.count_eq_zero.mpr fun hm => h (by simpa using (List.mem_filter.mp hm).2)
  have hs : ∀ n, ((List.range n).map fun j => if τ a.1 = j then P.count a else 0).sum =
      if τ a.1 < n then P.count a else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.sum_range_succ, ih]
      by_cases h1 : τ a.1 < n
      · simp [h1, show τ a.1 < n + 1 by omega, show τ a.1 ≠ n by omega]
      · by_cases h2 : τ a.1 = n
        · simp [h2]
        · simp [h1, h2, show ¬ τ a.1 < n + 1 by omega]
  rw [List.count_flatMap, Function.comp_def]
  simp only [hc]
  rw [hs]
  simp [lt_wsteps τ a.1]

omit [Fintype L] [DecidableEq L] [Fintype Q] in
/-- The locations of a schedule, step after step, are again ordered by the schedule. -/
theorem isSched_flatMap_filter {P : List (L × Op Q)} {τ : L → ℕ} (hτ : IsSched P τ) (N : ℕ) :
    IsSched ((List.range N).flatMap fun j => P.filter fun x => τ x.1 = j) τ := by
  unfold IsSched at hτ ⊢
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => hτ.filter _, List.pairwise_lt_range.imp fun hij x hx y hy _ => ?_⟩
  have e1 := (List.mem_filter.mp hx).2
  have e2 := (List.mem_filter.mp hy).2
  simp only [decide_eq_true_eq] at e1 e2
  omega

/-- **The waits inserted step after step**: a path of the program avoiding `Ψ`, taken in the
order of the steps `a, …, a + k - 1`, is a path of the filled program over these steps avoiding
every set of locations attributed to `Ψ`, provided the bits vanish at the start on every qubit
whose last location before the step `a` is in `Ψ`. -/
theorem spath_layers {P : List (L × Op Q)} {τ : L → ℕ} (hτ : IsSched P τ) {β h p : L → Bool}
    {Ψ : Finset L} {A : Finset (L ⊕ WCell P τ)} (hA : ∀ x ∈ A, wattr P τ x ∈ Ψ)
    {Fl : L → Bool} (w' : (Q → F2) × (Q → F2)) :
    ∀ (k a : ℕ) (m : (Q → F2) × (Q → F2)),
      (∀ q l, IsPrev P τ a q l → l ∈ Ψ → m.1 q = 0 ∧ m.2 q = 0) →
      SPath β h p Ψ ((List.range' a k).flatMap fun j => P.filter fun x => τ x.1 = j) m w' Fl →
      SPath (Sum.elim β fun _ => false) (Sum.elim h fun _ => false) (Sum.elim p fun _ => false)
        A ((List.range' a k).flatMap (wlayer P τ)) m w' (Sum.elim Fl fun _ => false)
  | 0, _, _, _, hP => hP
  | k + 1, a, m, hinv, hP => by
    rw [List.range'_succ, List.flatMap_cons] at hP ⊢
    obtain ⟨m₁, h1, h2⟩ := spath_split _ _ m w' hP
    have hinv' : ∀ q l, IsPrev P τ (a + 1) q l → l ∈ Ψ → m₁.1 q = 0 ∧ m₁.2 q = 0 := by
      intro q l hp hl
      refine spath_zero_of_avoid q _ m m₁ h1 (fun y hy hqy => ?_) ?_
      · obtain ⟨hy, hya⟩ := List.mem_filter.mp hy
        simp only [decide_eq_true_eq] at hya
        have hy' : IsPrev P τ (a + 1) q y.1 :=
          ⟨y, hy, rfl, hqy, by omega, fun z _ _ hzt => by omega⟩
        rw [IsPrev.eq hτ hy' hp]
        exact hl
      · by_cases hb : ∃ y ∈ P.filter (fun x => τ x.1 = a), q ∈ opSupp y.2
        · exact Or.inr hb
        · refine Or.inl (hinv q l ?_ hl)
          obtain ⟨x, hx, rfl, hq, hlt, hmax⟩ := hp
          refine ⟨x, hx, rfl, hq, ?_, fun z hz hqz hzt => hmax z hz hqz (by omega)⟩
          by_contra hne
          exact hb ⟨x, List.mem_filter.mpr ⟨hx, by simp only [decide_eq_true_eq]; omega⟩, hq⟩
    rw [wlayer, List.append_assoc]
    refine spath_append _ _ _ _ _ _ _ m m₁ w'
      (spath_map_inl _ _ _ _ _ m m₁ (fun y _ hyA => hA _ hyA) h1)
      (spath_append _ _ _ _ _ _ _ m₁ m₁ w' (spath_waits _ _ _ _ _ _ m₁ fun c hc hcA => ?_)
        (spath_layers hτ hA w' k (a + 1) m₁ hinv' h2))
    have hca : (c.val.1 : ℕ) = a := by simpa using (List.mem_filter.mp hc).2
    have hp := isPrev_wattr P τ c
    rw [hca] at hp
    refine hinv' _ _ ?_ (hA _ hcA)
    obtain ⟨x, hx, hxl, hq, hlt, hmax⟩ := hp
    refine ⟨x, hx, hxl, hq, by omega, fun y hy hqy hyt => ?_⟩
    by_cases hya : τ y.1 = a
    · exact absurd ⟨y, hy, hya.trans hca.symm, hqy⟩ c.property.2
    · exact hmax y hy hqy (by omega)

end Layers

section Register

variable {L Q : Type} [DecidableEq L]

/-- The register after a program, at a cell written by no measurement of the program, is the
initial one. -/
theorem foldl_qupd_of_forall (s : L → Bool) (l : L) :
    ∀ (P : List (L × Op Q)) (r : L → Bool), (∀ x ∈ P, x.1 = l → ∀ q, x.2 ≠ Op.meas q) →
      P.foldl (fun r x => qupd x.1 x.2 (s x.1) r) r l = r l
  | [], _, _ => rfl
  | x :: P, r, h => by
    rw [List.foldl_cons, foldl_qupd_of_forall s l P _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rcases x with ⟨k, op⟩
    cases op with
    | meas q =>
      have hk : l ≠ k := fun e => h _ List.mem_cons_self e.symm q rfl
      exact Function.update_of_ne hk _ _
    | _ => rfl

/-- The register after a program, at a cell written by a measurement of the program, is the value
of the cell. -/
theorem foldl_qupd_of_exists (s : L → Bool) (l : L) :
    ∀ (P : List (L × Op Q)) (r : L → Bool), (∃ x ∈ P, x.1 = l ∧ ∃ q, x.2 = Op.meas q) →
      P.foldl (fun r x => qupd x.1 x.2 (s x.1) r) r l = s l
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | x :: P, r, ⟨y, hy, hyl, q, hq⟩ => by
    rw [List.foldl_cons]
    by_cases hP : ∃ z ∈ P, z.1 = l ∧ ∃ q, z.2 = Op.meas q
    · exact foldl_qupd_of_exists s l P _ hP
    · push Not at hP
      rw [foldl_qupd_of_forall s l P _ hP]
      rcases List.mem_cons.mp hy with rfl | hy
      · rcases y with ⟨k, op⟩
        simp only at hyl hq
        subst hyl hq
        exact Function.update_self _ _ _
      · exact absurd hq (hP y hy hyl q)

end Register

variable {Out : Type}

/-- **The register of the filled circuit**, at the cells of the circuit, is the register of the
circuit. -/
theorem regRec_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (s : (wfill F τ).L → Bool)
    (l : F.L) :
    regRec (wfill F τ).prog s (Sum.inl l) = regRec F.prog (fun l => s (Sum.inl l)) l := by
  by_cases hm : ∃ y ∈ F.prog, y.1 = l ∧ ∃ q, y.2 = Op.meas q
  · obtain ⟨y, hy, rfl, hq⟩ := hm
    have e1 : regRec (wfill F τ).prog s (Sum.inl y.1) = s (Sum.inl y.1) := by
      refine foldl_qupd_of_exists s _ (wprog F.prog τ) 0 ⟨(Sum.inl y.1, y.2), ?_, rfl, hq⟩
      refine List.mem_flatMap.mpr ⟨τ y.1, List.mem_range.mpr (lt_wsteps τ y.1), ?_⟩
      exact List.mem_append_left _ (List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, by simp⟩, rfl⟩)
    have e2 : regRec F.prog (fun l => s (Sum.inl l)) y.1 = s (Sum.inl y.1) :=
      foldl_qupd_of_exists (fun l => s (Sum.inl l)) _ F.prog 0 ⟨y, hy, rfl, hq⟩
    rw [e1, e2]
  · push Not at hm
    have e2 : regRec F.prog (fun l => s (Sum.inl l)) l = false :=
      foldl_qupd_of_forall (fun l => s (Sum.inl l)) l F.prog 0 hm
    have e1 : regRec (wfill F τ).prog s (Sum.inl l) = false := by
      refine foldl_qupd_of_forall s _ (wprog F.prog τ) 0 fun x hx hxl q hq => ?_
      obtain ⟨j, -, hx⟩ := List.mem_flatMap.mp hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hm y (List.mem_filter.mp hy).1 (Sum.inl.inj hxl) q hq
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
        exact Sum.inr_ne_inl hxl
    rw [e1, e2]

/-- **Binary symplectic paths of the filled circuit**: a path of `F` avoiding `Ψ` is, with no
flip at the waits, a path of the filled circuit avoiding every set of locations attributed to
`Ψ`. -/
theorem spath_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (hτ : IsSched F.prog τ)
    {Ψ : Finset F.L} {w w' : (F.Q → F2) × (F.Q → F2)} {Fl : F.L → Bool}
    (h : SPath F.basis F.had F.ph Ψ F.prog w w' Fl) (A : Finset (wfill F τ).L)
    (hA : A.image (wattr F.prog τ) ⊆ Ψ) :
    SPath (wfill F τ).basis (wfill F τ).had (wfill F τ).ph A (wfill F τ).prog w w'
      (Sum.elim Fl fun _ => false) := by
  have hS := spath_perm τ _ F.prog w w' (perm_flatMap_filter F.prog τ).symm hτ
    (isSched_flatMap_filter hτ _) h
  rw [List.range_eq_range'] at hS
  have hA' : ∀ x ∈ A, wattr F.prog τ x ∈ Ψ := fun x hx => hA (mem_image_of_mem _ hx)
  have hL := spath_layers hτ hA' w' (wsteps τ) 0 w
    (fun _ _ hp _ => absurd hp.choose_spec.2.2.2.1 (Nat.not_lt_zero _)) hS
  rw [← List.range_eq_range'] at hL
  exact hL

/-- **Spacetime stabilizers of the filled circuit**: a spacetime stabilizer of `F` avoiding `Ψ`
gives a spacetime stabilizer of the filled circuit avoiding every set of locations attributed to
`Ψ`, with the same flips of the cells of `F`. -/
theorem stab_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (hτ : IsSched F.prog τ)
    {Ψ : Finset F.L} {V : PFrame F.L F.Q} (hV : Stab F Ψ V) (A : Finset (wfill F τ).L)
    (hA : A.image (wattr F.prog τ) ⊆ Ψ) :
    ∃ V' : PFrame (wfill F τ).L (wfill F τ).Q, Stab (wfill F τ) A V' ∧
      ∀ l : F.L, V'.flip (Sum.inl l) = V.flip l := by
  obtain ⟨U, h0, hu, hch⟩ := hV
  have hs := spath_of_achain F F.nodup hch
  rw [pauli_x_eq_zero_of_act hu h0] at hs
  have hs' := spath_wfill F τ hτ hs A hA
  let U' : PFrame (wfill F τ).L (wfill F τ).Q := ⟨0, fun _ _ => 1, ⟨0, U.pauli.z, 0⟩⟩
  obtain ⟨V', hV', -, -, hfl⟩ := exists_achain_of_spath (wfill F τ) (wfill F τ).prog U' _ _
    (wfill F τ).nodup (fun _ _ => ⟨rfl, rfl⟩) hs'
  refine ⟨V', ⟨U', ?_, fun _ _ => by simp [U'], hV'⟩, fun l => ?_⟩
  · funext p
    obtain ⟨s, x⟩ := p
    simp only [PFrame.act, PFrame.ph, U', prod_const_one, one_mul, add_zero, Matrix.mulVec,
      dotProduct, Pauli.toMatrix_apply, cfg0, mul_ite, mul_zero, ite_mul, zero_mul, Prod.mk.injEq]
    by_cases hs : s = 0 <;> by_cases hx : x = 0 <;> simp [hs, hx]
  · obtain ⟨y, hy, hyl⟩ := List.mem_map.mp ((wfill F τ).complete (Sum.inl l))
    rw [← hyl, hfl y hy, hyl]
    rfl

end QHam

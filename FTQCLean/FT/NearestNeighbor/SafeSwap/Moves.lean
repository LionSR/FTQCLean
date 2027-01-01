/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.SafeSwap.Entries

/-!
# A circuit run with safe SWAPs

Gottesman, Section 15.2.2: the replacement of the gates of a circuit `C` by gates between
neighbours, the qubits moved by safe SWAPs. The circuit `C` is given with a time step `σ j` for
every location, in the order of the list, the data qubit `d` on the wire `e₀.symm (inl d)` when it
is not being moved. A *plan* gives for every location `j` a set of wires, the SWAPs that move its
qubits together, and the SWAPs that move them back. The step `s` of `C` becomes a window of `len`
time steps, in which every location `j` with `σ j = s` runs on its set of wires its SWAPs, itself,
and its SWAPs back, and every wire that is not acted on waits. Before the first window every wire is
reset.

## Main definitions

* `HilbertMB.MemTower.Plan`, `HilbertMB.MemTower.QSpec.IsSafePlan`: the plans; the SWAPs are safe,
  they undo each other, and only the qubits of a `CNOT` are moved.
* `HilbertMB.MemTower.pads`, `HilbertMB.MemTower.QSpec.moves`, `HilbertMB.MemTower.QSpec.seg`,
  `HilbertMB.MemTower.QSpec.window`, `HilbertMB.MemTower.QSpec.safeL`: the wait locations, the
  SWAPs, the entries for one location, for one step, and for the whole circuit.
* `HilbertMB.MemTower.QSpec.ofEntries`: the circuit of a list of entries.

## Main statements

* `HilbertMB.MemTower.QSpec.pass_safeL`: **the fault runs of the circuit with safe SWAPs reach only
  what the fault runs of `C` reach**.
* `HilbertMB.MemTower.QSpec.SharpRuns.ofEntries`: **the good fault paths of `C` give good fault
  paths of the circuit with safe SWAPs**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 15.2.1 and 15.2.2.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip MemEC BlockCode Kit SafeSwap

namespace MemTower

variable {W D A : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] {n : ℕ}
  {Out : Type}

/-- **Wait locations** on the wires `V` at the `k` steps from `t` on, their faults charged to
`c`. -/
noncomputable def pads (V : Finset W) (c : W → Option (Fin (n + 2))) (t k : ℕ) :
    List (Entry W n) :=
  (List.range k).flatMap fun i => V.toList.map fun w => (QK.idle w, t + i, c w)

/-- **A plan of moves**: for every location the wires it uses, the SWAPs before it and the SWAPs
after it. -/
abbrev Plan (W : Type) (n : ℕ) : Type := Fin (n + 2) → Finset W × List (W × W) × List (W × W)

namespace QSpec

variable (C : QSpec D n Out) (σ : Fin (n + 2) → ℕ) (e₀ : W ≃ D ⊕ A) (P : Plan W n) (len : ℕ)

/-- **The entries of a list of SWAPs** from the time `t` on, the wires holding `e` after the
locations `l` of `C`, the other wires of `V` waiting. -/
noncomputable def moves (V : Finset W) (l : List (Fin (n + 2))) :
    (W ≃ D ⊕ A) → List (W × W) → ℕ → List (Entry W n)
  | _, [], _ => []
  | e, g :: r, t => swapEnt g t ((charge C l e g.1).or (charge C l e g.2)) ++
      (pads (V \ {g.1, g.2}) (charge C l ((Equiv.swap g.1 g.2).trans e)) t 3 ++
        moves V l ((Equiv.swap g.1 g.2).trans e) r (t + 3))

/-- The contents of the wires after a list of SWAPs. -/
def moved (r : List (W × W)) (e : W ≃ D ⊕ A) : W ≃ D ⊕ A := final e (r.map Sum.inl)

/-- **The entries of the location `j`** in the window that begins at `t`, after the locations `l`:
the SWAPs, the location, the SWAPs back, and wait locations up to the end of the window. -/
noncomputable def seg (j : Fin (n + 2)) (t : ℕ) (l : List (Fin (n + 2))) : List (Entry W n) :=
  C.moves (P j).1 l e₀ (P j).2.1 t ++
    (((C.kind j).at (fun d => (moved (P j).2.1 e₀).symm (Sum.inl d)) (fun d => e₀.symm (Sum.inl d)),
        t + 3 * (P j).2.1.length, some j) ::
      pads ((P j).1 \ (C.kind j).supp.image fun d => (moved (P j).2.1 e₀).symm (Sum.inl d))
        (charge C (j :: l) (moved (P j).2.1 e₀)) (t + 3 * (P j).2.1.length) 1) ++
    C.moves (P j).1 (j :: l) (moved (P j).2.1 e₀) (P j).2.2 (t + 3 * (P j).2.1.length + 1) ++
    pads (P j).1 (charge C (j :: l) e₀)
      (t + 3 * (P j).2.1.length + 1 + 3 * (P j).2.2.length)
      (len - (3 * (P j).2.1.length + 1 + 3 * (P j).2.2.length))

/-- The entries of the locations `js` in one window, after the locations `l`. -/
noncomputable def segs (t : ℕ) : List (Fin (n + 2)) → List (Fin (n + 2)) → List (Entry W n)
  | _, [] => []
  | l, j :: js => C.seg e₀ P len j t l ++ segs t (j :: l) js

/-- The locations of the steps before `s`, the last one first. -/
def doneAt (s : ℕ) : List (Fin (n + 2)) :=
  ((List.finRange (n + 2)).filter fun j => σ j < s).reverse

/-- The wires used by the locations of the step `s`. -/
def used (s : ℕ) : Finset W := univ.filter fun w => ∃ j, σ j = s ∧ w ∈ (P j).1

/-- **The window of the step `s`**: its locations, and wait locations on the wires that they do not
use. -/
noncomputable def window (s : ℕ) : List (Entry W n) :=
  C.segs e₀ P len (1 + len * s) (doneAt σ s) ((List.finRange (n + 2)).filter fun j => σ j = s) ++
    pads (univ \ used σ P s) (charge C (doneAt σ (s + 1)) e₀) (1 + len * s) len

/-- **The entries of the circuit with safe SWAPs**: resets, and the windows of the steps before
`T`. -/
noncomputable def safeL (T : ℕ) : List (Entry W n) :=
  ((univ : Finset W).toList.map fun w => (QK.prep w, 0, none)) ++
    (List.range T).flatMap (C.window σ e₀ P len)

/-- **A safe plan**: the SWAPs are between distinct wires and safe, those after a location undo
those before it, and only the qubits of a `CNOT` are moved. -/
def IsSafePlan : Prop :=
  ∀ j, SafeFrom e₀ ((P j).2.1.map Sum.inl) ∧
    SafeFrom (moved (P j).2.1 e₀) ((P j).2.2.map Sum.inl) ∧
    moved (P j).2.2 (moved (P j).2.1 e₀) = e₀ ∧ (∀ g ∈ (P j).2.1 ++ (P j).2.2, g.1 ≠ g.2) ∧
    ((∀ a b, C.kind j ≠ .cx a b) → (P j).2.1 = [])

variable {C σ e₀ P len} {Ω : Finset (Fin (n + 2))} {hm : D → W} {e : W ≃ D ⊕ A}
  {l : List (Fin (n + 2))}

/-! ### The runs -/

theorem pass_pads (V : Finset W) (t k : ℕ) :
    C.Pass Ω hm (pads V (charge C l e) t k) e l e l := by
  refine Pass.flatMap fun i _ => ?_
  have h : (V.toList.map fun w => ((QK.idle w, t + i, charge C l e w) : Entry W n)) =
      V.toList.flatMap fun w => [(QK.idle w, t + i, charge C l e w)] := by
    rw [List.map_eq_flatMap]
  rw [h]
  exact Pass.flatMap fun w _ => pass_wait w _

/-- **Safe SWAPs move the contents and do nothing else.** -/
theorem pass_moves (V : Finset W) : ∀ {r : List (W × W)} {e : W ≃ D ⊕ A} (t : ℕ),
    SafeFrom e (r.map Sum.inl) → (∀ g ∈ r, g.1 ≠ g.2) →
      C.Pass Ω hm (C.moves V l e r t) e l (moved r e) l
  | [], _, _, _, _ => Pass.nil
  | g :: r, e, t, h, hne => by
    have hg := hne g List.mem_cons_self
    refine (pass_swapEnt hg (h.1.resolve_left hg) t).append ((pass_pads _ t 3).append ?_)
    exact pass_moves V (t + 3) h.2 fun g' hg' => hne g' (List.mem_cons_of_mem _ hg')

variable [Finite A]

/-- **The entries of a location do what the location does.** -/
theorem pass_seg (hP : C.IsSafePlan e₀ P) (j : Fin (n + 2)) (t : ℕ) :
    C.Pass Ω (fun d => e₀.symm (Sum.inl d)) (C.seg e₀ P len j t l) e₀ l e₀ (j :: l) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP j
  have hg : C.Pass Ω (fun d => e₀.symm (Sum.inl d))
      [((C.kind j).at (fun d => (moved (P j).2.1 e₀).symm (Sum.inl d))
        (fun d => e₀.symm (Sum.inl d)), t + 3 * (P j).2.1.length, some j)]
      (moved (P j).2.1 e₀) l (moved (P j).2.1 e₀) (j :: l) :=
    pass_gate (e₀.symm.injective.comp Sum.inl_injective) (fun hw q _ => by
      rw [h5 fun a b hab => ?_]
      · rfl
      · rw [hab] at hw
        exact hw.ne_empty rfl) _
  have h6 := pass_moves (C := C) (Ω := Ω) (hm := fun d => e₀.symm (Sum.inl d)) (l := j :: l)
    (P j).1 (t + 3 * (P j).2.1.length + 1) h2 fun g hg => h4 g (List.mem_append_right _ hg)
  rw [h3] at h6
  exact (((pass_moves _ t h1 fun g hg => h4 g (List.mem_append_left _ hg)).append
    (hg.append (pass_pads _ _ 1))).append h6).append (pass_pads _ _ _)

theorem pass_segs (hP : C.IsSafePlan e₀ P) (t : ℕ) : ∀ (js l : List (Fin (n + 2))),
    C.Pass Ω (fun d => e₀.symm (Sum.inl d)) (C.segs e₀ P len t l js) e₀ l e₀ (js.reverse ++ l)
  | [], _ => Pass.nil
  | j :: js, l => by
    rw [List.reverse_cons, List.append_assoc]
    exact (pass_seg hP j t).append (pass_segs hP t js (j :: l))

omit [Finite A] [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] in
/-- In a list in order of time the locations before `s + 1` are those before `s` followed by those
at `s`. -/
theorem filter_lt_succ {σ : Fin (n + 2) → ℕ} (s : ℕ) : ∀ {l : List (Fin (n + 2))},
    l.Pairwise (fun i j => σ i ≤ σ j) → (l.filter fun j => σ j < s + 1) =
      (l.filter fun j => σ j < s) ++ l.filter fun j => σ j = s
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have ih := filter_lt_succ s h2
    rcases lt_trichotomy (σ a) s with ha | ha | ha
    · rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_pos (by simp; omega),
        List.filter_cons_of_neg (by simp; omega), ih, List.cons_append]
    · have h3 : (l.filter fun j => σ j < s) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have := h1 b hb
        simp
        omega
      rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_neg (by simp; omega),
        List.filter_cons_of_pos (by simp; omega), ih, h3, List.nil_append, List.nil_append]
    · rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega),
        List.filter_cons_of_neg (by simp; omega), ih]

theorem doneAt_succ (hσ : Monotone σ) (s : ℕ) :
    doneAt σ (s + 1) = ((List.finRange (n + 2)).filter fun j => σ j = s).reverse ++ doneAt σ s := by
  have h : (List.finRange (n + 2)).Pairwise fun i j => σ i ≤ σ j :=
    (List.pairwise_lt_finRange _).imp fun hij => hσ hij.le
  rw [doneAt, doneAt, filter_lt_succ s h, List.reverse_append]

theorem doneAt_zero : doneAt σ 0 = [] := by
  simp [doneAt]

theorem doneAt_of_lt {T : ℕ} (hT : ∀ j, σ j < T) :
    doneAt σ T = (List.finRange (n + 2)).reverse := by
  rw [doneAt, List.filter_eq_self.2 fun j _ => by simpa using hT j]

/-- **The fault runs of the circuit with safe SWAPs reach only what those of `C` reach.** -/
theorem pass_safeL (hP : C.IsSafePlan e₀ P) (hσ : Monotone σ) {T : ℕ} (hT : ∀ j, σ j < T) :
    C.Pass Ω (fun d => e₀.symm (Sum.inl d)) (C.safeL σ e₀ P len T) e₀ [] e₀
      (List.finRange (n + 2)).reverse := by
  have h1 : C.Pass Ω (fun d => e₀.symm (Sum.inl d))
      ((univ : Finset W).toList.map fun w => ((QK.prep w, 0, none) : Entry W n))
      e₀ [] e₀ [] := by
    have h : ((univ : Finset W).toList.map fun w => ((QK.prep w, 0, none) : Entry W n)) =
        (univ : Finset W).toList.flatMap fun w => [(QK.prep w, 0, none)] := by
      rw [List.map_eq_flatMap]
    rw [h]
    exact Pass.flatMap fun w _ => pass_nil rfl 0 none
  have h2 : ∀ T, C.Pass Ω (fun d => e₀.symm (Sum.inl d))
      ((List.range T).flatMap (C.window σ e₀ P len)) e₀ [] e₀ (doneAt σ T) := by
    intro T
    induction T with
    | zero =>
      rw [doneAt_zero]
      exact Pass.nil
    | succ T ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine ih.append ((pass_segs hP _ _ _).append ?_)
      rw [← doneAt_succ hσ]
      exact pass_pads _ _ _
  rw [← doneAt_of_lt hT]
  exact h1.append (h2 T)

/-! ### The circuit of a list of entries -/

variable {n' : ℕ}

/-- **The circuit of a list of entries**, on the input `|0…0⟩`. -/
def ofEntries (L : List (Entry W n)) (hL : L.length = n' + 2) (hv : ∀ x ∈ L, x.1.Valid)
    (read : (W → F2) → (W → F2) → Out) : QSpec W n' Out where
  kind i := (L.get (i.cast hL.symm)).1
  valid i := hv _ (L.get_mem _)
  input := Pi.single 0 1
  input_norm := by simp [dotProduct, Pi.single_apply]
  read := read

/-- **The locations charged with the faults** of a fault path of a list of entries. -/
def badOf (L : List (Entry W n)) (hL : L.length = n' + 2) (Φ : Finset (Fin (n' + 2))) :
    Finset (Fin (n + 2)) :=
  univ.filter fun y => ∃ i ∈ Φ, (L.get (i.cast hL.symm)).2.2 = some y

variable [DecidableEq Out]

/-- **The good fault paths of `C` give good fault paths of a circuit whose fault runs reach only
what those of `C` reach.** -/
theorem SharpRuns.ofEntries {L : List (Entry W n)} (hL : L.length = n' + 2)
    (hv : ∀ x ∈ L, x.1.Valid) (hC : C.ResetFirst)
    (hP : ∀ Ω, C.Pass Ω (fun d => e₀.symm (Sum.inl d)) L e₀ [] e₀ (List.finRange (n + 2)).reverse)
    {𝒢 : Set (Finset (Fin (n + 2)))} {τ : Out → ℝ} (h : C.SharpRuns 𝒢 τ) :
    (QSpec.ofEntries L hL hv fun m x => C.read (fun d => m (e₀.symm (Sum.inl d)))
      fun d => x (e₀.symm (Sum.inl d))).SharpRuns {Φ | badOf L hL Φ ∈ 𝒢} τ := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨E, hE, hr⟩ := h
  refine ⟨fun m => slc e₀ (E fun d => m (e₀.symm (Sum.inl d))), fun m v hv' v' hv'' o => ?_,
    fun Φ hΦ => ?_⟩
  · have key : ∀ f : (W → F2) → ℂ, ∑ x, f x =
        ∑ z : A → F2, ∑ y : D → F2, f ((contents e₀).symm (y, z)) := by
      intro f
      rw [← (contents e₀).symm.sum_comp, Fintype.sum_prod_type_right]
    have hd : ∀ (y : D → F2) (z : A → F2),
        (fun d => (contents e₀).symm (y, z) (e₀.symm (Sum.inl d))) = y := by
      intro y z
      funext d
      rw [contents_symm_apply, Equiv.apply_symm_apply, Sum.elim_inl]
    rw [sum_filter, key, key, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    have h1 := hE _ _ (hv' z) _ (hv'' z) o
    rw [← h1, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    change (if C.read _ (fun d => (contents e₀).symm (y, z) (e₀.symm (Sum.inl d))) = o
      then _ else _) = _
    rw [hd]
  · set S := QSpec.ofEntries L hL hv fun m x => C.read (fun d => m (e₀.symm (Sum.inl d)))
      fun d => x (e₀.symm (Sum.inl d)) with hS
    intro oo N hN
    have hLe : L = (List.finRange (n' + 2)).map fun i => L.get (i.cast hL.symm) := by
      refine List.ext_getElem (by simp [hL]) fun i h1 h2 => ?_
      simp
    have hf : List.Forall₂ (StepOf (badOf L hL Φ)) L (S.steps Φ oo) := by
      rw [steps]
      conv_lhs => rw [hLe]
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro i _
      refine ⟨rfl, fun hi y hy => ?_, QOp.canShow_bit _ _⟩
      exact mem_filter.2 ⟨mem_univ _, i, hi, hy⟩
    have h1 : S.input ∈ slc e₀ (C.reach (badOf L hL Φ) [] fun _ => 0) := by
      have h0 : C.reach (badOf L hL Φ) [] (fun _ => 0) = ⊤ := ite_eq_left rfl
      rw [h0, slc_top]
      exact Submodule.mem_top
    exact slc_mono e₀ (reach_le hC (hr _ hΦ) _) (hP _ _ hf 0 _ h1 N hN)

end QSpec

end MemTower

end HilbertMB

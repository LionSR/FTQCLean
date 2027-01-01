/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.BlossomImpl.Outer

/-!
# Edmonds' algorithm with explicit data structures: growing the tree

Subroutine 17.5, case 2, of Gottesman's Algorithm 17.6 (*Surviving as a Quantum Computer in a
Classical World*, 2026 draft, §17.2.2): a tight edge `uv` from an outer vertex to a vertex `v`
of an unlabelled node `Y`, whose node is matched to the node `Z` of `d` by the edge `c₀d`, makes
`Y` inner and `Z` outer. `Edmonds.Blossom.Impl.grow` does this on the arrays, and
`Edmonds.Blossom.Impl.grow_spec` proves it is the step `Edmonds.Blossom.Step.grow` and keeps the
invariants.
-/

namespace Edmonds

namespace Blossom

namespace Impl

open Finset

variable {V : Type} [DecidableEq V] (E : Finset (Sym2 V)) (w : Sym2 V → ℚ) (vs : List V)

/-- The tree after growing along `uv` and `c₀d`, before the slack arrays are updated. -/
def growBase (c : Conc V) (u v c0 d : V) : Conc V :=
  { c with
    O := insert (c.top d) c.O
    I := insert (c.top v) c.I
    par := Function.update (Function.update c.par (c.top v) (u, v)) (c.top d) (c0, d) }

/-- The new outer vertices: those of the node of `d`. -/
def growU (c : Conc V) (d : V) : List V := vs.filter fun a => c.top a = c.top d

/-- Growing the tree (Subroutine 17.5, case 2). -/
def grow (c : Conc V) (u v c0 d : V) : Conc V :=
  addOuter E w c (growBase c u v c0 d) vs (growU vs c d) fun _ _ => none

variable [Fintype V] {E w vs}

/-- **Growing the tree.** On a state with the invariants and an admissible tree, a tight edge
`uv` found by the slack array of an unlabelled vertex `v`, and a matched edge `c₀d` leaving the
node of `v`, the arrays after `grow` represent the step `Edmonds.Blossom.Step.grow`, keep the
invariants, and make the vertices of the node of `d` outer. -/
theorem grow_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {u v c0 d : V}
    (hvO : c.top v ∉ c.O) (hvI : c.top v ∉ c.I) (hb2 : c.best2 v = some u)
    (hsl : c.slk w u v = 0) (hc0 : c.top c0 = c.top v) (hd : c.mate c0 = some d)
    (hdY : c.top d ≠ c.top v) :
    Rel E w (grow E w vs c u v c0 d) ∧ Step E w c.abs (grow E w vs c u v c0 d).abs ∧
      outN (grow E w vs c u v c0 d).abs + (growU vs c d).length = outN c.abs := by
  have hO : c.O.Nonempty := ⟨_, hr⟩
  have hS := hR.slack hO
  obtain ⟨huv, huO⟩ := (hS.best2 v hvO).mem hb2
  obtain ⟨rk, hT⟩ := hR.tree hO
  have hXY : c.top u ≠ c.top v := fun h => hvO (h ▸ huO)
  have hYZ : c.top v ≠ c.top d := Ne.symm hdY
  have hc0d : c.top c0 ≠ c.top d := by rw [hc0]; exact hYZ
  have hZO : c.top d ∉ c.O := fun h => hvI (hc0 ▸ (hR.lab_of_mate (hR.mate_symm _ _ hd)
    (Ne.symm hc0d)).1 h)
  have hZI : c.top d ∉ c.I := fun h => hvO (hc0 ▸ (hR.lab_of_mate (hR.mate_symm _ _ hd)
    (Ne.symm hc0d)).2 h)
  have hXZ : c.top u ≠ c.top d := fun h => hZO (h ▸ huO)
  have htight : Tight w c.abs s(u, v) := (hR.tight_iff hXY).mpr hsl
  have hstep : Step E w c.abs (grow E w vs c u v c0 d).abs :=
    Step.grow (hR.valid hr hxr) huO (hR.top_mem_S v) hvO hvI (hR.mem_top u) (hR.mem_top v) huv
      htight (hR.top_mem_S d) (hc0 ▸ hR.mem_top c0) (hR.mem_top d) hYZ (hR.mk_mem_M.mpr hd)
  have hinv' := hstep.inv hE hR.inv
  -- the new labels
  have H1 : ∀ a, c.top a ∈ insert (c.top d) c.O ↔ c.top a ∈ c.O ∨ a ∈ growU vs c d := by
    intro a
    simp only [mem_insert, growU, List.mem_filter, hvs, true_and, decide_eq_true_eq]
    tauto
  have H2 : ∀ a ∈ growU vs c d, c.top a ∉ c.O := by
    intro a ha
    simp only [growU, List.mem_filter, decide_eq_true_eq] at ha
    rw [ha.2]; exact hZO
  have hslack : SlackOK E w (grow E w vs c u v c0 d) := by
    refine slackOK_addOuter hvs rfl H1 H2 (fun X _ _ a => Iff.rfl) ?_ hS
    intro X' hX' hX'O v' _ _ _
    have : X' = c.top d := (mem_insert.mp hX').resolve_right hX'O
    subst this
    refine fun a ⟨_, ha, haU⟩ => haU ?_
    simp only [growU, List.mem_filter, hvs, true_and, decide_eq_true_eq]
    exact ha
  -- the tree
  have hpar : ∀ W, (grow E w vs c u v c0 d).par W =
      if W = c.top d then (c0, d) else if W = c.top v then (u, v) else c.par W := by
    intro W
    change Function.update (Function.update c.par (c.top v) (u, v)) (c.top d) (c0, d) W = _
    by_cases h1 : W = c.top d
    · subst h1; simp
    · by_cases h2 : W = c.top v
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hlab : ∀ W, (W ∈ insert (c.top d) c.O ∨ W ∈ insert (c.top v) c.I) ↔
      W = c.top d ∨ W = c.top v ∨ W ∈ c.O ∨ W ∈ c.I := by
    intro W; simp only [mem_insert]; tauto
  have hrkX : ∀ W, W ∈ c.O ∨ W ∈ c.I → W ≠ c.top v ∧ W ≠ c.top d := by
    intro W hW
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [h] at hW
    · rcases hW with h' | h'
      · exact hvO h'
      · exact hvI h'
    · rcases hW with h' | h'
      · exact hZO h'
      · exact hZI h'
  set rk' := Function.update (Function.update rk (c.top v) (rk (c.top u) + 1)) (c.top d)
    (rk (c.top u) + 2) with hrk'
  have hrkZ : rk' (c.top d) = rk (c.top u) + 2 := by simp [hrk']
  have hrkY : rk' (c.top v) = rk (c.top u) + 1 := by simp [hrk', hYZ]
  have hrkO : ∀ W, W ∈ c.O ∨ W ∈ c.I → rk' W = rk W := fun W hW => by
    simp [hrk', (hrkX W hW).1, (hrkX W hW).2]
  have htree : TreeOK E w (grow E w vs c u v c0 d) rk' := by
    refine ⟨mem_insert_of_mem hT.root, fun W hW hWr => ?_, fun W hW hWr => ?_,
      fun W hW hWr => ?_, fun W hW hWr => ?_, fun W hW hWr => ?_, fun W hW hWr => ?_,
      fun W hW => ?_⟩
    · rw [hpar]
      rcases (hlab W).mp hW with rfl | rfl | hW'
      · rw [ite_eq_left rfl]; exact hR.mem_top d
      · rw [ite_eq_right hYZ, ite_eq_left rfl]; exact hR.mem_top v
      · rw [ite_eq_right (hrkX W hW').2, ite_eq_right (hrkX W hW').1]; exact hT.mem W hW' hWr
    · change c.top ((grow E w vs c u v c0 d).par W).1 ∈ insert (c.top d) c.O ∨
        c.top ((grow E w vs c u v c0 d).par W).1 ∈ insert (c.top v) c.I
      rw [hlab, hpar]
      rcases (hlab W).mp hW with rfl | rfl | hW'
      · rw [ite_eq_left rfl]; exact Or.inr (Or.inl hc0)
      · rw [ite_eq_right hYZ, ite_eq_left rfl]; exact Or.inr (Or.inr (Or.inl huO))
      · rw [ite_eq_right (hrkX W hW').2, ite_eq_right (hrkX W hW').1]
        exact Or.inr (Or.inr (hT.lab W hW' hWr))
    · change rk' (c.top ((grow E w vs c u v c0 d).par W).1) < rk' W
      rw [hpar]
      rcases (hlab W).mp hW with rfl | rfl | hW'
      · rw [ite_eq_left rfl, hrkZ]; dsimp only; rw [hc0, hrkY]; omega
      · rw [ite_eq_right hYZ, ite_eq_left rfl, hrkY]; dsimp only
        rw [hrkO _ (Or.inl huO)]; omega
      · rw [ite_eq_right (hrkX W hW').2, ite_eq_right (hrkX W hW').1, hrkO W hW',
          hrkO _ (hT.lab W hW' hWr)]
        exact hT.rank W hW' hWr
    · rw [hpar]
      rcases (hlab W).mp hW with rfl | rfl | hW'
      · rw [ite_eq_left rfl]; exact hR.edge_of_mate hd
      · rw [ite_eq_right hYZ, ite_eq_left rfl]; exact huv
      · rw [ite_eq_right (hrkX W hW').2, ite_eq_right (hrkX W hW').1]; exact hT.edge W hW' hWr
    · change c.x ((grow E w vs c u v c0 d).par W).1 + c.x ((grow E w vs c u v c0 d).par W).2 =
        w s(((grow E w vs c u v c0 d).par W).1, ((grow E w vs c u v c0 d).par W).2)
      rw [hpar]
      rcases (hlab W).mp hW with rfl | rfl | hW'
      · have := hR.slk_of_mate hd hc0d
        rw [ite_eq_left rfl]; unfold Conc.slk at this; dsimp only; linarith
      · rw [ite_eq_right hYZ, ite_eq_left rfl]; unfold Conc.slk at hsl; dsimp only; linarith
      · rw [ite_eq_right (hrkX W hW').2, ite_eq_right (hrkX W hW').1]; exact hT.tight W hW' hWr
    · change c.top ((grow E w vs c u v c0 d).par W).1 ∈ insert (c.top v) c.I ∧
        c.mate ((grow E w vs c u v c0 d).par W).2 = some ((grow E w vs c u v c0 d).par W).1
      rw [hpar]
      rcases mem_insert.mp hW with rfl | hW'
      · rw [ite_eq_left rfl]; exact ⟨mem_insert.mpr (Or.inl hc0), hR.mate_symm _ _ hd⟩
      · rw [ite_eq_right (hrkX W (Or.inl hW')).2, ite_eq_right (hrkX W (Or.inl hW')).1]
        exact ⟨mem_insert_of_mem (hT.outer W hW' hWr).1, (hT.outer W hW' hWr).2⟩
    · change c.top ((grow E w vs c u v c0 d).par W).1 ∈ insert (c.top d) c.O ∧
        c.mate ((grow E w vs c u v c0 d).par W).2 ≠ some ((grow E w vs c u v c0 d).par W).1
      rw [hpar]
      rcases mem_insert.mp hW with rfl | hW'
      · rw [ite_eq_right hYZ, ite_eq_left rfl]
        refine ⟨mem_insert_of_mem huO, fun h => ?_⟩
        exact hvI ((hR.lab_of_mate (hR.mate_symm _ _ h) hXY).1 huO)
      · rw [ite_eq_right (hrkX W (Or.inr hW')).2, ite_eq_right (hrkX W (Or.inr hW')).1]
        exact ⟨mem_insert_of_mem (hT.inner W hW').1, (hT.inner W hW').2⟩
  have hRel : Rel E w (grow E w vs c u v c0 d) :=
    ⟨hinv', hR.mate_symm, ⟨hR.stack.mem, hR.stack.chain⟩, fun _ => ⟨_, htree⟩, fun _ => hslack⟩
  exact ⟨hRel, hstep, outN_add (hnd.filter _) (fun _ => hR.mem_Overt)
    (fun _ => hRel.mem_Overt) H1 H2⟩

/-! ### Growing with its operation count -/

section Costed

open Costed

variable (E w vs)

omit [Fintype V] in
/-- `grow` with its operation count: two reads, two label writes and two parent writes, a pass
over the vertices for the new outer vertices, and `addOuterC` with the new outer node `{c.top d}`.
-/
def growC (c : Conc V) (u v c0 d : V) : Costed (Conc V) := do
  let td ← op (c.top d)
  let tv ← op (c.top v)
  let O' ← op (insert td c.O)
  let I' ← op (insert tv c.I)
  let p1 ← op (Function.update c.par tv (u, v))
  let p2 ← op (Function.update p1 td (c0, d))
  let Ul ← filterC (nodeTestC c td) vs
  addOuterC E w c { c with O := O', I := I', par := p2 } vs Ul {td} fun _ _ => op none

variable {E w vs}

theorem top_notMem_O_of_mate {c : Conc V} (hR : Rel E w c) {v c0 d : V} (hvI : c.top v ∉ c.I)
    (hc0 : c.top c0 = c.top v) (hd : c.mate c0 = some d) (hdY : c.top d ≠ c.top v) :
    c.top d ∉ c.O := fun h =>
  hvI (hc0 ▸ (hR.lab_of_mate (hR.mate_symm _ _ hd) (by rw [hc0]; exact hdY)).1 h)

omit [Fintype V] in
theorem growC_val {c : Conc V} {u v c0 d : V} (hZO : c.top d ∉ c.O) :
    (growC E w vs c u v c0 d).val = grow E w vs c u v c0 d := by
  simp only [growC, bind_val, op_val, filterC_val]
  rw [addOuterC_val (base := fun _ _ => none) _ fun _ _ => rfl]
  · rfl
  · ext X
    simp only [mem_singleton, mem_sdiff, mem_insert]
    constructor
    · rintro rfl; exact ⟨Or.inl rfl, hZO⟩
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'

omit [Fintype V] in
theorem growC_cost_le {c : Conc V} {u v c0 d : V} {n : ℕ} (hn : vs.length = n) (h1 : 1 ≤ n)
    (hO : c.O.card ≤ n) :
    (growC E w vs c u v c0 d).cost ≤ 200 * n * ((growU vs c d).length + 1) := by
  have hU : (filterC (nodeTestC c (c.top d)) vs).val = growU vs c d := rfl
  have e1 := filterC_cost_le (nodeTestC c (c.top d)) (l := vs) (k := 2) fun a _ =>
    (nodeTestC_cost (c := c) (c.top d) a).le
  have e2 := addOuterC_cost_le (E := E) (w := w) (c := c) (vs := vs)
    (c1 := { c with
      O := insert (c.top d) c.O, I := insert (c.top v) c.I,
      par := Function.update (Function.update c.par (c.top v) (u, v)) (c.top d) (c0, d) })
    (Ul := (filterC (nodeTestC c (c.top d)) vs).val) (N := {c.top d})
    (baseC := fun _ _ => op none) (u := (growU vs c d).length) (k := 1) (kb := 1) hn
    (le_of_eq (by rw [hU])) hO (by simp) fun _ _ => le_refl 1
  simp only [growC, bind_cost, op_cost, op_val]
  rw [hn] at e1
  have f : (growU vs c d).length ≤ n * (growU vs c d).length := Nat.le_mul_of_pos_left _ h1
  linarith

end Costed

end Impl

end Blossom

end Edmonds

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Automaton

/-!
# The local rule and the memory of the union-find automaton

The half-edges at every vertex are numbered by a finite set of
*ports*. `code` lists what the processor at `v` stores: its input, its label, the port its pointer
uses, two parities, and for every port the two halves of the edge and the output on it.

* `code_run_succ`: the code of `v` after step `n + 1` is determined by the codes of `v` and its
  neighbours after step `n`. So the automaton has a rule of radius one on the codes.
* `card_code`: the number of codes; its logarithm is `2 log₂ |V|` plus a constant that depends only
  on the number of ports.
-/

open Finset Peeling

namespace UnionFind.Automaton

open ClusterAutomaton

variable {V E Port : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O] {num : V → ℕ}
variable {σ σ' : V → F2}

/-- **One step is local**: if two states agree at `v` and at all neighbours, and the inputs agree
at `v`, the states after one step agree at `v`. -/
theorem same_step {v : V} (hσ : σ v = σ' v) (i : Instr) {s s' : Machine V E}
    (hS : Same ends v s s') (hN : ∀ h, endOf ends h = v → Same ends (endOf ends (mirror h)) s s')
    (hp : ∀ h, s'.cell.par v = some h → endOf ends h = v) :
    Same ends v (step ends O num σ ∅ i s) (step ends O num σ' ∅ i s') := by
  cases i with
  | rest => exact hS
  | save =>
    refine ⟨rfl, rfl, rfl, rfl, fun h _ => ⟨Iff.rfl, Iff.rfl⟩, fun h hh => ?_⟩
    have h1 := hN h hh
    obtain ⟨e, b⟩ := h
    change corr ends s.cell e = corr ends s'.cell e
    unfold corr
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : c = b
    · subst hc; rw [hh, hS.par, hS.y]
    · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
      have h2 : s.cell.par (endOf ends (e, !b)) = s'.cell.par (endOf ends (e, !b)) := h1.par
      have h3 : s.cell.y (endOf ends (e, !b)) = s'.cell.y (endOf ends (e, !b)) := h1.y
      rw [h2, h3]
  | grow =>
    refine ⟨hS.lab, hS.par, hS.y, hS.act, fun h hh => ?_, hS.out⟩
    obtain ⟨h1, h2⟩ := hS.half h hh
    have h3 := (hN h hh).act
    have h4 := hS.act
    change (h ∈ growHalf ends s.cell.act s.half ↔ h ∈ growHalf ends s'.cell.act s'.half) ∧
      (mirror h ∈ growHalf ends s.cell.act s.half ↔ mirror h ∈ growHalf ends s'.cell.act s'.half)
    simp only [growHalf, mem_filter, mem_univ, true_and, mirror_mirror, h1, h2, h3, hh, h4]
  | comm =>
    have hlinks : links ends (grownEdges s.half) v = links ends (grownEdges s'.half) v := by
      ext h
      rw [mem_links, mem_links]
      refine and_congr_left fun hh => ?_
      rw [mem_grownEdges_half, mem_grownEdges_half, (hS.half h hh).1, (hS.half h hh).2]
    refine ⟨?_, ?_, ?_, ?_, hS.half, hS.out⟩
    · change newLab ends O num _ s.cell.lab v = newLab ends O num _ s'.cell.lab v
      unfold newLab
      congr 2
      rw [hlinks]
      exact image_congr fun h hh => by rw [(hN h (mem_links.1 hh).2).lab]
    · change newPar ends O num _ s.cell.lab v = newPar ends O num _ s'.cell.lab v
      unfold newPar
      rw [hlinks, hS.lab]
      congr 2
      exact filter_congr fun h hh => by rw [(hN h (mem_links.1 hh).2).lab]
    · change newY ends O σ s.cell.par s.cell.y v = newY ends O σ' s'.cell.par s'.cell.y v
      unfold newY
      rw [hσ, sum_filter, sum_filter]
      congr 2
      refine sum_congr rfl fun h _ => ?_
      by_cases hh : endOf ends h = v
      · rw [(hN h hh).par, (hN h hh).y]
      · simp [hh]
    · change newAct ends O s.cell.par s.cell.y s.cell.act v =
        newAct ends O s'.cell.par s'.cell.y s'.cell.act v
      unfold newAct
      rw [hS.par, hS.y]
      cases hpar : s'.cell.par v with
      | none => rfl
      | some h => simp only [(hN h (hp h hpar)).act]

/-! ### Codes -/

/-- What a processor stores if the graph has `N` vertices: input, label, pointer, the parities `y`
and `act`, and for every port the two halves and the output of the edge. -/
abbrev Code (N : ℕ) (Port : Type*) : Type _ :=
  F2 × Fin (N * (N + 1) + 1) × Option Port × F2 × F2 × (Port → Bool × Bool) × (Port → F2)

instance (N : ℕ) [Fintype Port] [DecidableEq Port] : Fintype (Code N Port) :=
  inferInstanceAs (Fintype (F2 × Fin (N * (N + 1) + 1) × Option Port × F2 × F2 ×
    (Port → Bool × Bool) × (Port → F2)))

variable (ends) in
open Classical in
/-- The code of the state `s` at `v`; `port v` numbers the half-edges at `v`. -/
noncomputable def code (port : V → Port → E × Bool) (σ : V → F2) (s : Machine V E) (v : V) :
    Code (Fintype.card V) Port :=
  (σ v, Fin.ofNat _ (s.cell.lab v),
    if h : ∃ p, s.cell.par v = some (port v p) then some h.choose else none,
    s.cell.y v, s.cell.act v,
    fun p => (decide (port v p ∈ s.half), decide (mirror (port v p) ∈ s.half)),
    fun p => s.out (port v p).1)

omit [Fintype E] [DecidableEq V] in
/-- States with the same code at `v` agree at `v`. -/
theorem same_of_code {port : V → Port → E × Bool}
    (hport : ∀ v h, endOf ends h = v → ∃ p, port v p = h) {s s' : Machine V E} {v : V}
    (h : code port σ s v = code port σ' s' v)
    (hl : s.cell.lab v ≤ Fintype.card V * (Fintype.card V + 1))
    (hl' : s'.cell.lab v ≤ Fintype.card V * (Fintype.card V + 1))
    (hp : ∀ h, s.cell.par v = some h → endOf ends h = v)
    (hp' : ∀ h, s'.cell.par v = some h → endOf ends h = v) :
    σ v = σ' v ∧ Same ends v s s' := by
  simp only [code, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, ?_, ?_, h4, h5, fun g hg => ?_, fun g hg => ?_⟩
  · have := congrArg Fin.val h2
    simp only [Fin.val_ofNat] at this
    rwa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hl), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hl')] at this
  · split_ifs at h3 with ha hb hb
    · rw [ha.choose_spec, hb.choose_spec, Option.some.inj h3]
    · cases hs : s.cell.par v with
      | some g =>
        obtain ⟨p, rfl⟩ := hport v g (hp g hs)
        exact absurd ⟨p, hs⟩ ha
      | none =>
        cases hs' : s'.cell.par v with
        | none => rfl
        | some g =>
          obtain ⟨p, rfl⟩ := hport v g (hp' g hs')
          exact absurd ⟨p, hs'⟩ hb
  · obtain ⟨p, rfl⟩ := hport v g hg
    have := congrFun h6 p
    simp only [Prod.mk.injEq, decide_eq_decide] at this
    exact this
  · obtain ⟨p, rfl⟩ := hport v g hg
    exact congrFun h7 p

omit [Fintype E] [DecidableEq V] in
/-- States that agree at `v` have the same code there. -/
theorem code_of_same {port : V → Port → E × Bool} (hport : ∀ v p, endOf ends (port v p) = v)
    {s s' : Machine V E} {v : V} (hσ : σ v = σ' v) (h : Same ends v s s') :
    code port σ s v = code port σ' s' v := by
  unfold code
  rw [hσ, h.lab, h.par, h.y, h.act]
  congr 6
  · funext p
    obtain ⟨h1, h2⟩ := h.half _ (hport v p)
    simp only [h1, h2]
  · funext p
    exact h.out _ (hport v p)

/-- **The automaton has a rule of radius one on the codes.** -/
theorem code_run_succ {port : V → Port → E × Bool}
    (hnum : ∀ v, num v < Fintype.card V) (hport : ∀ v p, endOf ends (port v p) = v)
    (hport' : ∀ v h, endOf ends h = v → ∃ p, port v p = h) (R T n : ℕ) {v : V}
    (hv : code port σ (run ends O num σ ∅ R T n) v = code port σ' (run ends O num σ' ∅ R T n) v)
    (hN : ∀ h, endOf ends h = v →
      code port σ (run ends O num σ ∅ R T n) (endOf ends (mirror h)) =
        code port σ' (run ends O num σ' ∅ R T n) (endOf ends (mirror h))) :
    code port σ (run ends O num σ ∅ R T (n + 1)) v =
      code port σ' (run ends O num σ' ∅ R T (n + 1)) v := by
  have key : ∀ u, code port σ (run ends O num σ ∅ R T n) u =
      code port σ' (run ends O num σ' ∅ R T n) u →
      σ u = σ' u ∧ Same ends u (run ends O num σ ∅ R T n) (run ends O num σ' ∅ R T n) :=
    fun u hu => same_of_code hport' hu (run_lab_le hnum R T n u) (run_lab_le hnum R T n u)
      (fun _ => run_par R T n) fun _ => run_par R T n
  obtain ⟨hσ, hS⟩ := key v hv
  exact code_of_same hport hσ (same_step hσ _ hS (fun h hh => (key _ (hN h hh)).2)
    fun _ => run_par R T n)

/-- The number of codes. -/
theorem card_code (N : ℕ) [Fintype Port] [DecidableEq Port] : Fintype.card (Code N Port) =
    2 * ((N * (N + 1) + 1) * ((Fintype.card Port + 1) * (2 * (2 *
      (4 ^ Fintype.card Port * 2 ^ Fintype.card Port))))) := by
  simp [Code, F2, ZMod.card]

end UnionFind.Automaton

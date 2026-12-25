/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.GridCells

/-!
# The simulation of a placed circuit is placed

In the simulation `FT(C)` with the placed gadgets of the `[[7, 1, 3]]` code, two locations of the
same time step use disjoint sites if this is so in `C`.

## Main definitions

* `AGP.Grid.tags`: the tags of the locations of a scheduled circuit.

## Main statements

* `AGP.Grid.apart_lift`: **the locations of the simulation at the same time use disjoint sites.**
* `AGP.Grid.onLines_lift`: the simulation of a circuit on two lines is on two lines.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2; K. M. Svore, D. P. DiVincenzo and B. M. Terhal,
arXiv:quant-ph/0604090, Section 3; A. M. Stephens, A. G. Fowler and L. C. L. Hollenberg,
arXiv:quant-ph/0702201.
-/

namespace AGP

namespace Grid

open CSSTower (Sch)

/-! ### The simulation -/

section Circuit

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)} {β : L → Bool}
  {g : L → Option (Fin 4) × Bool} {tw : Bool}

/-- **The tags of the locations of a scheduled circuit**: the direction of a location, and the line
on which it starts. -/
def tags (σ : L → Sch) (l : L) : Option (Fin 4) × Bool := ((σ l).1, decide ((σ l).2.2.2 = 1))

omit [DecidableEq Q] [DecidableEq L] in
/-- The displacements of the EC gadgets that follow a location. -/
def ecOffs (tw : Bool) (d : Option (Fin 4)) : CSSTower.Op Q → List (ℤ × ℤ)
  | .prep _ => [0]
  | .meas _ => []
  | .wait _ => [cellOff tw d]
  | .cnot _ _ _ => [0, cellOff tw d]

omit [DecidableEq Q] in
theorem full_okL (tw b : Bool) {g : Option (Fin 4) × Bool} {σ : Sch} (hg : g.1 = σ.1)
    {op : CSSTower.Op Q} {s : Q → CSSTower.QSt} (h : CSSTower.WPre σ s op) :
    okL tw g.1 g.2 (full tw (gadE tw b g op) (ecOffs tw g.1 op)) = true := by
  cases op with
  | prep q =>
    rw [hg, h.1]
    exact (prep_okL tw g.2 b).1
  | meas q =>
    rw [hg, h.1]
    exact (prep_okL tw g.2 b).2
  | wait q => exact go_okL tw g.2 g.1
  | cnot a c hac =>
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (hg ▸ h.1)
    rw [gadE, ecOffs, hd]
    exact cnot_okL tw g.2 d

omit [DecidableEq L] in
theorem exists_wpre {σ : L → Sch} : ∀ {P : List (L × CSSTower.Op Q)} {s : Q → CSSTower.QSt},
    CSSTower.Walk σ s P → ∀ {x}, x ∈ P → ∃ s', CSSTower.WPre (σ x.1) s' x.2
  | _ :: _, s, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s, h.1⟩
    · exact exists_wpre h.2 hx

theorem mvS_mvS (T : ℕ) (p₀ p : ℤ × ℤ) (a : Sch) : mvS T p₀ (mvS 0 p a) = mvS T (p₀ + p) a := by
  simp only [mvS, zero_add, add_assoc]

/-- The schedule of the locations that replace a location, as a part of the checked list. -/
theorem sublist_full (hP : (P.map Prod.fst).Nodup) {σ : L → Sch} (hg : ∀ l, (g l).1 = (σ l).1)
    (hms : ∀ l q, (l, .meas q) ∈ P → ¬ BitTower.IsLink (CSSTower.skel P) (l, q))
    {l : L} {op : CSSTower.Op Q} (hx : (l, op) ∈ P) :
    (((blkProg P β g tw (l, op)).map Prod.fst).map (lift P β g tw σ)).Sublist
      ((full tw (gadE tw (β l) (g l) op) (ecOffs tw (g l).1 op)).map
        (mvS (period tw * (σ l).2.1) (orig tw (σ l).2.2))) := by
  have trail : ∀ qs : List Q,
      (((DagExRec.trailingECs (ecProg P β g tw) l qs).map Prod.fst).map (lift P β g tw σ)).Sublist
        (((qs.map (opOff tw (σ l).1 op)).flatMap fun p =>
          (ecL tw).map fun e => mvS 0 p (esch e)).map
            (mvS (period tw * (σ l).2.1) (orig tw (σ l).2.2))) := by
    intro qs
    induction qs with
    | nil => exact List.Sublist.refl _
    | cons q qs ih =>
      have hs : DagExRec.trailingECs (ecProg P β g tw) l (q :: qs) =
          (if h : BitTower.IsLink (CSSTower.skel P) (l, q) then ecProg P β g tw ⟨(l, q), h⟩
            else []) ++ DagExRec.trailingECs (ecProg P β g tw) l qs := rfl
      rw [hs, List.map_append, List.map_append, List.map_cons, List.flatMap_cons, List.map_append]
      refine List.Sublist.append ?_ ih
      split_ifs with h
      · rw [ecProg_fst, List.map_map, List.map_map]
        have key := map_get_finRange (ecL tw)
          (mvS (period tw * (σ l).2.1) (orig tw (σ l).2.2) ∘ fun e =>
            mvS 0 (opOff tw (σ l).1 op q) (esch e))
        rw [← key, List.map_congr_left fun e _ => ?_]
        simp only [Function.comp_apply, mvS_mvS]
        rw [← offAt_eq hP hx]
        rfl
      · exact List.nil_sublist _
  have hgad : ((gadProg P β g tw l).map Prod.fst).map (lift P β g tw σ) =
      ((gadE tw (β l) (g l) op).map esch).map
        (mvS (period tw * (σ l).2.1) (orig tw (σ l).2.2)) := by
    rw [gadProg_fst, List.map_map, List.map_map, ← gadAt_eq hP hx]
    exact map_get_finRange (gadAt P β g tw l)
      (mvS (period tw * (σ l).2.1) (orig tw (σ l).2.2) ∘ esch)
  rw [blkProg, List.map_append, List.map_append, full, List.map_append, hgad]
  refine List.Sublist.append (List.Sublist.refl _) ?_
  have h := trail op.supp
  cases op with
  | prep q => exact h
  | wait q => rwa [hg]
  | meas q =>
    have h0 : DagExRec.trailingECs (ecProg P β g tw) l [q] = [] := by
      simp [DagExRec.trailingECs, hms l q hx]
    change (((DagExRec.trailingECs (ecProg P β g tw) l [q]).map _).map _).Sublist _
    rw [h0]
    exact List.nil_sublist _
  | cnot a c hac =>
    rw [hg]
    simpa [CSSTower.Op.supp, opOff, Ne.symm hac, ecOffs] using h

/-- The location of a site of the simulation and its place in the cells of the location that it
replaces. -/
theorem exists_owner (hP : (P.map Prod.fst).Nodup) (hc : ∀ l : L, l ∈ P.map Prod.fst)
    {σ : L → Sch} (hg : ∀ l, (g l).1 = (σ l).1) (hw : CSSTower.Walk σ (fun _ => none) P)
    (s : Site P β g tw) : ∃ x ∈ P, s ∈ (blkProg P β g tw x).map Prod.fst ∧
      ∃ a, okS tw (g x.1).1 (g x.1).2 a = true ∧
        lift P β g tw σ s = mvS (period tw * (σ x.1).2.1) (orig tw (σ x.1).2.2) a := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (mem_ftProg β g tw hc s)
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
  have hs := List.mem_map_of_mem (f := Prod.fst) hy
  refine ⟨x, hx, hs, ?_⟩
  obtain ⟨s₀, h₀⟩ := exists_wpre hw hx
  have hsub := sublist_full (β := β) (tw := tw) hP hg (fun l q h => not_isLink_of_walk hP hw h) hx
  obtain ⟨a, ha, he⟩ := List.mem_map.mp (hsub.subset (List.mem_map_of_mem hs))
  have hok := full_okL tw (β x.1) (hg x.1) h₀
  rw [okL, Bool.and_eq_true, List.all_eq_true] at hok
  exact ⟨a, hok.2 a ha, he.symm⟩

/-- **The locations of the simulation at the same time use disjoint sites**, if this is so in the
simulated circuit. -/
theorem apart_lift (hP : (P.map Prod.fst).Nodup) (hc : ∀ l : L, l ∈ P.map Prod.fst) {σ : L → Sch}
    (hw : CSSTower.Walk σ (fun _ => none) P) (ha : Apart σ) (hl : tw = true → OnLines σ) :
    Apart (lift P β (tags σ) tw σ) := by
  intro s s' hne
  obtain ⟨x, hx, hs, a, hok, he⟩ := exists_owner (β := β) (tw := tw) hP hc
    (g := tags σ) (fun _ => rfl) hw s
  obtain ⟨x', hx', hs', a', hok', he'⟩ := exists_owner (β := β) (tw := tw) hP hc
    (g := tags σ) (fun _ => rfl) hw s'
  by_cases hxx : x.1 = x'.1
  · obtain rfl : x = x' := List.inj_on_of_nodup_map hP hx hx' hxx
    obtain ⟨s₀, h₀⟩ := exists_wpre hw hx
    have hsub := sublist_full (β := β) (g := tags σ) (tw := tw) hP (fun _ => rfl)
      (fun l q h => not_isLink_of_walk hP hw h) hx
    have hok := full_okL tw (β x.1) (g := tags σ x.1) rfl h₀
    rw [okL, Bool.and_eq_true] at hok
    have h1 := (List.Pairwise.map (mvS (period tw * (σ x.1).2.1) (orig tw (σ x.1).2.2))
      (fun a b h => Sep.mvS h _ _) (occ_spec hok.1).2).sublist hsub
    rw [List.pairwise_map] at h1
    have : Std.Symm fun a b => Sep (lift P β (tags σ) tw σ a) (lift P β (tags σ) tw σ b) :=
      ⟨fun _ _ h => Sep.symm h⟩
    exact h1.forall hs hs' hne
  · intro ht p hp hp'
    rw [he] at ht hp
    rw [he'] at ht hp'
    obtain ⟨p₁, h1, h2⟩ := covers_mvS.mp hp
    obtain ⟨p₂, h3, h4⟩ := covers_mvS.mp hp'
    have h5 := okP_of_covers hok h2
    have h6 := okP_of_covers hok' h4
    have key : (σ x.1).2.1 = (σ x'.1).2.1 ∧ ∃ y, Covers (σ x.1) y ∧ Covers (σ x'.1) y := by
      cases tw with
      | false => exact grid_sep h5 h6 ht (h1.symm.trans h3)
      | true => exact lines_sep h5 h6 (hl rfl x.1) (hl rfl x'.1) ht (h1.symm.trans h3)
    obtain ⟨h7, y, h8, h9⟩ := key
    exact ha _ _ hxx h7 y h8 h9

/-- **The simulation of a circuit on two lines is on two lines.** -/
theorem onLines_lift (hP : (P.map Prod.fst).Nodup) (hc : ∀ l : L, l ∈ P.map Prod.fst)
    {σ : L → Sch} (hw : CSSTower.Walk σ (fun _ => none) P) :
    OnLines (lift P β (tags σ) true σ) := by
  intro s p hp
  obtain ⟨x, hx, hs, a, hok, he⟩ := exists_owner (β := β) (tw := true) hP hc
    (g := tags σ) (fun _ => rfl) hw s
  rw [he] at hp
  obtain ⟨p₁, rfl, h2⟩ := covers_mvS.mp hp
  have h5 := okP_of_covers hok h2
  simp only [okP, Bool.and_eq_true, ↓reduceIte] at h5
  have h6 : p₁.2 = 0 ∨ p₁.2 = 1 := by
    by_cases h0 : p₁.2 = 0
    · exact .inl h0
    · rw [ite_eq_right h0] at h5
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
      exact .inr h5.2.1.1
  simpa [orig] using h6

end Circuit

end Grid

end AGP

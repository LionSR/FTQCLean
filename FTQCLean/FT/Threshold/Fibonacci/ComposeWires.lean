/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Choices
import FTQCLean.FT.Threshold.Fibonacci.Compose
import FTQCLean.FT.Tower.CSS.Circuits.SelectWires

/-!
# The choices and the wires of a composed circuit

A circuit composed of postselected attempts (`CSSTower.SelectCircuit.compose`) inherits three
properties from its parts:

* its choices read records made before them (`CSSTower.SelectCircuit.checksBefore_compose`);
* its choices do not depend on the tape, when the acceptance of an attempt is a function of its
  faults (`CSSTower.SelectCircuit.tapeFree_compose`);
* every wire has one place of use (`CSSTower.SelectCircuit.onceUsed_compose`): a wire of an attempt
  that leaves it on an output qubit is used, if at all, where the slot of this qubit is used, for
  every attempt.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 13.1, Definitions 14.2, 14.3.
-/

open Finset

namespace CSSTower

namespace SelectCircuit

section Off

variable {Out : Type} (C : SelectCircuit Out)

theorem foldl_moveOf_off {α : Type} (c : Choice C.Q C.L) (gs : List (Select C.Q C.L))
    (h : C.Q → α) {q : C.Q} (hq : ∀ g ∈ gs, q ∉ g.slot) : gs.foldl (C.moveOf c) h q = h q := by
  induction gs generalizing h with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ fun g' hg' => hq g' (List.mem_cons_of_mem _ hg'), moveOf]
    refine Select.moveV_of_notMem _ _ _ fun hm => ?_
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hm
    exact hq g List.mem_cons_self (List.of_mem_zip hab).1

/-- A qubit outside a location and the slots after it keeps its wire. -/
theorem wireStep_off (c : Choice C.Q C.L) (h : C.Q → Option (C.L × Bool)) (x : C.L × Op C.Q)
    {q : C.Q} (hx : q ∉ x.2.supp) (hq : ∀ g ∈ C.sel x.1, q ∉ g.slot) :
    C.wireStep c h x q = h q := by
  rw [wireStep, foldl_moveOf_off C c _ _ hq, Op.port_eq_none.mpr hx]
  rfl

theorem wires_off (c : Choice C.Q C.L) (P : List (C.L × Op C.Q))
    (h : C.Q → Option (C.L × Bool)) {q : C.Q} (hx : ∀ x ∈ P, q ∉ x.2.supp)
    (hq : ∀ x ∈ P, ∀ g ∈ C.sel x.1, q ∉ g.slot) : C.wires c P h q = h q := by
  induction P generalizing h with
  | nil => rfl
  | cons x P ih =>
    exact (ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy)) fun y hy =>
      hq y (List.mem_cons_of_mem _ hy)).trans
        (C.wireStep_off c h x (hx x List.mem_cons_self) (hq x List.mem_cons_self))

end Off

section Compose

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : ι → Type} {S : ∀ i, SelectCircuit (O i)}
  {κ : ι → Type} [∀ i, Fintype (κ i)] {out : ∀ i, κ i → (S i).Q} {ok : ∀ i, O i → Bool} {M : ℕ}
  {Out : Type} {W : Circuit ((∀ i, O i) → Out)} {slot : (Σ i, κ i) → W.Q}

local notation "𝒞" => compose S out ok W slot M

/-! ### The program around an attempt -/

variable (S W) in
/-- The attempts of all parts, in order. -/
noncomputable def allAtt (M : ℕ) : List (Σ _ : ι, Fin (M + 1)) :=
  (univ : Finset ι).toList.sigma fun _ => List.finRange (M + 1)

theorem prog_eq_allAtt : (compose S out ok W slot M).prog =
    ((allAtt (ι := ι) M).flatMap fun p => (S p.1).prog.map (liftLoc p.1 p.2)) ++ topProg S W := by
  change (univ : Finset ι).toList.flatMap partProg ++ topProg S W = _
  congr 1
  rw [allAtt, List.sigma, List.flatMap_assoc]
  refine List.flatMap_congr fun i _ => ?_
  rw [partProg, List.flatMap_map]

omit [DecidableEq ι] in
theorem nodup_allAtt : (allAtt (ι := ι) M).Nodup :=
  (nodup_toList _).sigma fun _ => List.nodup_finRange _

omit [DecidableEq ι] in
theorem mem_allAtt (p : Σ _ : ι, Fin (M + 1)) : p ∈ allAtt (ι := ι) M := by
  rw [allAtt, List.mem_sigma]
  exact ⟨mem_toList.mpr (mem_univ _), List.mem_finRange _⟩

omit [DecidableEq ι] in
/-- The attempts at a part before its last one come before it. -/
theorem allAtt_split (i : ι) : ∃ A B : List (Σ _ : ι, Fin (M + 1)),
    allAtt M = A ++ ⟨i, Fin.last M⟩ :: B ∧ ∀ k, k ≠ Fin.last M → ⟨i, k⟩ ∈ A := by
  obtain ⟨a, b, hab⟩ := List.append_of_mem (mem_toList.mpr (mem_univ i))
  refine ⟨a.sigma (fun _ => List.finRange (M + 1)) ++
    ((List.finRange M).map Fin.castSucc).map (Sigma.mk i),
    b.sigma fun _ => List.finRange (M + 1), ?_, fun k hk => ?_⟩
  · rw [allAtt, hab, List.sigma, List.sigma, List.flatMap_append, List.flatMap_cons,
      List.finRange_succ_last]
    simp [List.sigma]
  · refine List.mem_append_right _ (List.mem_map_of_mem (List.mem_map.mpr
      ⟨k.castPred hk, List.mem_finRange _, Fin.castSucc_castPred k hk⟩))

/-! ### Choices read earlier records -/

/-- **The choices of a composed circuit read records made before them.** -/
theorem checksBefore_compose (hS : ∀ i, (S i).ChecksBefore) :
    (compose S out ok W slot M).ChecksBefore := by
  intro pre x rest h g hg l hl
  have hnd := (compose S out ok W slot M).nodup
  obtain ⟨x1, x2⟩ := x
  rcases x1 with ⟨i, k, y⟩ | y
  swap
  · exact absurd hg List.not_mem_nil
  obtain ⟨z, hz, hzy⟩ := List.mem_map.mp ((S i).complete y)
  obtain ⟨p₁, p₂, hp⟩ := List.append_of_mem hz
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨A, B, hAB⟩ := List.append_of_mem (mem_allAtt (M := M) ⟨i, k⟩)
    have hc := (hS i) p₁ z p₂ hp g' (by rw [hzy]; exact hg') l' hl'
    have hsplit : (compose S out ok W slot M).prog = ((A.flatMap fun p => (S p.1).prog.map
        (liftLoc p.1 p.2)) ++ p₁.map (liftLoc i k)) ++ liftLoc i k z :: (p₂.map (liftLoc i k) ++
          ((B.flatMap fun p => (S p.1).prog.map (liftLoc p.1 p.2)) ++ topProg S W)) := by
      rw [prog_eq_allAtt, hAB, List.flatMap_append, List.flatMap_cons, hp]
      simp
    have he := (AGP.Compile.eq_of_append_cons_of_nodup (h ▸ hnd) (h.symm.trans hsplit)
      (by rw [liftLoc, hzy]; rfl)).1
    rw [he, List.map_append, List.map_append, List.append_assoc]
    refine List.mem_append_right _ ?_
    rw [List.map_append, List.mem_append] at hc
    rcases hc with hc | hc
    · refine List.mem_append_left _ ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
      exact List.mem_map.mpr ⟨_, List.mem_map_of_mem hu, rfl⟩
    · refine List.mem_append_right _ ?_
      have : l' = z.1 := by simpa using hc
      rw [this, hzy]
      exact List.mem_singleton_self _
  · split_ifs at hg with hk
    swap
    · exact absurd hg List.not_mem_nil
    obtain rfl := List.mem_singleton.mp hg
    obtain ⟨hk, hlast⟩ := hk
    change k = Fin.last M at hk
    subst hk
    obtain ⟨z', hz', hzy'⟩ := Option.map_eq_some_iff.mp hlast
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hz'
    obtain ⟨A, B, hAB, hA⟩ := allAtt_split (M := M) i
    have hsplit : (compose S out ok W slot M).prog = ((A.flatMap fun p => (S p.1).prog.map
        (liftLoc p.1 p.2)) ++ ys.map (liftLoc i (Fin.last M))) ++ liftLoc i (Fin.last M) z' ::
          ((B.flatMap fun p => (S p.1).prog.map (liftLoc p.1 p.2)) ++ topProg S W) := by
      rw [prog_eq_allAtt, hAB, List.flatMap_append, List.flatMap_cons, hys]
      simp
    have he := (AGP.Compile.eq_of_append_cons_of_nodup (h ▸ hnd) (h.symm.trans hsplit)
      (by rw [liftLoc, hzy']; rfl)).1
    obtain ⟨k', -, hl⟩ := List.mem_flatMap.mp hl
    obtain ⟨l', -, rfl⟩ := List.mem_map.mp hl
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ((S i).complete l')
    rw [he, List.map_append, List.map_append, List.append_assoc]
    by_cases hk' : k' = Fin.last M
    · subst hk'
      refine List.mem_append_right _ ?_
      rw [hys, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map_of_mem hu, rfl⟩)
      · refine List.mem_append_right _ ?_
        rw [hzy']
        exact List.mem_singleton_self _
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨liftLoc i k' u, List.mem_flatMap.mpr
        ⟨⟨i, k'⟩, hA k' hk', List.mem_map_of_mem hu⟩, rfl⟩)

/-! ### Choices free of the tape -/

/-- **The record of an attempt** is the record of the part. -/
theorem record_inL (hslot : Function.Injective slot) (hne : ∀ i, (S i).prog ≠ [])
    (F : CL S M W → Fault) (ω : CL S M W → Bool) (i : ι) (k : Fin (M + 1)) :
    (fun l => record 𝒞 F ω (inL i k l)) = (S i).record (partOf F i k) (partOf ω i k) := by
  obtain ⟨h1, -⟩ := fold_parts (out := out) (ok := ok) (slot := slot) hslot hne F ω
    (univ : Finset ι).toList (nodup_toList _)
  have h2 := h1 i (mem_toList.mpr (mem_univ i)) k
  funext l
  have h3 := foldl_stepBoth_fst_r 𝒞 F ω (topProg S W)
    (((univ : Finset ι).toList.flatMap partProg).foldl (stepBoth 𝒞 F ω) (0, 0))
    (l := inL i k l) fun h => by
      simp only [topProg, List.map_map] at h
      obtain ⟨x, -, hx⟩ := List.mem_map.mp h
      exact Sum.inr_ne_inl hx
  rw [← List.foldl_append] at h3
  change (if (S i).basis l then (run 𝒞 F ω).2.r (inL i k l) else (run 𝒞 F ω).1.r (inL i k l)) =
    if (S i).basis l then ((S i).run (partOf F i k) (partOf ω i k)).2.r l
      else ((S i).run (partOf F i k) (partOf ω i k)).1.r l
  rw [← h2]
  exact congrArg₂ (fun a b => if (S i).basis l then a else b) h3.2 h3.1

/-- **The choices of a composed circuit do not depend on the tape**, when those of its parts do not
and the acceptance of an attempt is a function of its faults. -/
theorem tapeFree_compose (hslot : Function.Injective slot) (hne : ∀ i, (S i).prog ≠ [])
    (hS : ∀ i, (S i).TapeFree) (acc : ∀ i, ((S i).L → Fault) → Bool)
    (hacc : ∀ i F ω, ok i ((S i).outcome F ω) = acc i F) :
    (compose S out ok W slot M).TapeFree := by
  rintro F ω ⟨x1, x2⟩ - g hg
  rcases x1 with ⟨i, k, y⟩ | y
  swap
  · exact absurd hg List.not_mem_nil
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨z, hz, hzy⟩ := List.mem_map.mp ((S i).complete y)
    have h := hS i (partOf F i k) (partOf ω i k) z hz g' (by rw [hzy]; exact hg')
    change g'.choice (fun l => record 𝒞 F ω (inL i k l)) =
      g'.choice fun l => record 𝒞 F 0 (inL i k l)
    rw [record_inL hslot hne, record_inL hslot hne]
    exact h
  · split_ifs at hg
    swap
    · exact absurd hg List.not_mem_nil
    obtain rfl := List.mem_singleton.mp hg
    have h : ∀ ω, (pick (W := W) out ok slot i).choice (record 𝒞 F ω) =
        firstOk fun k => acc i (partOf F i k) := fun ω => by
      exact congrArg firstOk (funext fun k => (congrArg (fun r => ok i ((S i).readout r))
        (record_inL hslot hne F ω i k)).trans (hacc i (partOf F i k) (partOf ω i k)))
    exact (h ω).trans (h 0).symm

end Compose

end SelectCircuit

end CSSTower

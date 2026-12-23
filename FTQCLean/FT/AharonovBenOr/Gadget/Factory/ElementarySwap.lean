/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.Replacement

/-!
# Elementary implementation of the final controlled swap

Each coordinate owns its first and fifth dits, its private indication
dit, and one clean scratch dit. The schedule uses only SUM, generalized
Toffoli, and multiplication by minus one. Its ideal swap law uses
binary flags; its noisy support law holds on the entire register.
-/

open Matrix
open FTQCLean.AddressedFaultSupport
namespace FTQCLean.AharonovBenOr.ElementarySwap

open FlaggedCoupling (Port Grid)

variable (p : ℕ) [Fact p.Prime]

private def negPerm : Equiv.Perm (ZMod p) :=
  Function.Involutive.toPerm (fun a => -a) neg_neg

section Gates

variable {S : Type} [Fintype S] [DecidableEq S]

/-- Classical native generators used here. The arithmetic part reuses
the existing addressed SUM and generalized Toffoli implementation. -/
inductive GateSpec (S : Type) (p : ℕ)
  | arithmetic (g : FeedbackGate S p)
  | negate (site : S)

def GateSpec.perm : GateSpec S p → Equiv.Perm (S → ZMod p)
  | .arithmetic g => g.perm
  | .negate s => QuditClifford.mulEquiv s (-(1 : (ZMod p)ˣ))

private theorem negMatrix_eq_placeAt (s : S) :
    Qudit.permMatrix (GateSpec.perm p (.negate s)) =
      ManyBody.placeAt (X := fun _ : S => ZMod p) s (Qudit.permMatrix (negPerm p)) := by
  ext y x
  rw [ManyBody.placeAt_apply, Qudit.permMatrix_apply, Qudit.permMatrix_apply]
  have he : y = GateSpec.perm p (.negate s) x ↔
      (∀ j, j ≠ s → y j = x j) ∧ y s = -x s := by
    change y = Function.update x s ((↑(-(1 : (ZMod p)ˣ)) : ZMod p) * x s) ↔ _
    rw [Units.val_neg, Units.val_one, neg_one_mul]
    constructor
    · intro h
      subst y
      exact ⟨fun j hj => Function.update_of_ne hj _ _, Function.update_self _ _ _⟩
    · rintro ⟨h, hs⟩
      funext j
      by_cases hj : j = s
      · subst j
        simpa only [Function.update_self] using hs
      · simpa only [Function.update_of_ne hj] using h j hj
  change (if y = GateSpec.perm p (.negate s) x then (1 : ℂ) else 0) =
      if ∀ j, j ≠ s → y j = x j then (if y s = -x s then 1 else 0) else 0
  by_cases h : ∀ j, j ≠ s → y j = x j
  · calc
      _ = (if y s = -x s then (1 : ℂ) else 0) :=
        ite_congr (propext (he.trans (and_iff_right h))) (fun _ => rfl) (fun _ => rfl)
      _ = _ := (ite_eq_left h).symm
  · rw [ite_eq_right (fun e => h (he.mp e).1), ite_eq_right h]

noncomputable def GateSpec.addressed : GateSpec S p → Gate (fun _ : S => ZMod p)
  | .arithmetic g => g.addressed
  | .negate s => {
      ports := {s}
      op := Qudit.permMatrix (GateSpec.perm p (.negate s))
      unitary := Qudit.permMatrix_mem_unitaryGroup _
      supported := by
        rw [negMatrix_eq_placeAt]
        exact ManyBody.placeAt_mem_supportedOperators _ _
    }

theorem GateSpec.addressed_eq (g : GateSpec S p) :
    (g.addressed p).op = Qudit.permMatrix (g.perm p) := by
  cases g <;> rfl

/-- Permutation of a chronological elementary schedule. -/
def schedulePerm : List (GateSpec S p) → Equiv.Perm (S → ZMod p)
  | [] => Equiv.refl _
  | g :: gs => (g.perm p).trans (schedulePerm gs)

omit [Fintype S] in
theorem schedulePerm_append (gs hs : List (GateSpec S p)) (x : S → ZMod p) :
    schedulePerm p (gs ++ hs) x = schedulePerm p hs (schedulePerm p gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih ((g.perm p) x)

theorem eval_schedule (gs : List (GateSpec S p)) :
    eval (gs.map (GateSpec.addressed p)) = Qudit.permMatrix (schedulePerm p gs) := by
  induction gs with
  | nil =>
    ext y x
    simp only [List.map_nil, eval, schedulePerm, Qudit.permMatrix_apply, Matrix.one_apply,
      Equiv.refl_apply]
    by_cases h : y = x <;> simp [h]
  | cons g gs ih =>
    rw [List.map_cons, eval, ih, GateSpec.addressed_eq]
    ext y x
    rw [Qudit.mul_permMatrix_apply]
    rfl

end Gates

abbrev Wire := Option Port
abbrev Site (I : Type) := I × Wire
abbrev Basis (I : Type) (p : ℕ) := Site I → ZMod p

private abbrev first : Wire := some .data
private abbrev fifth : Wire := some .target
private abbrev flag : Wire := some .reject
private abbrev scratch : Wire := none

variable {I : Type} [DecidableEq I]

private def sumAt (i : I) (c t : Wire) (h : c ≠ t) : GateSpec (Site I) p :=
  .arithmetic (.sum (i, c) (i, t) (fun he => h (congrArg Prod.snd he)))

private def productAt (i : I) (c d t : Wire) (hcd : c ≠ d) (hct : c ≠ t) (hdt : d ≠ t) :
    GateSpec (Site I) p :=
  .arithmetic (.multiplyAdd (i, c) (i, d) (i, t) (fun e => hcd (congrArg Prod.snd e))
    (fun e => hct (congrArg Prod.snd e)) (fun e => hdt (congrArg Prod.snd e)))

/-- Eleven elementary locations. The five negations supply all signs,
so the schedule needs only positive SUM and generalized Toffoli. -/
def cellSteps (i : I) : List (GateSpec (Site I) p) :=
  [.negate (i, first),
    productAt p i flag first scratch (by decide) (by decide) (by decide),
    .negate (i, first),
    productAt p i flag fifth scratch (by decide) (by decide) (by decide),
    sumAt p i scratch first (by decide),
    .negate (i, scratch),
    sumAt p i scratch fifth (by decide),
    productAt p i flag first scratch (by decide) (by decide) (by decide),
    .negate (i, fifth),
    productAt p i flag fifth scratch (by decide) (by decide) (by decide),
    .negate (i, fifth)]

omit [DecidableEq I] [Fact p.Prime] in
theorem cellSteps_length (i : I) : (cellSteps p i).length = 11 := rfl

/-- The exact whole-basis output of one cell, including a dirty scratch
and every field-valued flag. -/
def cellImage (x : Wire → ZMod p) : Wire → ZMod p :=
  let δ := x scratch + x flag * (x fifth - x first)
  let a := x first + δ
  let b := x fifth - δ
  fun s => match s with
    | some .data => a
    | some .target => b
    | some .reject => x flag
    | none => -δ + x flag * (a - b)

omit [DecidableEq I] in
/-- A zero flag and clean scratch make the literal basis update the identity. -/
theorem cellImage_zero_flag (x : Wire → ZMod p) (hf : x (some .reject) = 0)
    (hw : x none = 0) (s : Wire) : cellImage p x s = x s := by
  rcases s with _ | s
  · simp [cellImage, hf, hw]
  · cases s <;> simp [cellImage, hf, hw]

theorem cellSteps_at (i j : I) (x : Basis I p) (s : Wire) :
    schedulePerm p (cellSteps p i) x (j, s) =
      if j = i then cellImage p (fun t => x (j, t)) s else x (j, s) := by
  by_cases h : j = i
  · subst j
    rcases s with _ | s
    · simp [cellSteps, schedulePerm, GateSpec.perm, QuditClifford.mulEquiv, sumAt, productAt,
        FeedbackGate.offset, FeedbackGate.target, cellImage]
      ring
    · cases s <;>
        simp [cellSteps, schedulePerm, GateSpec.perm, QuditClifford.mulEquiv, sumAt, productAt,
          FeedbackGate.offset, FeedbackGate.target, cellImage] <;> ring
  · simp [cellSteps, schedulePerm, GateSpec.perm, QuditClifford.mulEquiv, sumAt, productAt,
      FeedbackGate.offset, FeedbackGate.target, h]

/-- One private eleven-step cell schedule for each listed coordinate. -/
def steps (coords : List I) : List (GateSpec (Site I) p) :=
  coords.flatMap (cellSteps p)

omit [DecidableEq I] [Fact p.Prime] in
theorem steps_length (coords : List I) : (steps p coords).length = 11 * coords.length := by
  induction coords with
  | nil => rfl
  | cons i coords ih =>
    change (cellSteps p i ++ steps p coords).length = _
    rw [List.length_append, cellSteps_length, ih, List.length_cons, Nat.mul_succ, Nat.add_comm 11]

theorem steps_at (coords : List I) (hn : coords.Nodup) (x : Basis I p) (i : I) (s : Wire) :
    schedulePerm p (steps p coords) x (i, s) =
      if i ∈ coords then cellImage p (fun t => x (i, t)) s else x (i, s) := by
  induction coords generalizing x with
  | nil => simp [steps, schedulePerm]
  | cons j coords ih =>
    have hn' := List.nodup_cons.mp hn
    rw [steps, List.flatMap_cons, schedulePerm_append]
    change schedulePerm p (steps p coords) (schedulePerm p (cellSteps p j) x) (i, s) = _
    rw [ih hn'.2]
    by_cases hij : i = j
    · subst i
      rw [ite_eq_right hn'.1, ite_eq_left List.mem_cons_self, cellSteps_at, ite_eq_left rfl]
    · have hrow : (fun t => schedulePerm p (cellSteps p j) x (i, t)) = fun t => x (i, t) :=
        funext fun t => by rw [cellSteps_at, ite_eq_right hij]
      rw [hrow, cellSteps_at, ite_eq_right hij]
      simp [hij]

/-- Reindex the public three ports and attach one scratch dit per cell. -/
def withScratch (x : Grid I p) (w : I → ZMod p) : Basis I p
  | (i, none) => w i
  | (i, some b) => x (i, b)

def BinaryFlags (x : Grid I p) : Prop := ∀ i, x (i, .reject) = 0 ∨ x (i, .reject) = 1

omit [DecidableEq I] in
theorem cellImage_clean_binary (x : Grid I p) (h : BinaryFlags p x) (i : I) (s : Wire) :
    cellImage p (fun t => withScratch p x 0 (i, t)) s =
      withScratch p (PairedReplacement.gridSwap p x) 0 (i, s) := by
  rcases s with _ | s
  · rcases h i with hi | hi <;> simp [cellImage, withScratch, hi]
  · cases s with
    | data =>
      change cellImage p _ first = if x (i, .reject) = 1 then x (i, .target) else x (i, .data)
      rcases h i with hi | hi <;> simp [cellImage, withScratch, hi]
    | target =>
      change cellImage p _ fifth = if x (i, .reject) = 1 then x (i, .data) else x (i, .target)
      rcases h i with hi | hi <;> simp [cellImage, withScratch, hi]
    | reject =>
      change x (i, .reject) = if x (i, .reject) = 1 then x (i, .reject) else x (i, .reject)
      exact (ite_self _).symm

theorem schedule_clean_binary (coords : List I) (hn : coords.Nodup) (hall : ∀ i, i ∈ coords)
    (x : Grid I p) (h : BinaryFlags p x) :
    schedulePerm p (steps p coords) (withScratch p x 0) =
      withScratch p (PairedReplacement.gridSwap p x) 0 := by
  funext ⟨i, s⟩
  rw [steps_at p coords hn, ite_eq_left (hall i), cellImage_clean_binary p x h]

section Physical

variable [Fintype I]

/-- The addressed chronological schedule, including all eleven possible
fault locations per coordinate. -/
noncomputable def addressedSteps (coords : List I) : List (Gate (fun _ : Site I => ZMod p)) :=
  (steps p coords).map (GateSpec.addressed p)

theorem addressedSteps_length (coords : List I) :
    (addressedSteps p coords).length = 11 * coords.length := by
  rw [addressedSteps, List.length_map, steps_length]

/-- The two multiply-adds touch all four wires of a replacement cell,
including the flag and private scratch. -/
theorem addressedSteps_touches (coords : List I) (i : I) (hi : i ∈ coords) (w : Wire) :
    ∃ g ∈ addressedSteps p coords, (i, w) ∈ g.ports := by
  by_cases hw : w = fifth
  · let g := productAt p i flag fifth scratch (by decide) (by decide) (by decide)
    refine ⟨g.addressed p, List.mem_map.mpr ⟨g, ?_, rfl⟩, ?_⟩
    · exact List.mem_flatMap.mpr ⟨i, hi, by simp [cellSteps, g]⟩
    · simp [hw, g, productAt, GateSpec.addressed, FeedbackGate.addressed, FeedbackGate.ports]
  · let g := productAt p i flag first scratch (by decide) (by decide) (by decide)
    refine ⟨g.addressed p, List.mem_map.mpr ⟨g, ?_, rfl⟩, ?_⟩
    · exact List.mem_flatMap.mpr ⟨i, hi, by simp [cellSteps, g]⟩
    · cases w with
      | none =>
        simp [g, productAt, GateSpec.addressed, FeedbackGate.addressed, FeedbackGate.ports,
          scratch]
      | some v =>
        cases v <;> simp_all [g, productAt, GateSpec.addressed, FeedbackGate.addressed,
          FeedbackGate.ports, first, fifth, flag, scratch]

/-- The private scratch is used during its cell. -/
theorem addressedSteps_touches_scratch (coords : List I) (i : I) (hi : i ∈ coords) :
    ∃ g ∈ addressedSteps p coords, (i, none) ∈ g.ports :=
  addressedSteps_touches p coords i hi none

/-- Physical region of one coordinate, including its private scratch. -/
def cell (i : I) : Finset (Site I) := Finset.univ.filter (fun s => s.1 = i)

@[simp] theorem mem_cell (i : I) (s : Site I) : s ∈ cell i ↔ s.1 = i := by simp [cell]

theorem cellSteps_ports (i : I) (g : GateSpec (Site I) p) (h : g ∈ cellSteps p i) :
    (g.addressed p).ports ⊆ cell i := by
  simp only [cellSteps, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [GateSpec.addressed, sumAt, productAt, FeedbackGate.addressed, FeedbackGate.ports,
      Finset.insert_subset_iff]

private theorem addressed_cell (coords : List I) (g : Gate (fun _ : Site I => ZMod p))
    (hg : g ∈ addressedSteps p coords) : ∃ i ∈ coords, g.ports ⊆ cell i := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, hi, hai⟩ := List.mem_flatMap.mp ha
  exact ⟨i, hi, cellSteps_ports p i a hai⟩

private theorem disjoint_cell {i j : I} (h : i ≠ j) : Disjoint (cell i) (cell j) := by
  refine Finset.disjoint_left.mpr fun s hi hj => h ?_
  exact ((mem_cell i s).mp hi).symm.trans ((mem_cell j s).mp hj)

/-- Replace any one elementary location by an arbitrary Kraus operator
on its original ports. The exact output residual stays inside the
charged coordinate, even for nonbinary flags and arbitrary scratch.
The equation is linear before any workspace discard or postselection. -/
theorem replace_one_elementary (coords : List I)
    (before after : List (Gate (fun _ : Site I => ZMod p)))
    (g : Gate (fun _ : Site I => ZMod p))
    (hs : addressedSteps p coords = before ++ g :: after)
    (F : Matrix (Basis I p) (Basis I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I => ZMod p) g.ports) :
    ∃ i ∈ coords, g.ports ⊆ cell i ∧
      ∃ E ∈ ManyBody.supportedOperators (fun _ : Site I => ZMod p) (cell i),
        eval after * F * eval before = E * eval (addressedSteps p coords) := by
  obtain ⟨i, hi, hg⟩ := addressed_cell p coords g (by simp [hs])
  have hclosed : ∀ a ∈ after, Disjoint (cell i) a.ports ∨ a.ports ⊆ cell i := by
    intro a ha
    obtain ⟨j, _, hj⟩ := addressed_cell p coords a (by simp [hs, ha])
    by_cases h : i = j
    · exact Or.inr (h ▸ hj)
    · exact Or.inl (Finset.disjoint_of_subset_right hj (disjoint_cell h))
  obtain ⟨E, hE, h⟩ := replace_one before after g F hF
  refine ⟨i, hi, hg, E, ?_, h.trans (congrArg (fun gs => E * eval gs) hs.symm)⟩
  exact ManyBody.supportedOperators_mono (forward_subset_of_closed after hg hclosed) hE

end Physical
end FTQCLean.AharonovBenOr.ElementarySwap

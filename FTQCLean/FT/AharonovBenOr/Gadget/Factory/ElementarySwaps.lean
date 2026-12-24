/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.ProbeReplacement

/-!
# Elementary gates for the controlled swaps and the coupling

The final controlled swap and the weighted coupling of the factory in elementary gates.
-/

section

open Matrix

/-!
## Elementary implementation of the final controlled swap

Each coordinate owns its first and fifth dits, its private indication
dit, and one clean scratch dit. The schedule uses only SUM, generalized
Toffoli, and multiplication by minus one. Its ideal swap law uses
binary flags; its noisy support law holds on the entire register.
-/

section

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

end

/-!
## Attach the elementary swaps to the paired replacement instrument

The existing paired probe preparations supply binary flags on their
whole coherent image. Initialize one private scratch dit per cell, run
the actual addressed elementary schedule, and retain the scratch output.
-/

section

open scoped Kronecker
open FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.ElementaryReplacement

open PairedReplacement (Input Output Word Live Probe SpareBank Bank Spectator layout replaced)
open FlaggedCoupling (Grid)

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

abbrev WithWork (R I : Type) (p : ℕ) [Fintype I] [NeZero p] := Output R I p × Word I p

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (Probe I p) := inferInstance
local instance : DecidableEq (Live R I p) := inferInstance
local instance : DecidableEq (Input R I p) := inferInstance
local instance : DecidableEq (SpareBank I p) := inferInstance
local instance : DecidableEq (Bank I p) := inferInstance
local instance : DecidableEq (Output R I p) := inferInstance
local instance : DecidableEq (WithWork R I p) := inferInstance
local instance : DecidableEq (Spectator R I p) := inferInstance

/-- The elementary locations visit each coordinate exactly once. -/
noncomputable def coordinates (I : Type) [Fintype I] : List I :=
  (Finset.univ : Finset I).toList

omit [DecidableEq I] in
private theorem coords_nodup : (coordinates I).Nodup := Finset.nodup_toList _

omit [DecidableEq I] in
private theorem coords_complete (i : I) : i ∈ coordinates I := by simp [coordinates]

/-- Clean scratch attachment in the reported output layout. -/
def appendScratch : Output R I p ↪ WithWork R I p :=
  ⟨fun x => (x, 0), fun _ _ h => congrArg Prod.fst h⟩

/-- Actual elementary schedule columns with the scratch initially zero.
The probes, compiler workspace and arbitrary reference are spectators. -/
noncomputable def swapColumns (R : Type) [DecidableEq R] :
    Matrix (WithWork R I p) (Output R I p) ℂ :=
  fun y x => ((1 : Matrix (Spectator R I p) (Spectator R I p) ℂ) ⊗ₖ
    eval (ElementarySwap.addressedSteps p (coordinates I)))
    ((layout p y.1).1, ElementarySwap.withScratch p (layout p y.1).2 y.2)
    ((layout p x).1, ElementarySwap.withScratch p (layout p x).2 0)

omit [DecidableEq R] in
private theorem layout_replace (x : Output R I p) :
    layout p (PairedReplacement.replacePerm p x) =
      ((layout p x).1, PairedReplacement.gridSwap p (layout p x).2) := by
  change layout p ((layout p).symm ((layout p x).1,
    PairedReplacement.gridSwap p (layout p x).2)) = _
  exact Equiv.apply_symm_apply _ _

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
private theorem withScratch_inj {x y : Grid I p} {a b : Word I p}
    (h : ElementarySwap.withScratch p x a = ElementarySwap.withScratch p y b) :
    x = y ∧ a = b :=
  ⟨funext fun ⟨i, s⟩ => congrFun h (i, some s), funext fun i => congrFun h (i, none)⟩

/-- Exact columns of the elementary swap for binary indication labels.
This gives the reference-stable equality on their coherent span. -/
theorem swapColumns_apply (y : WithWork R I p) (x : Output R I p)
    (h : ElementarySwap.BinaryFlags p (layout p x).2) :
    swapColumns p R y x =
      if y = appendScratch p (PairedReplacement.replacePerm p x) then 1 else 0 := by
  rw [swapColumns, Matrix.kronecker_apply, ElementarySwap.addressedSteps,
    ElementarySwap.eval_schedule, Qudit.permMatrix_apply,
    ElementarySwap.schedule_clean_binary p (coordinates I) coords_nodup coords_complete _ h,
    Matrix.one_apply]
  let a := (layout p y.1).1 = (layout p x).1
  let b := ElementarySwap.withScratch p (layout p y.1).2 y.2 =
      ElementarySwap.withScratch p (PairedReplacement.gridSwap p (layout p x).2) 0
  have he : y = appendScratch p (PairedReplacement.replacePerm p x) ↔ a ∧ b := by
    constructor
    · intro hy
      subst y
      change
        (layout p (PairedReplacement.replacePerm p x)).1 = (layout p x).1 ∧
          ElementarySwap.withScratch p (layout p (PairedReplacement.replacePerm p x)).2 0 =
            ElementarySwap.withScratch p (PairedReplacement.gridSwap p (layout p x).2) 0
      rw [layout_replace]
      exact ⟨rfl, rfl⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨hg, hw⟩ := withScratch_inj p hb
      refine Prod.ext ((layout p).injective ?_) hw
      change layout p y.1 = layout p (PairedReplacement.replacePerm p x)
      rw [layout_replace]
      exact Prod.ext ha hg
  change (if a then (1 : ℂ) else 0) * (if b then 1 else 0) = _
  by_cases ha : a <;> by_cases hb : b <;> simp [he, ha, hb]

omit [DecidableEq R] in
theorem prepared_binary (C D : Set (Word I p)) (x : Input R I p) :
    ElementarySwap.BinaryFlags p (layout p (PairedReplacement.prepared p C D x)).2 := by
  intro i
  change PairedReplacement.flags p (PairedReplacement.prepared p C D x).2 i = 0 ∨
    PairedReplacement.flags p (PairedReplacement.prepared p C D x).2 i = 1
  rw [PairedReplacement.prepared_flags]
  unfold PairedReplacement.reject
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

variable [Fintype R]

open scoped Classical in
/-- Operator equality on the whole binary-control subspace. In particular
the control can be in superposition or entangled with a live reference. -/
theorem swapColumns_binary_eq :
    let P := Matrix.diagonal (fun x : Output R I p =>
      if ElementarySwap.BinaryFlags p (layout p x).2 then (1 : ℂ) else 0)
    swapColumns p R * P =
      Matrix.basisInclusion
        ((PairedReplacement.replacePerm p).toEmbedding.trans (appendScratch p)) * P := by
  dsimp only
  ext y x
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
  by_cases h : ElementarySwap.BinaryFlags p (layout p x).2
  · rw [swapColumns_apply p y x h]
    rfl
  · simp [h]

/-- The physical eleven-gate schedule is clean scratch attachment
on coherent kets supported entirely on the zero flag word. -/
theorem swapColumns_mulVec_zero_flags (φ : Output R I p → ℂ)
    (hφ : ∀ x, φ x ≠ 0 → PairedReplacement.flags p x.2 = 0) :
    swapColumns p R *ᵥ φ = Matrix.basisInclusion (appendScratch p) *ᵥ φ := by
  classical
  funext y
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : φ x = 0
  · simp [hx]
  · have h := hφ x hx
    have hbinary : ElementarySwap.BinaryFlags p (layout p x).2 :=
      fun i => Or.inl (congrFun h i)
    rw [swapColumns_apply p y x hbinary, PairedReplacement.replacePerm_of_zero_flags p x h]
    rfl

/-- The composed physical factory tail with eleven elementary swap
locations per coordinate, retaining the scratch output. -/
noncomputable def prepareAndReplace (R : Type) [Fintype R] [DecidableEq R]
    (C D : Set (Word I p)) : Matrix (WithWork R I p) (Input R I p) ℂ :=
  swapColumns p R * PairedReplacement.prepare p R C D

theorem prepareAndReplace_eq (C D : Set (Word I p)) :
    prepareAndReplace p R C D =
      Matrix.basisInclusion ((replaced p C D).trans (appendScratch p)) := by
  ext y x
  rw [prepareAndReplace, PairedReplacement.prepare_eq, Matrix.mul_basisInclusion_apply,
    swapColumns_apply p y _ (prepared_binary p C D x)]
  rfl

/-- No register is measured or normalized by the elementary implementation.
In particular matrix entries between different binary flag sectors survive. -/
theorem prepareAndReplace_map_on_image (C D : Set (Word I p))
    (ρ : Matrix (Input R I p) (Input R I p) ℂ) (x y : Input R I p) :
    (KrausFamily.single (prepareAndReplace p R C D)).map ρ
      (appendScratch p (replaced p C D x)) (appendScratch p (replaced p C D y)) = ρ x y := by
  rw [KrausFamily.map_single, prepareAndReplace_eq]
  let e := (replaced (R := R) p C D).trans (appendScratch p)
  change (Matrix.basisInclusion e * ρ * (Matrix.basisInclusion e)ᴴ) (e x) (e y) = _
  rw [Matrix.mul_conjTranspose_basisInclusion_apply_self, Matrix.basisInclusion_mul_apply_self]

noncomputable def replacementBranch (R : Type) [Fintype R] [DecidableEq R]
    (C D : Set (Word I p)) (f : Word I p) : Matrix (WithWork R I p) (Input R I p) ℂ :=
  Matrix.diagonal (fun o : WithWork R I p =>
    if PairedReplacement.flags p o.1.2 = f then (1 : ℂ) else 0) * prepareAndReplace p R C D

/-- A fixed-flag branch agrees with the original addressed swap branch
and returns the allocated scratch exactly to zero. -/
theorem replacementBranch_eq (C D : Set (Word I p)) (f : Word I p) :
    replacementBranch p R C D f =
      Matrix.basisInclusion (appendScratch p) * PairedReplacement.replacementBranch p R C D f := by
  rw [replacementBranch, prepareAndReplace_eq, ← Matrix.basisInclusion_mul_basisInclusion,
    PairedReplacement.replacementBranch, PairedReplacement.prepareAndReplace_eq,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  ext y x
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  change (if PairedReplacement.flags p y.1.2 = f then (1 : ℂ) else 0) *
      (if y = appendScratch p x then 1 else 0) =
    (if y = appendScratch p x then 1 else 0) *
      (if PairedReplacement.flags p x.2 = f then 1 else 0)
  by_cases h : y = appendScratch p x
  · subst y
    exact mul_comm _ _
  · simp [h]

/-- The elementary instrument on the two polynomial probe codes of
the published final replacement stage. -/
noncomputable def publishedBranch (R : Type) [Fintype R] [DecidableEq R]
    (α : I → ZMod p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (f : Word I p) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  replacementBranch p R (zeroLabelCode α hα₀ d) (reedSolomon α (2 * d + 1)) f

theorem publishedBranch_eq (α : I → ZMod p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (f : Word I p) :
    publishedBranch p R α hα₀ d f =
      Matrix.basisInclusion (appendScratch p) * PairedReplacement.publishedBranch p R α hα₀ d f :=
  replacementBranch_eq p _ _ f

end FTQCLean.AharonovBenOr.ElementaryReplacement

end

end

/-!
## Elementary implementation of the factory's weighted coupling

In the factory the gain in the rotated basis is one. A SUM, a data
negation, a multiply-add and a second data negation give the exact
three-port permutation on every field-valued flag. Each coordinate
uses its own live flag and two active dits, with no scratch.
-/

section

open Matrix ManyBody QuantumCircuit FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.ElementaryCoupling

open FlaggedCoupling (Port Grid System)
open ElementarySwap (GateSpec schedulePerm)

variable (p : ℕ) [Fact p.Prime]

abbrev Local (p : ℕ) := Port → ZMod p

abbrev LocalMatrix (p : ℕ) := Matrix (Local p) (Local p) ℂ

/-- The physical chronological locations at one coordinate. -/
def cellSteps : List (GateSpec Port p) :=
  [.arithmetic (.sum .data .target (by decide)),
    .negate .data,
    .arithmetic (.multiplyAdd .reject .data .target (by decide) (by decide) (by decide)),
    .negate .data]

omit [Fact p.Prime] in
theorem cellSteps_length : (cellSteps p).length = 4 := rfl

/-- The negative contribution has coefficient `-flag`, even for a
nonbinary flag. No restriction on the input basis or scratch is used. -/
theorem cellSteps_perm : schedulePerm p (cellSteps p) = FlaggedCoupling.localPerm p 1 := by
  ext x s
  cases s <;> simp [cellSteps, schedulePerm, GateSpec.perm, QuditClifford.mulEquiv,
    FeedbackGate.offset, FeedbackGate.target, FlaggedCoupling.localPerm,
    FlaggedCoupling.increment]
  ring

/-- A cut in the four-gate schedule and an arbitrary linear replacement
on just the original gate's ports. Repeated negations remain separate
locations because their cuts differ. -/
structure CellFault where
  before : List (GateSpec Port p)
  gate : GateSpec Port p
  after : List (GateSpec Port p)
  cut : cellSteps p = before ++ gate :: after
  replacement : LocalMatrix p
  support : replacement ∈ ManyBody.supportedOperators (fun _ : Port => ZMod p)
    (gate.addressed p).ports

private noncomputable def gateOps (gs : List (GateSpec Port p)) : List (LocalMatrix p) :=
  gs.map fun g => (g.addressed p).op

private theorem gateOps_reverse_prod (gs : List (GateSpec Port p)) :
    (gateOps p gs).reverse.prod = eval (gs.map (GateSpec.addressed p)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [gateOps, List.reverse_cons, List.prod_append, eval, ← ih]

/-- List of addressed matrices for one real faulty cell. The prefix and
suffix are kept as physical native gates. -/
noncomputable def CellFault.operators (fault : CellFault p) : List (LocalMatrix p) :=
  gateOps p fault.before ++ fault.replacement :: gateOps p fault.after

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Address a local three-port matrix in the cell's indexed basis. -/
noncomputable def install (i : I) (A : LocalMatrix p) : FlaggedCoupling.CellMatrix p i :=
  A.submatrix (FlaggedCoupling.cellBasis p i) (FlaggedCoupling.cellBasis p i)

omit [Fintype I] in
private theorem install_mul (i : I) (A B : LocalMatrix p) :
    install p i (A * B) = install p i A * install p i B := by
  rw [install, install, install, Matrix.submatrix_mul_equiv]

omit [Fact p.Prime] [Fintype I] in
private theorem install_one (i : I) : install p i 1 = 1 :=
  Matrix.submatrix_one_equiv (FlaggedCoupling.cellBasis p i)

omit [Fintype I] in
private theorem ideal_local_matrix (i : I) :
    install p i (gateOps p (cellSteps p)).reverse.prod = FlaggedCoupling.cellMatrix p i 1 := by
  rw [gateOps_reverse_prod, ElementarySwap.eval_schedule, cellSteps_perm]
  ext y x
  simp only [install, Matrix.submatrix_apply, FlaggedCoupling.cellMatrix, Qudit.permMatrix_apply,
    FlaggedCoupling.cellPerm, Equiv.trans_apply]
  exact ite_congr (propext ((FlaggedCoupling.cellBasis p i).eq_symm_apply.symm))
    (fun _ => rfl) (fun _ => rfl)

omit [Fintype I] in
/-- Ideal evaluation in the same cell basis used for faulty operators. -/
theorem install_cellSteps (i : I) :
    install p i (eval ((cellSteps p).map (GateSpec.addressed p))) =
      FlaggedCoupling.cellMatrix p i 1 := by
  rw [← gateOps_reverse_prod, ideal_local_matrix]

/-- Exact identification of the placed grid with the lane product
basis, including arbitrary nonunitary local matrices. -/
def laneGrid : Grid I p ≃ (I → Local p) where
  toFun x i s := x (i, s)
  invFun x s := x s.1 s.2
  left_inv _ := funext fun ⟨_, _⟩ => rfl
  right_inv _ := rfl

theorem evalLayer_eq_lanes (A : I → LocalMatrix p) :
    FlaggedCoupling.evalLayer p (fun i => install p i (A i)) =
      (Matrix.piKronecker A).submatrix (laneGrid p) (laneGrid p) := by
  ext y x
  let L := FlaggedCoupling.layer p (fun i => install p i (A i))
  let ind : L.Index := (fun _ => (), fun _ => ())
  let : IsEmpty L.Free := ⟨fun s => s.property (Finset.mem_biUnion.mpr
    ⟨s.val.1, Finset.mem_univ _, (FlaggedCoupling.mem_cell s.val.1 s.val).mpr rfl⟩)⟩
  change L.kraus KrausGate.ev ind y x = _
  rw [Layer.kraus_apply, Matrix.submatrix_apply, Matrix.piKronecker_apply]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  let e : I ≃ L.cells := ⟨fun i => ⟨i, Finset.mem_univ i⟩, Subtype.val,
    fun _ => rfl, fun i => Subtype.ext rfl⟩
  apply (Fintype.prod_equiv e _ _ ?_).symm
  intro i
  rfl

/-- The exact cell matrix at this physical cut, with the clean prefix
and suffix on their original addressed ports. -/
noncomputable def CellFault.cellMatrix (fault : CellFault p) (i : I) :
    FlaggedCoupling.CellMatrix p i :=
  install p i (fault.operators p).reverse.prod

omit [Fintype I] in
/-- The matrix of that one elementary replacement in application order. -/
theorem CellFault.cellMatrix_eq (fault : CellFault p) (i : I) :
    fault.cellMatrix p i = install p i
      (eval (fault.after.map (GateSpec.addressed p)) * fault.replacement *
        eval (fault.before.map (GateSpec.addressed p))) := by
  simp only [CellFault.cellMatrix, CellFault.operators, List.reverse_append, List.reverse_cons,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one, gateOps_reverse_prod]

private noncomputable def placedOp (i : I) (A : LocalMatrix p) :
    Matrix (Grid I p) (Grid I p) ℂ :=
  ManyBody.place (X := System I p) ((FlaggedCoupling.geometry I).cell i) (install p i A)

private theorem placed_prod (i : I) (gs : List (LocalMatrix p)) :
    (gs.map (placedOp p i)).prod = placedOp p i gs.prod := by
  induction gs with
  | nil => simp only [List.map_nil, List.prod_nil, placedOp, install_one, ManyBody.place_one]
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons, ih, placedOp, install_mul, ManyBody.place_mul]

/-- The full list of placed native matrices. In each cell the order is
chronological. Cells themselves are applied in the given order and
operate on disjoint registers when the coordinates are distinct. -/
noncomputable def scheduleOperators (coords : List I) (gs : I → List (LocalMatrix p)) :
    List (Matrix (Grid I p) (Grid I p) ℂ) :=
  coords.flatMap fun i => (gs i).map (placedOp p i)

private theorem schedule_eval_eq_prod (coords : List I) (gs : I → List (LocalMatrix p)) :
    (scheduleOperators p coords gs).reverse.prod =
      (coords.reverse.map fun i => placedOp p i (gs i).reverse.prod).prod := by
  induction coords with
  | nil => rfl
  | cons i coords ih =>
    simp only [scheduleOperators, List.flatMap_cons, List.reverse_append, List.reverse_cons,
      List.prod_append, List.map_append, List.map_singleton, List.prod_cons, List.prod_nil,
      mul_one, ← List.map_reverse, placed_prod] at ih ⊢
    rw [ih]

/-- Every elementary location is evaluated in the full placed circuit.
Grouping the chronological product by coordinate gives the same
operator as the actual layer of composed three-port cells. -/
theorem schedule_eval_eq_layer (coords : List I) (hn : coords.Nodup) (hall : ∀ i, i ∈ coords)
    (gs : I → List (LocalMatrix p)) :
    (scheduleOperators p coords gs).reverse.prod =
      FlaggedCoupling.evalLayer p (fun i => install p i (gs i).reverse.prod) := by
  rw [schedule_eval_eq_prod,
    FlaggedCoupling.evalLayer_prod p _ coords.reverse (List.nodup_reverse.mpr hn)
      (fun i => by simpa using hall i)]
  rfl

/-- The expanded, scratch-free native schedule realizes the exact
factory coupling at its physical unit gain. -/
theorem ideal_schedule_eq (coords : List I) (hn : coords.Nodup) (hall : ∀ i, i ∈ coords) :
    (scheduleOperators p coords (fun _ => gateOps p (cellSteps p))).reverse.prod =
      (FlaggedCoupling.circuit p (1 : FlaggedCoupling.Word I p)).op := by
  rw [schedule_eval_eq_layer p coords hn hall, ← FlaggedCoupling.evalLayer_ideal]
  congr 1
  funext i
  exact ideal_local_matrix p i

/-- Leave every other coordinate and every other gate ideal. -/
noncomputable def operatorsWithFault (j : I) (fault : CellFault p) (coords : List I) :
    List (Matrix (Grid I p) (Grid I p) ℂ) :=
  scheduleOperators p coords fun i =>
    if i = j then fault.operators p else gateOps p (cellSteps p)

/-- The physical one-location fault, evaluated in the expanded schedule,
is precisely the composed replacement cell used by the factory theorem. -/
theorem fault_schedule_eq (coords : List I) (hn : coords.Nodup) (hall : ∀ i, i ∈ coords)
    (j : I) (fault : CellFault p) :
    (operatorsWithFault p j fault coords).reverse.prod =
      FlaggedCoupling.evalLayer p (FlaggedCoupling.replaceAt p
        (fun i => FlaggedCoupling.cellMatrix p i 1) j (fault.cellMatrix p j)) := by
  rw [operatorsWithFault, schedule_eval_eq_layer p coords hn hall]
  congr 1
  funext i
  by_cases h : i = j
  · subst i
    simp [FlaggedCoupling.replaceAt, CellFault.cellMatrix]
  · rw [ite_eq_right h]
    simpa only [FlaggedCoupling.replaceAt, dite_eq_right (Ne.symm h)] using ideal_local_matrix p i

end FTQCLean.AharonovBenOr.ElementaryCoupling

end

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Digits
import FTQCLean.FT.AharonovBenOr.Network.Basis.RepeatedInput

/-!
# The classical reading of the output

The measured output of a protected circuit is read by a fixed rule (`VotingRule`). It turns hardware
letters into digits, takes the vote of every block of sites, level by level, and turns the voted
digits into output letters. Only the number of levels depends on the circuit. An output letter is a
function of its own sites (`VotingRule.read_dependsOn`), so the rule does no computation across
output letters.
-/

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {A B C X Y Z E F S Q T : Ports}

/-!
## Functions of nearby entries
-/

/-- The entry `j` of `f x` is a function of the entries of `x` at the labels `i` with
`near i j`. -/
def DependsOn (f : Wire A X → Wire B T) (near : A → B → Prop) : Prop :=
  ∀ x y j, (∀ i, near i j → x i = y i) → f x j = f y j

theorem DependsOn.comp {f : Wire A X → Wire B Y} {g : Wire B Y → Wire C Z} {r : A → B → Prop}
    {s : B → C → Prop} (hg : DependsOn g s) (hf : DependsOn f r) :
    DependsOn (g ∘ f) fun i k => ∃ j, r i j ∧ s j k :=
  fun _ _ _ h => hg _ _ _ fun j hj => hf _ _ _ fun i hi => h i ⟨j, hi, hj⟩

theorem DependsOn.mono {f : Wire A X → Wire B Y} {r s : A → B → Prop} (h : DependsOn f r)
    (hr : ∀ i j, r i j → s i j) : DependsOn f s :=
  fun x y j h' => h x y j fun i hi => h' i (hr i j hi)

theorem load_dependsOn (a : Adapter X (words E Y)) :
    DependsOn (a.load : Wire A X → _) fun i j => i = j.1 :=
  fun _ _ j h => congrArg (fun z => a.embed z j.2) (h j.1 rfl)

theorem read_dependsOn (a : Adapter X (words E Y)) :
    DependsOn (a.read : _ → Wire B X) fun i j => i.1 = j :=
  fun _ _ _ h => congrArg a.report (funext fun k => h (_, k) rfl)

/-- The letter to which a site of the recursive code belongs. -/
def region.owner : (r : ℕ) → {A : Ports} → region S r A → A
  | 0, _, i => i
  | r + 1, _, i => (region.owner r i).1

theorem repetition_dependsOn (S : Ports) (r : ℕ) :
    DependsOn (Entrance.repetition S r : Wire A Q → _) fun i j => i = region.owner r j := by
  induction r generalizing A with
  | zero => exact fun _ _ j h => h j rfl
  | succ r ih =>
    intro x y j h
    exact ih _ _ j fun i hi => h i.1 (congrArg Prod.fst hi)

/-!
## The rule
-/

/-- Finite data that reads an output with letters `X`, written in hardware letters `T`, at every
depth: the vote in one block of sites, the hardware letters that spell a digit, and the digits that
spell an output letter. -/
structure VotingRule (T X : Ports) where
  {digits : Ports}
  {block : Ports}
  {spelling : Ports}
  {word : Ports}
  vote : Wire block digits → digits
  digit : Adapter digits (words spelling T)
  letter : Adapter X (words word digits)

namespace VotingRule

/-- The recursive vote. -/
def tally (vote : Wire S Q → Q) : (r : ℕ) → (B : Ports) → Wire (region S r B) Q → Wire B Q
  | 0, _ => id
  | r + 1, B => voted vote ∘ tally vote r (grid B S)

theorem tally_ballot {G : Alphabet Q} {m : ℕ} (R : Reader G S m) (r : ℕ) (B : Ports) :
    tally R.vote r B = R.ballot r B := by
  induction r generalizing B with
  | zero => rfl
  | succ r ih => exact congrArg (voted R.vote ∘ ·) (ih (grid B S))

theorem tally_dependsOn (vote : Wire S Q → Q) (r : ℕ) :
    DependsOn (tally vote r B) fun i j => region.owner r i = j := by
  induction r generalizing B with
  | zero => exact fun _ _ j h => h j rfl
  | succ r ih =>
    intro x y j h
    exact congrArg vote (funext fun k => ih x y (j, k) fun i hi => h i (congrArg Prod.fst hi))

variable (V : VotingRule T X)

/-- The physical output wires at depth `r`. -/
def wires (r : ℕ) (B : Ports) : Ports := grid (region V.block r (grid B V.word)) V.spelling

/-- The output letter to which a physical wire belongs. -/
def owner (r : ℕ) (B : Ports) (i : V.wires r B) : B := (region.owner r i.1).1

def read (r : ℕ) (B : Ports) : Wire (V.wires r B) T → Wire B X :=
  V.letter.read ∘ tally V.vote r (grid B V.word) ∘ V.digit.read

/-- An output letter is computed from its own wires alone. -/
theorem read_dependsOn (r : ℕ) (B : Ports) :
    DependsOn (V.read r B) fun i j => V.owner r B i = j := by
  refine ((Network.read_dependsOn V.letter).comp ((tally_dependsOn V.vote r).comp
    (Network.read_dependsOn V.digit))).mono ?_
  rintro i j ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
  rfl

/-- The function `f` is the rule `V` with `r` levels, up to the names of the wires. -/
def Reads (r : ℕ) (f : Wire A T → Wire B X) : Prop :=
  ∃ e : A ≃ V.wires r B, ∀ y, f y = V.read r B (y ∘ e.symm)

end VotingRule

end

end FTQCLean.AharonovBenOr.Network

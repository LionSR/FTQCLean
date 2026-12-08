/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-! # Serial cuts of an onsite product of gates -/

open Matrix

namespace FTQCLean.AddressedOnsiteClock

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

local notation "LocalOp" => Matrix A A ℂ
local notation "WordOp" => Matrix (I → A) (I → A) ℂ

/-- Leftmost coordinate acts first. A list records occurrences rather
than silently identifying repeated coordinates. -/
noncomputable def run (U : I → LocalOp) : List I → WordOp
  | [] => 1
  | j :: rest => run U rest * ManyBody.placeAt (X := fun _ : I => A) j (U j)

/-- For a traversal without repetitions, a partial serial program acts
by the requested gate on the sites visited so far. -/
theorem run_eq (U : I → LocalOp) (xs : List I) (hn : xs.Nodup) :
    run U xs = Matrix.piKronecker (fun i => if i ∈ xs then U i else 1) := by
  induction xs with
  | nil => simpa only [run, List.not_mem_nil, ite_false] using
      Matrix.piKronecker_one.symm
  | cons j rest ih =>
    obtain ⟨hj, hr⟩ := List.nodup_cons.mp hn
    rw [run, ih hr, ManyBody.placeAt_eq_piKronecker, Matrix.piKronecker_mul]
    congr 1
    funext i
    by_cases hi : i = j
    · subst i
      simp [hj]
    · simp [hi]

/-- At a cut of a complete traversal the addressed gate at a faulted
wire absorbs the idle in the correct time order. Each other gate
retains its original matrix. -/
theorem run_cut (U : I → LocalOp) (pre post : List I)
    (hn : (pre ++ post).Nodup) (hall : ∀ i, i ∈ pre ++ post) (j : I) (K : LocalOp) :
    run U post * ManyBody.placeAt (X := fun _ : I => A) j K * run U pre =
      Matrix.piKronecker (Function.update U j (if j ∈ pre then K * U j else U j * K)) := by
  obtain ⟨ha, hb, hd⟩ := List.nodup_append.mp hn
  rw [run_eq U post hb, run_eq U pre ha, ManyBody.placeAt_eq_piKronecker,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1
  funext i
  have hi := List.mem_append.mp (hall i)
  by_cases hij : i = j
  · subst i
    rcases hi with hp | hs
    · have hs : j ∉ post := fun hs => hd j hp j hs rfl
      simp [hp, hs]
    · have hp : j ∉ pre := fun hp => hd j hp j hs rfl
      simp [hp, hs]
  · rcases hi with hp | hs
    · have hs : i ∉ post := fun hs => hd i hp i hs rfl
      simp [hij, hp, hs]
    · have hp : i ∉ pre := fun hp => hd i hp i hs rfl
      simp [hij, hp, hs]

/-- An empty idle gives the same parallel onsite product, on every
joint input rather than only on computational basis states. -/
theorem run_split (U : I → LocalOp) (pre post : List I)
    (hn : (pre ++ post).Nodup) (hall : ∀ i, i ∈ pre ++ post) :
    run U post * run U pre = Matrix.piKronecker U := by
  obtain ⟨ha, hb, hd⟩ := List.nodup_append.mp hn
  rw [run_eq U post hb, run_eq U pre ha, Matrix.piKronecker_mul]
  congr 1
  funext i
  rcases List.mem_append.mp (hall i) with hp | hs
  · have hs : i ∉ post := fun hs => hd i hp i hs rfl
    simp [hp, hs]
  · have hp : i ∉ pre := fun hp => hd i hp i hs rfl
    simp [hp, hs]

section Labelled

variable {G : Type}

/-- The chronological occurrences that act on the chosen lane. -/
def project (i : I) (xs : List (I × G)) : List G :=
  xs.filterMap fun (j, g) => if j = i then some g else none

omit [Fintype I] in
theorem project_append (i : I) (xs ys : List (I × G)) :
    project i (xs ++ ys) = project i xs ++ project i ys :=
  List.filterMap_append

/-- A labelled tick acts on just its own lane. Repeated labels may
appear at different positions or act on different lanes. -/
noncomputable def runLabelled (U : I → G → LocalOp) : List (I × G) → WordOp
  | [] => 1
  | (j, g) :: xs => runLabelled U xs * ManyBody.placeAt (X := fun _ : I => A) j (U j g)

/-- The same chronological product in the local basis. -/
noncomputable def runLocal (U : G → LocalOp) : List G → LocalOp
  | [] => 1
  | g :: xs => runLocal U xs * U g

theorem runLocal_append (U : G → LocalOp) (xs ys : List G) :
    runLocal U (xs ++ ys) = runLocal U ys * runLocal U xs := by
  induction xs with
  | nil => simp [runLocal]
  | cons g xs ih => simp [runLocal, ih, Matrix.mul_assoc]

theorem runLabelled_eq (U : I → G → LocalOp) (xs : List (I × G)) :
    runLabelled U xs = Matrix.piKronecker (fun i => runLocal (U i) (project i xs)) := by
  induction xs with
  | nil =>
    simpa only [runLabelled, project, List.filterMap_nil, runLocal] using
      Matrix.piKronecker_one.symm
  | cons x xs ih =>
    obtain ⟨j, g⟩ := x
    rw [runLabelled, ih, ManyBody.placeAt_eq_piKronecker, Matrix.piKronecker_mul]
    congr 1
    funext i
    by_cases h : i = j
    · subst i
      simp [project, runLocal]
    · simp [project, h, Ne.symm h]

end Labelled

end FTQCLean.AddressedOnsiteClock

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Environment
import FTQCLean.FT.AharonovBenOr.Network.Induction.Columns

/-!
# Reports at a cut

Projections of classical reports through a level of recursion, panels of readers, and the interfaces
that determine a report.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

/-!
## Which classical reports can be seen at a cut?

Population refers to a nonzero entry in the operator span of a
fixed fault pattern. A bad output interface is closed under all
matrices on its own wires.
-/

def Populated (U : Space Q B A) (x : Wire B Q) : Prop :=
  ∃ M ∈ U, ∃ z, M x z ≠ 0

def Off (β : B → Bool) (x y : Wire B Q) : Prop :=
  ∀ i, β i = false → x i = y i

def Stable (U : Space Q B A) (f : Wire B Q → O) : Prop :=
  ∀ β, LeftClosed U β → ∀ x y, Populated U x → Off β x y → f x = f y

theorem bank_nonzero {R : B → Mat Q S} {x : Wire B Q} {y : Wire B S}
    (h : bank R x y ≠ 0) (i : B) : R i (x i) (y i) ≠ 0 :=
  (prod_ne_zero_iff.mp h) i (mem_univ _)

theorem LeftClosed.populate (h : LeftClosed U β) {x y : Wire B Q}
    (hx : Populated U x) (hy : Off β x y) : Populated U y := by
  obtain ⟨M, hm, z, hz⟩ := hx
  let R : B → Mat Q Q := fun i =>
    if β i then Matrix.single (y i) (x i) 1 else 1
  have hr : Allows Scalar β R := by
    intro i hi
    exact ⟨1, by simp [R, hi]⟩
  have he (a : Wire B Q) (i : B) : R i (y i) (a i) = if x i = a i then 1 else 0 := by
    cases hβ : β i
    · simp [R, hβ, Matrix.one_apply, hy i hβ]
    by_cases ha : x i = a i <;> simp [R, hβ, ha]
  have hR (a : Wire B Q) : bank R y a = if a = x then 1 else 0 := by
    change ∏ i, R i (y i) (a i) = _
    split
    · rename_i ha
      subst a
      simp only [he, ↓reduceIte, prod_const_one]
    · rename_i ha
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      apply prod_eq_zero (mem_univ i)
      rw [he, ite_eq_right (Ne.symm hi)]
  refine ⟨_, h hm hr, z, ?_⟩
  simpa [Matrix.mul_apply, hR] using hz

/-!
## Stability of a readout from its one-coordinate tests

A sequence of changes on flagged wires stays in the populated
set. This fact is used when the damaged set spans several
children of another block.
-/

def Adjacent (x y : Wire B Q) : Prop :=
  ∃ i, ∀ j, j ≠ i → x j = y j

theorem stable_of_adjacent (f : Wire B Q → O)
    (h : ∀ x y, Populated U x → Populated U y → Adjacent x y → f x = f y) :
    Stable U f := by
  intro β hb x y hx hy
  suffices he : ∀ T : Finset B,
      f x = f (fun i => if i ∈ T then y i else x i) by simpa using he univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T _ ih =>
    let a : Wire B Q := fun j => if j ∈ T then y j else x j
    let b : Wire B Q := fun j => if j ∈ insert i T then y j else x j
    have hp (R : Finset B) : Populated U (fun j => if j ∈ R then y j else x j) := by
      apply hb.populate hx
      intro j hj
      change x j = if j ∈ R then y j else x j
      split
      · exact hy _ hj
      rfl
    have he : Adjacent a b := by
      refine ⟨i, fun j hj => ?_⟩
      simp only [a, b, mem_insert, hj, false_or]
    exact ih.trans (h a b (hp _) (hp _) he)

/-!
## Reports at a populated block interface

A healthy write determines its classical label even after changing
one additional coordinate. The actual choice of a damaged output
matrix is otherwise unrestricted.
-/

/-- The code has one more unit of classical readout margin beyond
the support of an admissible write. -/
structure Coding.Margin (c : Coding Q S) : Prop where
  same : ∀ R, c.cut.write R → ∀ x a, R x a ≠ 0 → c.report x = a
  extra : ∀ R, c.cut.write R → ∀ x a, R x a ≠ 0 → ∀ y : Wire S Q,
    Adjacent x y → c.report y = a

def Insensitive (U : Space Q B A) (β : B → Bool) (f : Wire B Q → O) : Prop :=
  ∀ x y, Populated U x → Off β x y → f x = f y

theorem insensitive_clean (U : Space Q B A) (f : Wire B Q → O) :
    Insensitive U (Clean B) f := by
  intro x y _ h
  rw [show x = y from funext fun i => h i rfl]

theorem Fits.population (h : Fits c.cut U V) {x : Wire B (words S Q)}
    (hx : Populated V x) :
    ∃ (R : B → Mat (words S Q) Q) (a : Wire B Q),
      Allows c.cut.write h.output R ∧ Populated U a ∧ bank R x a ≠ 0 := by
  obtain ⟨M, hm, z, hz⟩ := hx
  suffices step : ∀ T ∈ c.cut.through h.input h.output U, T x z ≠ 0 →
      ∃ (R : B → Mat (words S Q) Q) (a : Wire B Q),
      Allows c.cut.write h.output R ∧ Populated U a ∧ bank R x a ≠ 0 from
    step M (h.inside hm) hz
  intro T ht
  induction ht using Submodule.span_induction with
  | mem T ht =>
    obtain ⟨L, R, G, _, hr, hg, rfl⟩ := ht
    intro hn
    rw [Matrix.mul_apply] at hn
    obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hn
    have he := left_ne_zero_of_mul hb
    rw [Matrix.mul_apply] at he
    obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero he
    exact ⟨R, a, hr, ⟨G, hg, b, right_ne_zero_of_mul ha⟩, left_ne_zero_of_mul ha⟩
  | zero => simp
  | add T W _ _ ih jh =>
    intro he
    by_cases hx : T x z = 0
    · apply jh
      simpa only [Matrix.add_apply, hx, zero_add] using he
    exact ih hx
  | smul a T _ ih =>
    intro he
    exact ih (right_ne_zero_of_mul (show a * T x z ≠ 0 from he))

/-!
## Diagonal selection at a simulation cut

Selecting a report commutes with arbitrary operators on a damaged
interface whenever its populated words are insensitive there. The
selected subspace therefore has the same permitted input and output
masks.
-/

section

variable [DecidableEq O] {f : Wire B Q → O} {z : O}

def selectReport (f : Wire B Q → O) (z : O) : Act Q B A →ₗ[ℂ] Act Q B A where
  toFun M := Matrix.fiberProj f z * M
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

def selected (f : Wire B Q → O) (z : O) (U : Space Q B A) : Space Q B A :=
  U.map (selectReport f z)

theorem selected_mem (f : Wire B Q → O) (z : O) {M : Act Q B A} (hm : M ∈ U) :
    Matrix.fiberProj f z * M ∈ selected f z U := ⟨_, hm, rfl⟩

omit [DecidableEq O] in
theorem off_of_bank {L : B → Mat Q Q} (hl : Allows Scalar β L)
    {x y : Wire B Q} (h : bank L x y ≠ 0) : Off β y x := by
  intro i hi
  obtain ⟨a, ha⟩ := hl i hi
  have hh := bank_nonzero h i
  rw [ha, Matrix.smul_apply, Matrix.one_apply] at hh
  by_contra hne
  simp [Ne.symm hne] at hh

theorem test_through {L : Matrix (Wire B Q) (Wire C D) ℂ} {M : Act D C A}
    {g : Wire C D → O}
    (h : ∀ x y a, L x y ≠ 0 → M y a ≠ 0 → g y = f x) :
    Matrix.fiberProj f z * (L * M) = L * (Matrix.fiberProj g z * M) := by
  ext x a
  rw [Matrix.fiberProj, Matrix.fiberProj, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.mul_apply,
    Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.diagonal_mul]
  by_cases hl : L x y = 0
  · simp [hl]
  by_cases hm : M y a = 0
  · simp [hm]
  rw [h x y a hl hm, mul_left_comm]

theorem LeftClosed.selected (h : LeftClosed U β) (hf : Insensitive U β f) (z : O) :
    LeftClosed (Network.selected f z U) β := by
  rintro _ ⟨M, hm, rfl⟩ L hl
  change bank L * (Matrix.fiberProj f z * M) ∈ _
  have he := test_through (L := bank L) (M := M) (g := f) (f := f) (z := z)
    (fun x y a hl' hm' => hf y x ⟨M, hm, a, hm'⟩ (off_of_bank hl hl'))
  rw [← he]
  exact selected_mem _ _ (h hm hl)

theorem RightClosed.selected (h : RightClosed U α) (f : Wire B Q → O) (z : O) :
    RightClosed (Network.selected f z U) α := by
  rintro _ ⟨M, hm, rfl⟩ L hl
  change Matrix.fiberProj f z * M * bank L ∈ _
  rw [Matrix.mul_assoc]
  exact selected_mem _ _ (h hm hl)

end

/-!
## A stronger invariant after each substitution

On every populated word, changing a letter cannot change the
composed report. Iteration along the free coordinates then proves
the cut invariant for the next reduction.
-/

theorem Coding.Margin.agree (hc : c.Margin) {R : B → Mat (words S Q) Q}
    (hr : Allows c.cut.write β R) {a : Wire B Q} {x : Wire B (words S Q)}
    (hx : bank R x a ≠ 0) : Off β a (c.report ∘ x) :=
  fun i hi => (hc.same _ (hr i hi) _ _ (bank_nonzero hx i)).symm

theorem Fits.report_stable {W : Space Q (grid B S) (grid A S)}
    (h : Fits c.cut U (grouping W)) (hc : c.Margin)
    {f : Wire B Q → O} (hf : Insensitive U h.output f) :
    Stable W (f ∘ c.classicalRead B) := by
  apply stable_of_adjacent
  intro x y hx _ hxy
  obtain ⟨i, hi⟩ := hxy
  have hx' : Populated (grouping W) (collect B S Q x) := by
    obtain ⟨M, hm, z, hz⟩ := hx
    refine ⟨_, blocks_mem hm, collect A S Q z, ?_⟩
    simpa only [blocks, Matrix.submatrix_apply, Equiv.symm_apply_apply] using hz
  obtain ⟨R, a, hr, ha, he⟩ := h.population hx'
  have hy : Off h.output a (c.classicalRead B y) := by
    intro j hj
    refine (hc.extra _ (hr j hj) _ _ (bank_nonzero he j) _ ⟨i.2, fun t ht => ?_⟩).symm
    exact hi (j, t) (fun e => ht (congrArg Prod.snd e))
  exact (hf _ _ ha (hc.agree hr he)).symm.trans (hf _ _ ha hy)

/-!
## Passing a report projector through a complete recursive level

The projector is moved through each writer in the interface span.
Damaged writes may be arbitrary. On populated rows the coarser
report is insensitive to the damaged outputs.
-/

section

variable [DecidableEq O] {f : Wire B Q → O} {W : Space Q (grid B S) (grid A S)}

theorem Fits.selected_terms (h : Fits c.cut U V) (hc : c.Margin)
    (hf : Insensitive U h.output f) (z : O) {M : Act (words S Q) B A}
    (hm : M ∈ V) :
    Matrix.fiberProj (fun x : Wire B (words S Q) => f (c.report ∘ x)) z * M ∈
      c.cut.through h.input h.output (selected f z U) := by
  let T := c.cut.through h.input h.output (selected f z U)
  let D : Act (words S Q) B B := Matrix.fiberProj (fun x : Wire B (words S Q) => f (c.report ∘ x)) z
  refine Submodule.span_induction (p := fun (N : Act (words S Q) B A) _ => D * N ∈ T)
    ?_ ?_ ?_ ?_ (h.inside hm)
  · rintro _ ⟨L, R, G, hl, hr, hg, rfl⟩
    have he : D * (bank R * G) = bank R * (Matrix.fiberProj f z * G) := by
      refine test_through (f := fun x : Wire B (words S Q) => f (c.report ∘ x)) ?_
      intro x y a hx hy
      exact hf _ _ ⟨G, hg, a, hy⟩ (hc.agree hr hx)
    rw [← Matrix.mul_assoc, he]
    exact c.cut.factor hl hr (selected_mem _ _ hg)
  · rw [Matrix.mul_zero]
    exact T.zero_mem
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add]
    exact T.add_mem hx hy
  · intro a X _ hx
    rw [Matrix.mul_smul]
    exact T.smul_mem _ hx

theorem blocks_selected (c : Coding Q S) (f : Wire B Q → O) (z : O)
    (M : Act Q (grid B S) (grid A S)) :
    blocks (Matrix.fiberProj (f ∘ c.classicalRead B) z * M) =
      Matrix.fiberProj (fun x : Wire B (words S Q) => f (c.report ∘ x)) z * blocks M := by
  ext x y
  rw [blocks, Matrix.submatrix_apply, Matrix.fiberProj, Matrix.fiberProj, Matrix.diagonal_mul,
    Matrix.diagonal_mul]
  rfl

def Fits.project (h : Fits c.cut U (grouping W)) (hc : c.Margin)
    (hf : Insensitive U h.output f) (z : O) :
    Fits c.cut (selected f z U) (grouping (selected (f ∘ c.classicalRead B) z W)) where
  input := h.input
  output := h.output
  before := RightClosed.selected h.before f z
  after := LeftClosed.selected h.after hf z
  inside := by
    rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
    change blocks (Matrix.fiberProj (f ∘ c.classicalRead B) z * M) ∈ _
    rw [blocks_selected]
    exact h.selected_terms hc hf z (blocks_mem hm)

end

/-!
## Selecting the first healthy interface

The input to the induction can be completely unencoded. A clean
parent path then gives a clean cut before we have the stronger
stability invariant for higher levels.
-/

namespace Book.LocalRule

/-- On a clean parent path the outputs of the grown circuit are clean, for every boundary. -/
theorem clean_output {b : Boundary Q (words S Q)} (l : P.LocalRule b k) (h : J × Fin m → Bool)
    (ha : ∀ j, promote k h j = false)
    (u : Net G J A B) :
    ∃ e : Fits b (u.path (promote k h)) (grouping ((P.grow u).path h)),
      ∀ i, e.output i = false := by
  induction u with
  | gate j g =>
    rw [grow, Net.path_index, Net.path, ha j, ite_eq_right (by decide)]
    have hh : tally (h ∘ Prod.mk j) ≤ k := by
      simpa only [promote, decide_eq_false_iff_not, not_lt] using ha j
    exact ⟨Fits.good (l g _ hh), fun _ => rfl⟩
  | thenDo u v hu hv =>
    obtain ⟨a, _⟩ := hu
    obtain ⟨d, hd⟩ := hv
    rw [grow, Net.path, Net.path]
    exact ⟨(d.compose a).restrict (grouping_serial _), hd⟩
  | both u v hu hv =>
    obtain ⟨a, ha'⟩ := hu
    obtain ⟨d, hd⟩ := hv
    rw [grow, Net.path, Net.path, Net.path]
    refine ⟨(a.tensor d).restrict (grouping_parallel _), ?_⟩
    intro i
    cases i with
    | inl i => exact ha' i
    | inr i => exact hd i
  | wires u i o hu =>
    obtain ⟨a, ha'⟩ := hu
    rw [grow, Net.path, Net.path]
    exact ⟨(a.reroute o i).restrict (grouping_route o i), fun j => ha' (o j)⟩

variable (l : P.LocalRule c.cut k) (h : J × Fin m → Bool)

include l in
theorem prepared (u : Net G J A B) (f : Wire B Q → O)
    (hf : Stable (u.path (promote k h)) f ∨ ∀ j, promote k h j = false) :
    ∃ e : Fits c.cut (u.path (promote k h)) (grouping ((P.grow u).path h)),
      Insensitive (u.path (promote k h)) e.output f := by
  rcases hf with hf | hf
  · let e := l.fit c.letter h u
    exact ⟨e, hf _ e.after⟩
  obtain ⟨e, he⟩ := clean_output l h hf u
  refine ⟨e, ?_⟩
  rw [show e.output = Clean B from funext he]
  exact insensitive_clean _ _

end Book.LocalRule

/-!
## Finding a contributing branch after a selection

Support of an arbitrary coherent sum is bounded by the union of
the supports of the summands. We apply this twice without ever
assigning probabilities to individual summands.
-/

theorem contributing {X : Type} [AddCommGroup X] [Module ℂ X]
    {D : Set X} {M : X} (hm : M ∈ Submodule.span ℂ D) (f : X →ₗ[ℂ] ℂ)
    (hn : f M ≠ 0) : ∃ N ∈ D, f N ≠ 0 := by
  by_contra! h
  have ht : Submodule.span ℂ D ≤ LinearMap.ker f := Submodule.span_le.mpr h
  exact hn (ht hm)

def entryAfter (x : Wire B Q) (z : Wire C Q) (T : Act Q A C) : Act Q B A →ₗ[ℂ] ℂ where
  toFun M := (M * T) x z
  map_add' M N := by rw [Matrix.add_mul, Matrix.add_apply]
  map_smul' a M := by rw [Matrix.smul_mul]; rfl

def entryBefore (x : Wire C Q) (z : Wire A Q) (T : Act Q C B) : Act Q B A →ₗ[ℂ] ℂ where
  toFun M := (T * M) x z
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_apply]
  map_smul' a M := by rw [Matrix.mul_smul]; rfl

theorem contributing_pair {V : Space Q C B} {x : Wire C Q}
    (h : Populated (serial V U) x) :
    ∃ (M : Act Q C B) (N : Act Q B A) (z : Wire A Q),
      M ∈ V ∧ N ∈ U ∧ (M * N) x z ≠ 0 := by
  obtain ⟨M, hm, z, hn⟩ := h
  have he : entryAfter x z (1 : Act Q A A) M ≠ 0 := by
    change (M * (1 : Act Q A A)) x z ≠ 0
    rwa [Matrix.mul_one]
  obtain ⟨_, ⟨P, hp, T, ht, rfl⟩, hh⟩ := contributing hm _ he
  refine ⟨_, _, z, hp, ht, ?_⟩
  change (P * T * (1 : Act Q A A)) x z ≠ 0 at hh
  rwa [Matrix.mul_one] at hh

theorem populated_group {W : Space Q (grid B S) (grid A S)}
    {x : Wire (grid B S) Q} (hx : Populated W x) :
    Populated (grouping W) (collect B S Q x) := by
  obtain ⟨M, hm, z, hz⟩ := hx
  refine ⟨_, blocks_mem hm, collect A S Q z, ?_⟩
  simpa only [blocks, Matrix.submatrix_apply, Equiv.symm_apply_apply] using hz

theorem Populated.mono {W : Space Q B A} {x : Wire B Q}
    (hx : Populated U x) (h : U ≤ W) : Populated W x := by
  obtain ⟨M, hm, z, hz⟩ := hx
  exact ⟨M, h hm, z, hz⟩

/-!
## Contracting a bank of terminal decoders

A fine record determines an occupied coarse basis vector. If a
wire arrives from a damaged block its value can be changed using
left closure. The decoder is constrained only for healthy inputs.
-/

section

def bankSpan (W : B → Space Q S S) : Space (words S Q) B B :=
  Submodule.span ℂ {T | ∃ H : B → Mat (words S Q) (words S Q),
    (∀ i, H i ∈ W i) ∧ T = bank (Q := words S Q) (X := words S Q) H}

variable {W : B → Space Q S S}

/-- Every nonzero output of a recovered network comes from single terms on each output block and
a nonzero output of the ideal network. -/
theorem contributing_word {I : (A → Mat Q (words S Q)) → Prop}
    {O : (B → Mat (words S Q) Q) → Prop}
    (hv : V ≤ Submodule.span ℂ {T | ∃ (L : A → Mat Q (words S Q)) (R : B → Mat (words S Q) Q)
      (G : Act Q B A), I L ∧ O R ∧ G ∈ U ∧ T = bank R * G * bank L})
    {x : Wire B (words S Q)} (hx : Populated (serial (bankSpan W) V) x) :
    ∃ (H : B → Mat (words S Q) (words S Q)) (R : B → Mat (words S Q) Q) (a : Wire B Q),
      (∀ i, H i ∈ W i) ∧ O R ∧ Populated U a ∧ ∀ i, (H i * R i) (x i) (a i) ≠ 0 := by
  obtain ⟨M, N, z, hm, hn, he⟩ := contributing_pair hx
  obtain ⟨_, ⟨H, hh, rfl⟩, he'⟩ := contributing hm (entryAfter x z N) he
  obtain ⟨_, ⟨L, R, G, _, hr, hg, rfl⟩, hf⟩ :=
    contributing (hv hn) (entryBefore x z (bank H)) he'
  change (bank H * (bank R * G * bank L)) x z ≠ 0 at hf
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, bank_mul, Matrix.mul_apply] at hf
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hf
  have h₁ := left_ne_zero_of_mul hb
  rw [Matrix.mul_apply] at h₁
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero h₁
  exact ⟨H, R, a, hh, hr, ⟨G, hg, b, right_ne_zero_of_mul ha⟩,
    bank_nonzero (left_ne_zero_of_mul ha)⟩

def Decodes (c : Coding Q S) (vote : Wire S Q → Q)
    (child : S → Bool) (W : Space Q S S) : Prop :=
  ∀ H ∈ W, ∀ R : Matrix (Wire S Q) Q ℂ, c.cut.write R → ∀ x a, (H * R) x a ≠ 0 →
    ∀ y : Wire S Q, Off child x y → vote y = a

def voted (vote : Wire S Q → Q) (x : Wire (grid B S) Q) : Wire B Q :=
  fun i => vote (collect B S Q x i)

/-- **A bank of decoders contracts a damaged record.** If the ideal network `U` is closed under
changes on the wires marked by `m`, and at every healthy output the decoder returns the value
encoded by the term that produced its block, then the decoded record differs from a possible
record of `U` only at the damaged outputs. -/
theorem contributing_vote {I : (A → Mat Q (words S Q)) → Prop}
    (O : B → Mat (words S Q) Q → Prop) {β m : B → Bool} (hm : LeftClosed U m)
    (hv : V ≤ Submodule.span ℂ {T | ∃ (L : A → Mat Q (words S Q)) (R : B → Mat (words S Q) Q)
      (G : Act Q B A), I L ∧ (∀ i, m i = false → O i (R i)) ∧ G ∈ U ∧ T = bank R * G * bank L})
    {vote : Wire S Q → Q} {δ : grid B S → Bool} {x y : Wire (grid B S) Q}
    (hd : ∀ i, β i = false → ∀ H ∈ W i, ∀ R : Matrix (Wire S Q) Q ℂ, O i R →
      ∀ x a, (H * R) x a ≠ 0 →
      ∀ y : Wire S Q, Off (fun j => δ (i, j)) x y → vote y = a)
    (hx : Populated (serial (bankSpan W) V) (collect B S Q x)) (hy : Off δ x y) :
    ∃ a, Populated U a ∧ Off β a (voted vote y) := by
  obtain ⟨H, R, a, hh, hr, ha, hn⟩ := contributing_word hv hx
  refine ⟨fun i => if m i then voted vote y i else a i,
    LeftClosed.populate hm ha ?_, ?_⟩
  · intro i hi
    simp [hi]
  intro i hi
  change (if m i then voted vote y i else a i) = voted vote y i
  split
  · rfl
  rename_i he
  have he' : m i = false := Bool.eq_false_iff.mpr he
  exact (hd i hi _ (hh i) _ (hr i he') _ _ (hn i) (collect B S Q y i)
      (fun j hj => hy (i, j) hj)).symm

theorem Fits.contract_readout (h : Fits c.cut U V) {vote : Wire S Q → Q}
    {δ : grid B S → Bool} {x y : Wire (grid B S) Q}
    (hd : ∀ i, β i = false → Decodes c vote (fun j => δ (i, j)) (W i))
    (hx : Populated (serial (bankSpan W) V) (collect B S Q x)) (hy : Off δ x y) :
    ∃ a, Populated U a ∧ Off β a (voted vote y) :=
  contributing_vote (fun _ => c.cut.write) h.after h.inside hd hx hy

end

/-!
## A physical panel of readers

One copy of the finite decoder is placed per output. The panel
retains every occurrence name and its full runtime. The factor
statement is first proved on product histories, then extended to
the path space used for joint faults.
-/

section

variable {R : Net G (Fin m) S S} {tag : B → Fin m → J}

structure Panel (R : Net G (Fin m) S S) (tag : B → Fin m → J) where
  net : Net G J (grid B S) (grid B S)
  time : net.ticks = R.ticks
  space : net.space = Fintype.card B * R.space
  timed : R.Timed → net.Timed
  loc : ∀ j ∈ net.events, ∃ i, ∃ a ∈ R.events, tag i a = j
  once : R.events.Nodup →
    (∀ i a j b, tag i a = tag j b → i = j ∧ a = b) → net.events.Nodup
  factors : ∀ (h : J → Bool) (d : Hardware G J) (l : (net.run h d).Index),
    ∃ H : B → Mat (words S Q) (words S Q),
      (∀ i, H i ∈ R.path (h ∘ tag i)) ∧ blocks ((net.run h d).op l) = bank H

namespace Panel

theorem span (u : Panel R tag) (h : J → Bool) (hn : u.net.events.Nodup) :
    grouping (u.net.path h) ≤ bankSpan (fun i => R.path (h ∘ tag i)) := by
  rintro _ ⟨M, hm, rfl⟩
  rw [Net.path_eq_span_histories _ _ hn] at hm
  let T := bankSpan (fun i => R.path (h ∘ tag i))
  refine Submodule.span_induction (p := fun m _ => blocks m ∈ T) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨d, i, rfl⟩
    exact Submodule.subset_span (u.factors h d i)
  · exact T.zero_mem
  · intro a b _ _ ha hb
    exact T.add_mem ha hb
  · intro c a _ ha
    exact T.smul_mem c ha

def oneRow (S : Ports) : grid one S ≃ S :=
  ⟨Prod.snd, Prod.mk (), fun _ => rfl, fun _ => rfl⟩

def single (R : Net G (Fin m) S S) (tag : one → Fin m → J) : Panel R tag where
  net := (R.index (tag ())).wires (oneRow S) (oneRow S)
  time := Net.ticks_index _ _
  space := by
    rw [Net.space, Net.space_index, show Fintype.card one = 1 from Fintype.card_unit, one_mul]
  timed := (Net.timed_index _ _).mpr
  loc := by
    intro j hj
    rw [Net.events, Net.events_index] at hj
    exact ⟨(), List.mem_map.mp hj⟩
  once hn ht := by
    rw [Net.events, Net.events_index]
    exact hn.map (fun a b h => (ht () a () b h).2)
  factors h d := by
    rw [Net.run]
    intro l
    let H := ((R.index (tag ())).run h d).op l
    have hh : H ∈ R.path (h ∘ tag ()) := by
      rw [← Net.path_index]
      exact Net.run_mem h d (R.index (tag ())) l
    refine ⟨fun _ => H, fun _ => hh, ?_⟩
    exact (one_bank (Q := words S Q) (X := words S Q) H).symm

end Panel

end

/-!
## Joining and reordering panels

Parallel composition takes equal time on every stripe. Only wire
bijections are used to restore the original order of the labels.
-/

namespace Panel

variable {R : Net G (Fin m) S S}

def pair (tag : side B C → Fin m → J)
    (u : Panel R (B := B) (fun i => tag (.inl i)))
    (v : Panel R (B := C) (fun i => tag (.inr i))) : Panel R tag where
  net := (u.net.both v.net).wires (splitGrid B C S) (splitGrid B C S)
  time := by rw [Net.ticks, Net.ticks, u.time, v.time, max_self]
  space := by
    change u.net.space + v.net.space = Fintype.card (B ⊕ C) * R.space
    rw [u.space, v.space, Fintype.card_sum, add_mul]
  timed h := ⟨u.timed h, v.timed h, u.time.trans v.time.symm⟩
  loc := by
    intro j hj
    rcases List.mem_append.mp (show j ∈ u.net.events ++ v.net.events from hj) with hj | hj
    · obtain ⟨i, hi⟩ := u.loc _ hj
      exact ⟨.inl i, hi⟩
    obtain ⟨i, hi⟩ := v.loc _ hj
    exact ⟨.inr i, hi⟩
  once hn ht := by
    rw [Net.events, Net.events, List.nodup_append]
    refine ⟨u.once hn ?_, v.once hn ?_, ?_⟩
    · intro i a j b h
      obtain ⟨he, ha⟩ := ht (.inl i) a (.inl j) b h
      exact ⟨Sum.inl.inj he, ha⟩
    · intro i a j b h
      obtain ⟨he, ha⟩ := ht (.inr i) a (.inr j) b h
      exact ⟨Sum.inr.inj he, ha⟩
    intro x hx y hy he
    obtain ⟨i, a, _, rfl⟩ := u.loc _ hx
    obtain ⟨j, b, _, rfl⟩ := v.loc _ hy
    cases (ht (.inl i) a (.inr j) b he).1
  factors h d := by
    rw [Net.run, Net.run]
    intro l
    obtain ⟨L, hl, he⟩ := u.factors h d l.1
    obtain ⟨M, hm, hg⟩ := v.factors h d l.2
    refine ⟨Sum.elim L M, ?_, ?_⟩
    · rintro (i | i)
      · exact hl i
      exact hm i
    change beside (blocks ((u.net.run h d).op l.1)) (blocks ((v.net.run h d).op l.2)) = _
    rw [he, hg, beside_bank]

def changeOrder (tag : B → Fin m → J) (e : B ≃ C)
    (u : Panel R (tag ∘ e.symm)) : Panel R tag where
  net := u.net.wires (gridMove S e) (gridMove S e)
  time := u.time
  space := u.space.trans (by rw [Fintype.card_congr e])
  timed := u.timed
  loc j hj := by
    obtain ⟨i, hi⟩ := u.loc j hj
    exact ⟨e.symm i, hi⟩
  once hn ht := by
    refine u.once hn ?_
    intro i a j b h
    obtain ⟨he, ha⟩ := ht (e.symm i) a (e.symm j) b h
    exact ⟨e.symm.injective he, ha⟩
  factors h d := by
    rw [Net.run]
    intro l
    obtain ⟨L, hl, he⟩ := u.factors h d l
    refine ⟨fun i => L (e i), ?_, ?_⟩
    · intro i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hl (e i)
    change rename e e (blocks ((u.net.run h d).op l)) = _
    rw [he, rename_bank]

def stripes (R : Net G (Fin m) S S) : (n : ℕ) → (tag : stripe n → Fin m → J) → Panel R tag
  | 0, t => single R t
  | n + 1, t =>
    pair (B := stripe n) (C := one) t (stripes R n (fun i => t (.inl i)))
      (single R (fun i => t (.inr i)))

def assemble (R : Net G (Fin m) S S) [Nonempty B] (tag : B → Fin m → J) : Panel R tag :=
  changeOrder tag (stripeOrder B) (stripes R _ _)

end Panel

end

end FTQCLean.AharonovBenOr.Network

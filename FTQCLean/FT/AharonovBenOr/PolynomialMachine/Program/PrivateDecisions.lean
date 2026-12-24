/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Primitives

/-!
# Private decisions and feed-forward

Separate copies of a raw record, the decisions computed from them, and feed-forward with errors on
both the data and the records.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

/-!
## Faults in a specified set of columns

Each generator has arbitrary linear maps in the affected columns.
All logical inputs share one linear combination. The site set is
kept through composition to account for overlap.
-/

section

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {s t : Finset I} {U A B : Matrix (I → X) J ℂ}

def Window (s : Finset I) (U : Matrix (I → X) J ℂ) :
    Submodule ℂ (Matrix (I → X) J ℂ) :=
  Submodule.span ℂ {V | ∃ E : I → Matrix X X ℂ, (∀ i ∉ s, E i = 1) ∧
    V = Matrix.piKron E * U}

theorem window_unit (U : Matrix (I → X) J ℂ) (s : Finset I) : U ∈ Window s U := by
  refine Submodule.subset_span ⟨fun _ => 1, fun _ _ => rfl, ?_⟩
  rw [Matrix.piKron_one, Matrix.one_mul]

theorem window_mono (h : s ⊆ t) (U : Matrix (I → X) J ℂ) :
    Window s U ≤ Window t U := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨E, he, rfl⟩
  exact Submodule.subset_span ⟨E, fun i hi => he i (fun hx => hi (h hx)), rfl⟩

theorem empty_window (h : A ∈ Window ∅ U) : ∃ c : ℂ, A = c • U := by
  suffices Window ∅ U ≤ Submodule.span ℂ {U} from
    (Submodule.mem_span_singleton.mp (this h)).imp fun _ hc => hc.symm
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨E, he, rfl⟩
  rw [show E = fun _ => 1 from funext fun i => he i (notMem_empty i),
    Matrix.piKron_one, Matrix.one_mul]
  exact Submodule.subset_span (Set.mem_singleton U)

theorem window_site {E : I → Matrix X X ℂ} (he : ∀ i ∉ s, E i = 1)
    (h : A ∈ Window t U) : Matrix.piKron E * A ∈ Window (s ∪ t) U := by
  let W := Window (s ∪ t) U
  refine Submodule.span_induction (p := fun M _ => Matrix.piKron E * M ∈ W)
    ?_ ?_ ?_ ?_ h
  · rintro _ ⟨D, hd, rfl⟩
    rw [← Matrix.mul_assoc, Matrix.piKron_mul]
    refine Submodule.subset_span ⟨_, fun i hi => ?_, rfl⟩
    rw [he i (fun hi' => hi (mem_union_left _ hi')),
      hd i (fun hi' => hi (mem_union_right _ hi')), Matrix.one_mul]
  · simp
  · intro C D _ _ hc hd
    rw [Matrix.mul_add]
    exact W.add_mem hc hd
  · intro c M _ hm
    rw [Matrix.mul_smul]
    exact W.smul_mem _ hm

theorem window_join (h : A ∈ Window t U) : Window s A ≤ Window (s ∪ t) U := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨E, he, rfl⟩
  exact window_site he h

theorem window_after [Fintype J] (h : A ∈ Window s U) (R : Matrix J Z ℂ) :
    A * R ∈ Window s (U * R) := by
  let W := Window s (U * R)
  refine Submodule.span_induction (p := fun M _ => M * R ∈ W) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨E, he, rfl⟩
    exact Submodule.subset_span ⟨E, he, Matrix.mul_assoc _ _ _⟩
  · simp
  · intro C D _ _ hc hd
    rw [Matrix.add_mul]
    exact W.add_mem hc hd
  · intro c M _ hm
    rw [Matrix.smul_mul]
    exact W.smul_mem _ hm

end

/-!
## Transport through a parallel group of isometries

Arbitrary marked subcircuits are pushed past the clean product
by a left inverse, preserving unmarked columns.
-/

section

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]
  {s t : Finset I} {U T : Matrix (I → X) J ℂ}
  {F D : I → Matrix Y X ℂ}

theorem window_factor (hf : ∀ i, (F i)ᴴ * F i = 1) (hd : ∀ i ∉ s, D i = F i)
    (U : Matrix (I → X) J ℂ) :
    Matrix.piKron D * U ∈ Window s (Matrix.piKron F * U) := by
  let E (i : I) := if i ∈ s then D i * (F i)ᴴ else 1
  refine Submodule.subset_span ⟨E, fun i hi => ite_eq_right hi, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.piKron_mul]
  congr 2
  funext i
  by_cases hi : i ∈ s
  · rw [show E i = _ from ite_eq_left hi, Matrix.mul_assoc, hf, Matrix.mul_one]
  rw [show E i = _ from ite_eq_right hi, Matrix.one_mul, hd i hi]

theorem window_run (hf : ∀ i, (F i)ᴴ * F i = 1) (hd : ∀ i ∉ s, D i = F i)
    (ht : T ∈ Window t U) :
    Matrix.piKron D * T ∈ Window (s ∪ t) (Matrix.piKron F * U) := by
  let W := Window (s ∪ t) (Matrix.piKron F * U)
  refine Submodule.span_induction (p := fun M _ => Matrix.piKron D * M ∈ W)
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨E, he, rfl⟩
    rw [← Matrix.mul_assoc, Matrix.piKron_mul]
    refine window_factor hf (fun i hi => ?_) _
    rw [he i (fun hi' => hi (mem_union_right _ hi')), Matrix.mul_one,
      hd i (fun hi' => hi (mem_union_left _ hi'))]
  · simp
  · intro C D _ _ hc hd
    rw [Matrix.mul_add]
    exact W.add_mem hc hd
  · intro c M _ hm
    rw [Matrix.mul_smul]
    exact W.smul_mem _ hm

theorem window_perm (f : I → Equiv.Perm X) {R : I → Matrix X X ℂ}
    (hr : ∀ i ∉ s, R i = forwardMatrix (f i)) (U : Matrix (I → X) J ℂ) :
    Matrix.piKron R * U ∈ Window s (Matrix.piKron (fun i => forwardMatrix (f i)) * U) :=
  window_factor (fun i => forward_gram (f i)) hr U

theorem window_batch {G : Alphabet Σp} {L : Layout Σp X} {M : Layout Σp Y}
    {P : I → Program G L M} {k n : ℕ} (b : Program.Batch P k)
    (hf : ∀ i, (F i)ᴴ * F i = 1) (hp : ∀ i, (P i).Line (F i))
    {R : Matrix (I → Y) (I → X) ℂ} (h : b.program.act n R) :
    ∃ s : Finset I, s.card ≤ n ∧ ∀ {t} (U T : Matrix (I → X) J ℂ),
      T ∈ Window t U → R * T ∈ Window (s ∪ t) (Matrix.piKron F * U) := by
  obtain ⟨s, D, z, hs, hd, rfl⟩ := b.spread hp h
  refine ⟨s, hs, ?_⟩
  intro t U T ht
  rw [Matrix.smul_mul]
  exact Submodule.smul_mem _ _ (window_run hf hd ht)

end

/-!
## Resolving actual and ideal raw words

Two independent summation indices are needed even on a single fault
path. A marked column may change the value of a syndrome coherently.
-/

section

def combine (v : I → Y) (u : I → X) : I → X × Y := fun i => (u i, v i)

def combineEquiv (I X Y : Type) : ((I → Y) × (I → X)) ≃ (I → X × Y) :=
  ⟨fun z => combine z.1 z.2, fun z => (fun i => (z i).2, fun i => (z i).1),
    fun _ => rfl, fun _ => rfl⟩

def rows (U : Matrix (I → X × Y) J ℂ) (v : I → Y) : Matrix (I → X) J ℂ :=
  U.submatrix (combine v) id

def cols (V : Matrix Z (I → X × Y) ℂ) (v : I → Y) : Matrix Z (I → X) ℂ :=
  V.submatrix id (combine v)

def Agrees (s : Finset I) (v w : I → Y) : Prop := ∀ i ∉ s, v i = w i

variable [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

theorem resolve (V : Matrix Z (I → X × Y) ℂ) (U : Matrix (I → X × Y) J ℂ) :
    V * U = ∑ v, cols V v * rows U v := by
  ext z j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (combineEquiv I X Y), Fintype.sum_prod_type,
    Matrix.sum_apply]
  rfl

theorem resolve_left (D : I → Matrix (X × Y) (X × Y) ℂ)
    (U : Matrix (I → X × Y) J ℂ) (v : I → Y) :
    rows (Matrix.piKron D * U) v =
      ∑ w, Matrix.piKron (fun i =>
        (D i).submatrix (fun x => (x, v i)) (fun y => (y, w i))) * rows U w := by
  ext u j
  rw [rows, Matrix.submatrix_apply, Matrix.mul_apply, ← Equiv.sum_comp (combineEquiv I X Y),
    Fintype.sum_prod_type, Matrix.sum_apply]
  rfl

omit [DecidableEq I] [Fintype X] [Fintype Y] in
theorem piKron_dead {F : I → Matrix X Y ℂ} {i : I} (h : F i = 0) :
    Matrix.piKron F = 0 := by
  ext x y
  exact prod_eq_zero (mem_univ i) (by rw [h]; rfl)

omit [DecidableEq I] [Fintype X] [Fintype Y] in
theorem restrict_record [DecidableEq X] [DecidableEq Y] {s : Finset I}
    {D : I → Matrix (X × Y) (X × Y) ℂ} (h : ∀ i ∉ s, D i = 1) (v w : I → Y) :
    let E := fun i => (D i).submatrix (fun x => (x, v i)) (fun y => (y, w i))
    Matrix.piKron E = 0 ∨ (Agrees s v w ∧ ∀ i ∉ s, E i = 1) := by
  intro E
  by_cases he : Agrees s v w
  · refine Or.inr ⟨he, ?_⟩
    intro i hi
    ext a b
    simp [E, h i hi, Matrix.one_apply, he i hi]
  left
  unfold Agrees at he
  push Not at he
  obtain ⟨i, hi, hne⟩ := he
  refine piKron_dead (i := i) ?_
  ext a b
  simp [E, h i hi, hne]

end

/-!
## Private decisions and their physical spread

Each undamaged output sees its own possibly different raw word.
The scalar of a clean local branch can depend on that record. It
cannot depend on the logical input.
-/

section

abbrev Decision (I X Y : Type) := I → (I → Y) → Equiv.Perm X

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def response (s : Finset I) (f : Decision I X Y) (v : I → Y) :
    Submodule ℂ (Matrix (I → X) (I → X) ℂ) :=
  Submodule.span ℂ {V | ∃ B : I → Matrix X X ℂ,
    (∀ i ∉ s, ∃ w, Agrees s v w ∧ B i = forwardMatrix (f i w)) ∧ V = Matrix.piKron B}

def LocalDecisions (s : Finset I) (f : Decision I X Y)
    (V : Matrix (I → X) (I → X × Y) ℂ) : Prop := ∀ v, cols V v ∈ response s f v

def decided (f : Decision I X Y) (r : I → Y) : Matrix (I → X) (I → X) ℂ :=
  Matrix.piKron fun i => forwardMatrix (f i r)

def Reliable (s : Finset I) (f : Decision I X Y) (r : I → Y) : Prop :=
  ∀ i ∉ s, ∀ w, Agrees s r w → f i w = f i r

variable {s t : Finset I} {f : Decision I X Y} {v r : I → Y}

omit [DecidableEq I] [Fintype X] in
theorem response_scaled {B : I → Matrix X X ℂ}
    (h : ∀ i ∉ s, ∃ w, Agrees s v w ∧ ∃ c : ℂ, B i = c • forwardMatrix (f i w)) :
    Matrix.piKron B ∈ response s f v := by
  classical
  have hn (i : I) : ∃ (M : Matrix X X ℂ) (z : ℂ), B i = z • M ∧
      (i ∉ s → ∃ w, Agrees s v w ∧ M = forwardMatrix (f i w)) := by
    by_cases hi : i ∈ s
    · exact ⟨B i, 1, (one_smul _ _).symm, fun he => (he hi).elim⟩
    obtain ⟨w, hw, c, hc⟩ := h i hi
    exact ⟨_, c, hc, fun _ => ⟨w, hw, rfl⟩⟩
  choose M z hz using hn
  rw [show B = fun i => z i • M i from funext fun i => (hz i).1, Program.tensor_scale]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun i => (hz i).2, rfl⟩)

theorem response_reliable {V : Matrix (I → X) (I → X) ℂ}
    (hv : V ∈ response s f v) (hr : Reliable (s ∪ t) f r)
    (ha : Agrees t v r) {E : I → Matrix X X ℂ} (he : ∀ i ∉ t, E i = 1)
    (T : Matrix (I → X) J ℂ) :
    V * (Matrix.piKron E * T) ∈ Window (s ∪ t) (decided f r * T) := by
  let W := Window (s ∪ t) (decided f r * T)
  refine Submodule.span_induction (p := fun M _ => M * (Matrix.piKron E * T) ∈ W)
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨B, hb, rfl⟩
    rw [← Matrix.mul_assoc, Matrix.piKron_mul]
    apply window_perm (fun i => f i r)
    intro i hi
    obtain ⟨w, hw, heq⟩ := hb i (fun hi' => hi (mem_union_left _ hi'))
    rw [he i (fun hi' => hi (mem_union_right _ hi')), Matrix.mul_one, heq, hr i hi w]
    exact fun j hj => (ha j (fun h => hj (mem_union_right _ h))).symm.trans
      (hw j (fun h => hj (mem_union_left _ h)))
  · simp
  · intro C D _ _ hc hd
    rw [Matrix.add_mul]
    exact W.add_mem hc hd
  · intro c M _ hm
    rw [Matrix.smul_mul]
    exact W.smul_mem _ hm

end

/-!
## Record-by-record control with errors on both sides

The proof contracts the full coherent matrix in two sums. Different
private views are allowed, and overlapping bad columns are only
charged once in the conclusion.
-/

section

theorem reliable_empty (f : Decision I X Y) (r : I → Y) : Reliable ∅ f r := by
  intro i _ w hw
  rw [show w = r from funext fun j => (hw j (notMem_empty _)).symm]

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {s t : Finset I} {f : Decision I X Y}
  {V : Matrix (I → X) (I → X × Y) ℂ} {U T : Matrix (I → X × Y) J ℂ}

theorem LocalDecisions.send (h : LocalDecisions s f V) (hT : T ∈ Window t U)
    (K : Submodule ℂ (Matrix (I → X) J ℂ))
    (hh : ∀ r, rows U r = 0 ∨
      (Reliable (s ∪ t) f r ∧ Window (s ∪ t) (decided f r * rows U r) ≤ K)) :
    V * T ∈ K := by
  refine Submodule.span_induction (p := fun M _ => V * M ∈ K) ?_ ?_ ?_ ?_ hT
  · rintro _ ⟨D, hd, rfl⟩
    rw [resolve]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [resolve_left, Matrix.mul_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    rcases restrict_record hd v r with he | ⟨ha, he⟩
    · rw [he, Matrix.zero_mul, Matrix.mul_zero]
      exact K.zero_mem
    rcases hh r with hz | ⟨hr, hk⟩
    · simp [hz]
    exact hk (response_reliable (h v) hr ha he _)
  · simp
  · intro C D _ _ hc hd
    rw [Matrix.mul_add]
    exact K.add_mem hc hd
  · intro c M _ hm
    rw [Matrix.mul_smul]
    exact K.smul_mem _ hm

theorem LocalDecisions.transfer (h : LocalDecisions s f V) (hT : T ∈ Window t U)
    (A : Matrix (I → X) J ℂ)
    (hh : ∀ r, rows U r = 0 ∨
      (Reliable (s ∪ t) f r ∧ decided f r * rows U r ∈ Window (s ∪ t) A)) :
    V * T ∈ Window (s ∪ t) A := by
  apply h.send hT
  intro r
  rcases hh r with hz | ⟨hr, hm⟩
  · exact .inl hz
  refine .inr ⟨hr, ?_⟩
  simpa only [Finset.union_self] using window_join (s := s ∪ t) hm

end

/-!
## A column of independently addressed raw copies

The arithmetic is compiled separately for each source column. A fault
inside one such computation can disturb all its outgoing copies.
-/

section

abbrev Bundle (I Y : Type) := Y × (I → Y)

def identical (I : Type) (y : Y) : Bundle I Y := (y, fun _ => y)

def preserve (f : X → Equiv.Perm Y) : Equiv.Perm (X × Y) where
  toFun t := (t.1, f t.1 t.2)
  invFun t := (t.1, (f t.1).symm t.2)
  left_inv _ := Prod.ext rfl (Equiv.symm_apply_apply _ _)
  right_inv _ := Prod.ext rfl (Equiv.apply_symm_apply _ _)

def copyMap (I X Y : Type) (z : I → Y) [DecidableEq (I → Y)] :
    Equiv.Perm ((X × Y) × (I → Y)) :=
  preserve fun r => Equiv.swap z (fun _ => r.2)

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  (I : Type) [Fintype I] [DecidableEq I]

abbrev copies := M.pair (M.many I)

abbrev privateLayout := L.pair (copies M I)

variable [Occupied L] [Occupied M] [Nonempty I] [DecidableEq Y]

def forkColumn : Program G₁ (L.pair M) (privateLayout L M I) :=
  let base := L.pair M
  let buf := M.many I
  ((allocate base buf).seq (reversible (base.pair buf) (copyMap I X Y (origin buf)))).route
    (Wiring.refl _) (Wiring.assoc L M buf).symm

theorem fork_line [DecidableEq X] : (forkColumn L M I).Line
    (columnsOf fun z => (z.1, identical I z.2)) := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  let base := L.pair M
  let buf := M.many I
  have hp := ((allocate_matrix base buf).line.seq
    (reversible_line (base.pair buf) (copyMap I X Y (origin buf)))).route
    (Wiring.refl _) (Wiring.assoc L M buf).symm
  suffices he :
      ((forwardMatrix (copyMap I X Y (origin buf))) *
        columnsOf (fun x : X × Y => (x, origin buf))).submatrix
          (Wiring.assoc L M buf).symm.basis (Wiring.refl base).basis =
        columnsOf (fun z : X × Y => (z.1, identical I z.2)) by
    rwa [he] at hp
  ext z x
  rw [Matrix.submatrix_apply, post_map, fwd]
  have hv : copyMap I X Y (origin buf) (x, origin buf) =
      (Wiring.assoc L M buf).symm.basis (x.1, identical I x.2) :=
    Prod.ext rfl (Equiv.swap_apply_left _ _)
  change (if (Wiring.assoc L M buf).symm.basis z =
    copyMap I X Y (origin buf) (x, origin buf) then (1 : ℂ) else 0) = _
  rw [hv]
  simp only [(Wiring.assoc L M buf).symm.basis.injective.eq_iff, columnsOf, Matrix.of_apply]

end

/-!
## Physical transpose between columns and decoders

The data and original raw symbols stay on their own sites. Each copy
travels from its own column to a separate private decoder.
-/

def exchange (t : I → Bundle I Y) : I → Bundle I Y :=
  fun i => ((t i).1, fun j => (t j).2 i)

def handed (u : I → X × Bundle I Y) : I → X × Bundle I Y :=
  fun i => ((u i).1, (u i).2.1, fun j => (u j).2.2 i)

def crossPorts : (X ⊕ Y ⊕ Y × I) × I → (X ⊕ Y ⊕ Y × I) × I
  | (.inl x, i) => (.inl x, i)
  | (.inr (.inl y), i) => (.inr (.inl y), i)
  | (.inr (.inr (y, j)), i) => (.inr (.inr (y, i)), j)

theorem cross_involutive : Function.Involutive (crossPorts (X := X) (Y := Y) (I := I)) := by
  rintro ⟨(_ | _ | _), _⟩ <;> rfl

def crossWires (L : Layout Σp X) (M : Layout Σp Y) (I : Type) [Fintype I] [DecidableEq I] :
    Wiring ((privateLayout L M I).many I) ((privateLayout L M I).many I) where
  ports := ⟨crossPorts, crossPorts, cross_involutive, cross_involutive⟩
  basis := ⟨handed, handed, fun _ => rfl, fun _ => rfl⟩
  law x := by rintro ⟨(_ | _ | _), _⟩ <;> rfl

def atCopy (A : Matrix (X × Bundle I Y) (X × Y) ℂ) (t : Bundle I Y) (v : Y) :
    Matrix X X ℂ := A.submatrix (fun x => (x, t)) (fun x => (x, v))

def atLane (B : Matrix X (X × Bundle I Y) ℂ) (t : Bundle I Y) :
    Matrix X X ℂ := B.submatrix id fun x => (x, t)

theorem crossed [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (A : I → Matrix (X × Bundle I Y) (X × Y) ℂ)
    (B : I → Matrix X (X × Bundle I Y) ℂ) (v : I → Y) :
    cols ((Matrix.piKron B).submatrix id handed * Matrix.piKron A) v =
      ∑ t : I → Bundle I Y, Matrix.piKron fun i =>
        atLane (B i) (exchange t i) * atCopy (A i) (t i) (v i) := by
  rw [resolve]
  ext x y
  simp only [cols, Matrix.submatrix_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_apply, Matrix.piKron_apply]
  simp only [Matrix.mul_apply, rows, Matrix.submatrix_apply, Matrix.piKron_apply,
    ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  rfl

/-!
## Parallel private arithmetic and release

The longest private arithmetic program fixes the duration. Shorter
programs pay explicit waits before releasing the original raw letter
and their row of copied letters.
-/

section

def moveData (f : Decision I X Y) (i : I) : Equiv.Perm (X × Bundle I Y) where
  toFun z := (f i z.2.2 z.1, z.2)
  invFun z := ((f i z.2.2).symm z.1, z.2)
  left_inv _ := Prod.ext (Equiv.symm_apply_apply _ _) rfl
  right_inv _ := Prod.ext (Equiv.apply_symm_apply _ _) rfl

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  [Occupied L] [Occupied M] [Fintype I] [DecidableEq I] [Nonempty I]
  (f : Decision I X Y)

def applyPrivate (i : I) : Program G₁ (privateLayout L M I) (privateLayout L M I) :=
  reversible _ (moveData f i)

def duration : ℕ := Finset.univ.sup fun i => (applyPrivate L M f i).time

def decisionLane (i : I) : Program G₁ (privateLayout L M I) L :=
  (extraWait (applyPrivate L M f i)
    (duration L M f - (applyPrivate L M f i).time)).seq (release L (copies M I))

omit [Nonempty I] in
theorem decision_time (i : I) : (decisionLane L M f i).time = duration L M f + 1 := by
  have he : (applyPrivate L M f i).time ≤ duration L M f :=
    le_sup (s := univ) (f := fun j => (applyPrivate L M f j).time) (mem_univ i)
  rw [decisionLane, Program.seq_time, wait_time, release_time]
  omega

variable [DecidableEq X] [DecidableEq Y]

omit [Nonempty I] [DecidableEq Y] in
theorem decision_clean (i : I) {T : Matrix X (X × Bundle I Y) ℂ}
    (h : (decisionLane L M f i).act 0 T) (t : Bundle I Y) :
    ∃ c : ℂ, atLane T t = c • forwardMatrix (f i t.2) := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  let := M.unpack.symm.decidableEq
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨c, rfl⟩ := wait_line (applyPrivate L M f i)
    (reversible_line _ (moveData f i)) _ A ha
  obtain ⟨y, rfl⟩ := release_matrix _ _ hb
  refine ⟨if y = t then c else 0, ?_⟩
  ext x z
  rw [atLane, Matrix.submatrix_apply, Matrix.mul_smul, Matrix.smul_apply, post_perm,
    Matrix.smul_apply, fwd]
  change c * (if x = f i t.2 z ∧ y = t then (1 : ℂ) else 0) = _
  by_cases hy : y = t <;> simp [hy]

theorem copy_clean {T : Matrix (X × Bundle I Y) (X × Y) ℂ}
    (h : (forkColumn L M I).act 0 T) (t : Bundle I Y) (v : Y) :
    ∃ c : ℂ, atCopy T t v = c • (1 : Matrix X X ℂ) ∧ (t ≠ identical I v → c = 0) := by
  obtain ⟨c, rfl⟩ := fork_line L M I T h
  refine ⟨if t = identical I v then c else 0, ?_, fun hn => ite_eq_right hn⟩
  ext x z
  by_cases ht : t = identical I v <;>
    simp [atCopy, columnsOf, Matrix.one_apply, ht]

end

/-!
## A timed connected feed-forward program

Copies travel on distinct physical wires. A bad copy column is allowed
to send unrelated values to all decoders. A bad decoder can act
arbitrarily on its own output. The two exceptions share one budget.
-/

section

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  [Occupied L] [Occupied M] [Fintype I] [DecidableEq I] [Nonempty I]
  [DecidableEq Y] (f : Decision I X Y)

def forkBank (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program.Batch (fun _ : I => forkColumn L M I) (forkColumn L M I).time :=
  Program.Batch.assemble _ (fun _ => rfl)

def privateBank : Program.Batch (decisionLane L M f) (duration L M f + 1) :=
  Program.Batch.assemble _ (decision_time L M f)

def feed : Program G₁ ((L.pair M).many I) (L.many I) :=
  (forkBank L M I).program.seq ((privateBank L M f).program.route
    (crossWires L M I) (Wiring.refl _))

theorem feed_time :
    (feed L M f).time = (forkColumn L M I).time + (duration L M f + 1) := by
  rw [feed, Program.seq_time, Program.route_time, (forkBank L M I).time,
    (privateBank L M f).time]

variable [DecidableEq X] [Fintype X] [Fintype Y]

theorem feed_columns {s : Finset I}
    {A : I → Matrix (X × Bundle I Y) (X × Y) ℂ}
    {B : I → Matrix X (X × Bundle I Y) ℂ}
    (ha : ∀ i ∉ s, (forkColumn L M I).act 0 (A i))
    (hb : ∀ i ∉ s, (decisionLane L M f i).act 0 (B i)) :
    LocalDecisions s f ((Matrix.piKron B).submatrix id handed * Matrix.piKron A) := by
  intro v
  rw [crossed]
  refine Submodule.sum_mem _ fun t _ => ?_
  by_cases ht : ∀ i ∉ s, t i = identical I (v i)
  · apply response_scaled
    intro i hi
    obtain ⟨a, ea, _⟩ := copy_clean L M (ha i hi) (t i) (v i)
    obtain ⟨b, eb⟩ := decision_clean L M f i (hb i hi) (exchange t i)
    refine ⟨(exchange t i).2, ?_, b * a, ?_⟩
    · intro j hj
      change v j = (t j).2 i
      rw [ht j hj]
      rfl
    rw [ea, eb, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  push Not at ht
  obtain ⟨i, hi, hne⟩ := ht
  obtain ⟨a, ea, hz⟩ := copy_clean L M (ha i hi) (t i) (v i)
  suffices he : atLane (B i) (exchange t i) * atCopy (A i) (t i) (v i) = 0 by
    rw [piKron_dead (i := i)
      (F := fun j => atLane (B j) (exchange t j) * atCopy (A j) (t j) (v j)) he]
    exact Submodule.zero_mem _
  rw [ea, hz hne, zero_smul, Matrix.mul_zero]

omit [Fintype X] [Fintype Y] in
theorem feed_spread {n : ℕ} {V : Matrix (I → X) (I → X × Y) ℂ}
    (h : (feed L M f).act n V) :
    ∃ s : Finset I, s.card ≤ n ∧ LocalDecisions s f V := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  obtain ⟨a, b, A, B, rfl, ha, hb, rfl⟩ := Program.seq_act h
  obtain ⟨B, hroute, rfl⟩ := Program.route_act hb
  obtain ⟨j, A, rfl, hja, rfl⟩ := (forkBank L M I).factors ha
  obtain ⟨k, B, rfl, hkb, rfl⟩ := (privateBank L M f).factors hroute
  let s := univ.filter fun i => j i + k i ≠ 0
  have hs (i : I) (hi : i ∉ s) : j i = 0 ∧ k i = 0 := by simpa [s] using hi
  refine ⟨s, ?_, feed_columns L M f (A := A) (B := B)
    (fun i hi => (hs i hi).1 ▸ hja i) (fun i hi => (hs i hi).2 ▸ hkb i)⟩
  rw [← Finset.sum_add_distrib]
  exact Program.count_failed (fun i => j i + k i)

end

/-!
## Resolution of a clean feed-forward instrument

A clean physical branch fixes a particular input report. This matters
when the position of a remaining error depends on the syndrome. A
sum over reports could lose that information.
-/

section

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  [Occupied L] [Occupied M] [Fintype I] [DecidableEq I]
  [DecidableEq X] [DecidableEq Y] (f : Decision I X Y)

omit [DecidableEq X] [DecidableEq Y] in
theorem private_letter (i : I) {B : Matrix X (X × Bundle I Y) ℂ}
    (h : (decisionLane L M f i).act 0 B) :
    ∃ v, ∀ (x z : X) (t : Bundle I Y), t.1 ≠ v → B x (z, t) = 0 := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  let := L.unpack.symm.decidableEq
  let := M.unpack.symm.decidableEq
  obtain ⟨A, D, ha, hd, rfl⟩ := Program.seq_clean h
  obtain ⟨c, rfl⟩ := wait_line (applyPrivate L M f i)
    (reversible_line _ (moveData f i)) _ A ha
  obtain ⟨t, rfl⟩ := release_matrix _ _ hd
  refine ⟨t.1, ?_⟩
  intro x z u hne
  rw [Matrix.mul_smul, Matrix.smul_apply, post_perm]
  have he : t ≠ u := fun h => hne (congrArg Prod.fst h.symm)
  change c * (if x = f i u.2 z ∧ t = u then (1 : ℂ) else 0) = _
  rw [ite_eq_right (fun h => he h.2), mul_zero]

variable [Nonempty I]

omit [Occupied L] [Occupied M] [Nonempty I] [DecidableEq I] in
theorem fork_tensor : Matrix.piKron (fun _ : I =>
    columnsOf fun z : X × Y => (z.1, identical I z.2)) =
    columnsOf (fun z : I → X × Y => fun i => ((z i).1, identical I (z i).2)) := by
  ext x y
  exact delta_product x (fun i => ((y i).1, identical I (y i).2))

omit [DecidableEq X] in
theorem feed_support {V : Matrix (I → X) (I → X × Y) ℂ}
    (h : (feed L M f).act 0 V) : ∃ r, ∀ v ≠ r, cols V v = 0 := by
  let := L.unpack.symm.decidableEq
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨B, hb', rfl⟩ := Program.route_act hb
  obtain ⟨z, rfl⟩ := (forkBank L M I).line_all (fun _ => fork_line L M I) A ha
  obtain ⟨D, hd, rfl⟩ := (privateBank L M f).quiet hb'
  choose r hr using fun i => private_letter L M f i (hd i)
  refine ⟨r, ?_⟩
  intro v hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  ext x y
  rw [fork_tensor, Matrix.mul_smul, cols, Matrix.submatrix_apply, Matrix.smul_apply,
    post_map, Matrix.submatrix_apply, Matrix.piKron_apply]
  refine (congrArg (fun w => z • w) (prod_eq_zero (mem_univ i) ?_)).trans (smul_zero _)
  exact hr i (x i) (y i) (v i, v) hi

theorem feed_resolved [Fintype X] [Fintype Y]
    {V : Matrix (I → X) (I → X × Y) ℂ} (h : (feed L M f).act 0 V)
    (U : Matrix (I → X × Y) J ℂ) :
    ∃ (r : I → Y) (c : ℂ), V * U = c • (decided f r * rows U r) := by
  obtain ⟨r, hr⟩ := feed_support L M f h
  obtain ⟨s, hs, hu⟩ := feed_spread L M f h
  have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
  subst s
  have ht := response_reliable (t := ∅) (hu r) (by simpa using reliable_empty f r)
    (r := r) (fun _ _ => rfl) (E := fun _ => 1) (fun _ _ => rfl) (rows U r)
  rw [Finset.empty_union, Matrix.piKron_one, Matrix.one_mul] at ht
  obtain ⟨c, hc⟩ := empty_window ht
  refine ⟨r, c, ?_⟩
  rw [resolve, Finset.sum_eq_single r]
  · exact hc
  · intro v _ hv
    rw [hr v hv, Matrix.zero_mul]
  simp

end

/-!
## Resolving joint errors on a data and spectator column

Any matrix on the pair, even one acting jointly on both words,
expands into product maps with the same allowed bad set. The
expansion concerns linear maps and carries no independence claim.
-/

section

variable [DecidableEq X] [DecidableEq Y]

abbrev PairEntry (X Y : Type) := Option ((X × Y) × (X × Y))

def pairWeight (D : Matrix (X × Y) (X × Y) ℂ) (b : Bool) : PairEntry X Y → ℂ
  | none => if b then 0 else 1
  | some (x, y) => if b then D x y else 0

def sideUnit (b : Bool) (f : X × Y → Z) [DecidableEq Z] :
    PairEntry X Y → Matrix Z Z ℂ
  | none => 1
  | some (x, y) => if b then Matrix.single (f x) (f y) 1 else 1

omit [DecidableEq X] [DecidableEq Y] in
theorem side_unit_false (f : X × Y → Z) [DecidableEq Z] (z : PairEntry X Y) :
    sideUnit false f z = 1 := by
  cases z <;> rfl

theorem tensor_single (a b : X × Y) :
    (Matrix.single a.1 b.1 (1 : ℂ)) ⊗ₖ (Matrix.single a.2 b.2 (1 : ℂ)) =
      Matrix.single a b (1 : ℂ) := by
  ext x y
  simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Prod.ext_iff]
  split_ifs <;> simp_all

variable [Fintype X] [Fintype Y]

theorem pair_sum (D : Matrix (X × Y) (X × Y) ℂ) (b : Bool) (h : b = false → D = 1) :
    ∑ z, pairWeight D b z • (sideUnit b Prod.fst z ⊗ₖ sideUnit b Prod.snd z) = D := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  cases b with
  | false =>
    simp [pairWeight, sideUnit, h rfl]
  | true =>
    simp only [pairWeight, ite_true, zero_smul, zero_add]
    refine Eq.trans ?_ (Matrix.matrix_eq_sum_single D).symm
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sideUnit, sideUnit, ite_eq_left rfl, ite_eq_left rfl, tensor_single,
      Matrix.smul_single, smul_eq_mul, mul_one]

variable [Fintype I] [DecidableEq I]

theorem split_columns (D : I → Matrix (X × Y) (X × Y) ℂ) (s : Finset I)
    (hd : ∀ i ∉ s, D i = 1) :
    ∃ (c : (I → PairEntry X Y) → ℂ)
      (A : (I → PairEntry X Y) → I → Matrix X X ℂ)
      (B : (I → PairEntry X Y) → I → Matrix Y Y ℂ),
      (∀ z i, i ∉ s → A z i = 1 ∧ B z i = 1) ∧
      Matrix.piKron D = ∑ z, c z • Matrix.piKron (fun i => A z i ⊗ₖ B z i) := by
  let b := fun i => decide (i ∈ s)
  let w := fun i => pairWeight (D i) (b i)
  let A := fun (z : I → PairEntry X Y) i => sideUnit (b i) Prod.fst (z i)
  let B := fun (z : I → PairEntry X Y) i => sideUnit (b i) Prod.snd (z i)
  refine ⟨fun z => ∏ i, w i (z i), A, B, ?_, ?_⟩
  · intro z i hi
    have h : b i = false := decide_eq_false hi
    simp only [A, B, h, side_unit_false, and_self]
  ext x y
  have he : ∀ i, D i (x i) (y i) =
      ∑ z, w i z * (sideUnit (b i) Prod.fst z ⊗ₖ sideUnit (b i) Prod.snd z) (x i) (y i) := by
    intro i
    have ht := pair_sum (D i) (b i) (fun h => hd i (of_decide_eq_false h))
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M : Matrix (X × Y) (X × Y) ℂ => M (x i) (y i)) ht.symm
  simp only [Matrix.piKron_apply, he, Fintype.prod_sum, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, A, B]

end

end

end FTQCLean.AharonovBenOr.PolynomialMachine

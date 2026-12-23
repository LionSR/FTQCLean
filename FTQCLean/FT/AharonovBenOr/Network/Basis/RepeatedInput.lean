/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Release.Discard

/-!
# Repeated classical inputs of a recursive circuit

The space of repeated basis inputs, a loader for each input, and the logical statistics after any
number of levels.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

/-!
## The subspace of admissible external basis inputs

A coarse fault can leave an arbitrary state on its own external
symbol, but cannot change a different symbol. Spanning all such
basis columns allows arbitrary coherence on the damaged inputs.
-/

section

local instance in6Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

def basis (x : Wire A Q) (β : A → Bool) : Space Q A start :=
  Submodule.span ℂ {M | ∃ y, Off β x y ∧ M = loadWord y}

theorem basis_mem {y : Wire A Q} (h : Off β x y) : loadWord y ∈ basis x β :=
  Submodule.subset_span ⟨_, h, rfl⟩

theorem own (x : Wire A Q) (β : A → Bool) : loadWord x ∈ basis x β :=
  basis_mem (fun _ _ => rfl)

theorem from_support {M : Act Q A start}
    (hm : ∀ y, M y default ≠ 0 → Off β x y) : M ∈ basis x β := by
  have he : M = ∑ y, M y default • loadWord y := by
    ext y j
    rw [Subsingleton.elim j default]
    simp [Matrix.sum_apply, loadWord]
  rw [he]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : M i default = 0
  · rw [hi, zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (basis_mem (hm i hi))

theorem mul_word (M : Act Q B A) (x : Wire A Q) (y : Wire B Q) (i : Wire start Q) :
    (M * loadWord x) y i = M y x := by
  simp [Matrix.mul_apply, loadWord]

theorem basis_left (x : Wire A Q) (β : A → Bool) : LeftClosed (basis x β) β := by
  intro T ht L hl
  refine Submodule.span_induction (p := fun (M : Act Q A start) _ => bank L * M ∈ basis x β)
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨y, hy, rfl⟩
    apply from_support
    intro z hz
    rw [mul_word] at hz
    exact fun i hi => (hy i hi).trans (off_of_bank hl hz i hi)
  · rw [Matrix.mul_zero]
    exact Submodule.zero_mem _
  · intro M N _ _ hm hn
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ hm hn
  · intro a M _ hm
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ a hm

theorem basis_clean (x : Wire A Q) : basis x (Clean A) ≤ Submodule.span ℂ {loadWord x} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [← show x = y from funext fun i => hy i rfl]
  exact Submodule.subset_span (Set.mem_singleton _)

end Entrance

end

/-!
## Regrouping basis columns at a physical input cut

The empty input of a basis column has a unique wire assignment.
Regrouping does not insert a preparatory gate.
-/

section

local instance in7Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

def bundle (M : Act Q (grid B S) start) : Act (words S Q) B start :=
  M.submatrix (collect B S Q).symm (fun _ => default)

theorem bundle_mul (M : Act Q (grid B S) (grid A S)) (N : Act Q (grid A S) start) :
    bundle (M * N) = blocks M * bundle N :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem bundle_word (z : Wire (grid A S) Q) :
    bundle (loadWord z) = loadWord (collect A S Q z) := by
  ext y i
  simp only [bundle, Matrix.submatrix_apply, loadWord, Matrix.of_apply, Equiv.symm_apply_eq]

theorem void_bank (D : start → Mat Q S) (a : Wire start Q) (b : Wire start S) :
    bank D a b = 1 := by
  rw [bank, Matrix.piKron_apply, Fintype.prod_empty]

theorem read_bundle (c : Coding Q S) (i : (c.read B).Index)
    (N : Act Q (grid B S) start) :
    (c.read B).op i * N =
      bank (fun j => c.decode.op (i j)) * bundle N * bank (fun _ : start => c.encode) := by
  ext y a
  conv_rhs =>
    rw [Matrix.mul_apply, Fintype.sum_unique, void_bank, mul_one, Matrix.mul_apply]
  rw [Matrix.mul_apply, Subsingleton.elim a default]
  refine Fintype.sum_equiv (collect B S Q) _ _ (fun x => ?_)
  rw [bundle, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

theorem writer_word (c : Coding Q S) (x : Wire A Q) (β : A → Bool)
    {E : A → Mat (words S Q) Q} (he : Allows c.cut.write β E)
    {H : A → Mat (words S Q) (words S Q)} {z : Wire A (words S Q)}
    (hh : ∀ i y, H i y (z i) = E i y (x i)) :
    bank H * loadWord z ∈ c.cut.through (Clean start) β (basis x β) := by
  let F : start → Mat Q (words S Q) := fun _ => 0
  have hf : Allows c.cut.read (Clean start) F := fun i => isEmptyElim i
  suffices bank H * loadWord z = bank E * loadWord x * bank F from
    this.symm ▸ c.cut.factor hf he (own x β)
  ext y a
  rw [mul_word, Matrix.mul_apply, Fintype.sum_unique, void_bank, mul_one]
  have hm : (bank E * loadWord x) y default = bank E y x := by
    simp [Matrix.mul_apply, loadWord]
  rw [hm]
  rw [bank, bank, Matrix.piKron_apply, Matrix.piKron_apply]
  exact prod_congr rfl fun i _ => hh i _

end Entrance

end

/-!
## An entire bank of external loaders

At a healthy parent the prepared column is supplied by the physical
loader. At a damaged parent the column can be arbitrary. The same
draw determines both the incoming discrepancies and loader marks.
-/

section

local instance in8Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

def duplicate (x : Wire A Q) : Wire (grid A S) Q := fun i => x i.1

def admitted (c : Coding Q S) (x : Wire A Q) (β : A → Bool) :
    Space (words S Q) A start :=
  c.cut.through (Clean start) β (basis x β)

def basisFit (c : Coding Q S) (x : Wire A Q) (β : A → Bool) :
    Fits c.cut (basis x β) (admitted c x β) :=
  ⟨Clean start, β, right_clean _, basis_left _ _, le_rfl⟩

variable {h : J × Fin m → Bool} {z : Wire (grid A S) Q}

theorem panel_word (hl : L.Writes c k) (hz : Off (h ∘ L.below e) z (duplicate x))
    {M : Act (words S Q) A A}
    (hm : M ∈ bankSpan (fun i => L.body.path (h ∘ Prod.mk (e i)))) :
    M * loadWord (collect A S Q z) ∈ admitted c x (Book.promote k h ∘ e) := by
  let W := admitted c x (Book.promote k h ∘ e)
  let y := collect A S Q z
  refine Submodule.span_induction (p := fun T _ => T * loadWord y ∈ W) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨H, hh, rfl⟩
    have key (i : A) : ∃ E : Mat (words S Q) Q,
        (Book.promote k h (e i) = false → c.cut.write E) ∧
        ∀ a, H i a (y i) = E a (x i) := by
      by_cases hb : Book.promote k h (e i) = false
      · have ht : tally (h ∘ Prod.mk (e i)) ≤ k := by
          simpa only [Book.promote, decide_eq_false_iff_not, not_lt] using hb
        obtain ⟨E, he, hj⟩ := hl _ ht _ (hh i) (y i) (x i) (fun j hj => hz (i, j) hj)
        exact ⟨E, fun _ => he, hj⟩
      exact ⟨Matrix.of (fun a _ => H i a (y i)), fun hg => (hb hg).elim, fun _ => rfl⟩
    choose E he hj using key
    exact writer_word c x _ (E := E) he hj
  · rw [Matrix.zero_mul]
    exact W.zero_mem
  · intro A B _ _ ha hb
    rw [Matrix.add_mul]
    exact W.add_mem ha hb
  · intro a A _ ha
    rw [Matrix.smul_mul]
    exact W.smul_mem a ha

variable [Nonempty A]

theorem panel_input (hl : L.Writes c k) {M : Act Q (grid A S) start}
    (hm : M ∈ serial ((L.panel e).net.path h)
      (basis (duplicate x) (h ∘ L.below e))) :
    bundle M ∈ admitted c x (Book.promote k h ∘ e) := by
  let W := admitted c x (Book.promote k h ∘ e)
  refine Submodule.span_induction (p := fun N _ => bundle N ∈ W) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨T, ht, N, hn, rfl⟩
    rw [bundle_mul]
    refine Submodule.span_induction (p := fun K _ => blocks T * bundle K ∈ W) ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨y, hy, rfl⟩
      rw [bundle_word]
      exact panel_word hl (fun i hi => (hy i hi).symm)
        ((L.panel e).span h (L.panel_once e) (blocks_mem ht))
    · rw [show bundle (0 : Act Q (grid A S) start) = 0 from rfl, Matrix.mul_zero]
      exact W.zero_mem
    · intro D E _ _ hd he
      rw [show bundle (D + E) = bundle D + bundle E from rfl, Matrix.mul_add]
      exact W.add_mem hd he
    · intro a D _ hd
      rw [show bundle (a • D) = a • bundle D from rfl, Matrix.mul_smul]
      exact W.smul_mem a hd
  · exact W.zero_mem
  · exact fun _ _ _ _ ha hb => W.add_mem ha hb
  · exact fun a _ _ ha => W.smul_mem a ha

end Entrance

end

/-!
## Composing the external input with a noisy working period

This cut uses the actual output support of the loader. The input
mask of the next gate may overlap it. The splice proof absorbs
both marks at the common wire.
-/

section

local instance in9Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

variable [Nonempty A]

def step (P : Book G S m) (L : Reader G S m) (e : A ↪ J) (u : Net G J A B) :
    Net G (J × Fin m) (grid A S) (grid B S) :=
  (L.panel e).net.thenDo (P.grow u)

variable {h : J × Fin m → Bool}

theorem step_bundle (hl : L.Writes c k) (u : Net G J A B) {M : Act Q (grid B S) start}
    (hm : M ∈ serial ((step P L e u).path h)
      (basis (duplicate x) (h ∘ L.below e))) :
    bundle M ∈ serial (grouping ((P.grow u).path h)) (admitted c x (Book.promote k h ∘ e)) := by
  let W := serial (grouping ((P.grow u).path h)) (admitted c x (Book.promote k h ∘ e))
  rw [step, Net.path] at hm
  refine Submodule.span_induction (p := fun T _ => bundle T ∈ W)
    ?_ ?_ ?_ ?_ (serial_reassociate _ _ _ hm)
  · rintro _ ⟨T, ht, N, hn, rfl⟩
    rw [bundle_mul]
    exact serial_mem (blocks_mem ht) (panel_input hl hn)
  · exact W.zero_mem
  · exact fun _ _ _ _ ha hb => W.add_mem ha hb
  · exact fun a _ _ ha => W.smul_mem a ha

theorem step_reduce (l : P.LocalRule c.cut k) (hl : L.Writes c k)
    (u : Net G J A B) {M : Act Q (grid B S) start}
    (hm : M ∈ serial ((step P L e u).path h) (basis (duplicate x) (h ∘ L.below e)))
    (i : (c.read B).Index) :
    (c.read B).op i * M ∈
      serial (u.path (Book.promote k h)) (basis x (Book.promote k h ∘ e)) := by
  rw [read_bundle]
  let f := (l.fit c.letter h u).compose (basisFit c x (Book.promote k h ∘ e))
  exact f.remove (fun j => c.reads (i j)) (fun _ => c.writes) (step_bundle hl u hm)

end Entrance

end

/-!
## Substitution from genuinely repeated external inputs

The recursively built front circuit has no parameter for the
supplied word. At level r the caller supplies exactly the physical
basis word produced by repeating each original symbol r times
along the site tree.
-/

section

local instance in10Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

def repetition (S : Ports) : (r : ℕ) → {A : Ports} → Wire A Q → Wire (region S r A) Q
  | 0, _, x => x
  | r + 1, _, x => repetition S r (duplicate (S := S) x)

variable [Nonempty S]

def compile (P : Book G S m) (L : Reader G S m) :
    (r : ℕ) → {J : Type} → {A B : Ports} → [Nonempty A] →
      (A ↪ J) → Net G J A B → Net G (sites m r J) (region S r A) (region S r B)
  | 0, _, _, _, _, _, u => u
  | r + 1, _, _, _, _, e, u => compile P L r (L.below e) (step P L e u)

variable [Nonempty A]

private theorem column_assoc {I J K X T : Type} [Fintype J] [Fintype K] [Fintype X]
    (D : Matrix I J ℂ) (E : Matrix J K ℂ) (M : Matrix K X ℂ) (N : Matrix X T ℂ)
    {U : Submodule ℂ (Matrix I T ℂ)} (h : D * (E * M * N) ∈ U) : D * E * M * N ∈ U := by
  simpa only [Matrix.mul_assoc] using h

theorem recursive (l : P.LocalRule c.cut k) (hl : L.Writes c k)
    (r : ℕ) (u : Net G J A B) (e : A ↪ J) (a : J → Labels m r) (x : Wire A Q) :
    ∀ M ∈ (compile P L r e u).path (flatten m r a), ∀ i,
      (c.unpack r B).op i * M * loadWord (repetition S r x) ∈
        serial (u.path (fun j => Labels.bad k (a j)))
          (basis x (fun i => Labels.bad k (a (e i)))) := by
  induction r generalizing J A B with
  | zero =>
    intro M hm i
    let N : Act Q B A := M
    change (1 : Act Q B B) * N * loadWord x ∈ serial (u.path a) (basis x (a ∘ e))
    rw [Matrix.one_mul]
    exact serial_mem hm (own _ _)
  | succ r ih =>
    intro M hm i
    have h := ih (step P L e u) (L.below e) (descendants a) (duplicate x) M hm i.2
    have he := step_reduce (h := fun j => Labels.bad k (descendants a j))
      (e := e) (x := x) l hl u h i.1
    exact column_assoc ((c.read B).op i.1) ((c.unpack r (grid B S)).op i.2)
      M (loadWord (repetition S r (duplicate x))) he

theorem sparse (l : P.LocalRule c.cut k) (hl : L.Writes c k)
    (r : ℕ) (u : Net G J A B) (e : A ↪ J) {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j))
    (x : Wire A Q) (M) (hm : M ∈ (compile P L r e u).path (flatten m r a)) (i) :
    (c.unpack r B).op i * M * loadWord (repetition S r x) ∈
      serial (u.path (fun _ => false)) (basis x (Clean A)) := by
  have he := recursive l hl r u e a x M hm i
  rw [show (fun j => Labels.bad k (a j)) = (fun _ => false) from funext ha,
    show (fun j => Labels.bad k (a (e j))) = Clean A from funext fun j => ha (e j)] at he
  exact he

end Entrance

end

/-!
## The comparison map for the loaded computation

On a simple source, a whole sparse term is a scalar times the
intended pullback including the selected input. This statement
allows a linear response with no positivity assumption.
-/

section

local instance in11Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

def prepare (x : Wire A Q) : Device Q start A := KrausFamily.single (loadWord x)

theorem prepare_tp (x : Wire A Q) : (prepare x).IsTP := loadWord_tp _

def density (x : Wire A Q) := (prepare x).map 1

theorem density_formula (x : Wire A Q) :
    density x = loadWord x * (loadWord x)ᴴ := by
  rw [density, prepare, KrausFamily.map_single, Matrix.mul_one]

theorem density_trace (x : Wire A Q) : (density x).trace = 1 := by
  rw [density, KrausFamily.trace_map (prepare_tp _), closed_identity]

theorem basis_thin (x : Wire A Q) : Thin (basis x (Clean A)) := by
  refine ⟨loadWord x, fun M hm => ?_⟩
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (basis_clean x hm)
  exact ⟨_, hz.symm⟩

theorem source_thin (u : Net G J A B) (hu : u.Simple) (x : Wire A Q) :
    Thin (serial (u.path (fun _ => false)) (basis x (Clean A))) :=
  thin_serial (u.simple_thin hu) (basis_thin _)

def expected (u : Net G J A B) (x : Wire A Q) [DecidableEq O] (f : Wire B Q → O) :=
  SupportedChannel.born f (u.ideal.map (density x))

variable [Nonempty S] [Nonempty A] {u : Net G J A B} {a : J → Labels m r}
    {T : Pull Q (region S r A) (region S r B)}

theorem cross_input (l : P.LocalRule c.cut k) (hl : L.Writes c k)
    (ha : ∀ j, Labels.Sparse k (a j))
    (ht : T ∈ cross ((compile P L r e u).path (flatten m r a))) (x : Wire A Q) :
    (prepare (repetition S r x)).adjoint.map.comp (T.comp (c.unpack r B).adjoint.map) ∈
      cross (serial (u.path (fun _ => false)) (basis x (Clean A))) :=
  cross_enclose _ _ (fun M hm i _ => sparse l hl r u e ha x M hm i) ht

theorem simple_input (l : P.LocalRule c.cut k) (hl : L.Writes c k) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j))
    (ht : T ∈ cross ((compile P L r e u).path (flatten m r a))) (x : Wire A Q) :
    ∃ z : ℂ, (prepare (repetition S r x)).adjoint.map.comp (T.comp (c.unpack r B).adjoint.map) =
      z • (u.ideal.comp (prepare x)).adjoint.map := by
  refine cross_pure _ (u.ideal_tp.comp (prepare_tp _)) c.letter ?_ (source_thin u hu x)
    (cross_input l hl ha ht x)
  intro i
  exact serial_mem (u.ideal_mem i.1) (own x _)

end Entrance

end

/-!
## Retaining discarded data with the same external loader

The shadow comparison changes only unused continuations. The
repeated input panel and its operation names are identical on
the two sides. The proof treats product replacements and joint
post-gate faults separately.
-/

section

local instance in12Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

variable [Nonempty S] [Nonempty A] {D : Companion G}
    {u : Net G J A B} {v : Net G J A C} {o : B → C}

omit [Nonempty S] in
theorem step_shadow (h : Shadow D id o u v) (hp : P.Aligned D) (e : A ↪ J)
    (L : Reader G S m) :
    Shadow D id (gridLift S o) (step P L e u) (step P L e v) :=
  (Shadow.same (L.panel e).net).thenDo (h.grow hp)

theorem compile_shadow (h : Shadow D id o u v) (hp : P.Aligned D) (e : A ↪ J)
    (L : Reader G S m) (r : ℕ) :
    Shadow D id (regionMap S r o) (compile P L r e u) (compile P L r e v) := by
  induction r generalizing A B C J with
  | zero => exact h
  | succ r ih => exact ih (step_shadow h hp e L) (L.below e)

variable {a : J → Labels m r}
    {K : Device Q (region S r A) (region S r B)}

def Lifted (P : Book G S m) (L : Reader G S m) (r : ℕ) (e : A ↪ J)
    (v : Net G J A C) (o : B → C) (a : J → Labels m r)
    (K : Device Q (region S r A) (region S r B)) : Prop :=
  ∃ N ∈ cross ((compile P L r e v).path (flatten m r a)),
    ∀ M, N (expose (regionMap S r o) M) = K.adjoint.map M

theorem lifted_joint (h : Shadow D id o u v) (hp : P.Aligned D)
    (hk : K.adjoint.map ∈ (compile P L r e u).response (flatten m r a)) :
    Lifted P L r e v o a K := by
  obtain ⟨N, hn, he⟩ := (compile_shadow h hp e L r).response _ hk
  exact ⟨N, Net.response_le _ _ hn, fun M => (he M).trans (expose_id _)⟩

theorem lifted_local (h : Shadow D id o u v) (hp : P.Aligned D)
    (d : Hardware G (sites m r J)) :
    Lifted P L r e v o a ((compile P L r e u).run (flatten m r a) d) := by
  let b := flatten m r a
  let w := compile P L r e v
  have hm := (compile_shadow h hp e L r).extension.run b d
  exact ⟨_, cross_pull (w.run b d) (w.run_mem b d), fun M => (hm M).trans (expose_id _)⟩

end Entrance

end

/-!
## Logical statistics of the external input

The unobserved continuation can be a linear response. The total
mass of the observed front is one because the physical front is
trace preserving. This determines the scalar on the pure shadow.
-/

section

local instance in13Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

open SupportedChannel

variable [Nonempty S] [Nonempty A] {D : Companion G} {o : B → C}
    {u : Net G J A B} {v : Net G J A C} {a : J → Labels m r}
    {K : Device Q (region S r A) (region S r B)}

theorem Lifted.compare (h : Lifted P L r e v o a K)
    (l : P.LocalRule c.cut k) (hl : L.Writes c k) (hv : v.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) (hk : K.IsTP) (x : Wire A Q) :
    ∃ N : Pull Q (region S r A) (region S r C),
      (∀ M, N (expose (regionMap S r o) M) = K.adjoint.map M) ∧
      (prepare (repetition S r x)).adjoint.map.comp (N.comp (c.unpack r C).adjoint.map) =
        (v.ideal.comp (prepare x)).adjoint.map := by
  obtain ⟨N, hn, he⟩ := h
  obtain ⟨z, hz⟩ := simple_input l hl hv ha hn x
  have h1 := he 1
  rw [expose_one, pull_one _ hk] at h1
  have hs := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (c.unpack_tp _ _), h1,
    pull_one _ (prepare_tp _), LinearMap.smul_apply,
    pull_one _ (v.ideal_tp.comp (prepare_tp _))] at hs
  have hu : z = 1 := by
    have hdiag := congrArg (fun M : Act Q start start => M default default) hs
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] using hdiag.symm
  rw [hu, one_smul] at hz
  exact ⟨N, he, hz⟩

theorem Lifted.output [DecidableEq O] (h : Lifted P L r e v o a K)
    (l : P.LocalRule c.cut k) (hl : L.Writes c k) (hv : v.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) (hk : K.IsTP)
    (he : Shadow D id o u v) (x : Wire A Q) (f : Wire B Q → O) :
    born (f ∘ c.outcome r B) (K.map (density (repetition S r x))) = expected u x f := by
  obtain ⟨N, hn, hh⟩ := h.compare l hl hv ha hk x
  have hd : Link id o u.ideal v.ideal := he.extension.run _ _
  rw [expected, ← hd.born, density, density, ← KrausFamily.map_comp, ← KrausFamily.map_comp]
  funext z
  have hz := LinearMap.congr_fun hh (test (project o f) z)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, c.outcome_test,
    c.project_test, hn] at hz
  rw [born, born, trace_dual, trace_dual, pull_comp, hz]

end Entrance

end

/-!
## Location of the external input relative to the reading cut

The entire preparation is a prefix of the grown working circuit.
We only use this fact for testing the output, so an arbitrary
linear action on the input side is allowed here.
-/

section

local instance in14Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

theorem compile_then (P : Book G S m) (r : ℕ) (u : Net G J A B) (v : Net G J B C) :
    P.compile r (u.thenDo v) = (P.compile r u).thenDo (P.compile r v) := by
  induction r generalizing J A B C with
  | zero => rfl
  | succ r ih => exact ih (P.grow u) (P.grow v)

theorem compile_prefixed [Nonempty S] [Nonempty A] (P : Book G S m) (L : Reader G S m)
    (r : ℕ) (e : A ↪ J) (u : Net G J A B) (h : sites m r J → Bool) :
    (compile P L r e u).path h ≤ serial ((P.compile r u).path h) ⊤ := by
  induction r generalizing J A B with
  | zero =>
    let b : J → Bool := h
    change u.path b ≤ serial (u.path b) ⊤
    intro M hm
    have he := serial_mem hm
      (show (1 : Act Q A A) ∈ (⊤ : Space Q A A) from Submodule.mem_top)
    simpa only [Matrix.mul_one] using he
  | succ r ih =>
    have ht := ih (L.below e) (step P L e u) h
    rw [step, compile_then] at ht
    exact ht.trans ((serial_reassociate ((P.compile r (P.grow u)).path h)
      ((P.compile r (L.panel e).net).path h) ⊤).trans (serial_mono le_rfl le_top))

end Entrance

end

section

open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

/-!
## The readout law survives changing the input preparation

Right multiplication cannot add any populated output port to a
projected history. Thus the same physical decoder works for every
prefix. We keep the entire matrix identity until the last step.
-/

namespace Terminal.Records

variable [Finite O] [DecidableEq O] {v : Terminal G J B} {u : Net G J A B}
    {h : J → Bool} {f g : Wire B Q → O} {M : Act Q B A} {L : Pull Q B B}

theorem before (hv : v.Records u h f g) (hm : M ∈ serial (u.path h) ⊤)
    (hl : L ∈ cross (v.directions h)) (ht : L 1 = 1) (z : O) :
    L (test g z) * M = test f z * M := by
  refine Submodule.span_induction
    (p := fun (R : Act Q B A) _ => L (test g z) * R = test f z * R) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨T, he, N, _, rfl⟩
    rw [← Matrix.mul_assoc, hv.pull he hl, ht, Matrix.one_mul, Matrix.mul_assoc]
  · simp
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add, Matrix.mul_add, hx, hy]
  · intro a X _ hx
    rw [Matrix.mul_smul, Matrix.mul_smul, hx]

theorem complete_before (hv : v.Records u h f g)
    (hl : L ∈ cross (v.directions h)) (ht : L 1 = 1)
    (hu : U ≤ serial (u.path h) ⊤) {K : Pull Q A B} (hk : K ∈ cross U) (z : O) :
    K (L (test g z)) = K (test f z) := by
  refine Submodule.span_induction
    (p := fun (R : Pull Q A B) _ => R (L (test g z)) = R (test f z)) ?_ ?_ ?_ ?_ hk
  · rintro _ ⟨T, _, V, hv', rfl⟩
    rw [sandwich_apply, sandwich_apply, Matrix.mul_assoc, Matrix.mul_assoc,
      hv.before (hu hv') hl ht]
  · rfl
  · intro X Y _ _ hx hy
    rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  · intro a X _ hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hx]

omit [Finite O] in
theorem mass_at (K : Device Q A B) (X : Act Q A A) (f : Wire B Q → O) (o : O) :
    mass f (K.map X) o = (X * K.adjoint.map (test f o)).trace := by
  rw [← trace_test, Matrix.trace_mul_comm, K.trace_map_mul]

theorem output_before (hv : v.Records u h f g) {K : Device Q A B} {D : Device Q B B}
    (hu : U ≤ serial (u.path h) ⊤) (hk : K.adjoint.map ∈ cross U)
    (hd : D.adjoint.map ∈ cross (v.directions h)) (ht : D.IsTP) (X : Act Q A A) :
    born g ((D.comp K).map X) = born f (K.map X) := by
  funext z
  rw [born, born, mass_at, mass_at, pull_comp,
    hv.complete_before hd (pull_one _ ht) hu hk]

end Terminal.Records

/-!
## Physical cut with a general input

A time-slice history splits at the boundary into two complete
channels. For marked local replacements we need the analogous
matrix identity even when the locations are selected adversarially.
-/

namespace Terminal

theorem factor (v : Terminal G J B) (u : Net G J A B) (ht : (v.finish u).Timed)
    (h : J → Bool) (d : (v.timeline u ht).Noise h) :
    ∃ (K : Device Q A B) (D : Device Q B B), K.IsTP ∧ D.IsTP ∧
      K.adjoint.map ∈ u.response h ∧ D.adjoint.map ∈ cross (v.directions h) ∧
        ∀ M, ((v.timeline u ht).operate h d).map M = (D.comp K).map M := by
  rcases v with ⟨_ | t, e⟩
  · let D := KrausFamily.single (1 : Act Q B B)
    refine ⟨u.adversarial ht h d, D, u.adversarial_tp _ _ _, Coding.identity_tp _ _,
      u.adversarial_mem _ _ _, cross_pull D ?_, ?_⟩
    · intro i
      exact Submodule.subset_span (Set.mem_singleton _)
    intro M
    rw [KrausFamily.map_comp, show D = KrausFamily.single (1 : Act Q B B) from rfl,
      KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  obtain ⟨a, b, he⟩ := (u.timeline ht.1).append_cut (t.timeline ht.2) h d
  refine ⟨u.adversarial ht.1 h a, t.adversarial ht.2 h b,
    u.adversarial_tp _ _ _, t.adversarial_tp _ _ _, u.adversarial_mem _ _ _,
    t.response_le h (t.adversarial_mem _ _ _), ?_⟩
  intro M
  rw [KrausFamily.map_comp]
  exact he M

theorem replaced_before [Finite O] [DecidableEq O]
    {v : Terminal G J B} {u w : Net G J A B} {f g : Wire B Q → O} {h : J → Bool}
    (hv : v.Records u h f g) (hu : w.path h ≤ serial (u.path h) ⊤)
    (d : Hardware G J) (M : Act Q A A) :
    born g (((v.finish w).run h d).map M) = born f ((w.run h d).map M) := by
  have hf := cross_pull (w.run h d) (w.run_mem h d)
  rcases v with ⟨_ | t, e⟩
  · let D := KrausFamily.single (1 : Act Q B B)
    have he := hv.output_before (D := D) hu hf
      (cross_pull D fun _ => Submodule.subset_span (Set.mem_singleton _))
      (Coding.identity_tp _ _) M
    rwa [KrausFamily.map_comp, show D = KrausFamily.single (1 : Act Q B B) from rfl,
      KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at he
  exact hv.output_before hu hf (cross_pull (t.run h d) (t.run_mem h d)) (t.run_tp h d) M

end Terminal

end

/-!
## Good histories with genuine external inputs and outputs

Both ends are part of the same recursive substitution. The mark
on a reserved daughter enters both the next loader's hypothesis
and the parent's count. There is no measure on these marks here.
-/

section

local instance in17Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

open SupportedChannel

variable [Nonempty S] [Nonempty A] [Nonempty B] [Finite O] [DecidableEq O]
    {D : Companion G}

theorem sparse_joint (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k)
    (hp : P.Aligned D) {u : Net G J A B} (hu : Completed D u)
    (e : A ↪ J) (o : B ↪ J) (x : Wire A Q) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j)) :
    let v := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    ∀ (ht : (v.finish b).Timed) (d : (v.timeline b ht).Noise (flatten m r a)),
      born (f ∘ R.ballot r B) (((v.timeline b ht).operate (flatten m r a) d).map
        (density (repetition S r x))) = expected u x f := by
  intro v b ht d
  obtain ⟨K, T, hk, ht', hk', hm, he⟩ := v.factor b ht _ d
  have hv := Terminal.sparse l hc hr u o f ha
  have hb := compile_prefixed P L r e u (flatten m r a)
  rw [he, hv.output_before hb (b.response_le _ hk') hm ht']
  obtain ⟨_, _, _, hw, hs⟩ := hu
  exact (lifted_joint hs hp hk').output l hl hw ha hk hs x f

theorem sparse_replaced (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k)
    (hp : P.Aligned D) {u : Net G J A B} (hu : Completed D u)
    (e : A ↪ J) (o : B ↪ J) (x : Wire A Q) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j))
    (d : Hardware G (sites m r J)) :
    let v := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    born (f ∘ R.ballot r B) (((v.finish b).run (flatten m r a) d).map
      (density (repetition S r x))) = expected u x f := by
  intro v b
  obtain ⟨_, _, _, hw, hs⟩ := hu
  have hv := Terminal.sparse l hc hr u o f ha
  have hb := compile_prefixed P L r e u (flatten m r a)
  exact (Terminal.replaced_before hv hb d _).trans
    ((lifted_local hs hp d).output l hl hw ha (b.run_tp _ d) hs x f)

end Entrance

end

namespace Entrance

section

variable {e : A ↪ J} {L R : Reader G S m}
    {w p : ℕ} {u : Net G J A B} {v : Terminal G J B}

/-!
## Reserving disjoint input and output names

Reserve slots at the extremes of the circuit are descendants of
different roots. Each substitution keeps those slots disjoint
from the paid events and from each other.
-/

section

structure Paid (e : A ↪ J) (v : Terminal G J B) (u : Net G J A B) : Prop where
  right : v.Paid u
  fresh : ∀ i, e i ∉ (v.finish u).events
  sep : ∀ i j, e i ≠ v.marks j

theorem head_events (v : Terminal G J B) (a : Net G J C A) (u : Net G J A B) :
    (v.finish (a.thenDo u)).events = a.events ++ (v.finish u).events := by
  rcases v with ⟨_ | t, e⟩
  · rfl
  exact List.append_assoc _ _ _

theorem head_timed {a : Net G J C A} (ha : a.Timed) (ht : (v.finish u).Timed) :
    (v.finish (a.thenDo u)).Timed := by
  rcases v with ⟨_ | t, e⟩
  · exact ⟨ha, ht⟩
  exact ⟨⟨ha, ht.1⟩, ht.2⟩

variable [Nonempty A] [Nonempty B]

omit [Nonempty A] in
theorem Paid.reserved (h : Paid e v u) (P : Book G S m) (R : Reader G S m)
    (i : A) (j : Fin m) :
    (e i, j) ∉ ((v.expand P R).finish (P.grow u)).events := by
  intro hi
  have he := (v.reorder u P R).events.mem_iff.mpr hi
  rw [Net.events, List.mem_append] at he
  rcases he with ha | hb
  · exact h.fresh i (P.parent_mem _ _ ha)
  obtain ⟨x, y, _, hh⟩ := (R.panel _).loc _ hb
  exact h.sep i x (Prod.mk.inj hh).1.symm

theorem Paid.next (h : Paid e v u) (hs : P.Schedule w p) (L R : Reader G S m) :
    Paid (L.below e) (v.expand P R) (step P L e u) := by
  have hr := h.right.next hs R
  refine ⟨⟨head_timed ((L.panel _).timed L.timed) hr.timed, ?_, ?_⟩, ?_, ?_⟩
  · rw [step, head_events, List.nodup_append]
    refine ⟨L.panel_once _, hr.once, ?_⟩
    intro x hx y hy he
    obtain ⟨i, j, _, rfl⟩ := (L.panel _).loc _ hx
    exact h.reserved P R i j (he.symm ▸ hy)
  · intro i hi
    rw [step, head_events, List.mem_append] at hi
    rcases hi with ha | hb
    · obtain ⟨j, a, _, he⟩ := (L.panel _).loc _ ha
      exact h.sep j i.1 (Prod.mk.inj he).1
    exact hr.fresh i hb
  · intro i hi
    rw [step, head_events, List.mem_append] at hi
    exact hi.elim (L.panel_fresh _ i) (h.reserved P R i.1 _)
  exact fun i j he => h.sep i.1 j.1 (Prod.mk.inj he).1

end

/-!
## One recursion step with two physical interfaces

Both panels are serial in time. Their work qudits can be reused
between panels. No assumption about their relative sizes is needed.
-/

section

theorem input_space (u : Net G J A B) : Fintype.card A ≤ u.space := by
  induction u with
  | gate => exact le_max_left _ _
  | thenDo _ _ hu _ => exact hu.trans (le_max_left _ _)
  | @both A _ C _ u v hu hv =>
    change Fintype.card (A ⊕ C) ≤ u.space + v.space
    rw [Fintype.card_sum]
    exact Nat.add_le_add hu hv
  | wires u i _ hu => exact (Fintype.card_congr i).trans_le hu

theorem head_time (v : Terminal G J B) (a : Net G J C A) (u : Net G J A B) :
    (v.finish (a.thenDo u)).ticks = a.ticks + (v.finish u).ticks := by
  rcases v with ⟨_ | t, e⟩
  · rfl
  exact Nat.add_assoc _ _ _

theorem head_space (v : Terminal G J B) (a : Net G J C A) (u : Net G J A B) :
    (v.finish (a.thenDo u)).space = max a.space (v.finish u).space := by
  rcases v with ⟨_ | t, e⟩
  · rfl
  exact max_assoc _ _ _

variable [Nonempty A] [Nonempty B]

theorem time (e : A ↪ J) (v : Terminal G J B) (u : Net G J A B) (hs : P.Schedule w p)
    (L R : Reader G S m) :
    ((v.expand P R).finish (step P L e u)).ticks ≤
      (v.finish u).ticks * (L.body.ticks + (w + R.body.ticks)) := by
  rw [step, head_time, (L.panel _).time, mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (v.finish u).ticks_pos) (v.step_time u hs R)

theorem space (e : A ↪ J) (v : Terminal G J B) (u : Net G J A B) (hs : P.Schedule w p)
    (L R : Reader G S m) :
    ((v.expand P R).finish (step P L e u)).space ≤
      (v.finish u).space * max L.body.space (max p R.body.space) := by
  rw [step, head_space, (L.panel _).space]
  exact max_le (Nat.mul_le_mul (input_space (v.finish u)) (le_max_left _ _))
    ((v.step_space u hs R).trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

end

/-!
## Costs of substitution with repeated inputs and outputs

The count uses the total number of occupied addresses. The logical
markers are included in the recursive upper bound even at level zero.
-/

section

variable [Nonempty A] [Nonempty B] [Nonempty S]

theorem Paid.iterate (h : Paid e v u) (hs : P.Schedule w p) (L R : Reader G S m) (r : ℕ) :
    (v.compile P R r).Paid (compile P L r e u) := by
  induction r generalizing J A B with
  | zero => exact h.right
  | succ r ih => exact ih (h.next hs L R)

theorem compile_time (e : A ↪ J) (v : Terminal G J B) (u : Net G J A B)
    (hs : P.Schedule w p) (L R : Reader G S m) (r : ℕ) :
    ((v.compile P R r).finish (compile P L r e u)).ticks ≤
      (v.finish u).ticks * (L.body.ticks + (w + R.body.ticks)) ^ r := by
  induction r generalizing J A B with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ r ih =>
    rw [Terminal.compile, compile, pow_succ', ← mul_assoc]
    exact (ih _ _ _).trans (Nat.mul_le_mul_right _ (time e v u hs L R))

theorem compile_space (e : A ↪ J) (v : Terminal G J B) (u : Net G J A B)
    (hs : P.Schedule w p) (L R : Reader G S m) (r : ℕ) :
    ((v.compile P R r).finish (compile P L r e u)).space ≤
      (v.finish u).space * (max L.body.space (max p R.body.space)) ^ r := by
  induction r generalizing J A B with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ r ih =>
    rw [Terminal.compile, compile, pow_succ', ← mul_assoc]
    exact (ih _ _ _).trans (Nat.mul_le_mul_right _ (space e v u hs L R))

theorem Paid.compile_count [Fintype J] (h : Paid e v u) (hs : P.Schedule w p)
    (L R : Reader G S m) (r : ℕ) :
    ((v.compile P R r).finish (compile P L r e u)).events.length ≤ Fintype.card J * m ^ r := by
  induction r generalizing J A B with
  | zero =>
    rw [pow_zero, mul_one]
    exact h.right.once.length_le_card
  | succ r ih =>
    have hh := ih (h.next hs L R)
    rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_succ'] at hh
    exact hh

end

end

/-!
## An input-independent circuit with two physical interfaces

The three summands label logical events, incoming symbols and reports.
The supplied word is never inspected by the compiler or scheduler.
-/

section

def initial (J : Type) (A B : Ports) : A ↪ (J ⊕ A) ⊕ B :=
  ⟨fun i => Sum.inl (Sum.inr i), fun _ _ h => Sum.inr.inj (Sum.inl.inj h)⟩

def final (J : Type) (A B : Ports) : B ↪ (J ⊕ A) ⊕ B :=
  ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩

def front (u : Net G J A B) : Net G ((J ⊕ A) ⊕ B) A B :=
  u.index (fun j => Sum.inl (Sum.inl j))

theorem paid (u : Net G J A B) (hn : u.events.Nodup) (ht : u.Timed) :
    Paid (initial J A B) (Terminal.root G (final J A B)) (front u) := by
  refine ⟨⟨(Net.timed_index _ _).mpr ht, ?_, ?_⟩, ?_, ?_⟩
  · change (front u).events.Nodup
    rw [front, Net.events_index]
    exact hn.map (fun _ _ he => Sum.inl.inj (Sum.inl.inj he))
  · intro i hi
    change Sum.inr i ∈ (front u).events at hi
    rw [front, Net.events_index] at hi
    obtain ⟨j, _, he⟩ := List.mem_map.mp hi
    cases he
  · intro i hi
    change Sum.inl (Sum.inr i) ∈ (front u).events at hi
    rw [front, Net.events_index] at hi
    obtain ⟨j, _, he⟩ := List.mem_map.mp hi
    cases he
  intro i j he
  cases he

theorem expected_front (u : Net G J A B) (x : Wire A Q) [DecidableEq O] (f : Wire B Q → O) :
    expected (front u) x f = expected u x f := by
  rw [expected, front, Net.ideal_index]
  rfl

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

def tail (r : ℕ) (_u : Net G J A B) :=
  (Terminal.root G (final J A B)).compile P R r

def executed (r : ℕ) (u : Net G J A B) :=
  (tail P R r u).finish (compile P L r (initial J A B) (front u))

abbrev fullTimeline (r : ℕ) (u : Net G J A B) (ht : (executed P L R r u).Timed) :=
  (tail P R r u).timeline (compile P L r (initial J A B) (front u)) ht

theorem fullTimeline_spec (r : ℕ) (u : Net G J A B) (ht : (executed P L R r u).Timed) :
    Reorders (executed P L R r u) (fullTimeline P L R r u ht).net :=
  Terminal.timeline_spec _ _ ht

end

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.UnitSpread

/-!
# Logical response of a circuit with raw inputs

Logical observables before and after decoding, removal of the input panel one level at a time, and
the responses that remain after the repeated data is loaded.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder
open Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

/-!
## Accepting external columns at the one-level cut
-/

section

local instance emptyLoaderPanel : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

def accepted (c : Code Q S) (k : ℕ) (x : Wire A Q) (β : A → Bool) :
    Space (words S Q) A start :=
  (cut c k).through (Clean start) β (basis x β)

def accepted_fit (c : Code Q S) (k : ℕ) (x : Wire A Q) (β : A → Bool) :
    Fits (cut c k) (basis x β) (accepted c k x β) :=
  ⟨Clean start, β, right_clean _, basis_left _ _, le_rfl⟩

variable {h : J × Fin m → Bool} {z : Wire (grid A S) Q}

def SourceFit (L : Reader G S m) (c : Code Q S) (radius : ℕ) (e : A ↪ J)
    (h : J × Fin m → Bool) (β : A → Bool) :=
  ∀ i, β i = false → ∀ T ∈ L.body.path (h ∘ Prod.mk (e i)), ∀ (x : Wire S Q) (a : Q),
    Off ((h ∘ Prod.mk (e i)) ∘ L.last) x (fun _ => a) → T * loadWord x ∈ blanks c a radius

theorem Loads.source (hl : Loads L c k radius) (e : A ↪ J) (h : J × Fin m → Bool) :
    SourceFit L c radius e h (Book.promote k h ∘ e) := by
  intro i hi
  apply hl
  simpa only [Function.comp_apply, Book.promote, decide_eq_false_iff_not, not_lt] using hi

theorem source_word (hl : SourceFit L c radius e h β) (hz : Off (h ∘ L.below e) z (duplicate x))
    {M : Act (words S Q) A A}
    (hm : M ∈ bankSpan (fun i => L.body.path (h ∘ Prod.mk (e i)))) :
    M * loadWord (collect A S Q z) ∈ accepted c radius x β := by
  let W := accepted c radius x β
  let y := collect A S Q z
  refine Submodule.span_induction (p := fun T _ => T * loadWord y ∈ W) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨H, hh, rfl⟩
    have key (i : A) : ∃ E : Mat (words S Q) Q,
        (β i = false → (cut c radius).write E) ∧
        ∀ a, H i a (y i) = E a (x i) := by
      by_cases hb : β i = false
      · obtain ⟨E, he, hj⟩ :=
          blank_column (hl i hb _ (hh i) (y i) (x i) (fun j hj => hz (i, j) hj))
        exact ⟨E, fun _ => he, hj⟩
      exact ⟨Matrix.of (fun a _ => H i a (y i)), fun hg => (hb hg).elim, fun _ => rfl⟩
    choose E he hj using key
    exact bank_column c radius x _ (E := E) he hj
  · rw [Matrix.zero_mul]
    exact W.zero_mem
  · intro A B _ _ ha hb
    rw [Matrix.add_mul]
    exact W.add_mem ha hb
  · intro a A _ ha
    rw [Matrix.smul_mul]
    exact W.smul_mem a ha

theorem loaded_word (hl : Loads L c k radius) (hz : Off (h ∘ L.below e) z (duplicate x))
    {M : Act (words S Q) A A}
    (hm : M ∈ bankSpan (fun i => L.body.path (h ∘ Prod.mk (e i)))) :
    M * loadWord (collect A S Q z) ∈ accepted c radius x (Book.promote k h ∘ e) :=
  source_word (hl.source e h) hz hm

variable [Nonempty A]

theorem source_input (hl : SourceFit L c radius e h β) {M : Act Q (grid A S) start}
    (hm : M ∈ serial ((L.panel e).net.path h)
      (basis (duplicate x) (h ∘ L.below e))) :
    bundle M ∈ accepted c radius x β := by
  let W := accepted c radius x β
  refine Submodule.span_induction (p := fun N _ => bundle N ∈ W) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨T, ht, N, hn, rfl⟩
    rw [bundle_mul]
    refine Submodule.span_induction (p := fun K _ => blocks T * bundle K ∈ W) ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨y, hy, rfl⟩
      rw [bundle_word]
      exact source_word hl (fun i hi => (hy i hi).symm)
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

theorem loaded_input (hl : Loads L c k radius) {M : Act Q (grid A S) start}
    (hm : M ∈ serial ((L.panel e).net.path h)
      (basis (duplicate x) (h ∘ L.below e))) :
    bundle M ∈ accepted c radius x (Book.promote k h ∘ e) :=
  source_input (hl.source e h) hm

end

/-!
## Removing the physical input panel by clean logical comparison
-/

section

variable [Nonempty A]

variable {h : J × Fin m → Bool}

theorem source_step (hl : SourceFit L c radius e h β) (u : Net G J A B) {M : Act Q (grid B S) start}
    (hm : M ∈ serial ((step P L e u).path h)
      (basis (duplicate x) (h ∘ L.below e))) :
    bundle M ∈ serial (grouping ((P.grow u).path h))
      (accepted c radius x β) := by
  let W := serial (grouping ((P.grow u).path h)) (accepted c radius x β)
  rw [step, Net.path] at hm
  refine Submodule.span_induction (p := fun T _ => bundle T ∈ W)
    ?_ ?_ ?_ ?_ (serial_reassociate _ _ _ hm)
  · rintro _ ⟨T, ht, N, hn, rfl⟩
    rw [bundle_mul]
    exact serial_mem (blocks_mem ht) (source_input hl hn)
  · exact W.zero_mem
  · exact fun _ _ _ _ ha hb => W.add_mem ha hb
  · exact fun a _ _ ha => W.smul_mem a ha

theorem loaded_step (hl : Loads L c k radius) (u : Net G J A B) {M : Act Q (grid B S) start}
    (hm : M ∈ serial ((step P L e u).path h)
      (basis (duplicate x) (h ∘ L.below e))) :
    bundle M ∈ serial (grouping ((P.grow u).path h))
      (accepted c radius x (Book.promote k h ∘ e)) :=
  source_step (hl.source e h) u hm

theorem Corrects.loaded_reduce [Nonempty Q] (hc : Corrects c q v) (hk : radius ≤ q)
    (l : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (u : Net G J A B) {M : Act Q (grid B S) start}
    (hm : M ∈ serial ((step P L e u).path h) (basis (duplicate x) (h ∘ L.below e)))
    (i : (compareBlocks c v B).Index) :
    (compareBlocks c v B).op i * M ∈
      serial (u.path (Book.promote k h)) (basis x (Book.promote k h ∘ e)) := by
  rw [compare_bundle]
  let f := (l.fit (Classical.arbitrary Q) h u).compose
    (accepted_fit c radius x (Book.promote k h ∘ e))
  exact f.remove (fun j => hc.use_reads hk (i j)) (fun _ => code_writes c radius)
    (loaded_step hl u hm)

end

/-!
## Recursing on the actual input panel and its descendants
-/

section

variable [Nonempty Q] [Nonempty S] [Nonempty A]

theorem Corrects.loaded_recursive (hc : Corrects c q v) (hk : radius ≤ q)
    (l : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (r : ℕ) (u : Net G J A B) (e : A ↪ J) (a : J → Labels m r) (x : Wire A Q) :
    ∀ M ∈ (compile P L r e u).path (flatten m r a), ∀ i,
      (repeatedRead c v r B).op i * M * loadWord (repetition S r x) ∈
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
    have he := hc.loaded_reduce hk (h := fun j => Labels.bad k (descendants a j))
      (e := e) (x := x) l hl u h i.1
    exact column_assoc ((compareBlocks c v B).op i.1) ((repeatedRead c v r (grid B S)).op i.2)
      M (loadWord (repetition S r (duplicate x))) he

theorem Corrects.loaded_sparse (hc : Corrects c q v) (hk : radius ≤ q)
    (l : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (r : ℕ) (u : Net G J A B) (e : A ↪ J) {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j))
    (x : Wire A Q) (M) (hm : M ∈ (compile P L r e u).path (flatten m r a)) (i) :
    (repeatedRead c v r B).op i * M * loadWord (repetition S r x) ∈
      serial (u.path (fun _ => false)) (basis x (Clean A)) := by
  have he := hc.loaded_recursive hk l hl r u e a x M hm i
  rw [show (fun j => Labels.bad k (a j)) = (fun _ => false) from funext ha,
    show (fun j => Labels.bad k (a (e j))) = Clean A from funext fun j => ha (e j)] at he
  exact he

end

/-!
## Simple logical responses after loading the repeated data
-/

section

local instance emptyLoaderEffect : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

open SupportedChannel

variable [Nonempty Q] [Nonempty S] [Nonempty A] {u : Net G J A B} {a : J → Labels m r}
    {T : Pull Q (region S r A) (region S r B)}

theorem Corrects.loaded_cross (hc : Corrects c q v) (hk : radius ≤ q)
    (l : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (ha : ∀ j, Labels.Sparse k (a j))
    (ht : T ∈ Network.cross ((compile P L r e u).path (flatten m r a))) (x : Wire A Q) :
    (prepare (repetition S r x)).adjoint.map.comp (T.comp (repeatedRead c v r B).adjoint.map) ∈
      Network.cross (serial (u.path (fun _ => false)) (basis x (Clean A))) :=
  cross_enclose _ _ (fun M hm i _ => hc.loaded_sparse hk l hl r u e ha x M hm i) ht

theorem Corrects.loaded_simple (hc : Corrects c q v) (hk : radius ≤ q)
    (l : P.LocalRule (cut c radius) k) (hl : Loads L c k radius) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j))
    (ht : T ∈ Network.cross ((compile P L r e u).path (flatten m r a))) (x : Wire A Q) :
    ∃ z : ℂ, (prepare (repetition S r x)).adjoint.map.comp
      (T.comp (repeatedRead c v r B).adjoint.map) =
      z • (u.ideal.comp (prepare x)).adjoint.map := by
  refine cross_pure _ (u.ideal_tp.comp (prepare_tp _)) (Classical.arbitrary Q) ?_
    (source_thin u hu x) (hc.loaded_cross hk l hl ha ht x)
  intro i
  exact serial_mem (u.ideal_mem i.1) (own x _)

end

/-!
## Normalization with a visible subsystem after arbitrary discards
-/

section

local instance emptyLoaderVisible : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

open SupportedChannel

variable [Nonempty Q] [Nonempty S] [Nonempty A] {u : Net G J A B} {a : J → Labels m r}
    {D : Companion G} {o : B → C} {w : Net G J A C}
    {K : Device Q (region S r A) (region S r B)}

omit [Nonempty S] [Nonempty A] in
/-- A map that agrees with a multiple of the ideal circuit at one input word, and is normalized
there, agrees with the ideal circuit at that word. -/
theorem RecoveryRange.normalize_shadow (hr : RecoveryRange c v)
    (hs : Shadow D id o u w) {K : Pull Q (region S r A) (region S r B)}
    {N : Pull Q (region S r A) (region S r C)}
    (he : ∀ M, N (expose (regionMap S r o) M) = K M) (x : Wire A Q)
    (ht : K 1 (repetition S r x) (repetition S r x) = 1) {z : ℂ}
    (hz : (prepare (repetition S r x)).adjoint.map.comp
      (N.comp (repeatedRead c v r C).adjoint.map) =
        z • (w.ideal.comp (prepare x)).adjoint.map) (M : Act Q B B) :
    K ((repeatedRead c v r B).adjoint.map M) (repetition S r x) (repetition S r x) =
      u.ideal.adjoint.map M x x := by
  have h1 := he 1
  rw [expose_one] at h1
  have h0 := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (hr.repeatedRead_tp _ _), h1,
    LinearMap.smul_apply, pull_one _ (w.ideal_tp.comp (prepare_tp _))] at h0
  have hu : z = 1 := by
    have hdiag := congrArg (fun T : Act Q start start => T default default) h0
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one,
      Point.prepared, ht] using hdiag.symm
  rw [hu, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal w.ideal := hs.extension.run _ _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hr.repeated_link r (visible_injection hs),
    he, pull_comp, hm, expose_id] at hv
  have hx := congrArg (fun T : Act Q start start => T default default) hv
  simpa only [Point.prepared] using hx

theorem Corrects.loaded_visible (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : radius ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hw : w.Simple) (hs : Shadow D id o u w)
    (ha : ∀ j, Labels.Sparse k (a j)) (ht : K.IsTP)
    (hh : Lifted P L r e w o a K) (x : Wire A Q) (M : Act Q B B) :
    (prepare (repetition S r x)).adjoint.map
      (K.adjoint.map ((repeatedRead c v r B).adjoint.map M)) =
      (prepare x).adjoint.map (u.ideal.adjoint.map M) := by
  obtain ⟨N, hn, he⟩ := hh
  obtain ⟨z, hz⟩ := hc.loaded_simple hk hp hl hw ha hn x
  ext i j
  rw [Point.prepared, Point.prepared]
  exact hr.normalize_shadow hs he x (by rw [pull_one _ ht, Matrix.one_apply_eq]) hz M

end

end

/-!
## Transporting a readout test past an input prefix
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open SupportedChannel

variable [Finite O] [DecidableEq O] {w : Terminal G J B} {u : Net G J A B}
    {h : J → Bool} {D : O → Act Q B B} {g : Wire B Q → O}
    {M : Act Q B A} {L : Pull Q B B} {U : Space Q B A}

theorem Observes.prefixed (hv : Observes w u h D g) (hm : M ∈ serial (u.path h) ⊤)
    (hl : L ∈ cross (w.directions h)) (ht : L 1 = 1) (z : O) :
    L (test g z) * M = D z * M := by
  refine Submodule.span_induction
    (p := fun (R : Act Q B A) _ => L (test g z) * R = D z * R) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨T, he, N, _, rfl⟩
    rw [← Matrix.mul_assoc, hv.pull he hl, ht, Matrix.one_mul, Matrix.mul_assoc]
  · simp
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add, Matrix.mul_add, hx, hy]
  · intro a X _ hx
    rw [Matrix.mul_smul, Matrix.mul_smul, hx]

theorem Observes.before_loader (hv : Observes w u h D g)
    (hl : L ∈ cross (w.directions h)) (ht : L 1 = 1)
    (hu : U ≤ serial (u.path h) ⊤) {K : Pull Q A B} (hk : K ∈ cross U) (z : O) :
    K (L (test g z)) = K (D z) := by
  refine Submodule.span_induction
    (p := fun (R : Pull Q A B) _ => R (L (test g z)) = R (D z)) ?_ ?_ ?_ ?_ hk
  · rintro _ ⟨T, _, V, hv', rfl⟩
    rw [sandwich_apply, sandwich_apply, Matrix.mul_assoc, Matrix.mul_assoc,
      hv.prefixed (hu hv') hl ht]
  · rfl
  · intro X Y _ _ hx hy
    rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  · intro a X _ hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hx]

theorem Observes.prior (hw : Observes w u h D g)
    {b : Net G J A B} (hb : b.path h ≤ serial (u.path h) ⊤)
    (d : Hardware G J) (z : O) :
    ((w.finish b).run h d).adjoint.map (test g z) = (b.run h d).adjoint.map (D z) := by
  have hf := cross_pull (b.run h d) (b.run_mem h d)
  rcases w with ⟨_ | t, e⟩
  · exact hw.before_loader (L := .id) (by
      rw [← sandwich_one]
      have hi : (1 : Act Q B B) ∈ Submodule.span ℂ {(1 : Act Q B B)} :=
        Submodule.subset_span (Set.mem_singleton _)
      exact cross_mem hi hi) rfl hb hf z
  change ((t.run h d).comp (b.run h d)).adjoint.map (test g z) = _
  rw [pull_comp]
  exact hw.before_loader (cross_pull (t.run h d) (t.run_mem h d))
    (pull_one _ (t.run_tp h d)) hb hf z

end

/-!
## The observed distribution with an external input
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder
open Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

local instance emptyLoaderProbability : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

open SupportedChannel

variable [Nonempty Q] [Nonempty S] [Nonempty A] {u : Net G J A B} {a : J → Labels m r}
    {D : Companion G} {o : B → C} {w : Net G J A C}
    {K : Device Q (region S r A) (region S r B)}

theorem Corrects.loaded_output [DecidableEq O] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : radius ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hw : w.Simple) (hs : Shadow D id o u w)
    (ha : ∀ j, Labels.Sparse k (a j)) (ht : K.IsTP)
    (hh : Lifted P L r e w o a K) (f : Wire B Q → O)
    (T : Device Q (region S r A) (region S r B))
    {g : Wire (region S r B) Q → O}
    (hT : ∀ z, T.adjoint.map (test g z) =
      K.adjoint.map ((repeatedRead c v r B).adjoint.map (test f z))) (x : Wire A Q) :
    born g (T.map (density (repetition S r x))) = expected u x f := by
  rw [expected, density, density, ← KrausFamily.map_comp, ← KrausFamily.map_comp]
  funext z
  rw [born, born, trace_dual, trace_dual, pull_comp, pull_comp, hT,
    hc.loaded_visible hr hk hp hl hw hs ha ht hh x]

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

section

variable {β γ : B → Bool} {U : Space Q B A} {V : Space T B A} {D : Act Q B B}
    {a : Adapter Q T}

/-!
## Commutation of logical readout effects after changing the local dimension
-/

theorem changed_columns {L : B → Mat T T} {R : B → Mat T Q}
    (hl : Allows Scalar γ L) (hr : Allows a.cut.write β R)
    {M : Act Q B A} (hm : M ∈ U)
    (hd : CommutesOn U (unionMask β γ) D) :
    (a.unpack B).adjoint.map D * (bank L * (bank R * M)) = bank L * (bank R * (D * M)) := by
  apply pull_intertwining (X := T) (a.unpack_tp B)
  intro j
  let E : B → Mat Q T := fun i => a.decoder.op (j i)
  change D * (bank E * (bank L * (bank R * M))) = bank E * (bank L * (bank R * (D * M)))
  rw [← Matrix.mul_assoc (bank E), ← Matrix.mul_assoc (bank E),
    ← Matrix.mul_assoc (bank E * bank L), ← Matrix.mul_assoc (bank E * bank L),
    bank_mul, bank_mul]
  refine hd hm fun i hi => ?_
  obtain ⟨hβ, hγ⟩ : β i = false ∧ γ i = false := by simpa [unionMask] using hi
  obtain ⟨z, hz⟩ := hl i hγ
  obtain ⟨w, hw⟩ := a.cut.pair (L := E i) ⟨j i, rfl⟩ (hr i hβ)
  exact ⟨z * w, by rw [hz, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hw, mul_smul]⟩

theorem stable_digit (a : Adapter Q T) {u : Net G J A B} {h : J → Bool}
    (hd : StableTest (u.path h) D) :
    StableTest ((u.guard a).path h) ((a.unpack B).adjoint.map D) := by
  intro γ hg M hm L hl
  let e := a.fit u h
  have hc : CommutesOn (u.path h) (unionMask e.output γ) D :=
    hd _ (closed_union e.after (a.left hg))
  let E := (a.unpack B).adjoint.map D
  refine Submodule.span_induction (p := fun (N : Act T B A) _ =>
    E * (bank L * N) = bank L * (E * N)) ?_ ?_ ?_ ?_ (e.inside hm)
  · rintro _ ⟨I, R, F, _, hr, hf, rfl⟩
    have he := changed_columns hl hr hf hc
    rw [← digit_pull a hr hf (hd _ e.after)] at he
    simpa only [Matrix.mul_assoc] using
      congrArg (fun Z : Matrix (Wire B T) (Wire A Q) ℂ => Z * bank I) he
  · simp
  · intro x y _ _ hx hy
    simp only [Matrix.mul_add, hx, hy]
  intro z x _ hx
  simp only [Matrix.mul_smul, hx]

/-!
## A logical effect can be applied before or after decoding the physical register
-/

def digit_filter (e : Fits a.cut U V) (hd : CommutesOn U e.output D) :
    Fits a.cut (filtered D U) (filtered ((a.unpack B).adjoint.map D) V) where
  input := e.input
  output := e.output
  before := filtered_right e.before D
  after := filtered_left e.after hd
  inside := by
    rintro _ ⟨M, hm, rfl⟩
    let W := a.cut.through e.input e.output (filtered D U)
    let E := (a.unpack B).adjoint.map D
    refine Submodule.span_induction (p := fun (N : Act T B A) _ => E * N ∈ W)
      ?_ ?_ ?_ ?_ (e.inside hm)
    · rintro _ ⟨L, R, F, hl, hr, hf, rfl⟩
      unfold E
      rw [← Matrix.mul_assoc, digit_pull a hr hf hd]
      exact a.cut.factor hl hr (filtered_mem _ hf)
    · rw [Matrix.mul_zero]
      exact W.zero_mem
    · intro x y _ _ hx hy
      rw [Matrix.mul_add]
      exact W.add_mem hx hy
    intro z x _ hx
    rw [Matrix.mul_smul]
    exact W.smul_mem z hx

def digit_event (a : Adapter Q T) {u : Net G J A B} {h : J → Bool}
    (hd : StableTest (u.path h) D ∨ ∀ j, h j = false) (v : Terminal G J B) :
    Fits a.cut (v.emerge h (filtered D (u.path h)))
      ((v.guard a).emerge h (filtered ((a.unpack B).adjoint.map D) ((u.guard a).path h))) := by
  have he : CommutesOn (u.path h) (a.fit u h).output D := by
    rcases hd with hd | he
    · exact hd _ (a.fit u h).after
    rw [funext he, Adapter.fit_clean]
    exact commutes_clean _ _
  rcases v with ⟨_ | t, _⟩
  · exact digit_filter (a.fit u h) he
  exact (a.fit t h).compose (digit_filter (a.fit u h) he)

end

/-!
## The physical ballot remains valid after digit substitution
-/

section

open SupportedChannel

variable {u : Net G J A B} {w : Terminal G J B} {D : O → Act Q B B} {g : Wire B Q → O}
    {h : J → Bool}

theorem Observes.guard (hv : Observes w u h D g) (a : Adapter Q T) :
    Observes (w.guard a) (u.guard a) h (fun z => (a.unpack B).adjoint.map (D z))
      (g ∘ a.output) where
  resolves := by
    intro _
    rw [← map_sum, hv.resolves]
    simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
      Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
      KrausFamily.isTP_iff_effect_eq_one.mp (a.unpack_tp B)
  ready := hv.ready.imp (fun hs z => stable_digit a (hs z)) id
  report := by
    intro z x hx y hy
    have hp := Adapter.population
      (digit_event a (D := D z) (u := u) (hv.ready.imp (fun hs => hs z) id) w) hx
    exact hv.report z _ hp _ (fun i hi => congrArg a.report (hy i hi))

theorem Observes.point [Finite O] [DecidableEq O] (hv : Observes w u h D g)
    {b : Net G J A B} (hb : b.path h ≤ serial (u.path h) ⊤)
    {x : Wire A Q} {M : Pull Q A B} (hm : (w.finish b).AtInput h x M) :
    ∃ K ∈ b.full (G.intact _) h, K 1 x x = 1 ∧ ∀ z, M (test g z) = K (D z) := by
  rcases w with ⟨_ | t, e⟩
  · refine ⟨M, hm.mem, hm.norm, fun z => ?_⟩
    exact hv.before_loader (L := .id) (by
      rw [← sandwich_one]
      have hi : (1 : Act Q B B) ∈ Submodule.span ℂ {(1 : Act Q B B)} :=
        Submodule.subset_span (Set.mem_singleton _)
      exact cross_mem hi hi) rfl hb (b.full_le _ hm.mem) z
  obtain ⟨K, hk, hc⟩ := hm.cut
  refine ⟨K, hk, ?_, fun z => cut_value hc fun _ hl _ hr h₁ =>
    hv.before_loader (t.full_le _ hr) h₁ hb (b.full_le _ hl) z⟩
  rw [← cut_one hc]
  exact hm.norm

end

end

end

end FTQCLean.AharonovBenOr.Network.ComputationCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Digits

/-!
# Threshold after a change of dimension

Sparse faults on the larger register with coherent leakage, stability of reports, and the threshold
without a hypothesis on leakage.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

variable {T X : Ports}

/-!
## Faults on the larger register alphabet

Unmarked transitions reset each input before applying the gate.
A marked transition is allowed every operator, including leakage and
correlations. The two paths use the very same occurrence ledger.
-/

namespace Adapter

variable (a : Adapter Q T)

theorem gate_span (G : Alphabet Q) (g : G.Symbol) :
    alphabetSpace (G.guard a) g ≤
      a.cut.through (Clean (G.input g)) (Clean (G.output g)) (alphabetSpace G g) := by
  apply Submodule.span_le.mpr
  rintro M ⟨i, rfl⟩
  change (a.pack _).op i.1 * ((G.gate g).op i.2.1 * (a.unpack _).op i.2.2) ∈ _
  change Matrix.basisInclusion (a.inclusion (G.output g)) * _ ∈ _
  rw [← Matrix.mul_assoc, a.inclusion_bank]
  exact a.cut.factor (L := fun b => a.decoder.op (i.2.2 b))
    (Allows.clean fun _ => ⟨_, rfl⟩) (Allows.clean fun _ => rfl)
    (Submodule.subset_span ⟨_, rfl⟩)

def fit (u : Net G J A B) (h : J → Bool) :
    Fits a.cut (u.path h) ((u.guard a).path h) := by
  induction u with
  | gate j g =>
    change Fits a.cut (if h j then ⊤ else alphabetSpace G g)
      (if h j then ⊤ else alphabetSpace (G.guard a) g)
    cases h j
    · exact Fits.good (a.gate_span G g)
    exact Fits.bad _ a.fallback _
  | thenDo u v hu hv => exact hv.compose hu
  | both u v hu hv => exact hu.tensor hv
  | wires u i o hu => exact hu.reroute o i

theorem compress_path (u : Net G J A B) (h : J → Bool)
    (d : Hardware (G.guard a) J) (i : (a.compress ((u.guard a).run h d)).Index) :
    (a.compress ((u.guard a).run h d)).op i ∈ u.path h := by
  change (a.unpack _).op i.1 *
    (((u.guard a).run h d).op i.2.1 * Matrix.basisInclusion (a.inclusion A)) ∈ _
  rw [← Matrix.mul_assoc, a.inclusion_bank]
  exact (a.fit u h).remove (L := fun b => a.decoder.op (i.1 b))
    (fun _ => ⟨_, rfl⟩) (fun _ => rfl) ((u.guard a).run_mem _ _ _)

end Adapter

/-!
## Transport through the pure completion of a mixed circuit

Only the compressed comparison is asserted to have Kraus operators in
the smaller path. The actual large-alphabet evolution may leak, and
the protected mixed circuit is never assumed to be pure.
-/

section

variable (a : Adapter Q T)

theorem Extension.guard {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}
    (h : Extension i o u v) : Extension i o (u.guard a) (v.guard a) := by
  induction h with
  | same => exact Extension.same _
  | sink h => exact Extension.sink h
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f => exact e.both f
  | attach _ w e => exact e.attach (w.guard a)
  | wires _ j k l m x y e => exact e.wires j k l m x y
  | reroute _ j k x y e => exact e.reroute j k x y

theorem Link.compress {o : B → C} {L : Device T A B} {R : Device T A C}
    (h : Link id o L R) : Link id o (a.compress L) (a.compress R) := by
  intro M
  rw [a.compress_pull, a.compress_pull, a.unpack_expose, h, expose_id, expose_id]

namespace Entrance

variable {P : Book G S m} {L : Reader G S m} {D : Companion G}
    [Nonempty S] [Nonempty A] {e : A ↪ J}
    {u : Net G J A B} {v : Net G J A C} {o : B → C} {p : J → Labels m r}

theorem lifted_guard (h : Shadow D id o u v) (hp : P.Aligned D)
    (d : Hardware (G.guard a) (sites m r J)) :
    Lifted P L r e v o p
      (a.compress (((compile P L r e u).guard a).run (flatten m r p) d)) := by
  let b := flatten m r p
  let w := compile P L r e v
  have hm := ((compile_shadow h hp e L r).extension.guard a).run b d
  refine ⟨_, cross_pull _ (a.compress_path w b d), ?_⟩
  exact fun M => (hm.compress a M).trans (expose_id _)

end Entrance

end

/-!
## The physical support of a guarded path

Every populated large-register output has a populated small-register
report. On a damaged wire this uses closure under arbitrary matrices,
including a replacement that returns the fallback letter.
-/

section

variable {a : Adapter Q T} {β : B → Bool} {U : Space Q B A} {V : Space T B A}

theorem Adapter.agree {R : B → Mat T Q} (hr : Allows a.cut.write β R)
    {x : Wire B T} {y : Wire B Q} (hx : bank R x y ≠ 0) :
    Off β y (a.output x) := by
  intro i hi
  have hn := bank_nonzero hx i
  have he : R i = Matrix.basisInclusion a.embed := hr i hi
  rw [he, Matrix.basisInclusion, Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hn
  have hy : x i = a.embed (y i) := by
    by_contra h
    exact hn (ite_eq_right h)
  exact (congrArg a.report hy |>.trans (a.report_embed _)).symm

theorem Adapter.population (h : Fits a.cut U V) {x : Wire B T}
    (hx : Populated V x) : Populated U (a.output x) := by
  obtain ⟨M, hm, z, hz⟩ := hx
  suffices ∀ N ∈ a.cut.through h.input h.output U, N x z ≠ 0 → Populated U (a.output x)
    from this M (h.inside hm) hz
  intro N hn
  induction hn using Submodule.span_induction with
  | mem N hn =>
    obtain ⟨L, R, P, _, hr, hp, rfl⟩ := hn
    intro he
    rw [Matrix.mul_apply] at he
    obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero he
    have h' := left_ne_zero_of_mul hb
    rw [Matrix.mul_apply] at h'
    obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero h'
    exact LeftClosed.populate h.after ⟨P, hp, b, right_ne_zero_of_mul hy⟩
      (Adapter.agree hr (left_ne_zero_of_mul hy))
  | zero => simp
  | add M N _ _ ih jh =>
    intro he
    by_cases hm : M x z = 0
    · apply jh
      simpa only [Matrix.add_apply, hm, zero_add] using he
    exact ih hm
  | smul c N _ ih =>
    exact fun he => ih (right_ne_zero_of_mul (show c * N x z ≠ 0 from he))

theorem Adapter.fit_clean (a : Adapter Q T) (u : Net G J A B) :
    (a.fit u (fun _ => false)).output = Clean B := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv => exact hv
  | both u v hu hv =>
    funext i
    cases i with
    | inl i => exact congrFun hu i
    | inr i => exact congrFun hv i
  | wires u i o hu => exact funext fun j => congrFun hu (o j)

end

/-!
## Projecting a readout event before the terminal operation

A tail only has to report the value on the support of the preceding
path. Insensitivity is required on its damaged wires, or follows from
their absence when every mark is clean.
-/

section

open SupportedChannel

namespace Adapter

variable {a : Adapter Q T} {U : Space Q B A} {V : Space T B A}
    [DecidableEq O] {f : Wire B Q → O}

theorem selection (h : Fits a.cut U V)
    (hf : Insensitive U h.output f) (z : O) {M : Act T B A}
    (hm : M ∈ V) :
    Matrix.fiberProj (f ∘ a.output) z * M ∈
      a.cut.through h.input h.output (selected f z U) := by
  let W := a.cut.through h.input h.output (selected f z U)
  let D : Act T B B := Matrix.fiberProj (f ∘ a.output) z
  refine Submodule.span_induction (p := fun (N : Act T B A) _ => D * N ∈ W)
    ?_ ?_ ?_ ?_ (h.inside hm)
  · rintro _ ⟨L, R, G, hl, hr, hg, rfl⟩
    have he : D * (bank R * G) = bank R * (Matrix.fiberProj f z * G) := by
      refine test_through (f := f ∘ a.output) ?_
      intro x y b hx hy
      exact hf _ _ ⟨G, hg, b, hy⟩ (Adapter.agree hr hx)
    rw [← Matrix.mul_assoc, he]
    exact a.cut.factor hl hr (selected_mem _ _ hg)
  · rw [Matrix.mul_zero]
    exact W.zero_mem
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add]
    exact W.add_mem hx hy
  · intro a X _ hx
    rw [Matrix.mul_smul]
    exact W.smul_mem _ hx

def project (h : Fits a.cut U V) (hf : Insensitive U h.output f) (z : O) :
    Fits a.cut (selected f z U) (selected (f ∘ a.output) z V) where
  input := h.input
  output := h.output
  before := RightClosed.selected h.before f z
  after := LeftClosed.selected h.after hf z
  inside := by
    rintro _ ⟨M, hm, rfl⟩
    exact selection h hf z hm

variable (a)

def restrict_event {u : Net G J A B} {h : J → Bool}
    (hf : Stable (u.path h) f ∨ ∀ j, h j = false) (z : O) :
    Fits a.cut (selected f z (u.path h)) (selected (f ∘ a.output) z ((u.guard a).path h)) :=
  project (a.fit u h) (by
    rcases hf with hs | hh
    · exact hs _ (a.fit u h).after
    rw [funext hh, fit_clean]
    exact insensitive_clean _ _) z

end Adapter

end

namespace Adapter

variable (a : Adapter Q T)

/-!
## The valid subspace inside a guarded fault path

The opposite inclusion is useful for a different reason. A physical
output position freely changed by a path must also be freely changeable
before the dimension change.
-/

def put (A : Ports) := bank (fun _ : A => Matrix.basisInclusion a.embed)

def take (A : Ports) := bank (fun _ : A => (Matrix.basisInclusion a.embed)ᴴ)

theorem retract (A : Ports) : a.take A * a.put A = 1 := by
  have he : (Matrix.basisInclusion a.embed)ᴴ * Matrix.basisInclusion a.embed = 1 :=
    Matrix.basisInclusion_isIsometry _
  rw [take, put, bank_mul]
  simp only [he, bank_one]

def inject : Act Q B A →ₗ[ℂ] Act T B A where
  toFun M := a.put B * M * a.take A
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem inject_mul (M : Act Q C B) (N : Act Q B A) :
    a.inject (M * N) = a.inject M * a.inject N := by
  change a.put C * (M * N) * a.take A =
    a.put C * M * a.take B * (a.put B * N * a.take A)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (a.take B) (a.put B), a.retract, Matrix.one_mul]

theorem inject_beside (M : Act Q B A) (N : Act Q D C) :
    a.inject (beside M N) = beside (a.inject M) (a.inject N) := by
  change a.put _ * beside M N * a.take _ = beside (a.put _ * M * a.take _)
    (a.put _ * N * a.take _)
  rw [put, take, bank_side, bank_side, beside_mul, beside_mul]
  rfl

theorem inject_rename (e : D ≃ B) (d : C ≃ A) (M : Act Q B A) :
    a.inject (rename e d M) = rename e d (a.inject M) := by
  change a.put D * rename e d M * a.take C = rename e d (a.put B * M * a.take A)
  rw [← rename_mul e d d, ← rename_mul e e d]
  simp only [put, take, rename_bank]

theorem inject_gate (g : G.Symbol) {M : Act Q (G.output g) (G.input g)}
    (h : M ∈ alphabetSpace G g) : a.inject M ∈ alphabetSpace (G.guard a) g := by
  suffices alphabetSpace G g ≤ (alphabetSpace (G.guard a) g).comap a.inject from this h
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  refine Submodule.subset_span ⟨((), j, fun _ => Sum.inl ()), ?_⟩
  change Matrix.basisInclusion (a.inclusion (G.output g)) * ((G.gate g).op j *
    a.take _) = a.put _ * (G.gate g).op j * a.take _
  rw [a.inclusion_bank, ← Matrix.mul_assoc]
  rfl

/-!
## Transporting stability of a classical report

This works even for surjective embeddings and all output masks.
It does not rely on reserving a distinguished invalid digit string.
-/

theorem inject_path (u : Net G J A B) (h : J → Bool) :
    u.path h ≤ ((u.guard a).path h).comap a.inject := by
  induction u with
  | gate j g =>
    change (if h j then ⊤ else alphabetSpace G g) ≤
      (if h j then ⊤ else alphabetSpace (G.guard a) g).comap a.inject
    cases h j
    · exact fun _ hm => a.inject_gate (G := G) g hm
    intro M _
    exact (show a.inject M ∈ (⊤ : Space T (G.output g) (G.input g)) from Submodule.mem_top)
  | thenDo u v hu hv =>
    rw [Net.path, Net.guard, Net.path]
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, inject_mul]
    exact serial_mem (hv hm) (hu hn)
  | both u v hu hv =>
    rw [Net.path, Net.guard, Net.path]
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, inject_beside]
    exact parallel_mem (hu hm) (hv hn)
  | wires u i o hu =>
    rintro _ ⟨M, hm, rfl⟩
    change a.inject (rename o i M) ∈ route o i ((u.guard a).path h)
    rw [inject_rename]
    exact route_mem _ _ (hu hm)

theorem extend_change (β : B → Bool) {R : B → Mat Q Q} (hr : Allows Scalar β R) :
    ∃ W : B → Mat T T, Allows Scalar β W ∧ bank W * a.put B = a.put B * bank R := by
  let E := Matrix.basisInclusion a.embed
  have he : Eᴴ * E = 1 := Matrix.basisInclusion_isIsometry _
  have split (j : B) : ∃ W : Mat T T, (β j = false → Scalar W) ∧ W * E = E * R j := by
    cases hj : β j
    · obtain ⟨z, hz⟩ := hr _ hj
      exact ⟨z • 1, fun _ => ⟨z, rfl⟩, by
        rw [hz, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]⟩
    exact ⟨E * R j * Eᴴ, fun h => by contradiction,
      by rw [Matrix.mul_assoc, he, Matrix.mul_one]⟩
  choose W hw heq using split
  exact ⟨W, hw, by rw [put, bank_mul, bank_mul]; exact congrArg bank (funext heq)⟩

theorem left {u : Net G J A B} {h : J → Bool} {β : B → Bool}
    (hl : LeftClosed ((u.guard a).path h) β) : LeftClosed (u.path h) β := by
  intro M hm R hr
  obtain ⟨W, hw, he⟩ := a.extend_change β hr
  have hv : a.inject M ∈ (u.guard a).path h := a.inject_path u h hm
  have he' : a.take B * (bank W * a.inject M) * a.put A ∈ u.path h :=
    (a.fit u h).remove (fun _ => ⟨Sum.inl (), rfl⟩) (fun _ => rfl) (hl hv hw)
  change a.take B * (bank W * (a.put B * M * a.take A)) * a.put A ∈ u.path h at he'
  simp only [Matrix.mul_assoc] at he'
  rw [a.retract, Matrix.mul_one, ← Matrix.mul_assoc (bank W), he,
    Matrix.mul_assoc, ← Matrix.mul_assoc (a.take B), a.retract, Matrix.one_mul] at he'
  exact he'

theorem stable {u : Net G J A B} {h : J → Bool} {f : Wire B Q → O}
    (hf : Stable (u.path h) f) : Stable ((u.guard a).path h) (f ∘ a.output) :=
  fun β hl _ _ hx hy =>
    hf β (a.left hl) _ _ (Adapter.population (a.fit u h) hx)
      (fun i hi => congrArg a.report (hy i hi))

end Adapter

/-!
## The terminal voter after dimension conversion

The guard is inserted in every existing transition. This preserves
the boundary between the computation and its readout, for both an
empty tail and a nonempty decoding circuit.
-/

section

variable (a : Adapter Q T)

namespace Terminal

def guard (v : Terminal G J B) : Terminal (G.guard a) J B where
  body := v.body.map (Net.guard a)
  marks := v.marks

theorem guard_finish (v : Terminal G J B) (w : Net G J A B) :
    (v.finish w).guard a = (v.guard a).finish (w.guard a) := by
  rcases v with ⟨_ | _, _⟩ <;> rfl

def guard_event [DecidableEq O] {u : Net G J A B} {h : J → Bool}
    {f : Wire B Q → O} (hf : Stable (u.path h) f ∨ ∀ j, h j = false)
    (v : Terminal G J B) (z : O) :
    Fits a.cut (v.emerge h (selected f z (u.path h)))
      ((v.guard a).emerge h (selected (f ∘ a.output) z ((u.guard a).path h))) := by
  rcases v with ⟨_ | t, _⟩
  · exact a.restrict_event hf z
  exact (a.fit t h).compose (a.restrict_event hf z)

theorem Records.guard [DecidableEq O] {v : Terminal G J B} {u : Net G J A B}
    {h : J → Bool} {f g : Wire B Q → O} (hv : v.Records u h f g) :
    (v.guard a).Records (u.guard a) h (f ∘ a.output) (g ∘ a.output) where
  ready := hv.ready.imp (fun x => a.stable x) id
  report := by
    intro z x hx y hy
    have hp := Adapter.population (guard_event a hv.ready v z) hx
    exact hv.report z _ hp _ (fun i hi => congrArg a.report (hy i hi))

end Terminal

namespace Entrance

variable [Nonempty S] [Nonempty A] {P : Book G S m} {L : Reader G S m}

theorem guard_prefix (r : ℕ) (e : A ↪ J) (u : Net G J A B) (h : sites m r J → Bool) :
    ((compile P L r e u).guard a).path h ≤ serial (((P.compile r u).guard a).path h) ⊤ := by
  induction r generalizing J A B with
  | zero =>
    let b : J → Bool := h
    change (u.guard a).path b ≤ serial ((u.guard a).path b) ⊤
    intro M hm
    have he := serial_mem hm
      (show (1 : Act T A A) ∈ (⊤ : Space T A A) from Submodule.mem_top)
    simpa only [Matrix.mul_one] using he
  | succ r ih =>
    have ht := ih (L.below e) (step P L e u) h
    rw [step, compile_then, Net.guard] at ht
    exact ht.trans ((serial_reassociate (((P.compile r (P.grow u)).guard a).path h)
      (((P.compile r (L.panel e).net).guard a).path h) ⊤).trans
        (serial_mono le_rfl le_top))

end Entrance

end

/-!
## Sparse paths with coherent leakage

The same marked sites control the protected voter, the mixed pure
completion and the input stage. No independence of leakage events is
used. Faulty gates are arbitrary local CPTP replacements.
-/

section

open SupportedChannel

namespace Entrance

variable (a : Adapter Q T) [Nonempty S] [Nonempty A] [Nonempty B]

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {D : Companion G}

theorem sparse_guard [Finite O] [DecidableEq O] (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k)
    (hp : P.Aligned D) {u : Net G J A B} (hu : Completed D u)
    (e : A ↪ J) (o : B ↪ J) (x : Wire A Q) (f : Wire B Q → O)
    {p : J → Labels m r} (ha : ∀ j, Labels.Sparse k (p j))
    (d : Hardware (G.guard a) (sites m r J)) :
    let v := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    born (f ∘ R.ballot r B ∘ a.output) ((((v.finish b).guard a).run (flatten m r p) d).map
      (density (a.input (repetition S r x)))) = expected u x f := by
  intro v b
  obtain ⟨_, _, _, hw, hs⟩ := hu
  have hv := Terminal.sparse l hc hr u o f ha
  have hb := guard_prefix (P := P) (L := L) a r e u (flatten m r p)
  rw [Terminal.guard_finish]
  refine (Terminal.replaced_before (hv.guard a) hb d _).trans ?_
  have he := (lifted_guard (L := L) (e := e) (p := p) a hs hp d).output
    l hl hw ha (a.compress_tp ((b.guard a).run_tp _ d)) hs x f
  rw [a.compress_born] at he
  exact he

end Entrance

end

section

open PhysicalClock SignedClock SupportedChannel

namespace Entrance

variable (a : Adapter Q T) [Nonempty S] [Nonempty A] [Nonempty B]

/-!
## Occurrence numbers survive the change of alphabet

The mask is on the packed physical occurrences. Its support goes
through the existing address map, with no new choice of representatives.
-/

section

variable (P : Book G S m) (L R : Reader G S m) {c : Coding Q S}
    [DecidableEq J] [Fintype J]

theorem guard_masked_run (u : Net G J A B) (d : Hardware (G.guard a) (Occurrence P L R r u))
    (F : Finset (Occurrence P L R r u)) :
    let i := address m r ((J ⊕ A) ⊕ B)
    let b := (addressed P L R r u).enumerate
    ((physical P L R r u).guard a).run (enabled (mask (fun _ => .actual) F)) d =
      ((executed P L R r u).guard a).run (flags P L R u F) ((d.via b).via i) := by
  intro i b
  let h := flags P L R u F ∘ i.symm
  have he (j) (hj : j ∈ ((addressed P L R r u).guard a).events) :
      enabled (mask (fun _ => .actual) F) (b j) = h j := by
    rw [Net.guard_events] at hj
    rw [Bool.eq_iff_iff, show h j = flags P L R u F (i.symm j) from rfl, struck]
    rw [show address m r ((J ⊕ A) ⊕ B) (i.symm j) = j from i.apply_symm_apply j]
    conv_rhs => rw [← show (b j).val = j from Net.enumerate_val hj]
    simp [enabled, mask]
  rw [physical, Net.packed, Net.guard_index, Net.run_index _ _ _ h d he,
    addressed, Net.guard_index]
  exact Net.run_index _ _ _ _ _ (fun j _ => by simp [h, i])

theorem guard_masked [Finite O] [DecidableEq O] {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k) (hp : P.Aligned D)
    (u : Net G J A B) (hu : Completed D (front u))
    (x : Wire A Q) (f : Wire B Q → O) (d : Hardware (G.guard a) (Occurrence P L R r u))
    (F : Finset (Occurrence P L R r u)) (hg : coarse (locate P L R r u) k F = ∅) :
    ((physical P L R r u).guard a).reports d (density (a.input (repetition S r x)))
      (f ∘ R.ballot r B ∘ a.output) (mask (fun _ => .actual) F) =
      expected u x f := by
  rw [Net.reports, guard_masked_run, ← expected_front u]
  exact sparse_guard a l hc hl hr hp hu (initial J A B) (final J A B) x f
    ((classified _).mp hg) _

end

/-!
## A local-noise threshold without a no-leakage assumption

The signed expansion is taken on the enlarged device itself. It is
the sparse comparison, with the same marked events, that transfers across
dimensions.
-/

section

open scoped ComplexOrder

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {D : Companion G}
    [Fintype O] [DecidableEq O]

theorem guard_threshold [DecidableEq J] [Fintype J]
    (l : P.LocalRule c.cut k) (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k)
    (ha : P.Aligned D) (hk : 0 < k)
    (u : Net G J A B) (hu : Completed D (front u)) (hn : u.Numbered)
    (hp : (physical P L R r u).Numbered) (x : Wire A Q) (f : Wire B Q → O)
    (he : 0 < ε) (hd : r = SignedClock.depth k (volume u) ε) :
    ((physical P L R r u).guard a).LocalOutput (a.input (repetition S r x))
      (f ∘ R.ballot r B ∘ a.output) (expected u x f) (limit m) ε := by
  intro η _ hη d h
  refine ⟨Net.noisy_dist _ _ (density_psd _) ?_ _, ?_⟩
  · rw [density_trace, Complex.one_re]
  have ho : ((physical P L R r u).guard a).events.Nodup := by
    rw [Net.guard_events]
    exact hp.once
  refine (Net.noisy_error (locate P L R r u) (once P L R r u) hk _ ho d (h.mono hη.le)
    _ ?_ _ _ (guard_masked a P L R l hc hl hr ha u hu x f d)).trans ?_
  · rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
      density_trace, Complex.one_re]
  rw [← volume_eq u hn, hd]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk he)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith)

theorem Simulation.guarded {I : Type} [Fintype I] [DecidableEq I] {p : ℕ}
    {u : Net K J A B} {v : Net G I A B} (h : Simulation P L R u v w d t p r q η ε)
    (l : P.LocalRule c.cut 1) (hc : c.Margin) (hl : L.Writes c 1) (hr : R.Correct c 1)
    (ha : P.Aligned D) (hv : Completed D (front v))
    (x : Wire A Q) (f : Wire B Q → O) (he : 0 < ε) :
    ((physical P L R r v).guard a).LocalOutput (a.input (repetition S r x))
      (f ∘ R.ballot r B ∘ a.output) (expected u x f) (limit m) ε := by
  have hμ : 0 < min ε 1 := lt_min he zero_lt_one
  have hδ : min ε 1 / 2 / 2 ≤ 1 / 2 := by linarith [min_le_right ε 1]
  have ht : r = SignedClock.depth 1 (volume v) (min ε 1 / 2) := by
    rw [SignedClock.depth, min_eq_left hδ, h.depth_eq]
  have hg := guard_threshold a l hc hl hr ha (by decide) v hv
    h.translation.numbered h.packed x f (by positivity) ht
  exact hg.transfer (source_error u v h.translation.close hμ.le x f)
    (by linarith [min_le_left ε 1])

end

end Entrance

end

end

end FTQCLean.AharonovBenOr.Network

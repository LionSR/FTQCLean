/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Occurrences

/-!
# Observables on visible wires

Pullbacks of observables through a circuit with hidden wires, recursive level reduction, and output
probabilities.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

section

variable {A B C D E F Q X Y Z : Ports}

/-!
## Recursive level reduction down to the named faulty gates

All histories of all lower-level rectangles are retained. Along a
path with no bad roots every Kraus operator between the comparison
maps is in the span of the unmodified source circuit.
-/

section

variable {S : Ports} {G : Alphabet Q} {m k r : ℕ} {J : Type}
    {P : Book G S m} {c : Coding Q S}

/-- Regrouping of the five factors of a compiled path between its two interfaces. -/
theorem reassociate {I J K L R T : Type} [Fintype J] [Fintype K] [Fintype L] [Fintype R]
    (a : Matrix I J ℂ) (b : Matrix J K ℂ) (x : Matrix K L ℂ)
    (d : Matrix L R ℂ) (e : Matrix R T ℂ) {U : Submodule ℂ (Matrix I T ℂ)}
    (h : a * (b * x * d) * e ∈ U) : a * b * x * (d * e) ∈ U := by
  simpa only [Matrix.mul_assoc] using h

theorem Book.LocalRule.recursive (h : P.LocalRule c.cut k) (r : ℕ)
    (u : Net G J A B) (a : J → Labels m r) :
    ∀ M ∈ (P.compile r u).path (flatten m r a), ∀ i j,
      (c.unpack r B).op i * M * (c.load r A).op j ∈ u.path (fun x => Labels.bad k (a x)) := by
  induction r generalizing J A B with
  | zero =>
    intro M hm i j
    let N : Act Q B A := M
    change (1 : Act Q B B) * N * (1 : Act Q A A) ∈ u.path (fun i => a i)
    rw [Matrix.one_mul, Matrix.mul_one]
    exact hm
  | succ r ih =>
    intro M hm i j
    have hu := ih (P.grow u) (descendants a) M hm i.2 j.1
    have hr := h.reduce c.letter _ _ hu (fun s => c.reads (i.1 s)) (fun _ => c.writes)
    rw [promote_descendants, ← c.at_cut _ i.1 j.2] at hr
    exact reassociate _ _ _ _ _ hr

def Book.execute (P : Book G S m) (r : ℕ) (u : Net G J A B)
    (a : J → Labels m r) (d : Hardware G (sites m r J)) :
    Device Q (region S r A) (region S r B) :=
  (P.compile r u).run (flatten m r a) d

theorem Book.execute_tp (P : Book G S m) (r : ℕ) (u : Net G J A B)
    (a : J → Labels m r) (d : Hardware G (sites m r J)) : (P.execute r u a d).IsTP :=
  (P.compile r u).run_tp _ _

/-- Analytical comparison only. The actual circuit is `Book.execute`. -/
def Book.decoded (P : Book G S m) (c : Coding Q S) (r : ℕ) (u : Net G J A B)
    (a : J → Labels m r) (d : Hardware G (sites m r J)) : Device Q A B :=
  (c.unpack r B).comp ((P.execute r u a d).comp (c.load r A))

theorem Book.decoded_tp (P : Book G S m) (c : Coding Q S) (r : ℕ) (u : Net G J A B)
    (a : J → Labels m r) (d : Hardware G (sites m r J)) : (P.decoded c r u a d).IsTP :=
  (c.unpack_tp _ _).comp ((P.execute_tp _ _ _ _).comp (c.load_tp _ _))

theorem Book.LocalRule.decoded_mem (h : P.LocalRule c.cut k) (r : ℕ)
    (u : Net G J A B) (a : J → Labels m r) (d : Hardware G (sites m r J))
    (i : (P.decoded c r u a d).Index) :
    (P.decoded c r u a d).op i ∈ u.path (fun x => Labels.bad k (a x)) := by
  have he := h.recursive r u a _ ((P.compile r u).run_mem _ d i.2.1) i.1 i.2.2
  rw [Matrix.mul_assoc] at he
  exact he

theorem Book.LocalRule.sparse_path (h : P.LocalRule c.cut k) (r : ℕ)
    (u : Net G J A B) (a : J → Labels m r) (d : Hardware G (sites m r J))
    (ha : ∀ j, Labels.Sparse k (a j)) (i : (P.decoded c r u a d).Index) :
    (P.decoded c r u a d).op i ∈ u.path (fun _ => false) := by
  have e : (fun x => Labels.bad k (a x)) = (fun _ => false) := funext ha
  exact e ▸ h.decoded_mem r u a d i

end

/-!
## A source circuit of isometries

Only source vertices need a pure ideal action. A recipe for such
a vertex can include arbitrary trace-preserving measurements,
preparations, private work registers and discards. Its altered
paths are handled by the one-step rule.
-/

/-- This is a test on individual ideal labels. A unitary, a delay
and a basis preparation each use one ideal Kraus operator. -/
def SingleLine {I J : Type} (K : KrausFamily I J) : Prop :=
  ∃ T : Matrix J I ℂ, ∀ i, ∃ c : ℂ, K.op i = c • T

theorem single_line {I J : Type} (T : Matrix J I ℂ) :
    SingleLine (KrausFamily.single T) :=
  ⟨T, fun _ => ⟨1, (one_smul _ T).symm⟩⟩

def Thin (U : Space Q B A) : Prop :=
  ∃ T : Act Q B A, ∀ M ∈ U, ∃ c : ℂ, M = c • T

theorem thin_span (R : Set (Act Q B A)) (T : Act Q B A)
    (h : ∀ M ∈ R, ∃ c : ℂ, M = c • T) : Thin (Submodule.span ℂ R) := by
  have he : Submodule.span ℂ R ≤ Submodule.span ℂ {T} := by
    refine Submodule.span_le.mpr ?_
    intro M hm
    obtain ⟨c, rfl⟩ := h _ hm
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  refine ⟨T, ?_⟩
  intro M hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (he hm)
  exact ⟨_, hc.symm⟩

theorem thin_serial {U : Space Q C B} {V : Space Q B A} (u : Thin U) (v : Thin V) :
    Thin (serial U V) := by
  obtain ⟨M, hm⟩ := u
  obtain ⟨N, hn⟩ := v
  refine thin_span _ (M * N) ?_
  rintro _ ⟨S, hs, T, ht, rfl⟩
  obtain ⟨a, rfl⟩ := hm S hs
  obtain ⟨d, rfl⟩ := hn T ht
  exact ⟨a * d, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩

theorem thin_parallel {U : Space Q B A} {V : Space Q D C} (u : Thin U) (v : Thin V) :
    Thin (parallel U V) := by
  obtain ⟨M, hm⟩ := u
  obtain ⟨N, hn⟩ := v
  refine thin_span _ (beside M N) ?_
  rintro _ ⟨S, hs, T, ht, rfl⟩
  obtain ⟨a, rfl⟩ := hm S hs
  obtain ⟨d, rfl⟩ := hn T ht
  refine ⟨a * d, ?_⟩
  rw [beside, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rfl

theorem thin_route {U : Space Q B A} (e : D ≃ B) (d : C ≃ A) (u : Thin U) :
    Thin (route e d U) := by
  obtain ⟨M, hm⟩ := u
  refine ⟨rename e d M, ?_⟩
  rintro _ ⟨S, hs, rfl⟩
  obtain ⟨c, rfl⟩ := hm S hs
  exact ⟨c, rfl⟩

namespace Net

variable {G : Alphabet Q} {J : Type}

def Simple : {A B : Ports} → Net G J A B → Prop
  | _, _, .gate _ g => SingleLine (G.gate g)
  | _, _, .thenDo u v => u.Simple ∧ v.Simple
  | _, _, .both u v => u.Simple ∧ v.Simple
  | _, _, .wires u _ _ => u.Simple

def ideal (u : Net G J A B) := u.run (fun _ => false) (G.intact J)

theorem ideal_tp (u : Net G J A B) : u.ideal.IsTP := u.run_tp _ _

theorem ideal_mem (u : Net G J A B) (i : u.ideal.Index) :
    u.ideal.op i ∈ u.path (fun _ => false) := u.run_mem _ _ i

theorem simple_thin (u : Net G J A B) (h : u.Simple) : Thin (u.path (fun _ => false)) := by
  induction u with
  | gate j g =>
    obtain ⟨T, ht⟩ := h
    refine thin_span (Set.range (G.gate g).op) T ?_
    rintro _ ⟨i, rfl⟩
    exact ht i
  | thenDo u v hu hv => exact thin_serial (hv h.2) (hu h.1)
  | both u v hu hv => exact thin_parallel (hu h.1) (hv h.2)
  | wires u i o hu => exact thin_route o i (hu h)

end Net

/-!
## Turning a quantum path inclusion into exact output probabilities

Trace preservation fixes the total squared Kraus coefficient.
This step is essential even for a pure ideal circuit. The conclusion
concerns the family summed over all outcomes, with no postselection.
-/

section

section Line

variable {I J : Type} [Fintype I] [Fintype J]

theorem line_factor (K : KrausFamily I J) (M : Matrix J I ℂ)
    (h : ∀ i, ∃ a : ℂ, K.op i = a • M) :
    ∃ z : ℂ, K.effect = z • (Mᴴ * M) ∧
      ∀ ρ, K.map ρ = z • (M * ρ * Mᴴ) := by
  choose a ha using h
  refine ⟨∑ i, star (a i) * a i, ?_, ?_⟩
  · rw [KrausFamily.effect, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  intro ρ
  rw [KrausFamily.map_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

theorem line_agreement [DecidableEq I] (x : I) {K L : KrausFamily I J}
    (hk : K.IsTP) (hl : L.IsTP) (M : Matrix J I ℂ)
    (hK : ∀ i, ∃ a : ℂ, K.op i = a • M) (hL : ∀ i, ∃ a : ℂ, L.op i = a • M) :
    K.map = L.map := by
  obtain ⟨a, ha, h₁⟩ := line_factor K M hK
  obtain ⟨b, hb, h₂⟩ := line_factor L M hL
  rw [KrausFamily.isTP_iff_effect_eq_one, ha] at hk
  rw [KrausFamily.isTP_iff_effect_eq_one, hb] at hl
  have he := congrArg (fun T : Matrix I I ℂ => T x x) hk
  have hf := congrArg (fun T : Matrix I I ℂ => T x x) hl
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at he hf
  have hn := right_ne_zero_of_mul (he ▸ (one_ne_zero : (1 : ℂ) ≠ 0) :
    a * (Mᴴ * M) x x ≠ 0)
  have hab := mul_right_cancel₀ hn (he.trans hf.symm)
  exact LinearMap.ext fun ρ => (h₁ ρ).trans (by rw [hab, h₂])

end Line

variable {S : Ports} {G : Alphabet Q} {m k r : ℕ} {J : Type}
    {P : Book G S m} {c : Coding Q S}

/-- Equality as linear maps, including action on off-diagonal matrix units.
The input circuit contains only isometries and other single-line families. -/
theorem Book.LocalRule.exact_map (h : P.LocalRule c.cut k) (u : Net G J A B)
    (hp : u.Simple) (a : J → Labels m r) (d : Hardware G (sites m r J))
    (ha : ∀ j, Labels.Sparse k (a j)) :
    (P.decoded c r u a d).map = u.ideal.map := by
  obtain ⟨T, ht⟩ := u.simple_thin hp
  exact line_agreement (fun _ => c.letter) (P.decoded_tp _ _ _ _ _) u.ideal_tp T
    (fun i => ht _ (h.sparse_path _ u a d ha i)) (fun i => ht _ (u.ideal_mem i))

theorem Book.LocalRule.actual_born (h : P.LocalRule c.cut k) (u : Net G J A B)
    (hp : u.Simple) (a : J → Labels m r) (d : Hardware G (sites m r J))
    (ha : ∀ j, Labels.Sparse k (a j)) {O : Type} [DecidableEq O] (f : Wire B Q → O)
    (ρ : Act Q A A) :
    SupportedChannel.born (f ∘ c.outcome r B)
        ((P.execute r u a d).map ((c.load r A).map ρ)) =
      SupportedChannel.born f (u.ideal.map ρ) := by
  rw [← c.born_unpack, ← h.exact_map u hp a d ha, Book.decoded,
    KrausFamily.map_comp, KrausFamily.map_comp]

end

/-!
## Initial preparation and physical readout

The source starts with no quantum wires. All computational input
letters are supplied by vertices in the source circuit. Every such
vertex is recursively expanded and noisy under the same physical
draw. Only the classical postprocessing of measured letters is free.
-/

section

open scoped ComplexOrder

abbrev start : Ports := Ports.of Empty

scoped instance startEmpty : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

/-- The only labelling of the empty set of ports. -/
def emptyMap : start → one := Empty.elim

variable {S : Ports} {G : Alphabet Q} {m k r : ℕ} {J O : Type}
    {P : Book G S m} {c : Coding Q S}

theorem region_empty (S A : Ports) (r : ℕ) (h : IsEmpty A) :
    IsEmpty (region S r A) := by
  induction r generalizing A with
  | zero => exact h
  | succ r ih => exact ih _ ⟨fun p => h.false p.1⟩

theorem closed_input (c : Coding Q S) (r : ℕ) :
    (c.load r start).map 1 = 1 := by
  let := region_empty S start r inferInstance
  let x : Wire start Q := fun _ => c.letter
  ext u v
  rw [(c.load_tp r start).map_apply_of_subsingleton _ x x, Matrix.one_apply_eq,
    Subsingleton.elim u v, Matrix.one_apply_eq]

variable [DecidableEq O]

def Book.output (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (f : Wire B Q → O) (a : J → Labels m r)
    (d : Hardware G (sites m r J)) : O → ℝ :=
  SupportedChannel.born (f ∘ c.outcome r B) ((P.execute r u a d).map 1)

def Net.expected (u : Net G J start B) (f : Wire B Q → O) : O → ℝ :=
  SupportedChannel.born f (u.ideal.map 1)

theorem Book.LocalRule.output_eq (h : P.LocalRule c.cut k) (u : Net G J start B)
    (hp : u.Simple) (f : Wire B Q → O) (a : J → Labels m r)
    (d : Hardware G (sites m r J)) (ha : ∀ j, Labels.Sparse k (a j)) :
    P.output c r u f a d = u.expected f := by
  have he := h.actual_born u hp a d ha f 1
  rwa [closed_input] at he

variable [Fintype O]

private theorem empty_born {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Subsingleton I] [Nonempty I] (K : KrausFamily I T) (h : K.IsTP) (f : T → O) :
    IsProbDist (SupportedChannel.born f (K.map 1)) :=
  SupportedChannel.born_dist _ (K.map_posSemidef Matrix.PosSemidef.one)
    (by rw [KrausFamily.trace_map h, Matrix.trace_one, Fintype.card_eq_one_iff.mpr
      ⟨Classical.arbitrary _, fun _ => Subsingleton.elim _ _⟩]; simp)

theorem Net.expected_dist (u : Net G J start B) (f : Wire B Q → O) :
    IsProbDist (u.expected f) :=
  empty_born _ u.ideal_tp _

theorem Book.output_dist (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (f : Wire B Q → O) (a : J → Labels m r)
    (d : Hardware G (sites m r J)) : IsProbDist (P.output c r u f a d) := by
  let := region_empty S start r inferInstance
  exact empty_born _ (P.execute_tp _ _ _ _) _

end

end

section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

/-!
## Viewing the retained wires of a larger circuit

An observable on the visible outputs acts by the identity on the
remaining wires. The elementary identities below include empty
wire sets and arbitrary changes of port names.
-/

def HiddenEq (i : A → B) (x y : Wire B Q) : Prop :=
  ∀ b, (∀ a, i a ≠ b) → x b = y b

open Classical in
def expose (i : A → B) : Act Q A A →ₗ[ℂ] Act Q B B where
  toFun M := Matrix.of fun x y => if HiddenEq i x y then M (x ∘ i) (y ∘ i) else 0
  map_add' M N := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply]
    split <;> simp
  map_smul' z M := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split <;> simp

open Classical in
theorem expose_apply (i : A → B) (M : Act Q A A) (x y : Wire B Q) :
    expose i M x y = if HiddenEq i x y then M (x ∘ i) (y ∘ i) else 0 := rfl

theorem HiddenEq.eq {i : A → B} {x y : Wire B Q}
    (h : HiddenEq i x y) (he : x ∘ i = y ∘ i) : x = y := by
  funext b
  by_cases hb : ∃ a, i a = b
  · obtain ⟨a, rfl⟩ := hb
    exact congrFun he a
  exact h b (not_exists.mp hb)

theorem expose_id (M : Act Q A A) : expose (id : A → A) M = M := by
  ext x y
  rw [expose_apply, ite_eq_left (show HiddenEq (id : A → A) x y from
    fun b h => False.elim (h b rfl))]
  rfl

theorem expose_diagonal (i : A → B) (f : Wire A Q → ℂ) :
    expose i (Matrix.diagonal f) = Matrix.diagonal (fun x => f (x ∘ i)) := by
  ext x y
  rw [expose_apply]
  by_cases he : x = y
  · subst y
    rw [ite_eq_left (show HiddenEq i x x from fun _ _ => rfl), Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ he]
  split
  · next h => exact Matrix.diagonal_apply_ne _ (fun hxy => he (h.eq hxy))
  rfl

theorem expose_one (i : A → B) : expose i (1 : Act Q A A) = 1 := by
  have h := expose_diagonal i (fun _ : Wire A Q => (1 : ℂ))
  simpa only [Matrix.diagonal_one] using h

theorem expose_sink (i : A → B) (h : IsEmpty A) (M : Act Q A A) :
    ∃ c : ℂ, expose i M = c • 1 ∧ M = c • 1 := by
  let r : Wire A Q := fun a => (h.false a).elim
  have he : M = M r r • 1 := by
    ext x y
    rw [Subsingleton.elim x r, Subsingleton.elim y r,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  refine ⟨_, ?_, he⟩
  exact (congrArg (expose i) he).trans (by rw [map_smul, expose_one])

/-!
## Visible observables under tensor products

The hidden letters agree in each component. For an additional
unobserved component we obtain exactly the identity observable.
-/

def onLeft (B : Ports) (f : A → C) : A → side C B := fun a => Sum.inl (f a)

def onBoth (f : A → C) (g : B → D) : side A B → side C D := Sum.map f g

theorem hidden_both (f : A → C) (g : B → D) (x y : Wire (side C D) Q) :
    HiddenEq (onBoth f g) x y ↔
      HiddenEq f ((split C D Q) x).1 ((split C D Q) y).1 ∧
      HiddenEq g ((split C D Q) x).2 ((split C D Q) y).2 := by
  constructor
  · intro h
    constructor
    · intro c hc
      apply h (.inl c)
      rintro (a | b)
      · exact fun he => hc a (Sum.inl.inj he)
      exact Sum.inr_ne_inl
    intro d hd
    apply h (.inr d)
    rintro (a | b)
    · exact Sum.inl_ne_inr
    exact fun he => hd b (Sum.inr.inj he)
  rintro ⟨h, k⟩ (c | d) hs
  · exact h c (fun a ha => hs (.inl a) (congrArg Sum.inl ha))
  exact k d (fun b hb => hs (.inr b) (congrArg Sum.inr hb))

theorem hidden_left (f : A → C) (x y : Wire (side C B) Q) :
    HiddenEq (onLeft B f) x y ↔
      HiddenEq f ((split C B Q) x).1 ((split C B Q) y).1 ∧
      ((split C B Q) x).2 = ((split C B Q) y).2 := by
  constructor
  · intro h
    exact ⟨fun c hc => h (.inl c) (fun a he => hc a (Sum.inl.inj he)),
      funext fun b => h (.inr b) (fun _ => Sum.inl_ne_inr)⟩
  rintro ⟨h, k⟩ (c | b) hs
  · exact h c (fun a ha => hs a (congrArg Sum.inl ha))
  exact congrFun k b

theorem expose_both (f : A → C) (g : B → D) (M : Act Q A A) (N : Act Q B B) :
    expose (onBoth f g) (beside M N) = beside (expose f M) (expose g N) := by
  classical
  ext x y
  rw [expose_apply]
  conv_rhs =>
    rw [beside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, expose_apply, expose_apply]
  rw [hidden_both, ite_mul, mul_ite, zero_mul, mul_zero]
  split_ifs <;> first | rfl | tauto

theorem expose_left (B : Ports) (f : A → C) (M : Act Q A A) :
    expose (onLeft B f) M = beside (expose f M) 1 := by
  classical
  ext x y
  rw [expose_apply, beside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    expose_apply, Matrix.one_apply, hidden_left, ite_mul, mul_ite, zero_mul, mul_zero, mul_one]
  split_ifs <;> first | rfl | tauto

/-!
## Changing the names of visible and hidden wires

A commuting square suffices. No order on the ports and no fixed
choice of a complement is needed.
-/

section

variable {f : A → B} {g : C → D} {i : C ≃ A} {j : D ≃ B}

theorem hidden_move (h : ∀ a, j (g a) = f (i a)) (x y : Wire D Q) :
    HiddenEq g x y ↔ HiddenEq f (move Q j x) (move Q j y) := by
  constructor
  · intro he b hb
    apply he (j.symm b)
    intro c hc
    apply hb (i c)
    rw [← h, hc, Equiv.apply_symm_apply]
  intro he d hd
  have e := he (j d) (fun a ha => hd (i.symm a) (j.injective (by
    rw [h, Equiv.apply_symm_apply, ha])))
  change x (j.symm (j d)) = y (j.symm (j d)) at e
  rwa [Equiv.symm_apply_apply] at e

theorem visible_move (h : ∀ a, j (g a) = f (i a)) (x : Wire D Q) :
    move Q i (x ∘ g) = move Q j x ∘ f := by
  funext a
  change x (g (i.symm a)) = x (j.symm (f a))
  exact congrArg x (j.injective (by rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))

theorem expose_move (h : ∀ a, j (g a) = f (i a)) (M : Act Q A A) :
    expose g (rename i i M) = rename j j (expose f M) := by
  classical
  ext x y
  rw [expose_apply, rename, rename, Matrix.submatrix_apply, Matrix.submatrix_apply,
    expose_apply, hidden_move h, visible_move h, visible_move h]

theorem move_back (i : C ≃ A) (M : Act Q C C) :
    rename i i (rename i.symm i.symm M) = M := by
  ext x y
  change M (move Q i.symm (move Q i x)) (move Q i.symm (move Q i y)) = _
  have h (z : Wire C Q) : move Q i.symm (move Q i z) = z := by
    funext c
    exact congrArg z (i.symm_apply_apply c)
  rw [h, h]

end

/-!
## Pulling observations through actual channels

Composition, tensor products and port changes preserve the
Heisenberg equations. Only trace preservation is used to remove
an unobserved output.
-/

theorem pull_one (K : Device Q A B) (h : K.IsTP) : K.adjoint.map 1 = 1 := by
  simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
    Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
    KrausFamily.isTP_iff_effect_eq_one.mp h

theorem pull_comp (L : Device Q A B) (R : Device Q B C) (M : Act Q C C) :
    (R.comp L).adjoint.map M = L.adjoint.map (R.adjoint.map M) := by
  change ∑ p : R.Index × L.Index,
    (R.op p.1 * L.op p.2)ᴴ * M * ((R.op p.1 * L.op p.2)ᴴ)ᴴ =
      ∑ i, (L.op i)ᴴ * (∑ j, (R.op j)ᴴ * M * ((R.op j)ᴴ)ᴴ) * ((L.op i)ᴴ)ᴴ
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

theorem pull_reindex {U V W X : Type} [Fintype V] [Fintype X]
    (K : KrausFamily U V) (e : W ≃ U) (d : X ≃ V) (M : Matrix V V ℂ) :
    (K.reindex e d).adjoint.map (M.submatrix d d) = (K.adjoint.map M).submatrix e e := by
  ext x y
  simp only [KrausFamily.map_apply, KrausFamily.adjoint, KrausFamily.reindex,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.sum_apply, Matrix.submatrix_apply]
  rfl

theorem pull_move (K : Device Q A B) (i : C ≃ A) (o : D ≃ B) (M : Act Q B B) :
    (K.reindex (move Q i) (move Q o)).adjoint.map (rename o o M) =
      rename i i (K.adjoint.map M) :=
  pull_reindex _ _ _ _

theorem pull_tensor (L : Device Q A B) (R : Device Q C D) (M : Act Q B B) (N : Act Q D D) :
    (tensorDevice L R).adjoint.map (beside M N) =
      beside (L.adjoint.map M) (R.adjoint.map N) := by
  rw [tensorDevice, beside, pull_reindex, beside, ← KrausFamily.map_prod]
  have he : (L.prod R).adjoint = L.adjoint.prod R.adjoint := by
    simp only [KrausFamily.prod, KrausFamily.adjoint, Matrix.conjTranspose_kronecker]
    rfl
  rw [he]

end

end

end FTQCLean.AharonovBenOr.Network

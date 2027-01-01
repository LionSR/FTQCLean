/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Observables

/-!
# Tensor products of pullbacks and unused wires

Joint observations through a comparison map, tensor products of pullbacks, and the removal of wires
that do not influence the output.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

/-!
## Tracing out wires that cannot influence the result

The comparison is between *channels*. It applies to every input and
to all observables, including ones entangling separate subnetworks.
-/

section

/-- Agreement on the visible outputs, for every observable. -/
def Link (i : A → C) (o : B → D) (L : Device Q A B) (R : Device Q C D) : Prop :=
  ∀ M, R.adjoint.map (expose o M) = expose i (L.adjoint.map M)

variable {i : A → C} {o : B → D} {L : Device Q A B} {R : Device Q C D}

theorem Link.refl (L : Device Q A B) : Link id id L L := by
  intro M
  rw [expose_id, expose_id]

theorem Link.sink (h : IsEmpty B) (hl : L.IsTP) (hr : R.IsTP) : Link i o L R := by
  intro M
  obtain ⟨c, h₁, h₂⟩ := expose_sink o h M
  rw [h₁, h₂, map_smul, map_smul, pull_one R hr, pull_one L hl, map_smul, expose_one]

theorem Link.thenDo {g : E → F} {U : Device Q B E} {V : Device Q D F}
    (h : Link i o L R) (k : Link o g U V) : Link i g (U.comp L) (V.comp R) := by
  intro M
  rw [pull_comp, pull_comp, k, h]

theorem Link.attach (h : Link i o L R) (T : Device Q E F) (ht : T.IsTP) :
    Link (onLeft E i) (onLeft F o) L (tensorDevice R T) := by
  intro M
  rw [expose_left, expose_left, pull_tensor, h, pull_one T ht]

theorem Link.wires {i' : E → H} {o' : F → K}
    (h : Link i o L R) (a : E ≃ A) (b : F ≃ B) (c : H ≃ C) (d : K ≃ D)
    (ha : ∀ x, c (i' x) = i (a x)) (hb : ∀ y, d (o' y) = o (b y)) :
    Link i' o' (L.reindex (move Q a) (move Q b)) (R.reindex (move Q c) (move Q d)) := by
  intro M
  rw [← move_back b M, expose_move hb, pull_move, pull_move, expose_move ha, h]

theorem Link.reroute {i' : A → E} {o' : B → F}
    (h : Link i o L R) (a : E ≃ C) (b : F ≃ D)
    (ha : ∀ x, a (i' x) = i x) (hb : ∀ y, b (o' y) = o y) :
    Link i' o' L (R.reindex (move Q a) (move Q b)) := by
  intro M
  have he {X Y Z : Ports} {j : X → Z} {k : X → Y} {u : Y ≃ Z}
      (hu : ∀ x, u (k x) = j x) (N : Act Q X X) :
      expose k N = rename u u (expose j N) := by
    exact expose_move (f := j) (g := k) (i := Equiv.refl X) (j := u) hu N
  rw [he hb, pull_move, h, he ha]

end

/-!
## Agreement for all joint observations

Factor matrix units and use linearity. The observable can depend
jointly on both outputs, even when the devices act separately.
-/

theorem side_single (x y : Wire (side A B) Q) (z : ℂ) :
    Matrix.single x y z =
      beside (Matrix.single ((split A B Q) x).1 ((split A B Q) y).1 z)
        (Matrix.single ((split A B Q) x).2 ((split A B Q) y).2 1) := by
  ext a b
  have e (u v : Wire (side A B) Q) : u = v ↔
      (split A B Q u).1 = (split A B Q v).1 ∧ (split A B Q u).2 = (split A B Q v).2 :=
    (split A B Q).injective.eq_iff.symm.trans Prod.ext_iff
  simp only [beside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply, e]
  split_ifs <;> simp_all

theorem Link.both {i : A → C} {o : B → D} {L : Device Q A B} {R : Device Q C D}
    {f : E → H} {g : F → K} {U : Device Q E F} {V : Device Q H K}
    (h : Link i o L R) (k : Link f g U V) :
    Link (onBoth i f) (onBoth o g) (tensorDevice L U) (tensorDevice R V) := by
  intro M
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [side_single, expose_both, pull_tensor, pull_tensor, h, k, expose_both]

section

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

/-!
## Pullbacks and their tensor product

The vector space here contains general linear maps. In particular,
taking distinct left and right factors need not give a positive map.
-/

abbrev Pull (Q A B : Ports) := Act Q B B →ₗ[ℂ] Act Q A A

def sandwich (L R : Act Q B A) : Pull Q A B where
  toFun M := Lᴴ * M * R
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem sandwich_apply (L R : Act Q B A) (M : Act Q B B) :
    sandwich L R M = Lᴴ * M * R := rfl

theorem sandwich_one : sandwich (1 : Act Q A A) 1 = LinearMap.id := by
  apply LinearMap.ext
  intro M
  rw [sandwich_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rfl

theorem sandwich_comp (L R : Act Q B A) (U V : Act Q C B) :
    (sandwich L R).comp (sandwich U V) = sandwich (U * L) (V * R) := by
  apply LinearMap.ext
  intro M
  simp only [LinearMap.comp_apply, sandwich_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem pull_sum (L : Device Q A B) : L.adjoint.map = ∑ i, sandwich (L.op i) (L.op i) := by
  apply LinearMap.ext
  intro M
  change ∑ i, (L.op i)ᴴ * M * ((L.op i)ᴴ)ᴴ = _
  simp only [LinearMap.sum_apply, sandwich_apply, Matrix.conjTranspose_conjTranspose]

theorem pull_ext {L R : Pull Q A (side B D)}
    (h : ∀ (M : Act Q B B) (N : Act Q D D), L (beside M N) = R (beside M N)) : L = R := by
  apply LinearMap.ext
  intro T
  rw [Matrix.matrix_eq_sum_single T]
  simp only [map_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [side_single, h]

def pullPair (L : Pull Q A B) (R : Pull Q C D) : Pull Q (side A C) (side B D) where
  toFun M := ∑ a, ∑ b, ∑ c, ∑ d,
    M ((split B D Q).symm (a, c)) ((split B D Q).symm (b, d)) •
      beside (L (Matrix.single a b 1)) (R (Matrix.single c d 1))
  map_add' _ _ := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem pull_entries (L : Pull Q A B) (M : Act Q B B) (x y : Wire A Q) :
    L M x y = ∑ a, ∑ b, M a b * L (Matrix.single a b 1) x y := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← smul_eq_mul, ← Matrix.smul_apply, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem pullPair_apply (L : Pull Q A B) (R : Pull Q C D) (M : Act Q B B) (N : Act Q D D) :
    pullPair L R (beside M N) = beside (L M) (R N) := by
  ext x y
  simp only [pullPair, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, beside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.apply_symm_apply]
  conv_rhs => rw [pull_entries L, pull_entries R]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  ring

/-!
## Operations on tensor products of pullbacks

Product tests determine a linear map, so the results apply to
arbitrary entangled state preparations and observations.
-/

def weaving : Pull Q A B →ₗ[ℂ] Pull Q C D →ₗ[ℂ] Pull Q (side A C) (side B D) where
  toFun L :=
    { toFun := pullPair L
      map_add' := by
        intro R S
        apply pull_ext
        intro M N
        rw [LinearMap.add_apply, pullPair_apply, LinearMap.add_apply,
          pullPair_apply, pullPair_apply]
        ext
        simp [beside, mul_add]
      map_smul' := by
        intro z R
        apply pull_ext
        intro M N
        rw [RingHom.id_apply, LinearMap.smul_apply, pullPair_apply, LinearMap.smul_apply,
          pullPair_apply]
        ext
        simp [beside, mul_left_comm] }
  map_add' := by
    intro R S
    apply LinearMap.ext
    intro L
    change pullPair (R + S) L = pullPair R L + pullPair S L
    apply pull_ext
    intro M N
    rw [LinearMap.add_apply, pullPair_apply, LinearMap.add_apply, pullPair_apply, pullPair_apply]
    ext
    simp [beside, add_mul]
  map_smul' := by
    intro z R
    apply LinearMap.ext
    intro L
    change pullPair (z • R) L = z • pullPair R L
    apply pull_ext
    intro M N
    rw [LinearMap.smul_apply, pullPair_apply, LinearMap.smul_apply, pullPair_apply]
    ext
    simp [beside, mul_assoc]

theorem pullPair_sandwich (L R : Act Q B A) (U V : Act Q D C) :
    pullPair (sandwich L R) (sandwich U V) = sandwich (beside L U) (beside R V) := by
  apply pull_ext
  intro M N
  have he : (beside L U)ᴴ = beside Lᴴ Uᴴ := by
    rw [beside, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]
    rfl
  rw [pullPair_apply, sandwich_apply, sandwich_apply, sandwich_apply, he, beside_mul, beside_mul]

theorem pullPair_comp (L : Pull Q A B) (R : Pull Q C D) (U : Pull Q B E) (V : Pull Q D F) :
    pullPair (L.comp U) (R.comp V) = (pullPair L R).comp (pullPair U V) := by
  apply pull_ext
  intro M N
  rw [pullPair_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    pullPair_apply, pullPair_apply]

theorem pullPair_pull (L : Device Q A B) (R : Device Q C D) :
    pullPair L.adjoint.map R.adjoint.map = (tensorDevice L R).adjoint.map := by
  apply pull_ext
  intro M N
  rw [pullPair_apply, pull_tensor]

/-!
## Pulling a terminal event through the recursive comparison

The tested observable refers to the classical outcomes of an
actual basis measurement, with one local decoder per block.
-/

section

open SupportedChannel

variable [DecidableEq O]

theorem pull_test {X Y : Type} [Finite X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {R : X → Y → Prop} (K : SupportedChannel R) (f : X → O) (g : Y → O)
    (h : ∀ x y, R x y → g y = f x) (o : O) :
    K.channel.adjoint.map (Matrix.fiberProj g o) = Matrix.fiberProj f o := by
  let : Fintype X := Fintype.ofFinite X
  change ∑ i, (K.channel.op i)ᴴ * Matrix.fiberProj g o * ((K.channel.op i)ᴴ)ᴴ = _
  have he := KrausFamily.isTP_iff_effect_eq_one.mp K.tp
  calc
    _ = K.channel.effect * Matrix.fiberProj f o := by
      rw [KrausFamily.effect, Matrix.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, K.intertwines f g h,
        Matrix.mul_assoc]
    _ = _ := by rw [he, Matrix.one_mul]

theorem Coding.outcome_test (c : Coding Q S) (r : ℕ) (A : Ports)
    (f : Wire A Q → O) (o : O) :
    (c.unpack r A).adjoint.map (Matrix.fiberProj f o) = Matrix.fiberProj (f ∘ c.outcome r A) o :=
  pull_test (c.measurement r A) _ _ (fun _ _ h => congrArg f h.symm) o

theorem trace_dual (K : Device Q A B) (f : Wire B Q → O) (o : O) :
    mass f (K.map 1) o = (K.adjoint.map (Matrix.fiberProj f o)).trace := by
  rw [← trace_fiberProj_mul, Matrix.trace_mul_comm, K.trace_map_mul, Matrix.one_mul]

theorem closed_trace (c : Coding Q S) (r : ℕ)
    (M : Act Q (region S r start) (region S r start)) :
    ((c.load r start).adjoint.map M).trace = M.trace := by
  have he := (c.load r start).trace_map_mul 1 M
  rwa [closed_input, Matrix.one_mul, Matrix.one_mul, eq_comm] at he

end

end

/-!
## Structural removal of unused wires

A comparison circuit may carry extra wires until its final readout.
It must implement the same visible vertices. Only a vertex with
no outgoing wires can be replaced without inspecting its gate.
-/

section

inductive Extension {Q : Ports} {G : Alphabet Q} {J : Type} :
    {A B C D : Ports} → (A → C) → (B → D) → Net G J A B → Net G J C D → Prop
  | same {A B : Ports} (u : Net G J A B) : Extension id id u u
  | sink {A B C D : Ports} {i : A → C} {o : B → D}
      {u : Net G J A B} {v : Net G J C D} (h : IsEmpty B) : Extension i o u v
  | thenDo {A B C D E F : Ports} {i : A → C} {o : B → D} {g : E → F}
      {u : Net G J A B} {v : Net G J C D} {w : Net G J B E} {z : Net G J D F}
      (h : Extension i o u v) (k : Extension o g w z) :
      Extension i g (.thenDo u w) (.thenDo v z)
  | both {A B C D E F H K : Ports} {i : A → C} {o : B → D} {f : E → H} {g : F → K}
      {u : Net G J A B} {v : Net G J C D} {w : Net G J E F} {z : Net G J H K}
      (h : Extension i o u v) (k : Extension f g w z) :
      Extension (onBoth i f) (onBoth o g) (.both u w) (.both v z)
  | attach {A B C D E F : Ports} {i : A → C} {o : B → D}
      {u : Net G J A B} {v : Net G J C D} (h : Extension i o u v) (w : Net G J E F) :
      Extension (onLeft E i) (onLeft F o) u (.both v w)
  | wires {A B C D E F H K : Ports} {i : A → C} {o : B → D}
      {i' : E → H} {o' : F → K} {u : Net G J A B} {v : Net G J C D}
      (h : Extension i o u v) (a : E ≃ A) (b : F ≃ B) (c : H ≃ C) (d : K ≃ D)
      (ha : ∀ x, c (i' x) = i (a x)) (hb : ∀ y, d (o' y) = o (b y)) :
      Extension i' o' (.wires u a b) (.wires v c d)
  | reroute {A B C D E F : Ports} {i : A → C} {o : B → D}
      {i' : A → E} {o' : B → F} {u : Net G J A B} {v : Net G J C D}
      (h : Extension i o u v) (a : E ≃ C) (b : F ≃ D)
      (ha : ∀ x, a (i' x) = i x) (hb : ∀ y, b (o' y) = o y) :
      Extension i' o' u (.wires v a b)

variable {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}

theorem Extension.run (h : Extension i o u v) (a : J → Bool) (d : Hardware G J) :
    Link i o (u.run a d) (v.run a d) := by
  induction h with
  | same => exact Link.refl _
  | sink h => exact Link.sink h (Net.run_tp _ _ _) (Net.run_tp _ _ _)
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f => exact e.both f
  | attach _ w e => exact e.attach _ (w.run_tp a d)
  | wires _ j k l m x y e => exact e.wires j k l m x y
  | reroute _ j k x y e => exact e.reroute j k x y

end

/-!
## Preservation by recursive substitution

Every retained coordinate projects to an entire child block. The
comparison is made at the same labels, for the same replacements.
-/

section

def gridLift (S : Ports) (i : A → B) : grid A S → grid B S :=
  fun x => (i x.1, x.2)

def regionMap (S : Ports) : (r : ℕ) → {A B : Ports} → (A → B) → region S r A → region S r B
  | 0, _, _, i => i
  | r + 1, _, _, i => regionMap S r (gridLift S i)

theorem regionMap_id (S A : Ports) (r : ℕ) : regionMap S r (id : A → A) = id := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => exact ih (grid A S)

theorem Coding.outcome_regionMap (c : Coding Q S) (r : ℕ) (i : A → B)
    (x : Wire (region S r B) Q) :
    c.outcome r A (x ∘ regionMap S r i) = c.outcome r B x ∘ i := by
  induction r generalizing A B with
  | zero => rfl
  | succ r ih =>
    exact congrArg (c.classicalRead A) (ih (gridLift S i) x)

variable {m : ℕ} {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}

theorem Extension.grow (h : Extension i o u v) (P : Book G S m) :
    Extension (gridLift S i) (gridLift S o) (P.grow u) (P.grow v) := by
  induction h with
  | same => exact Extension.same _
  | sink h => exact Extension.sink ⟨fun x => h.false x.1⟩
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f =>
    rw [Book.grow, Book.grow]
    refine (e.both f).wires _ _ _ _ ?_ ?_ <;> rintro ⟨x | y, z⟩ <;> rfl
  | attach _ w e =>
    rw [Book.grow]
    exact (e.attach (P.grow w)).reroute _ _ (fun _ => rfl) (fun _ => rfl)
  | wires _ j k l n x y e =>
    rw [Book.grow, Book.grow]
    exact e.wires _ _ _ _ (fun a => Prod.ext (x a.1) rfl) (fun b => Prod.ext (y b.1) rfl)
  | reroute _ j k x y e =>
    rw [Book.grow]
    exact e.reroute _ _ (fun a => Prod.ext (x a.1) rfl) (fun b => Prod.ext (y b.1) rfl)

theorem Extension.compile (h : Extension i o u v) (P : Book G S m) (r : ℕ) :
    Extension (regionMap S r i) (regionMap S r o) (P.compile r u) (P.compile r v) := by
  induction r generalizing J A B C D with
  | zero => exact h
  | succ r ih => exact ih (h.grow P)

end

/-!
## Measured output on the visible wires

The comparison is an equality of actual Born laws at each physical
record. No part of the comparison circuit is present in that law.
-/

section

variable [DecidableEq O]

def project (i : A → B) (f : Wire A Q → O) (x : Wire B Q) : O := f (x ∘ i)

theorem Link.born {o : B → D} {L : Device Q A B} {R : Device Q A D} (h : Link id o L R)
    (f : Wire B Q → O) (ρ : Act Q A A) :
    SupportedChannel.born (project o f) (R.map ρ) = SupportedChannel.born f (L.map ρ) := by
  funext t
  have he : Matrix.fiberProj (project o f) t = expose o (Matrix.fiberProj f t) := by
    rw [Matrix.fiberProj, Matrix.fiberProj, expose_diagonal]
    rfl
  rw [SupportedChannel.born, SupportedChannel.born, ← SupportedChannel.trace_fiberProj_mul,
    ← SupportedChannel.trace_fiberProj_mul, Matrix.trace_mul_comm _ (R.map ρ),
    Matrix.trace_mul_comm _ (L.map ρ), R.trace_map_mul, L.trace_map_mul, he, h, expose_id]

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
  {o : B → D} {u : Net G J start B} {v : Net G J start D}

theorem Extension.expected (h : Extension id o u v) (f : Wire B Q → O) :
    v.expected (project o f) = u.expected f :=
  (h.run (fun _ => false) (G.intact J)).born f 1

theorem Extension.output (h : Extension id o u v) (P : Book G S m) (c : Coding Q S)
    (r : ℕ) (f : Wire B Q → O) (a : J → Labels m r) (d : Hardware G (sites m r J)) :
    P.output c r v (project o f) a d = P.output c r u f a d := by
  have he := (h.compile P r).run (flatten m r a) d
  rw [regionMap_id] at he
  have hf : project o f ∘ c.outcome r D = project (regionMap S r o) (f ∘ c.outcome r B) := by
    funext x
    change _ = f (c.outcome r B (x ∘ regionMap S r o))
    rw [c.outcome_regionMap]
    rfl
  rw [Book.output, Book.output, hf]
  exact he.born _ 1

theorem Book.LocalRule.output_of_extension (h : P.LocalRule c.cut k)
    (e : Extension id o u v) (hp : v.Simple) (f : Wire B Q → O) (a : J → Labels m r)
    (d : Hardware G (sites m r J)) (ha : ∀ j, Labels.Sparse k (a j)) :
    P.output c r u f a d = u.expected f := by
  rw [← e.output, h.output_eq v hp (project o f) a d ha, e.expected]

end

end

end FTQCLean.AharonovBenOr.Network

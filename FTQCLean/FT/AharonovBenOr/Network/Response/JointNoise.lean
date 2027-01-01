/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.RetainedOutput
import FTQCLean.FT.AharonovBenOr.Network.Induction.ProcedureTests

/-!
# Joint noise after each time step

One joint channel on the faulty ports of each tick, its operator expansion, and the stochastic
threshold under this noise.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

/-!
## Compression of both operator histories

The physical labels are shared by the two sides of a superoperator
term. Each side can have its own Kraus indices and amplitudes.
-/

section

variable {U : Space Q B A} {V : Space Q D C} {T : Pull Q A B}

theorem cross_enclose (L : Device Q C A) (R : Device Q B D)
    (h : ∀ M ∈ U, ∀ i j, R.op i * M * L.op j ∈ V) (ht : T ∈ cross U) :
    L.adjoint.map.comp (T.comp R.adjoint.map) ∈ cross V := by
  change cascade.flip (T.comp R.adjoint.map) L.adjoint.map ∈ _
  rw [pull_sum L, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  change (cascade (sandwich (L.op j) (L.op j))) (cascade T R.adjoint.map) ∈ _
  rw [pull_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  let F := (cascade (sandwich (L.op j) (L.op j))).comp
    (cascade.flip (sandwich (R.op i) (R.op i)))
  have he : cross U ≤ (cross V).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    change (sandwich (L.op j) (L.op j)).comp
      ((sandwich M N).comp (sandwich (R.op i) (R.op i))) ∈ cross V
    rw [sandwich_comp, sandwich_comp]
    exact cross_mem (h M hm i j) (h N hn i j)
  exact he ht

theorem cross_line (h : Thin U) :
    ∃ L : Pull Q A B, cross U ≤ Submodule.span ℂ {L} := by
  obtain ⟨M, hm⟩ := h
  refine ⟨sandwich M M, Submodule.span_le.mpr ?_⟩
  rintro _ ⟨L, hl, R, hr, rfl⟩
  obtain ⟨a, rfl⟩ := hm L hl
  obtain ⟨b, rfl⟩ := hm R hr
  refine Submodule.mem_span_singleton.mpr ⟨star a * b, ?_⟩
  apply LinearMap.ext
  intro X
  rw [LinearMap.smul_apply, sandwich_apply, sandwich_apply, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem cross_pure (K : Device Q A B) (hp : K.IsTP) (hq : Q)
    (hk : ∀ i, K.op i ∈ U) (h : Thin U) (ht : T ∈ cross U) :
    ∃ z : ℂ, T = z • K.adjoint.map := by
  obtain ⟨L, hL⟩ := cross_line h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hL (cross_pull K hk))
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hL ht)
  have hne : a ≠ 0 := by
    intro e
    rw [e, zero_smul] at ha
    have he := pull_one K hp
    rw [← ha, LinearMap.zero_apply] at he
    let x : Wire A Q := fun _ => hq
    have hh := congrArg (fun N : Act Q A A => N x x) he
    exact (zero_ne_one : (0 : ℂ) ≠ 1) (by
      simpa only [Matrix.zero_apply, Matrix.one_apply_eq] using hh)
  exact ⟨b / a, by rw [← ha, smul_smul, div_mul_cancel₀ _ hne, hb]⟩

end

/-!
## Sparse linear terms and exact total mass

Every sparse response is a complex multiple of the ideal pullback
on the comparison subspace. The scalar is the tested total mass.
For a channel it is one. For a term annihilating identity it is zero.
-/

section

variable {a : J → Labels m r} {u : Net G J A B}
  {T : Pull Q (region S r A) (region S r B)}

theorem Book.LocalRule.cross_sparse (h : P.LocalRule c.cut k) (ha : ∀ j, Labels.Sparse k (a j))
    (ht : T ∈ (P.compile r u).response (flatten m r a)) :
    (c.load r A).adjoint.map.comp (T.comp (c.unpack r B).adjoint.map) ∈
      cross (u.path (fun _ => false)) := by
  refine cross_enclose _ _ ?_ ((Net.response_le _ _) ht)
  intro M hm i j
  have he : (fun x => Labels.bad k (a x)) = (fun _ => false) := funext ha
  exact he ▸ h.recursive r u a M hm i j

theorem Book.LocalRule.pure_response (h : P.LocalRule c.cut k) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) (ht : T ∈ (P.compile r u).response (flatten m r a)) :
    ∃ z : ℂ, (c.load r A).adjoint.map.comp (T.comp (c.unpack r B).adjoint.map) =
      z • u.ideal.adjoint.map :=
  cross_pure u.ideal u.ideal_tp c.letter u.ideal_mem (u.simple_thin hu) (h.cross_sparse ha ht)

variable {v : Net G J start B} {L : Pull Q (region S r start) (region S r B)}

theorem closed_identity (Q : Ports) : (1 : Act Q start start).trace = 1 := by
  let : Unique (Wire start Q) :=
    ⟨⟨fun i => Empty.elim i⟩, fun _ => funext fun i => Empty.elim i⟩
  rw [Matrix.trace_one, Fintype.card_unique, Nat.cast_one]

theorem Book.LocalRule.pure_mass (h : P.LocalRule c.cut k) (hv : v.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) (hl : L ∈ (P.compile r v).response (flatten m r a))
    (M : Act Q B B) :
    (L ((c.unpack r B).adjoint.map M)).trace =
      (L 1).trace * (v.ideal.adjoint.map M).trace := by
  obtain ⟨z, hz⟩ := h.pure_response hv ha hl
  have he (N : Act Q B B) :
      (L ((c.unpack r B).adjoint.map N)).trace = z * (v.ideal.adjoint.map N).trace := by
    have hs := LinearMap.congr_fun hz N
    rw [← closed_trace c r, ← smul_eq_mul, ← Matrix.trace_smul]
    exact congrArg Matrix.trace hs
  have hh := he 1
  rw [pull_one _ (c.unpack_tp r B), pull_one _ v.ideal_tp, closed_identity, mul_one] at hh
  rw [hh, he]

open SupportedChannel

theorem Book.LocalRule.pure_test [DecidableEq O] (h : P.LocalRule c.cut k) (hv : v.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) (hl : L ∈ (P.compile r v).response (flatten m r a))
    (f : Wire B Q → O) (o : O) :
    (L (Matrix.fiberProj (f ∘ c.outcome r B) o)).trace = (L 1).trace * mass f (v.ideal.map 1) o :=
      by
  rw [← c.outcome_test, h.pure_mass hv ha hl, trace_dual]

end

/-!
## Sparse responses with source discards

A complex term has the ideal event mass times its own total mass.
In particular, no separate normalization of locations or expansion
terms is needed under a joint quantum fault.
-/

section

open SupportedChannel

variable {R : Companion G} {u : Net G J start B} {v : Net G J start D}
  {o : B → D} [DecidableEq O] {a : J → Labels m r}
  {L : Pull Q (region S r start) (region S r B)}

theorem Extension.mass (e : Extension id o u v) (f : Wire B Q → O) (x : O) :
    SupportedChannel.mass (project o f) (v.ideal.map 1) x =
      SupportedChannel.mass f (u.ideal.map 1) x := by
  have he : Matrix.fiberProj (project o f) x = expose o (Matrix.fiberProj f x) := by
    rw [Matrix.fiberProj, Matrix.fiberProj, expose_diagonal]
    rfl
  have ht : Link id o u.ideal v.ideal := e.run _ _
  rw [trace_dual, trace_dual, he, ht, expose_id]

theorem Coding.project_test (c : Coding Q S) (r : ℕ) (o : B → D)
    (f : Wire B Q → O) (x : O) :
    Matrix.fiberProj (project o f ∘ c.outcome r D) x =
      expose (regionMap S r o) (Matrix.fiberProj (f ∘ c.outcome r B) x) := by
  have hf : project o f ∘ c.outcome r D = project (regionMap S r o) (f ∘ c.outcome r B) := by
    funext y
    change _ = f (c.outcome r B (y ∘ regionMap S r o))
    rw [c.outcome_regionMap]
    rfl
  rw [hf, Matrix.fiberProj, Matrix.fiberProj, expose_diagonal]
  rfl

theorem Book.LocalRule.response_test (h : P.LocalRule c.cut k) (hp : P.Aligned R)
    (hu : Completed R u) (ha : ∀ j, Labels.Sparse k (a j))
    (hl : L ∈ (P.compile r u).response (flatten m r a)) (f : Wire B Q → O) (x : O) :
    (L (Matrix.fiberProj (f ∘ c.outcome r B) x)).trace = (L 1).trace * mass f (u.ideal.map 1) x :=
      by
  obtain ⟨_, o, v, hv, e⟩ := hu
  obtain ⟨N, hn, he⟩ := e.project hp a hl
  have hk := he 1
  rw [expose_one] at hk
  have hs := h.pure_test hv ha hn (project o f) x
  rwa [c.project_test, he, hk, e.extension.mass] at hs

theorem region_identity (S Q : Ports) (r : ℕ) :
    (1 : Act Q (region S r start) (region S r start)).trace = 1 := by
  have he := region_empty S start r ⟨fun x => Empty.elim x⟩
  let : Unique (Wire (region S r start) Q) :=
    ⟨⟨fun i => (he.false i).elim⟩, fun _ => funext fun i => (he.false i).elim⟩
  rw [Matrix.trace_one, Fintype.card_unique, Nat.cast_one]

theorem Book.LocalRule.joint_output (h : P.LocalRule c.cut k) (hp : P.Aligned R)
    (hu : Completed R u) (ha : ∀ j, Labels.Sparse k (a j))
    {K : Device Q (region S r start) (region S r B)} (ht : K.IsTP)
    (hl : K.adjoint.map ∈ (P.compile r u).response (flatten m r a)) (f : Wire B Q → O) :
    born (f ∘ c.outcome r B) (K.map 1) = u.expected f := by
  funext x
  rw [born, Net.expected, born, trace_dual, h.response_test hp hu ha hl, pull_one _ ht,
    region_identity, one_mul]

end

section

variable (s : B → Bool)

/-!
## One joint channel on a specified set of ports

The active ports carry one arbitrary Kraus family. Only the
complementary wires are tensored with an identity. The construction
covers the empty and full masks.
-/

def active : Ports := Ports.of {b : B // s b = true}

def inactive : Ports := Ports.of {b : B // ¬s b = true}

def parts (Q : Ports) : Wire B Q ≃ Wire (active s) Q × Wire (inactive s) Q where
  toFun x := (fun i => x i.val, fun i => x i.val)
  invFun y i := if h : s i = true then y.1 ⟨i, h⟩ else y.2 ⟨i, h⟩
  left_inv x := by
    funext i
    dsimp only
    split <;> rfl
  right_inv y := by
    apply Prod.ext
    · funext i
      exact dite_eq_left i.property
    funext i
    exact dite_eq_right i.property

def jointLift (K : Device Q (active s) (active s)) : Device Q B B :=
  (K.prod (KrausFamily.single (1 : Act Q (inactive s) (inactive s)))).reindex
    (parts s Q) (parts s Q)

theorem jointLift_tp (K : Device Q (active s) (active s)) (h : K.IsTP) :
    (jointLift s K).IsTP :=
  (h.prod (Coding.identity_tp Q _)).reindex _ _

def liftActive : Act Q (active s) (active s) →ₗ[ℂ] Act Q B B where
  toFun M := (M ⊗ₖ (1 : Act Q (inactive s) (inactive s))).submatrix (parts s Q) (parts s Q)
  map_add' _ _ := by rw [Matrix.add_kronecker]; rfl
  map_smul' _ _ := by rw [Matrix.smul_kronecker, RingHom.id_apply]; rfl

theorem joint_op (K : Device Q (active s) (active s)) (i : (jointLift s K).Index) :
    (jointLift s K).op i = liftActive s (K.op i.1) := rfl

def maskedEntry (x y : Wire (active s) Q) (b : B) : Mat Q Q :=
  if h : s b = true then Matrix.single (x ⟨b, h⟩) (y ⟨b, h⟩) 1 else 1

theorem masked_idle (x y : Wire (active s) Q) (b : B) (hb : s b = false) :
    maskedEntry s x y b = 1 :=
  dite_eq_right (Bool.eq_false_iff.mp hb)

/-!
## The operator expansion of a joint fault

Each matrix unit on all selected wires factors into a bank. The
unselected wires contribute identities, including off the diagonal
of the joint operator.
-/

theorem bank_restrict (L : B → Mat Q Q) (x y : Wire B Q) :
    bank L x y =
      bank (fun i : active s => L i.val) (parts s Q x).1 (parts s Q y).1 *
      bank (fun i : inactive s => L i.val) (parts s Q x).2 (parts s Q y).2 :=
  (Fintype.prod_subtype_mul_prod_subtype (fun i => s i = true) (fun i => L i (x i) (y i))).symm

theorem lift_single (x y : Wire (active s) Q) :
    liftActive s (Matrix.single x y 1) = bank (maskedEntry s x y) := by
  have ha : (fun i : active s => maskedEntry s x y i.val) =
      fun i => Matrix.single (x i) (y i) 1 :=
    funext fun i => dite_eq_left i.property
  have hb : (fun i : inactive s => maskedEntry s x y i.val) = fun _ => 1 :=
    funext fun i => dite_eq_right i.property
  ext a b
  rw [bank_restrict s, ha, hb, bank_single, bank_one]
  rfl

def onMask (s : B → Bool) (Q : Ports) : Space Q B B :=
  Submodule.span ℂ {M | ∃ L : B → Mat Q Q, (∀ i, s i = false → L i = 1) ∧ M = bank L}

theorem lift_mem (M : Act Q (active s) (active s)) : liftActive s M ∈ onMask s Q := by
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => ?_
  have he : Matrix.single x y (M x y) = M x y • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, lift_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, masked_idle s x y, rfl⟩)

theorem joint_cross (K : Device Q (active s) (active s)) :
    (jointLift s K).adjoint.map ∈ cross (onMask s Q) := by
  refine cross_pull _ fun i => ?_
  rw [joint_op]
  exact lift_mem s _

end

/-!
## Joint post-gate noise belongs to the physical response

The left and right factors in an operator term expand independently.
Their cross terms are essential when one Kraus operator coherently
couples two or more faulty locations.
-/

section

variable {V : PullSpace Q A B} {U : Set (Act Q B B)} {L : Pull Q A B}

theorem sandwich_left (N : Act Q B B) {M : Act Q B B}
    (h : ∀ X ∈ U, L.comp (sandwich X N) ∈ V) (hm : M ∈ Submodule.span ℂ U) :
    L.comp (sandwich M N) ∈ V := by
  refine Submodule.span_induction (p := fun X _ => L.comp (sandwich X N) ∈ V)
    h ?_ ?_ ?_ hm
  · have he : sandwich (0 : Act Q B B) N = 0 := by
      apply LinearMap.ext
      intro X
      simp [sandwich_apply]
    rw [he, LinearMap.comp_zero]
    exact V.zero_mem
  · intro X Y _ _ hx hy
    have he : sandwich (X + Y) N = sandwich X N + sandwich Y N := by
      apply LinearMap.ext
      intro Z
      simp [sandwich_apply, Matrix.add_mul]
    rw [he, LinearMap.comp_add]
    exact V.add_mem hx hy
  intro z X _ hx
  have he : sandwich (z • X) N = star z • sandwich X N := by
    apply LinearMap.ext
    intro Z
    rw [sandwich_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
      LinearMap.smul_apply, sandwich_apply]
  rw [he, LinearMap.comp_smul]
  exact V.smul_mem _ hx

theorem sandwich_right (M : Act Q B B) {N : Act Q B B}
    (h : ∀ Y ∈ U, L.comp (sandwich M Y) ∈ V) (hn : N ∈ Submodule.span ℂ U) :
    L.comp (sandwich M N) ∈ V := by
  let F : Act Q B B →ₗ[ℂ] Pull Q B B :=
    { toFun := sandwich M
      map_add' := by
        intro X Y
        apply LinearMap.ext
        intro Z
        rw [sandwich_apply, LinearMap.add_apply, sandwich_apply, sandwich_apply, Matrix.mul_add]
      map_smul' := by
        intro z X
        apply LinearMap.ext
        intro Z
        rw [sandwich_apply, RingHom.id_apply, LinearMap.smul_apply, sandwich_apply,
          Matrix.mul_smul] }
  have he : Submodule.span ℂ U ≤ V.comap ((cascade L).comp F) :=
    Submodule.span_le.mpr fun Y hy => h Y hy
  exact he hn

theorem Net.post_mask (h : J → Bool) (u : Net G J A B) (ht : u.ticks = 1) {R : Pull Q B B}
    (hr : R ∈ cross (onMask (u.struck h) Q)) :
    u.ideal.adjoint.map.comp R ∈ u.response h := by
  have he : cross (onMask (u.struck h) Q) ≤ (u.response h).comap (cascade u.ideal.adjoint.map) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    change u.ideal.adjoint.map.comp (sandwich M N) ∈ u.response h
    refine sandwich_left N ?_ hm
    rintro _ ⟨X, hx, rfl⟩
    refine sandwich_right (bank X) ?_ hn
    rintro _ ⟨Y, hy, rfl⟩
    exact u.post_product h ht X Y hx hy
  exact he hr

theorem Net.post_joint (h : J → Bool) (u : Net G J A B) (ht : u.ticks = 1)
    (K : Device Q (active (u.struck h)) (active (u.struck h))) :
    u.ideal.adjoint.map.comp (jointLift (u.struck h) K).adjoint.map ∈ u.response h :=
  u.post_mask h ht (joint_cross _ K)

end

/-!
## Adversarial joint noise after each physical time step

One trace-preserving channel is chosen on all faulty outputs
of each slice. The collection of choices may vary with the
entire path. There is no factorization into independent locations.
-/

abbrev SliceFault (Q : Ports) (s : B → Bool) :=
  {K : Device Q (active s) (active s) // K.IsTP}

namespace Rows

def Noise (h : J → Bool) : {A B : Ports} → Rows G J A B → Type 1
  | _, _, .last s _ => SliceFault Q (s.struck h)
  | _, _, .cons s _ t => SliceFault Q (s.struck h) × Noise h t

def operate (h : J → Bool) : {A B : Ports} → (t : Rows G J A B) → t.Noise h → Device Q A B
  | _, _, .last s _, d => (jointLift (s.struck h) d.val).comp s.ideal
  | _, _, .cons s _ t, d =>
    (operate h t d.2).comp ((jointLift (s.struck h) d.1.val).comp s.ideal)

theorem operate_tp (h : J → Bool) (t : Rows G J A B) (d : t.Noise h) :
    (t.operate h d).IsTP := by
  induction t with
  | last s _ => exact (jointLift_tp _ _ d.property).comp s.ideal_tp
  | cons s _ t ih =>
    exact (ih d.2).comp ((jointLift_tp _ _ d.1.property).comp s.ideal_tp)

theorem operate_mem (h : J → Bool) (t : Rows G J A B) (d : t.Noise h) :
    (t.operate h d).adjoint.map ∈ t.net.response h := by
  have he {A B C : Ports} (R : Device Q B C) (L : Device Q A B) :
      (R.comp L).adjoint.map = L.adjoint.map.comp R.adjoint.map := LinearMap.ext (pull_comp _ _)
  induction t with
  | last s ht =>
    rw [operate, he]
    exact s.post_joint h ht d.val
  | cons s ht t ih =>
    rw [operate, he, he]
    exact Net.response_seq (s.post_joint h ht d.1.val) (ih d.2)

/-!
Two consecutive runs. The noise of the whole is the noise of the first run followed by the noise of
the second.
-/

def append : {A B : Ports} → Rows G J A B → Rows G J B C → Rows G J A C
  | _, _, .last s ht, v => .cons s ht v
  | _, _, .cons s ht t, v => .cons s ht (append t v)

theorem append_spec (t : Rows G J A B) (v : Rows G J B C) :
    Reorders (t.net.thenDo v.net) (t.append v).net := by
  induction t with
  | last => exact .refl _
  | cons s _ t ih => exact (Reorders.assoc s t.net v.net).trans ((Reorders.refl s).seq (ih v))

theorem append_cut (t : Rows G J A B) (v : Rows G J B C)
    (h : J → Bool) (d : (t.append v).Noise h) :
    ∃ (a : t.Noise h) (b : v.Noise h), ∀ M,
      ((t.append v).operate h d).map M =
        (v.operate h b).map ((t.operate h a).map M) := by
  induction t with
  | last s ht =>
    exact ⟨d.1, d.2, KrausFamily.map_comp _ _⟩
  | cons s ht t ih =>
    obtain ⟨a, b, he⟩ := ih v d.2
    refine ⟨(d.1, a), b, ?_⟩
    intro M
    simp only [append, operate, KrausFamily.map_comp, he]

end Rows

namespace Net

def adversarial (u : Net G J A B) (ht : u.Timed) (h : J → Bool)
    (d : (u.timeline ht).Noise h) : Device Q A B :=
  (u.timeline ht).operate h d

theorem adversarial_tp (u : Net G J A B) (ht : u.Timed) (h : J → Bool)
    (d : (u.timeline ht).Noise h) : (u.adversarial ht h d).IsTP :=
  (u.timeline ht).operate_tp h d

theorem adversarial_mem (u : Net G J A B) (ht : u.Timed) (h : J → Bool)
    (d : (u.timeline ht).Noise h) : (u.adversarial ht h d).adjoint.map ∈ u.response h :=
  (u.timeline_spec ht).response h ((u.timeline ht).operate_mem h d)

end Net

/-!
## Two struck wires need not have a product response

A wire swap is a legal joint operation. Its first output can
distinguish states differing only on the second input. A tensor
product of local channels cannot do this.
-/

def crossedPair (Q : Ports) : Device Q (side one one) (side one one) :=
  (KrausFamily.single (1 : Act Q (side one one) (side one one))).reindex
    (move Q (Equiv.sumComm Unit Unit)) (move Q (Equiv.refl (side one one)))

theorem crossed_tp (Q : Ports) : (crossedPair Q).IsTP :=
  (Coding.identity_tp Q (side one one)).reindex _ _

theorem crossed_pull (M : Act Q (side one one) (side one one)) :
    (crossedPair Q).adjoint.map M =
      rename (Equiv.sumComm Unit Unit) (Equiv.sumComm Unit Unit) M := by
  have he : (KrausFamily.single (1 : Act Q (side one one) (side one one))).adjoint.map M = M := by
    rw [pull_sum]
    change (∑ _i : Unit, sandwich (1 : Act Q (side one one) (side one one)) 1) M = M
    rw [Fintype.sum_unique, sandwich_one, LinearMap.id_apply]
  have hh := pull_move (C := side one one)
    (KrausFamily.single (1 : Act Q (side one one) (side one one)))
    (Equiv.sumComm Unit Unit) (Equiv.refl (side one one)) M
  rw [he] at hh
  exact hh

theorem crossed_not_product (x y : Q) (hxy : x ≠ y)
    (L R : Device Q one one) (hr : R.IsTP) :
    (crossedPair Q).adjoint.map ≠ (tensorDevice L R).adjoint.map := by
  intro h
  let a : Wire one Q := fun _ => x
  let b : Wire one Q := fun _ => y
  let X : Act Q one one := Matrix.single a a 1
  have he := LinearMap.congr_fun h (beside X 1)
  rw [crossed_pull, pull_tensor, pull_one _ hr] at he
  have hc (c : Wire one Q) : X c c = L.adjoint.map X a a := by
    let w := (split one one Q).symm (a, c)
    have hh := congrArg (fun T : Act Q (side one one) (side one one) => T w w) he
    change X c c * (1 : Act Q one one) a a =
      L.adjoint.map X a a * (1 : Act Q one one) c c at hh
    rwa [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, mul_one] at hh
  have hab : a ≠ b := fun h => hxy (congrFun h ())
  have hk := (hc a).trans (hc b).symm
  simp [X, hab] at hk

def allActive (B : Ports) : active (fun _ : B => true) ≃ B where
  toFun i := i.val
  invFun b := ⟨b, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem joint_full (K : Device Q B B) :
    ∃ L : Device Q (active (fun _ : B => true)) (active (fun _ : B => true)),
      (K.IsTP → L.IsTP) ∧ (jointLift (fun _ : B => true) L).adjoint.map = K.adjoint.map := by
  let e := move Q (allActive B)
  let L := K.reindex e e
  refine ⟨L, fun h => h.reindex _ _, ?_⟩
  have he (i : K.Index) : liftActive (fun _ : B => true) (L.op i) = K.op i := by
    ext x y
    let : Subsingleton (Wire (inactive (fun _ : B => true)) Q) :=
      ⟨fun _ _ => funext fun j => (j.property rfl).elim⟩
    change (L.op i) (parts (fun _ : B => true) Q x).1 (parts (fun _ : B => true) Q y).1 *
      (1 : Act Q (inactive (fun _ : B => true)) (inactive (fun _ : B => true)))
        (parts (fun _ : B => true) Q x).2
        (parts (fun _ : B => true) Q y).2 = _
    rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _), mul_one]
    rfl
  rw [pull_sum, pull_sum]
  change (∑ i : K.Index × Unit, sandwich (liftActive (fun _ : B => true) (L.op i.1))
    (liftActive (fun _ : B => true) (L.op i.1))) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, he]

end

/-!
## The stochastic threshold with physical marginal tests

This two-pass variant of §7 uses one permitted faulty location
per rectangle and a direct classical block label. The threshold is
fixed before the source, target error and physical noise are chosen.
All occurrences, including preparations and delays, are in the same
finite fault law.
-/

section

variable {A B C D E F Q X Y Z : Ports}

open PhysicalClock

variable {G : Alphabet Q} {S : Ports} {m ℓ k w p r : ℕ}
    {P : Book G S m} {c : Coding Q S}

/-- The hypotheses are tests on single-level circuits. The same
alphabet occurs on both sides of every substitution. -/
structure TwoPassCode (P : Book G S m) (z : Probes c ℓ) (w p : ℕ) : Prop where
  slots : 1 ≤ m
  time : 1 ≤ w
  space : 1 ≤ p
  schedule : P.Schedule w p
  physical : ∀ g, PhysicalProcedure z (G.gate g) (P.recipe g)

variable {z : Probes c ℓ}

theorem TwoPassCode.procedures (h : TwoPassCode P z w p) : Procedures P c :=
  fun g => (h.physical g).procedure (h.schedule.once g)

theorem TwoPassCode.reduction (h : TwoPassCode P z w p) : P.LocalRule c.full.cut 1 :=
  h.procedures.local_rule h.schedule

theorem Coding.full_outcome (c : Coding Q S) (r : ℕ) (B : Ports) :
    c.full.outcome r B = c.outcome r B := by
  induction r generalizing B with
  | zero => rfl
  | succ r ih =>
    rw [Coding.outcome, Coding.outcome, ih]
    rfl

variable {J O : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

/-- Direct statement about the distribution from the compiled circuit.
No noise rate, event estimate or correctness statement is required of
the simulation above level zero. -/
def Book.Accurate (P : Book G S m) (c : Coding Q S) (r : ℕ) (u : Net G J start B)
    (f : Wire B Q → O) (η ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (P.Occurrence r u) Ω),
    (∀ a, law.rates a ≤ η) →
    ∀ d : Finset (P.Occurrence r u) × Ω → Hardware G (sites m r J),
      IsProbDist (P.measured c r u f law d) ∧
        statDist (P.measured c r u f law d) (u.expected f) ≤ ε

theorem Book.LocalRule.physical_threshold (h : P.LocalRule c.cut k) (hs : P.Schedule w p)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : u.Simple) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k u.events.length ε
    P.Overhead w p k ε r u ∧
    Fintype.card (P.Occurrence r u) = (P.compile r u).events.length ∧
    P.Accurate c r u f (cap m k) ε := by
  obtain ⟨_, ho, ha⟩ := h.stochastic_threshold hs hw hp hm hk u hu hn ht f hε 1
  refine ⟨ho, P.occurrence_count ho.once, ?_⟩
  intro Ω _ law hr d
  rw [P.measured_eq]
  exact ha _ Ω _ (P.locate_once _ _) law (by simpa only [pow_one] using hr) d

omit [Fintype J] in
theorem Book.accurate_full {u : Net G J start B} {f : Wire B Q → O} {η ε : ℝ} :
    P.Accurate c.full r u f η ε ↔ P.Accurate c r u f η ε := by
  unfold Book.Accurate Book.measured
  simp only [Coding.full_outcome]

theorem TwoPassCode.threshold (h : TwoPassCode P z w p) :
    0 < cap m 1 ∧ ∀ (ε : ℝ), 0 < ε →
    ∀ u : Net G J start B, u.Simple → u.Numbered → u.Timed →
    ∀ f : Wire B Q → O,
      let r := depth 1 u.events.length ε
      P.Overhead w p 1 ε r u ∧
      Fintype.card (P.Occurrence r u) = (P.compile r u).events.length ∧
      P.Accurate c r u f (cap m 1) ε := by
  refine ⟨cap_pos _ _, fun _ he u hu hn ht f => ?_⟩
  have hv := h.reduction.physical_threshold h.schedule h.time h.space h.slots
    (by decide) u hu hn ht f he
  exact ⟨hv.1, hv.2.1, Book.accurate_full.mp hv.2.2⟩

/-- Every classical input in a source family uses the same depth
and threshold. Loading different computational letters is paid as
part of the respective source circuit. -/
theorem TwoPassCode.uniform {Input : Type} (h : TwoPassCode P z w p)
    (u : Input → Net G J start B) (hu : ∀ x, (u x).Simple) (hn : ∀ x, (u x).Numbered)
    (ht : ∀ x, (u x).Timed) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Fintype.card J) ε
    ∀ x, P.Overhead w p 1 ε r (u x) ∧ P.Accurate c r (u x) f (cap m 1) ε := by
  intro r x
  have h' := (h.threshold (J := J) (B := B) (O := O)).2 _ hε (u x) (hu x) (hn x) (ht x) f
  dsimp only at h'
  rw [(hn x).count] at h'
  exact ⟨h'.1, h'.2.2⟩

end

section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

/-!
## Independent physical occurrence draws and local post-gate maps

Definitions 5 through 8 use one draw per occupied location, including
memory gates. These lemmas separate that draw from the deterministic
choice of operations conditional on the complete set of faults.
-/

section

open PhysicalClock

variable {η : ℝ}

def coins (L : Type) [Fintype L] [DecidableEq L] (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    FaultRecordLaw L Unit where
  joint F _ := faultWeight (fun _ => η) F
  rates _ := η
  joint_nonneg F _ := faultWeight_nonneg (fun _ => h₀) (fun _ => h₁) F
  stochastic := by
    simpa only [Fintype.sum_unique] using
      isLocalStochastic_faultWeight (p := fun _ : L => η) (fun _ => h₀) (fun _ => h₁)

def independent {L : Type} [Fintype L] [DecidableEq L] (η : ℝ)
    (out : Finset L → O → ℝ) (o : O) : ℝ :=
  ∑ F : Finset L, η ^ F.card * (1 - η) ^ Fᶜ.card * out F o

theorem independent_eq {L : Type} [Fintype L] [DecidableEq L] (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (out : Finset L → O → ℝ) :
    independent η out = mix (coins L η h₀ h₁) (fun x => out x.1) := by
  funext o
  simp only [independent, mix, Fintype.sum_prod_type, Fintype.sum_unique,
    coins, faultWeight, prod_const]

/-- A product of post-gate noise channels at a time slice. Their choice
can depend on the whole fault set, even at earlier and later times. -/
structure PostGate (G : Alphabet Q) (J : Type) where
  noise : J → ∀ g, Device Q (G.output g) (G.output g)
  complete : ∀ j g, (noise j g).IsTP

def PostGate.after (d : PostGate G J) : Hardware G J where
  replace j g := (d.noise j g).comp (G.gate g)
  complete j g := (d.complete j g).comp (G.complete g)

variable {m r : ℕ} {P : Book G S m} {c : Coding Q S}
    [DecidableEq J] [DecidableEq O]

def Book.after_law (P : Book G S m) (c : Coding Q S) (r : ℕ) (u : Net G J start B)
    (f : Wire B Q → O) (η : ℝ)
    (d : Finset (P.Occurrence r u) → PostGate G (sites m r J)) : O → ℝ :=
  independent η fun F => SupportedChannel.born (f ∘ c.outcome r B)
    (((P.compile r u).run (P.flag u F) (d F).after).map 1)

theorem Book.Accurate.after [Fintype O] {u : Net G J start B} {f : Wire B Q → O}
    {ε q : ℝ} (h : P.Accurate c r u f q ε) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hq : η ≤ q)
    (d : Finset (P.Occurrence r u) → PostGate G (sites m r J)) :
    IsProbDist (P.after_law c r u f η d) ∧
      statDist (P.after_law c r u f η d) (u.expected f) ≤ ε := by
  rw [Book.after_law, independent_eq h₀ h₁]
  exact h Unit (coins _ η h₀ h₁) (fun _ => hq) (fun x => (d x.1).after)

end

section

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

open PhysicalClock

/-!
## Actual fault paths and joint conditional output laws

The clock is determined by the compiled net. A physical fault path
specifies the ports for each joint channel. Probabilities enter only
when complete channel executions are averaged over these paths.
-/

section

open scoped ComplexOrder

namespace Book

variable [DecidableEq J] [DecidableEq O] {Ω : Type}

abbrev Joint (P : Book G S m) (r : ℕ) (u : Net G J A B) (ht : (P.compile r u).Timed)
    (F : Finset (P.Occurrence r u)) :=
  ((P.compile r u).timeline ht).Noise (P.flag u F)

def conditional (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (ht : (P.compile r u).Timed) (f : Wire B Q → O)
    (F : Finset (P.Occurrence r u)) (d : P.Joint r u ht F) : O → ℝ :=
  SupportedChannel.born (f ∘ c.outcome r B)
    (((P.compile r u).adversarial ht (P.flag u F) d).map 1)

theorem conditional_dist [Fintype O] (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (ht : (P.compile r u).Timed) (f : Wire B Q → O)
    (F : Finset (P.Occurrence r u)) (d : P.Joint r u ht F) :
    IsProbDist (P.conditional c r u ht f F d) := by
  let T := (P.compile r u).adversarial ht (P.flag u F) d
  have he : T.IsTP := (P.compile r u).adversarial_tp ht _ d
  refine SupportedChannel.born_dist _ (T.map_posSemidef Matrix.PosSemidef.one) ?_
  rw [KrausFamily.trace_map he, region_identity, Complex.one_re]

theorem LocalRule.conditional_eq [Fintype J] {R : Companion G} (h : P.LocalRule c.cut k)
    (hp : P.Aligned R) (u : Net G J start B) (hu : Completed R u)
    (ht : (P.compile r u).Timed) (f : Wire B Q → O)
    (F : Finset (P.Occurrence r u)) (d : P.Joint r u ht F) (hg : coarse (P.locate r u) k F = ∅) :
    P.conditional c r u ht f F d = u.expected f := by
  refine h.joint_output hp hu ((classified _).mp hg)
    ((P.compile r u).adversarial_tp ht (P.flag u F) d) ?_ f
  rw [← P.flag_eq]
  exact (P.compile r u).adversarial_mem ht _ d

def jointLaw [Fintype Ω] (P : Book G S m) (c : Coding Q S) (r : ℕ) (u : Net G J start B)
    (ht : (P.compile r u).Timed) (f : Wire B Q → O)
    (law : FaultRecordLaw (P.Occurrence r u) Ω)
    (d : ∀ F : Finset (P.Occurrence r u), Ω → P.Joint r u ht F) : O → ℝ :=
  mix law fun x => P.conditional c r u ht f x.1 (d x.1 x.2)

def JointAccuracy [Fintype O] (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (ht : (P.compile r u).Timed) (f : Wire B Q → O) (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (P.Occurrence r u) Ω),
    (∀ i, law.rates i ≤ q) →
    ∀ d : ∀ F : Finset (P.Occurrence r u), Ω → P.Joint r u ht F,
      IsProbDist (P.jointLaw c r u ht f law d) ∧
        statDist (P.jointLaw c r u ht f law d) (u.expected f) ≤ ε

end Book

end

/-!
## A stochastic threshold with one joint channel per tick

The conditional statement holds at each entire sparse path, and
the finite bad-path estimate is applied to the occupied addresses.
A specialization gives the independent law of Definitions 7 and 8.
-/

namespace Book

variable [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O] {w p : ℕ}

theorem LocalRule.joint_threshold {R : Companion G} (h : P.LocalRule c.cut k)
    (hp : P.Aligned R) (hs : P.Schedule w p) (hw : 1 ≤ w) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (hk : 0 < k) (u : Net G J start B) (hu : Completed R u) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k u.events.length ε
    P.Overhead w p k ε r u ∧
    Fintype.card (P.Occurrence r u) = (P.compile r u).events.length ∧
    P.JointAccuracy c r u (hs.timed_compile r u ht) f (cap m k) ε := by
  intro r
  have ho := hs.overhead hw hb hm hk ε u hn ht
  refine ⟨ho, P.occurrence_count ho.once, ?_⟩
  intro Ω _ law hr d
  let out := fun x : Finset (P.Occurrence r u) × Ω =>
    P.conditional c r u ho.timed f x.1 (d x.1 x.2)
  have hd (x) : IsProbDist (out x) := P.conditional_dist _ _ _ _ _ _ _
  have he (x : Finset (P.Occurrence r u) × Ω) (hx : coarse (P.locate r u) k x.1 = ∅) :
      out x = u.expected f :=
    h.conditional_eq hp u hu _ _ _ _ hx
  have hh : ∀ i, law.rates i ≤ cap m k ^ 1 := by simpa only [pow_one] using hr
  refine ⟨mix_isProbDist law out hd, ?_⟩
  refine (mix_le law _ k (P.locate_once r u) (cap_pos _ _).le (cap_le_one _ _) hh out hd
    (u.expected_dist f) he).trans ?_
  rw [← hn.count]
  exact bound_at_depth _ _ hk hε

omit [Fintype J] in
theorem JointAccuracy.independent {u : Net G J start B} {ht : (P.compile r u).Timed}
    {f : Wire B Q → O} {ε q η : ℝ} (h : P.JointAccuracy c r u ht f q ε)
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hq : η ≤ q)
    (d : ∀ F : Finset (P.Occurrence r u), P.Joint r u ht F) :
    let out := Network.independent η fun F => P.conditional c r u ht f F (d F)
    IsProbDist out ∧ statDist out (u.expected f) ≤ ε := by
  dsimp only
  rw [independent_eq h₀ h₁]
  exact h Unit (coins _ η h₀ h₁) (fun _ => hq) (fun F _ => d F)

end Book

end

end

end

end FTQCLean.AharonovBenOr.Network

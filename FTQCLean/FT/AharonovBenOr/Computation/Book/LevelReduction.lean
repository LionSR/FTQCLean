/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.Schedule

/-!
# Comparison of a recursive computation with its logical circuit

Sparse responses of a computation with preparations and discards, padding of observables by
identities on hidden blocks, and elimination of any number of levels.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## A hidden-output comparison embeds all visible sites
-/

theorem visible_injection {D : Companion G} {i : A → X} {o : B → Y}
    {u : Net G J A B} {v : Net G J X Y} (h : Shadow D i o u v) :
    Function.Injective o := by
  induction h with
  | same => exact Function.injective_id
  | sink _ h => exact fun x => ((D.empty h).false x).elim
  | thenDo _ _ _ h => exact h
  | both _ _ h k =>
    rintro (a | b) (c | d) he
    · exact congrArg Sum.inl (h (Sum.inl.inj he))
    · cases he
    · cases he
    exact congrArg Sum.inr (k (Sum.inr.inj he))
  | attach _ _ h => exact fun _ _ he => h (Sum.inl.inj he)
  | wires _ _ b _ d _ ho h =>
    intro a c he
    apply b.injective
    apply h
    rw [← ho, ← ho, he]
  | reroute _ _ d _ ho h =>
    intro a c he
    apply h
    rw [← ho, ← ho, he]

theorem grid_injection {i : A → B} (h : Function.Injective i) (S : Ports) :
    Function.Injective (gridLift S i) :=
  fun _ _ he => Prod.ext (h (Prod.mk.inj he).1) (Prod.mk.inj he).2

theorem blocks_injective :
    Function.Injective (blocks : Act Q (grid B S) (grid A S) → Act (words S Q) B A) := by
  intro M N e
  ext x y
  obtain ⟨x, rfl⟩ := (collect B S Q).symm.surjective x
  obtain ⟨y, rfl⟩ := (collect A S Q).symm.surjective y
  exact congrArg (fun T : Act (words S Q) B A => T x y) e

/-!
## Padding a product observable by identities on hidden blocks
-/

theorem expose_bank {i : A → B} (hi : Function.Injective i)
    {M : A → Mat Q Q} {N : B → Mat Q Q} (h : ∀ a, N (i a) = M a)
    (h₀ : ∀ b, (∀ a, i a ≠ b) → N b = 1) :
    expose i (bank M) = bank N := by
  ext x y
  rw [expose_apply]
  by_cases he : HiddenEq i x y
  · rw [ite_eq_left he]
    have ht := Finset.prod_subset (f := fun b => N b (x b) (y b))
      (subset_univ (univ.image i)) (by
        intro b _ hb
        have hn : ∀ a, i a ≠ b := fun a e => hb (mem_image.mpr ⟨a, mem_univ _, e⟩)
        rw [h₀ _ hn, he _ hn, Matrix.one_apply_eq])
    rw [bank, bank, Matrix.piKronecker_apply, Matrix.piKronecker_apply, ← ht,
      Finset.prod_image hi.injOn]
    simp only [h, Function.comp_apply]
  rw [ite_eq_right he]
  symm
  by_contra hz
  apply he
  intro b hb
  have hy := bank_nonzero hz b
  rw [h₀ _ hb, Matrix.one_apply] at hy
  exact of_not_not fun hn => hy (ite_eq_right hn)

theorem blocks_expose (i : A → B) (M : Act Q (grid A S) (grid A S)) :
    blocks (expose (gridLift S i) M) = expose i (blocks M) := by
  ext x y
  have he : HiddenEq (gridLift S i) ((collect B S Q).symm x) ((collect B S Q).symm y) ↔
      HiddenEq i x y := by
    constructor
    · exact fun a b hb => funext fun j =>
        a (b, j) (fun ⟨i', _⟩ h => hb i' (Prod.mk.inj h).1)
    rintro a ⟨b, j⟩ hb
    exact congrFun (a b (fun i' hi => hb (i', j) (Prod.ext hi rfl))) j
  simp only [blocks, Matrix.submatrix_apply, expose_apply]
  by_cases h : HiddenEq i x y
  · rw [ite_eq_left h, ite_eq_left (he.mpr h)]
    rfl
  rw [ite_eq_right h, ite_eq_right (mt he.mp h)]

/-!
## Nested mathematical comparisons for a general computation code
-/

section

def repeatedEncode (c : Code Q S) : (r : ℕ) → (A : Ports) → Device Q A (region S r A)
  | 0, A => KrausFamily.single (1 : Act Q A A)
  | r + 1, A =>
    (repeatedEncode c r (grid A S)).comp (KrausFamily.single (c.columns A))

def repeatedRead (c : Code Q S) (v : Script H S S) :
    (r : ℕ) → (A : Ports) → Device Q (region S r A) A
  | 0, A => KrausFamily.single (1 : Act Q A A)
  | r + 1, A => (compareBlocks c v A).comp (repeatedRead c v r (grid A S))

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}

theorem repeatedEncode_tp (c : Code Q S) (r : ℕ) (A : Ports) :
    (repeatedEncode c r A).IsTP := by
  induction r generalizing A with
  | zero => exact Coding.identity_tp _ _
  | succ r ih => exact (ih _).comp (c.columns_tp _)

theorem RecoveryRange.repeatedRead_tp [Nonempty Q] (hr : RecoveryRange c v)
    (r : ℕ) (A : Ports) : (repeatedRead c v r A).IsTP := by
  induction r generalizing A with
  | zero => exact Coding.identity_tp _ _
  | succ r ih => exact (hr.compare_tp _).comp (ih _)

theorem repeated_closed (c : Code Q S) (r : ℕ) : (repeatedEncode c r start).map 1 = 1 := by
  have he := region_empty S start r ⟨fun x => Empty.elim x⟩
  let _ : Unique (Wire (region S r start) Q) :=
    ⟨⟨fun i => (he.false i).elim⟩, fun _ => funext fun i => (he.false i).elim⟩
  have ht := KrausFamily.trace_map (repeatedEncode_tp c r start) 1
  rw [closed_identity, Matrix.trace, Fintype.sum_unique] at ht
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default, Matrix.one_apply_eq]
  exact ht

end

section

variable {c : Code Q S} {v : Script H S S}

/-!
## Grouping the adjoint of the mathematical comparison
-/

def groupedRead (c : Code Q S) (v : Script H S S) (A : Ports) :=
  ManyBody.prodFamily (fun _ : A => useBlock c v)

theorem grouped_pull (c : Code Q S) (v : Script H S S) (M : Act Q A A) :
    blocks ((compareBlocks c v A).adjoint.map M) =
      (groupedRead c v A).adjoint.map M := by
  have ht := pull_reindex (groupedRead c v A) (collect A S Q) (Equiv.refl _) M
  exact congrArg (blocks (S := S) (B := A) (A := A) (Q := Q)) ht

theorem compare_bank (c : Code Q S) (v : Script H S S) (M : A → Mat Q Q) :
    blocks ((compareBlocks c v A).adjoint.map (bank M)) =
      bank (Q := words S Q) (X := words S Q) (fun i => (useBlock c v).adjoint.map (M i)) := by
  rw [grouped_pull]
  let D := useBlock c v
  change (∑ j : A → D.Index, (Matrix.piKronecker fun i => D.op (j i))ᴴ *
    Matrix.piKronecker M * ((Matrix.piKronecker fun i => D.op (j i))ᴴ)ᴴ) = _
  simp only [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  exact Matrix.sum_piKronecker (fun i j => (D.op j)ᴴ * M i * ((D.op j)ᴴ)ᴴ)

theorem RecoveryRange.use_one [Nonempty Q] (hr : RecoveryRange c v) :
    (useBlock c v).adjoint.map 1 = 1 := by
  simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
    Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
    KrausFamily.isTP_iff_effect_eq_one.mp hr.use_tp

/-!
## The comparison leaves every hidden wire unobserved
-/

theorem RecoveryRange.product_link [Nonempty Q] (hr : RecoveryRange c v)
    {i : A → B} (hi : Function.Injective i) (M : A → Mat Q Q) :
    (compareBlocks c v B).adjoint.map (expose i (bank M)) =
      expose (gridLift S i) ((compareBlocks c v A).adjoint.map (bank M)) := by
  classical
  let N : B → Mat Q Q := fun b => if h : ∃ a, i a = b then M h.choose else 1
  have h (a : A) : N (i a) = M a := by
    unfold N
    split
    · next h => exact congrArg M (hi h.choose_spec)
    next hn => exact False.elim (hn ⟨a, rfl⟩)
  have h₀ (b : B) (hn : ∀ a, i a ≠ b) : N b = 1 := dite_eq_right (not_exists.mpr hn)
  apply blocks_injective
  rw [expose_bank hi h h₀, compare_bank, blocks_expose, compare_bank]
  symm
  apply expose_bank hi
  · intro a
    rw [h]
  intro b hb
  rw [h₀ _ hb, hr.use_one]

theorem RecoveryRange.compare_link [Nonempty Q] (hr : RecoveryRange c v)
    {i : A → B} (hi : Function.Injective i) :
    Link (gridLift S i) i (compareBlocks c v A) (compareBlocks c v B) := by
  intro M
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hs : Matrix.single x y (M x y) = M x y • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, ← bank_single, map_smul, map_smul, map_smul, map_smul, hr.product_link hi]

end

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

section

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}

/-!
## Eliminating arbitrarily many levels including interfaces with bad children
-/

theorem nested_cut {I J K L R T : Type} [Fintype J] [Fintype K] [Fintype L] [Fintype R]
    (a : Matrix I J ℂ) (b : Matrix J K ℂ) (x : Matrix K L ℂ)
    (d : Matrix L R ℂ) (e : Matrix R T ℂ) {U : Submodule ℂ (Matrix I T ℂ)}
    (h : a * (b * x * d) * e ∈ U) : a * b * x * (d * e) ∈ U := by
  simpa only [Matrix.mul_assoc] using h

theorem Corrects.recursive (hc : Corrects c q v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (x : Q) (r : ℕ)
    (u : Net G J A B) (a : J → Labels m r) :
    ∀ M ∈ (P.compile r u).path (flatten m r a), ∀ i j,
      (repeatedRead c v r B).op i * M * (repeatedEncode c r A).op j ∈
        u.path (fun y => Labels.bad k (a y)) := by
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
    have ht := hp.reduce x _ _ hu (fun s => hc.use_reads hk (i.1 s))
      (fun _ => code_writes c ρ)
    have he (N : Act Q (grid B S) (grid A S)) :
        (compareBlocks c v B).op i.1 * N * c.columns A =
        bank (fun z : B => (useBlock c v).op (i.1 z)) * blocks N *
          bank (fun _ : A => outputBlock c.embed) := by
      rw [compare_matrix, group_columns]
    rw [promote_descendants, ← he] at ht
    exact nested_cut _ _ _ _ _ ht

/-!
## Sparse physical responses with untouched reference systems
-/

section

variable {a : J → Labels m r} {u : Net G J A B}
    {L : Pull Q (region S r A) (region S r B)}

theorem Corrects.compress (hc : Corrects c q v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (x : Q) (ha : ∀ j, Labels.Sparse k (a j))
    (hl : L ∈ (P.compile r u).response (flatten m r a)) :
    (repeatedEncode c r A).adjoint.map.comp (L.comp (repeatedRead c v r B).adjoint.map) ∈
      Network.cross (u.path (fun _ => false)) := by
  refine cross_enclose _ _ ?_ ((Net.response_le _ _) hl)
  intro M hm i j
  have he : (fun y => Labels.bad k (a y)) = (fun _ => false) := funext ha
  exact he ▸ hc.recursive hk hp x r u a M hm i j

theorem Corrects.pure (hc : Corrects c q v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (x : Q) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j))
    (hl : L ∈ (P.compile r u).response (flatten m r a)) :
    ∃ z : ℂ, (repeatedEncode c r A).adjoint.map.comp
      (L.comp (repeatedRead c v r B).adjoint.map) = z • u.ideal.adjoint.map :=
  cross_pure u.ideal u.ideal_tp x u.ideal_mem (u.simple_thin hu)
    (hc.compress hk hp x ha hl)

theorem encode_trace (c : Code Q S) (r : ℕ)
    (M : Act Q (region S r start) (region S r start)) :
    ((repeatedEncode c r start).adjoint.map M).trace = M.trace := by
  have he := (repeatedEncode c r start).trace_map_mul 1 M
  rwa [repeated_closed, Matrix.one_mul, Matrix.one_mul, eq_comm] at he

end

/-!
## The normalization of a sparse linear term on a pure source
-/

section

variable {a : J → Labels m r} {u : Net G J start B}
    {L : Pull Q (region S r start) (region S r B)}

theorem Corrects.pure_mass [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : ρ ≤ q) (hp : P.LocalRule (cut c ρ) k) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j))
    (hl : L ∈ (P.compile r u).response (flatten m r a)) (M : Act Q B B) :
    (L ((repeatedRead c v r B).adjoint.map M)).trace =
      (L 1).trace * (u.ideal.adjoint.map M).trace := by
  obtain ⟨z, hz⟩ := hc.pure hk hp (Classical.arbitrary Q) hu ha hl
  have he (N : Act Q B B) :
      (L ((repeatedRead c v r B).adjoint.map N)).trace = z * (u.ideal.adjoint.map N).trace := by
    have hs := LinearMap.congr_fun hz N
    rw [← encode_trace c r, ← smul_eq_mul, ← Matrix.trace_smul]
    exact congrArg Matrix.trace hs
  have hh := he 1
  rw [pull_one _ (hr.repeatedRead_tp r B), pull_one _ u.ideal_tp, closed_identity, mul_one] at hh
  rw [hh, he]

end

/-!
## Sparse response of a computation with preparation and discard
-/

section

theorem RecoveryRange.repeated_link [Nonempty Q] (hr : RecoveryRange c v)
    (r : ℕ) {i : A → B} (hi : Function.Injective i) :
    Link (regionMap S r i) i (repeatedRead c v r A) (repeatedRead c v r B) := by
  induction r generalizing A B with
  | zero =>
    intro M
    change (KrausFamily.single (1 : Act Q B B)).adjoint.map (expose i M) =
      expose i ((KrausFamily.single (1 : Act Q A A)).adjoint.map M)
    simp only [KrausFamily.map_apply, KrausFamily.adjoint, KrausFamily.single,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Fintype.sum_unique]
  | succ r ih => exact (ih (grid_injection hi S)).thenDo (hr.compare_link hi)

variable {a : J → Labels m r} {u : Net G J start B} {D : Companion G}
    {L : Pull Q (region S r start) (region S r B)}

theorem Corrects.mixed_mass [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : ρ ≤ q) (hp : P.LocalRule (cut c ρ) k) (hd : P.Aligned D) (hu : Completed D u)
    (ha : ∀ j, Labels.Sparse k (a j))
    (hl : L ∈ (P.compile r u).response (flatten m r a)) (M : Act Q B B) :
    (L ((repeatedRead c v r B).adjoint.map M)).trace =
      (L 1).trace * (u.ideal.adjoint.map M).trace := by
  obtain ⟨_, o, w, hw, e⟩ := hu
  obtain ⟨N, hn, he⟩ := e.project hd a hl
  have hk' := he 1
  rw [expose_one] at hk'
  have hs := hc.pure_mass hr hk hp hw ha hn (expose o M)
  have hm : Link id o u.ideal w.ideal := e.extension.run _ _
  rwa [hr.repeated_link r (visible_injection e), he, hk', hm, expose_id] at hs

end

end

/-!
## Simulation on arbitrary encoded inputs for sparse local replacements
-/

section

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {u : Net G J A B} {a : J → Labels m r}

def decodedRun (c : Code Q S) (v : Script H S S) (P : Book G S m) (u : Net G J A B)
    (a : J → Labels m r) (d : Hardware G (sites m r J)) : Device Q A B :=
  (repeatedRead c v r B).comp ((P.execute r u a d).comp (repeatedEncode c r A))

theorem Corrects.simple_run [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : ρ ≤ q) (hp : P.LocalRule (cut c ρ) k) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) (d : Hardware G (sites m r J)) :
    (decodedRun c v P u a d).map = u.ideal.map := by
  obtain ⟨T, ht⟩ := u.simple_thin hu
  have hd : (decodedRun c v P u a d).IsTP :=
    (hr.repeatedRead_tp _ _).comp ((P.execute_tp _ _ _ _).comp (repeatedEncode_tp _ _ _))
  refine line_agreement (fun _ => Classical.arbitrary Q) hd u.ideal_tp T ?_
    (fun i => ht _ (u.ideal_mem i))
  intro i
  apply ht
  have he := hc.recursive hk hp (Classical.arbitrary Q) r u a _
    ((P.compile r u).run_mem _ d i.2.1) i.1 i.2.2
  rw [Matrix.mul_assoc, show (fun j => Labels.bad k (a j)) = (fun _ => false) from
    funext ha] at he
  exact he

theorem RecoveryRange.run_link [Nonempty Q] (hr : RecoveryRange c v)
    {o : B → F} {w : Net G J A F} (he : Extension id o u w) (hi : Function.Injective o)
    (P : Book G S m) (a : J → Labels m r) (d : Hardware G (sites m r J)) :
    Link id o (decodedRun c v P u a d) (decodedRun c v P w a d) := by
  have hm := (he.compile P r).run (flatten m r a) d
  rw [regionMap_id] at hm
  exact ((Link.refl (repeatedEncode c r A)).thenDo hm).thenDo (hr.repeated_link r hi)

end

/-!
## Full channel agreement through discard for arbitrary encoded inputs
-/

section

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {u : Net G J A B} {a : J → Labels m r} {D : Companion G}

theorem visible_trace {o : B → F} {K : Device Q A B} {L : Device Q A F}
    (h : Link id o K L) (M : Act Q A A) (N : Act Q B B) :
    (L.map M * expose o N).trace = (K.map M * N).trace := by
  rw [L.trace_map_mul, K.trace_map_mul, h, expose_id]

theorem visible_channel {o : B → F} {K T : Device Q A B} {L R : Device Q A F}
    (h : Link id o K L) (e : Link id o T R) (he : L.map = R.map) : K.map = T.map := by
  apply LinearMap.ext
  intro M
  ext i j
  have hx := visible_trace h M (Matrix.single j i 1)
  rw [he, visible_trace e, Matrix.trace_mul_single, Matrix.trace_mul_single] at hx
  simpa using hx.symm

theorem Corrects.replaced_channel [Nonempty Q] (hc : Corrects c q v)
    (hr : RecoveryRange c v) (hk : ρ ≤ q) (hp : P.LocalRule (cut c ρ) k)
    (hu : Completed D u) (ha : ∀ j, Labels.Sparse k (a j))
    (d : Hardware G (sites m r J)) :
    (decodedRun c v P u a d).map = u.ideal.map := by
  obtain ⟨_, o, w, hw, e⟩ := hu
  have he : Link id o u.ideal w.ideal := e.extension.run _ _
  exact visible_channel (hr.run_link e.extension (visible_injection e) P a d)
    he (hc.simple_run hr hk hp hw ha d)

end

end

end

end FTQCLean.AharonovBenOr.Network.ComputationCode

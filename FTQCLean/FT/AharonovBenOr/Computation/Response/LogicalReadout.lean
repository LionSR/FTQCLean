/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.LevelReduction

/-!
# Logical readout of sparse fault paths

Quantum observables on the encoded output, their stability under admissible damage, and exact
outputs for good joint faults and for signed expansions.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {α : A → Bool} {β : B → Bool} {U : Space Q B A}
    {V : Space (words S Q) B A} {c : Code Q S}
    {W : Space Q (grid B S) (grid A S)}
    {P : Book G S m} {R : Reader G S m}

variable {D : Act Q B B} {v : Script H S S}

/-!
## Selecting an observable on the output of a fault path

No disjoint-support or computational-basis assumption is made on the
encoded symbols. The selectors act by matrix multiplication.
-/

def CommutesOn (U : Space Q B A) (β : B → Bool) (D : Act Q B B) : Prop :=
  ∀ {M : Act Q B A}, M ∈ U → ∀ {L : B → Mat Q Q}, Allows Scalar β L →
    D * (bank L * M) = bank L * (D * M)

def StableTest (U : Space Q B A) (D : Act Q B B) : Prop :=
  ∀ β, LeftClosed U β → CommutesOn U β D

theorem commutes_clean (U : Space Q B A) (D : Act Q B B) : CommutesOn U (Clean B) D := by
  intro M _ L hl
  obtain ⟨a, ha⟩ := scalar_bank hl
  rw [ha, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]

def applyTest (D : Act Q B B) : Act Q B A →ₗ[ℂ] Act Q B A where
  toFun M := D * M
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

def filtered (D : Act Q B B) (U : Space Q B A) : Space Q B A :=
  U.map (applyTest D)

theorem filtered_mem (D : Act Q B B) {M : Act Q B A} (hm : M ∈ U) :
    D * M ∈ filtered D U := ⟨_, hm, rfl⟩

theorem filtered_left (h : LeftClosed U β) (hd : CommutesOn U β D) :
    LeftClosed (filtered D U) β := by
  rintro _ ⟨M, hm, rfl⟩ L hl
  change bank L * (D * M) ∈ _
  rw [← hd hm hl]
  exact filtered_mem _ (h hm hl)

theorem filtered_right (h : RightClosed U α) (D : Act Q B B) :
    RightClosed (filtered D U) α := by
  rintro _ ⟨M, hm, rfl⟩ L hl
  change D * M * bank L ∈ _
  rw [Matrix.mul_assoc]
  exact filtered_mem _ (h hm hl)

/-!
## One-site commutation suffices on left-closed output spaces
-/

def SingleSite (L : B → Mat Q Q) : Prop := ∃ i, ∀ j, j ≠ i → L j = 1

theorem stable_of_single
    (h : ∀ {M : Act Q B A}, M ∈ U → ∀ {L : B → Mat Q Q}, SingleSite L →
      D * (bank L * M) = bank L * (D * M)) : StableTest U D := by
  intro β hb M hm L hl
  suffices hc : ∀ (s : Finset B) (N : B → Mat Q Q), Allows Scalar β N →
      (∀ j ∉ s, Scalar (N j)) → D * (bank N * M) = bank N * (D * M) from
    hc univ L hl (fun j hj => (hj (mem_univ _)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro N _ hn
    exact commutes_clean U D hm (L := N) (fun j _ => hn j (notMem_empty _))
  | @insert i s _ ih =>
    intro N hn ho
    let E : B → Mat Q Q := fun j => if j = i then N i else 1
    let F : B → Mat Q Q := fun j => if j = i then 1 else N j
    have h₁ : Scalar (1 : Mat Q Q) := ⟨1, (one_smul _ _).symm⟩
    have hf : Allows Scalar β F := by
      intro j hj
      unfold F
      split
      · exact h₁
      exact hn j hj
    have hs : ∀ j ∉ s, Scalar (F j) := by
      intro j hj
      unfold F
      split
      · exact h₁
      next he => exact ho j (by simp [he, hj])
    have he : bank N = bank E * bank F := by
      rw [bank_mul]
      apply congrArg bank
      funext j
      by_cases hj : j = i <;> simp [E, F, hj]
    rw [he, Matrix.mul_assoc, Matrix.mul_assoc, h (hb hm hf) (L := E)
      ⟨i, fun j hj => ite_eq_right hj⟩, ih _ hf hs]

/-!
## Passing a quantum test through the encoded output
-/

theorem pull_intertwining {K : KrausFamily (Wire B X) (Wire B Q)} (ht : K.IsTP)
    {M N : Matrix (Wire B X) (Wire A Q) ℂ}
    (h : ∀ i, D * (K.op i * M) = K.op i * N) : K.adjoint.map D * M = N := by
  calc
    _ = K.effect * N := by
      change (∑ i, (K.op i)ᴴ * D * ((K.op i)ᴴ)ᴴ) * M = _
      rw [KrausFamily.effect, Matrix.sum_mul, Matrix.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, h,
        Matrix.mul_assoc]
    _ = _ := by rw [KrausFamily.isTP_iff_effect_eq_one.mp ht, Matrix.one_mul]

theorem Corrects.intertwines [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k ≤ q) {M : Act Q B A} {T : B → Mat (words S Q) Q}
    (ht : Allows (cut c k).write β T) (hm : M ∈ U) (hd : CommutesOn U β D) :
    (groupedRead c v B).adjoint.map D * (bank T * M) = bank T * (D * M) := by
  have hp : (groupedRead c v B).IsTP :=
    KrausFamily.isTP_pi (fun _ : B => hr.use_tp)
  apply pull_intertwining (X := words S Q) hp
  intro j
  let L : B → Mat Q (words S Q) := fun i => (useBlock c v).op (j i)
  change D * (bank L * (bank T * M)) = bank L * (bank T * (D * M))
  rw [← Matrix.mul_assoc (bank L), ← Matrix.mul_assoc (bank L), bank_mul]
  exact hd hm (fun i hi => (cut c k).pair (hc.use_reads hk _) (ht i hi))

/-!
## Moving the pulled-back test past a fault at a single physical site
-/

theorem row_write {L : grid B S → Mat Q Q} (hl : SingleSite L)
    {T : B → Mat (words S Q) Q} (ht : Allows (cut c k).write β T) :
    Allows (cut c (k + 1)).write β (fun i => onRow L i * T i) := by
  intro i hi
  obtain ⟨⟨b, s⟩, hh⟩ := hl
  have he : LimitedSites (bank (fun j : S => L (i, j))) 1 := by
    refine ⟨{s}, le_of_eq (card_singleton _), product_support fun j hj => hh _ ?_⟩
    exact fun h => hj (mem_singleton.mpr (Prod.mk.inj h).2)
  obtain ⟨W, hw, hw'⟩ := ht i hi
  refine ⟨_, he.act hw (by omega : 1 + k ≤ k + 1), ?_⟩
  refine (congrArg (fun Z : Mat (words S Q) Q => onRow L i * Z) hw').trans ?_
  exact block_apply (bank (fun j : S => L (i, j))) W

theorem Corrects.move_single [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k + 1 ≤ q) {M : Act Q B A} {T : B → Mat (words S Q) Q}
    (ht : Allows (cut c k).write β T) (hm : M ∈ U) (hd : CommutesOn U β D)
    {L : grid B S → Mat Q Q} (hl : SingleSite L) :
    let E := (groupedRead c v B).adjoint.map D
    E * (bank (onRow L) * (bank T * M)) = bank (onRow L) * (E * (bank T * M)) := by
  dsimp only
  rw [hc.intertwines hr (by omega : k ≤ q) ht hm hd,
    ← Matrix.mul_assoc (bank (onRow L)), ← Matrix.mul_assoc (bank (onRow L)), bank_mul]
  exact hc.intertwines hr hk (row_write hl ht) hm hd

/-!
## The lifted observable commutes on all admissible damaged outputs
-/

theorem Corrects.stable_test [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k + 1 ≤ q) (e : Fits (cut c k) U (grouping W)) (hd : CommutesOn U e.output D) :
    StableTest W ((compareBlocks c v B).adjoint.map D) := by
  apply stable_of_single
  intro M hm L hl
  apply blocks_injective
  simp only [blocks_mul, group_bank, grouped_pull]
  let E := (groupedRead c v B).adjoint.map D
  let H := bank (onRow L)
  refine Submodule.span_induction (p := fun (N : Act (words S Q) B A) _ =>
    E * (H * N) = H * (E * N)) ?_ ?_ ?_ ?_ (e.inside (blocks_mem hm))
  · rintro _ ⟨I, T, F, _, ht, hf, rfl⟩
    have he := hc.move_single hr hk ht hf hd hl
    exact (by simpa only [Matrix.mul_assoc] using
      congrArg (fun Z : Matrix (Wire B (words S Q)) (Wire A Q) ℂ => Z * bank I) he)
  · simp
  · intro a b _ _ ha hb
    simp only [Matrix.mul_add, ha, hb]
  intro z a _ ha
  simp only [Matrix.mul_smul, ha]

/-!
## A filtered physical path reduces to the filtered logical path
-/

theorem Corrects.filter_terms [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k ≤ q) (e : Fits (cut c k) U V) (hd : CommutesOn U e.output D)
    {M : Act (words S Q) B A} (hm : M ∈ V) :
    (groupedRead c v B).adjoint.map D * M ∈
      (cut c k).through e.input e.output (filtered D U) := by
  let T := (cut c k).through e.input e.output (filtered D U)
  let E := (groupedRead c v B).adjoint.map D
  refine Submodule.span_induction (p := fun (N : Act (words S Q) B A) _ => E * N ∈ T)
    ?_ ?_ ?_ ?_ (e.inside hm)
  · rintro _ ⟨L, R, G, hl, hv, hg, rfl⟩
    unfold E
    rw [← Matrix.mul_assoc, hc.intertwines hr hk hv hg hd]
    exact (cut c k).factor hl hv (filtered_mem _ hg)
  · rw [Matrix.mul_zero]
    exact T.zero_mem
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact T.add_mem hx hy
  intro z x _ hx
  rw [Matrix.mul_smul]
  exact T.smul_mem z hx

def Corrects.filter_fit [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k ≤ q) (e : Fits (cut c k) U (grouping W)) (hd : CommutesOn U e.output D) :
    Fits (cut c k) (filtered D U)
      (grouping (filtered ((compareBlocks c v B).adjoint.map D) W)) where
  input := e.input
  output := e.output
  before := filtered_right e.before D
  after := filtered_left e.after hd
  inside := by
    rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
    change blocks ((compareBlocks c v B).adjoint.map D * M) ∈ _
    rw [blocks_mul, grouped_pull]
    exact hc.filter_terms hr hk e hd (blocks_mem hm)

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

/-!
## The first quantum test need only be stable on a clean mask
-/

section

variable {α : A → Bool} {β : B → Bool} {U : Space Q B A}
    {V : Space (words S Q) B A} {c : Code Q S}
    {W : Space Q (grid B S) (grid A S)}
    {P : Book G S m} {R : Reader G S m}

open Book

variable (l : P.LocalRule (cut c ρ) k) (h : J × Fin m → Bool)

include l in
theorem clean_fit (ha : ∀ j, promote k h j = false) (u : Net G J A B) :
    ∃ e : Fits (cut c ρ) (u.path (promote k h)) (grouping ((P.grow u).path h)),
      ∀ i, e.output i = false := by
  induction u with
  | gate j g =>
    rw [grow, Net.path_index, Net.path, ha j, ite_eq_right (by decide)]
    have hh : tally (h ∘ Prod.mk j) ≤ k := by
      simpa only [promote, decide_eq_false_iff_not, not_lt] using ha j
    exact ⟨Fits.good (l g _ hh), fun _ => rfl⟩
  | thenDo u v hu hv =>
    obtain ⟨a, _⟩ := hu
    obtain ⟨b, hb⟩ := hv
    rw [grow, Net.path, Net.path]
    exact ⟨(b.compose a).restrict (grouping_serial _), hb⟩
  | both u v hu hv =>
    obtain ⟨a, ha'⟩ := hu
    obtain ⟨b, hb⟩ := hv
    rw [grow, Net.path, Net.path, Net.path]
    refine ⟨(a.tensor b).restrict (grouping_parallel _), ?_⟩
    intro i
    cases i with
    | inl i => exact ha' i
    | inr i => exact hb i
  | wires u i o hu =>
    obtain ⟨a, ha'⟩ := hu
    rw [grow, Net.path, Net.path]
    exact ⟨(a.reroute o i).restrict (grouping_route o i), fun j => ha' (o j)⟩

include l in
theorem ready_fit [Nonempty Q] (u : Net G J A B) (D : O → Act Q B B)
    (hd : (∀ z, StableTest (u.path (promote k h)) (D z)) ∨ ∀ j, promote k h j = false) :
    ∃ e : Fits (cut c ρ) (u.path (promote k h)) (grouping ((P.grow u).path h)),
      ∀ z, CommutesOn (u.path (promote k h)) e.output (D z) := by
  rcases hd with hd | hd
  · let e := l.fit (Classical.arbitrary Q) h u
    exact ⟨e, fun z => hd z _ e.after⟩
  obtain ⟨e, he⟩ := clean_fit l h hd u
  refine ⟨e, ?_⟩
  rw [show e.output = Clean B from funext he]
  exact fun _ => commutes_clean _ _

end

section

open SupportedChannel

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m}
    {u : Net G J A B} {w : Terminal G J B} {D : O → Act Q B B} {g : Wire B Q → O}

/-!
## A quantum observable and its physically decoded classical result
-/

structure Observes (w : Terminal G J B) (u : Net G J A B) (a : J → Bool)
    (D : O → Act Q B B) (g : Wire B Q → O) : Prop where
  resolves : ∀ [Fintype O], ∑ z, D z = 1
  ready : (∀ z, StableTest (u.path a) (D z)) ∨ ∀ j, a j = false
  report : ∀ z x, Populated (w.emerge a (filtered (D z) (u.path a))) x →
    ∀ y, Off (a ∘ w.marks) x y → g y = z

theorem initial_test [DecidableEq O] (u : Net G J A B) (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Bool} (ha : ∀ j, a j = false) :
    Observes (Terminal.root G e) u a (test f) f := by
  refine ⟨?_, Or.inr ha, (Terminal.initial u e f ha).report⟩
  intro _
  simpa only [Matrix.mul_one] using test_resolution f (1 : Act Q B B)

theorem Observes.step [Nonempty Q] [Nonempty B]
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : ρ + 1 ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (hd : Consistent R c k ρ)
    {a : J × Fin m → Bool} (hu : Observes w u (Book.promote k a) D g) :
    Observes (w.expand P R) (P.grow u) a
      (fun z => (compareBlocks c v B).adjoint.map (D z)) (g ∘ voted R.vote) := by
  obtain ⟨e, he⟩ := ready_fit hp a u D hu.ready
  refine ⟨?_, Or.inl (fun z => hc.stable_test hr hk e (he z)), ?_⟩
  · intro _
    rw [← map_sum, hu.resolves, pull_one _ (hr.compare_tp _)]
  intro z x hx y hy
  have hf := hc.filter_fit hr (by omega : ρ ≤ q) e (he z)
  obtain ⟨b, hb, ho⟩ := read_panel (v := w) hp hd hf hx hy
  exact hu.report z b hb _ ho

/-!
## Repeated contraction of physical readers at every depth
-/

section

variable [Nonempty S]

theorem Observes.recursive [Nonempty Q] [Nonempty B]
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : ρ + 1 ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (hd : Consistent R c k ρ)
    {a : J → Labels m r} (hu : Observes w u (fun j => Labels.bad k (a j)) D g) :
    Observes (w.compile P R r) (P.compile r u) (flatten m r a)
      (fun z => (repeatedRead c v r B).adjoint.map (D z)) (g ∘ R.ballot r B) := by
  induction r generalizing J A B with
  | zero =>
    have he : (fun z => (repeatedRead c v 0 B).adjoint.map (D z)) = D := by
      funext z
      change (KrausFamily.single (1 : Act Q B B)).adjoint.map (D z) = _
      simp only [KrausFamily.map_apply, KrausFamily.adjoint, KrausFamily.single,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Fintype.sum_unique]
    rw [he]
    exact hu
  | succ r ih =>
    have ht := Observes.step (a := fun j => Labels.bad k (descendants a j)) hc hr hk hp hd hu
    have he (z : O) : (repeatedRead c v (r + 1) B).adjoint.map (D z) =
        (repeatedRead c v r (grid B S)).adjoint.map
          ((compareBlocks c v B).adjoint.map (D z)) :=
      pull_comp (repeatedRead c v r (grid B S)) (compareBlocks c v B) _
    rw [funext he]
    exact ih (a := descendants a) ht

theorem sparse_observation [DecidableEq O] [Nonempty Q] [Nonempty B]
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : ρ + 1 ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (hd : Consistent R c k ρ)
    (u : Net G J A B) (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j)) :
    Observes ((Terminal.root G e).compile P R r) (P.compile r u) (flatten m r a)
      (fun z => (repeatedRead c v r B).adjoint.map (test f z)) (f ∘ R.ballot r B) :=
  Observes.recursive (a := a) hc hr hk hp hd (initial_test _ _ _ ha)

end

end

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open SupportedChannel

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m}
    {u : Net G J A B} {w : Terminal G J B} {D : O → Act Q B B} {g : Wire B Q → O}

/-!
## Intertwining physical readout without an ideal classical word decoder
-/

section

variable {h : J → Bool} {M : Act Q B A} {T : Act Q B B}

theorem Observes.selected (hv : Observes w u h D g) (hm : M ∈ u.path h)
    (ht : T ∈ w.directions h) (x : Wire B Q) (a : Wire A Q) (z : O)
    (hn : (T * (D z * M)) x a ≠ 0) : g x = z :=
  hv.report z x ⟨_, Terminal.emerge_mem ht (filtered_mem _ hm), a, hn⟩ x (fun _ _ => rfl)

theorem Observes.intertwines [Finite O] [DecidableEq O]
    (hv : Observes w u h D g) (hm : M ∈ u.path h)
    (ht : T ∈ w.directions h) (z : O) :
    test g z * (T * M) = T * (D z * M) := by
  let : Fintype O := Fintype.ofFinite O
  have he : ∑ i, D i * M = M := by rw [← Matrix.sum_mul, hv.resolves, Matrix.one_mul]
  conv_lhs => rw [← he, Matrix.mul_sum, Matrix.mul_sum]
  rw [Finset.sum_eq_single z]
  · ext x a
    rw [test, Matrix.diagonal_mul]
    by_cases he : (T * (D z * M)) x a = 0
    · rw [he, mul_zero]
    rw [hv.selected hm ht _ _ _ he, ite_eq_left rfl, one_mul]
  · intro y _ hy
    ext x a
    rw [test, Matrix.diagonal_mul, Matrix.zero_apply]
    by_cases he : (T * (D y * M)) x a = 0
    · rw [he, mul_zero]
    rw [hv.selected hm ht _ _ _ he, ite_eq_right hy, zero_mul]
  simp

end

/-!
## The physical report tests agree on a complete tail at the actual cut
-/

section

variable [Finite O] [DecidableEq O] {h : J → Bool}
    {M : Act Q B A} {L : Pull Q B B}

theorem Observes.pull (hv : Observes w u h D g) (hm : M ∈ u.path h)
    (hl : L ∈ cross (w.directions h)) (z : O) :
    L (test g z) * M = L 1 * (D z * M) := by
  refine Submodule.span_induction
    (p := fun (R : Pull Q B B) _ => R (test g z) * M = R 1 * (D z * M)) ?_ ?_ ?_ ?_ hl
  · rintro _ ⟨T, _, V, hv', rfl⟩
    simp only [sandwich_apply, Matrix.mul_assoc, Matrix.one_mul, hv.intertwines hm hv']
  · simp
  · intro X Y _ _ hx hy
    rw [LinearMap.add_apply, LinearMap.add_apply, Matrix.add_mul, Matrix.add_mul, hx, hy]
  · intro a X _ hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Matrix.smul_mul, Matrix.smul_mul, hx]

theorem Observes.pull_complete (hv : Observes w u h D g)
    (hl : L ∈ cross (w.directions h)) (ht : L 1 = 1)
    {K : Pull Q A B} (hk : K ∈ cross (u.path h)) (z : O) :
    K (L (test g z)) = K (D z) := by
  refine Submodule.span_induction
    (p := fun (R : Pull Q A B) _ => R (L (test g z)) = R (D z)) ?_ ?_ ?_ ?_ hk
  · rintro _ ⟨T, _, V, hv', rfl⟩
    rw [sandwich_apply, sandwich_apply, Matrix.mul_assoc, Matrix.mul_assoc, hv.pull hv' hl,
      ht, Matrix.one_mul]
  · rfl
  · intro X Y _ _ hx hy
    rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  · intro a X _ hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hx]

end

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

section

open SupportedChannel

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m}
    {u : Net G J A B} {w : Terminal G J B} {D : O → Act Q B B} {g : Wire B Q → O}

/-!
## Good joint fault paths with physical voting through every level
-/

section

variable [Nonempty S] [Finite O] [DecidableEq O] {C : Companion G}

theorem Corrects.sparse_joint [Nonempty Q] [Nonempty B]
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : ρ + 1 ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (hd : Consistent R c k ρ)
    (hc' : P.Aligned C) {u : Net G J start B} (hu : Completed C u)
    (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j)) :
    let w := (Terminal.root G e).compile P R r
    let b := P.compile r u
    ∀ (ht : (w.finish b).Timed) (d : (w.timeline b ht).Noise (flatten m r a)),
      born (f ∘ R.ballot r B) (((w.timeline b ht).operate (flatten m r a) d).map 1) =
        u.expected f := by
  intro w b ht d
  obtain ⟨K, T, hK, hT, hK', hT', he⟩ := w.timeline_cut b ht _ d
  have hw := sparse_observation hc hr hk hp hd u e f ha
  funext z
  rw [he, born, Net.expected, born, trace_dual, trace_dual, pull_comp,
    hw.pull_complete hT' (pull_one _ hT) (b.response_le _ hK'),
    hc.mixed_mass hr (by omega : ρ ≤ q) hp hc' hu ha hK',
    pull_one _ hK, region_identity, one_mul]

end

/-!
## Exact output for arbitrary local replacements on good paths
-/

section

variable [Finite O] [DecidableEq O] {h : J → Bool}

theorem Observes.replaced (hw : Observes w u h D g)
    (d : Hardware G J) (z : O) :
    ((w.finish u).run h d).adjoint.map (test g z) = (u.run h d).adjoint.map (D z) := by
  have hf := cross_pull (u.run h d) (u.run_mem h d)
  rcases w with ⟨_ | t, e⟩
  · exact hw.pull_complete (L := .id) (by
      rw [← sandwich_one]
      have hi : (1 : Act Q B B) ∈ Submodule.span ℂ {(1 : Act Q B B)} :=
        Submodule.subset_span (Set.mem_singleton _)
      exact cross_mem hi hi) rfl hf z
  change ((t.run h d).comp (u.run h d)).adjoint.map (test g z) = _
  rw [pull_comp]
  exact hw.pull_complete (cross_pull (t.run h d) (t.run_mem h d)) (pull_one _ (t.run_tp h d)) hf z

variable [Nonempty S] {C : Companion G}

theorem Corrects.sparse_replaced [Nonempty Q] [Nonempty B]
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : ρ + 1 ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (hd : Consistent R c k ρ)
    {u : Net G J start B} (hu : Completed C u) (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j)) (d : Hardware G (sites m r J)) :
    let w := (Terminal.root G e).compile P R r
    let b := P.compile r u
    born (f ∘ R.ballot r B) (((w.finish b).run (flatten m r a) d).map 1) = u.expected f := by
  intro w b
  have hw := sparse_observation hc hr hk hp hd u e f ha
  have he := hc.replaced_channel hr (by omega : ρ ≤ q) hp hu ha d
  funext z
  rw [born, Net.expected, born, ← he, decodedRun, KrausFamily.map_comp,
    KrausFamily.map_comp, repeated_closed, ← KrausFamily.map_comp, trace_dual,
    trace_dual, pull_comp, hw.replaced]
  rfl

end

end

section

open PhysicalClock Release

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m} {D : Companion G}

/-!
## Bounding the signed expansion of the entire circuit including the reader
-/

section

variable [Nonempty S] [Nonempty Q] [Nonempty B]
    [Fintype J] [DecidableEq J] [DecidableEq O]

open SignedClock

theorem Corrects.masked [Finite O] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : ρ + 1 ≤ q) (hp : P.LocalRule (cut c ρ) k) (hv : Consistent R c k ρ)
    (u : Net G J start B) (hu : Completed D (front u))
    (f : Wire B Q → O) (d : Hardware G (Occurrence P R r u))
    (F : Finset (Occurrence P R r u)) (hg : coarse (locate P R r u) k F = ∅) :
    (physical P R r u).reports d 1 (f ∘ R.ballot r B) (mask (fun _ => .actual) F) =
      u.expected f := by
  rw [Net.reports, masked_run, ← Release.expected u]
  exact hc.sparse_replaced hr hb hp hv hu (leaf J B) f ((classified _).mp hg) _

theorem Corrects.coherent_error [Fintype O] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : ρ + 1 ≤ q) (hp : P.LocalRule (cut c ρ) k) (hv : Consistent R c k ρ)
    (hk : 0 < k) (u : Net G J start B) (hu : Completed D (front u))
    (hn : (executed P R r u).events.Nodup) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P R r u)) (hd : d.Close (limit m)) :
    statDist (measured P R r u f d) (u.expected f) ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card (J ⊕ B) - 1) := by
  refine Net.noisy_error (locate P R r u) (once P R r u) hk (physical P R r u)
    (physical_numbered P R hn).once d hd 1 ?_ _ (u.expected f)
    (hc.masked hr hb hp hv u hu f d)
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef Matrix.PosSemidef.one,
    region_identity, Complex.one_re]

end

section

variable [Nonempty S] [Nonempty Q] [Nonempty B]
    [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O] {p : ℕ}

/-!
## Local coherent threshold with the code's own quantum reader
-/

section

open SignedClock

theorem Corrects.coherent (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : ρ + 1 ≤ q) (hl : P.LocalRule (cut c ρ) k) (hv : Consistent R c k ρ)
    (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (volume u) ε
    Cost P R w p k (min (ε / 2) (1 / 2)) r u ∧
      (physical P R r u).Numbered ∧ (physical P R r u).Timed ∧
      Coherent P R r u f (limit m) ε := by
  intro r
  have ho := Release.cost P R hs hw hp hm hk (min (ε / 2) (1 / 2)) u hn ht
  refine ⟨ho, physical_numbered P R ho.once, (physical_resources P R r u).2.2.2.mpr ho.timed, ?_⟩
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ Matrix.PosSemidef.one ?_ _, ?_⟩
  · rw [region_identity, Complex.one_re]
  refine (hc.coherent_error hr hb hl hv hk u hu ho.once f d (hd.mono hη.le)).trans ?_
  rw [← volume_eq u hn]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk hε) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith)

end

/-!
## End-to-end stochastic accuracy and cost with the code's own quantum reader
-/

theorem Corrects.stochastic (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb₁ : ρ + 1 ≤ q) (hp : P.LocalRule (cut c ρ) k) (hv : Consistent R c k ρ)
    (ha : P.Aligned D) (hs : P.Schedule w p)
    (hw : 1 ≤ w) (hb : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k (volume u) ε
    ∃ ho : Cost P R w p k ε r u,
      Fintype.card (Occurrence P R r u) = (executed P R r u).events.length ∧
      Accuracy P R r u ho.timed f (cap m k) ε := by
  intro r
  have ho := Release.cost P R hs hw hb hm hk ε u hn ht
  refine ⟨ho, Release.count P R ho.once, ?_⟩
  intro Ω _ law hq d
  let out := fun x : Finset (Occurrence P R r u) × Ω =>
    conditional P R r u ho.timed f x.1 (d x.1 x.2)
  have hd (x) : IsProbDist (out x) := conditional_dist P R _ _ _ _ _ _
  have he (x : Finset (Occurrence P R r u) × Ω) (hx : coarse (locate P R r u) k x.1 = ∅) :
      out x = u.expected f := by
    rw [← Release.expected u]
    exact hc.sparse_joint hr hb₁ hp hv ha hu (leaf J B) f ((classified _).mp hx) ho.timed _
  have hh : ∀ i, law.rates i ≤ cap m k ^ 1 := by simpa only [pow_one] using hq
  refine ⟨mix_isProbDist law out hd, ?_⟩
  refine (mix_le law _ k (once P R r u) (cap_pos _ _).le (cap_le_one _ _) hh out hd
    (u.expected_dist f) he).trans ?_
  rw [← volume_eq u hn]
  exact bound_at_depth _ _ hk hε

end

end

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

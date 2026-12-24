/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Threshold

/-!
# Simultaneous replacements at one time

The linear space of simultaneous faulty transitions, its behaviour under grouping of wires, and its
comparison with the clean circuit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

/-!
## A linear comparison space for simultaneous faulty transitions

A hit may disturb every input and output of a gate. This admits
faults inside the implementation of a rectangular channel, including
a fault before an intended discard. Only clean transitions are
restricted to a multiple of their designated pullback.
-/

theorem cross_all (M : Pull Q A B) : M ∈ cross (⊤ : Space Q B A) := by
  have he : M = ∑ a, ∑ b, ∑ x, ∑ y,
      M (Matrix.single a b 1) x y • sandwich (Matrix.single a x 1) (Matrix.single b y 1) := by
    apply LinearMap.ext
    intro T
    ext i j
    rw [pull_entries]
    simp only [LinearMap.sum_apply, Matrix.sum_apply]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have hs (x y : Wire A Q) :
        sandwich (Matrix.single a x 1) (Matrix.single b y 1) T i j =
          if x = i ∧ y = j then T a b else 0 := by
      simp [sandwich_apply, Matrix.mul_apply, Matrix.single_apply, ite_and]
      split_ifs <;> rfl
    simp [LinearMap.smul_apply, Matrix.smul_apply, hs, ite_and, mul_comm]
  rw [he]
  refine Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => ?_
  exact Submodule.smul_mem _ _ (cross_mem Submodule.mem_top Submodule.mem_top)

namespace Net

def full (d : Hardware G J) (h : J → Bool) :
    {A B : Ports} → Net G J A B → PullSpace Q A B
  | _, _, .gate j g =>
    if h j then ⊤ else Submodule.span ℂ {(d.replace j g).adjoint.map}
  | _, _, .thenDo u v => paired cascade (full d h u) (full d h v)
  | _, _, .both u v => paired weaving (full d h u) (full d h v)
  | _, _, .wires u i o => (full d h u).map (realign i o)

variable {h : J → Bool} {u : Net G J A B} {L : Pull Q A B} {d : Hardware G J}

theorem full_seq {v : Net G J B C} {R : Pull Q B C}
    (hl : L ∈ u.full d h) (hr : R ∈ v.full d h) : L.comp R ∈ (u.thenDo v).full d h :=
  paired_mem cascade hl hr

theorem cut_full {v : Net G J B C} {d : Hardware G J} {h : J → Bool} {K : Pull Q A B}
    {u : Net G J A B} {M : Pull Q A C}
    (hm : (K, M) ∈ cutPairs (u.full d h) (v.full d h)) :
    K ∈ u.full d h ∧ M ∈ (u.thenDo v).full d h := by
  have hh : cutPairs (u.full d h) (v.full d h) ≤
      (u.full d h).prod ((u.thenDo v).full d h) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨L, hl, R, hr, _, rfl⟩
    exact ⟨hl, full_seq hl hr⟩
  exact hh hm

theorem full_both {v : Net G J C D} {R : Pull Q C D}
    (hl : L ∈ u.full d h) (hr : R ∈ v.full d h) : pullPair L R ∈ (u.both v).full d h :=
  paired_mem weaving hl hr

theorem full_wires (i : C ≃ A) (o : D ≃ B) (hl : L ∈ u.full d h) :
    realign i o L ∈ (u.wires i o).full d h := ⟨_, hl, rfl⟩

theorem full_le (h : J → Bool) (u : Net G J A B) :
    u.full (G.intact J) h ≤ cross (u.path h) := by
  induction u with
  | gate j g =>
    rw [full, path]
    split
    · exact fun L _ => cross_all L
    apply Submodule.span_le.mpr
    rintro _ rfl
    exact cross_pull _ (fun i => Submodule.subset_span ⟨i, rfl⟩)
  | thenDo u v hu hv => exact paired_le fun _ hl _ hr => cross_comp (hu hl) (hv hr)
  | both u v hu hv => exact paired_le fun _ hl _ hr => cross_both (hu hl) (hv hr)
  | wires u i o hu =>
    rintro _ ⟨L, hl, rfl⟩
    exact cross_wires i o (hu hl)

end Net

/-!
## Temporal cuts of the replacement space

Tensor interchanges are identities of linear maps. They permit
correlation across the simultaneous gates in a layer.
-/

namespace Reorders

variable {u v : Net G J A B}

theorem assoc_full (d : Hardware G J) (a : J → Bool) (u : Net G J A B) (v : Net G J B C)
    (w : Net G J C D) :
    (u.thenDo (v.thenDo w)).full d a ≤ ((u.thenDo v).thenDo w).full d a := by
  refine paired_le fun L hl R hr => ?_
  let W := ((u.thenDo v).thenDo w).full d a
  have he : (v.thenDo w).full d a ≤ W.comap (cascade L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact Net.full_seq (Net.full_seq hl hm) hn
  exact he hr

theorem swap_full (d : Hardware G J) (a : J → Bool) (u : Net G J A B)
    (v : Net G J B C) (w : Net G J D E) (z : Net G J E F) :
    ((u.both w).thenDo (v.both z)).full d a ≤ ((u.thenDo v).both (w.thenDo z)).full d a := by
  refine paired_le fun L hl R hr => ?_
  refine paired_of_span (f := cascade) ?_ hl hr
  rintro _ ⟨M, hm, N, hn, rfl⟩ _ ⟨X, hx, Y, hy, rfl⟩
  change (pullPair M N).comp (pullPair X Y) ∈ _
  rw [← pullPair_comp]
  exact Net.full_both (Net.full_seq hm hx) (Net.full_seq hn hy)

theorem full (h : Reorders u v) (d : Hardware G J) (a : J → Bool) : v.full d a ≤ u.full d a := by
  induction h with
  | refl => exact le_rfl
  | trans _ _ f g => exact g.trans f
  | seq _ _ f g =>
    exact paired_le fun _ hl _ hr => Net.full_seq (f hl) (g hr)
  | par _ _ f g =>
    exact paired_le fun _ hl _ hr => Net.full_both (f hl) (g hr)
  | ports _ i o f =>
    rintro _ ⟨L, hl, rfl⟩
    exact Net.full_wires i o (f hl)
  | assoc u v w => exact assoc_full d a u v w
  | swap u v w z _ _ => exact swap_full d a u v w z
  | spread u v i o =>
    refine paired_le ?_
    rintro _ ⟨M, hm, rfl⟩ _ ⟨N, hn, rfl⟩
    change (realign i (Equiv.refl _) M).comp (realign (Equiv.refl _) o N) ∈ _
    rw [← realign_comp]
    exact Net.full_wires i o (Net.full_seq hm hn)

end Reorders

namespace Net

theorem full_widen {d e : Hardware G J} {h k : J → Bool}
    (hl : ∀ j, k j = false → h j = false)
    (he : ∀ j, k j = false → ∀ g, (d.replace j g).adjoint.map = (e.replace j g).adjoint.map)
    (u : Net G J A B) : u.full d h ≤ u.full e k := by
  induction u with
  | gate j g =>
    rw [full, full]
    cases hk : k j
    · rw [hl j hk, he j hk]
    exact le_top
  | thenDo u v hu hv => exact paired_le fun _ hm _ hn => full_seq (hu hm) (hv hn)
  | both u v hu hv => exact paired_le fun _ hm _ hn => full_both (hu hm) (hv hn)
  | wires u i o hu =>
    rintro _ ⟨M, hm, rfl⟩
    exact full_wires i o (hu hm)

theorem full_ideal (h : J → Bool) (u : Net G J A B) :
    u.ideal.adjoint.map ∈ u.full (G.intact J) h := by
  induction u with
  | gate j g =>
    rw [full]
    split
    · exact Submodule.mem_top
    exact Submodule.subset_span rfl
  | thenDo u v hu hv =>
    have he : (v.ideal.comp u.ideal).adjoint.map = u.ideal.adjoint.map.comp v.ideal.adjoint.map :=
      LinearMap.ext (pull_comp _ _)
    exact he.symm ▸ full_seq hu hv
  | both u v hu hv =>
    rw [← show tensorDevice u.ideal v.ideal = (u.both v).ideal from rfl, ← pullPair_pull]
    exact full_both hu hv
  | wires u i o hu =>
    rw [← show u.ideal.reindex (move Q i) (move Q o) = (u.wires i o).ideal from rfl,
      ← realign_pull]
    exact full_wires i o hu

theorem full_powered (d : Hardware G J) (h : J → Bool) (u : Net G J A B) :
    (u.run (fun _ => true) d).adjoint.map ∈ u.full d h := by
  induction u with
  | gate j g =>
    rw [full]
    split
    · exact Submodule.mem_top
    exact Submodule.subset_span rfl
  | thenDo u v hu hv =>
    have he : ((v.run (fun _ => true) d).comp (u.run (fun _ => true) d)).adjoint.map =
        (u.run (fun _ => true) d).adjoint.map.comp (v.run (fun _ => true) d).adjoint.map :=
      LinearMap.ext (pull_comp _ _)
    exact he.symm ▸ full_seq hu hv
  | both u v hu hv =>
    rw [run, ← pullPair_pull]
    exact full_both hu hv
  | wires u i o hu =>
    rw [run, ← realign_pull]
    exact full_wires i o hu

end Net

/-!
## Comparing arbitrary joint replacements with the pure completion

At a damaged discard even the Kraus vectors of the sink may change.
On the extended circuit a linear functional evaluating the new
register at a basis state gives the required lift. Trace preservation
will be needed only for the actual prefix.
-/

section

theorem visible_full_sink (q : Q) (a : J → Bool) (j : J) (g f : G.Symbol)
    (i : G.input g → G.input f) (o : G.output g → G.output f) (he : IsEmpty (G.output g)) :
    (Net.gate (G := G) j g).full (G.intact J) a ≤
      visible i o ((Net.gate (G := G) j f).full (G.intact J) a) := by
  have hn : (G.gate f).adjoint.map ∈ (Net.gate (G := G) j f).full (G.intact J) a :=
    Net.full_ideal a _
  rw [Net.full]
  split
  · rename_i h
    intro L _
    let x : Wire (G.output f) Q := fun _ => q
    let N : Pull Q (G.input f) (G.output f) :=
      { toFun := fun X => X x x • expose i (L 1)
        map_add' := by intros; simp [add_smul]
        map_smul' := by intros; simp [mul_smul] }
    refine visible_mem (N := N) (by simp [Net.full, h]) ?_
    intro M
    obtain ⟨z, hM, hL⟩ := expose_sink o he M
    have ho : N 1 = expose i (L 1) := by
      change (1 : Act Q (G.output f) (G.output f)) x x • expose i (L 1) = _
      rw [Matrix.one_apply_eq, one_smul]
    rw [hM, hL, map_smul, map_smul, map_smul, ho]
  apply Submodule.span_le.mpr
  rintro _ rfl
  exact visible_post_sink i o he (G.gate g) (G.complete g) (G.gate f) (G.complete f) hn LinearMap.id

variable {R : Companion G} {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}

theorem Shadow.full (q : Q) (e : Shadow R i o u v) (a : J → Bool) :
    u.full (G.intact J) a ≤ visible i o (v.full (G.intact J) a) := by
  induction e with
  | same => exact fun _ h => visible_mem h (Tied.refl _)
  | sink j h => exact visible_full_sink q a j _ _ _ _ (R.empty h)
  | thenDo _ _ l n =>
    refine paired_le ?_
    intro M hm N hn
    obtain ⟨_, hL, hM⟩ := l hm
    obtain ⟨_, hR, hN⟩ := n hn
    exact visible_mem (Net.full_seq hL hR) (hM.thenDo hN)
  | both _ _ l n =>
    refine paired_le ?_
    intro M hm N hn
    obtain ⟨_, hL, hM⟩ := l hm
    obtain ⟨_, hR, hN⟩ := n hn
    exact visible_mem (Net.full_both hL hR) (hM.both hN)
  | attach _ w l =>
    intro M hm
    obtain ⟨_, hL, hM⟩ := l hm
    exact visible_mem (Net.full_both hL (w.full_ideal a))
      (hM.attach _ (pull_one _ w.ideal_tp))
  | wires _ j k p q x y l =>
    rintro _ ⟨M, hm, rfl⟩
    obtain ⟨_, hL, hM⟩ := l hm
    exact visible_mem (Net.full_wires p q hL) (hM.wires j k p q x y)
  | reroute _ j k x y l =>
    intro M hm
    obtain ⟨_, hL, hM⟩ := l hm
    exact visible_mem (Net.full_wires j k hL) (hM.reroute j k x y)

variable {T : Ports} (a : Adapter Q T)

def Companion.guard (R : Companion G) : Companion (G.guard a) where
  paired := R.paired
  empty := R.empty

theorem Shadow.guard (h : Shadow R i o u v) :
    Shadow (R.guard a) i o (u.guard a) (v.guard a) := by
  induction h with
  | same => exact Shadow.same _
  | sink j h => exact Shadow.sink j h
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f => exact e.both f
  | attach _ w e => exact e.attach (w.guard a)
  | wires _ j k l m x y e => exact e.wires j k l m x y
  | reroute _ j k x y e => exact e.reroute j k x y

end

/-!
## Compression of both histories of a joint replacement

Each term can have different operators on the two sides. Compression
uses the same decoder index on both, as required for a Kraus sum.
This provides the lift for the noisy prefix including basis preparation.
-/

section

variable {T X Y Z : Ports}

namespace Adapter

variable (a : Adapter Q T)

def lowerPull : Pull T A B →ₗ[ℂ] Pull Q A B where
  toFun L := (a.pack A).adjoint.map.comp (L.comp (a.unpack B).adjoint.map)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem lowerPull_apply (L : Pull T A B) (M : Act Q B B) :
    a.lowerPull L M = (a.pack A).adjoint.map (L ((a.unpack B).adjoint.map M)) := rfl

theorem lowerPull_sandwich (L R : Act T B A) :
    let E := Matrix.basisInclusion (a.inclusion A)
    a.lowerPull (sandwich L R) =
      ∑ i : (a.unpack B).Index, sandwich ((a.unpack B).op i * L * E)
        ((a.unpack B).op i * R * E) := by
  intro E
  apply LinearMap.ext
  intro M
  rw [lowerPull_apply, sandwich_apply]
  change ∑ _ : Unit, Eᴴ * (Lᴴ * (∑ i, ((a.unpack B).op i)ᴴ * M *
    (((a.unpack B).op i)ᴴ)ᴴ) * R) * (Eᴴ)ᴴ = _
  simp only [Fintype.sum_unique, Matrix.conjTranspose_conjTranspose, Matrix.mul_sum,
    Matrix.sum_mul, LinearMap.sum_apply, sandwich_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem lowerPull_path (u : Net G J A B) (h : J → Bool) :
    cross ((u.guard a).path h) ≤ (cross (u.path h)).comap a.lowerPull := by
  apply Submodule.span_le.mpr
  rintro _ ⟨L, hl, R, hr, rfl⟩
  change a.lowerPull (sandwich L R) ∈ cross (u.path h)
  rw [a.lowerPull_sandwich]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hh (M : Act T B A) (hm : M ∈ (u.guard a).path h) :
      (a.unpack B).op i * M * Matrix.basisInclusion (a.inclusion A) ∈ u.path h := by
    rw [a.inclusion_bank]
    exact (a.fit u h).remove (L := fun b => a.decoder.op (i b))
      (fun _ => ⟨_, rfl⟩) (fun _ => rfl) hm
  exact cross_mem (hh L hl) (hh R hr)

end Adapter

namespace Entrance

variable (a : Adapter Q T) {P : Book G S m} {L : Reader G S m} {D : Companion G}
    [Nonempty S] [Nonempty A] {e : A ↪ J}
    {u : Net G J A B} {v : Net G J A C} {o : B → C} {p : J → Labels m r}

theorem lifted_full (h : Shadow D id o u v) (hp : P.Aligned D)
    {M : Device T (region S r A) (region S r B)}
    (hm : M.adjoint.map ∈ ((compile P L r e u).guard a).full
      ((G.guard a).intact _) (flatten m r p)) :
    Lifted P L r e v o p (a.compress M) := by
  obtain ⟨N, hn, he⟩ :=
    ((compile_shadow h hp e L r).guard a).full (a.embed a.fallback) _ hm
  refine ⟨a.lowerPull N, a.lowerPull_path _ _ (Net.full_le _ _ hn), ?_⟩
  intro X
  rw [a.lowerPull_apply, a.compress_pull, a.unpack_expose, he, expose_id]

end Entrance

end

/-!
## The two parts of a cut run

A run of two consecutive circuits comes with a channel for the first part. The pair of the two lies
in the space `cutPairs`. For memoryless noise the second part is a channel of its own
(`Supports.seq`). With an environment that crosses the cut it is not (`Environment.cut_slice`).
-/

namespace Net

variable {M : Device Q A B} {N : Device Q B C} {u : Net G J A B} {v : Net G J B C}
    {h k : J → Bool} {d e : Hardware G J}

structure Supports (d : Hardware G J) (h : J → Bool) (u : Net G J A B)
    (M : Device Q A B) : Prop where
  tp : M.IsTP
  mem : M.adjoint.map ∈ u.full d h

def Separate (d : Hardware G J) (h : J → Bool) :
    {A B : Ports} → Net G J A B → Device Q A B → Prop
  | _, _, .thenDo u v, M => ∃ X, Supports d h u X ∧
    (X.adjoint.map, M.adjoint.map) ∈ cutPairs (full d h u) (full d h v)
  | _, _, .gate _ _, _ => True
  | _, _, .both _ _, _ => True
  | _, _, .wires _ _ _, _ => True

structure Accounts (d : Hardware G J) (h : J → Bool) (u : Net G J A B)
    (M : Device Q A B) : Prop extends Supports d h u M where
  stages : u.Separate d h M

theorem Supports.seq (hu : u.Supports d h M) (hv : v.Supports d h N) :
    (u.thenDo v).Accounts d h (N.comp M) := by
  have he : (N.comp M).adjoint.map = M.adjoint.map.comp N.adjoint.map :=
    LinearMap.ext (pull_comp _ _)
  refine ⟨⟨hv.tp.comp hu.tp, he.symm ▸ full_seq hu.mem hv.mem⟩, M, hu, ?_⟩
  rw [he]
  exact cut_mem hu.mem hv.mem (pull_one _ hv.tp)

theorem Supports.widen (hu : u.Supports d h M)
    (hl : ∀ j, k j = false → h j = false)
    (he : ∀ j, k j = false → ∀ g, (d.replace j g).adjoint.map = (e.replace j g).adjoint.map) :
    u.Supports e k M := ⟨hu.tp, full_widen hl he _ hu.mem⟩

theorem Accounts.widen (hu : u.Accounts d h M)
    (hl : ∀ j, k j = false → h j = false)
    (he : ∀ j, k j = false → ∀ g, (d.replace j g).adjoint.map = (e.replace j g).adjoint.map) :
    u.Accounts e k M := by
  refine ⟨hu.toSupports.widen hl he, ?_⟩
  cases u with
  | thenDo u v =>
    obtain ⟨X, hx, hm⟩ := hu.stages
    exact ⟨X, hx.widen hl he, cut_mono (full_widen hl he _) (full_widen hl he _) hm⟩
  | _ => exact True.intro

theorem full_index {I : Type} (u : Net G J A B) (e : J → I) (a : I → Bool) (b : J → Bool)
    (he : ∀ j ∈ u.events, a (e j) = b j) :
    (u.index e).full (G.intact _) a = u.full (G.intact _) b := by
  induction u with
  | gate j g => rw [index, full, full, he j (by simp [events])]; rfl
  | thenDo u v ih jh | both u v ih jh =>
    rw [index, full, full, ih (fun j hj => he j (by simp [events, hj])),
      jh (fun j hj => he j (by simp [events, hj]))]
  | wires u i o ih => rw [index, full, full, ih he]

theorem index_accounts (u : Net G J A B) (i : J → O) (a : O → Bool) (b : J → Bool)
    (he : ∀ j ∈ u.events, a (i j) = b j)
    (hu : (u.index i).Accounts (G.intact O) a M) : u.Accounts (G.intact J) b M := by
  refine ⟨⟨hu.tp, by rw [← full_index u i a b he]; exact hu.mem⟩, ?_⟩
  cases u with
  | thenDo u v =>
    obtain ⟨X, hx, hm⟩ := hu.stages
    have hu' := full_index u i a b fun j hj => he j (by simp [events, hj])
    have hv' := full_index v i a b fun j hj => he j (by simp [events, hj])
    refine ⟨X, ⟨hx.tp, hu' ▸ hx.mem⟩, ?_⟩
    rw [← hu', ← hv']
    exact hm
  | _ => exact True.intro

end Net

/-!
## Sparse joint replacements with arbitrary leakage

The computation and its physical readout meet at a trace preserving
cut. Every struck transition can suffer a general replacement. The
comparison uses precisely the flags supplied at the physical ports.
-/

section

variable {T X Y Z : Ports}

open SupportedChannel

variable [Finite O] [DecidableEq O]

theorem Terminal.full_before {v : Terminal G J B} {u w : Net G J A B}
    {f g : Wire B Q → O} {h : J → Bool}
    (hv : v.Records u h f g) (hu : w.path h ≤ serial (u.path h) ⊤)
    {M : Device Q A B} (hm : (v.finish w).Accounts (G.intact J) h M) (X : Act Q A A) :
    ∃ K, w.Supports (G.intact J) h K ∧ born g (M.map X) = born f (K.map X) := by
  rcases v with ⟨_ | t, e⟩
  · let D := KrausFamily.single (1 : Act Q B B)
    have he := hv.output_before (K := M) (D := D) hu (w.full_le _ hm.mem)
      (cross_pull D fun _ => Submodule.subset_span (Set.mem_singleton _))
      (Coding.identity_tp _ _) X
    rw [KrausFamily.map_comp, show D = KrausFamily.single (1 : Act Q B B) from rfl,
      KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at he
    exact ⟨M, hm.toSupports, he⟩
  obtain ⟨K, hk, hp⟩ := hm.stages
  exact ⟨K, hk, hv.output_cut hu (cut_mono (w.full_le _) (t.full_le _) hp) X⟩

namespace Entrance

variable (a : Adapter Q T) [Nonempty S] [Nonempty A] [Nonempty B]

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {D : Companion G}

theorem sparse_full (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k)
    (hp : P.Aligned D) {u : Net G J A B} (hu : Completed D u)
    (e : A ↪ J) (o : B ↪ J) (x : Wire A Q) (f : Wire B Q → O)
    {p : J → Labels m r} (ha : ∀ j, Labels.Sparse k (p j))
    {M : Device T (region S r A) (region S r B)} :
    let v := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    ((v.finish b).guard a).Accounts ((G.guard a).intact _) (flatten m r p) M →
      born (f ∘ R.ballot r B ∘ a.output) (M.map (density (a.input (repetition S r x)))) =
        expected u x f := by
  intro v b hm
  obtain ⟨_, _, _, hw, hs⟩ := hu
  have hv := Terminal.sparse l hc hr u o f ha
  have hb := guard_prefix (P := P) (L := L) a r e u (flatten m r p)
  rw [Terminal.guard_finish] at hm
  obtain ⟨K, hk, eq⟩ :=
    Terminal.full_before (hv.guard a) hb hm (density (a.input (repetition S r x)))
  have he := (lifted_full (L := L) (e := e) (p := p) (M := K) a hs hp hk.mem).output
    l hl hw ha (a.compress_tp hk.tp) hs x f
  rw [a.compress_born] at he
  exact eq.trans he

end Entrance

end

/-!
## Preserving joint faults when one letter occupies several wires

Grouping the entire pullback handles arbitrary correlations across
struck registers. The same permutation respects every temporal cut.
-/

section

variable {L : Alphabet (words S Q)}

def gather : Pull Q (grid A S) (grid B S) →ₗ[ℂ] Pull (words S Q) A B where
  toFun M := (rebase (collect A S Q).symm (collect A S Q).symm).comp
    (M.comp (rebase (collect B S Q) (collect B S Q)))
  map_add' _ _ := by simp only [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' _ _ := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

theorem gather_apply (M : Pull Q (grid A S) (grid B S)) (X : Act (words S Q) B B) :
    gather M X = blocks (M (X.submatrix (collect B S Q) (collect B S Q))) := rfl

theorem gather_one (M : Pull Q (grid A S) (grid B S)) :
    gather M 1 = blocks (M 1) := by
  rw [gather_apply, Matrix.submatrix_one_equiv]

theorem gather_pull (M : Device Q (grid A S) (grid B S)) :
    gather M.adjoint.map = (regroup M).adjoint.map := by
  apply LinearMap.ext
  intro X
  exact (pull_reindex M (collect A S Q).symm (collect B S Q).symm
    (X.submatrix (collect B S Q) (collect B S Q))).symm

theorem gather_both (M : Pull Q (grid A S) (grid B S)) (N : Pull Q (grid C S) (grid D S)) :
    gather (realign (splitGrid A C S) (splitGrid B D S) (pullPair M N)) =
      pullPair (gather M) (gather N) := by
  apply pull_ext
  intro X Y
  let U := X.submatrix (collect B S Q) (collect B S Q)
  let V := Y.submatrix (collect D S Q) (collect D S Q)
  rw [gather_apply]
  change blocks (realign _ (splitGrid B D S) (pullPair M N)
    (rename (splitGrid B D S) (splitGrid B D S) (beside U V))) = _
  rw [realign_eq, pullPair_apply, pullPair_apply]
  rfl

theorem gather_cut {U : PullSpace (words S Q) A B} {V : PullSpace (words S Q) B C}
    {K : Pull Q (grid A S) (grid B S)} {M : Pull Q (grid A S) (grid C S)}
    (hm : (K, M) ∈ cutPairs (U.comap gather) (V.comap gather)) :
    (gather K, gather M) ∈ cutPairs U V := by
  refine cut_map gather gather hm fun L hl R hr h₁ => ?_
  refine cut_mem (L := gather L) (R := gather R) hl hr ?_
  rw [gather_one, h₁]
  exact Matrix.submatrix_one_equiv _

namespace Net

theorem unroll_full (h : J → Bool) (u : Net L J A B) :
    u.unroll.full (L.unroll.intact J) h ≤ (u.full (L.intact J) h).comap gather := by
  induction u with
  | gate j g =>
    change (if h j then ⊤ else Submodule.span ℂ {(L.unroll.gate g).adjoint.map}) ≤
      (if h j then (⊤ : PullSpace (words S Q) (L.input g) (L.output g))
        else Submodule.span ℂ {(L.gate g).adjoint.map}).comap gather
    split
    · simp only [Submodule.comap_top]
      exact le_refl (⊤ : PullSpace Q (grid (L.input g) S) (grid (L.output g) S))
    apply Submodule.span_le.mpr
    rintro _ rfl
    change gather (L.unroll.gate g).adjoint.map ∈ Submodule.span ℂ {(L.gate g).adjoint.map}
    exact Submodule.subset_span (Set.mem_singleton_iff.mpr
      (gather_pull (A := L.input g) (B := L.output g) (L.unroll.gate g)))
  | thenDo u v hu hv =>
    exact paired_le fun M hm N hn =>
      full_seq (L := gather M) (R := gather N) (hu hm) (hv hn)
  | both u v hu hv =>
    apply Submodule.map_le_iff_le_comap.mpr
    refine paired_le fun M hm N hn => ?_
    simp only [Submodule.mem_comap]
    change gather (realign _ _ (pullPair M N)) ∈ (u.both v).full (L.intact J) h
    rw [gather_both]
    exact full_both (hu hm) (hv hn)
  | wires u i o hu =>
    rintro _ ⟨M, hm, rfl⟩
    exact full_wires i o (L := gather M) (hu hm)

theorem unroll_supports {h : J → Bool} {u : Net L J A B}
    {M : Device Q (grid A S) (grid B S)} (hu : u.unroll.Supports (L.unroll.intact J) h M) :
    u.Supports (L.intact J) h (regroup M) :=
  ⟨hu.tp.reindex _ _, by rw [← gather_pull]; exact unroll_full _ _ hu.mem⟩

theorem unroll_accounts {h : J → Bool} {u : Net L J A B}
    {M : Device Q (grid A S) (grid B S)} (hu : u.unroll.Accounts (L.unroll.intact J) h M) :
    u.Accounts (L.intact J) h (regroup M) := by
  refine ⟨unroll_supports hu.toSupports, ?_⟩
  cases u with
  | thenDo u v =>
    obtain ⟨X, hx, hm⟩ := hu.stages
    refine ⟨_, unroll_supports hx, ?_⟩
    rw [← gather_pull, ← gather_pull]
    exact gather_cut (cut_mono (unroll_full _ _) (unroll_full _ _) hm)
  | _ => exact True.intro

end Net

end

/-!
## Joint sparse accuracy for the installed register representation

The damaged set lives on the actual occurrence numbers. First collect
digits into registers, then transport both stages back to the address
tree and use the same damage test for correction and readout.
-/

section

variable {T X Y Z : Ports}

open PhysicalClock SupportedChannel

namespace Entrance

variable [Nonempty S] [Nonempty A] [Nonempty B] [DecidableEq J] [Fintype J]
    (P : Book G S m) (L R : Reader G S m)

theorem guard_accounts (a : Adapter Q T) (u : Net G J A B)
    (F : Finset (Occurrence P L R r u)) {M : Device T (region S r A) (region S r B)}
    (hm : ((physical P L R r u).guard a).Accounts ((G.guard a).intact _)
      (fun j => decide (j ∈ F)) M) :
    ((executed P L R r u).guard a).Accounts ((G.guard a).intact _) (flags P L R u F) M := by
  let i := address m r ((J ⊕ A) ⊕ B)
  let b := (addressed P L R r u).enumerate
  let h := flags P L R u F ∘ i.symm
  have he (j) (hj : j ∈ ((addressed P L R r u).guard a).events) :
      decide (b j ∈ F) = h j := by
    rw [Net.guard_events] at hj
    rw [Bool.eq_iff_iff, show h j = flags P L R u F (i.symm j) from rfl, struck]
    rw [show address m r ((J ⊕ A) ⊕ B) (i.symm j) = j from i.apply_symm_apply j]
    conv_rhs => rw [← show (b j).val = j from Net.enumerate_val hj]
    simp
  rw [physical, Net.packed, Net.guard_index] at hm
  have ha := Net.index_accounts _ b _ _ he hm
  rw [addressed, Net.guard_index] at ha
  exact Net.index_accounts _ i _ _ (fun j _ => by simp [h, i]) ha

theorem sparse_digits (a : Adapter Q (words E T))
    [Finite O] [DecidableEq O] {c : Coding Q S} {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k) (hp : P.Aligned D)
    (u : Net G J A B) (hu : Completed D (front u))
    (x : Wire A Q) (f : Wire B Q → O) (F : Finset (Occurrence P L R r u))
    (hg : coarse (locate P L R r u) k F = ∅)
    {N : Device T (grid (region S r A) E) (grid (region S r B) E)}
    (hn : (a.expand (physical P L R r u)).Accounts ((a.gates G).intact _)
      (fun j => decide (j ∈ F)) N) :
    born (f ∘ R.ballot r B ∘ a.read) (N.map (density (a.load (repetition S r x)))) =
      expected u x f := by
  have hm := guard_accounts P L R a u F
    (Net.unroll_accounts (L := G.guard a) (u := (physical P L R r u).guard a) hn)
  change born ((f ∘ R.ballot r B ∘ a.output) ∘ collect (region S r B) E T)
    (N.map (density ((collect (region S r A) E T).symm (a.input (repetition S r x))))) = _
  rw [density_unroll, born_blocks, ← regroup_apply, ← expected_front u]
  exact sparse_full a l hc hl hr hp hu (initial J A B) (final J A B) x f
    ((classified _).mp hg) hm

end Entrance

end

end

end FTQCLean.AharonovBenOr.LevelReduction

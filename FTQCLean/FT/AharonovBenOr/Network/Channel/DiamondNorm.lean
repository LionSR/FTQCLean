/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Links
import FTQCLean.Quantum.Channel.NearIdentity
import QICLean.Algebra.Kronecker.TensorMap
import QICLean.Channel.Dilation.KrausFamilyTraceNorm
import QICLean.Analysis.Norm.KroneckerOperatorNorm

/-!
# Diamond-norm bounds and time slices

Stabilized trace norms of channels, the linear response of a circuit to marked faults, and the
decomposition of a circuit into time slices.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

/-!
## Bilinear spans of channel maps

This construction keeps left and right histories separate. Its
coefficients are complex scalars with no probabilistic interpretation.
-/

section

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]

def paired (f : X →ₗ[ℂ] Y →ₗ[ℂ] Z) (U : Submodule ℂ X) (V : Submodule ℂ Y) :
    Submodule ℂ Z :=
  Submodule.span ℂ {z | ∃ x ∈ U, ∃ y ∈ V, z = f x y}

theorem paired_mem (f : X →ₗ[ℂ] Y →ₗ[ℂ] Z) {U : Submodule ℂ X} {V : Submodule ℂ Y}
    {x : X} {y : Y} (hx : x ∈ U) (hy : y ∈ V) : f x y ∈ paired f U V :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem paired_le {f : X →ₗ[ℂ] Y →ₗ[ℂ] Z} {U : Submodule ℂ X} {V : Submodule ℂ Y}
    {W : Submodule ℂ Z} (h : ∀ x ∈ U, ∀ y ∈ V, f x y ∈ W) : paired f U V ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy)

theorem paired_of_span {f : X →ₗ[ℂ] Y →ₗ[ℂ] Z} {s : Set X} {t : Set Y}
    {W : Submodule ℂ Z} (h : ∀ x ∈ s, ∀ y ∈ t, f x y ∈ W)
    {x : X} {y : Y} (hx : x ∈ Submodule.span ℂ s) (hy : y ∈ Submodule.span ℂ t) :
    f x y ∈ W := by
  have step (u : X) (hu : u ∈ s) : f u y ∈ W := by
    have he : Submodule.span ℂ t ≤ W.comap (f u) :=
      Submodule.span_le.mpr fun v hv => h u hu v hv
    exact he hy
  have hf : Submodule.span ℂ s ≤ W.comap (f.flip y) :=
    Submodule.span_le.mpr fun u hu => step u hu
  exact hf hx

abbrev cascade : Pull Q A B →ₗ[ℂ] Pull Q B C →ₗ[ℂ] Pull Q A C :=
  LinearMap.llcomp ℂ _ _ _

end

/-!
## Rewiring observables

Port changes are invertible. New labels always refer to the same
physical letters on input and on output.
-/

def realign (i : C ≃ A) (o : D ≃ B) : Pull Q A B →ₗ[ℂ] Pull Q C D where
  toFun L := (rebase (move Q i) (move Q i)).comp
    (L.comp (rebase (move Q o.symm) (move Q o.symm)))
  map_add' := by
    intro L R
    simp only [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' := by
    intro z L
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

theorem realign_apply (i : C ≃ A) (o : D ≃ B) (L : Pull Q A B) (M : Act Q D D) :
    realign i o L M = rename i i (L (rename o.symm o.symm M)) := rfl

theorem realign_eq (i : C ≃ A) (o : D ≃ B) (L : Pull Q A B) (M : Act Q B B) :
    realign i o L (rename o o M) = rename i i (L M) := by
  have he : rename o.symm o.symm (rename o o M) = M := move_back o.symm M
  rw [realign_apply, he]

theorem realign_sandwich (i : C ≃ A) (o : D ≃ B) (L R : Act Q B A) :
    realign i o (sandwich L R) = sandwich (rename o i L) (rename o i R) := by
  apply LinearMap.ext
  intro M
  have he : (rename o i L)ᴴ = rename i o Lᴴ := Matrix.conjTranspose_submatrix _ _ _
  rw [← move_back o M, realign_eq, sandwich_apply, sandwich_apply, he,
    rename_mul, rename_mul]

theorem realign_pull (i : C ≃ A) (o : D ≃ B) (L : Device Q A B) :
    realign i o L.adjoint.map = (L.reindex (move Q i) (move Q o)).adjoint.map := by
  apply LinearMap.ext
  intro M
  rw [← move_back o M, realign_eq, pull_move]

theorem realign_comp (i : C ≃ A) (o : D ≃ B) (e : F ≃ E)
    (L : Pull Q A B) (R : Pull Q B E) :
    realign i e (L.comp R) = (realign i o L).comp (realign o e R) := by
  apply LinearMap.ext
  intro M
  rw [← move_back e M, realign_eq, LinearMap.comp_apply, LinearMap.comp_apply, realign_eq,
    realign_eq]

/-!
## Two independent histories of a linear pullback

The path space is used twice. Cross terms from a joint Kraus
operator over several faulty locations are therefore allowed.
-/

section

abbrev PullSpace (Q A B : Ports) := Submodule ℂ (Pull Q A B)

def cross (U : Space Q B A) : PullSpace Q A B :=
  Submodule.span ℂ {T | ∃ L ∈ U, ∃ R ∈ U, T = sandwich L R}

variable {U : Space Q B A} {V : Space Q D C}

theorem cross_mem {L R : Act Q B A} (h : L ∈ U) (k : R ∈ U) : sandwich L R ∈ cross U :=
  Submodule.subset_span ⟨_, h, _, k, rfl⟩

theorem cross_comp {W : Space Q C B} {L : Pull Q A B} {R : Pull Q B C}
    (h : L ∈ cross U) (k : R ∈ cross W) : L.comp R ∈ cross (serial W U) := by
  refine paired_of_span (f := cascade) ?_ h k
  rintro _ ⟨L, hl, R, hr, rfl⟩ _ ⟨M, hm, N, hn, rfl⟩
  change (sandwich L R).comp (sandwich M N) ∈ _
  rw [sandwich_comp]
  exact cross_mem (serial_mem hm hl) (serial_mem hn hr)

theorem cross_both {L : Pull Q A B} {R : Pull Q C D}
    (h : L ∈ cross U) (k : R ∈ cross V) : pullPair L R ∈ cross (parallel U V) := by
  refine paired_of_span (f := weaving) ?_ h k
  rintro _ ⟨L, hl, R, hr, rfl⟩ _ ⟨M, hm, N, hn, rfl⟩
  change pullPair (sandwich L R) (sandwich M N) ∈ _
  rw [pullPair_sandwich]
  exact cross_mem (parallel_mem hl hm) (parallel_mem hr hn)

theorem cross_wires (i : C ≃ A) (o : D ≃ B) {L : Pull Q A B} (h : L ∈ cross U) :
    realign i o L ∈ cross (route o i U) := by
  have he : cross U ≤ (cross (route o i U)).comap (realign i o) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    change realign i o (sandwich M N) ∈ cross (route o i U)
    rw [realign_sandwich]
    exact cross_mem (route_mem o i hm) (route_mem o i hn)
  exact he h

theorem cross_top (K : Device Q A B) (L R : Act Q B B) :
    K.adjoint.map.comp (sandwich L R) ∈ cross (⊤ : Space Q B A) := by
  change cascade.flip (sandwich L R) K.adjoint.map ∈ _
  rw [pull_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  change (sandwich (K.op i) (K.op i)).comp (sandwich L R) ∈ _
  rw [sandwich_comp]
  exact cross_mem Submodule.mem_top Submodule.mem_top

theorem cross_pull (K : Device Q A B) (h : ∀ i, K.op i ∈ U) :
    K.adjoint.map ∈ cross U := by
  rw [pull_sum]
  exact Submodule.sum_mem _ fun i _ => cross_mem (h i) (h i)

end

namespace Net

/-!
## Linear response of a physical circuit to marked faults

Perfect vertices retain the full channel, including their Kraus sums.
A marked vertex permits any left and right operator on its output.
Coefficients across vertices may be arbitrarily correlated.
-/

section

def response (h : J → Bool) : {A B : Ports} → Net G J A B → PullSpace Q A B
  | _, _, .gate j g =>
    if h j then Submodule.span ℂ {T | ∃ L R, T = (G.gate g).adjoint.map.comp (sandwich L R)}
    else Submodule.span ℂ {(G.gate g).adjoint.map}
  | _, _, .thenDo u v => paired cascade (response h u) (response h v)
  | _, _, .both u v => paired weaving (response h u) (response h v)
  | _, _, .wires u i o => (response h u).map (realign i o)

variable {h : J → Bool} {u : Net G J A B} {L : Pull Q A B}

theorem response_hit {j : J} (hj : h j = true) (g : G.Symbol)
    (X Y : Act Q (G.output g) (G.output g)) :
    (G.gate g).adjoint.map.comp (sandwich X Y) ∈ (gate (G := G) j g).response h := by
  rw [response, ite_eq_left hj]
  exact Submodule.subset_span ⟨_, _, rfl⟩

theorem response_seq {v : Net G J B C} {R : Pull Q B C}
    (hl : L ∈ u.response h) (hr : R ∈ v.response h) : L.comp R ∈ (u.thenDo v).response h :=
  paired_mem cascade hl hr

theorem response_both {v : Net G J C D} {R : Pull Q C D}
    (hl : L ∈ u.response h) (hr : R ∈ v.response h) : pullPair L R ∈ (u.both v).response h :=
  paired_mem weaving hl hr

theorem response_wires (i : C ≃ A) (o : D ≃ B) (hl : L ∈ u.response h) :
    realign i o L ∈ (u.wires i o).response h := ⟨_, hl, rfl⟩

theorem response_ideal (h : J → Bool) (u : Net G J A B) :
    u.ideal.adjoint.map ∈ u.response h := by
  induction u with
  | gate j g =>
    change (G.gate g).adjoint.map ∈ _
    by_cases he : h j = true
    · simpa only [sandwich_one, LinearMap.comp_id] using response_hit he g 1 1
    rw [response, ite_eq_right he]
    exact Submodule.subset_span rfl
  | thenDo u v hu hv =>
    have he : (v.ideal.comp u.ideal).adjoint.map = u.ideal.adjoint.map.comp v.ideal.adjoint.map :=
      LinearMap.ext (pull_comp _ _)
    exact he.symm ▸ response_seq hu hv
  | both u v hu hv =>
    rw [← show tensorDevice u.ideal v.ideal = (u.both v).ideal from rfl, ← pullPair_pull]
    exact response_both hu hv
  | wires u i o hu =>
    rw [← show u.ideal.reindex (move Q i) (move Q o) = (u.wires i o).ideal from rfl,
      ← realign_pull]
    exact response_wires i o hu

theorem response_le (h : J → Bool) (u : Net G J A B) : u.response h ≤ cross (u.path h) := by
  induction u with
  | gate j g =>
    rw [response, path]
    split
    · apply Submodule.span_le.mpr
      rintro _ ⟨L, R, rfl⟩
      exact cross_top _ L R
    apply Submodule.span_le.mpr
    rintro _ rfl
    exact cross_pull _ (fun i => Submodule.subset_span ⟨i, rfl⟩)
  | thenDo u v hu hv => exact paired_le fun _ hl _ hr => cross_comp (hu hl) (hv hr)
  | both u v hu hv => exact paired_le fun _ hl _ hr => cross_both (hu hl) (hv hr)
  | wires u i o hu =>
    rintro _ ⟨L, hl, rfl⟩
    exact cross_wires i o (hu hl)

end

/-!
## The output ports of a faulty time slice

The idle on an occupied wire is a genuine vertex. A trace has no
output port on which the post-gate noise of this slice can act.
-/

def struck (h : J → Bool) : {A B : Ports} → Net G J A B → B → Bool
  | _, _, .gate j _ => fun _ => h j
  | _, _, .thenDo _ v => struck h v
  | _, _, .both u v => Sum.elim (struck h u) (struck h v)
  | _, _, .wires u _ o => struck h u ∘ o

theorem ticks_pos (u : Net G J A B) : 0 < u.ticks := by
  induction u with
  | gate _ _ => exact Nat.one_pos
  | thenDo _ _ a _ => exact Nat.add_pos_left a _
  | both _ _ a _ => exact lt_of_lt_of_le a (le_max_left _ _)
  | wires _ _ _ a => exact a

theorem post_product (h : J → Bool) (u : Net G J A B) (ht : u.ticks = 1)
    (X Y : B → Mat Q Q) (hx : ∀ b, u.struck h b = false → X b = 1)
    (hy : ∀ b, u.struck h b = false → Y b = 1) :
    u.ideal.adjoint.map.comp (sandwich (bank X) (bank Y)) ∈ u.response h := by
  induction u with
  | gate j g =>
    by_cases hj : h j = true
    · exact response_hit hj g _ _
    have he := Bool.eq_false_iff.mpr hj
    rw [funext fun i => hx i he, funext fun i => hy i he, bank_one,
      sandwich_one, LinearMap.comp_id]
    exact response_ideal _ _
  | thenDo u v _ _ =>
    rw [ticks] at ht
    have hu := u.ticks_pos
    have hv := v.ticks_pos
    omega
  | both u v hu hv =>
    rw [ticks] at ht
    have ht' := u.ticks_pos
    have ht'' := v.ticks_pos
    have hU := hu (by omega) (fun b => X (.inl b)) (fun b => Y (.inl b))
      (fun b => hx (.inl b)) (fun b => hy (.inl b))
    have hV := hv (by omega) (fun d => X (.inr d)) (fun d => Y (.inr d))
      (fun d => hx (.inr d)) (fun d => hy (.inr d))
    have he := response_both hU hV
    rw [pullPair_comp, pullPair_pull, pullPair_sandwich] at he
    rw [bank_side X, bank_side Y]
    exact he
  | wires u i o hu =>
    have hU := hu ht (X ∘ o.symm) (Y ∘ o.symm)
      (fun b hb => hx _ (by rw [struck, Function.comp_apply, Equiv.apply_symm_apply, hb]))
      (fun b hb => hy _ (by rw [struck, Function.comp_apply, Equiv.apply_symm_apply, hb]))
    have he := response_wires i o hU
    rw [realign_comp i o o, realign_pull, realign_sandwich, rename_bank, rename_bank] at he
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at he
    exact he

end Net

/-!
## Making time slices explicit

The rules are syntactic. They allow reassociation, distribution
of a port change, and synchronization at an equal-time cut. In
particular they cannot insert an idle gate or elide a marked site.
-/

inductive Reorders {Q : Ports} {G : Alphabet Q} {J : Type} :
    {A B : Ports} → Net G J A B → Net G J A B → Prop
  | refl {A B : Ports} (u : Net G J A B) : Reorders u u
  | trans {A B : Ports} {u v w : Net G J A B} (h : Reorders u v) (k : Reorders v w) :
      Reorders u w
  | seq {A B C : Ports} {u v : Net G J A B} {w z : Net G J B C}
      (h : Reorders u v) (k : Reorders w z) : Reorders (u.thenDo w) (v.thenDo z)
  | par {A B C D : Ports} {u v : Net G J A B} {w z : Net G J C D}
      (h : Reorders u v) (k : Reorders w z) : Reorders (u.both w) (v.both z)
  | ports {A B C D : Ports} {u v : Net G J A B} (h : Reorders u v)
      (i : C ≃ A) (o : D ≃ B) : Reorders (u.wires i o) (v.wires i o)
  | assoc {A B C D : Ports} (u : Net G J A B) (v : Net G J B C) (w : Net G J C D) :
      Reorders ((u.thenDo v).thenDo w) (u.thenDo (v.thenDo w))
  | swap {A B C D E F : Ports} (u : Net G J A B) (v : Net G J B C)
      (w : Net G J D E) (z : Net G J E F) (h : u.ticks = w.ticks) (k : v.ticks = z.ticks) :
      Reorders ((u.thenDo v).both (w.thenDo z)) ((u.both w).thenDo (v.both z))
  | spread {A B C D E : Ports} (u : Net G J A B) (v : Net G J B C)
      (i : D ≃ A) (o : E ≃ C) :
      Reorders ((u.thenDo v).wires i o)
        ((u.wires i (Equiv.refl B)).thenDo (v.wires (Equiv.refl B) o))

namespace Reorders

variable {u v : Net G J A B}

theorem ticks (h : Reorders u v) : u.ticks = v.ticks := by
  induction h <;> simp_all only [Net.ticks] <;> omega

theorem space (h : Reorders u v) : v.space ≤ u.space := by
  induction h with
  | refl => exact le_rfl
  | trans _ _ a b => exact b.trans a
  | seq _ _ a b => exact max_le_max a b
  | par _ _ a b => exact Nat.add_le_add a b
  | ports _ _ _ a => exact a
  | assoc => simp only [Net.space, max_assoc, le_refl]
  | swap => simp only [Net.space]; omega
  | spread => exact le_rfl

theorem events (h : Reorders u v) : u.events.Perm v.events := by
  induction h with
  | refl => exact List.Perm.refl _
  | trans _ _ a b => exact a.trans b
  | seq _ _ a b => exact a.append b
  | par _ _ a b => exact a.append b
  | ports _ _ _ e => exact e
  | assoc => simp only [Net.events, List.append_assoc, List.Perm.refl]
  | swap u v w z _ _ =>
    simp only [Net.events, List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | spread => exact List.Perm.refl _

theorem timed (h : Reorders u v) (ht : u.Timed) : v.Timed := by
  induction h with
  | refl => exact ht
  | trans _ _ a b => exact b (a ht)
  | seq _ _ a b => exact ⟨a ht.1, b ht.2⟩
  | par h k a b => exact ⟨a ht.1, b ht.2.1, h.ticks.symm.trans (ht.2.2.trans k.ticks)⟩
  | ports _ _ _ e => exact e ht
  | assoc => exact ⟨ht.1.1, ht.1.2, ht.2⟩
  | swap _ _ _ _ h k => exact ⟨⟨ht.1.1, ht.2.1.1, h⟩, ht.1.2, ht.2.1.2, k⟩
  | spread => exact ht

end Reorders

/-!
## Pullbacks follow the clock

The interchange law is applied to arbitrary pairs of linear
maps. Thus a joint error term crossing a parallel cut can be
expanded before returning to the original circuit syntax.
-/

namespace Reorders

variable {u v : Net G J A B}

theorem assoc_response (a : J → Bool) (u : Net G J A B) (v : Net G J B C) (w : Net G J C D) :
    (u.thenDo (v.thenDo w)).response a ≤ ((u.thenDo v).thenDo w).response a := by
  refine paired_le fun L hl R hr => ?_
  let W := ((u.thenDo v).thenDo w).response a
  have he : (v.thenDo w).response a ≤ W.comap (cascade L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact Net.response_seq (Net.response_seq hl hm) hn
  exact he hr

theorem swap_response (a : J → Bool) (u : Net G J A B) (v : Net G J B C)
    (w : Net G J D E) (z : Net G J E F) :
    ((u.both w).thenDo (v.both z)).response a ≤ ((u.thenDo v).both (w.thenDo z)).response a := by
  refine paired_le fun L hl R hr => ?_
  refine paired_of_span (f := cascade) ?_ hl hr
  rintro _ ⟨M, hm, N, hn, rfl⟩ _ ⟨X, hx, Y, hy, rfl⟩
  change (pullPair M N).comp (pullPair X Y) ∈ _
  rw [← pullPair_comp]
  exact Net.response_both (Net.response_seq hm hx) (Net.response_seq hn hy)

theorem response (h : Reorders u v) (a : J → Bool) : v.response a ≤ u.response a := by
  induction h with
  | refl => exact le_rfl
  | trans _ _ f g => exact g.trans f
  | seq _ _ f g =>
    exact paired_le fun _ hl _ hr => Net.response_seq (f hl) (g hr)
  | par _ _ f g =>
    exact paired_le fun _ hl _ hr => Net.response_both (f hl) (g hr)
  | ports _ i o f =>
    rintro _ ⟨L, hl, rfl⟩
    exact Net.response_wires i o (f hl)
  | assoc u v w => exact assoc_response a u v w
  | swap u v w z _ _ => exact swap_response a u v w z
  | spread u v i o =>
    refine paired_le ?_
    rintro _ ⟨M, hm, rfl⟩ _ ⟨N, hn, rfl⟩
    change (realign i (Equiv.refl _) M).comp (realign (Equiv.refl _) o N) ∈ _
    rw [← realign_comp]
    exact Net.response_wires i o (Net.response_seq hm hn)

end Reorders

/-!
## The noiseless circuit is unchanged by synchronization

The comparison on dual maps is exact, even on observations
outside the subalgebra of classical report events.
-/

theorem Net.ideal_seq (u : Net G J A B) (v : Net G J B C) :
    (u.thenDo v).ideal.adjoint.map = u.ideal.adjoint.map.comp v.ideal.adjoint.map :=
  LinearMap.ext (pull_comp _ _)

theorem Net.ideal_par (u : Net G J A B) (v : Net G J C D) :
    (u.both v).ideal.adjoint.map = pullPair u.ideal.adjoint.map v.ideal.adjoint.map :=
  (pullPair_pull _ _).symm

theorem Net.ideal_ports (u : Net G J A B) (i : C ≃ A) (o : D ≃ B) :
    (u.wires i o).ideal.adjoint.map = realign i o u.ideal.adjoint.map :=
  (realign_pull _ _ _).symm

theorem Reorders.ideal {u v : Net G J A B} (h : Reorders u v) :
    u.ideal.adjoint.map = v.ideal.adjoint.map := by
  induction h with
  | refl => rfl
  | trans _ _ a b => exact a.trans b
  | seq _ _ a b => rw [Net.ideal_seq, Net.ideal_seq, a, b]
  | par _ _ a b => rw [Net.ideal_par, Net.ideal_par, a, b]
  | ports _ _ _ a => rw [Net.ideal_ports, Net.ideal_ports, a]
  | assoc => simp only [Net.ideal_seq, LinearMap.comp_assoc]
  | swap => simp only [Net.ideal_seq, Net.ideal_par, pullPair_comp]
  | spread =>
    simp only [Net.ideal_seq, Net.ideal_ports]
    exact realign_comp _ _ _ _ _

/-!
## Extracting a sequence of layers without padding

Each extraction peels precisely one physical tick from every
live branch. No names, ticks or new symbols are supplied by the user.
-/

theorem Net.peel (u : Net G J A B) (ht : u.Timed) (hn : 1 < u.ticks) :
    ∃ C : Ports, ∃ s : Net G J A C, ∃ t : Net G J C B, s.ticks = 1 ∧ Reorders u (s.thenDo t) := by
  induction u with
  | gate => exact (lt_irrefl 1 hn).elim
  | thenDo u v hu _ =>
    by_cases he : u.ticks = 1
    · exact ⟨_, u, v, he, .refl _⟩
    have hp := u.ticks_pos
    obtain ⟨_, s, t, hs, hr⟩ := hu ht.1 (by omega)
    exact ⟨_, s, t.thenDo v, hs, (hr.seq (.refl v)).trans (.assoc _ _ _)⟩
  | both u v hu hv =>
    rw [ticks] at hn
    have he := ht.2.2
    obtain ⟨_, a, b, ha, h⟩ := hu ht.1 (by omega)
    obtain ⟨_, c, d, hc, k⟩ := hv ht.2.1 (by omega)
    have hb : b.ticks = d.ticks := by
      rw [h.ticks, k.ticks, ticks, ticks, ha, hc] at he
      omega
    exact ⟨_, a.both c, b.both d, by rw [ticks, ha, hc, max_self],
      (h.par k).trans (.swap _ _ _ _ (ha.trans hc.symm) hb)⟩
  | wires u i o hu =>
    obtain ⟨C, s, t, hs, h⟩ := hu ht hn
    exact ⟨_, s.wires i (Equiv.refl C), t.wires (Equiv.refl C) o, hs,
      (h.ports i o).trans (.spread _ _ _ _)⟩

inductive Rows (G : Alphabet Q) (J : Type) : Ports → Ports → Type 1
  | last {A B : Ports} (s : Net G J A B) (ht : s.ticks = 1) : Rows G J A B
  | cons {A B C : Ports} (s : Net G J A B) (ht : s.ticks = 1) (t : Rows G J B C) :
      Rows G J A C

def Rows.net : {A B : Ports} → Rows G J A B → Net G J A B
  | _, _, .last s _ => s
  | _, _, .cons s _ t => s.thenDo t.net

theorem Net.stages (u : Net G J A B) (ht : u.Timed) : ∃ t : Rows G J A B, Reorders u t.net := by
  suffices ∀ n, u.ticks ≤ n → ∃ t : Rows G J A B, Reorders u t.net from this _ le_rfl
  intro n
  induction n generalizing A B with
  | zero => exact fun h => (not_lt_of_ge h u.ticks_pos).elim
  | succ n ih =>
    intro hn
    by_cases he : u.ticks = 1
    · exact ⟨.last u he, .refl _⟩
    have hp := u.ticks_pos
    obtain ⟨_, a, b, ha, h⟩ := u.peel ht (by omega)
    rw [h.ticks, ticks, ha] at hn
    obtain ⟨t, k⟩ := ih b (h.timed ht).2 (by omega)
    exact ⟨.cons a ha t, h.trans ((Reorders.refl a).seq k)⟩

def Net.timeline (u : Net G J A B) (ht : u.Timed) : Rows G J A B := (u.stages ht).choose

theorem Net.timeline_spec (u : Net G J A B) (ht : u.Timed) : Reorders u (u.timeline ht).net :=
  (u.stages ht).choose_spec

end

section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

variable {q a b : ℝ}

/-!
## Upper bounds for the diamond norm

`Diamond L q` says that the diamond norm `IndependentNoise.diamondNorm` of `L` is at most `q`.
The lemmas are its triangle inequality, submultiplicativity and invariance, in the form
in which bounds are added and multiplied along a circuit.
-/

section

abbrev Process (X Y : Type) := Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ

/-- The diamond norm of `L` is at most `q`. -/
def Diamond [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (L : Process X Y) (q : ℝ) : Prop :=
  IndependentNoise.diamondNorm L ≤ q

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {L : Process X Y}

theorem Diamond.nonneg (h : Diamond L q) : 0 ≤ q :=
  (IndependentNoise.diamondNorm_nonneg L).trans h

/-- The bound with any reference system. -/
theorem Diamond.test (h : Diamond L q) (R : Type) [Fintype R] [DecidableEq R]
    (M : Matrix (X × R) (X × R) ℂ) :
    rectangularTraceNorm (tensorMapIdLM L M) ≤ q * rectangularTraceNorm M :=
  (IndependentNoise.rectangularTraceNorm_blockExt_le L M).trans
    (mul_le_mul_of_nonneg_right h (rectangularTraceNorm_nonneg M))

theorem Diamond.of_tests (hq : 0 ≤ q)
    (h : ∀ (R : Type) [Fintype R] [DecidableEq R] (M : Matrix (X × R) (X × R) ℂ),
      rectangularTraceNorm (tensorMapIdLM L M) ≤ q * rectangularTraceNorm M) : Diamond L q :=
  IndependentNoise.diamondNorm_le hq (h X)

theorem Diamond.comp [Fintype Z] [DecidableEq Z] {H : Process Y Z}
    (h : Diamond H a) (g : Diamond L b) (ha : 0 ≤ a) :
    Diamond (H.comp L) (a * b) :=
  (IndependentNoise.diamondNorm_comp_le H L).trans
    (mul_le_mul h g (IndependentNoise.diamondNorm_nonneg L) ha)

theorem Diamond.mono (h : Diamond L a) (hab : a ≤ b) : Diamond L b := h.trans hab

theorem Diamond.tp {D : KrausFamily X Y} (h : D.IsTP) : Diamond D.map 1 :=
  IndependentNoise.diamondNorm_map_le_one h

theorem Diamond.plain (h : Diamond L q) (M : Matrix X X ℂ) :
    rectangularTraceNorm (L M) ≤ q * rectangularTraceNorm M :=
  (IndependentNoise.rectangularTraceNorm_map_le L M).trans
    (mul_le_mul_of_nonneg_right h (rectangularTraceNorm_nonneg M))

end

/-!
## Triangle and scaling estimates on the stabilized trace norm
-/

section

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {L H : Process X Y}

theorem Diamond.add (h : Diamond L a) (g : Diamond H b) : Diamond (L + H) (a + b) :=
  (IndependentNoise.diamondNorm_add_le L H).trans (add_le_add h g)

theorem Diamond.scale (h : Diamond L q) (z : ℂ) : Diamond (z • L) (‖z‖ * q) :=
  (IndependentNoise.diamondNorm_smul_le z L).trans (mul_le_mul_of_nonneg_left h (norm_nonneg z))

theorem Diamond.neg (h : Diamond L q) : Diamond (-L) q :=
  (IndependentNoise.diamondNorm_neg L).trans_le h

theorem Diamond.sub (h : Diamond L a) (g : Diamond H b) : Diamond (L - H) (a + b) :=
  (IndependentNoise.diamondNorm_sub_le L H).trans (add_le_add h g)

theorem Diamond.triangle {K : Process X Y} (h : Diamond (L - H) a)
    (g : Diamond (H - K) b) : Diamond (L - K) (a + b) := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem Diamond.refl (L : Process X Y) : Diamond (L - L) 0 := by
  rw [sub_self, Diamond, IndependentNoise.diamondNorm_zero]

end

/-!
## Neutrality of reference wires and routing for the diamond bound
-/

section

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {L : Process X Y}

theorem Diamond.reference (h : Diamond L q) (W : Type) [Fintype W] [DecidableEq W] :
    Diamond (tensorMapIdLM (δ := W) L) q :=
  (IndependentNoise.diamondNorm_blockExtLin_le L W).trans h

theorem Diamond.transport (e : Y ≃ X) : Diamond (rebase e e) 1 :=
  (IndependentNoise.diamondNorm_reindexConj_le e.symm (Equiv.refl Y) LinearMap.id).trans
    IndependentNoise.diamondNorm_id_le

theorem Diamond.route [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    (h : Diamond L q) (e : W ≃ X) (d : Z ≃ Y) (hq : 0 ≤ q) :
    Diamond ((rebase d d).comp (L.comp (rebase e.symm e.symm))) q := by
  have hh := (Diamond.transport d).comp (h.comp (Diamond.transport e.symm) hq) zero_le_one
  rwa [mul_one, one_mul] at hh

theorem Diamond.realign_wires {L : Pull Q A B} (h : Diamond L q)
    (i : C ≃ A) (o : D ≃ B) (hq : 0 ≤ q) : Diamond (realign i o L) q :=
  h.route (move Q o) (move Q i) hq

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem exchange (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) :
    rebase (Equiv.prodComm Y X) (Equiv.prodComm Y X) (M ⊗ₖ N) = N ⊗ₖ M := by
  ext x y
  exact mul_comm _ _

theorem Diamond.both {L : Pull Q B A} {H : Pull Q D C} (h : Diamond L a)
    (g : Diamond H b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Diamond (pullPair L H) (a * b) := by
  let u := Equiv.prodComm (Wire A Q) (Wire C Q)
  let v := Equiv.prodComm (Wire A Q) (Wire D Q)
  let d := split A C Q
  let e := split B D Q
  have ht := (h.reference (Wire D Q)).comp
    ((g.reference (Wire A Q)).route u v hb) ha
  have hh := ht.route d e (mul_nonneg ha hb)
  convert hh using 1
  apply pull_ext
  intro M N
  rw [pullPair_apply]
  have hm : rebase d.symm d.symm (beside M N) = M ⊗ₖ N := by
    ext x y
    change (M ⊗ₖ N) (d (d.symm x)) (d (d.symm y)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [LinearMap.comp_apply, hm, u, v, Equiv.prodComm_symm, exchange,
    tensorMapIdLM_apply, tensorMapId_kronecker]
  rfl

end

end

section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

open scoped Matrix.Norms.L2Operator

variable {X Y : Type} [Fintype X] [DecidableEq X]

local notation "Mat" => Matrix X X ℂ

/-!
## Operator approximation controls the diamond norm

A global phase is removed first. The factor two does not depend on the dimension.
-/

theorem Diamond.of_operators {A B : Mat} {q : ℝ}
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hd : ‖A - B‖ ≤ q) :
    Diamond ((KrausFamily.single A).map - (KrausFamily.single B).map) (2 * q) :=
  (IndependentNoise.diamondNorm_single_sub_single_le ha hb).trans
    (mul_le_mul_of_nonneg_left hd zero_le_two)

omit [DecidableEq X] in
theorem channel_phase (A : Mat) {z : ℂ} (hz : ‖z‖ = 1) :
    (KrausFamily.single (z • A)).map = (KrausFamily.single A).map := by
  apply LinearMap.ext
  intro M
  rw [KrausFamily.map_single, KrausFamily.map_single, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.mul_conj', hz]
  simp

theorem Diamond.of_phase [Nonempty X] (A B : Matrix.unitaryGroup X ℂ) {z : ℂ} {q : ℝ}
    (hz : ‖z‖ = 1) (hd : ‖z • (A : Mat) - (B : Mat)‖ ≤ q) :
    Diamond ((KrausFamily.single (A : Mat)).map - (KrausFamily.single (B : Mat)).map)
      (2 * q) := by
  rw [← channel_phase _ hz]
  apply Diamond.of_operators _ (CStarRing.norm_coe_unitary B).le hd
  rw [norm_smul, hz, one_mul]
  exact (CStarRing.norm_coe_unitary A).le

end

end

end FTQCLean.AharonovBenOr.Network

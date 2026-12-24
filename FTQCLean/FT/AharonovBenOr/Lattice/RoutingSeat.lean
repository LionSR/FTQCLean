/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.Layout
import FTQCLean.FT.AharonovBenOr.Lattice.RoutingBehaviour

/-!
# Seated behaviours

The rules by which seated behaviours are composed: seats can be changed in steps, seats side by
side are the seats of the pair, and two behaviours with the same seats in the middle compose.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S U V X Y Z : Ports} {G : Alphabet Q}

namespace Behaviour

/-! ## Changing seats -/

section

variable {P : Behaviour Q A B}

theorem extend_comp {f : A → V} {g : V → U} (hf : f.Injective) (hg : g.Injective) (x : Wire A Q)
    (s : Wire U Q) :
    Function.extend (g ∘ f) x s = Function.extend g (Function.extend f x (s ∘ g)) s := by
  funext u
  by_cases hu : ∃ v, g v = u
  · obtain ⟨v, rfl⟩ := hu
    rw [hg.extend_apply]
    by_cases hv : ∃ a, f a = v
    · obtain ⟨a, rfl⟩ := hv
      rw [hf.extend_apply]
      exact (hg.comp hf).extend_apply _ _ a
    rw [Function.extend_apply' _ _ _ hv, Function.extend_apply']
    · rfl
    rintro ⟨a, ha⟩
    exact hv ⟨a, hg ha⟩
  rw [Function.extend_apply' _ _ _ hu, Function.extend_apply']
  rintro ⟨a, ha⟩
  exact hu ⟨_, ha⟩

theorem expose_comp {f : A → V} {g : V → U} (hg : g.Injective) (M : Act Q A A) :
    expose (g ∘ f) M = expose g (expose f M) := by
  classical
  ext x y
  rw [expose_apply, expose_apply, expose_apply]
  have h : HiddenEq (g ∘ f) x y ↔ HiddenEq g x y ∧ HiddenEq f (x ∘ g) (y ∘ g) := by
    constructor
    · intro h
      exact ⟨fun u hu => h u fun a => hu _, fun v hv => h (g v) fun a ha => hv a (hg ha)⟩
    rintro ⟨h, k⟩ u hu
    by_cases hv : ∃ v, g v = u
    · obtain ⟨v, rfl⟩ := hv
      exact k v fun a ha => hu a (congrArg g ha)
    exact h u (not_exists.mp hv)
  simp only [h, ite_and]
  rfl

theorem slice_id (t : Wire A Q) (s : Wire B Q) (M : Act Q B A) : slice id id t s M = M := by
  have h {A : Ports} (x s : Wire A Q) : Function.extend id x s = x :=
    funext fun a => Function.injective_id.extend_apply x s a
  ext y x
  rw [slice_apply, h, h]

theorem le_seat (P : Behaviour Q A B) : P ≤ P.seat id id :=
  ⟨fun _ _ hm => mem_seat.mpr fun t s => by rwa [slice_id],
    fun L hl => ⟨L, hl, fun M => by rw [expose_id, expose_id]⟩⟩

theorem seat_id [Nonempty Q] (P : Behaviour Q A B) : P.seat id id ≤ P := by
  refine ⟨fun _ _ hm => ?_, fun L ⟨K, hk, he⟩ => ?_⟩
  · have q : Q := Classical.arbitrary Q
    have h := mem_seat.mp hm (fun _ => q) (fun _ => q)
    rwa [slice_id] at h
  rwa [show L = K from LinearMap.ext fun M => by
    have h := he M
    rwa [expose_id, expose_id] at h]

theorem seat_seat {f : A → V} {g : B → U} {f' : V → X} {g' : U → Y} (hf : f.Injective)
    (hg : g.Injective) (hf' : f'.Injective) (hg' : g'.Injective) :
    (P.seat f g).seat f' g' ≤ P.seat (f' ∘ f) (g' ∘ g) := by
  refine ⟨fun _ M hm => mem_seat.mpr fun t s => ?_, ?_⟩
  · have h := mem_seat.mp (mem_seat.mp hm t s) (t ∘ f') (s ∘ g')
    convert h using 1
    ext y x
    rw [slice_apply, slice_apply, slice_apply, extend_comp hf hf', extend_comp hg hg']
  rintro L ⟨K, ⟨N, hn, hk⟩, hl⟩
  refine ⟨N, hn, fun M => ?_⟩
  rw [expose_comp hg', hl, hk, expose_comp hf']

theorem seat_wires {i : C ≃ A} {o : D ≃ B} {f : C → V} {g : D → U} (hf : f.Injective)
    (hg : g.Injective) : (P.wires i o).seat f g ≤ P.seat (f ∘ i.symm) (g ∘ o.symm) := by
  refine ⟨fun _ M hm => mem_seat.mpr fun t s => ?_, ?_⟩
  · have h := layout_iff.mp (mem_seat.mp hm t s)
    have he {A C V : Ports} {i : C ≃ A} {f : C → V} (hf : f.Injective) (x : Wire A Q)
        (t : Wire V Q) :
        Function.extend (f ∘ i.symm) x t = Function.extend f ((move Q i).symm x) t := by
      rw [extend_comp i.symm.injective hf]
      refine congrArg (Function.extend f · t) (funext fun c => ?_)
      obtain ⟨a, rfl⟩ := i.symm.surjective c
      rw [i.symm.injective.extend_apply]
      exact congrArg x (i.apply_symm_apply a).symm
    convert h using 1
    ext y x
    change M _ _ = M _ _
    rw [he hf, he hg]
  rintro L ⟨_, ⟨N, hn, rfl⟩, hl⟩
  refine ⟨N, hn, fun M => ?_⟩
  have he {A C V : Ports} (i : C ≃ A) (f : C → V) (M : Act Q A A) :
      expose (f ∘ i.symm) M = expose f (rename i i M) :=
    (expose_move (f := f ∘ i.symm) (g := f) (i := i) (j := Equiv.refl V)
      (fun c => congrArg f (i.symm_apply_apply c).symm) M).symm
  rw [he, he, hl, realign_eq]

theorem wires_seat {f : A → V} {g : B → U} {i : X ≃ V} {o : Y ≃ U} (hf : f.Injective)
    (hg : g.Injective) : (P.seat f g).wires i o ≤ P.seat (i.symm ∘ f) (o.symm ∘ g) := by
  have he {A V X : Ports} {f : A → V} (hf : f.Injective) (i : X ≃ V) (x : Wire A Q)
      (t : Wire X Q) : move Q i (Function.extend (i.symm ∘ f) x t) =
        Function.extend f x (move Q i t) := by
    rw [extend_comp hf i.symm.injective]
    funext v
    exact i.symm.injective.extend_apply _ _ v
  refine ⟨?_, ?_⟩
  · rintro k _ ⟨M, hm, rfl⟩
    refine mem_seat.mpr fun t s => ?_
    convert mem_seat.mp hm (move Q i t) (move Q o s) using 1
    ext y x
    change M _ _ = M _ _
    rw [he hf, he hg]
  rintro _ ⟨L, ⟨K, hk, hl⟩, rfl⟩
  refine ⟨K, hk, fun M => ?_⟩
  have he {A V X : Ports} (f : A → V) (i : X ≃ V) (M : Act Q A A) :
      expose (i.symm ∘ f) M = rename i i (expose f M) :=
    expose_move (f := f) (g := i.symm ∘ f) (i := Equiv.refl A) (j := i)
      (fun a => i.apply_symm_apply (f a)) M
  rw [he, he, realign_eq, hl]

theorem slice_beside {f : A → V} {g : B → U} {f' : C → X} {g' : D → Y} (hf : f.Injective)
    (hg : g.Injective) (hf' : f'.Injective) (hg' : g'.Injective) (t : Wire (side V X) Q)
    (s : Wire (side U Y) Q) (L : Act Q U V) (N : Act Q Y X) :
    slice (onBoth f f') (onBoth g g') t s (beside L N) =
      beside (slice f g (split V X Q t).1 (split U Y Q s).1 L)
        (slice f' g' (split V X Q t).2 (split U Y Q s).2 N) := by
  have h₁ {A C V X : Ports} {f : A → V} {f' : C → X} (hf : f.Injective) (hf' : f'.Injective)
      (x : Wire (side A C) Q) (t : Wire (side V X) Q) :
      split V X Q (Function.extend (onBoth f f') x t) =
        (Function.extend f (split A C Q x).1 (split V X Q t).1,
          Function.extend f' (split A C Q x).2 (split V X Q t).2) := by
    have hi : (onBoth f f').Injective := Sum.map_injective.mpr ⟨hf, hf'⟩
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · change Function.extend (onBoth f f') x t (.inl v) = Function.extend f _ _ v
      by_cases hv : ∃ a, f a = v
      · obtain ⟨a, rfl⟩ := hv
        rw [hf.extend_apply]
        exact hi.extend_apply x t (.inl a)
      rw [Function.extend_apply' _ _ _ hv]
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨a | c, ha⟩
      · exact hv ⟨a, Sum.inl.inj ha⟩
      exact Sum.inr_ne_inl ha
    change Function.extend (onBoth f f') x t (.inr v) = Function.extend f' _ _ v
    by_cases hv : ∃ a, f' a = v
    · obtain ⟨a, rfl⟩ := hv
      rw [hf'.extend_apply]
      exact hi.extend_apply x t (.inr a)
    rw [Function.extend_apply' _ _ _ hv]
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨a | c, ha⟩
    · exact Sum.inl_ne_inr ha
    exact hv ⟨c, Sum.inr.inj ha⟩
  ext y x
  rw [slice_apply, beside, Matrix.submatrix_apply, h₁ hf hf', h₁ hg hg']
  rfl

/-- Seats side by side. -/
theorem seat_par {R : Behaviour Q C D} {f : A → V} {g : B → U} {f' : C → X} {g' : D → Y}
    (hf : f.Injective) (hg : g.Injective) (hf' : f'.Injective) (hg' : g'.Injective) :
    (P.seat f g).par (R.seat f' g') ≤ (P.par R).seat (onBoth f f') (onBoth g g') := by
  refine ⟨fun k => par_le fun a b hk L hl N hn => mem_seat.mpr fun t s => ?_, ?_⟩
  · rw [slice_beside hf hg hf' hg']
    exact par_mem hk (mem_seat.mp hl _ _) (mem_seat.mp hn _ _)
  rintro _ ⟨L, L', ⟨K, hk, hl⟩, ⟨K', hk', hl'⟩, rfl⟩
  refine ⟨_, ⟨K, K', hk, hk', rfl⟩, LinearMap.congr_fun (f := (pullPair L L').comp
    (expose (onBoth g g'))) (g := (expose (onBoth f f')).comp (pullPair K K')) ?_⟩
  refine pull_ext (A := side V X) fun M N => ?_
  change pullPair L L' (expose (onBoth g g') (beside M N)) =
    expose (onBoth f f') (pullPair K K' (beside M N))
  rw [expose_both, pullPair_apply, pullPair_apply, expose_both, hl, hl']

/-- The sum over the letters of a register is a sum over the letters of the seats and the letters
of the junk. -/
theorem sum_seats {g : B → U} (hg : g.Injective) (z : Wire U Q) (F : Wire U Q → ℂ) :
    ∑ w, F w = ∑ j : {u // u ∉ Set.range g} → Q, ∑ y : Wire B Q,
      F (Function.extend g y fun u => if h : u ∈ Set.range g then z u else j ⟨u, h⟩) := by
  classical
  rw [← Fintype.sum_prod_type']
  let φ (w : Wire U Q) : ({u // u ∉ Set.range g} → Q) × Wire B Q := (fun u => w u, w ∘ g)
  let ψ (p : ({u // u ∉ Set.range g} → Q) × Wire B Q) : Wire U Q :=
    Function.extend g p.2 fun u => if h : u ∈ Set.range g then z u else p.1 ⟨u, h⟩
  have h₁ (w) : ψ (φ w) = w := by
    funext u
    by_cases hu : u ∈ Set.range g
    · obtain ⟨b, rfl⟩ := hu
      exact hg.extend_apply _ _ b
    exact (Function.extend_apply' _ _ _ hu).trans (dite_eq_right hu)
  have h₂ (p) : φ (ψ p) = p := by
    refine Prod.ext (funext fun ⟨u, hu⟩ => ?_) (funext fun b => ?_)
    · simp only [φ, ψ]
      rw [Function.extend_apply' _ _ _ hu, dite_eq_right hu]
    simp only [φ, ψ, Function.comp_apply]
    rw [hg.extend_apply]
  refine Fintype.sum_equiv ⟨φ, ψ, h₁, h₂⟩ _ _ fun w => ?_
  exact congrArg F (h₁ w).symm

/-- Behaviours with the same seats in the middle compose. -/
theorem seat_seq {R : Behaviour Q B C} {f : A → V} {g : B → U} {h : C → X} (hg : g.Injective) :
    (P.seat f g).seq (R.seat g h) ≤ (P.seq R).seat f h := by
  classical
  refine ⟨fun k => seq_le fun a b hk L hl N hn => mem_seat.mpr fun t s => ?_, ?_⟩
  · rcases isEmpty_or_nonempty (Wire U Q) with hu | ⟨⟨z⟩⟩
    · have he : N * L = 0 := by
        ext x y
        rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty]
        rfl
      rw [he, map_zero]
      exact Submodule.zero_mem _
    have he : slice f h t s (N * L) = ∑ j : {u // u ∉ Set.range g} → Q,
        slice g h (fun u => if h : u ∈ Set.range g then z u else j ⟨u, h⟩) s N *
          slice f g t (fun u => if h : u ∈ Set.range g then z u else j ⟨u, h⟩) L := by
      ext y x
      rw [slice_apply, Matrix.mul_apply, sum_seats hg z, Matrix.sum_apply]
      rfl
    rw [he]
    exact Submodule.sum_mem _ fun j _ => seq_mem hk (mem_seat.mp hl _ _) (mem_seat.mp hn _ _)
  rintro _ ⟨L, N, ⟨K, hk, hl⟩, ⟨K', hk', hl'⟩, rfl⟩
  refine ⟨_, ⟨K, K', hk, hk', rfl⟩, fun M => ?_⟩
  rw [LinearMap.comp_apply, hl', hl]
  rfl

end

end Behaviour

end

end FTQCLean.AharonovBenOr.LevelReduction

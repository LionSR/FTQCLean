/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.JointReplacement
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Exchange of clean ports against fresh registers

Replacement of the clean part of a layer as a linear operation, and the expansion of joint histories
one gate at a time.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Switch

/-!
## Exchanging clean ports against a fresh register

Feed the damaged ports of a joint layer the actual input. On the
other ports exchange with a second copy of the layer. Keep only the
chosen output and discard the rest. This is a channel even when the
first copy contains an arbitrary simultaneous fault.
-/

def pick (a : A → Bool) (x y : Wire A Q) : Wire A Q := fun i => if a i then x i else y i

def route (a : A → Bool) (Q : Ports) :
    Wire (side A A) Q ≃ (Wire A Q × Wire A Q) :=
  (split A A Q).trans
    { toFun := fun p => (pick a p.1 p.2, pick a p.2 p.1)
      invFun := fun p => (pick a p.1 p.2, pick a p.2 p.1)
      left_inv := by
        rintro ⟨x,y⟩
        ext i <;> cases he : a i <;> simp [pick, he]
      right_inv := by
        rintro ⟨x,y⟩
        ext i <;> cases he : a i <;> simp [pick, he] }

def enter (a : A → Bool) (x : Wire A Q) : Wire A Q ↪ Wire (side A A) Q :=
  (Function.Embedding.sectL (Wire A Q) x).trans (route a Q).symm.toEmbedding

def leave (b : B → Bool) (Q : Ports) : Device Q (side B B) B :=
  (KrausFamily.traceRight (Wire B Q) (Wire B Q)).reindex (route b Q) (Equiv.refl _)

theorem leave_tp (b : B → Bool) (Q : Ports) : (leave b Q).IsTP :=
  KrausFamily.isTP_traceRight.reindex _ _

def swapIn (a : A → Bool) (b : B → Bool) (x : Wire A Q)
    (L R : Device Q A B) : Device Q A B :=
  (leave b Q).comp ((tensorDevice L R).comp (KrausFamily.embed (enter a x)))

theorem swapIn_tp (a : A → Bool) (b : B → Bool) (x : Wire A Q)
    {L R : Device Q A B} (hl : L.IsTP) (hr : R.IsTP) : (swapIn a b x L R).IsTP :=
  (leave_tp b Q).comp (((hl.prod hr).reindex _ _).comp (KrausFamily.isTP_embed _))

theorem trace_pull {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (X : Matrix U U ℂ) :
    (KrausFamily.traceRight U V).adjoint.map X = X ⊗ₖ (1 : Matrix V V ℂ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change (∑ t : V, ((Matrix.basisInclusion (Function.Embedding.sectL U t))ᴴ)ᴴ * X *
    (((Matrix.basisInclusion (Function.Embedding.sectL U t))ᴴ)ᴴ)ᴴ) (i,j) (k,l) = _
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single j]
  · rw [show ((i,j) : U × V) = Function.Embedding.sectL U j i from rfl,
      Matrix.mul_assoc, Matrix.basisInclusion_mul_apply_self]
    simp [Matrix.mul_apply, ite_and, Matrix.basisInclusion, Matrix.one_apply,
      eq_comm]
  · intro t _ ht
    rw [Matrix.mul_assoc]
    exact Matrix.basisInclusion_mul_apply_of_notMem _ _ (by simpa using ht) _
  · simp

def send (b : B → Bool) (X : Act Q B B) : Act Q (side B B) (side B B) :=
  (X ⊗ₖ (1 : Act Q B B)).submatrix (route b Q) (route b Q)

theorem leave_pull (b : B → Bool) (X : Act Q B B) :
    (leave b Q).adjoint.map X = send b X := by
  have e := pull_reindex (KrausFamily.traceRight (Wire B Q) (Wire B Q)) (route b Q)
    (Equiv.refl _) X
  rw [trace_pull] at e
  exact e

theorem enter_pull (a : A → Bool) (x : Wire A Q) (X : Act Q (side A A) (side A A)) :
    (KrausFamily.embed (enter a x)).adjoint.map X = X.submatrix (enter a x) (enter a x) := by
  ext i j
  change (∑ _ : Unit, (Matrix.basisInclusion (enter a x))ᴴ * X *
    ((Matrix.basisInclusion (enter a x))ᴴ)ᴴ) i j = _
  simp only [Fintype.sum_unique, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_basisInclusion_apply, Matrix.conjTranspose_basisInclusion_mul_apply]
  rfl

/-!
## Pullbacks for the exchange of a clean port

On a fully damaged transition the spare channel is traced out. On
a clean transition the original channel sees only the spare input.
Both reductions hold as linear identities on arbitrary observables.
-/

section

variable (a : A → Bool) (b : B → Bool) (x : Wire A Q)

def clip : Pull Q (side A A) (side B B) →ₗ[ℂ] Pull Q A B :=
  (cascade (KrausFamily.embed (enter a x)).adjoint.map).comp
    (cascade.flip (leave b Q).adjoint.map)

def splice : Pull Q A B →ₗ[ℂ] Pull Q A B →ₗ[ℂ] Pull Q A B where
  toFun L := (clip a b x).comp (weaving L)
  map_add' _ _ := by simp only [map_add, LinearMap.comp_add]
  map_smul' _ _ := by simp only [map_smul, LinearMap.comp_smul, RingHom.id_apply]

theorem splice_apply (L R : Pull Q A B) (M : Act Q B B) :
    splice a b x L R M = (pullPair L R (send b M)).submatrix (enter a x) (enter a x) := by
  change (KrausFamily.embed (enter a x)).adjoint.map
    (pullPair L R ((leave b Q).adjoint.map M)) = _
  rw [enter_pull, leave_pull]

theorem swapIn_pull (L R : Device Q A B) :
    (swapIn a b x L R).adjoint.map = splice a b x L.adjoint.map R.adjoint.map := by
  apply LinearMap.ext
  intro M
  rw [swapIn, pull_comp, pull_comp, ← pullPair_pull, splice_apply, enter_pull, leave_pull]

theorem hit (L R : Pull Q A B) (hr : R 1 = 1) :
    splice (fun _ => true) (fun _ => true) x L R = L := by
  apply LinearMap.ext
  intro M
  have he : send (fun _ => true) M = beside M (1 : Act Q B B) := rfl
  rw [splice_apply, he, pullPair_apply, hr]
  ext i j
  change L M i j * (1 : Act Q A A) x x = _
  rw [Matrix.one_apply_eq, mul_one]

theorem clear (L R : Pull Q A B) :
    splice (fun _ => false) (fun _ => false) x L R = L 1 x x • R := by
  apply LinearMap.ext
  intro M
  have he : send (fun _ => false) M = beside (1 : Act Q B B) M := by
    ext i j
    exact mul_comm _ _
  rw [splice_apply, he, pullPair_apply]
  ext i j
  rfl

end

/-!
## The exchange operation on two simultaneous transitions

Cross the middle registers so each original transition sits beside
its own spare. The identity holds for arbitrary linear maps and hence
also for correlated linear combinations of simultaneous faults.
-/

abbrev twin (A : Ports) := side A A

def lhsW (x : Wire (twin (side A B)) Q) : Wire (twin A) Q :=
  Sum.elim (fun i => x (.inl (.inl i))) (fun i => x (.inr (.inl i)))

def rhsW (x : Wire (twin (side A B)) Q) : Wire (twin B) Q :=
  Sum.elim (fun i => x (.inl (.inr i))) (fun i => x (.inr (.inr i)))

def across : Act Q (twin A) (twin A) →ₗ[ℂ] Act Q (twin B) (twin B) →ₗ[ℂ]
    Act Q (twin (side A B)) (twin (side A B)) where
  toFun M :=
    { toFun := fun N => Matrix.of (fun i j => M (lhsW i) (lhsW j) * N (rhsW i) (rhsW j))
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp [mul_assoc]

theorem across_beside (M X : Act Q A A) (N Y : Act Q B B) :
    across (beside M X) (beside N Y) = beside (beside M N) (beside X Y) := by
  ext i j
  exact mul_mul_mul_comm _ _ _ _

theorem across_pair (L R : Pull Q A B) (U V : Pull Q C D)
    (X : Act Q (twin B) (twin B)) (Y : Act Q (twin D) (twin D)) :
    pullPair (pullPair L U) (pullPair R V) (across X Y) =
      across (pullPair L R X) (pullPair U V Y) := by
  rw [Matrix.matrix_eq_sum_single X, Matrix.matrix_eq_sum_single Y]
  simp only [map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => ?_
  rw [side_single, side_single, across_beside, pullPair_apply, pullPair_apply,
    pullPair_apply, pullPair_apply, pullPair_apply, across_beside]

def stripe (b : B → Bool) (d : D → Bool) : side B D → Bool := Sum.elim b d

theorem across_send (b : B → Bool) (d : D → Bool) (X : Act Q B B) (Y : Act Q D D) :
    send (stripe b d) (beside X Y) = across (send b X) (send d Y) := by
  ext i j
  have he :
      (1 : Act Q (side B D) (side B D)) (route (stripe b d) Q i).2
        (route (stripe b d) Q j).2 =
      (1 : Act Q B B) (route b Q (lhsW i)).2 (route b Q (lhsW j)).2 *
        (1 : Act Q D D) (route d Q (rhsW i)).2 (route d Q (rhsW j)).2 := by
    have hid : (1 : Act Q (side B D) (side B D)) =
        beside (1 : Act Q B B) (1 : Act Q D D) := by
      ext u v
      simp only [beside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      simp only [← (split B D Q).injective.eq_iff, Prod.ext_iff, ite_and]
      split_ifs <;> simp
    rw [hid]
    rfl
  simp only [send, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, he]
  exact mul_mul_mul_comm _ _ _ _

theorem splice_both (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool)
    (x : Wire (side A C) Q) (L R : Pull Q A B) (U V : Pull Q C D) :
    splice (stripe a c) (stripe b d) x (pullPair L U) (pullPair R V) =
      pullPair (splice a b (split A C Q x).1 L R) (splice c d (split A C Q x).2 U V) := by
  apply pull_ext
  intro X Y
  rw [splice_apply, across_send, across_pair, pullPair_apply, splice_apply, splice_apply]
  rfl

/-!
## Changing wire names on both copies of a layer

The blank register follows the input permutation. The proof keeps
the very same spare letter on each renamed coordinate.
-/

def doubled (i : C ≃ A) : side C C ≃ side A A := Equiv.sumCongr i i

theorem pair_align (i : C ≃ A) (o : D ≃ B) (L R : Pull Q A B) :
    pullPair (realign i o L) (realign i o R) =
      realign (doubled i) (doubled o) (pullPair L R) := by
  apply pull_ext
  intro X Y
  rw [pullPair_apply, realign_apply, realign_apply, realign_apply]
  have he : rename (doubled o).symm (doubled o).symm (beside X Y) =
      beside (rename o.symm o.symm X) (rename o.symm o.symm Y) := rfl
  rw [he, pullPair_apply]
  rfl

theorem send_move (o : D ≃ B) (b : B → Bool) (M : Act Q B B) :
    send (b ∘ o) (rename o o M) = rename (doubled o) (doubled o) (send b M) := by
  have he (x : Wire (side D D) Q) :
      move Q o (route (b ∘ o) Q x).2 = (route b Q (move Q (doubled o) x)).2 := by
    funext t
    change (if b (o (o.symm t)) then x (.inr (o.symm t)) else x (.inl (o.symm t))) =
      if b t then x (.inr (o.symm t)) else x (.inl (o.symm t))
    rw [o.apply_symm_apply]
  ext x y
  simp only [send, rename, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ← (move Q o).injective.eq_iff, he]
  have hf (x : Wire (side D D) Q) :
      move Q o (route (b ∘ o) Q x).1 = (route b Q (move Q (doubled o) x)).1 := by
    funext t
    change (if b (o (o.symm t)) then x (.inl (o.symm t)) else x (.inr (o.symm t))) =
      if b t then x (.inl (o.symm t)) else x (.inr (o.symm t))
    rw [o.apply_symm_apply]
  rw [hf, hf]

theorem enter_move (i : C ≃ A) (a : A → Bool) (x y : Wire C Q) :
    move Q (doubled i) (enter (a ∘ i) x y) =
      enter a (move Q i x) (move Q i y) := by
  funext j
  cases j with
  | inl t =>
    change (if a (i (i.symm t)) then y (i.symm t) else x (i.symm t)) =
      if a t then y (i.symm t) else x (i.symm t)
    rw [i.apply_symm_apply]
  | inr t =>
    change (if a (i (i.symm t)) then x (i.symm t) else y (i.symm t)) =
      if a t then x (i.symm t) else y (i.symm t)
    rw [i.apply_symm_apply]

theorem splice_wires (i : C ≃ A) (o : D ≃ B) (a : A → Bool) (b : B → Bool)
    (x : Wire C Q) (L R : Pull Q A B) :
    splice (a ∘ i) (b ∘ o) x (realign i o L) (realign i o R) =
      realign i o (splice a b (move Q i x) L R) := by
  apply LinearMap.ext
  intro M
  rw [← move_back o M, realign_eq, splice_apply, splice_apply, pair_align, send_move,
    realign_eq]
  ext y z
  simp only [rename, Matrix.submatrix_apply, enter_move]

end Switch

/-!
## Replacing the clean part of a simultaneous layer

A joint channel in the replacement space can be evaluated with any
new choice of its clean transitions. At the original choice it is the
same channel. No Kraus factorization of the damaged part is assumed.
-/

namespace Net

def incoming (h : J → Bool) : {A B : Ports} → Net G J A B → A → Bool
  | _, _, .gate j _ => fun _ => h j
  | _, _, .thenDo u _ => incoming h u
  | _, _, .both u v => Switch.stripe (incoming h u) (incoming h v)
  | _, _, .wires u i _ => incoming h u ∘ i

def powered (e : Hardware G J) (u : Net G J A B) := u.run (fun _ => true) e

theorem powered_tp (e : Hardware G J) (u : Net G J A B) : (u.powered e).IsTP :=
  u.run_tp _ e

def exchange (u : Net G J A B) (h : J → Bool) (x : Wire A Q) (e : Hardware G J) :
    Pull Q A B →ₗ[ℂ] Pull Q A B :=
  (Switch.splice (u.incoming h) (u.struck h) x).flip (u.powered e).adjoint.map

def carries (u : Net G J A B) (h : J → Bool) (x : Wire A Q)
    (d e : Hardware G J) : PullSpace Q A B where
  carrier := {L | u.exchange h x e L ∈ u.full e h ∧ (d = e → u.exchange h x e L = L)}
  add_mem' := by
    rintro M N ⟨hm, hm'⟩ ⟨hn, hn'⟩
    exact ⟨by rw [map_add]; exact Submodule.add_mem _ hm hn,
      fun he => by rw [map_add, hm' he, hn' he]⟩
  zero_mem' := ⟨by rw [map_zero]; exact Submodule.zero_mem _, fun _ => map_zero _⟩
  smul_mem' := by
    rintro a M ⟨hm, hm'⟩
    exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ _ hm,
      fun he => by rw [map_smul, hm' he]⟩

theorem exchange_both (h : J → Bool) (u : Net G J A B) (v : Net G J C D)
    (x : Wire (side A C) Q) (e : Hardware G J) (L : Pull Q A B) (R : Pull Q C D) :
    (u.both v).exchange h x e (pullPair L R) =
      pullPair (u.exchange h (split A C Q x).1 e L) (v.exchange h (split A C Q x).2 e R) := by
  change Switch.splice (Switch.stripe (u.incoming h) (v.incoming h))
    (Switch.stripe (u.struck h) (v.struck h)) x (pullPair L R)
    (tensorDevice (u.powered e) (v.powered e)).adjoint.map = _
  rw [← pullPair_pull, Switch.splice_both]
  rfl

theorem exchange_wires (h : J → Bool) (u : Net G J A B) (i : C ≃ A) (o : D ≃ B)
    (x : Wire C Q) (e : Hardware G J) (L : Pull Q A B) :
    (u.wires i o).exchange h x e (realign i o L) =
      realign i o (u.exchange h (move Q i x) e L) := by
  change Switch.splice (u.incoming h ∘ i) (u.struck h ∘ o) x (realign i o L)
    ((u.powered e).reindex (move Q i) (move Q o)).adjoint.map = _
  rw [← realign_pull, Switch.splice_wires]
  rfl

theorem full_carries (h : J → Bool) (u : Net G J A B) (ht : u.ticks = 1)
    (x : Wire A Q) (d e : Hardware G J) : u.full d h ≤ u.carries h x d e := by
  induction u with
  | gate j g =>
    have he (L : Pull Q (G.input g) (G.output g)) :
        (gate j g).exchange h x e L =
        Switch.splice (fun _ => h j) (fun _ => h j) x L (e.replace j g).adjoint.map := rfl
    rw [full]
    split
    · rename_i hj
      intro L _
      constructor
      · rw [full, ite_eq_left hj]
        exact Submodule.mem_top
      intro _
      rw [he, hj, Switch.hit x L _ (pull_one _ (e.complete j g))]
    rename_i hj
    apply Submodule.span_le.mpr
    rintro _ rfl
    have hc := he (d.replace j g).adjoint.map
    rw [Bool.eq_false_iff.mpr hj, Switch.clear, pull_one _ (d.complete j g),
      Matrix.one_apply_eq, one_smul] at hc
    constructor
    · rw [hc, full, ite_eq_right hj]
      exact Submodule.subset_span rfl
    rintro rfl
    exact hc
  | thenDo u v _ _ =>
    rw [ticks] at ht
    have := u.ticks_pos
    have := v.ticks_pos
    omega
  | both u v hu hv =>
    rw [ticks] at ht
    have := u.ticks_pos
    have := v.ticks_pos
    refine paired_le fun L hl R hr => ?_
    obtain ⟨hl', el⟩ := hu (by omega) (split _ _ Q x).1 hl
    obtain ⟨hr', er⟩ := hv (by omega) (split _ _ Q x).2 hr
    change pullPair L R ∈ _
    constructor
    · rw [exchange_both]
      exact full_both hl' hr'
    intro p
    rw [exchange_both, el p, er p]
  | wires u i o hu =>
    rintro _ ⟨L, hl, rfl⟩
    obtain ⟨hl', el⟩ := hu ht (move Q i x) hl
    constructor
    · rw [exchange_wires]
      exact full_wires i o hl'
    intro p
    rw [exchange_wires, el p]

end Net

/-!
## Linearity at one named hardware occurrence

The rule is stable under bilinear composition on disjoint ledgers.
All comparisons concern channel maps so equivalent Kraus choices
produce the same result.
-/

theorem map_of_pull {M N : Device Q A B} (h : M.adjoint.map = N.adjoint.map) :
    M.map = N.map := by
  apply LinearMap.ext
  intro X
  exact Matrix.ext_iff_trace_mul_right.mpr fun _ => by rw [M.trace_map_mul, N.trace_map_mul, h]

structure SiteLinear (s : List J) (f : Hardware G J → Pull Q A B) : Prop where
  congr : ∀ {d e : Hardware G J},
    (∀ j ∈ s, ∀ g, (d.replace j g).map = (e.replace j g).map) → f d = f e
  blend : ∀ {i : J}, i ∈ s → ∀ {d e k : Hardware G J} {a b : ℂ},
    (∀ g, (d.replace i g).map = a • (e.replace i g).map + b • (k.replace i g).map) →
    (∀ j, j ≠ i → ∀ g, (d.replace j g).map = (e.replace j g).map) →
    (∀ j, j ≠ i → ∀ g, (d.replace j g).map = (k.replace j g).map) →
    f d = a • f e + b • f k

namespace SiteLinear

variable {s t : List J} {f : Hardware G J → Pull Q A B} {g : Hardware G J → Pull Q C D}

theorem post (hf : SiteLinear s f) (U : Pull Q A B →ₗ[ℂ] Pull Q C D) :
    SiteLinear s (fun d => U (f d)) where
  congr h := congrArg U (hf.congr h)
  blend := by
    intro i hi d e k a b he he' hk
    rw [hf.blend hi he he' hk, map_add, map_smul, map_smul]

theorem pair (hf : SiteLinear s f) (hg : SiteLinear t g) (hd : ∀ i ∈ s, ∀ j ∈ t, i ≠ j)
    (U : Pull Q A B →ₗ[ℂ] Pull Q C D →ₗ[ℂ] Pull Q E F) :
    SiteLinear (s ++ t) (fun d => U (f d) (g d)) where
  congr := by
    intro d e h
    rw [hf.congr (fun j hj => h j (List.mem_append_left _ hj)),
      hg.congr (fun j hj => h j (List.mem_append_right _ hj))]
  blend := by
    intro i hi d e k a b hm he hk
    rcases List.mem_append.mp hi with h | h
    · have ht (j) (hj : j ∈ t) : j ≠ i := fun e => hd _ h _ hj e.symm
      rw [hf.blend h hm he hk, map_add, map_smul, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply,
        ← hg.congr (fun j hj => he j (ht j hj)), ← hg.congr (fun j hj => hk j (ht j hj))]
    have hs (j) (hj : j ∈ s) : j ≠ i := fun e => hd _ hj _ h e
    rw [hg.blend h hm he hk, map_add, map_smul, map_smul,
      ← hf.congr (fun j hj => he j (hs j hj)), ← hf.congr (fun j hj => hk j (hs j hj))]

end SiteLinear

theorem Net.powered_linear {u : Net G J A B} (hu : u.events.Nodup) :
    SiteLinear u.events (fun d : Hardware G J => (u.powered d).map) := by
  induction u with
  | gate j g =>
    constructor
    · intro d e h
      exact h j (by simp [events]) g
    intro i hi d e k a b hm _ _
    have hj : i = j := by simpa [events] using hi
    subst i
    exact hm g
  | thenDo u v ih jh =>
    obtain ⟨h, k, p⟩ := List.nodup_append.mp hu
    have eq (d : Hardware G J) : ((u.thenDo v).powered d).map =
        (v.powered d).map.comp (u.powered d).map :=
      LinearMap.ext (KrausFamily.map_comp _ _)
    simp only [eq]
    exact (ih h).pair (jh k) p cascade.flip
  | both u v ih jh =>
    obtain ⟨h, k, p⟩ := List.nodup_append.mp hu
    have eq (d : Hardware G J) : ((u.both v).powered d).map =
        pullPair (u.powered d).map (v.powered d).map :=
      (forward_product (u.powered d) (v.powered d)).symm
    simp only [eq]
    exact (ih h).pair (jh k) p weaving
  | wires u i o ih =>
    have eq (d : Hardware G J) : ((u.wires i o).powered d).map =
        realign o i (u.powered d).map := (forward_route (u.powered d) i o).symm
    simp only [eq]
    exact (ih hu).post (realign o i)

/-!
## A gate-by-gate mixture for arbitrary joint histories

The random choices here are auxiliary coins of the compiler. They
are introduced only after fixing a complete physical path and all of
its noise channels. They do not restrict the adversary.
-/

namespace Hardware

variable [DecidableEq J] (d e k : Hardware G J)

def select (T F : Finset J) : Hardware G J where
  replace i := (if i ∈ T then if i ∈ F then k else e else d).replace i
  complete i := (if i ∈ T then if i ∈ F then k else e else d).complete i

def choose (F : Finset J) : Hardware G J where
  replace i := (if i ∈ F then k else e).replace i
  complete i := (if i ∈ F then k else e).complete i

theorem select_all [Fintype J] (F : Finset J) :
    d.select e k univ F = e.choose k F := by
  unfold select choose
  simp

end Hardware

namespace SiteLinear

variable [DecidableEq J] {l : List J} {f : Hardware G J → Pull Q A B}
    {d e k : Hardware G J}

def cost (p : ℝ) (T F : Finset J) : ℂ :=
  ↑(p ^ F.card * (1 - p) ^ (T \ F).card : ℝ)

theorem expand_step (hf : SiteLinear l f) (hu : ∀ i, i ∈ l)
    (hd : ∀ i g, (d.replace i g).map =
      (↑(1 - δ : ℝ) : ℂ) • (e.replace i g).map + (↑δ : ℂ) • (k.replace i g).map)
    {T : Finset J} {i : J} (hi : i ∉ T) {F : Finset J} (hh : F ⊆ T) :
    cost δ T F • f (d.select e k T F) =
      cost δ (insert i T) F • f (d.select e k (insert i T) F) +
      cost δ (insert i T) (insert i F) • f (d.select e k (insert i T) (insert i F)) := by
  have hF := notMem_mono hh hi
  have he : f (d.select e k T F) =
      (↑(1 - δ : ℝ) : ℂ) • f (d.select e k (insert i T) F) +
      (↑δ : ℂ) • f (d.select e k (insert i T) (insert i F)) := by
    refine hf.blend (hu i) ?_ ?_ ?_
    · intro g
      simpa [Hardware.select, hi, hF] using hd i g
    · intro j h g
      simp [Hardware.select, h]
    intro j h g
    simp [Hardware.select, h]
  have h₁ : insert i T \ F = insert i (T \ F) := by
    ext j
    by_cases h : j = i <;> simp [h, hF]
  have h₂ : insert i T \ insert i F = T \ F := by
    ext j
    by_cases h : j = i <;> simp [h, hi]
  have ht : i ∉ T \ F := fun h => hi (mem_sdiff.mp h).1
  rw [he, smul_add, smul_smul, smul_smul, cost, cost, cost, h₁, h₂,
    card_insert_of_notMem ht, card_insert_of_notMem hF, pow_succ, pow_succ]
  congr 2 <;> push_cast <;> ring

theorem expand [Fintype J] (hf : SiteLinear l f) (hu : ∀ i, i ∈ l)
    (hd : ∀ i g, (d.replace i g).map =
      (↑(1 - δ : ℝ) : ℂ) • (e.replace i g).map + (↑δ : ℂ) • (k.replace i g).map) :
    f d = ∑ F : Finset J, (↑(faultWeight (fun _ => δ) F) : ℂ) • f (e.choose k F) := by
  have he (T : Finset J) :
      f d = ∑ F ∈ T.powerset, cost δ T F • f (d.select e k T F) := by
    induction T using Finset.induction_on with
    | empty =>
      have hz : d.select e k ∅ ∅ = d := by simp [Hardware.select]
      simp [cost, hz]
    | @insert i T hi ih =>
      rw [ih, sum_powerset_insert hi, ← sum_add_distrib]
      exact sum_congr rfl fun F hF => hf.expand_step hu hd hi (mem_powerset.mp hF)
  simpa only [powerset_univ, Hardware.select_all, cost, faultWeight, prod_const,
    compl_eq_univ_sdiff] using he univ

end SiteLinear

end

end FTQCLean.AharonovBenOr.LevelReduction

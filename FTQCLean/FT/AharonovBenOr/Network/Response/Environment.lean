/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.JointNoise

/-!
# Noise with an environment that persists between time steps

The adversary of Aharonov and Ben-Or (arXiv:quant-ph/9906129, the paragraph on correlations after
Theorem 13): "The adversary adds some blank qubits, which are called the environment, at the
beginning of the computation. Each time step, the adversary can operate a general operator on the
environment and the set of qubits in the fault path at that time step."

The environment is a set `Z` of blank wires beside the computation. In every time step one arbitrary
trace-preserving map acts on the struck wires together with `Z` (`Rows.Coupling`). At the end the
environment is discarded (`Rows.Adversary.channel`).

The channel of the whole run is in the same response space as under memoryless noise. A run cut in
two parts is no longer a product of two channels, since the environment crosses the cut. It is a
linear combination of products `L ∘ R` in which every `R` preserves the identity observable, with
the same coefficients for the first part alone (`Environment.cut_slice`). All threshold arguments
use only this property.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D Z : Ports} {G : Alphabet Q} {J : Type}

/-!
## Adjoint maps of a basis inclusion and of a partial trace
-/

section

variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

omit [Fintype U] [DecidableEq U] in
theorem embed_pull (e : U ↪ V) (X : Matrix V V ℂ) :
    (KrausFamily.embed e).adjoint.map X = X.submatrix e e := by
  ext i j
  change (∑ _ : Unit, (Matrix.basisInclusion e)ᴴ * X * ((Matrix.basisInclusion e)ᴴ)ᴴ) i j = _
  simp only [Fintype.sum_unique, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_basisInclusion_apply, Matrix.conjTranspose_basisInclusion_mul_apply]
  rfl

theorem trace_pull (X : Matrix U U ℂ) :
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

end

theorem map_of_pull {M N : Device Q A B} (h : M.adjoint.map = N.adjoint.map) :
    M.map = N.map := by
  apply LinearMap.ext
  intro X
  exact Matrix.ext_iff_trace_mul_right.mpr fun _ => by rw [M.trace_map_mul, N.trace_map_mul, h]

theorem pull_of_map {M N : Device Q A B} (h : M.map = N.map) :
    M.adjoint.map = N.adjoint.map := by
  apply LinearMap.ext
  intro X
  exact Matrix.ext_iff_trace_mul_left.mpr fun _ => by rw [← M.trace_map_mul, ← N.trace_map_mul, h]

/-!
## A temporal cut

Pairs of maps `(K, M)`, where `K` is the first part of a run and `M` the whole run. The space is
spanned by the pairs `(L, L ∘ R)` with `R 1 = 1`.
-/

def cutPairs (U : PullSpace Q A B) (V : PullSpace Q B C) :
    Submodule ℂ (Pull Q A B × Pull Q A C) :=
  Submodule.span ℂ {p | ∃ L ∈ U, ∃ R ∈ V, R 1 = 1 ∧ p = (L, L.comp R)}

section

variable {U : PullSpace Q A B} {V : PullSpace Q B C} {K : Pull Q A B} {M : Pull Q A C}

theorem cut_mem {L : Pull Q A B} {R : Pull Q B C} (hl : L ∈ U) (hr : R ∈ V) (h : R 1 = 1) :
    (L, L.comp R) ∈ cutPairs U V := Submodule.subset_span ⟨L, hl, R, hr, h, rfl⟩

/-- A linear identity between the first part and the whole run holds on the cut as soon as it holds
for products of two complete parts. -/
theorem cut_eq {X : Type*} [AddCommMonoid X] [Module ℂ X] (φ : Pull Q A C →ₗ[ℂ] X)
    (ψ : Pull Q A B →ₗ[ℂ] X) (hm : (K, M) ∈ cutPairs U V)
    (h : ∀ L ∈ U, ∀ R ∈ V, R 1 = 1 → φ (L.comp R) = ψ L) : φ M = ψ K := by
  refine Submodule.span_induction (p := fun p _ => φ p.2 = ψ p.1) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨L, hl, R, hr, h₁, rfl⟩
    exact h L hl R hr h₁
  · simp
  · intro x y _ _ hx hy
    rw [Prod.snd_add, Prod.fst_add, map_add, map_add, hx, hy]
  · intro a x _ hx
    rw [Prod.smul_snd, Prod.smul_fst, map_smul, map_smul, hx]

/-- The values of the two parts on observables. -/
theorem cut_value {X : Act Q C C} {Y : Act Q B B} (hm : (K, M) ∈ cutPairs U V)
    (h : ∀ L ∈ U, ∀ R ∈ V, R 1 = 1 → L (R X) = L Y) : M X = K Y :=
  cut_eq (LinearMap.applyₗ X) (LinearMap.applyₗ Y) hm h

/-- One entry of the two parts on observables. -/
theorem cut_entry {X : Act Q C C} {Y : Act Q B B} (x : Wire A Q) (hm : (K, M) ∈ cutPairs U V)
    (h : ∀ L ∈ U, ∀ R ∈ V, R 1 = 1 → L (R X) x x = L Y x x) : M X x x = K Y x x :=
  cut_eq ((Matrix.entryLinearMap ℂ ℂ x x).comp (LinearMap.applyₗ X))
    ((Matrix.entryLinearMap ℂ ℂ x x).comp (LinearMap.applyₗ Y)) hm h

theorem cut_one (hm : (K, M) ∈ cutPairs U V) : M 1 = K 1 :=
  cut_value hm fun L _ _ _ h => congrArg L h

/-- Transport of a cut by linear maps. -/
theorem cut_map {A' B' C' Q' : Ports} {U' : PullSpace Q' A' B'} {V' : PullSpace Q' B' C'}
    (F : Pull Q A B →ₗ[ℂ] Pull Q' A' B') (H : Pull Q A C →ₗ[ℂ] Pull Q' A' C')
    (hm : (K, M) ∈ cutPairs U V)
    (h : ∀ L ∈ U, ∀ R ∈ V, R 1 = 1 → (F L, H (L.comp R)) ∈ cutPairs U' V') :
    (F K, H M) ∈ cutPairs U' V' := by
  have hh : cutPairs U V ≤ (cutPairs U' V').comap (F.prodMap H) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨L, hl, R, hr, h₁, rfl⟩
    exact h L hl R hr h₁
  exact hh hm

theorem cut_mono {U' : PullSpace Q A B} {V' : PullSpace Q B C} (hu : U ≤ U') (hv : V ≤ V') :
    cutPairs U V ≤ cutPairs U' V' :=
  Submodule.span_mono fun _ ⟨L, hl, R, hr, h⟩ => ⟨L, hu hl, R, hv hr, h⟩

/-- The second part may be normalized by any scalar when the space contains a complete map. -/
theorem cut_scalar {L : Pull Q A B} {R I : Pull Q B C} {r : ℂ} (hl : L ∈ U) (hr : R ∈ V)
    (h : R 1 = r • (1 : Act Q B B)) (hi : I ∈ V) (h₁ : I 1 = 1) :
    (r • L, L.comp R) ∈ cutPairs U V := by
  have hs := cut_mem hl (V.add_mem hr (V.smul_mem (1 - r) hi)) (by
    rw [LinearMap.add_apply, LinearMap.smul_apply, h, h₁, ← add_smul, add_sub_cancel, one_smul])
  have hh := Submodule.sub_mem _ hs (Submodule.smul_mem _ (1 - r) (cut_mem hl hi h₁))
  convert hh using 1
  apply Prod.ext
  · change r • L = L - (1 - r) • L
    module
  change L.comp R = L.comp (R + (1 - r) • I) - (1 - r) • L.comp I
  rw [LinearMap.comp_add, LinearMap.comp_smul, add_sub_cancel_right]

end

/-!
## Maps on the computation and a set of environment wires
-/

namespace Environment

def insertAt (A : Ports) (i : Wire Z Q) : Wire A Q ↪ Wire (side A Z) Q :=
  (Function.Embedding.sectL (Wire A Q) i).trans (split A Z Q).symm.toEmbedding

/-- Add environment wires in a basis state. -/
def attach (A : Ports) (z : Wire Z Q) : Device Q A (side A Z) := KrausFamily.embed (insertAt A z)

/-- Discard the environment wires. -/
def release (B Z : Ports) : Device Q (side B Z) B :=
  (KrausFamily.traceRight (Wire B Q) (Wire Z Q)).reindex (split B Z Q) (Equiv.refl _)

/-- The environment does not change. -/
def still (Q Z : Ports) : Device Q Z Z := KrausFamily.single 1

theorem still_tp : (still Q Z).IsTP := Coding.identity_tp Q _

theorem attach_tp (z : Wire Z Q) : (attach A z).IsTP := KrausFamily.isTP_embed _

theorem release_tp : (release (Q := Q) B Z).IsTP := KrausFamily.isTP_traceRight.reindex _ _

theorem release_pull (X : Act Q B B) :
    (release B Z).adjoint.map X = beside X (1 : Act Q Z Z) := by
  have e := pull_reindex (KrausFamily.traceRight (Wire B Q) (Wire Z Q)) (split B Z Q)
    (Equiv.refl _) X
  rw [trace_pull] at e
  exact e

/-- One entry of the environment at the input, for a given observable of the environment at the
output. -/
def slice (N : Act Q Z Z) (i j : Wire Z Q) :
    Pull Q (side A Z) (side B Z) →ₗ[ℂ] Pull Q A B where
  toFun P :=
    { toFun := fun M => (P (beside M N)).submatrix (insertAt A i) (insertAt A j)
      map_add' := by
        intro X Y
        have h : beside (X + Y) N = beside X N + beside Y N := by
          rw [beside, Matrix.add_kronecker]; rfl
        rw [h, map_add]
        rfl
      map_smul' := by
        intro a X
        have h : beside (a • X) N = a • beside X N := by
          rw [beside, Matrix.smul_kronecker]; rfl
        rw [h, map_smul]
        rfl }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_apply (N : Act Q Z Z) (i j : Wire Z Q) (P : Pull Q (side A Z) (side B Z))
    (M : Act Q B B) :
    slice N i j P M = (P (beside M N)).submatrix (insertAt A i) (insertAt A j) := rfl

theorem slice_pair (N : Act Q Z Z) (i j : Wire Z Q) (L : Pull Q A B) (R : Pull Q Z Z) :
    slice N i j (pullPair L R) = R N i j • L := by
  apply LinearMap.ext
  intro M
  rw [slice_apply, pullPair_apply]
  ext x y
  exact mul_comm _ _

/-- The adjoint map of a run between blank and discarded environment wires. -/
theorem closed_pull (z : Wire Z Q) (K : Device Q (side A Z) (side B Z)) :
    ((release B Z).comp (K.comp (attach A z))).adjoint.map = slice 1 z z K.adjoint.map := by
  apply LinearMap.ext
  intro M
  rw [pull_comp, pull_comp, release_pull, attach, embed_pull]
  rfl

theorem closed_tp (z : Wire Z Q) {K : Device Q (side A Z) (side B Z)} (h : K.IsTP) :
    ((release B Z).comp (K.comp (attach A z))).IsTP :=
  release_tp.comp (h.comp (attach_tp z))

theorem beside_slices (P : Pull Q (side A Z) (side B Z)) (N : Act Q Z Z) (M : Act Q B B) :
    P (beside M N) = ∑ i, ∑ j, beside (slice N i j P M) (Matrix.single i j 1) := by
  ext x y
  have h (i j : Wire Z Q) : beside (slice N i j P M) (Matrix.single i j (1 : ℂ)) x y =
      if j = (split A Z Q y).2 then
        if i = (split A Z Q x).2 then P (beside M N) x y else 0 else 0 := by
    change P (beside M N) ((split A Z Q).symm ((split A Z Q x).1, i))
      ((split A Z Q).symm ((split A Z Q y).1, j)) *
        (Matrix.single i j (1 : ℂ) : Act Q Z Z) (split A Z Q x).2 (split A Z Q y).2 = _
    by_cases hj : j = (split A Z Q y).2
    · by_cases hi : i = (split A Z Q x).2
      · subst hj hi
        rw [Matrix.single_apply_same, mul_one, Prod.mk.eta, Prod.mk.eta,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp
      rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hi h.1), mul_zero, ite_eq_right hi,
        ite_self]
    rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hj h.2), mul_zero, ite_eq_right hj]
  simp only [Matrix.sum_apply, h, sum_ite_eq', mem_univ, ite_true]

theorem slice_comp (z : Wire Z Q) (P : Pull Q (side A Z) (side B Z))
    (S : Pull Q (side B Z) (side C Z)) (N : Act Q Z Z) :
    slice N z z (P.comp S) =
      ∑ i, ∑ j, (slice (Matrix.single i j 1) z z P).comp (slice N i j S) := by
  apply LinearMap.ext
  intro M
  rw [slice_apply, LinearMap.comp_apply, beside_slices S N M]
  simp only [map_sum, LinearMap.sum_apply]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  rfl

/-!
### Maps acting on the computation within a given space
-/

/-- Every map on the environment, tensored with maps in `V` and summed. -/
def ambient (Z : Ports) (V : PullSpace Q A B) : PullSpace Q (side A Z) (side B Z) :=
  paired weaving V ⊤

theorem ambient_mem {V : PullSpace Q A B} {L : Pull Q A B} (h : L ∈ V) (R : Pull Q Z Z) :
    pullPair L R ∈ ambient Z V := paired_mem weaving h Submodule.mem_top

theorem ambient_mono {V W : PullSpace Q A B} (h : V ≤ W) : ambient Z V ≤ ambient Z W :=
  paired_le fun _ hl R _ => ambient_mem (h hl) R

theorem ambient_comp {V : PullSpace Q A B} {W : PullSpace Q B C}
    {P : Pull Q (side A Z) (side B Z)} {S : Pull Q (side B Z) (side C Z)}
    (hp : P ∈ ambient Z V) (hs : S ∈ ambient Z W) :
    P.comp S ∈ ambient Z (paired cascade V W) := by
  refine paired_of_span (f := cascade) ?_ hp hs
  rintro _ ⟨L, hl, R, _, rfl⟩ _ ⟨M, hm, N, _, rfl⟩
  change (pullPair L R).comp (pullPair M N) ∈ _
  rw [← pullPair_comp]
  exact ambient_mem (paired_mem cascade hl hm) _

theorem slice_mem {V : PullSpace Q A B} {P : Pull Q (side A Z) (side B Z)}
    (h : P ∈ ambient Z V) (N : Act Q Z Z) (i j : Wire Z Q) : slice N i j P ∈ V := by
  have hh : ambient Z V ≤ V.comap (slice N i j) := by
    refine paired_le fun L hl R _ => ?_
    change slice N i j (pullPair L R) ∈ V
    rw [slice_pair]
    exact V.smul_mem _ hl
  exact hh h

theorem slice_one {S : Pull Q (side A Z) (side B Z)} (h : S 1 = 1) (i j : Wire Z Q) :
    slice 1 i j S 1 = (if i = j then (1 : ℂ) else 0) • (1 : Act Q A A) := by
  have ho : beside (1 : Act Q B B) (1 : Act Q Z Z) = 1 := by
    rw [beside, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [slice_apply, ho, h]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hi : insertAt A i x = insertAt A j y ↔ x = y ∧ i = j := by
    change (split A Z Q).symm (x, i) = (split A Z Q).symm (y, j) ↔ _
    rw [(split A Z Q).symm.injective.eq_iff, Prod.mk.injEq]
  simp only [hi]
  split_ifs <;> simp_all

/-- A run with an environment, cut in two parts: the two closed maps are a combination of products
in which every second factor preserves the identity. -/
theorem cut_slice {V : PullSpace Q A B} {W : PullSpace Q B C} (z : Wire Z Q)
    {P : Pull Q (side A Z) (side B Z)} {S : Pull Q (side B Z) (side C Z)}
    (hp : P ∈ ambient Z V) (hs : S ∈ ambient Z W) (h : S 1 = 1)
    {I : Pull Q B C} (hi : I ∈ W) (h₁ : I 1 = 1) :
    (slice 1 z z P, slice 1 z z (P.comp S)) ∈ cutPairs V W := by
  have he : slice 1 z z P =
      ∑ i, ∑ j, (if i = j then (1 : ℂ) else 0) • slice (Matrix.single i j 1) z z P := by
    apply LinearMap.ext
    intro M
    simp only [ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true,
      LinearMap.sum_apply, slice_apply]
    have ho : beside M (1 : Act Q Z Z) =
        ∑ i, beside M (Matrix.single i i (1 : ℂ) : Act Q Z Z) := by
      ext x y
      simp only [Matrix.sum_apply]
      change M (split B Z Q x).1 (split B Z Q y).1 *
          (1 : Act Q Z Z) (split B Z Q x).2 (split B Z Q y).2 =
        ∑ i, M (split B Z Q x).1 (split B Z Q y).1 *
          (Matrix.single i i (1 : ℂ) : Act Q Z Z) (split B Z Q x).2 (split B Z Q y).2
      rw [← mul_sum, ← Matrix.sum_apply, Matrix.sum_single_one]
    rw [ho, map_sum]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  have hh : (slice 1 z z P, slice 1 z z (P.comp S)) = ∑ i, ∑ j,
      ((if i = j then (1 : ℂ) else 0) • slice (Matrix.single i j 1) z z P,
        (slice (Matrix.single i j 1) z z P).comp (slice 1 i j S)) := by
    apply Prod.ext
    · simp only [Prod.fst_sum]
      exact he
    simp only [Prod.snd_sum]
    exact slice_comp z P S 1
  rw [hh]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    cut_scalar (slice_mem hp _ _ _) (slice_mem hs _ _ _) (slice_one h i j) hi h₁

/-!
### One interaction of the environment with a set of wires
-/

section

variable (s : B → Bool)

/-- The struck wires and the environment on one side, all other wires on the other. -/
def sort (Q Z : Ports) :
    Wire (side B Z) Q ≃ Wire (side (active s) Z) Q × Wire (inactive s) Q where
  toFun x := ((split _ _ Q).symm ((parts s Q (split B Z Q x).1).1, (split B Z Q x).2),
    (parts s Q (split B Z Q x).1).2)
  invFun y := (split B Z Q).symm
    ((parts s Q).symm ((split _ _ Q y.1).1, y.2), (split _ _ Q y.1).2)
  left_inv x := by simp
  right_inv y := by simp

/-- A joint operation on the struck wires and the environment. -/
def interact (K : Device Q (side (active s) Z) (side (active s) Z)) :
    Device Q (side B Z) (side B Z) :=
  (K.prod (KrausFamily.single (1 : Act Q (inactive s) (inactive s)))).reindex
    (sort s Q Z) (sort s Q Z)

theorem interact_tp {K : Device Q (side (active s) Z) (side (active s) Z)} (h : K.IsTP) :
    (interact s K).IsTP :=
  (h.prod (Coding.identity_tp Q _)).reindex _ _

def liftBoth : Act Q (side (active s) Z) (side (active s) Z) →ₗ[ℂ]
    Act Q (side B Z) (side B Z) where
  toFun M := (M ⊗ₖ (1 : Act Q (inactive s) (inactive s))).submatrix (sort s Q Z) (sort s Q Z)
  map_add' _ _ := by rw [Matrix.add_kronecker]; rfl
  map_smul' _ _ := by rw [Matrix.smul_kronecker, RingHom.id_apply]; rfl

theorem liftBoth_beside (M : Act Q (active s) (active s)) (N : Act Q Z Z) :
    liftBoth s (beside M N) = beside (liftActive s M) N := by
  ext x y
  change M _ _ * N _ _ * _ = M _ _ * _ * N _ _
  exact mul_right_comm _ _ _

theorem liftBoth_mem (M : Act Q (side (active s) Z) (side (active s) Z)) :
    liftBoth s M ∈ parallel (onMask s Q) (⊤ : Space Q Z Z) := by
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => ?_
  rw [side_single, liftBoth_beside]
  exact parallel_mem (lift_mem s _) Submodule.mem_top

theorem cross_parallel {U : Space Q B B} {V : Space Q D D} :
    cross (parallel U V) ≤ paired weaving (cross U) (cross V) := by
  have hid (T : Pull Q (side B D) (side B D)) : LinearMap.id.comp T = T := LinearMap.id_comp T
  apply Submodule.span_le.mpr
  rintro _ ⟨M, hm, N, hn, rfl⟩
  have hh := sandwich_left (L := LinearMap.id) (V := paired weaving (cross U) (cross V)) N ?_ hm
  · rwa [hid] at hh
  rintro _ ⟨X, hx, Y, hy, rfl⟩
  refine sandwich_right _ ?_ hn
  rintro _ ⟨X', hx', Y', hy', rfl⟩
  rw [hid, ← pullPair_sandwich]
  exact paired_mem weaving (cross_mem hx hx') (cross_mem hy hy')

theorem interact_mem (K : Device Q (side (active s) Z) (side (active s) Z)) :
    (interact s K).adjoint.map ∈ ambient Z (cross (onMask s Q)) := by
  have h : (interact s K).adjoint.map ∈ cross (parallel (onMask s Q) (⊤ : Space Q Z Z)) :=
    cross_pull _ fun i => liftBoth_mem s (K.op i.1)
  exact paired_le (fun _ hl R _ => ambient_mem hl R) (cross_parallel h)

end

end Environment

/-!
## The noise of a run, one interaction per time step
-/

open Environment

theorem Net.interact_response (h : J → Bool) (u : Net G J A B) (ht : u.ticks = 1)
    (K : Device Q (side (active (u.struck h)) Z) (side (active (u.struck h)) Z)) :
    ((interact (u.struck h) K).comp (tensorDevice u.ideal (still Q Z))).adjoint.map ∈
      ambient Z (u.response h) := by
  have he : ((interact (u.struck h) K).comp (tensorDevice u.ideal (still Q Z))).adjoint.map =
      (pullPair u.ideal.adjoint.map (still Q Z).adjoint.map).comp
        (interact (u.struck h) K).adjoint.map := by
    rw [pullPair_pull]
    exact LinearMap.ext (pull_comp _ _)
  rw [he]
  have hh : ambient Z (cross (onMask (u.struck h) Q)) ≤ (ambient Z (u.response h)).comap
      (cascade (pullPair u.ideal.adjoint.map (still Q Z).adjoint.map)) := by
    refine paired_le fun L hl R _ => ?_
    change (pullPair u.ideal.adjoint.map (still Q Z).adjoint.map).comp (pullPair L R) ∈
      ambient Z (u.response h)
    rw [← pullPair_comp]
    exact ambient_mem (u.post_mask h ht hl) _
  exact hh (interact_mem _ K)

namespace Rows

/-- One trace-preserving map per time step, on the struck wires and the environment `Z`. -/
def Coupling (Z : Ports) (h : J → Bool) : {A B : Ports} → Rows G J A B → Type 1
  | _, _, .last s _ =>
    {K : Device Q (side (active (s.struck h)) Z) (side (active (s.struck h)) Z) // K.IsTP}
  | _, _, .cons s _ t =>
    {K : Device Q (side (active (s.struck h)) Z) (side (active (s.struck h)) Z) // K.IsTP} ×
      Coupling Z h t

/-- The noisy run on the computation and the environment. -/
def couple (Z : Ports) (h : J → Bool) :
    {A B : Ports} → (t : Rows G J A B) → t.Coupling Z h → Device Q (side A Z) (side B Z)
  | _, _, .last s _, d =>
    (interact (s.struck h) d.val).comp (tensorDevice s.ideal (still Q Z))
  | _, _, .cons s _ t, d =>
    (couple Z h t d.2).comp
      ((interact (s.struck h) d.1.val).comp (tensorDevice s.ideal (still Q Z)))

variable {h : J → Bool}

theorem couple_tp (t : Rows G J A B) (d : t.Coupling Z h) : (t.couple Z h d).IsTP := by
  have hs {A B : Ports} (s : Net G J A B) : (tensorDevice s.ideal (still Q Z)).IsTP :=
    (s.ideal_tp.prod still_tp).reindex _ _
  induction t with
  | last s _ => exact (interact_tp _ d.property).comp (hs s)
  | cons s _ t ih => exact (ih d.2).comp ((interact_tp _ d.1.property).comp (hs s))

theorem couple_mem (t : Rows G J A B) (d : t.Coupling Z h) :
    (t.couple Z h d).adjoint.map ∈ ambient Z (t.net.response h) := by
  have he {A B C : Ports} (R : Device Q B C) (L : Device Q A B) :
      (R.comp L).adjoint.map = L.adjoint.map.comp R.adjoint.map := LinearMap.ext (pull_comp _ _)
  induction t with
  | last s ht => exact s.interact_response h ht d.val
  | cons s ht t ih =>
    rw [couple, he]
    exact ambient_mono (paired_le fun _ hl _ hr => Net.response_seq hl hr)
      (ambient_comp (s.interact_response h ht d.1.val) (ih d.2))

/-- The environment before the cut is the environment after the cut. -/
theorem couple_append (t : Rows G J A B) (v : Rows G J B C) (d : (t.append v).Coupling Z h) :
    ∃ (a : t.Coupling Z h) (b : v.Coupling Z h),
      ((t.append v).couple Z h d).map = (v.couple Z h b).map.comp (t.couple Z h a).map := by
  induction t with
  | last s ht => exact ⟨d.1, d.2, LinearMap.ext (KrausFamily.map_comp _ _)⟩
  | cons s ht t ih =>
    obtain ⟨a, b, he⟩ := ih v d.2
    refine ⟨(d.1, a), b, ?_⟩
    apply LinearMap.ext
    intro M
    have hh := LinearMap.congr_fun he
    simp only [LinearMap.comp_apply] at hh
    simp only [append, couple, KrausFamily.map_comp, LinearMap.comp_apply, hh]

/-- An adversary with memory: a set of environment wires, their blank state at the start, and one
trace-preserving map per time step on the struck wires and the environment. -/
structure Adversary (t : Rows G J A B) (h : J → Bool) where
  environment : Ports
  blank : Wire environment Q
  act : t.Coupling environment h

namespace Adversary

variable {t : Rows G J A B}

/-- The run on the computation alone. The environment is blank at the start and discarded at the
end. -/
def channel (d : t.Adversary h) : Device Q A B :=
  (release B d.environment).comp ((t.couple d.environment h d.act).comp (attach A d.blank))

theorem channel_tp (d : t.Adversary h) : d.channel.IsTP := closed_tp _ (t.couple_tp d.act)

theorem channel_pull (d : t.Adversary h) : d.channel.adjoint.map =
    slice 1 d.blank d.blank (t.couple d.environment h d.act).adjoint.map := closed_pull _ _

theorem channel_mem (d : t.Adversary h) : d.channel.adjoint.map ∈ t.net.response h := by
  rw [channel_pull]
  exact slice_mem (t.couple_mem d.act) _ _ _

/-- A run cut in two parts, with an environment that crosses the cut. -/
theorem cut {v : Rows G J B C} (d : (t.append v).Adversary h) :
    ∃ K : Device Q A B, K.IsTP ∧ K.adjoint.map ∈ t.net.response h ∧
      (K.adjoint.map, d.channel.adjoint.map) ∈
        cutPairs (t.net.response h) (v.net.response h) := by
  obtain ⟨a, b, he⟩ := t.couple_append v d.act
  let x : t.Adversary h := ⟨d.environment, d.blank, a⟩
  let y : v.Adversary h := ⟨d.environment, d.blank, b⟩
  refine ⟨x.channel, x.channel_tp, x.channel_mem, ?_⟩
  have hs : ((t.append v).couple d.environment h d.act).adjoint.map =
      (t.couple _ h a).adjoint.map.comp (v.couple _ h b).adjoint.map := by
    have hc : ((v.couple _ h b).comp (t.couple _ h a)).adjoint.map =
        (t.couple _ h a).adjoint.map.comp (v.couple _ h b).adjoint.map :=
      LinearMap.ext (pull_comp _ _)
    rw [← hc]
    exact pull_of_map (he.trans (LinearMap.ext (KrausFamily.map_comp _ _)).symm)
  rw [x.channel_pull, d.channel_pull, hs]
  exact cut_slice d.blank (t.couple_mem a) (v.couple_mem b) (pull_one _ (v.couple_tp b))
    y.channel_mem (pull_one _ y.channel_tp)

end Adversary

/-! Memoryless noise is noise with an environment that never interacts. -/

theorem _root_.FTQCLean.AharonovBenOr.LevelReduction.Environment.interact_tensor (s : B → Bool)
    (K : Device Q (active s) (active s)) :
    (interact s (tensorDevice K (still Q Z))).adjoint.map =
      (tensorDevice (jointLift s K) (still Q Z)).adjoint.map := by
  rw [pull_sum, pull_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : (interact s (tensorDevice K (still Q Z))).op i =
      (tensorDevice (jointLift s K) (still Q Z)).op i := liftBoth_beside s (K.op i.1.1) 1
  rw [h]

def Noise.coupling (Z : Ports) : {A B : Ports} → {t : Rows G J A B} → t.Noise h → t.Coupling Z h
  | _, _, .last _ _, d =>
    ⟨tensorDevice d.val (still Q Z), (d.property.prod still_tp).reindex _ _⟩
  | _, _, .cons _ _ _, d =>
    (⟨tensorDevice d.1.val (still Q Z), (d.1.property.prod still_tp).reindex _ _⟩,
      Noise.coupling Z d.2)

theorem couple_coupling (t : Rows G J A B) (d : t.Noise h) :
    (t.couple Z h (d.coupling Z)).adjoint.map =
      pullPair (t.operate h d).adjoint.map (still Q Z).adjoint.map := by
  have he {A B C : Ports} (R : Device Q B C) (L : Device Q A B) :
      (R.comp L).adjoint.map = L.adjoint.map.comp R.adjoint.map := LinearMap.ext (pull_comp _ _)
  have hi : (still Q Z).adjoint.map = LinearMap.id := by
    apply LinearMap.ext
    intro M
    change (KrausFamily.single (1 : Act Q Z Z)ᴴ).map M = M
    simp [KrausFamily.map_single]
  have hs {A B : Ports} (K : Device Q B B) (s : Net G J A B) :
      (pullPair s.ideal.adjoint.map (still Q Z).adjoint.map).comp
        (pullPair K.adjoint.map (still Q Z).adjoint.map) =
      pullPair (K.comp s.ideal).adjoint.map (still Q Z).adjoint.map := by
    rw [← pullPair_comp, he, hi]
    rfl
  induction t with
  | last s _ =>
    rw [couple, he, Noise.coupling, interact_tensor, ← pullPair_pull, ← pullPair_pull, hs]
    rfl
  | cons s _ t ih =>
    rw [couple, he, he, Noise.coupling, interact_tensor, ← pullPair_pull, ← pullPair_pull, hs, ih,
      ← pullPair_comp, operate, he (t.operate h d.2), hi]
    rfl

def Noise.adversary {t : Rows G J A B} (d : t.Noise h) : t.Adversary h where
  environment := start
  blank i := Empty.elim i
  act := d.coupling start

theorem Noise.channel_pull {t : Rows G J A B} (d : t.Noise h) :
    d.adversary.channel.adjoint.map = (t.operate h d).adjoint.map := by
  have hh (z : Wire start Q) :
      slice 1 z z (t.couple start h (d.coupling start)).adjoint.map =
        (t.operate h d).adjoint.map := by
    rw [couple_coupling, slice_pair, pull_one _ still_tp, Matrix.one_apply_eq, one_smul]
  exact (Adversary.channel_pull _).trans (hh _)

theorem Noise.channel_map {t : Rows G J A B} (d : t.Noise h) :
    d.adversary.channel.map = (t.operate h d).map := map_of_pull d.channel_pull

end Rows

end

end FTQCLean.AharonovBenOr.LevelReduction

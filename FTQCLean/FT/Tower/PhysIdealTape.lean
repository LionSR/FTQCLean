/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysIdealOut

/-!
# The physical circuit of the single-shot engine: the law of the tape quantities

The protocol bound `SingleShotCSS.TeleTowerBound.tvDist_born_init_le` takes a probability law
`ν` on a sample space together with initial points `π0`, ancilla halves `u₁`, `u₂`, and three
hypotheses: the initial points have zero syndrome (`hπ0`), each ancilla pair satisfies the pair
relation of its gate (`hpair`), and the joint read-outs of the initial points are uniform on a
logical subspace of the read-outs of all blocks (`hπ`). This file proves the three for the tape
quantities of the physical circuit (`Spec.tapeInit`, `Spec.tapeAncL`, `Spec.tapeAncR`) under the
uniform tape on the labels, for the hypergraph-product codes `hgp H H` (Gottesman
`arXiv:1310.2984v3`, Section 6).

The physical circuit prepares the initial blocks in pairs, by the encoding network of the code
of each initial pair. The hypotheses are therefore on the pair codes:

* `hV0`: the two halves of every point of the CSS state of an initial pair code have zero
  syndrome for `hgp H H`;
* `hA`: the code of the ancilla pair of gate `k` is the ancilla code `(G k).anc` of the gate.

The read-outs of the initial points are uniform on the logical subspace of the initial state
(`initReadSpace`), the joint read-outs of the points of the CSS states of the initial pairs, which
need not be a product over the blocks.

## Main definitions

* `initReadMap`, `initReadSpace`: the joint read-out of the initial points and its image, the
  logical subspace of the initial state; `pairRead`: the read-outs of the two halves of a pair.

## Main statements

* `mem_initReadSpace_iff_pairRead`: the logical subspace of the initial state, pair by pair.
* `initReadSpace_prod_le_jointSpace`, `exists_mem_initReadSpace_prod_eq`: the joint read-outs of
  both parts of the initial points lie in the phase-space description `LogicalCSS.jointSpace` of
  the logical subspace of the read-outs of their `X` parts, and agree with it on the blocks
  holding initial pairs.
* `Spec.pushforward_toF_unifLabTape`: the uniform tape is uniform on the bit vectors.
* `Spec.hgpSympCheck_tapeInit` (`hπ0`), `Spec.frame_tapeAncL_add_tapeAncR_mem` (`hpair`),
  `Spec.pushforward_tapeInit` (`hπ`).

This file adds no restriction beyond the scope restriction of
`FTQCLean.FT.Tower.PhysCircuit`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 6.
-/

open Finset CSSTower SingleShotCSS HGPSSF CircuitMemory SingleShotBlocks.BlockCSS
open scoped Matrix

namespace SingleShotBlocks.Phys

theorem halfL_eq_mk {Q : Type} (y : Symp (Q ⊕ Q) F2) :
    halfL y = Symp.mk (fun q => Symp.x y (.inl q)) (fun q => Symp.z y (.inl q)) := by
  funext s
  cases s <;> rfl

theorem halfR_eq_mk {Q : Type} (y : Symp (Q ⊕ Q) F2) :
    halfR y = Symp.mk (fun q => Symp.x y (.inr q)) (fun q => Symp.z y (.inr q)) := by
  funext s
  cases s <;> rfl

/-- The first block of `pairSymp p` is `halfL p`. -/
theorem fstBlock_pairSymp_eq_halfL {Q : Type} (p : Symp (Q ⊕ Q) F2) :
    fstBlock (pairSymp p) = halfL p := by
  funext q
  rcases q with q | q <;> rfl

/-- The second block of `pairSymp p` is `halfR p`. -/
theorem sndBlock_pairSymp_eq_halfR {Q : Type} (p : Symp (Q ⊕ Q) F2) :
    sndBlock (pairSymp p) = halfR p := by
  funext q
  rcases q with q | q <;> rfl

section InitRead

variable {Q : Type} {B Ni : ℕ} {O : Type} [AddCommGroup O] [Module F2 O]

/-- **The joint read-out of the initial points**: for points `p j` of the initial pairs, the
read-outs by `rd` of all blocks when the halves of `p j` are placed on the blocks `i₁ j`, `i₂ j`
(`initBlock`). -/
def initReadMap (rd : Symp Q F2 →ₗ[F2] O) (i₁ i₂ : Fin Ni → Fin B) :
    (Fin Ni → Symp (Q ⊕ Q) F2) →ₗ[F2] (Fin B → O) :=
  LinearMap.pi fun i => rd ∘ₗ initBlock i₁ i₂ (fun j => halfL ∘ₗ LinearMap.proj j)
    (fun j => halfR ∘ₗ LinearMap.proj j) i

theorem initReadMap_apply (rd : Symp Q F2 →ₗ[F2] O) (i₁ i₂ : Fin Ni → Fin B)
    (p : Fin Ni → Symp (Q ⊕ Q) F2) (i : Fin B) :
    initReadMap rd i₁ i₂ p i =
      rd (initBlock i₁ i₂ (fun j => halfL (p j)) (fun j => halfR (p j)) i) := by
  simp only [initReadMap, initBlock, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.add_apply, apply_ite (fun f :
      (Fin Ni → Symp (Q ⊕ Q) F2) →ₗ[F2] Symp Q F2 => f p), LinearMap.zero_apply]
  rfl

/-- The joint read-out of the point `q` of one initial pair `j`. -/
theorem initReadMap_single (rd : Symp Q F2 →ₗ[F2] O) (i₁ i₂ : Fin Ni → Fin B) (j : Fin Ni)
    (q : Symp (Q ⊕ Q) F2) :
    initReadMap rd i₁ i₂ (Pi.single j q) =
      fun i => rd (initBlock i₁ i₂ (Pi.single j (halfL q)) (Pi.single j (halfR q)) i) := by
  funext i
  rw [initReadMap_apply]
  congr 2
  · exact funext fun j' => Pi.apply_single (fun _ => halfL) (fun _ => map_zero _) j q j'
  · exact funext fun j' => Pi.apply_single (fun _ => halfR) (fun _ => map_zero _) j q j'

/-- **The read-outs of the two halves of a pair**: `rd` of the first block and `rd` of the
second block. -/
def pairRead (rd : Symp Q F2 →ₗ[F2] O) : Symp (Q ⊕ Q) F2 →ₗ[F2] O × O :=
  (rd ∘ₗ halfL).prod (rd ∘ₗ halfR)

theorem pairRead_apply (rd : Symp Q F2 →ₗ[F2] O) (p : Symp (Q ⊕ Q) F2) :
    pairRead rd p = (rd (halfL p), rd (halfR p)) :=
  rfl

variable [Fintype Q]

/-- **The logical subspace of the initial state**: the joint read-outs `initReadMap rd i₁ i₂` of
all choices of a point of the CSS state of the code `V j` of every initial pair `j`. It is a
subspace of the read-outs of all blocks together, not a product over the blocks: for an encoded
Bell pair on two blocks it holds the equal read-outs of the two blocks. -/
def initReadSpace (rd : Symp Q F2 →ₗ[F2] O) (i₁ i₂ : Fin Ni → Fin B)
    (V : Fin Ni → LinearCode F2 (Q ⊕ Q)) : Submodule F2 (Fin B → O) :=
  (Submodule.pi Set.univ fun j => cssPhase (V j)).map (initReadMap rd i₁ i₂)

theorem mem_initReadSpace {rd : Symp Q F2 →ₗ[F2] O} {i₁ i₂ : Fin Ni → Fin B}
    {V : Fin Ni → LinearCode F2 (Q ⊕ Q)} {y : Fin B → O} :
    y ∈ initReadSpace rd i₁ i₂ V ↔
      ∃ p : Fin Ni → Symp (Q ⊕ Q) F2, (∀ j, p j ∈ cssPhase (V j)) ∧
        y = fun i => rd (initBlock i₁ i₂ (fun j => halfL (p j)) (fun j => halfR (p j)) i) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, fun j => hp j (Set.mem_univ j), funext fun i => initReadMap_apply rd i₁ i₂ p i⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, fun j _ => hp j, funext fun i => initReadMap_apply rd i₁ i₂ p i⟩

/-- The joint read-out of a point of the CSS state of one initial pair lies in the logical
subspace of the initial state. -/
theorem initRead_single_mem (rd : Symp Q F2 →ₗ[F2] O) (i₁ i₂ : Fin Ni → Fin B)
    (V : Fin Ni → LinearCode F2 (Q ⊕ Q)) {j : Fin Ni} {q : Symp (Q ⊕ Q) F2}
    (hq : q ∈ cssPhase (V j)) :
    (fun i => rd (initBlock i₁ i₂ (Pi.single j (halfL q)) (Pi.single j (halfR q)) i)) ∈
      initReadSpace rd i₁ i₂ V := by
  refine ⟨Pi.single j q, fun j' _ => ?_, initReadMap_single rd i₁ i₂ j q⟩
  by_cases h : j' = j
  · subst h
    rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    exact Submodule.zero_mem _

/-- **The logical subspace of the initial state, pair by pair**: for distinct initial blocks, a
joint read-out `y` lies in `initReadSpace` exactly when, for every pair `j`, the read-outs of its
two blocks are the read-outs of the two halves of a point of the CSS state of `V j`, and every
block holding no half of a pair reads `0`. -/
theorem mem_initReadSpace_iff_pairRead {rd : Symp Q F2 →ₗ[F2] O} {i₁ i₂ : Fin Ni → Fin B}
    (hinj : Function.Injective (Sum.elim i₁ i₂)) {V : Fin Ni → LinearCode F2 (Q ⊕ Q)}
    {y : Fin B → O} :
    y ∈ initReadSpace rd i₁ i₂ V ↔
      (∀ j, (y (i₁ j), y (i₂ j)) ∈ (BlockCSS.cssPhase (V j)).map (pairRead rd)) ∧
        ∀ i, (∀ j, i₁ j ≠ i ∧ i₂ j ≠ i) → y i = 0 := by
  rw [mem_initReadSpace]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun j => ⟨p j, hp j, ?_⟩, fun i hi => ?_⟩
    · simp only [pairRead_apply, initBlock_left hinj, initBlock_right hinj]
    · simp only [initBlock_of_forall_ne _ _ hi, map_zero]
  · rintro ⟨hy, h0⟩
    choose p hp hpy using hy
    refine ⟨p, hp, funext fun i => ?_⟩
    by_cases h1 : ∃ j, i₁ j = i
    · obtain ⟨j, rfl⟩ := h1
      rw [initBlock_left hinj]
      exact (congrArg Prod.fst (hpy j)).symm
    by_cases h2 : ∃ j, i₂ j = i
    · obtain ⟨j, rfl⟩ := h2
      rw [initBlock_right hinj]
      exact (congrArg Prod.snd (hpy j)).symm
    push Not at h1 h2
    rw [h0 i fun j => ⟨h1 j, h2 j⟩, initBlock_of_forall_ne _ _ fun j => ⟨h1 j, h2 j⟩, map_zero]

omit [Fintype Q] in
/-- **The pairing with the read-out of one initial pair**: the pairing of the read-outs `rd` of
the point `u` of initial pair `j`, placed on its blocks, with values `z` on the blocks is the
sum of the pairings on the two blocks of the pair. -/
theorem piPair_initReadMap_single {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0]
    [AddCommGroup Y0] [Module F2 Y0] (β : X0 →ₗ[F2] Y0 →ₗ[F2] F2) (rd : Symp Q F2 →ₗ[F2] X0)
    (i₁ i₂ : Fin Ni → Fin B) (j : Fin Ni) (u : Symp (Q ⊕ Q) F2) (z : Fin B → Y0) :
    LogicalCSS.piPair β (initReadMap rd i₁ i₂ (Pi.single j u)) z =
      β (rd (halfL u)) (z (i₁ j)) + β (rd (halfR u)) (z (i₂ j)) := by
  have h : ∀ i, β (rd (initBlock i₁ i₂ (Pi.single j (halfL u)) (Pi.single j (halfR u)) i)) (z i) =
      (if i₁ j = i then β (rd (halfL u)) (z (i₁ j)) else 0) +
        (if i₂ j = i then β (rd (halfR u)) (z (i₂ j)) else 0) := by
    intro i
    rw [initBlock_single, map_add, map_add, LinearMap.add_apply]
    congr 1 <;> split_ifs with h <;> simp [h]
  simp only [initReadMap_single, LogicalCSS.piPair_apply, h, sum_add_distrib, sum_ite_eq,
    mem_univ, ↓reduceIte]

section Joint

variable {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [AddCommGroup Y0] [Module F2 Y0]
  (rdx : Symp Q F2 →ₗ[F2] X0) (rdz : Symp Q F2 →ₗ[F2] Y0) (β : X0 →ₗ[F2] Y0 →ₗ[F2] F2)
  (Sf : Submodule F2 (Symp Q F2))
  (hβ : ∀ u ∈ Sf, ∀ v ∈ Sf, β (rdx u) (rdz v) = Symp.x u ⬝ᵥ Symp.z v)
  {i₁ i₂ : Fin Ni → Fin B} (hinj : Function.Injective (Sum.elim i₁ i₂))
  (V : Fin Ni → LinearCode F2 (Q ⊕ Q))
  (hVf : ∀ j, ∀ p ∈ cssPhase (V j), halfL p ∈ Sf ∧ halfR p ∈ Sf)

include hβ hinj hVf in
/-- **The joint read-outs of the initial state lie in its phase-space description**: the joint
read-outs of both parts of the points of the CSS states of the initial pairs lie in the
phase-space description `jointSpace β` of the logical subspace of the read-outs of their `X`
parts, when the halves of these points lie in a subspace `Sf` on which the pairing `β` of the
read-outs `rdx`, `rdz` is the dot product of the `X` and the `Z` parts (`hβ`). -/
theorem initReadSpace_prod_le_jointSpace :
    initReadSpace (rdx.prod rdz) i₁ i₂ V ≤
      LogicalCSS.jointSpace β (initReadSpace rdx i₁ i₂ V) := by
  rintro _ ⟨p, hp, rfl⟩
  have hp' : ∀ j, p j ∈ cssPhase (V j) := fun j => hp j (Set.mem_univ j)
  refine LogicalCSS.mem_jointSpace.2 ⟨⟨p, hp, funext fun i => ?_⟩, ?_⟩
  · rw [LogicalCSS.xPart_apply, initReadMap_apply, initReadMap_apply]
    rfl
  rw [LogicalCSS.mem_annih]
  rintro _ ⟨p', hp'', rfl⟩
  rw [← Finset.univ_sum_single p', map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hpj := hp'' j (Set.mem_univ j)
  rw [piPair_initReadMap_single, LogicalCSS.zPart_apply, LogicalCSS.zPart_apply,
    initReadMap_apply, initReadMap_apply, initBlock_left hinj, initBlock_right hinj]
  simp only [LinearMap.coe_prod, Function.prod_apply]
  rw [hβ _ (hVf j _ hpj).1 _ (hVf j _ (hp' j)).1, hβ _ (hVf j _ hpj).2 _ (hVf j _ (hp' j)).2]
  have h0 := LinearCode.mem_dual.1 (hp' j).2 _ hpj.1
  simp only [dotProduct, Fintype.sum_sum_type] at h0 ⊢
  exact h0

include hβ hinj hVf in
/-- **The phase-space description of the initial state is the joint read-out on the occupied
blocks**: every element `s` of `jointSpace β` of the logical subspace of the initial state agrees,
on the blocks holding a half of an initial pair, with a joint read-out of both parts of the points
of the CSS states of the initial pairs, when moreover `rdx` vanishes on the points without `X`
part (`hrdX`) and every value `y` of `rdz` is read from a point of `Sf` without `X` part
(`hsurj`). On the other blocks, which hold the logical `|0⟩`, the joint read-outs vanish while
the `X`-basis component of `jointSpace β` is free. -/
theorem exists_mem_initReadSpace_prod_eq (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0)
    (hsurj : ∀ y, ∃ v ∈ Sf, Symp.x v = 0 ∧ rdz v = y) {s : Fin B → X0 × Y0}
    (hs : s ∈ LogicalCSS.jointSpace β (initReadSpace rdx i₁ i₂ V)) :
    ∃ q ∈ initReadSpace (rdx.prod rdz) i₁ i₂ V,
      ∀ i, (∃ j, i₁ j = i ∨ i₂ j = i) → s i = q i := by
  classical
  obtain ⟨⟨p, hp, hpx⟩, -⟩ := LogicalCSS.mem_jointSpace.1 hs
  have hq0 : initReadMap (rdx.prod rdz) i₁ i₂ p ∈ initReadSpace (rdx.prod rdz) i₁ i₂ V :=
    ⟨p, hp, rfl⟩
  set d := s - initReadMap (rdx.prod rdz) i₁ i₂ p with hd_def
  have hdS : d ∈ LogicalCSS.jointSpace β (initReadSpace rdx i₁ i₂ V) :=
    sub_mem hs (initReadSpace_prod_le_jointSpace rdx rdz β Sf hβ hinj V hVf hq0)
  have hdx : ∀ i, (d i).1 = 0 := by
    intro i
    have h := congrFun hpx i
    rw [LogicalCSS.xPart_apply, initReadMap_apply] at h
    rw [hd_def, Pi.sub_apply, Prod.fst_sub, initReadMap_apply, ← h]
    exact sub_self _
  have hdz := (LogicalCSS.mem_jointSpace.1 hdS).2
  choose c hcS hcx hcz using hsurj
  let r : Fin Ni → Symp (Q ⊕ Q) F2 := fun j =>
    Symp.mk 0 (Sum.elim (Symp.z (c (d (i₁ j)).2)) (Symp.z (c (d (i₂ j)).2)))
  have hL : ∀ j, halfL (r j) = c (d (i₁ j)).2 := fun j =>
    Symp.ext_xz (by rw [hcx]; funext q; rfl) (by funext q; rfl)
  have hR : ∀ j, halfR (r j) = c (d (i₂ j)).2 := fun j =>
    Symp.ext_xz (by rw [hcx]; funext q; rfl) (by funext q; rfl)
  have hr : ∀ j, r j ∈ cssPhase (V j) := by
    intro j
    refine mem_cssPhase.2 ⟨Submodule.zero_mem _, LinearCode.mem_dual.2 fun x hx => ?_⟩
    have hu : Symp.mk x 0 ∈ cssPhase (V j) := mem_cssPhase.2 ⟨hx, Submodule.zero_mem _⟩
    have hW : initReadMap rdx i₁ i₂ (Pi.single j (Symp.mk x 0)) ∈ initReadSpace rdx i₁ i₂ V := by
      rw [initReadMap_single]
      exact initRead_single_mem rdx i₁ i₂ V hu
    have h0 := LogicalCSS.mem_annih.1 hdz _ hW
    rw [piPair_initReadMap_single, LogicalCSS.zPart_apply, LogicalCSS.zPart_apply,
      ← hcz (d (i₁ j)).2, ← hcz (d (i₂ j)).2, hβ _ (hVf j _ hu).1 _ (hcS _),
      hβ _ (hVf j _ hu).2 _ (hcS _)] at h0
    simp only [dotProduct, Fintype.sum_sum_type] at h0 ⊢
    exact h0
  refine ⟨initReadMap (rdx.prod rdz) i₁ i₂ p + initReadMap (rdx.prod rdz) i₁ i₂ r,
    add_mem hq0 ⟨r, fun j _ => hr j, rfl⟩, ?_⟩
  have key : ∀ i (v : Symp Q F2), (d i).2 = rdz v → Symp.x v = 0 → rdx v = 0 →
      s i = initReadMap (rdx.prod rdz) i₁ i₂ p i + (rdx.prod rdz) v := by
    intro i v hz _ hx0
    have hd : d i = (rdx.prod rdz) v := Prod.ext (by rw [hdx]; exact hx0.symm) hz
    rw [← hd, hd_def, Pi.sub_apply, add_sub_cancel]
  rintro i ⟨j, rfl | rfl⟩
  · rw [Pi.add_apply, initReadMap_apply (rdx.prod rdz) i₁ i₂ r, initBlock_left hinj, hL]
    exact key _ _ (hcz _).symm (hcx _) (hrdX _ (hcx _))
  · rw [Pi.add_apply, initReadMap_apply (rdx.prod rdz) i₁ i₂ r, initBlock_right hinj, hR]
    exact key _ _ (hcz _).symm (hcx _) (hrdX _ (hcx _))

end Joint

end InitRead

namespace Spec

/-- The uniform law on the tapes of a finite set of labels. -/
noncomputable def unifLabTape (L : Type) [Fintype L] (_ : L → Bool) : ℝ :=
  1 / 2 ^ Fintype.card L

/-- **The uniform tape is uniform on the bit vectors.** -/
theorem pushforward_toF_unifLabTape (L : Type) [Fintype L] [DecidableEq L] :
    ComposableFT.pushforward (toF (Q := L)) (unifLabTape L) =
      LogicalCSS.unifOn (⊤ : Submodule F2 (L → F2)) := by
  have hbf : ∀ a : F2, bf (decide (a = 1)) = a := by decide
  have hsurj : Function.Surjective (toF (Q := L)) := fun y =>
    ⟨fun l => decide (y l = 1), funext fun l => hbf (y l)⟩
  let e := Equiv.ofBijective _ ⟨toF_injective, hsurj⟩
  funext y
  have hy : toF (e.symm y) = y := e.apply_symm_apply y
  rw [LogicalCSS.unifOn_of_mem Submodule.mem_top, ComposableFT.pushforward, Finset.sum_filter,
    Finset.sum_eq_single (e.symm y)]
  · simp only [hy, ↓reduceIte, unifLabTape]
    rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
      ZMod.card]
    push_cast
    rfl
  · intro ω _ hω
    have hne : toF ω ≠ y := fun h => hω (e.injective (h.trans hy.symm))
    simp only [hne, ↓reduceIte]
  · exact fun h => absurd (mem_univ _) h

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} {CX CZ : Type} (E : Spec B T Nt Ni (Qb κ ι) CX CZ)

/-- **The initial points of the tape have zero syndrome** (`hπ0` of the protocol bound) when the
halves of the points of the CSS states of the initial pair codes have zero syndrome. -/
theorem hgpSympCheck_tapeInit
    (hV0 : ∀ j, ∀ y ∈ cssPhase (E.code (Fin.natAdd Nt j)),
      hgpSympCheck H *ᵥ halfL y = 0 ∧ hgpSympCheck H *ᵥ halfR y = 0)
    (ω : E.Lab → Bool) (i : Fin B) : hgpSympCheck H *ᵥ E.tapeInit ω i = 0 := by
  rw [tapeInit, initBlock, Matrix.mulVec_sum]
  refine sum_eq_zero fun j _ => ?_
  obtain ⟨h1, h2⟩ := hV0 j (E.pairPt ω (Fin.natAdd Nt j)) (encPoint_mem _ _)
  rw [Matrix.mulVec_add]
  split_ifs <;> simp only [h1, h2, Matrix.mulVec_zero, add_zero]

/-- **The ancilla pairs of the tape satisfy the pair relation of their gates** (`hpair` of the
protocol bound; Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449) when the code of the
ancilla pair of gate `k` is the ancilla code of the gate. -/
theorem frame_tapeAncL_add_tapeAncR_mem (G : Fin Nt → HGPCSSGate H)
    (hA : ∀ k, E.code (Fin.castAdd Ni k) = (G k).anc) (ω : E.Lab → Bool) (k : Fin Nt) :
    (G k).frame (E.tapeAncL ω k) + E.tapeAncR ω k ∈ hgpSympStab H := by
  have hm : E.pairPt ω (Fin.castAdd Ni k) ∈ cssPhase (E.code (Fin.castAdd Ni k)) :=
    encPoint_mem _ _
  rw [hA k] at hm
  obtain ⟨hx, hz⟩ := mem_cssPhase.1 hm
  rw [HGPCSSGate.anc] at hx hz
  rw [LinearCode.dual_dual] at hz
  have hx' := FTQCLean.Tower.dual_graphStab_le (hgpEngineCode H)
    (hgpHZ_mulVec_eq_zero_iff_mem_dual H)
    (hgpHX_mulVec_eq_zero_iff_mem_dual H) (G k).isFramePair hx
  rw [FTQCLean.Tower.mem_graphStab_iff] at hx' hz
  rw [tapeAncL, tapeAncR, halfL_eq_mk, halfR_eq_mk, ← hgpEngineCode_sympStab,
    CSSCode.mem_sympStab, HGPCSSGate.frame, FTQCLean.Tower.cssFrame_apply, map_add, map_add,
    Symp.x_mk, Symp.z_mk, add_comm, add_comm ((G k).Lz _)]
  exact ⟨hx'.2, hz.2⟩

variable {O : Type} [AddCommGroup O] [Module F2 O]

/-- The read-outs of the initial points as a linear map of the tape bits. -/
noncomputable def initMap (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) : (E.Lab → F2) →ₗ[F2] (Fin B → O) :=
  LinearMap.pi fun i => rd ∘ₗ initBlock E.init₁ E.init₂
    (fun j => halfL ∘ₗ encPoint (E.enc (Fin.natAdd Nt j)) ∘ₗ
      LinearMap.funLeft F2 F2 (E.lEP (Fin.natAdd Nt j)))
    (fun j => halfR ∘ₗ encPoint (E.enc (Fin.natAdd Nt j)) ∘ₗ
      LinearMap.funLeft F2 F2 (E.lEP (Fin.natAdd Nt j))) i

theorem initMap_apply (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (t : E.Lab → F2) (i : Fin B) :
    E.initMap rd t i = rd (initBlock E.init₁ E.init₂
      (fun j => halfL (encPoint (E.enc (Fin.natAdd Nt j)) (t ∘ E.lEP (Fin.natAdd Nt j))))
      (fun j => halfR (encPoint (E.enc (Fin.natAdd Nt j)) (t ∘ E.lEP (Fin.natAdd Nt j)))) i) := by
  simp only [initMap, initBlock, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.add_apply, apply_ite (fun f :
      (E.Lab → F2) →ₗ[F2] Symp (Qb κ ι) F2 => f t), LinearMap.zero_apply]
  rfl

variable [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

/-- **The law of the read-outs of the initial points of the tape** (`hπ` of the protocol bound;
Gottesman `arXiv:1310.2984v3`, Section 6, eq. (28)): under the uniform tape, the joint read-outs
of the initial points are uniform on the logical subspace of the initial state, the joint
read-outs of the points of the CSS states of the initial pair codes placed on their blocks
(`initReadSpace`). -/
theorem pushforward_tapeInit [DecidableEq O] [Finite O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) :
    ComposableFT.pushforward (fun ω i => rd (E.tapeInit ω i)) (unifLabTape E.Lab) =
      LogicalCSS.unifOn
        (initReadSpace rd E.init₁ E.init₂ fun j => E.code (Fin.natAdd Nt j)) := by
  classical
  have h : (fun ω i => rd (E.tapeInit ω i)) = E.initMap rd ∘ toF := by
    funext ω i
    rw [Function.comp_apply, initMap_apply]
    rfl
  have hu : ComposableFT.pushforward toF (unifLabTape E.Lab) =
      LogicalCSS.unifOn (⊤ : Submodule F2 (E.Lab → F2)) := by
    convert pushforward_toF_unifLabTape E.Lab
  rw [h, ComposableFT.pushforward_comp, hu, LogicalCSS.pushforward_unifOn]
  congr 1
  ext y
  rw [mem_initReadSpace, Submodule.mem_map]
  constructor
  · rintro ⟨t, -, rfl⟩
    exact ⟨fun j => encPoint (E.enc (Fin.natAdd Nt j)) (t ∘ E.lEP (Fin.natAdd Nt j)),
      fun j => encPoint_mem _ _, funext fun i => E.initMap_apply rd t i⟩
  · rintro ⟨p, hp, rfl⟩
    let val : Fin (Nt + Ni) × (Qb κ ι ⊕ Qb κ ι) → F2 := fun co =>
      Fin.addCases (motive := fun _ => (Qb κ ι ⊕ Qb κ ι) → F2) (fun _ _ => 0)
        (fun j o => if o ∈ (E.enc (Fin.natAdd Nt j)).piv then Symp.x (p j) o
          else Symp.z (p j) o) co.1 co.2
    have hinj : Function.Injective fun co : Fin (Nt + Ni) × (Qb κ ι ⊕ Qb κ ι) =>
        E.lEP co.1 co.2 := fun a b hab => by
      simpa [lEP, Prod.ext_iff] using hab
    refine ⟨Function.extend (fun co : Fin (Nt + Ni) × (Qb κ ι ⊕ Qb κ ι) => E.lEP co.1 co.2)
      val 0, Submodule.mem_top, funext fun i => ?_⟩
    rw [initMap_apply]
    have he : ∀ j, (Function.extend (fun co : Fin (Nt + Ni) × (Qb κ ι ⊕ Qb κ ι) =>
        E.lEP co.1 co.2) val 0) ∘ E.lEP (Fin.natAdd Nt j) =
        fun o => if o ∈ (E.enc (Fin.natAdd Nt j)).piv then Symp.x (p j) o
          else Symp.z (p j) o := fun j => funext fun o => by
      rw [Function.comp_apply, hinj.extend_apply val 0 (Fin.natAdd Nt j, o)]
      simp [val]
    simp only [he, encPoint_eq_of_mem _ (hp _)]

end Spec

end SingleShotBlocks.Phys

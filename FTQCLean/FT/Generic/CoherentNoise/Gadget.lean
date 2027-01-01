/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Run
import FTQCLean.FT.Generic.Kit.Decoded
import FTQCLean.FT.Generic.Kit.UnivFrag
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Lemma 15.7 for a general protocol: the gadgets on amplitudes

Gottesman, Section 15.8.3. The gadgets of a kit are fault tolerant for probabilistic faults:
the properties of Definitions 10.10-10.18 are stated for the channel of a gadget with faulty
locations (`HilbertMB.Kit.IsFT`). For coherent faults they are needed for the operator of every
fault run. This file derives the second form from the first one.

* A Kraus operator of a channel is a combination of the Kraus operators of any other
  representation (`Kit.mem_span_range_of_sum_conj_eq`). So the operator of a fault run of a gadget
  acts, on the inputs passing the filters, as a combination of the Kraus operators of the
  simulated location times operators on the syndromes (`Kit.GadIdeal.exists_eq_sum`).
* Every operator is a combination of unitary operators, and a fault run with unitary operators at
  the faulty locations is a Kraus operator of a noisy gadget (`Kit.Prog.pathReal`). The
  properties are linear in the operator of the run, so they hold for all operators at the faulty
  locations (`Kit.Prog.ops_le_of_forall_real`).

## Main definitions

* `Kit.bdec`: an operator on the systems of some blocks in decoded coordinates.
* `Kit.prodSub`: the combinations of given logical operators times operators on the syndromes
  with outputs passing a filter.

## Main statements

* `Kit.ECFT.isECb_of_mem_ops`: **the ECRP and the ECCP for every fault run of the EC gadget.**
* `Kit.mem_prodSub_of_or`: **the GPP and the GCP for every fault run of a gadget**; a gadget that
  is only correct without faults (a fragile gadget) has them for the runs without faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7, eq. (15.63); Definitions 10.10-10.18.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

/-! ### Two Kraus representations of one map -/

section Freedom

variable {I J S S' : Type} [Fintype I] [Fintype J] [Fintype S]

private theorem sum_functional [DecidableEq S] [Fintype S'] [DecidableEq S']
    (f : Matrix S' S ℂ →ₗ[ℂ] ℂ) (K : I → Matrix S' S ℂ) :
    ∑ k, f (K k) * star (f (K k)) = ∑ p : S' × S, ∑ p' : S' × S,
      f (single p.1 p.2 1) * star (f (single p'.1 p'.2 1)) *
        ∑ k, K k p.1 p.2 * star (K k p'.1 p'.2) := by
  have hf : ∀ N, f N = ∑ p : S' × S, N p.1 p.2 * f (single p.1 p.2 1) := fun N => by
    conv_lhs => rw [matrix_eq_sum_single N]
    rw [map_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [show single x y (N x y) = N x y • single x y (1 : ℂ) by simp, map_smul, smul_eq_mul]
  have h1 : ∀ k, f (K k) * star (f (K k)) = ∑ p : S' × S, ∑ p' : S' × S,
      f (single p.1 p.2 1) * star (f (single p'.1 p'.2 1)) *
        (K k p.1 p.2 * star (K k p'.1 p'.2)) := fun k => by
    rw [hf (K k), star_sum, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => ?_
    rw [star_mul']
    ring
  simp only [h1, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm

/-- **Two Kraus representations of one completely positive map**: every Kraus operator of the
one is a combination of the Kraus operators of the other. -/
theorem mem_span_range_of_sum_conj_eq [Finite S'] (K : I → Matrix S' S ℂ) (G : J → Matrix S' S ℂ)
    (h : ∀ σ : Matrix S S ℂ, ∑ k, K k * σ * (K k)ᴴ = ∑ i, G i * σ * (G i)ᴴ) (i : J) :
    G i ∈ Submodule.span ℂ (Set.range K) := by
  classical
  cases nonempty_fintype S'
  by_contra hi
  obtain ⟨f, hfi, hfK⟩ := Submodule.exists_le_ker_of_notMem hi
  have hK : ∀ k, f (K k) = 0 := fun k => hfK (Submodule.subset_span ⟨k, rfl⟩)
  have he : ∀ {T : Type} [Fintype T] (N : T → Matrix S' S ℂ) (p p' : S' × S),
      ∑ k, N k p.1 p.2 * star (N k p'.1 p'.2) =
        (∑ k, N k * single p.2 p'.2 (1 : ℂ) * (N k)ᴴ) p.1 p'.1 := fun N p p' => by
    rw [Matrix.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, sum_eq_single p'.2]
    · rw [Matrix.mul_single_apply_same, mul_one, conjTranspose_apply]
    · intro y _ hy
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hy, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  have h0 : ∑ i, f (G i) * star (f (G i)) = 0 := by
    rw [sum_functional f G]
    have h2 : ∀ p p' : S' × S, ∑ i, G i p.1 p.2 * star (G i p'.1 p'.2) =
        ∑ k, K k p.1 p.2 * star (K k p'.1 p'.2) := fun p p' => by rw [he, he, h]
    simp only [h2]
    rw [← sum_functional f K]
    simp [hK]
  have h1 : ∀ i, f (G i) * star (f (G i)) = ((‖f (G i)‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [Complex.star_def, Complex.mul_conj']
    norm_cast
  simp only [h1] at h0
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h0
  exact hfi (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h0 i (mem_univ i))))

end Freedom

/-! ### Logical operators times operators on the syndromes -/

section ProdSub

variable {L S O : Type} [Fintype O]

/-- **The combinations of the logical operators `g o`, `o ∈ s`, times operators on the
syndromes whose outputs pass the filter `Fo`.** -/
def prodSub [Fintype S] (g : O → Matrix L L ℂ) (s : Set O) (Fo : Matrix S S ℂ) :
    Submodule ℂ (Matrix (L × S) (L × S) ℂ) where
  carrier := {N | ∃ A : O → Matrix S S ℂ, (∀ o ∉ s, A o = 0) ∧ (∀ o, Fo * A o = A o) ∧
    N = ∑ o, g o ⊗ₖ A o}
  add_mem' := by
    rintro _ _ ⟨A, h1, h2, rfl⟩ ⟨A', h1', h2', rfl⟩
    refine ⟨fun o => A o + A' o, fun o ho => ?_, fun o => ?_, ?_⟩
    · change A o + A' o = 0
      rw [h1 o ho, h1' o ho, add_zero]
    · rw [Matrix.mul_add, h2, h2']
    · rw [← sum_add_distrib]
      exact sum_congr rfl fun o _ => (kronecker_add _ _ _).symm
  zero_mem' := ⟨fun _ => 0, fun _ _ => rfl, fun _ => Matrix.mul_zero _, by simp⟩
  smul_mem' := by
    rintro c _ ⟨A, h1, h2, rfl⟩
    refine ⟨fun o => c • A o, fun o ho => ?_, fun o => ?_, ?_⟩
    · change c • A o = 0
      rw [h1 o ho, smul_zero]
    · rw [Matrix.mul_smul, h2]
    · rw [smul_sum]
      exact sum_congr rfl fun o _ => (kronecker_smul _ _ _).symm

theorem kronecker_mem_prodSub [Fintype S] {g : O → Matrix L L ℂ} {s : Set O}
    {Fo : Matrix S S ℂ} {o : O} (ho : o ∈ s) {A : Matrix S S ℂ} (hA : Fo * A = A) :
    g o ⊗ₖ A ∈ prodSub g s Fo := by
  classical
  refine ⟨Pi.single o A, fun o' ho' => Pi.single_eq_of_ne (fun h => ho' (by rwa [h])) _,
    fun o' => ?_, ?_⟩
  · by_cases h : o' = o
    · subst h
      rw [Pi.single_eq_same, hA]
    · rw [Pi.single_eq_of_ne h, Matrix.mul_zero]
  · rw [sum_eq_single o]
    · rw [Pi.single_eq_same]
    · intro o' _ h
      rw [Pi.single_eq_of_ne h, kronecker_zero]
    · exact fun h => absurd (mem_univ o) h

/-- **A family acting as an ideal instrument on filtered inputs acts so operator by operator**:
if the operators `G i` agree as a channel, branch by branch, with an ideal location of the
instrument `g` on the inputs passing `Fi` (`Kit.GadIdeal`), then each `G i` acts on these inputs
as a combination of the operators `g o` with the visible outcome of its branch, times operators
on the syndromes with outputs passing `Fo`. -/
theorem GadIdeal.mem_prodSub {Ov I X : Type} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] [Fintype I] [DecidableEq X] {g : O → Matrix L L ℂ} {vis : O → Ov}
    {Fi Fo : Matrix S S ℂ} {G : I → Matrix (L × S) (L × S) ℂ} {gbr : I → X} {lab : X → Ov}
    (h : GadIdeal g vis Fi Fo G gbr lab) (hFi : Fi.IsHermitian) (hFi2 : Fi * Fi = Fi)
    (hg : ∀ o, g o ≠ 0) (i : I) :
    G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi) ∈ prodSub g {o | vis o = lab (gbr i)} Fo := by
  classical
  obtain ⟨-, Ik, _, _, Kk, outc, kbr, ⟨A, hA, -⟩, hKo, -, hlab, heq⟩ := h
  set P : Matrix (L × S) (L × S) ℂ := (1 : Matrix L L ℂ) ⊗ₖ Fi with hP
  have hP1 : P.IsHermitian := by
    rw [IsHermitian, hP, conjTranspose_kronecker, conjTranspose_one, hFi.eq]
  have hP2 : P * P = P := by rw [hP, ← mul_kronecker_mul, Matrix.one_mul, hFi2]
  have hsub : ∀ {T : Type} [Fintype T] (N : T → Matrix (L × S) (L × S) ℂ) (q : T → Prop)
      [DecidablePred q] (σ : Matrix (L × S) (L × S) ℂ),
      ∑ k : {k // q k}, N k * P * σ * (N k * P)ᴴ =
        ∑ k with q k, N k * (P * σ * P) * (N k)ᴴ := fun N q _ σ => by
    rw [sum_subtype (p := q) (univ.filter q) (fun k => by simp)]
    refine sum_congr rfl fun k _ => ?_
    rw [conjTranspose_mul, hP1.eq]
    simp only [Matrix.mul_assoc]
  have hmem := mem_span_range_of_sum_conj_eq
    (fun k : {k // kbr k = some (gbr i)} => Kk k * P)
    (fun i' : {i' // gbr i' = gbr i} => G i' * P) (fun σ => by
      rw [hsub, hsub]
      refine sum_conj_eq_of_filt hP1 _ _ (heq (gbr i)) ?_ ?_
      · rw [Matrix.mul_assoc P σ P, ← Matrix.mul_assoc, hP2]
      · rw [Matrix.mul_assoc, hP2]) ⟨i, rfl⟩
  refine Submodule.span_le.2 ?_ hmem
  rintro _ ⟨⟨k, hk⟩, rfl⟩
  have hAk : Kk k = g (outc k) ⊗ₖ A k := hA k
  have h1 := hKo k
  have h2 : Kk k * P = g (outc k) ⊗ₖ (A k * Fi) := by
    rw [hAk, hP, ← mul_kronecker_mul, Matrix.mul_one]
  rw [h2, ← mul_kronecker_mul, Matrix.one_mul] at h1
  change Kk k * P ∈ _
  rw [h2]
  exact kronecker_mem_prodSub (hlab k _ hk) (HilbertStrip.eq_of_kronecker_eq_left (hg _) h1)

end ProdSub

/-! ### Fault runs of a program as Kraus operators of a noisy circuit -/

namespace Prog

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {V Mm : Type} {n : ℕ}
  [Fintype V] [DecidableEq V] (P : Prog A V Mm n) (F : Finset (Fin (n + 2)))

/-- The operator of the run with the operators `U i` at the faulty locations and the outcomes
`o i` at the others. -/
noncomputable def pathOp
    (U : ∀ i, Matrix (Fin (A.ar (P.sh i)) → Lb) (Fin (A.ar (P.sh i)) → Lb) ℂ)
    (o : ∀ i, A.O (P.sh i)) : List (Fin (n + 2)) → Mm → Matrix (V → Lb) (V → Lb) ℂ
  | [], _ => 1
  | i :: l, m => pathOp U o l (P.upd i m (A.vis _ (o i))) *
      lift (P.pos i) (if i ∈ F then U i else A.gate (P.sh i) (P.sel i m) (o i))

theorem pathOp_congr {U U' : ∀ i, Matrix (Fin (A.ar (P.sh i)) → Lb) (Fin (A.ar (P.sh i)) → Lb) ℂ}
    {o o' : ∀ i, A.O (P.sh i)} : ∀ {l : List (Fin (n + 2))}, (∀ i ∈ l, U i = U' i ∧ o i = o' i) →
    ∀ m, P.pathOp F U o l m = P.pathOp F U' o' l m
  | [], _, _ => rfl
  | i :: l, h, m => by
    obtain ⟨h1, h2⟩ := h i List.mem_cons_self
    rw [pathOp, pathOp, h1, h2, pathOp_congr fun i' hi' => h i' (List.mem_cons_of_mem _ hi')]

open scoped Matrix.Norms.L2Operator in
/-- Every operator is a combination of unitary operators. -/
theorem span_isometry_eq_top {X : Type} [Fintype X] [DecidableEq X] :
    Submodule.span ℂ {U : Matrix X X ℂ | Uᴴ * U = 1} = ⊤ := by
  refine eq_top_iff.2 ((CStarAlgebra.span_unitary (A := Matrix X X ℂ)).ge.trans
    (Submodule.span_mono fun U hU => ?_))
  exact (Unitary.mem_iff.1 hU).1

/-- The operators a location may perform are combinations of unitary operators if it is faulty,
and of the Kraus operators of its instrument if it is not. -/
theorem locSp_le_span {σ : A.Sh} (G : Prop) (p : A.P σ) (v : A.Ov σ) :
    locSp σ G p v ≤ Submodule.span ℂ {N | (G ∧ Nᴴ * N = 1) ∨
      (¬ G ∧ ∃ o, A.vis σ o = v ∧ N = A.gate σ p o)} := by
  by_cases hG : G
  · refine le_top.trans (span_isometry_eq_top.ge.trans (Submodule.span_mono fun N hN => ?_))
    exact Or.inl ⟨hG, hN⟩
  · exact Submodule.span_mono fun N hN => Or.inr ⟨hG, hN.resolve_left hG⟩

/-- **The operators of the fault runs are combinations of the runs with unitary operators at the
faulty locations and one Kraus operator at each of the others.** -/
theorem ops_le_span_pathOp (v : ∀ i, A.Ov (P.sh i)) : ∀ (l : List (Fin (n + 2))), l.Nodup →
    ∀ m, P.data.ops (· ∈ F) v l m ≤ Submodule.span ℂ {N | ∃ U o, (∀ i, (U i)ᴴ * U i = 1) ∧
      (∀ i, A.vis _ (o i) = v i) ∧ N = P.pathOp F U o l m}
  | [], _, m => by
    refine Submodule.one_le.2 (Submodule.subset_span ⟨fun _ => 1, fun i => A.rep _ (v i),
      fun i => by rw [conjTranspose_one, Matrix.one_mul], fun i => A.vis_rep _ _, rfl⟩)
  | i :: l, hl, m => by
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    refine (Submodule.mul_le.2 fun N hN N' hN' => Submodule.mul_mem_mul
      (ops_le_span_pathOp v l hl _ hN)
      (Submodule.map_mono (locSp_le_span (i ∈ F) (P.sel i m) (v i)) hN')).trans ?_
    refine (le_of_eq ((congrArg₂ (· * ·) rfl (Submodule.map_span _ _)).trans
      (Submodule.span_mul_span _ _ _))).trans (Submodule.span_mono ?_)
    rintro _ ⟨_, ⟨U, o, hU, ho, rfl⟩, _, ⟨N, hN, rfl⟩, rfl⟩
    have hne : ∀ i' ∈ l, i' ≠ i := fun i' hi' h => hi (h ▸ hi')
    rcases hN with ⟨hiF, hN⟩ | ⟨hiF, o₀, ho₀, rfl⟩
    · refine ⟨Function.update U i N, o, fun i' => ?_, ho, ?_⟩
      · by_cases h : i' = i
        · subst h
          rwa [Function.update_self]
        · rw [Function.update_of_ne h, hU]
      · rw [pathOp, ite_eq_left hiF, Function.update_self, ho i,
          P.pathOp_congr F (U := Function.update U i N) (U' := U) (o := o) (o' := o)
            fun i' hi' => ⟨Function.update_of_ne (hne i' hi') _ _, rfl⟩]
        rfl
    · refine ⟨U, Function.update o i o₀, hU, fun i' => ?_, ?_⟩
      · by_cases h : i' = i
        · subst h
          rwa [Function.update_self]
        · rw [Function.update_of_ne h, ho]
      · rw [pathOp, ite_eq_right hiF, Function.update_self, ho₀,
          P.pathOp_congr F (U := U) (U' := U) (o := Function.update o i o₀) (o' := o)
            fun i' hi' => ⟨rfl, Function.update_of_ne (hne i' hi') _ _⟩]
        rfl

variable [Inhabited Lb] (m0 : Mm)
  (U : ∀ i, Matrix (Fin (A.ar (P.sh i)) → Lb) (Fin (A.ar (P.sh i)) → Lb) ℂ)
  (o : ∀ i, A.O (P.sh i))

/-- **The noisy circuit with the unitary operators `U i` at the faulty locations**, which report
the outcomes `o i`, and no environment. -/
noncomputable def pathReal (hU : ∀ i, (U i)ᴴ * U i = 1) : (P.cm0 m0).ViewRealization Unit F where
  env := 1
  env_psd := Matrix.PosSemidef.one
  env_trace := by simp
  I i := A.O (P.sh i)
  op i g k := (if i ∈ F then (if k = o i then lift (P.pos i) (U i) else 0) else g k) ⊗ₖ
    (1 : Matrix Unit Unit ℂ)
  outc _ _ k := k
  tp i m := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    by_cases hi : i ∈ F
    · simp only [hi, ite_true]
      rw [sum_eq_single (o i)]
      · rw [ite_eq_left rfl, lift_conjTranspose, ← lift_mul, hU, lift_one, one_kronecker_one]
      · intro k _ hk
        rw [ite_eq_right hk, Matrix.mul_zero, zero_kronecker]
      · exact fun h => absurd (mem_univ _) h
    · simp only [hi, ite_false]
      refine (KFam.sum_kronecker_left univ _ _).symm.trans ?_
      exact (congrArg (· ⊗ₖ (1 : Matrix Unit Unit ℂ))
        (show ∑ k, ((P.cm0 m0).gate i m k)ᴴ * (P.cm0 m0).gate i m k = 1 from
          ((P.cm0 m0).gate_proj i m).tp)).trans one_kronecker_one
  ideal i hi m := by
    obtain ⟨X, hX, hs⟩ := idealCM_extOne (R := Unit) ((P.cm0 m0).gateK i m)
    exact ⟨X, fun k => (congrArg (· ⊗ₖ (1 : Matrix Unit Unit ℂ)) (ite_eq_right hi)).trans (hX k),
      hs⟩

/-- The Kraus index of the run through a list of locations. -/
def pathIdx (hU : ∀ i, (U i)ᴴ * U i = 1) :
    ∀ l : List (Fin (n + 2)), (P.pathReal F m0 U o hU).PIdx l
  | [] => ()
  | i :: l => (o i, pathIdx hU l)

theorem pOp_pathIdx (hU : ∀ i, (U i)ᴴ * U i = 1) : ∀ (l : List (Fin (n + 2))) (m : Mm),
    (P.pathReal F m0 U o hU).pOp l m (P.pathIdx F m0 U o hU l) =
      P.pathOp F U o l m ⊗ₖ (1 : Matrix Unit Unit ℂ)
  | [], _ => one_kronecker_one.symm
  | i :: l, m => by
    change (P.pathReal F m0 U o hU).pOp l (P.upd i m (A.vis _ (o i))) (P.pathIdx F m0 U o hU l) *
      ((if i ∈ F then (if o i = o i then lift (P.pos i) (U i) else 0) else
        lift (P.pos i) (A.gate _ (P.sel i m) (o i))) ⊗ₖ (1 : Matrix Unit Unit ℂ)) = _
    rw [pOp_pathIdx hU l, ← mul_kronecker_mul, Matrix.mul_one, ite_eq_left (rfl : o i = o i),
      pathOp]
    congr 2
    split_ifs <;> rfl

theorem runMem_pathIdx (hU : ∀ i, (U i)ᴴ * U i = 1) : ∀ (l : List (Fin (n + 2))) (m : Mm),
    (P.cm0 m0).runMem l m ((P.pathReal F m0 U o hU).pOut l m (P.pathIdx F m0 U o hU l)) =
      P.data.memL (fun i => A.vis _ (o i)) l m
  | [], _ => rfl
  | _ :: l, _ => runMem_pathIdx hU l _

/-- **A property of the Kraus operators of all noisy circuits is a property of all fault runs**,
if it is linear: the fault runs of a program on `F` with the visible outcomes `v` lie in every
subspace containing the operators of the Kraus paths, through all locations and with the memory
of these outcomes at the end, of the realizations with faults on `F`. -/
theorem ops_le_of_forall_real (v : ∀ i, A.Ov (P.sh i)) (s : Mm)
    (Z : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ))
    (h : ∀ r : (P.cm0 m0).ViewRealization Unit F,
      (∀ i m k, RegLocal (r.op i ((P.cm0 m0).gate i m) k) (P.blk i)) →
      ∀ (pth : r.PIdx (List.finRange (n + 2))) (N : Matrix (V → Lb) (V → Lb) ℂ),
        (P.cm0 m0).runMem (List.finRange (n + 2)) s (r.pOut (List.finRange (n + 2)) s pth) =
          P.data.memL v (List.finRange (n + 2)) s →
        r.pOp (List.finRange (n + 2)) s pth = N ⊗ₖ (1 : Matrix Unit Unit ℂ) → N ∈ Z) :
    P.data.ops (· ∈ F) v (List.finRange (n + 2)) s ≤ Z := by
  refine (P.ops_le_span_pathOp F v _ (List.nodup_finRange _) s).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨U, o, hU, ho, rfl⟩
  refine h (P.pathReal F m0 U o hU) (fun i m (k : A.O (P.sh i)) u u' => ?_)
    (P.pathIdx F m0 U o hU _) _ ?_ (P.pOp_pathIdx F m0 U o hU _ s)
  · have e : EnvSlice.esl u u' ((P.pathReal F m0 U o hU).op i ((P.cm0 m0).gate i m) k) =
        if i ∈ F then (if k = o i then lift (P.pos i) (U i) else 0) else
          lift (P.pos i) (A.gate _ (P.sel i m) k) := by
      ext x y
      change (if i ∈ F then (if k = o i then lift (P.pos i) (U i) else 0) else
          lift (P.pos i) (A.gate _ (P.sel i m) k)) x y * (1 : Matrix Unit Unit ℂ) u u' = _
      rw [Subsingleton.elim u u', Matrix.one_apply_eq, mul_one]
    rw [e]
    have h0 : Matrix.IsSupportedOn (X := fun _ : V => Lb) 0 (P.blk i) := by
      rw [← lift_zero (P.pos i)]
      exact isSupportedOn_lift _ _
    split_ifs
    · exact isSupportedOn_lift _ _
    · exact h0
    · exact isSupportedOn_lift _ _
  · rw [runMem_pathIdx]
    exact congrArg (fun v => P.data.memL v _ s) (funext ho)

end Prog

/-! ### The gadgets of a kit -/

section KitGad

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]

/-- **An operator on the systems of the blocks `α` in decoded coordinates.** -/
noncomputable def bdec {α : Type} [Fintype α] [DecidableEq α] (Q : BlockCode (W → Lb) Lb' Rb)
    (N : Matrix (α × W → Lb) (α × W → Lb) ℂ) :
    Matrix ((α → Lb') × (α → Rb)) ((α → Lb') × (α → Rb)) ℂ :=
  gd Q (Equiv.refl (α × W)) * N * (gd Q (Equiv.refl (α × W)))ᴴ

/-- An operator with a trivial environment read without it. -/
def strip {L S : Type} (X : Matrix (L × (S × Unit)) (L × (S × Unit)) ℂ) :
    Matrix (L × S) (L × S) ℂ :=
  X.submatrix (fun x => (x.1, (x.2, ()))) fun x => (x.1, (x.2, ()))

theorem strip_mul {L S : Type} [Fintype L] [Fintype S]
    (X Y : Matrix (L × (S × Unit)) (L × (S × Unit)) ℂ) : strip (X * Y) = strip X * strip Y :=
  Matrix.submatrix_mul _ _ _ _ _ ⟨fun x y h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1, fun y => ⟨(y.1, y.2.1), rfl⟩⟩

theorem strip_kronecker {L S : Type} (X : Matrix L L ℂ) (Y : Matrix (S × Unit) (S × Unit) ℂ) :
    strip (X ⊗ₖ Y) = X ⊗ₖ Y.submatrix (fun s => (s, ())) fun s => (s, ()) := rfl

theorem kronecker_one_submatrix {S : Type} (Y : Matrix S S ℂ) :
    (Y ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix (fun s => (s, ())) (fun s => (s, ())) = Y := by
  ext s s'
  simp

theorem strip_mem_prodSub {L S O : Type} [Fintype O] [Fintype S] {g : O → Matrix L L ℂ}
    {s : Set O} {Fo : Matrix S S ℂ} {X : Matrix (L × (S × Unit)) (L × (S × Unit)) ℂ}
    (h : X ∈ prodSub g s (Fo ⊗ₖ (1 : Matrix Unit Unit ℂ))) : strip X ∈ prodSub g s Fo := by
  obtain ⟨Y, h1, h2, rfl⟩ := h
  refine ⟨fun o => (Y o).submatrix (fun s => (s, ())) fun s => (s, ()), fun o ho => ?_,
    fun o => ?_, ?_⟩
  · change (Y o).submatrix _ _ = 0
    rw [h1 o ho]
    rfl
  · change _ = (Y o).submatrix _ _
    conv_rhs => rw [← h2 o]
    rw [Matrix.submatrix_mul _ _ _ (fun s => (s, ())) _ ⟨fun x y h => (Prod.mk.inj h).1,
      fun y => ⟨y.1, rfl⟩⟩, kronecker_one_submatrix]
  · ext x y
    simp only [strip, submatrix_apply, Matrix.sum_apply]
    rfl

variable [Inhabited Lb] (K : Kit A' A W Sc Rb) {t : ℕ}

/-- **The GPP and the GCP for every fault run of a gadget** (Gottesman, Definitions 10.10, 10.11,
in the form used in Lemma 15.7): on the inputs passing the filters `ρ c` of its blocks,
`∑ c, ρ c + #F ≤ t`, the operator of every fault run of the gadget on `F` is, in decoded
coordinates, a combination of the Kraus operators of the simulated location with the decoded
visible outcome, times operators on the syndromes with outputs passing the
`(∑ c, ρ c + #F)`-filters. The gadget is fault tolerant, or it is correct without faults and `F` is
empty. -/
theorem mem_prodSub_of_or {σ : A'.Sh} {p : A'.P σ} {F : Finset (Fin (K.ng σ + 2))}
    (hK : K.GadFTAt t σ p ∨ #F = 0 ∧ K.GadFT0 t σ p) (v : ∀ i, A.Ov ((K.gadAt σ p).sh i))
    (s : Fin (A'.ar σ) → Sc) (ρ : Fin (A'.ar σ) → ℕ) (hρ : ∑ c, ρ c + #F ≤ t)
    {N : Matrix (Fin (A'.ar σ) × W → Lb) (Fin (A'.ar σ) × W → Lb) ℂ}
    (hN : N ∈ (K.gadAt σ p).data.ops (· ∈ F) v (List.finRange _) s) :
    bdec K.code N * ((1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
        K.code.gFilt univ ρ) ∈
      prodSub (A'.gate σ p)
        {o | A'.vis σ o = K.fin σ ((K.gadAt σ p).data.memL v (List.finRange _) s)}
        (K.code.gFilt univ fun _ => ∑ c, ρ c + #F) := by
  classical
  set P : Matrix ((Fin (A'.ar σ) → Lb') × (Fin (A'.ar σ) → Rb)) _ ℂ :=
    (1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ K.code.gFilt univ ρ with hP
  let φ : Matrix (Fin (A'.ar σ) × W → Lb) (Fin (A'.ar σ) × W → Lb) ℂ →ₗ[ℂ]
      Matrix ((Fin (A'.ar σ) → Lb') × (Fin (A'.ar σ) → Rb)) _ ℂ :=
    { toFun := fun N => bdec K.code N * P
      map_add' := fun N N' => by simp only [bdec, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c N => by
        simp only [bdec, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  refine (K.gadAt σ p).ops_le_of_forall_real F (fun _ => K.s0) v s
    ((prodSub (A'.gate σ p)
      {o | A'.vis σ o = K.fin σ ((K.gadAt σ p).data.memL v (List.finRange _) s)}
        (K.code.gFilt univ fun _ => ∑ c, ρ c + #F)).comap φ) ?_ hN
  intro (r : (K.gadC σ p).ViewRealization Unit F) hr
    (pth : r.PIdx (List.finRange (K.ng σ + 2))) N hmem hop
  have hop' : r.pOp (List.finRange (K.ng σ + 2)) s pth = N ⊗ₖ (1 : Matrix Unit Unit ℂ) := hop
  change bdec K.code N * P ∈ prodSub _ _ _
  have h1 := GadIdeal.mem_prodSub (K.gadIdeal_of_or hK r rfl hr s ρ hρ)
    (by rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one,
      (K.code.gFilt_isHermitian univ ρ).eq])
    (by rw [← mul_kronecker_mul, K.code.gFilt_mul_self, Matrix.one_mul])
    (fun o => (A'.gate_proj σ p).ne o) pth
  have h2 := strip_mem_prodSub h1
  have h3 : strip (K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth)) = bdec K.code N := by
    rw [hop']
    ext x y
    simp only [strip, gdec, submatrix_apply, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.mul_one]
    simp [bdec, kroneckerMap_apply]
  rw [strip_mul, h3, strip_kronecker, kronecker_one_submatrix] at h2
  have h4 : K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) s
      (r.pOut (List.finRange (K.ng σ + 2)) s pth)) =
        K.fin σ ((K.gadAt σ p).data.memL v (List.finRange _) s) := congrArg (K.fin σ) hmem
  rw [h4] at h2
  exact h2

/-- **The ECRP and the ECCP for every fault run of the EC gadget** (Gottesman, Definitions 10.17,
10.18, in the form used in Lemma 15.7). -/
theorem ECFT.isECb_of_mem_ops (hK : K.ECFT t) {F : Finset (Fin (K.ne + 2))}
    (v : ∀ i, A.Ov (K.ec.sh i)) (s : Sc) {N : Matrix (W → Lb) (W → Lb) ℂ}
    (hN : N ∈ K.ec.data.ops (· ∈ F) v (List.finRange _) s) : K.code.IsECb t N #F := by
  let Z : Submodule ℂ (Matrix (W → Lb) (W → Lb) ℂ) :=
    { carrier := {N | K.code.IsECb t N #F}
      add_mem' := fun {N N'} h h' => ⟨fun hs => by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, h.ecrp hs, h'.ecrp hs],
        fun r hr => by
          obtain ⟨X, hX⟩ := h.eccp r hr
          obtain ⟨X', hX'⟩ := h'.eccp r hr
          exact ⟨X + X', by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hX, hX', kronecker_add]⟩⟩
      zero_mem' := ⟨fun _ => by simp, fun _ _ => ⟨0, by simp⟩⟩
      smul_mem' := fun c _ h => h.smul c }
  refine K.ec.ops_le_of_forall_real F K.s0 v s Z ?_ hN
  intro r hr pth N _ hop
  change K.code.IsECb t N #F
  have h : (K.code.envExt Unit ()).IsECb t (N ⊗ₖ (1 : Matrix Unit Unit ℂ)) #F := by
    have h := hK (r := r) hr () s pth
    exact (congrArg (fun X => (K.code.envExt Unit ()).IsECb t X #F) hop).mp h
  have hD : strip ((K.code.envExt Unit ()).D * (N ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      (K.code.envExt Unit ()).Dᴴ) = K.code.D * N * K.code.Dᴴ := by
    have e : (K.code.envExt Unit ()).D * (N ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        (K.code.envExt Unit ()).Dᴴ = ((K.code.D * N * K.code.Dᴴ) ⊗ₖ
          (1 : Matrix Unit Unit ℂ)).submatrix (Equiv.prodAssoc Lb' Rb Unit).symm
            (Equiv.prodAssoc Lb' Rb Unit).symm := by
      change (K.code.D ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix (Equiv.prodAssoc Lb' Rb Unit).symm
        (Equiv.refl _) * (N ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix (Equiv.refl _) (Equiv.refl _) *
        ((K.code.D ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix (Equiv.prodAssoc Lb' Rb Unit).symm
          (Equiv.refl _))ᴴ = _
      rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
        conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_one]
    rw [e]
    ext x y
    simp [strip]
  have hF : ∀ r', strip ((1 : Matrix Lb' Lb' ℂ) ⊗ₖ (K.code.envExt Unit ()).filt r') =
      (1 : Matrix Lb' Lb' ℂ) ⊗ₖ K.code.filt r' := fun r' => by
    rw [BlockCode.envExt_filt, strip_kronecker, kronecker_one_submatrix]
  refine ⟨fun hs => ?_, fun r' hr' => ?_⟩
  · have h1 := congrArg strip (h.ecrp hs)
    rwa [strip_mul, hF, hD] at h1
  · obtain ⟨X, hX⟩ := h.eccp r' hr'
    have h1 := congrArg strip hX
    rw [strip_mul, hF, hD, strip_kronecker] at h1
    exact ⟨_, h1⟩

end KitGad

end Kit

end HilbertMB

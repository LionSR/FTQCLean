/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.Unverified

/-!
# Checks with a fold keep about half the distance

The checks of magic state cultivation in use measure `H_XY^{⊗ n}` by a *fold*: after a layer of
`T†` gates, a tree of CNOT gates contracts `X^{⊗ n}` onto one data qubit, this qubit is measured in
the `X` basis, the tree is undone, and a layer of `T` gates follows (C. Gidney, N. Shutty and
C. Jones, arXiv:2409.17595). We prove the bound of Corollary 6 of arXiv:2611.24852 for such
circuits, with real `T` gates.

Undo the tree in the order `es`. A pair `(p, c)` of `es` is *terminal* if no later CNOT touches `p`
or `c`. One fault at a terminal CNOT leaves `X_p X_c` on the data. If `k` disjoint terminal pairs
lie in the support `L` of a logical operator of least weight, `|L| - k` faults let a wrong state
pass the ideal decoder (`FoldCheck.harmful`). With `k = (|L| - 1) / 2` these are `(|L| + 1) / 2`
faults, half of the distance (`FoldCheck.half_distance`), and every code of the kind considered has
such a fold (`FoldCheck.exists_half_distance`).

The last CNOT of every fold is terminal, so every fold whose last pair lies in such a support loses
distance. In the `[[7, 1, 3]]` code every pair does, and every fold has fault distance at most two
(`FoldCheck.tri7_fold`), which is Proposition 34 of arXiv:2611.24852.

The model has no partner qubits: the fold acts on the data itself. The published circuits pair each
data qubit, or pairs of them, with partners that serve as flags. Terminal pairs of the tree are not
seen by these flags according to the proof of Proposition 34 there; that is not formalized here.

## Main definitions

* `FoldCheck.Loc`, `FoldCheck.circuit`, `FoldCheck.Run`: the circuit and its runs with faults.
* `FoldCheck.IsTree`: the CNOT gates undo the contraction of `X^{⊗ n}` onto the root.

## Main statements

* `FoldCheck.fold_measures`: without faults the fold, measurement and unfold project onto the `+1`
  eigenspace of `X^{⊗ n}`.
* `FoldCheck.harmful`, `FoldCheck.half_distance`, `FoldCheck.tri7_fold`.
-/

open Matrix hiding single single_mulVec
open Cultivation VerifiedCat

namespace FoldCheck

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Products of `X` -/

theorem xProd_mulVec (A : Finset ι) (v : (ι → F2) → ℂ) (σ : ι → F2) :
    (xProd A *ᵥ v) σ = v (σ + F2.indicator A) := by
  have h : xProd A = completion ∅ A := by
    rw [xProd, completion]
    simp
  rw [h, completion_mulVec (Finset.empty_subset A)]
  simp

theorem ext_mulVec {A B : Matrix (ι → F2) (ι → F2) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.mulVec_injective (funext h)

theorem xProd_mul_of_disjoint {A B : Finset ι} (h : Disjoint A B) :
    xProd A * xProd B = xProd (A ∪ B) := by
  rw [xProd, xProd, xProd, piKron_mul]
  congr 1
  funext q
  by_cases hA : q ∈ A
  · have hB : q ∉ B := Finset.disjoint_left.1 h hA
    simp [hA, hB]
  · by_cases hB : q ∈ B <;> simp [hA, hB]

omit [DecidableEq ι] in
theorem xProd_empty [DecidableEq ι] : xProd (∅ : Finset ι) = 1 := by
  simp only [xProd, Finset.notMem_empty, ↓reduceIte]
  exact piKron_one

theorem isSupportedOn_xProd (A : Finset ι) :
    (xProd A).IsSupportedOn (X := fun _ : ι => F2) A :=
  Matrix.isSupportedOn_piKron_ite (X := fun _ : ι => F2) A fun _ => xpow 1

/-- A CNOT gate commutes with `X` on other qubits. -/
theorem cnot_xProd_of_notMem {p c : ι} {A : Finset ι} (hp : p ∉ A) (hc : c ∉ A) :
    cnot p c * xProd A = xProd A * cnot p c := by
  refine ext_mulVec fun v => funext fun σ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cnot_mulVec, xProd_mulVec, xProd_mulVec,
    cnot_mulVec]
  congr 1
  funext q
  by_cases hq : q = c
  · subst hq
    simp [F2.indicator_apply, hp, hc]
  · simp [hq]

/-- A CNOT gate copies `X` from its control to its target. -/
theorem cnot_xProd_of_mem {p c : ι} {A : Finset ι} (hp : p ∈ A) (hc : c ∉ A) :
    cnot p c * xProd A = xProd (insert c A) * cnot p c := by
  have hpc : p ≠ c := by rintro rfl; exact hc hp
  refine ext_mulVec fun v => funext fun σ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cnot_mulVec, xProd_mulVec, xProd_mulVec,
    cnot_mulVec]
  congr 1
  funext q
  by_cases hq : q = c
  · subst hq
    have h : σ q + σ p = σ q + 1 + (σ p + 1) := by
      have h2 : (1 : F2) + 1 = 0 := rfl
      linear_combination -h2
    simpa [F2.indicator_apply, hp, hc] using h
  · simp [hq, F2.indicator_apply]

theorem cnot_mul_self {p c : ι} (hpc : p ≠ c) : cnot p c * cnot p c = 1 := by
  refine ext_mulVec fun v => funext fun σ => ?_
  rw [← Matrix.mulVec_mulVec, cnot_mulVec, cnot_mulVec, Matrix.one_mulVec]
  congr 1
  funext q
  by_cases hq : q = c
  · subst hq
    simp [Function.update_of_ne hpc, add_assoc, CharTwo.add_self_eq_zero]
  · simp [hq]

/-! ### The circuit -/

/-- The locations of a fold check. -/
inductive Loc (ι : Type)
  /-- The gate `T†`. -/
  | opening (q : ι)
  /-- A CNOT gate from `e.1` to `e.2` of the contraction. -/
  | fold (e : ι × ι)
  /-- The measurement of a data qubit in the `X` basis, with outcome `+1`. -/
  | measure (q : ι)
  /-- A CNOT gate from `e.1` to `e.2` that undoes the contraction. -/
  | unfold (e : ι × ι)
  /-- The gate `T`. -/
  | closing (q : ι)

/-- The qubits of a location. -/
def support : Loc ι → Finset ι
  | .opening q => {q}
  | .fold e => {e.1, e.2}
  | .measure q => {q}
  | .unfold e => {e.1, e.2}
  | .closing q => {q}

/-- The operator of a location without a fault. The measured qubit stays in the circuit. -/
noncomputable def op : Loc ι → Matrix (ι → F2) (ι → F2) ℂ
  | .opening q => single q tGateᴴ
  | .fold e => cnot e.1 e.2
  | .measure q => single q (projX 0)
  | .unfold e => cnot e.1 e.2
  | .closing q => single q tGate

/-- The fold check with root `r`, contraction undone by the CNOT gates `es` in this order, and the
qubits `qs`. -/
def circuit (r : ι) (es : List (ι × ι)) (qs : List ι) : List (Loc ι) :=
  qs.map .opening ++ (es.reverse.map .fold ++ ([.measure r] ++ (es.map .unfold ++
    qs.map .closing)))

/-- `Run l s K`: `K` is the operator of the locations `l` when `s` of them are faulty. A faulty
location applies an arbitrary operator on its qubits. -/
inductive Run : List (Loc ι) → ℕ → Matrix (ι → F2) (ι → F2) ℂ → Prop
  | nil : Run [] 0 1
  | ok {l s K} (ℓ : Loc ι) : Run l s K → Run (ℓ :: l) s (K * op ℓ)
  | fault {l s K} (ℓ : Loc ι) (A : Matrix (ι → F2) (ι → F2) ℂ) :
      A.IsSupportedOn (X := fun _ : ι => F2) (support ℓ) → Run l s K →
        Run (ℓ :: l) (s + 1) (K * A)

/-- The product of the operators `f ℓ`, the first one acting first. -/
noncomputable def seqOp (f : Loc ι → Matrix (ι → F2) (ι → F2) ℂ) :
    List (Loc ι) → Matrix (ι → F2) (ι → F2) ℂ
  | [] => 1
  | ℓ :: l => seqOp f l * f ℓ

theorem seqOp_append (f : Loc ι → Matrix (ι → F2) (ι → F2) ℂ) (l l' : List (Loc ι)) :
    seqOp f (l ++ l') = seqOp f l' * seqOp f l := by
  induction l with
  | nil => exact (Matrix.mul_one _).symm
  | cons ℓ l ih => rw [List.cons_append, seqOp, ih, seqOp, Matrix.mul_assoc]

theorem run_seqOp {f : Loc ι → Matrix (ι → F2) (ι → F2) ℂ} (bad : Loc ι → Bool)
    (h : ∀ ℓ, bad ℓ = false → f ℓ = op ℓ)
    (h' : ∀ ℓ, (f ℓ).IsSupportedOn (X := fun _ : ι => F2) (support ℓ)) (l : List (Loc ι)) :
    Run l (l.countP bad) (seqOp f l) := by
  induction l with
  | nil => exact .nil
  | cons ℓ l ih =>
    cases hb : bad ℓ with
    | true =>
      rw [List.countP_cons_of_pos hb]
      exact .fault ℓ _ (h' ℓ) ih
    | false =>
      rw [List.countP_cons_of_neg (by simp [hb]), seqOp, h ℓ hb]
      exact .ok ℓ ih

/-- The CNOT gates `es` grow the set `A` to the set `B`: each gate goes from a qubit that is already
reached to a new one. -/
inductive IsTree : Finset ι → List (ι × ι) → Finset ι → Prop
  | nil (A) : IsTree A [] A
  | cons {A B es} (p c : ι) : p ∈ A → c ∉ A → IsTree (insert c A) es B → IsTree A ((p, c) :: es) B

/-- The operator that undoes the contraction. -/
noncomputable def undo (es : List (ι × ι)) : Matrix (ι → F2) (ι → F2) ℂ :=
  seqOp op (es.map .unfold)

theorem undo_cons (e : ι × ι) (es : List (ι × ι)) : undo (e :: es) = undo es * cnot e.1 e.2 := rfl

theorem undo_xProd {A B : Finset ι} {es : List (ι × ι)} (h : IsTree A es B) :
    undo es * xProd A = xProd B * undo es := by
  induction h with
  | nil A => simp [undo, seqOp]
  | cons p c hp hc _ ih =>
    rw [undo_cons, Matrix.mul_assoc, cnot_xProd_of_mem hp hc, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc]

theorem undo_mul_fold {A B : Finset ι} {es : List (ι × ι)} (h : IsTree A es B) :
    undo es * seqOp op (es.reverse.map .fold) = 1 := by
  induction h with
  | nil A => simp [undo, seqOp]
  | @cons A B es p c hp hc _ ih =>
    have hpc : p ≠ c := by rintro rfl; exact hc hp
    have h1 : seqOp op ([(p, c)].map (Loc.fold : ι × ι → Loc ι)) = cnot p c := by
      simp [seqOp, op]
    rw [undo_cons, List.reverse_cons, List.map_append, seqOp_append, h1, Matrix.mul_assoc,
      ← Matrix.mul_assoc (cnot p c), cnot_mul_self hpc, Matrix.one_mul, ih]

/-- The measurement of `X` on the root. -/
theorem measure_eq (r : ι) : single r (projX 0) = (2⁻¹ : ℂ) • (1 + xProd {r}) := by
  refine ext_mulVec fun v => funext fun σ => ?_
  rw [single_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    Pi.add_apply, xProd_mulVec, Fintype.sum_eq_add (σ r) (σ r + 1)]
  · have h1 : Function.update σ r (σ r + 1) = σ + F2.indicator {r} := by
      funext q
      by_cases hq : q = r
      · subst hq; simp [F2.indicator_apply]
      · simp [hq, F2.indicator_apply]
    rw [Function.update_eq_self, h1]
    simp [projX, mul_add]
  · intro h
    have := add_left_cancel ((add_zero (σ r)).trans h)
    exact zero_ne_one this
  · rintro b ⟨h1, h2⟩
    exfalso
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one (σ r) with h | h <;>
      simp [h, show (1 : F2) + 1 = 0 from rfl] at h1 h2

/-- The contraction, the measurement and its reversal measure `X^{⊗ n}`. -/
theorem fold_measures {r : ι} {es : List (ι × ι)} (h : IsTree {r} es Finset.univ) :
    undo es * (single r (projX 0) * seqOp op (es.reverse.map .fold)) =
      (2⁻¹ : ℂ) • (1 + xProd Finset.univ) := by
  rw [measure_eq, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_add,
    Matrix.mul_one, undo_xProd h, Matrix.add_mul, undo_mul_fold h, Matrix.mul_assoc,
    undo_mul_fold h, Matrix.mul_one]

/-! ### Faults -/

/-- The faults: `X X` after the CNOT gates of `bad`, and `X` after the last `T` gate on `B`. -/
noncomputable def attack (bad : ι × ι → Bool) (B : Finset ι) :
    Loc ι → Matrix (ι → F2) (ι → F2) ℂ
  | .unfold e => if bad e then xProd {e.1, e.2} * cnot e.1 e.2 else cnot e.1 e.2
  | .closing q => if q ∈ B then xProd {q} * single q tGate else single q tGate
  | ℓ => op ℓ

/-- The faulty locations. -/
def attacked (bad : ι × ι → Bool) (B : Finset ι) : Loc ι → Bool
  | .unfold e => bad e
  | .closing q => q ∈ B
  | _ => false

/-- The qubits of the pairs of `bad` in `es`. -/
def pairs (bad : ι × ι → Bool) : List (ι × ι) → Finset ι
  | [] => ∅
  | e :: es => if bad e then {e.1, e.2} ∪ pairs bad es else pairs bad es

/-- Every pair of `bad` is terminal: no later CNOT gate touches it. -/
def Terminal (bad : ι × ι → Bool) (es : List (ι × ι)) : Prop :=
  es.Pairwise fun e e' => bad e = true →
    e'.1 ≠ e.1 ∧ e'.1 ≠ e.2 ∧ e'.2 ≠ e.1 ∧ e'.2 ≠ e.2

omit [Fintype ι] in
theorem pairs_disjoint {bad : ι × ι → Bool} {e : ι × ι} {es : List (ι × ι)}
    (h : ∀ e' ∈ es, e'.1 ≠ e.1 ∧ e'.1 ≠ e.2 ∧ e'.2 ≠ e.1 ∧ e'.2 ≠ e.2) :
    Disjoint {e.1, e.2} (pairs bad es) := by
  induction es with
  | nil => exact Finset.disjoint_empty_right _
  | cons a es ih =>
    have h1 := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    obtain ⟨h2, h3, h4, h5⟩ := h a List.mem_cons_self
    rw [pairs]
    split_ifs
    · rw [Finset.disjoint_union_right]
      refine ⟨?_, h1⟩
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨⟨h2.symm, h4.symm⟩, h3.symm, h5.symm⟩
    · exact h1

theorem undo_xProd_of_disjoint {A : Finset ι} {es : List (ι × ι)}
    (h : ∀ e ∈ es, e.1 ∉ A ∧ e.2 ∉ A) : undo es * xProd A = xProd A * undo es := by
  induction es with
  | nil => simp [undo, seqOp]
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := h e List.mem_cons_self
    rw [undo_cons, Matrix.mul_assoc, cnot_xProd_of_notMem h1 h2, ← Matrix.mul_assoc,
      ih fun e' he' => h e' (List.mem_cons_of_mem _ he'), Matrix.mul_assoc]

/-- Faults at terminal gates leave `X` on their pairs. -/
theorem attack_unfold {bad : ι × ι → Bool} {B : Finset ι} {es : List (ι × ι)}
    (h : Terminal bad es) :
    seqOp (attack bad B) (es.map .unfold) = xProd (pairs bad es) * undo es := by
  induction es with
  | nil => simp [seqOp, pairs, xProd_empty, undo]
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [List.map_cons, seqOp, ih h2, attack, pairs, undo_cons]
    split_ifs with hb
    · have h3 := fun e' he' => h1 e' he' hb
      have h4 : undo es * xProd {e.1, e.2} = xProd {e.1, e.2} * undo es :=
        undo_xProd_of_disjoint fun e' he' => by
          obtain ⟨a, b, c, d⟩ := h3 e' he'
          simp [a, b, c, d]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (undo es), h4, Matrix.mul_assoc,
        ← Matrix.mul_assoc, xProd_mul_of_disjoint (pairs_disjoint h3).symm, Finset.union_comm]
    · rw [Matrix.mul_assoc]

/-- A layer of single-qubit operators. -/
theorem seqOp_layer {f : Loc ι → Matrix (ι → F2) (ι → F2) ℂ} {g : ι → Loc ι}
    {u : ι → Matrix F2 F2 ℂ} (hf : ∀ q, f (g q) = single q (u q)) {qs : List ι} (hqs : qs.Nodup) :
    seqOp f (qs.map g) = prodOn qs.toFinset u := by
  refine ext_mulVec fun v => ?_
  rw [← prod_single_factor qs hqs u v]
  clear hqs
  induction qs generalizing v with
  | nil => simp [seqOp]
  | cons q qs ih =>
    rw [List.map_cons, seqOp, ← Matrix.mulVec_mulVec, ih, hf, List.foldl_cons]

/-- The fold check with faults at the terminal gates of `bad` and on the data qubits of `B`. -/
theorem attack_mulVec (C : CSSCode ι) (hDE : C.IsDoublyEven) {r : ι} {es : List (ι × ι)}
    (htree : IsTree {r} es Finset.univ) {qs : List ι} (hqs : qs.Nodup) (hall : ∀ q, q ∈ qs)
    {bad : ι × ι → Bool} (hbad : Terminal bad es) (L : Finset ι) :
    seqOp (attack bad (L \ pairs bad es)) (circuit r es qs) *ᵥ magic C =
      completion (pairs bad es) L *ᵥ magic C := by
  set P := pairs bad es with hP
  have huniv : qs.toFinset = Finset.univ := by
    ext q
    simpa using hall q
  have hopen : seqOp (attack bad (L \ P)) (qs.map .opening) = piKron fun _ : ι => tGateᴴ := by
    rw [seqOp_layer (u := fun _ => tGateᴴ) (fun _ => rfl) hqs, huniv]
    simp [prodOn]
  have hclose : seqOp (attack bad (L \ P)) (qs.map .closing) =
      piKron fun q => (if q ∈ L \ P then xpow 1 else 1) * tGate := by
    rw [seqOp_layer (u := fun q => (if q ∈ L \ P then xpow 1 else 1) * tGate) (fun q => ?_) hqs,
      huniv]
    · simp [prodOn]
    · rw [attack]
      split_ifs
      · rw [xProd, single, single, piKron_mul]
        congr 1
        funext q'
        by_cases h : q' = q <;> simp [h]
      · rw [Matrix.one_mul]
  have hfold : seqOp (attack bad (L \ P)) (es.reverse.map .fold) =
      seqOp op (es.reverse.map .fold) := by
    generalize es.reverse = l
    induction l with
    | nil => rfl
    | cons e l ih => rw [List.map_cons, seqOp, ih]; rfl
  have hmeas : seqOp (attack bad (L \ P)) [.measure r] = single r (projX 0) := by
    simp [seqOp, attack, op]
  have hK : seqOp (attack bad (L \ P)) (circuit r es qs) =
      (2⁻¹ : ℂ) • ((piKron fun q => (if q ∈ L \ P then xpow 1 else 1) * tGate) *
        (xProd P * ((1 + xProd Finset.univ) * piKron fun _ : ι => tGateᴴ))) := by
    rw [circuit, seqOp_append, seqOp_append, seqOp_append, seqOp_append, hopen, hclose, hfold,
      hmeas, attack_unfold hbad]
    calc _ = (piKron fun q => (if q ∈ L \ P then xpow 1 else 1) * tGate) * (xProd P *
          ((undo es * (single r (projX 0) * seqOp op (es.reverse.map .fold))) *
            piKron fun _ : ι => tGateᴴ)) := by
              simp only [Matrix.mul_assoc]
              rfl
      _ = _ := by rw [fold_measures htree]; simp only [Matrix.smul_mul, Matrix.mul_smul]
  -- the two terms of the projection agree on the magic state
  have hone : (piKron fun q => (if q ∈ L \ P then xpow 1 else 1) * tGate) *
      (xProd P * piKron fun _ : ι => tGateᴴ) = completion P L := by
    rw [xProd, piKron_mul, piKron_mul, completion]
    congr 1
    funext q
    by_cases hq : q ∈ P
    · simp [hq, ← Matrix.mul_assoc, tGate_conj]
    · by_cases hq' : q ∈ L <;> simp [hq, hq', Matrix.mul_assoc, tGate_unitary]
  have htwo : (piKron fun q => (if q ∈ L \ P then xpow 1 else 1) * tGate) *
      (xProd P * (xProd Finset.univ * piKron fun _ : ι => tGateᴴ)) = completion P L * hxyN ι := by
    rw [← hone, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 2
    rw [xProd, hxyN, piKron_mul, piKron_mul]
    congr 1
    funext q
    have hU : tGateᴴ * tGate = 1 := mul_eq_one_comm.1 tGate_unitary
    rw [← tGate_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    simp
  have hmag : hxyN ι *ᵥ magic C = magic C := by
    rw [magic, Matrix.mulVec_add, Matrix.mulVec_smul,
      hxyN_mulVec_cosetState_zero C hDE,
      hxyN_mulVec_cosetState_one C hDE, smul_smul, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ omega_ne_zero), one_smul, add_comm]
  rw [hK, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, hone, htwo,
    Matrix.smul_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hmag,
    ← two_smul ℂ, smul_smul]
  norm_num

theorem attack_supported (bad : ι × ι → Bool) (B : Finset ι) (ℓ : Loc ι) :
    (attack bad B ℓ).IsSupportedOn (X := fun _ : ι => F2) (support ℓ) := by
  cases ℓ with
  | opening q => exact isSupportedOn_single _ _
  | fold e => exact isSupportedOn_cnot _ _
  | measure q => exact isSupportedOn_single _ _
  | unfold e =>
    rw [attack]
    split_ifs
    · exact (isSupportedOn_xProd _).mul (isSupportedOn_cnot _ _)
    · exact isSupportedOn_cnot _ _
  | closing q =>
    rw [attack]
    split_ifs
    · exact (isSupportedOn_xProd _).mul (isSupportedOn_single _ _)
    · exact isSupportedOn_single _ _

theorem attack_eq_op (bad : ι × ι → Bool) (B : Finset ι) (ℓ : Loc ι)
    (h : attacked bad B ℓ = false) : attack bad B ℓ = op ℓ := by
  cases ℓ <;> simp_all [attack, attacked, op]

omit [Fintype ι] in
theorem countP_attacked (bad : ι × ι → Bool) (B : Finset ι) (r : ι) (es : List (ι × ι))
    {qs : List ι} (hqs : qs.Nodup) (hall : ∀ q, q ∈ qs) :
    (circuit r es qs).countP (attacked bad B) = es.countP bad + B.card := by
  have h1 : (qs.map (Loc.opening : ι → Loc ι)).countP (attacked bad B) = 0 := by
    rw [List.countP_map, List.countP_eq_zero]
    intro q _
    simp [attacked]
  have h2 : (es.reverse.map (Loc.fold : ι × ι → Loc ι)).countP (attacked bad B) = 0 := by
    rw [List.countP_map, List.countP_eq_zero]
    intro q _
    simp [attacked]
  have h3 : (es.map (Loc.unfold : ι × ι → Loc ι)).countP (attacked bad B) = es.countP bad := by
    rw [List.countP_map]
    rfl
  have h4 : (qs.map (Loc.closing : ι → Loc ι)).countP (attacked bad B) = B.card := by
    rw [List.countP_map]
    change qs.countP (fun q => decide (q ∈ B)) = B.card
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hqs.filter _)]
    congr 1
    ext q
    simp [hall q]
  have h5 : ([.measure r] : List (Loc ι)).countP (attacked bad B) = 0 := by simp [attacked]
  rw [circuit, List.countP_append, List.countP_append, List.countP_append, List.countP_append, h1,
    h2, h3, h4, h5]
  omega

omit [Fintype ι] in
theorem IsTree.ne {A B : Finset ι} {es : List (ι × ι)} (h : IsTree A es B) :
    ∀ e ∈ es, e.1 ≠ e.2 := by
  induction h with
  | nil => exact fun e he => absurd he List.not_mem_nil
  | cons p c hp hc _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · intro h
      dsimp only at h
      subst h
      exact hc hp
    · exact ih e he

omit [Fintype ι] in
theorem IsTree.snd_notMem {A B : Finset ι} {es : List (ι × ι)} (h : IsTree A es B) :
    ∀ e ∈ es, e.2 ∉ A := by
  induction h with
  | nil => exact fun e he => absurd he List.not_mem_nil
  | cons p c hp hc _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hc
    · exact fun h => ih e he (Finset.mem_insert_of_mem h)

omit [Fintype ι] in
theorem IsTree.nodup {A B : Finset ι} {es : List (ι × ι)} (h : IsTree A es B) : es.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons p c hp hc h ih =>
    exact List.nodup_cons.2 ⟨fun hmem => h.snd_notMem _ hmem (Finset.mem_insert_self _ _), ih⟩

omit [Fintype ι] in
theorem card_pairs {bad : ι × ι → Bool} {es : List (ι × ι)} (hne : ∀ e ∈ es, e.1 ≠ e.2)
    (h : Terminal bad es) : (pairs bad es).card = 2 * es.countP bad := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have h3 := ih (fun e' he' => hne e' (List.mem_cons_of_mem _ he')) h2
    cases hb : bad e with
    | true =>
      rw [pairs, ite_eq_left hb, Finset.card_union_of_disjoint
        (pairs_disjoint fun e' he' => h1 e' he' hb), Finset.card_pair (hne e List.mem_cons_self),
        h3, List.countP_cons_of_pos hb]
      ring
    | false =>
      rw [pairs, ite_eq_right (by simp [hb]), h3, List.countP_cons_of_neg (by simp [hb])]

/-- **Terminal pairs of a fold cost distance.** On a self-dual doubly even code with one logical
qubit and an odd number of qubits, let `L` be the support of a logical operator of least weight that
contains the `k` terminal pairs `bad` of the fold and one more qubit. Then `|L| - k` faults let a
wrong state pass the ideal decoder, with real `T` gates. The input is the encoded magic state. -/
theorem harmful (C : CSSCode ι) (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (hn : Odd (Fintype.card ι)) (hk : C.toStabCode.numLogical = 1) {L : Finset ι}
    (hL : F2.indicator L ∈ C.C_Z.dual) (hLC : F2.indicator L ∉ C.C_X) (hd : C.XDistGE L.card) {r
        : ι}
    {es : List (ι × ι)} (htree : IsTree {r} es Finset.univ) {qs : List ι} (hqs : qs.Nodup)
    (hall : ∀ q, q ∈ qs) {bad : ι × ι → Bool} (hbad : Terminal bad es)
    (hPL : pairs bad es ⊂ L) :
    ∃ K, Run (circuit r es qs) (L.card - es.countP bad) K ∧
      ¬ ∃ z : ℂ, ∀ φ ∈ C.toStabCode.codeSpace,
        star φ ⬝ᵥ (K *ᵥ magic C) = z * (star φ ⬝ᵥ magic C) := by
  refine ⟨seqOp (attack bad (L \ pairs bad es)) (circuit r es qs), ?_, ?_⟩
  · have h := run_seqOp (attacked bad (L \ pairs bad es)) (attack_eq_op bad _)
      (attack_supported bad _) (circuit r es qs)
    have h1 := card_pairs htree.ne hbad
    have h2 := Finset.card_sdiff_add_card_eq_card hPL.subset
    rw [countP_attacked bad _ r es hqs hall] at h
    rwa [show L.card - es.countP bad = es.countP bad + (L \ pairs bad es).card by omega]
  · rw [attack_mulVec C hDE htree hqs hall hbad L]
    have h := not_proportional C hSD hDE hn hk hL hLC hd hPL (b := 1) one_ne_zero
    simpa using h

/-- **Half the distance** (arXiv:2611.24852, Corollary 6, for folds): if the terminal pairs cover
all qubits but one of a logical operator of least weight `2 k + 1`, then `k + 1` faults are
harmful. -/
theorem half_distance (C : CSSCode ι) (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (hn : Odd (Fintype.card ι)) (hk : C.toStabCode.numLogical = 1) {L : Finset ι}
    (hL : F2.indicator L ∈ C.C_Z.dual) (hLC : F2.indicator L ∉ C.C_X) (hd : C.XDistGE L.card) {r
        : ι}
    {es : List (ι × ι)} (htree : IsTree {r} es Finset.univ) {qs : List ι} (hqs : qs.Nodup)
    (hall : ∀ q, q ∈ qs) {bad : ι × ι → Bool} (hbad : Terminal bad es)
    (hPL : pairs bad es ⊆ L) (hcard : L.card = 2 * es.countP bad + 1) :
    ∃ K, Run (circuit r es qs) ((L.card + 1) / 2) K ∧
      ¬ ∃ z : ℂ, ∀ φ ∈ C.toStabCode.codeSpace,
        star φ ⬝ᵥ (K *ᵥ magic C) = z * (star φ ⬝ᵥ magic C) := by
  have h1 := card_pairs htree.ne hbad
  have h := harmful C hSD hDE hn hk hL hLC hd htree hqs hall hbad
    (hPL.ssubset_of_ne fun h => by rw [h] at h1; omega)
  rwa [show L.card - es.countP bad = (L.card + 1) / 2 by omega] at h

/-- **Every fold loses distance** if the pair of its last CNOT gate lies in the support of a logical
operator of least weight at least three: `|L| - 1` faults are harmful. -/
theorem harmful_last (C : CSSCode ι) (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (hn : Odd (Fintype.card ι)) (hk : C.toStabCode.numLogical = 1) {L : Finset ι}
    (hL : F2.indicator L ∈ C.C_Z.dual) (hLC : F2.indicator L ∉ C.C_X) (hd : C.XDistGE L.card) (h3
        : 3 ≤ L.card)
    {r : ι} {es : List (ι × ι)} {e : ι × ι} (htree : IsTree {r} (es ++ [e]) Finset.univ)
    {qs : List ι} (hqs : qs.Nodup) (hall : ∀ q, q ∈ qs) (h1 : e.1 ∈ L) (h2 : e.2 ∈ L) :
    ∃ K, Run (circuit r (es ++ [e]) qs) (L.card - 1) K ∧
      ¬ ∃ z : ℂ, ∀ φ ∈ C.toStabCode.codeSpace,
        star φ ⬝ᵥ (K *ᵥ magic C) = z * (star φ ⬝ᵥ magic C) := by
  let bad : ι × ι → Bool := fun e' => e' = e
  have hnd := htree.nodup
  have hmem : e ∉ es := fun h =>
    (List.nodup_append.1 hnd).2.2 e h e (List.mem_singleton_self e) rfl
  have hbad : Terminal bad (es ++ [e]) := by
    rw [Terminal, List.pairwise_append]
    have hes : ∀ e' ∈ es, bad e' ≠ true := fun e' he' hb => hmem (of_decide_eq_true hb ▸ he')
    refine ⟨?_, List.pairwise_singleton _ _, fun a ha b _ hb => absurd hb (hes a ha)⟩
    exact List.Pairwise.imp_of_mem (R := fun _ _ => True)
      (fun ha _ _ hb => absurd hb (hes _ ha)) (List.pairwise_of_forall fun _ _ => trivial)
  have hcount : (es ++ [e]).countP bad = 1 := by
    rw [List.countP_append, List.countP_eq_zero.2 fun e' he' => ?_]
    · simp [bad]
    · simpa [bad] using fun h : e' = e => hmem (h ▸ he')
  have hsub : ∀ l : List (ι × ι), pairs bad l ⊆ {e.1, e.2} := by
    intro l
    induction l with
    | nil => exact Finset.empty_subset _
    | cons a l ih =>
      rw [pairs]
      split_ifs with h
      · have : a = e := of_decide_eq_true h
        subst this
        exact Finset.union_subset subset_rfl ih
      · exact ih
  have hPL : pairs bad (es ++ [e]) ⊂ L := by
    refine ((hsub _).trans ?_).ssubset_of_ne fun h => ?_
    · exact Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2)
    · have := card_pairs htree.ne hbad
      rw [h, hcount] at this
      omega
  have h := harmful C hSD hDE hn hk hL hLC hd htree hqs hall hbad hPL
  rwa [hcount] at h

omit [Fintype ι] [DecidableEq ι] in
/-- A set of `2 k` qubits is a union of `k` disjoint pairs. -/
theorem exists_pairs (k : ℕ) : ∀ A : Finset ι, A.card = 2 * k → ∃ ps : List (ι × ι),
    ps.length = k ∧ (ps.map Prod.fst ++ ps.map Prod.snd).Nodup ∧
      ∀ q, q ∈ A ↔ q ∈ ps.map Prod.fst ++ ps.map Prod.snd := by
  classical
  induction k with
  | zero =>
    intro A hA
    exact ⟨[], rfl, List.nodup_nil, by simp [Finset.card_eq_zero.1 hA]⟩
  | succ k ih =>
    intro A hA
    obtain ⟨p, hp, c, hc, hne⟩ := Finset.one_lt_card.1 (show 1 < A.card by omega)
    obtain ⟨ps, h1, h2, h3⟩ := ih ((A.erase p).erase c) (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, hc⟩),
        Finset.card_erase_of_mem hp]
      omega)
    have hp' : p ∉ ps.map Prod.fst ++ ps.map Prod.snd := fun h => by
      have := (h3 p).2 h
      simp at this
    have hc' : c ∉ ps.map Prod.fst ++ ps.map Prod.snd := fun h => by
      have := (h3 c).2 h
      simp at this
    refine ⟨(p, c) :: ps, by simp [h1], ?_, fun q => ?_⟩
    · have hperm : ((p :: ps.map Prod.fst) ++ (c :: ps.map Prod.snd)).Perm
          (p :: c :: (ps.map Prod.fst ++ ps.map Prod.snd)) :=
        List.Perm.cons p List.perm_middle
      rw [List.map_cons, List.map_cons, hperm.nodup_iff, List.nodup_cons, List.nodup_cons]
      exact ⟨fun h => (List.mem_cons.1 h).elim hne hp', hc', h2⟩
    · have h4 := h3 q
      simp only [Finset.mem_erase] at h4
      simp only [List.map_cons, List.mem_append, List.mem_cons] at h4 ⊢
      by_cases hqp : q = p
      · simp [hqp, hp]
      · by_cases hqc : q = c
        · simp [hqc, hc]
        · simp only [hqp, hqc, ne_eq, not_false_eq_true, true_and, false_or] at h4 ⊢
          exact h4

omit [Fintype ι] in
theorem IsTree.append {A B D : Finset ι} {es es' : List (ι × ι)} (h : IsTree A es B)
    (h' : IsTree B es' D) : IsTree A (es ++ es') D := by
  induction h with
  | nil => exact h'
  | cons p c hp hc _ ih => exact .cons p c hp hc (ih h')

omit [Fintype ι] in
/-- Gates to distinct new qubits form a tree. -/
theorem isTree_of_nodup (es : List (ι × ι)) : ∀ A : Finset ι, (∀ e ∈ es, e.1 ∈ A) →
    (∀ e ∈ es, e.2 ∉ A) → (es.map Prod.snd).Nodup →
      IsTree A es (A ∪ (es.map Prod.snd).toFinset) := by
  induction es with
  | nil => intro A _ _ _; simpa using IsTree.nil A
  | cons e es ih =>
    intro A h1 h2 h3
    rw [List.map_cons, List.nodup_cons] at h3
    have h := ih (insert e.2 A)
      (fun e' h' => Finset.mem_insert_of_mem (h1 e' (List.mem_cons_of_mem _ h')))
      (fun e' h' => by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => h3.1 (h ▸ List.mem_map_of_mem h'), h2 e' (List.mem_cons_of_mem _ h')⟩)
      h3.2
    have hset : insert e.2 A ∪ (es.map Prod.snd).toFinset =
        A ∪ ((e :: es).map Prod.snd).toFinset := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, List.map_cons, List.toFinset_cons]
      tauto
    rw [hset] at h
    exact .cons e.1 e.2 (h1 e List.mem_cons_self) (h2 e List.mem_cons_self) h

/-- **For every code, some fold has at most half of the distance.** On every self-dual doubly even
code with one logical qubit, an odd number of qubits and a logical operator `L` of odd least weight,
some fold check with real `T` gates lets a wrong state pass after `(|L| + 1) / 2` faults. With one
verification of a cat, the same code needs `|L|` faults (`VerifiedCat.exists_check`). -/
theorem exists_half_distance (C : CSSCode ι) (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (hn : Odd (Fintype.card ι)) (hk : C.toStabCode.numLogical = 1) {L : Finset ι}
    (hL : F2.indicator L ∈ C.C_Z.dual) (hLC : F2.indicator L ∉ C.C_X) (hd : C.XDistGE L.card) (hodd
        : Odd L.card) :
    ∃ (r : ι) (es : List (ι × ι)), IsTree {r} es Finset.univ ∧
      ∃ K, Run (circuit r es Finset.univ.toList) ((L.card + 1) / 2) K ∧
        ¬ ∃ z : ℂ, ∀ φ ∈ C.toStabCode.codeSpace,
          star φ ⬝ᵥ (K *ᵥ magic C) = z * (star φ ⬝ᵥ magic C) := by
  obtain ⟨k, hk'⟩ := hodd
  obtain ⟨r, hr⟩ := Finset.card_pos.1 (show 0 < L.card by omega)
  obtain ⟨ps, h1, h2, h3⟩ := exists_pairs k (L.erase r) (by
    rw [Finset.card_erase_of_mem hr]; omega)
  obtain ⟨hf, hs, hfs⟩ := List.nodup_append.1 h2
  have hrf : ∀ e ∈ ps, e.1 ≠ r ∧ e.2 ≠ r := fun e he =>
    ⟨(Finset.mem_erase.1 ((h3 _).2 (List.mem_append_left _ (List.mem_map_of_mem he)))).1,
      (Finset.mem_erase.1 ((h3 _).2 (List.mem_append_right _ (List.mem_map_of_mem he)))).1⟩
  -- the root reaches the first qubits of the pairs and all qubits off `L`
  set qs : List ι := ps.map Prod.fst ++ (Finset.univ \ L).toList with hqs
  have hqsnd : qs.Nodup := by
    refine List.nodup_append.2 ⟨hf, Finset.nodup_toList _, ?_⟩
    rintro a ha b hb rfl
    have h4 := (Finset.mem_erase.1 ((h3 a).2 (List.mem_append_left _ ha))).2
    simp [h4] at hb
  have hrqs : r ∉ qs := by
    intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨e, he, h⟩ := List.mem_map.1 h
      exact (hrf e he).1 h
    · simp [hr] at h
  have hsqs : ∀ e ∈ ps, e.2 ∉ qs := by
    intro e he h
    rcases List.mem_append.1 h with h | h
    · exact hfs _ h _ (List.mem_map_of_mem he) rfl
    · have h4 := (Finset.mem_erase.1 ((h3 e.2).2
        (List.mem_append_right _ (List.mem_map_of_mem he)))).2
      simp [h4] at h
  have hmap : (qs.map fun q => (r, q)).map Prod.snd = qs := by simp
  have ht1 := isTree_of_nodup (qs.map fun q => (r, q)) {r}
    (fun e he => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 he; simp)
    (fun e he => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
      rw [Finset.mem_singleton]
      exact fun h : q = r => hrqs (h ▸ hq)) (by rwa [hmap])
  rw [hmap] at ht1
  have ht2 := isTree_of_nodup ps ({r} ∪ qs.toFinset)
    (fun e he => Finset.mem_union_right _ (List.mem_toFinset.2
      (List.mem_append_left _ (List.mem_map_of_mem he))))
    (fun e he => by
      rw [Finset.mem_union, not_or, Finset.mem_singleton, List.mem_toFinset]
      exact ⟨(hrf e he).2, hsqs e he⟩) hs
  have huniv : {r} ∪ qs.toFinset ∪ (ps.map Prod.snd).toFinset = Finset.univ := by
    ext q
    have h4 := h3 q
    rw [Finset.mem_erase, List.mem_append] at h4
    simp only [hqs, List.toFinset_append, Finset.mem_union, Finset.mem_singleton,
      List.mem_toFinset, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  rw [huniv] at ht2
  have htree := ht1.append ht2
  let bad : ι × ι → Bool := fun e => e ∈ ps
  have hnot : ∀ e ∈ qs.map fun q => (r, q), bad e ≠ true := by
    intro e he hb
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 he
    exact (hrf _ (of_decide_eq_true hb)).1 rfl
  have hbad : Terminal bad (qs.map (fun q => (r, q)) ++ ps) := by
    rw [Terminal, List.pairwise_append]
    refine ⟨List.Pairwise.imp_of_mem (R := fun _ _ => True)
      (fun ha _ _ hb => absurd hb (hnot _ ha)) (List.pairwise_of_forall fun _ _ => trivial), ?_,
      fun a ha b _ hb => absurd hb (hnot a ha)⟩
    have h4 : ps.Pairwise fun e e' => e.1 ≠ e'.1 := List.pairwise_map.1 hf
    have h5 : ps.Pairwise fun e e' => e.2 ≠ e'.2 := List.pairwise_map.1 hs
    refine (h4.and h5).imp_of_mem fun {a b} ha hb h _ => ⟨h.1.symm, ?_, ?_, h.2.symm⟩
    · exact hfs _ (List.mem_map_of_mem hb) _ (List.mem_map_of_mem ha)
    · exact (hfs _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)).symm
  have hcount : (qs.map (fun q => (r, q)) ++ ps).countP bad = k := by
    rw [List.countP_append, List.countP_eq_zero.2 hnot, List.countP_eq_length.2 fun e he => ?_, h1,
      zero_add]
    exact decide_eq_true he
  have hsub : ∀ l : List (ι × ι), pairs bad l ⊆ L := by
    intro l
    induction l with
    | nil => exact Finset.empty_subset _
    | cons a l ih =>
      rw [pairs]
      split_ifs with h
      · have ha : a ∈ ps := of_decide_eq_true h
        refine Finset.union_subset (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_)) ih
        · exact (Finset.mem_erase.1 ((h3 _).2
            (List.mem_append_left _ (List.mem_map_of_mem ha)))).2
        · exact (Finset.mem_erase.1 ((h3 _).2
            (List.mem_append_right _ (List.mem_map_of_mem ha)))).2
      · exact ih
  exact ⟨r, _, htree, half_distance C hSD hDE hn hk hL hLC hd htree (Finset.nodup_toList _)
    (fun q => by simp) hbad (hsub _) (by rw [hcount, hk'])⟩

open ColorCode2D

/-- Every pair of qubits of the `[[7, 1, 3]]` code lies in a logical operator of weight three. -/
theorem tri7_pair : ∀ p c : Fin 7, p ≠ c → ∃ L : Finset (Fin 7), p ∈ L ∧ c ∈ L ∧ L.card = 3 ∧
    tri7.checkMatrix *ᵥ F2.indicator L = 0 := by
  decide +kernel

/-- **Every fold on the `[[7, 1, 3]]` color code has fault distance at most two** with real `T`
gates, for every tree, root and order of the CNOT gates (Proposition 34 of arXiv:2611.24852, for
folds on the data). With one verification of a cat the same code has fault distance three
(`VerifiedCat.tri7_check`). -/
theorem tri7_fold {r : Fin 7} {es : List (Fin 7 × Fin 7)} (htree : IsTree {r} es Finset.univ)
    {qs : List (Fin 7)} (hqs : qs.Nodup) (hall : ∀ q, q ∈ qs) :
    ∃ K, Run (circuit r es qs) 2 K ∧
      ¬ ∃ z : ℂ, ∀ φ ∈ tri7.toStabCode.codeSpace,
        star φ ⬝ᵥ (K *ᵥ magic tri7.toCSSCode) = z * (star φ ⬝ᵥ magic tri7.toCSSCode) := by
  rcases List.eq_nil_or_concat es with rfl | ⟨es', e, rfl⟩
  · exfalso
    generalize hu : (Finset.univ : Finset (Fin 7)) = B at htree
    cases htree
    have := congrArg Finset.card hu
    simp at this
  · rw [List.concat_eq_append] at htree ⊢
    obtain ⟨L, h1, h2, h3, h4⟩ := tri7_pair e.1 e.2 (htree.ne e (by simp))
    have hDE := tri7_isDoublyEven
    have hX : tri7.toCSSCode.XDistGE 3 :=
      CSSCode.le_xDistance_iff.1 (by rw [tri7_xDistance]; rfl)
    have h := harmful_last tri7.toCSSCode tri7.isSelfDual hDE (by decide) tri7_numLogical (L := L)
      (by
        rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
        exact h4)
      (fun h => by
        have := hDE _ h
        rw [hammingNorm_ind, h3] at this
        omega)
      (by rwa [h3]) (by omega) htree hqs hall h1 h2
    rwa [h3] at h

end FoldCheck

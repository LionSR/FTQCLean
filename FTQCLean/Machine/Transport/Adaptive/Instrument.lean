/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Data

/-!
# From accepted records and discard to a codeword

Run the emitted circuit with basis ancillas, accept any set of measurement records and
trace out the final ancillas. To force the transport bound, the accepted map only needs to
send the unnormalized maximally mixed state to a nonzero operator supported on the code.
This includes the zero-syndrome branch of exact projective extraction.
-/

open Finset Matrix FTQCLean.Semantics
open scoped ComplexOrder

/-- A nonzero output supported on a code, on input `1`, has a nonzero Kraus column in
the code. This is valid for any finite Kraus family, including trace-decreasing maps. -/
theorem KrausFamily.exists_column_of_supported {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {K : KrausFamily I J} {Q : QCode J}
    (hc : Q.projMatrix * K.map 1 = K.map 1) (hne : K.map 1 ≠ 0) :
    ∃ i x, (K.op i).col x ∈ Q ∧ (K.op i).col x ≠ 0 := by
  let V : Matrix J (K.Index × I) ℂ := of fun y z ↦ K.op z.1 y z.2
  have hv : K.map 1 = V * Vᴴ := by
    rw [KrausFamily.map_apply]
    ext y z
    simp only [Matrix.mul_one, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      V, of_apply, Fintype.sum_prod_type]
  have hp : Q.projMatrix * V = V := by
    rw [hv] at hc
    have hs : (Q.projMatrix - 1) * (V * Vᴴ) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hc, sub_self]
    rwa [mul_self_mul_conjTranspose_eq_zero, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hs
  have hn : ∃ z, V.col z ≠ 0 := by
    by_contra! hz
    have h0 : V = 0 := Matrix.ext fun y z ↦ congrFun (hz z) y
    exact hne (by rw [hv, h0, Matrix.zero_mul])
  obtain ⟨⟨i, x⟩, hx⟩ := hn
  refine ⟨i, x, ?_, hx⟩
  have hm := Q.projMatrix_mulVec_mem (V.col (i, x))
  rw [← col_mul_eq_mulVec_col, hp] at hm
  exact hm

namespace AtomArray.Transport

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]

/-- Basis configurations of exactly the discarded atoms. -/
abbrev Outside (f : δ ↪ A) := {i // i ∉ univ.map f} → F2

/-- Extend an ancillary outcome to a full string. The data coordinates will be overwritten. -/
def pad (f : δ ↪ A) (b : Outside f) (i : A) : F2 :=
  if hi : i ∉ univ.map f then b ⟨i, hi⟩ else 0

/-- Ancilla initialization `|x⟩ ↦ |fill g a x⟩`. -/
noncomputable def initAncilla (g : δ ↪ A) (a : A → F2) : Matrix (A → F2) (δ → F2) ℂ :=
  (1 : Matrix (A → F2) (A → F2) ℂ).submatrix id (fill g a)

omit [Fintype δ] [DecidableEq δ] in
theorem mul_initAncilla (g : δ ↪ A) (a : A → F2) (X : Matrix (A → F2) (A → F2) ℂ) :
    X * initAncilla g a = X.submatrix id (fill g a) := by
  simpa [initAncilla] using (submatrix_mul X 1 id id (fill g a) Function.bijective_id).symm

/-- Relabel a data configuration by the actual physical carriers. -/
noncomputable def relabel (f : δ ↪ A) (x : δ → F2) : {i // i ∈ univ.map f} → F2 :=
  fun i ↦ fill f 0 x i

/-- Partial trace over every final atom outside the data register. -/
noncomputable def discard (f : δ ↪ A) (ρ : Matrix (A → F2) (A → F2) ℂ) :
    Matrix (δ → F2) (δ → F2) ℂ :=
  (reducedOn (univ.map f) ρ).submatrix (relabel f) (relabel f)

/-- The data operation with input carriers `g`, final carriers `f`, basis ancillas `a` and
accepted records `S`. Its Kraus index resolves both the record and the discarded bits. -/
noncomputable def dataFamily (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2)
    (S : Finset (Fin m.numMeas → F2)) : KrausFamily (δ → F2) (δ → F2) :=
  ⟨S × Outside f, fun j ↦ dataOp (m.branchOp j.1.val) g f a (pad f j.2)⟩

omit [Fintype A] [DecidableEq δ] in
private theorem cut_fill (f : δ ↪ A) (x : δ → F2) (b : Outside f) :
    (Register.cut (fun _ : A ↦ F2) (univ.map f)).symm (relabel f x, b) = fill f (pad f b) x := by
  funext i
  by_cases hi : i ∈ univ.map f
  · rw [Register.cut_symm_apply_of_mem _ _ hi]
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    simp only [relabel, fill, f.injective.extend_apply]
  · have hi' : ¬∃ j, f j = i := by simpa using hi
    rw [Register.cut_symm_apply_of_notMem _ _ hi, fill, Function.extend_apply' _ _ i hi']
    simp [pad, hi]

private theorem dataOp_entry (K : Matrix (A → F2) (A → F2) ℂ) (g f : δ ↪ A) (a b : A → F2)
    (ρ : Matrix (δ → F2) (δ → F2) ℂ) (x y : δ → F2) :
    (dataOp K g f a b * ρ * (dataOp K g f a b)ᴴ) x y =
      (K * (initAncilla g a * ρ * (initAncilla g a)ᴴ) * Kᴴ) (fill f b x) (fill f b y) := by
  rw [← Matrix.mul_assoc K, ← Matrix.mul_assoc K, Matrix.mul_assoc _ _ Kᴴ,
    ← conjTranspose_mul, mul_initAncilla]
  simp only [dataOp, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]

/-- The data operation is exactly initialization, summation over accepted record maps,
and partial trace. -/
theorem dataFamily_map (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2)
    (S : Finset (Fin m.numMeas → F2)) (ρ : Matrix (δ → F2) (δ → F2) ℂ) :
    (dataFamily m g f a S).map ρ =
      discard f (∑ r ∈ S,
        m.branchOp r * (initAncilla g a * ρ * (initAncilla g a)ᴴ) * (m.branchOp r)ᴴ) := by
  ext x y
  rw [KrausFamily.map_apply, Matrix.sum_apply, discard, submatrix_apply, reducedOn_apply,
    ← sum_attach S]
  let K := fun j : S × Outside f ↦ dataOp (m.branchOp j.1.val) g f a (pad f j.2)
  change (∑ j : S × Outside f, (K j * ρ * (K j)ᴴ) x y) = _
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [K, Matrix.sum_apply, cut_fill, dataOp_entry]
  rfl

/-- With all records accepted, this is the partial trace of the library's compiled
`QICLean.Circuit` map on the initialized input. -/
theorem dataFamily_map_univ (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2)
    (ρ : Matrix (δ → F2) (δ → F2) ℂ) :
    (dataFamily m g f a univ).map ρ = discard f
      (m.toQICCircuit.map StabGate.ev (initAncilla g a * ρ * (initAncilla g a)ᴴ)) := by
  rw [dataFamily_map, FlatCircuit.toQICCircuit_map_eq_sum_branchOp]

variable {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {Q : QCode (δ → F2)} {k d : ℕ}

/-- **Coarse-grained preparation and extraction bound.** The only correctness test is on
the unnormalized maximally mixed input. A nonzero result supported on the code suffices,
even if the accepted map destroys all logical information. -/
theorem accepted_bound (hp : Function.Injective c.pos) (hs : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (g f : δ ↪ A) (a : A → F2)
    (S : Finset (Fin tr.moments.flatten.numMeas → F2))
    (hc : Q.projMatrix * (dataFamily tr.moments.flatten g f a S).map 1 =
      (dataFamily tr.moments.flatten g f a S).map 1)
    (hne : (dataFamily tr.moments.flatten g f a S).map 1 ≠ 0)
    (hk : 2 ^ k ≤ Module.finrank ℂ Q) (hd : Q.DistGE d) (hd' : 2 ≤ d) :
    k ^ 2 * d ≤ 108 * Fintype.card δ * Fintype.card A * budget params c σ ^ 2 := by
  obtain ⟨hf, hb, hm⟩ := run_spec hp hs hr
  obtain ⟨⟨r, b⟩, x, hx, hn⟩ := KrausFamily.exists_column_of_supported hc hne
  exact hb.budget_bound ((hm r.val).dataColumn g f a (pad f b) x) hx hn hk hd hd'
    (hf.comp f.injective)

end AtomArray.Transport

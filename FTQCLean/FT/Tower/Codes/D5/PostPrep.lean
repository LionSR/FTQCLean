/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.PairCheck
import FTQCLean.FT.Tower.Codes.D5.PostData
import FTQCLean.FT.Tower.Codes.D5.Code

/-!
# The postselected preparations of the `[[17, 1, 5]]` color code as fragments

The verified preparation `A, X, Z(X)` of `|0̄⟩` (`tools/d5_design/post_design.py`, design `XZ_X`)
and its Hadamard dual for `|+̄⟩` are numbered fragments (`D5.zeroFrag`, `D5.plusFrag`) on the
output block `Fin 1 × Fin 17` and `51` ancillas. Each is accepted when every detector of its
verification is trivial (`D5.accRule`; Gottesman, Section 13.1: "the ancilla is rejected if the
verification detects a nontrivial syndrome or if the eigenvalue of `Z̄` is `−1`"). Its output,
without a correction, is the residual error on the block.

This file sets up the finite check of the postselected PPP and PCP at `t = 2` and proves
everything except the kernel evaluation of the signatures and of the pairs
(`FTQCLean.FT.Tower.Codes.D5.PostCheck`):

* the code facts: the parity checks of the faces and the logical parity cut out `C` and `C^⊥`
  (`D5.mem_C_iff`, `D5.mem_dual_iff_faces`), from a dual-basis identity decided over `F₂`;
* the generators of the filters and targets as bit masks (`D5.gX8`, `D5.gZ8`, `D5.gXp`, `D5.gZp`)
  and the characterizations of the normalizer and of the stabilizer spaces of `|0̄⟩` and `|+̄⟩` by
  them (`D5.mem_dual_hat_iff`, `D5.mem_zeroT_iff`, `D5.mem_plusT_iff`);
* the encoding of a signature (detector values above bit `17`, the syndrome classes of the
  residual error below, `D5.enc`), its additivity, and its computation by one backward sweep of
  the fragment (`D5.enc_sig`, `D5.mem_sweepSigs_enc`);
* the tables `D5.repD`, `D5.repC` of all corrections of weight at most `2` by syndrome, with
  their syndromes checked by the kernel once (`D5.tableD_ok`, `D5.tableCZ_ok`, `D5.tableCP_ok`,
  about `14` s each);
* the tests `D5.goodZ`, `D5.goodP` (lookups among the candidates of the tables, `Reflect.lookW`,
  which only test the weight) and their soundness.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1,
Definitions 10.7, 10.8, 10.13 and 10.14, Section 14.5.2; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7.
-/

open Finset PauliFrame Matrix

namespace FTQCLean.Tower.D5

open Reflect Tower.CSS ColorCode2D

/-! ### Numberings -/

/-- The numbering of the qubits of a preparation fragment: the block `0`–`16`, the ancillas
from `17` on. -/
def numP : Num (Fin 1 × Fin 17 ⊕ Fin 51) where
  ι q := match q with
    | .inl p => 17 * p.1.val + p.2.val
    | .inr a => 17 + a.val
  dq n := if h : n < 17 then .inl (0, ⟨n, h⟩) else .inr ⟨(n - 17) % 51, Nat.mod_lt _ (by norm_num)⟩
  dq_ι q := by
    rcases q with ⟨j, b⟩ | a
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      have hb := b.isLt
      simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, hb, ↓reduceDIte]
    · have ha := a.isLt
      simp only [show ¬17 + a.val < 17 by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
        Nat.mod_eq_of_lt ha]

/-- The numbering of the qubits of the block. -/
def numB : Num (Fin 1 × Fin 17) where
  ι p := 17 * p.1.val + p.2.val
  dq n := (0, ⟨n % 17, Nat.mod_lt _ (by norm_num)⟩)
  dq_ι p := by
    rcases p with ⟨j, b⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp [Nat.mod_eq_of_lt b.isLt]

/-- The numbering of the block enumerates the numbers below `17`. -/
theorem enum_numB : Enum numB (List.range 17) :=
  enum_range numB 17 (fun p => by
      rcases p with ⟨j, b⟩
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      change 17 * 0 + b.val < 17
      omega)
    (by
      have : ∀ i < 17, numB.ι (numB.dq i) = i := by decide +kernel
      exact this)

/-- The numbering of the block and the ancillas enumerates the numbers below `68`. -/
theorem enum_numP : Enum numP (List.range 68) :=
  enum_range numP 68 (fun q => by
      rcases q with ⟨j, b⟩ | a
      · have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        have := b.isLt
        change 17 * 0 + b.val < 68
        omega
      · have := a.isLt
        change 17 + a.val < 68
        omega)
    (by
      have : ∀ i < 68, numP.ι (numP.dq i) = i := by decide +kernel
      exact this)

/-! ### The fragments and the acceptance rule -/

/-- The instructions of the preparation of `|0̄⟩` are valid for the numbering `numP`. -/
theorem valid_zeroOps : ∀ o ∈ zeroOps, numP.Valid o := by
  have : zeroOps.all (fun o => decide (numP.Valid o)) = true := by decide +kernel
  simpa using this

/-- The instructions of the preparation of `|+̄⟩` are valid for the numbering `numP`. -/
theorem valid_plusOps : ∀ o ∈ plusOps, numP.Valid o := by
  have : plusOps.all (fun o => decide (numP.Valid o)) = true := by decide +kernel
  simpa using this

/-- **The verified preparation of `|0̄⟩`** (`A, X, Z(X)`; Gottesman, Section 13.1), as a numbered
fragment on the block and `51` ancillas (`306` locations). -/
def zeroFrag : Frag (Fin 1 × Fin 17 ⊕ Fin 51) := numP.frag zeroOps valid_zeroOps

/-- **The verified preparation of `|+̄⟩`**, the Hadamard dual of `zeroFrag`. -/
def plusFrag : Frag (Fin 1 × Fin 17 ⊕ Fin 51) := numP.frag plusOps valid_plusOps

/-- The value of the detector `i` of the list `ds` on a record (or a record flip). -/
def detVal (ds : List (List ℕ)) {n : ℕ} (r : Fin n → F2) (i : Fin ds.length) : F2 :=
  (ds[i].map (F2.ext0 r)).sum

/-- **The acceptance rule of a verified preparation** (Gottesman, Section 13.1): every detector
of the verification is trivial. -/
def accRule (ds : List (List ℕ)) {n : ℕ} (r : Fin n → F2) : Bool :=
  (List.finRange ds.length).all fun i => decide (detVal ds r i = 0)

/-- The detectors of the trivial record vanish. -/
theorem detVal_zero (ds : List (List ℕ)) (n : ℕ) : detVal ds (0 : Fin n → F2) = 0 := by
  have h : ∀ m, F2.ext0 (0 : Fin n → F2) m = 0 := fun m => by
    unfold F2.ext0; split_ifs <;> rfl
  funext i
  simp only [detVal, Pi.zero_apply]
  rw [List.map_congr_left (fun m _ => h m)]
  simp only [List.map_const', List.sum_replicate, smul_zero]

/-- The trivial record is accepted (Gottesman, Section 14.5.2: the fault-free preparation
succeeds). -/
theorem accRule_zero (ds : List (List ℕ)) (n : ℕ) : accRule ds (0 : Fin n → F2) = true := by
  simp [accRule, detVal_zero]

/-- An accepted record has trivial detectors (Gottesman, Section 13.1). -/
theorem detVal_eq_zero_of_accRule {ds : List (List ℕ)} {n : ℕ} {r : Fin n → F2}
    (h : accRule ds r = true) : detVal ds r = 0 := by
  funext i
  simp only [accRule, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies] at h
  exact h i

/-- Reading a record entry is additive in the record. -/
theorem readF_add {n : ℕ} (r r' : Fin n → F2) (m : ℕ) :
    F2.ext0 (r + r') m = F2.ext0 r m + F2.ext0 r' m := by
  unfold F2.ext0; split_ifs <;> simp

/-- The detectors are additive in the record. -/
theorem detVal_add (ds : List (List ℕ)) {n : ℕ} (r r' : Fin n → F2) :
    detVal ds (r + r') = detVal ds r + detVal ds r' := by
  funext i
  simp only [detVal, Pi.add_apply]
  induction ds[i] with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      ih, readF_add]
    ring

/-! ### Additive maps of the faults -/

section Sigs

variable (L : List RawOp) (hL : ∀ o ∈ L, numP.Valid o) (ds : List (List ℕ))

/-- The detector values of the record flip of a branch, as an additive map of the faults. -/
def detHom : ((numP.frag L hL).Loc → Symp (Fin 1 × Fin 17 ⊕ Fin 51) F2) →+
    (Fin ds.length → F2) where
  toFun F := detVal ds (n := L.length) ((numP.frag L hL).flipIn 0 F)
  map_zero' := by
    rw [Frag.flipIn_zero_zero]
    exact detVal_zero ds L.length
  map_add' F F' :=
    (congrArg (detVal ds (n := L.length)) ((numP.frag L hL).faultFlipHom.map_add F F')).trans
      (detVal_add ds _ _)

/-- The residual error on the block, as an additive map of the faults. -/
def resHom : ((numP.frag L hL).Loc → Symp (Fin 1 × Fin 17 ⊕ Fin 51) F2) →+
    Symp (Fin 1 × Fin 17) F2 :=
  restrictHom.comp (numP.frag L hL).faultFrameHom

end Sigs

/-! ### The code -/

/-- The qubits of the face `f`, in increasing order. -/
def faceL (f : Fin 8) : List (Fin 17) := (List.finRange 17).filter fun i => H f i = 1

/-- A left factor of the dual-basis identity (`tools/d5_design`, solved over `F₂`). -/
def phiD : Matrix (Fin 8) (Fin 17) F2 :=
  !![1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1;
     1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
     1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
     1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0;
     1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]

/-- A right factor of the dual-basis identity. -/
def hhD : Matrix (Fin 17) (Fin 8) F2 :=
  !![0, 1, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 1, 1, 1; 1, 1, 1, 1, 0, 1, 1, 1;
     0, 0, 1, 1, 0, 0, 1, 1; 0, 0, 1, 1, 1, 0, 1, 1; 0, 0, 1, 1, 1, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0]

/-- The all-ones matrix. -/
def jD : Matrix (Fin 17) (Fin 17) F2 := Matrix.of fun _ _ => 1

/-- **The dual-basis identity** `Hᵀ Φ + Ĥ H + 1 1ᵀ = 1` over `F₂` (Gottesman, Section 5.1). -/
theorem dualBasis_id : Hᵀ * phiD + hhD * H + jD = 1 := by
  ext i k
  simp only [Matrix.add_apply, Matrix.one_apply]
  revert i k
  decide +kernel

/-- A sum of `u` over the elements selected by `p`. -/
theorem sum_map_ite {α : Type*} (p : α → Prop) [DecidablePred p] (u : α → F2) :
    ∀ l : List α, (l.map fun i => if p i then u i else 0).sum = ((l.filter p).map u).sum
  | [] => rfl
  | a :: l => by
    by_cases h : p a
    · simp [h, sum_map_ite p u l]
    · simp [h, sum_map_ite p u l]

/-- The syndrome bit of the face `f` is the parity on its qubits. -/
theorem mulVec_apply_eq (u : Fin 17 → F2) (f : Fin 8) : (H *ᵥ u) f = ((faceL f).map u).sum := by
  rw [faceL, ← sum_map_ite, mulVec, dotProduct, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have : H f i = 0 ∨ H f i = 1 := by generalize H f i = a; revert a; decide
  rcases this with h | h <;> rw [h] <;> simp

/-- The pairing with the all-ones vector is the sum of the entries. -/
theorem dotL_one_eq (u : Fin 17 → F2) : dotL 1 u = ((List.finRange 17).map u).sum := by
  change u ⬝ᵥ 1 = _
  rw [dotProduct, Fin.sum_univ_def]
  simp

/-- **`C^⊥` is cut out by the faces.** -/
theorem mem_dual_iff_faces (u : Fin 17 → F2) :
    u ∈ tri17.toCSSCode.C_X.dual ↔ ∀ f, ((faceL f).map u).sum = 0 := by
  rw [mem_dual_iff]
  constructor
  · intro h f; rw [← mulVec_apply_eq, h]; rfl
  · intro h; funext f; rw [mulVec_apply_eq, h]; rfl

/-- **`C` is cut out by the faces and the logical parity** (from the dual-basis identity). -/
theorem mem_C_iff (u : Fin 17 → F2) :
    u ∈ tri17.toCSSCode.C_X ↔ (∀ f, ((faceL f).map u).sum = 0) ∧
      ((List.finRange 17).map u).sum = 0 := by
  constructor
  · intro h
    refine ⟨(mem_dual_iff_faces u).1 (tri17.toCSSCode.orth h), ?_⟩
    rw [← dotL_one_eq]
    exact LinearCode.mem_dual.1 tri17.one_mem_dual_C_X u h
  · rintro ⟨h1, h2⟩
    have hH : H *ᵥ u = 0 := (mem_dual_iff u).1 ((mem_dual_iff_faces u).2 h1)
    have hJ : jD *ᵥ u = 0 := by
      funext i
      rw [← dotL_one_eq] at h2
      simpa [jD, mulVec, dotProduct, dotL, mul_comm] using h2
    have hu : u = (phiD *ᵥ u) ᵥ* H := by
      have := congrArg (· *ᵥ u) dualBasis_id
      simp only [add_mulVec, ← mulVec_mulVec, hH, hJ, mulVec_zero, add_zero, one_mulVec,
        mulVec_transpose] at this
      exact this.symm
    rw [ColorComplex2D.toCSSCode_C_X, LinearCode.mem_ofGenerator]
    exact ⟨_, hu.symm⟩

/-! ### The generators of the filters and of the targets -/

/-- The qubits of the block of a list of positions. -/
def blk (l : List (Fin 17)) : List (Fin 1 × Fin 17) := l.map fun b => (0, b)

/-- The `X` syndrome generators (pairing with the `X` part): one per face. -/
def gX8 : List (ℕ × ℕ) := (List.finRange 8).map fun f => (0, maskQ numB (blk (faceL f)))

/-- The `Z` syndrome generators (pairing with the `Z` part): one per face. -/
def gZ8 : List (ℕ × ℕ) := (List.finRange 8).map fun f => (maskQ numB (blk (faceL f)), 0)

/-- The logical parity of the `X` part. -/
def gXp : ℕ × ℕ := (0, maskQ numB (blk (List.finRange 17)))

/-- The logical parity of the `Z` part. -/
def gZp : ℕ × ℕ := (maskQ numB (blk (List.finRange 17)), 0)

/-- The sum of the `X` part of a block frame over a list of qubits, read through masks. -/
theorem sum_blk_x (v : Symp (Fin 1 × Fin 17) F2) (l : List (Fin 17)) :
    ((blk l).map (Symp.x v)).sum = (l.map (Symp.x (blockFrame v 0))).sum := by
  rw [blk, List.map_map]; rfl

/-- The sum of the `Z` part of a block frame over a list of qubits, read through masks. -/
theorem sum_blk_z (v : Symp (Fin 1 × Fin 17) F2) (l : List (Fin 17)) :
    ((blk l).map (Symp.z v)).sum = (l.map (Symp.z (blockFrame v 0))).sum := by
  rw [blk, List.map_map]; rfl

/-- The pairings with the `X` generators of the faces, read as face sums of the `Z` part. -/
theorem forall_gX8 (v : Symp (Fin 1 × Fin 17) F2) :
    (∀ g ∈ gX8, numB.pairA g v = 0) ↔ Symp.x (blockFrame v 0) ∈ tri17.toCSSCode.C_X.dual := by
  simp only [gX8, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, Num.pairA_zero_maskQ, sum_blk_x]
  exact (mem_dual_iff_faces _).symm

/-- The pairings with the `Z` generators of the faces, read as face sums of the `X` part. -/
theorem forall_gZ8 (v : Symp (Fin 1 × Fin 17) F2) :
    (∀ g ∈ gZ8, numB.pairA g v = 0) ↔ Symp.z (blockFrame v 0) ∈ tri17.toCSSCode.C_X.dual := by
  simp only [gZ8, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, Num.pairA_maskQ_zero, sum_blk_z]
  exact (mem_dual_iff_faces _).symm

/-- The pairing with the all-ones `X` operator, read as the sum of the `Z` part. -/
theorem pairA_gXp (v : Symp (Fin 1 × Fin 17) F2) :
    numB.pairA gXp v = ((List.finRange 17).map (Symp.x (blockFrame v 0))).sum := by
  rw [gXp, Num.pairA_zero_maskQ, sum_blk_x]

/-- The pairing with the all-ones `Z` operator, read as the sum of the `X` part. -/
theorem pairA_gZp (v : Symp (Fin 1 × Fin 17) F2) :
    numB.pairA gZp v = ((List.finRange 17).map (Symp.z (blockFrame v 0))).sum := by
  rw [gZp, Num.pairA_maskQ_zero, sum_blk_z]

/-- The block frame of one block determines membership in `blockHat 1`. -/
theorem mem_blockHat_one {W : Submodule F2 (Symp (Fin 17) F2)} {v : Symp (Fin 1 × Fin 17) F2} :
    v ∈ blockHat 1 W ↔ blockFrame v 0 ∈ W := by
  rw [mem_blockHat]
  exact ⟨fun h => h 0, fun h j => by rwa [Subsingleton.elim j 0]⟩

/-- **The normalizer of the code on one block** is cut out by `gX8 ++ gZ8`. -/
theorem mem_dual_hat_iff (v : Symp (Fin 1 × Fin 17) F2) :
    v ∈ Symp.dual (blockHat 1 tri17.toCSSCode.toStabCode.hat) ↔
      ∀ g ∈ gX8 ++ gZ8, numB.pairA g v = 0 := by
  rw [mem_dual_blockHat, List.forall_mem_append, forall_gX8, forall_gZ8]
  constructor
  · intro h
    exact CSSCode.mem_dual_hat_toStabCode.1 (h 0)
  · intro h j
    rw [Subsingleton.elim j 0]
    exact CSSCode.mem_dual_hat_toStabCode.2 h

/-- **The stabilizer space of `|0̄⟩` on one block** is cut out by `(gX8 ++ [gXp]) ++ gZ8`. -/
theorem mem_zeroT_iff (v : Symp (Fin 1 × Fin 17) F2) :
    v ∈ blockHat 1 (zeroSpace tri17.toCSSCode) ↔
      ∀ g ∈ (gX8 ++ [gXp]) ++ gZ8, numB.pairA g v = 0 := by
  rw [mem_blockHat_one, mem_zeroSpace, List.forall_mem_append, List.forall_mem_append,
    forall_gX8, forall_gZ8, List.forall_mem_singleton, pairA_gXp, mem_C_iff,
    ← mem_dual_iff_faces]

/-- **The stabilizer space of `|+̄⟩` on one block** is cut out by `gX8 ++ (gZ8 ++ [gZp])`. -/
theorem mem_plusT_iff (v : Symp (Fin 1 × Fin 17) F2) :
    v ∈ blockHat 1 (plusSpace tri17.toCSSCode) ↔
      ∀ g ∈ gX8 ++ (gZ8 ++ [gZp]), numB.pairA g v = 0 := by
  rw [mem_blockHat_one, mem_plusSpace, List.forall_mem_append, List.forall_mem_append,
    forall_gX8, forall_gZ8, List.forall_mem_singleton, pairA_gZp,
    show tri17.toCSSCode.C_Z = tri17.toCSSCode.C_X from rfl, mem_C_iff, ← mem_dual_iff_faces]

/-! ### The encoding of a signature -/

/-- **The encoding of a signature** for the generators `gs` (`17` of them): the syndrome classes
of the residual error in the bits `0`–`16`, and the detector values from bit `17` on. -/
def enc (gs : List (ℕ × ℕ)) {n : ℕ} (x : (Fin n → F2) × Symp (Fin 1 × Fin 17) F2) : ℕ :=
  pk 17 (numB.synA gs x.2) (vals (List.finRange n) fun i => decide (x.1 i = 1))

/-- The encoding of the trivial signature is `0`. -/
theorem enc_zero (gs : List (ℕ × ℕ)) (n : ℕ) : enc gs (n := n) 0 = 0 := by
  have h1 : numB.synA gs (0 : Symp (Fin 1 × Fin 17) F2) = 0 :=
    (numB.synA_eq_zero_iff gs 0).2 fun g _ => by
      have := numB.pairA_add g 0 0
      rw [add_zero] at this
      exact (add_eq_left.mp this.symm)
  have h2 : vals (List.finRange n) (fun i => decide ((0 : Fin n → F2) i = 1)) = 0 := by
    rw [show (fun i => decide ((0 : Fin n → F2) i = 1)) = fun _ => false from
      funext fun _ => by simp]
    exact vals_false _
  simp only [enc, Prod.snd_zero, Prod.fst_zero, h1, h2, pk, Nat.zero_shiftLeft, Nat.zero_or]

/-- A syndrome for `17` generators is below `2 ^ 17`. -/
theorem synA_lt (gs : List (ℕ × ℕ)) (hgs : gs.length = 17) (v : Symp (Fin 1 × Fin 17) F2) :
    numB.synA gs v < 2 ^ 17 := by
  have := bitsOf_lt (gs.map fun g => decide (numB.pairA g v = 1))
  rwa [List.length_map, hgs] at this

/-- The encoding is additive: the sum of signatures is encoded by the exclusive or. -/
theorem enc_add (gs : List (ℕ × ℕ)) (hgs : gs.length = 17) {n : ℕ}
    (x y : (Fin n → F2) × Symp (Fin 1 × Fin 17) F2) :
    enc gs (x + y) = enc gs x ^^^ enc gs y := by
  simp only [enc, Prod.fst_add, Prod.snd_add, numB.synA_add]
  rw [pk_xor (synA_lt gs hgs _) (synA_lt gs hgs _), ← vals_xor]
  congr 2
  funext i
  exact Num.decide_add_eq_one (x.1 i) (y.1 i)

/-- A signature with trivial detectors has no encoded bits from `17` on. -/
theorem enc_shiftRight (gs : List (ℕ × ℕ)) (hgs : gs.length = 17) {n : ℕ}
    (x : (Fin n → F2) × Symp (Fin 1 × Fin 17) F2) (hx : x.1 = 0) : enc gs x >>> 17 = 0 := by
  rw [enc, pk_shiftRight _ (synA_lt gs hgs _), hx]
  rw [show (fun i => decide ((0 : Fin n → F2) i = 1)) = fun _ => false from
    funext fun _ => by simp]
  exact vals_false _

/-- The low `17` bits of the encoding are the syndrome of the residual error. -/
theorem enc_mod (gs : List (ℕ × ℕ)) (hgs : gs.length = 17) {n : ℕ}
    (x : (Fin n → F2) × Symp (Fin 1 × Fin 17) F2) :
    enc gs x % 2 ^ 17 = numB.synA gs x.2 := by
  rw [enc, pk_mod _ (synA_lt gs hgs _)]

/-- The syndrome for a concatenation of generator lists packs the two syndromes. -/
theorem synA_append (A B : List (ℕ × ℕ)) (v : Symp (Fin 1 × Fin 17) F2) :
    numB.synA (A ++ B) v = pk A.length (numB.synA A v) (numB.synA B v) := by
  rw [Num.synA, List.map_append, bitsOf_append, List.length_map]
  rfl

/-- There are `8` face generators of `X` type. -/
theorem length_gX8 : gX8.length = 8 := by simp [gX8]

/-- There are `8` face generators of `Z` type. -/
theorem length_gZ8 : gZ8.length = 8 := by simp [gZ8]

/-- A syndrome is below `2` to the number of generators. -/
theorem synA_lt_len (gs : List (ℕ × ℕ)) (v : Symp (Fin 1 × Fin 17) F2) :
    numB.synA gs v < 2 ^ gs.length := by
  have := bitsOf_lt (gs.map fun g => decide (numB.pairA g v = 1))
  rwa [List.length_map] at this

/-! ### The tests -/

/-- The generators of the encoding of the preparation of `|0̄⟩`. -/
def gsZ : List (ℕ × ℕ) := (gX8 ++ [gXp]) ++ gZ8

/-- The generators of the encoding of the preparation of `|+̄⟩`. -/
def gsP : List (ℕ × ℕ) := (gZ8 ++ [gZp]) ++ gX8

/-- The generators of the encoding of `|0̄⟩` are `17`. -/
theorem length_gsZ : gsZ.length = 17 := by simp [gsZ, length_gX8, length_gZ8]

/-- The generators of the encoding of `|+̄⟩` are `17`. -/
theorem length_gsP : gsP.length = 17 := by simp [gsP, length_gX8, length_gZ8]

/-- The table `repD` of the weight-`≤ 2` masks by their syndrome carries its syndromes, for the
`X` and the `Z` checks of the faces. -/
theorem tableD_ok : tableOK (List.range 17) gX8 gZ8 repD repD = true := by decide +kernel

/-- The table `repC` (syndrome of the face checks and of the all-ones check) carries its
syndromes, as the `X` part of a correction. -/
theorem tableCZ_ok : tableOK (List.range 17) (gX8 ++ [gXp]) gZ8 repC repD = true := by
  decide +kernel

/-- The table `repC` carries its syndromes, as the `Z` part of a correction. -/
theorem tableCP_ok : tableOK (List.range 17) gX8 (gZ8 ++ [gZp]) repD repC = true := by
  decide +kernel

/-- **The test of an encoded signature of the preparation of `|0̄⟩` with `s` faults**: the residual
error passes the `s`-filter (a correction of the `X` and `Z` parts with at most `s` qubits in the
union of the supports, modulo `C^⊥`) and decodes with `2` errors to the stabilizer space of `|0̄⟩`
(the `X` part modulo `C`, the `Z` part modulo `C^⊥`). The candidates come from the tables
`repD`, `repC`, whose syndromes are checked once (`tableD_ok`, `tableCZ_ok`). -/
def goodZ (s y : ℕ) : Bool :=
  let r := y % 2 ^ 17
  lookW (List.range 17) s repD repD (r % 2 ^ 8) (r >>> 9) &&
    lookW (List.range 17) 2 repC repD (r % 2 ^ 9) (r >>> 9)

/-- **The test of an encoded signature of the preparation of `|+̄⟩` with `s` faults** (the `X`
and `Z` parts exchanged). -/
def goodP (s y : ℕ) : Bool :=
  let r := y % 2 ^ 17
  lookW (List.range 17) s repD repD (r >>> 9) (r % 2 ^ 8) &&
    lookW (List.range 17) 2 repD repC (r >>> 9) (r % 2 ^ 9)

/-- The low bits of a packed pair are the low bits of its first part. -/
theorem pk_mod_low {k j a b : ℕ} (hjk : j ≤ k) (ha : a < 2 ^ k) :
    pk k a b % 2 ^ j = a % 2 ^ j := by
  rw [← Nat.mod_mod_of_dvd (pk k a b) (Nat.pow_dvd_pow 2 hjk), pk_mod _ ha]

/-- **Soundness of the test of `|0̄⟩`** (Gottesman, Definitions 10.7 and 10.8): an encoded signature
that passes `goodZ s` has a residual error that passes the `s`-filter and decodes with `2`
errors to the stabilizer space of `|0̄⟩`. -/
theorem goodZ_sound (s : ℕ) (x : (Fin zeroDets.length → F2) × Symp (Fin 1 × Fin 17) F2)
    (h : goodZ s (enc gsZ x) = true) :
    PassesFilter (blockHat 1 tri17.toCSSCode.toStabCode.hat) s x.2 ∧
      Decodes (blockHat 1 (zeroSpace tri17.toCSSCode)) 2 x.2 0 := by
  have hr := enc_mod gsZ length_gsZ x
  simp only [goodZ, Bool.and_eq_true] at h
  rw [hr] at h
  have hlo := synA_lt_len (gX8 ++ [gXp]) x.2
  have h8 := synA_lt_len gX8 x.2
  rw [List.length_append, length_gX8, List.length_singleton] at hlo
  rw [length_gX8] at h8
  have e1 : numB.synA gsZ x.2 % 2 ^ 8 = numB.synA gX8 x.2 := by
    have := synA_append (gX8 ++ [gXp]) gZ8 x.2
    rw [List.length_append, length_gX8, List.length_singleton] at this
    rw [gsZ, this, pk_mod_low (by norm_num) hlo, synA_append, length_gX8, pk_mod _ h8]
  have e2 : numB.synA gsZ x.2 % 2 ^ 9 = numB.synA (gX8 ++ [gXp]) x.2 := by
    rw [gsZ, synA_append, List.length_append, length_gX8, List.length_singleton, pk_mod _ hlo]
  have e3 : numB.synA gsZ x.2 >>> 9 = numB.synA gZ8 x.2 := by
    rw [gsZ, synA_append, List.length_append, length_gX8, List.length_singleton,
      pk_shiftRight _ hlo]
  rw [e1, e3] at h
  rw [e2] at h
  exact ⟨numB.passesFilter_of_lookAny enum_numB gX8 gZ8 mem_dual_hat_iff s repD repD x.2
      (lookAny_of_lookW tableD_ok h.1),
    numB.decodes_of_lookAny enum_numB _ _ mem_zeroT_iff 2 repC repD x.2
      (lookAny_of_lookW tableCZ_ok h.2)⟩

/-- **Soundness of the test of `|+̄⟩`** (Gottesman, Definitions 10.7 and 10.8). -/
theorem goodP_sound (s : ℕ) (x : (Fin plusDets.length → F2) × Symp (Fin 1 × Fin 17) F2)
    (h : goodP s (enc gsP x) = true) :
    PassesFilter (blockHat 1 tri17.toCSSCode.toStabCode.hat) s x.2 ∧
      Decodes (blockHat 1 (plusSpace tri17.toCSSCode)) 2 x.2 0 := by
  have hr := enc_mod gsP length_gsP x
  simp only [goodP, Bool.and_eq_true] at h
  rw [hr] at h
  have hlo := synA_lt_len (gZ8 ++ [gZp]) x.2
  have h8 := synA_lt_len gZ8 x.2
  rw [List.length_append, length_gZ8, List.length_singleton] at hlo
  rw [length_gZ8] at h8
  have e1 : numB.synA gsP x.2 % 2 ^ 8 = numB.synA gZ8 x.2 := by
    have := synA_append (gZ8 ++ [gZp]) gX8 x.2
    rw [List.length_append, length_gZ8, List.length_singleton] at this
    rw [gsP, this, pk_mod_low (by norm_num) hlo, synA_append, length_gZ8, pk_mod _ h8]
  have e2 : numB.synA gsP x.2 % 2 ^ 9 = numB.synA (gZ8 ++ [gZp]) x.2 := by
    rw [gsP, synA_append, List.length_append, length_gZ8, List.length_singleton, pk_mod _ hlo]
  have e3 : numB.synA gsP x.2 >>> 9 = numB.synA gX8 x.2 := by
    rw [gsP, synA_append, List.length_append, length_gZ8, List.length_singleton,
      pk_shiftRight _ hlo]
  rw [e1, e3] at h
  rw [e2] at h
  have hP : ∀ v, v ∈ Symp.dual (blockHat 1 tri17.toCSSCode.toStabCode.hat) ↔
      ∀ g ∈ gX8 ++ gZ8, numB.pairA g v = 0 := mem_dual_hat_iff
  exact ⟨numB.passesFilter_of_lookAny enum_numB gX8 gZ8 hP s repD repD x.2
      (lookAny_of_lookW tableD_ok h.1),
    numB.decodes_of_lookAny enum_numB _ _ mem_plusT_iff 2 repD repC x.2
      (lookAny_of_lookW tableCP_ok h.2)⟩

/-! ### The signatures through the backward sweep -/

/-- A pair of masks reading one part of the block: `(0, mask)` reads the `X` part on the qubits
`qs`, `(mask, 0)` the `Z` part. -/
def IsBlk (g : ℕ × ℕ) : Prop := ∃ qs : List (Fin 1 × Fin 17), g = (0, maskQ numB qs) ∨
  g = (maskQ numB qs, 0)

/-- The mask of block qubits is the same in the two numberings. -/
theorem maskQ_inl (qs : List (Fin 1 × Fin 17)) :
    maskQ numP (qs.map Sum.inl) = maskQ numB qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, maskQ, List.foldr_cons] at ih ⊢
    rw [ih]
    rfl

/-- The pairing of a block generator with a frame of block and ancillas is its pairing with the
restriction to the block. -/
theorem pairA_numP {g : ℕ × ℕ} (hg : IsBlk g) (v : Symp (Fin 1 × Fin 17 ⊕ Fin 51) F2) :
    numP.pairA g v = numB.pairA g (restrictInl v) := by
  obtain ⟨qs, rfl | rfl⟩ := hg
  · rw [Num.pairA_zero_maskQ numB, ← maskQ_inl, Num.pairA_zero_maskQ, List.map_map]; rfl
  · rw [Num.pairA_maskQ_zero numB, ← maskQ_inl, Num.pairA_maskQ_zero, List.map_map]; rfl

/-- The `X` face generators read the block. -/
theorem isBlk_gX8 : ∀ g ∈ gX8, IsBlk g := by
  simp only [gX8, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  exact fun f => ⟨_, Or.inl rfl⟩

/-- The `Z` face generators read the block. -/
theorem isBlk_gZ8 : ∀ g ∈ gZ8, IsBlk g := by
  simp only [gZ8, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  exact fun f => ⟨_, Or.inr rfl⟩

/-- The generators of the encoding of `|0̄⟩` read the block. -/
theorem isBlk_gsZ : ∀ g ∈ gsZ, IsBlk g := by
  intro g hg
  simp only [gsZ, List.mem_append, List.mem_singleton] at hg
  rcases hg with (hg | rfl) | hg
  · exact isBlk_gX8 g hg
  · exact ⟨_, Or.inl rfl⟩
  · exact isBlk_gZ8 g hg

/-- The generators of the encoding of `|+̄⟩` read the block. -/
theorem isBlk_gsP : ∀ g ∈ gsP, IsBlk g := by
  intro g hg
  simp only [gsP, List.mem_append, List.mem_singleton] at hg
  rcases hg with (hg | rfl) | hg
  · exact isBlk_gZ8 g hg
  · exact ⟨_, Or.inr rfl⟩
  · exact isBlk_gX8 g hg

/-- **The functionals of the sweep**: the generators `gs` read on the final frame, then the
detectors `ds` read on the record flip. -/
def sweepFs (gs : List (ℕ × ℕ)) (ds : List (List ℕ)) : List Fn :=
  gs.map (fun g => (g, [])) ++ (List.finRange ds.length).map fun i => ((0, 0), ds[i])

section Sweep

variable (L : List RawOp) (hL : ∀ o ∈ L, numP.Valid o) (ds : List (List ℕ))

/-- **The encoded signature of a branch is the encoding of the functionals of the sweep.** -/
theorem enc_sig (gs : List (ℕ × ℕ)) (hgs : gs.length = 17) (hb : ∀ g ∈ gs, IsBlk g)
    (F : (numP.frag L hL).Loc → Symp (Fin 1 × Fin 17 ⊕ Fin 51) F2) :
    enc gs ((detHom L hL ds).prod (resHom L hL) F) = numP.absEnc L hL (sweepFs gs ds) F := by
  unfold Num.absEnc sweepFs
  rw [List.map_append, bitsOf_append, List.length_map, List.length_map, hgs, List.map_map,
    List.map_map]
  unfold enc
  have h1 : numB.synA gs ((detHom L hL ds).prod (resHom L hL) F).2 =
      bitsOf (gs.map ((fun f => decide (numP.absVal L hL f F = 1)) ∘ fun g => (g, []))) := by
    unfold Num.synA
    refine congrArg bitsOf (List.map_congr_left fun g hg => ?_)
    simp only [Function.comp_apply, Num.absVal, List.map_nil, List.sum_nil, add_zero,
      pairA_numP (hb g hg)]
    rfl
  have h2 : vals (List.finRange ds.length)
      (fun i => decide (((detHom L hL ds).prod (resHom L hL) F).1 i = 1)) =
      bitsOf ((List.finRange ds.length).map
        ((fun f => decide (numP.absVal L hL f F = 1)) ∘ fun i => ((0, 0), ds[i]))) := by
    unfold vals
    refine congrArg bitsOf (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply, Num.absVal, Num.pairA_zero_zero, zero_add]
    rfl
  rw [h1, h2]

/-- **The encoded signatures of the single faults lie in the list of the sweep.** -/
theorem mem_sweepSigs_enc (gs : List (ℕ × ℕ)) (hgs : gs.length = 17) (hb : ∀ g ∈ gs, IsBlk g) :
    ∀ x ∈ (numP.frag L hL).singleSigs ((detHom L hL ds).prod (resHom L hL)),
      enc gs x ∈ sweepSigs (sweepFs gs ds) L :=
  numP.mem_sweepSigs L hL enum_numP _ (enc gs) (sweepFs gs ds) (enc_sig L hL ds gs hgs hb)

end Sweep

end FTQCLean.Tower.D5

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Unitary.CnotCircuit
import FTQCLean.FT.LocalDecoder.SweepRule.Unitary.Correlated

/-!
# Logical CNOT gates between two measurement-free memories: Hamiltonian noise

Two blocks of the 4D toric code run the circuit of `Circuit.lean`. Before each round a schedule `g`
puts a transversal CNOT gate, in one of the two directions, or no gate. The qubits of both blocks
interact with one environment that is never renewed.

* `twoBlocks`: the two blocks as a `ClockedCircuit`. The noiseless action `V` is the ideal circuit
  of the CNOT gates.
* `toMatrix_eq_kronecker`, `clockOp_two`: with Pauli operators the circuit is `circ2` of
  `CnotCircuit.lean`, up to one phase for all states.
* `cnot_hamiltonian_threshold`: **below the threshold of one memory, the noisy circuit acts on the
  encoded data as the ideal CNOT gates**, up to an error that is small in `L`.
* `cnot_hamiltonian_threshold_separate`: the case in which every coupling acts on one block.
-/

open Finset Matrix PersistentEnv
open scoped Kronecker

namespace SweepRule.Unitary

variable {L T : ℕ} [NeZero L]

/-! ### Tensor squares, for any register -/

section Two

variable {S D K A : Type*} [Fintype S] [Fintype D] [Fintype K] [Fintype A] (e : K ≃ S × S)

omit [Fintype S] [Fintype D] [Fintype K] [Fintype A] in
theorem Matrix.isometry_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq D]
    {A : Matrix m n ℂ} {B : Matrix n D ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]

omit [Fintype D] [Fintype A] in
theorem isometry_two [DecidableEq D] {J : Matrix S D ℂ} (hJ : Jᴴ * J = 1) :
    ((J ⊗ₖ J).submatrix e id)ᴴ * (J ⊗ₖ J).submatrix e id = 1 := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
    hJ, one_kronecker_one, submatrix_id_id]

omit [Fintype D] [Fintype A] in
theorem isometry_two' [DecidableEq S] [DecidableEq K] {J : Matrix S S ℂ} (hJ : Jᴴ * J = 1) :
    ((J ⊗ₖ J).submatrix e e)ᴴ * (J ⊗ₖ J).submatrix e e = 1 := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
    hJ, one_kronecker_one, submatrix_one_equiv]

omit [Fintype S] [Fintype K] in
theorem complete_two [DecidableEq S] [DecidableEq K] {O : A → Matrix D S ℂ}
    (hO : ∑ a, (O a)ᴴ * O a = 1) :
    ∑ k : A × A, ((O k.1 ⊗ₖ O k.2).submatrix id e)ᴴ * (O k.1 ⊗ₖ O k.2).submatrix id e = 1 := by
  have h2 : (1 : Matrix K K ℂ) =
      ((∑ a, (O a)ᴴ * O a) ⊗ₖ ∑ a, (O a)ᴴ * O a).submatrix e e := by
    rw [hO, one_kronecker_one, submatrix_one_equiv]
  have h1 : ∀ k : A × A, ((O k.1 ⊗ₖ O k.2).submatrix id e)ᴴ * (O k.1 ⊗ₖ O k.2).submatrix id e =
      (((O k.1)ᴴ * O k.1) ⊗ₖ ((O k.2)ᴴ * O k.2)).submatrix e e := fun k => by
    rw [mul_kronecker_mul, ← conjTranspose_kronecker]
    rfl
  rw [h2]
  ext s t
  simp only [h1, Matrix.sum_apply, submatrix_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    sum_mul_sum]

omit [Fintype A] in
theorem two_step (G : Matrix (D × D) (D × D) ℂ) (N N' : Matrix S S ℂ) (B B' : Matrix S D ℂ) :
    (N ⊗ₖ N').submatrix e e * ((B ⊗ₖ B').submatrix e id * G) =
      ((N * B) ⊗ₖ (N' * B')).submatrix e id * G := by
  rw [← Matrix.mul_assoc, submatrix_mul_equiv, ← mul_kronecker_mul]

omit [Fintype A] in
/-- The product of the steps of a half round of both blocks is a tensor product. -/
theorem halfOp_two (J : Matrix S D ℂ) (G : Matrix (D × D) (D × D) ℂ) (g N N' : ℕ → Matrix S S ℂ)
    (m : ℕ) : halfOp ((J ⊗ₖ J).submatrix e id * G) (fun m => (g m ⊗ₖ g m).submatrix e e)
      (fun m => (N m ⊗ₖ N' m).submatrix e e) m =
        (halfOp J g N m ⊗ₖ halfOp J g N' m).submatrix e id * G := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [halfOp, ih, two_step, two_step]
    rfl

omit [Fintype A] [Fintype K] in
/-- The steps act on the states `j Φ` of the register as the maps `r` on the `Φ`, up to phases. -/
theorem halfOp_mulVec {X : Type*} {J : Matrix S D ℂ} {g N : ℕ → Matrix S S ℂ} (j : X → S → ℂ)
    (r : (D → ℂ) → ℕ → X) (h0 : ∀ φ, J *ᵥ φ = j (r φ 0)) (n : ℕ)
    (h : ∀ m < n, ∃ c : ℂ, ∀ φ, N m *ᵥ (g m *ᵥ j (r φ m)) = c • j (r φ (m + 1))) :
    ∃ c : ℂ, ∀ φ, halfOp J g N n *ᵥ φ = c • j (r φ n) := by
  induction n with
  | zero => exact ⟨1, fun φ => by rw [halfOp, h0, one_smul]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih fun m hm => h m (by omega)
    obtain ⟨c', hc'⟩ := h n n.lt_succ_self
    exact ⟨c * c', fun φ => by
      rw [halfOp, ← mulVec_mulVec, ← mulVec_mulVec, hc, mulVec_smul, mulVec_smul, hc', smul_smul]⟩

end Two

/-! ### The register of two blocks -/

/-- The qubits of one block. -/
abbrev Qub (L : ℕ) := Anc L ⊕ Dat L

/-- The basis states of the data of both blocks. -/
abbrev Dat2 (L : ℕ) := (Dat L → F2) × (Dat L → F2)

/-- A basis state of the register is one for each block. -/
def pairEquiv (L : ℕ) : (Qub L ⊕ Qub L → F2) ≃ (Qub L → F2) × (Qub L → F2) :=
  Equiv.sumArrowEquivProdArrow _ _ _

/-- The part of a Pauli operator on the block `j`. The first block has the phase. -/
def blockPauli (P : Pauli (Qub L ⊕ Qub L)) : Bool → Pauli (Qub L)
  | false => ⟨P.x ∘ Sum.inl, P.z ∘ Sum.inl, P.phase⟩
  | true => ⟨P.x ∘ Sum.inr, P.z ∘ Sum.inr, 0⟩

theorem sum_dotProduct_sum (u v : Qub L ⊕ Qub L → F2) :
    u ⬝ᵥ v = (u ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) + (u ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) :=
  Fintype.sum_sum_type _

/-- **A Pauli operator on the register is a tensor product.** -/
theorem toMatrix_eq_kronecker (P : Pauli (Qub L ⊕ Qub L)) : Pauli.toMatrix P =
    (Pauli.toMatrix (blockPauli P false) ⊗ₖ Pauli.toMatrix (blockPauli P true)).submatrix
      (pairEquiv L) (pairEquiv L) := by
  ext t s
  have h1 : t = s + P.x ↔ t ∘ Sum.inl = s ∘ Sum.inl + P.x ∘ Sum.inl ∧
      t ∘ Sum.inr = s ∘ Sum.inr + P.x ∘ Sum.inr := by
    refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => funext fun q => ?_⟩
    rcases q with q | q
    exacts [congrFun h.1 q, congrFun h.2 q]
  change _ = Pauli.toMatrix (blockPauli P false) (t ∘ Sum.inl) (s ∘ Sum.inl) *
    Pauli.toMatrix (blockPauli P true) (t ∘ Sum.inr) (s ∘ Sum.inr)
  simp only [Pauli.toMatrix_apply, blockPauli, h1, sum_dotProduct_sum]
  have h2 := F2.sign_add (R := ℂ) ((P.z ∘ Sum.inl) ⬝ᵥ (s ∘ Sum.inl)) ((P.z ∘ Sum.inr) ⬝ᵥ (s
    ∘ Sum.inr))
  simp only [F2.sign] at h2
  rw [h2, ite_and, ZMod.val_zero, pow_zero, one_mul]
  split_ifs <;> ring

/-- The gates of a step on both blocks. -/
noncomputable def gate2Mat (m : ℕ) : Matrix (Qub L ⊕ Qub L → F2) (Qub L ⊕ Qub L → F2) ℂ :=
  (gateMat m ⊗ₖ gateMat m).submatrix (pairEquiv L) (pairEquiv L)

/-- The ancillas of both blocks are discarded in the states `k`. -/
noncomputable def out2Mat (k : (Anc L → F2) × (Anc L → F2)) :
    Matrix (Dat2 L) (Qub L ⊕ Qub L → F2) ℂ :=
  ((outLin k.1).toMatrix' ⊗ₖ (outLin k.2).toMatrix').submatrix id (pairEquiv L)

/-- The CNOT gate on basis states. -/
def cnotPerm : Option Bool → Equiv.Perm (Dat2 L)
  | none => Equiv.refl _
  | some false => ⟨fun y => (y.1, y.2 + y.1), fun y => (y.1, y.2 + y.1),
      fun _ => Prod.ext rfl (F2.vec_add_add_cancel _ _),
      fun _ => Prod.ext rfl (F2.vec_add_add_cancel _ _)⟩
  | some true => ⟨fun y => (y.1 + y.2, y.2), fun y => (y.1 + y.2, y.2),
      fun _ => Prod.ext (F2.vec_add_add_cancel _ _) rfl,
      fun _ => Prod.ext (F2.vec_add_add_cancel _ _) rfl⟩

/-- The matrix of the CNOT gate. -/
noncomputable def cnotMatrix (g : Option Bool) : Matrix (Dat2 L) (Dat2 L) ℂ :=
  (LinearMap.funLeft ℂ ℂ (cnotPerm g)).toMatrix'

/-- The gate before the half round `h`. -/
noncomputable def gateBefore (g : ℕ → Option Bool) (h : ℕ) : Matrix (Dat2 L) (Dat2 L) ℂ :=
  if h % 2 = 0 then cnotMatrix (g (h / 2)) else 1

/-- The gate, and then new ancillas for both blocks. -/
noncomputable def in2Mat (g : ℕ → Option Bool) (h : ℕ) :
    Matrix (Qub L ⊕ Qub L → F2) (Dat2 L) ℂ :=
  (injLin.toMatrix' ⊗ₖ injLin.toMatrix').submatrix (pairEquiv L) id * gateBefore g h

/-- The ideal circuit of the CNOT gates of `n` rounds. -/
noncomputable def idealMatrix (g : ℕ → Option Bool) : ℕ → Matrix (Dat2 L) (Dat2 L) ℂ
  | 0 => 1
  | n + 1 => cnotMatrix (g n) * idealMatrix g n

/-! ### Isometries -/

theorem cnotMatrix_isometry (g : Option Bool) :
    (cnotMatrix (L := L) g)ᴴ * cnotMatrix g = 1 :=
  isometry_of_dotProduct fun v w =>
    Equiv.sum_comp (cnotPerm (L := L) g) fun y => star (v y) * w y

theorem gateBefore_isometry (g : ℕ → Option Bool) (h : ℕ) :
    (gateBefore (L := L) g h)ᴴ * gateBefore g h = 1 := by
  unfold gateBefore
  split_ifs
  exacts [cnotMatrix_isometry _, by simp]

theorem idealMatrix_isometry (g : ℕ → Option Bool) :
    ∀ n, (idealMatrix (L := L) g n)ᴴ * idealMatrix g n = 1
  | 0 => by simp [idealMatrix]
  | n + 1 => Matrix.isometry_mul (cnotMatrix_isometry _) (idealMatrix_isometry g n)

theorem in2Mat_isometry (g : ℕ → Option Bool) (h : ℕ) :
    (in2Mat (L := L) g h)ᴴ * in2Mat (L := L) g h = 1 :=
  Matrix.isometry_mul (isometry_two (pairEquiv L) inj_isometry) (gateBefore_isometry g h)

theorem gate2Mat_isometry (m : ℕ) (hm : m < 11) :
    (gate2Mat (L := L) m)ᴴ * gate2Mat (L := L) m = 1 :=
  isometry_two' (pairEquiv L) (gateMat_isometry m hm)

theorem out2Mat_complete : ∑ k, (out2Mat (L := L) k)ᴴ * out2Mat (L := L) k = 1 :=
  complete_two (O := fun k => (outLin (L := L) k).toMatrix') (pairEquiv L) out_complete

/-! ### Half rounds with Pauli operators -/

theorem stepLin_join (ks : ℕ → Anc L → F2) (m : ℕ) (Φ : State (Dat L) (Anc L)) :
    (stepLin ks m).toMatrix' *ᵥ join Φ = join (step ks m Φ) := LinearMap.toMatrix'_mulVec _ _

theorem gateMat_mulVec_join (m : ℕ) (hm : m < 11) (Φ : State (Dat L) (Anc L)) :
    gateMat m *ᵥ join Φ = join (gate (stepAt m) Φ) := by
  rw [gateMat, stepLin_join, step, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]

theorem step_mulVec_join (P : Pauli (Qub L)) (m : ℕ) (hm : m < 11) : ∃ c : ℂ,
    ∀ Φ : State (Dat L) (Anc L), Pauli.toMatrix P *ᵥ (gateMat m *ᵥ join Φ) =
      c • join (pauli2 (fr (frame P)) (gate (stepAt m) Φ)) := by
  obtain ⟨c, -, hc⟩ := toMatrix_mulVec_join P
  exact ⟨c, fun Φ => by rw [gateMat_mulVec_join m hm, hc]⟩

theorem injLin_mulVec (φ : Vec (Dat L)) : injLin.toMatrix' *ᵥ φ = join (plus φ) :=
  LinearMap.toMatrix'_mulVec _ _

theorem outLin_mulVec (k : Anc L → F2) (Φ : State (Dat L) (Anc L)) :
    (outLin k).toMatrix' *ᵥ join Φ = dualize dualDat fun y => Φ y k :=
  LinearMap.toMatrix'_mulVec _ _

theorem halfLin_mulVec (P : ℕ → Frame L) (k : Anc L → F2) (φ : Vec (Dat L)) :
    (halfLin P k).toMatrix' *ᵥ φ = dualize dualDat fun y => hrun P φ 11 y k :=
  LinearMap.toMatrix'_mulVec _ _

/-- **A half round of one block with Pauli operators is `halfLin`**, up to one phase for all
states. -/
theorem exists_smul_half (P : ℕ → Pauli (Qub L)) (k : Anc L → F2) : ∃ c : ℂ,
    (outLin k).toMatrix' * halfOp injLin.toMatrix' gateMat (fun m => Pauli.toMatrix (P m)) 11 =
      c • (halfLin (fun m => frame (P m)) k).toMatrix' := by
  have h1 := halfOp_mulVec (N := fun m => Pauli.toMatrix (P m)) join
    (hrun fun m => frame (P m)) injLin_mulVec 11 fun m hm =>
      (step_mulVec_join (P m) m hm).imp fun c hc φ => hc _
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, Matrix.ext_iff_mulVec.2 fun φ => ?_⟩
  rw [← mulVec_mulVec, hc, mulVec_smul, outLin_mulVec, smul_mulVec, halfLin_mulVec]

/-- The state of two blocks as a vector. -/
def unc (χ : Vec2 L) : Dat2 L → ℂ := fun y => χ y.1 y.2

/-- Operators on both blocks as a matrix. -/
theorem kronecker_mulVec_unc (F G : Vec (Dat L) →ₗ[ℂ] Vec (Dat L)) (χ : Vec2 L) :
    (F.toMatrix' ⊗ₖ G.toMatrix') *ᵥ unc χ = unc (on0 F (on1 G χ)) := by
  funext ⟨ya, yb⟩
  change _ = F (fun y => G (χ y) yb) ya
  rw [← LinearMap.toMatrix'_mulVec F]
  simp only [← LinearMap.toMatrix'_mulVec G, mulVec, dotProduct, Fintype.sum_prod_type,
    kroneckerMap_apply, mul_sum, mul_assoc]
  rfl

theorem gateBefore_mulVec (g : ℕ → Option Bool) (h : ℕ) (χ : Vec2 L) :
    gateBefore g h *ᵥ unc χ = unc (gate2 g h χ) := by
  unfold gateBefore gate2
  split_ifs
  · rw [cnotMatrix, LinearMap.toMatrix'_mulVec]
    rcases g (h / 2) with _ | _ | _ <;> rfl
  · rw [one_mulVec]

/-- **A half round of both blocks with Pauli operators**, up to one phase for all states. -/
theorem exists_smul_half2 (P : ℕ → Pauli (Qub L ⊕ Qub L)) (g : ℕ → Option Bool) (h : ℕ)
    (k : (Anc L → F2) × (Anc L → F2)) : ∃ c : ℂ, ∀ χ : Vec2 L,
      (out2Mat k * halfOp (in2Mat g h) gate2Mat (fun m => Pauli.toMatrix (P m)) 11) *ᵥ unc χ =
        c • unc (on0 (halfLin (fun m => frame (blockPauli (P m) false)) k.1)
          (on1 (halfLin (fun m => frame (blockPauli (P m) true)) k.2) (gate2 g h χ))) := by
  obtain ⟨c, hc⟩ := exists_smul_half (fun m => blockPauli (P m) false) k.1
  obtain ⟨c', hc'⟩ := exists_smul_half (fun m => blockPauli (P m) true) k.2
  refine ⟨c * c', fun χ => ?_⟩
  have h1 := halfOp_two (pairEquiv L) injLin.toMatrix' (gateBefore g h) gateMat
    (fun m => Pauli.toMatrix (blockPauli (P m) false))
    (fun m => Pauli.toMatrix (blockPauli (P m) true)) 11
  simp only [toMatrix_eq_kronecker]
  rw [show halfOp (in2Mat g h) gate2Mat _ 11 = _ from h1, out2Mat, ← Matrix.mul_assoc,
    submatrix_mul_equiv, ← mul_kronecker_mul, hc, hc', submatrix_id_id, ← mulVec_mulVec,
    gateBefore_mulVec, smul_kronecker, kronecker_smul, smul_smul, smul_mulVec,
    kronecker_mulVec_unc]

/-- The states of the discarded ancillas for each block. -/
def split2 (ks : ℕ → (Anc L → F2) × (Anc L → F2)) (h : ℕ) : Bool → Anc L → F2
  | false => (ks h).1
  | true => (ks h).2

/-- **The circuit with Pauli operators is `circ2`** of their frames, up to one phase for all
states. -/
theorem clockOp_two (P : ℕ → Pauli (Qub L ⊕ Qub L)) (g : ℕ → Option Bool)
    (ks : ℕ → (Anc L → F2) × (Anc L → F2)) (n : ℕ) : ∃ c : ℂ, ∀ χ : Vec2 L,
      clockOp (in2Mat g) gate2Mat out2Mat (fun i => Pauli.toMatrix (P i)) ks n *ᵥ unc χ =
        c • unc (circ2 (fun j => frames fun i => blockPauli (P i) j) g (split2 ks) χ n) := by
  induction n with
  | zero => exact ⟨1, fun χ => by rw [clockOp, one_mulVec, one_smul]; rfl⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := exists_smul_half2 (fun m => P (11 * n + m)) g n (ks n)
    exact ⟨c * c', fun χ => by rw [clockOp, ← mulVec_mulVec, hc, mulVec_smul, hc', smul_smul]; rfl⟩

/-! ### The clocked circuit -/

/-- The encoded states of the two blocks. -/
def codeSp2 (L : ℕ) [NeZero L] : Submodule ℂ (Dat2 L → ℂ) where
  carrier := {φ | IsCode2 fun ya yb => φ (ya, yb)}
  add_mem' {φ χ} hφ hχ :=
    ⟨fun yb => (codeSp L).add_mem (x := fun ya => φ (ya, yb)) (y := fun ya => χ (ya, yb))
      (hφ.1 yb) (hχ.1 yb), fun ya => (codeSp L).add_mem (x := fun yb => φ (ya, yb))
        (y := fun yb => χ (ya, yb)) (hφ.2 ya) (hχ.2 ya)⟩
  zero_mem' := ⟨fun _ => (codeSp L).zero_mem, fun _ => (codeSp L).zero_mem⟩
  smul_mem' c φ hφ :=
    ⟨fun yb => (codeSp L).smul_mem (x := fun ya => φ (ya, yb)) c (hφ.1 yb),
      fun ya => (codeSp L).smul_mem (x := fun yb => φ (ya, yb)) c (hφ.2 ya)⟩

theorem mem_codeSp2 {ψ : Dat2 L → ℂ} : ψ ∈ codeSp2 L ↔ IsCode2 fun ya yb => ψ (ya, yb) := Iff.rfl

theorem exists_code2 : ∃ ψ ∈ codeSp2 L, ψ ≠ 0 := by
  obtain ⟨φ, hφ, h0⟩ := exists_isCode L
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  refine ⟨fun s => φ s.1 * φ s.2, mem_codeSp2.2 ⟨fun yb => ?_, fun ya =>
    (codeSp L).smul_mem (φ ya) hφ⟩,
    fun h => mul_ne_zero hy hy (congrFun h (y, y))⟩
  have h1 := (codeSp L).smul_mem (φ yb) hφ
  rwa [show φ yb • φ = fun ya => φ ya * φ yb from funext fun ya => mul_comm _ _] at h1

/-- The qubits of the place `l` in both blocks. -/
def qubits2 (l : CLoc T L) : Finset (Qub L ⊕ Qub L) := (qubits l).disjSum (qubits l)

theorem idealMatrix_mulVec (g : ℕ → Option Bool) (ψ : Vec2 L) (n : ℕ) :
    idealMatrix g n *ᵥ unc ψ = unc (idealCnot g ψ n) := by
  induction n with
  | zero => exact one_mulVec _
  | succ n ih =>
    rw [idealMatrix, ← mulVec_mulVec, ih, cnotMatrix, LinearMap.toMatrix'_mulVec, idealCnot]
    rcases g n with _ | _ | _ <;> rfl

theorem compat_blocks {Φ : Finset (CLoc T L)} {P : ℕ → Pauli (Qub L ⊕ Qub L)}
    (hP : ∀ i, ∀ q ∈ (P i).support, ∃ l ∈ Φ, idx l = i ∧ q ∈ qubits2 l) (j : Bool) :
    Compat (frames fun i => blockPauli (P i) j) Φ := by
  refine compat_frames fun i q hq => ?_
  obtain ⟨l, hl, h5, h6⟩ : ∃ l ∈ Φ, idx l = i ∧ q ∈ qubits l := by
    have h1 := GenPauli.mem_support.1 hq
    rcases j with _ | _
    · obtain ⟨l, hl, h, h'⟩ := hP i (.inl q) (GenPauli.mem_support.2 h1)
      exact ⟨l, hl, h, inl_mem_disjSum.1 h'⟩
    · obtain ⟨l, hl, h, h'⟩ := hP i (.inr q) (GenPauli.mem_support.2 h1)
      exact ⟨l, hl, h, inr_mem_disjSum.1 h'⟩
  have h4 := (mem_filter.1 h6).2
  have h6 := l.1.2.isLt
  unfold idx at h5
  have h7 : i % 11 = l.1.2 := by omega
  exact mem_filter.2 ⟨mem_univ _, l, hl, by omega, h7.symm, h7.symm ▸ h4⟩

/-- Pauli errors on a set of places without a linked part act on encoded states as the ideal
circuit, up to a factor. -/
theorem restores2 (hL : 8 ≤ L) (g : ℕ → Option Bool) {Φ : Finset (CLoc T L)}
    (hΦ : ¬ LinkedFaults Φ) {P : ℕ → Pauli (Qub L ⊕ Qub L)}
    (hP : ∀ i, ∀ q ∈ (P i).support, ∃ l ∈ Φ, idx l = i ∧ q ∈ qubits2 l)
    (ks : ℕ → (Anc L → F2) × (Anc L → F2)) {ψ : Dat2 L → ℂ} (hψ : ψ ∈ codeSp2 L) : ∃ c : ℂ,
      clockOp (in2Mat g) gate2Mat out2Mat (fun i => Pauli.toMatrix (P i)) ks
        (2 * (T + L) + 1 + 1) *ᵥ ψ = c • idealMatrix g (T + 1 + L) *ᵥ ψ := by
  obtain ⟨κ, hκ⟩ := harmless2_of_not_linked hL hΦ g _ (compat_blocks hP)
  obtain ⟨s, -, hs⟩ := hκ (split2 ks)
  obtain ⟨c, hc⟩ := clockOp_two P g ks (2 * (T + L) + 1 + 1)
  have h3 := hs (fun ya yb => ψ (ya, yb)) (mem_codeSp2.1 hψ)
  rw [show 2 * (T + 1 + L) = 2 * (T + L) + 1 + 1 by ring] at h3
  have h4 := hc fun ya yb => ψ (ya, yb)
  rw [h3] at h4
  have h5 := idealMatrix_mulVec g (fun ya yb => ψ (ya, yb)) (T + 1 + L)
  change _ *ᵥ ψ = _ at h4 h5
  rw [h4, h5]
  split_ifs
  · exact ⟨c * s, smul_smul _ _ _⟩
  · exact ⟨0, by rw [zero_smul]; exact smul_zero _⟩

/-- **The two blocks with the CNOT gates of the schedule `g`** as a clocked circuit. -/
noncomputable def twoBlocks (hL : 8 ≤ L) (g : ℕ → Option Bool) : ClockedCircuit
    (qubits2 (T := T) (L := L)) (Dat2 L) ((Anc L → F2) × (Anc L → F2)) where
  J := in2Mat g
  g := gate2Mat
  O := out2Mat
  V := idealMatrix g (T + 1 + L)
  code := codeSp2 L
  isometry_J := in2Mat_isometry g
  isometry_g := gate2Mat_isometry
  complete_O := out2Mat_complete
  isometry_V := idealMatrix_isometry g _
  exists_code := exists_code2
  restores _ hΦ _ hP ks _ hψ := restores2 hL g hΦ hP ks hψ

/-! ### The theorem -/

variable {E : Type} [Fintype E] [DecidableEq E] {R : Type}

local instance : DecidableEq (Dat2 L) := inferInstance

local instance : Fintype ((Anc L → F2) × (Anc L → F2)) := inferInstance

/-- The vector `Ψ` of data, environment and reference system after the ideal CNOT gates of `n`
rounds on the data. -/
def idealState (g : ℕ → Option Bool) (n : ℕ) (Ψ : (Dat2 L × E) × R → ℂ) (e : E) (p : Dat2 L × R) :
    ℂ := idealCnot g (fun ya yb => Ψ (((ya, yb), e), p.2)) n p.1.1 p.1.2

/-- The state of data and reference system after the ideal CNOT gates of `n` rounds. -/
noncomputable def idealOutput (g : ℕ → Option Bool) (n : ℕ) (Ψ : (Dat2 L × E) × R → ℂ) :
    Matrix (Dat2 L × R) (Dat2 L × R) ℂ :=
  ∑ e, vecMulVec (idealState g n Ψ e) (star (idealState g n Ψ e))

/-- The state of data and reference system after the noisy circuit of the two blocks. The matrices
`U i` act on both blocks and the environment after the step `i`. The sum is over the states of all
discarded ancillas and of the final environment. -/
noncomputable def noisyOutput (T : ℕ) (hL : 8 ≤ L) (g : ℕ → Option Bool)
    (U : ℕ → Matrix ((Qub L ⊕ Qub L → F2) × E) ((Qub L ⊕ Qub L → F2) × E) ℂ)
    (Ψ : (Dat2 L × E) × R → ℂ) : Matrix (Dat2 L × R) (Dat2 L × R) ℂ :=
  ∑ q, vecMulVec ((twoBlocks (T := T) hL g).outVec U Ψ q)
    (star ((twoBlocks (T := T) hL g).outVec U Ψ q))

/-- **Logical CNOT gates without measurement, with Hamiltonian noise.**

Two blocks of the 4D toric code run Toom's rule with fresh ancillas, CNOT, Hadamard and `CCZ` gates,
without measurement and without classical computation. Before the round `n` the schedule `g n` puts
a transversal CNOT gate on the data, in one of the two directions, or no gate. So a logical gate can
come in every round, without a wait for error correction. After every step of `T` rounds the qubits
and an environment `E` evolve with the Hamiltonians of `IsCoupled`: any Hamiltonian of the
environment, and for every place `l` one Hermitian coupling, of norm at most `η`, of the qubits of
`l` *in both blocks* (`qubits2`) to the environment. All couplings of a step act at the same time.
Then `L + 1` rounds follow, with their gates, in which only the environment evolves.

`Ψ` is any unit vector of data, environment and reference system in which the data are encoded:
every component `Ψ (·, e, r)` is in the code space of both blocks (`IsCode2`). The three may be
entangled in any way, and so may the two blocks. For `η ≤ linkedRate`, about `10 ^ (-212)`, the
state of data and reference system after the circuit has trace distance at most `4 (exp (352 T L ^ 4
(η / linkedRate) ^ (⌊L / 4⌋ / 3232768 + 1)) - 1)` from that after the ideal CNOT gates. The
threshold is that of one memory and does not depend on the schedule.

*What is new.* Dünnweber, Styliaris and Trivedi, arXiv:2601.20818, have measurement-free universal
computation in two dimensions, with a concatenated code. A bound for fault paths is the definition
of their noise, and they remark that it holds for weak local couplings to a bath; the argument goes
back to Aliferis, Gottesman and Preskill, arXiv:quant-ph/0504218. New here: a topological code
without a hierarchy, and the formal proof, in which the bound for the fault paths is derived from
the Hamiltonian.

*Limits.*
* The gates are logical CNOT gates between two blocks only. They are not universal.
* The transversal gates are ideal and instantaneous, like all steps; the noise acts between the
  steps. A CNOT gate couples qubits at the same place of the two lattices.
* The couplings are local: each acts on the qubits of one place, in both blocks. Pair terms of long
  range, as in `long_range_threshold` for one block, are not covered.
* The ancillas are removed cleanly when they are discarded: afterwards the environment neither acts
  on them nor reads them.
* Odd half rounds are written on the dual lattice, as in `hamiltonian_threshold`.
* The environment has finite dimension. The data are perfectly encoded at the start, and the last
  `L + 1` rounds have no faults.
* The bound improves with `L` only from `L = 12931072` on. -/
theorem cnot_hamiltonian_threshold (hL : 8 ≤ L) (hT : 0 < T) (g : ℕ → Option Bool) {η : ℝ}
    (hη : η ≤ linkedRate) {HB : ℕ → ℝ → Matrix E E ℂ}
    {H : CLoc T L → ℝ → Matrix ((Qub L ⊕ Qub L → F2) × E) ((Qub L ⊕ Qub L → F2) × E) ℂ}
    (hN : IsCoupled qubits2 HB H η) [Fintype R] [DecidableEq R] {Ψ : (Dat2 L × E) × R → ℂ}
    (hΨ : ∀ e r, IsCode2 fun ya yb => Ψ (((ya, yb), e), r)) (h1 : star Ψ ⬝ᵥ Ψ = 1) :
    traceDistance (idealOutput g (T + 1 + L) Ψ) (noisyOutput T hL g (regEvolution HB H) Ψ) ≤
      4 * linkedBound T L η := by
  have : Nonempty E := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simp [dotProduct] at h1
  have : Nonempty (CLoc T L) := ⟨((⟨0, by omega⟩, 0), (0, ∅))⟩
  have h2 : ∀ e, idealState g (T + 1 + L) Ψ e =
      fun p : Dat2 L × R => (twoBlocks (T := T) hL g).ideal Ψ ((p.1, e), p.2) := fun e =>
    funext fun p => (congrFun (idealMatrix_mulVec g (fun ya yb => Ψ (((ya, yb), e), p.2))
      (T + 1 + L)) p.1).symm
  simp only [idealOutput, h2]
  have hU : IsLocallyBoundedOn qubits2 (regEvolution HB H) η := amplitudes_regEvolution hN
  exact (twoBlocks hL g).threshold hη hN.nonneg hU hΨ h1

omit [NeZero L] in
open scoped Matrix.Norms.L2Operator in
/-- Two couplings to the same environment. -/
theorem IsCoupled.add {ι : Type} [Fintype ι] [DecidableEq ι] {Q Q' Q₂ : CLoc T L → Finset ι}
    {HB : ℕ → ℝ → Matrix E E ℂ} {H H' : CLoc T L → ℝ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ}
    {η η' : ℝ} (h : IsCoupled Q HB H η) (h' : IsCoupled Q' HB H' η') (hQ : ∀ l, Q l ⊆ Q₂ l)
    (hQ' : ∀ l, Q' l ⊆ Q₂ l) : IsCoupled Q₂ HB (fun l t => H l t + H' l t) (η + η') where
  nonneg := add_nonneg h.nonneg h'.nonneg
  isHermitian_bath := h.isHermitian_bath
  continuous_bath := h.continuous_bath
  mem l t := by
    have hm : ∀ {S : Finset ι}, S ⊆ Q₂ l → interactionsOn (E := E) S ≤ interactionsOn (Q₂ l) :=
      fun hS => Submodule.span_mono fun _ ⟨A, V, hA, hM⟩ => ⟨A, V, hA.mono hS, hM⟩
    exact Submodule.add_mem _ (hm (hQ l) (h.mem l t)) (hm (hQ' l) (h'.mem l t))
  isHermitian l t := (h.isHermitian l t).add (h'.isHermitian l t)
  continuous l := (h.continuous l).add (h'.continuous l)
  norm_le l t ht := (norm_add_le _ _).trans (add_le_add (h.norm_le l t ht) (h'.norm_le l t ht))

/-- **`cnot_hamiltonian_threshold` for couplings that each act on one block**, of norm at most `η`:
`H l` on the qubits of the place `l` in the first block, `H' l` in the second one. Both blocks have
the same environment, so their errors can be correlated. The two couplings of a place are one of
norm `2 η`. -/
theorem cnot_hamiltonian_threshold_separate (hL : 8 ≤ L) (hT : 0 < T) (g : ℕ → Option Bool)
    {η : ℝ} (hη : 2 * η ≤ linkedRate) {HB : ℕ → ℝ → Matrix E E ℂ}
    {H H' : CLoc T L → ℝ → Matrix ((Qub L ⊕ Qub L → F2) × E) ((Qub L ⊕ Qub L → F2) × E) ℂ}
    (hN : IsCoupled (fun l => (qubits l).disjSum ∅) HB H η)
    (hN' : IsCoupled (fun l => (∅ : Finset (Qub L)).disjSum (qubits l)) HB H' η)
    [Fintype R] [DecidableEq R] {Ψ : (Dat2 L × E) × R → ℂ}
    (hΨ : ∀ e r, IsCode2 fun ya yb => Ψ (((ya, yb), e), r)) (h1 : star Ψ ⬝ᵥ Ψ = 1) :
    traceDistance (idealOutput g (T + 1 + L) Ψ)
      (noisyOutput T hL g (regEvolution HB fun l t => H l t + H' l t) Ψ) ≤
        4 * linkedBound T L (2 * η) :=
  cnot_hamiltonian_threshold hL hT g hη (two_mul η ▸ hN.add hN'
    (fun _ => disjSum_mono Subset.rfl (empty_subset _))
    fun _ => disjSum_mono (empty_subset _) Subset.rfl) hΨ h1

end SweepRule.Unitary

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.PauliFTE
import FTQCLean.FT.ExRec.SharedEnvironment.EnvLevel

/-!
# Pauli branches of the levels with environment blocks

A level compiled from gadgets on qubits whose gadgets are fault tolerant on their Pauli branches
(`SegLevel.IsFTPauli` without environment blocks) keeps this property when idle environment
blocks are added (`SegLevel.addEnv`), the added blocks being the environment blocks. A Pauli
branch of the compiled circuit with environment blocks that acts outside the physical systems
of the environment blocks is a Pauli branch of the compiled circuit, placed on the systems of
the blocks, and its decoded operator is the decoded branch times the identity on the decoded
environment blocks. So the gadgets of the level with environment blocks are fault tolerant inside
every realization of the noise of Definition 14.1 that reaches the environment blocks through
their environments only (`SegLevel.IsFTE`), as for the levels compiled from a kit
(`HilbertMB.Kit.isFTE_level_addEnv`).

## Main statements

* `Kit.lift_inl_eq_kronecker`: an operator placed on the first systems of `Q ⊕ Z` is `N ⊗ 1`.
* `PauliLift.exists_lift_inl_of_mem_pauliMats`: a Pauli operator of `Q ⊕ Z` acting on systems
  of `Q` only is a Pauli operator of `Q`, placed.
* `CMCircuit.exists_lift_of_mem_branchSet_addEnv`: the Pauli branches of a circuit with idle
  environment blocks that act outside them are the placed Pauli branches of the circuit.
* `SegLevel.regDec_addEnv_lift`: the decoded operator of a placed operator.
* `SegLevel.isFTPauli_addEnv`: **`IsFTPauli` passes to the level with environment blocks.**
* `SegLevel.isFTE_addEnv_of_isFTPauli`: **the hypothesis of Theorem 14.6 with environment
  blocks, from the Pauli branches of the gadgets of the level.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Corollary 10.2, Theorem 10.3, Definitions 10.5, 10.10–10.18, 14.1,
Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker

/-- The first part of a function on `α ⊕ β`. -/
private theorem sumArrow_fst {α β γ : Type} (f : α ⊕ β → γ) :
    (Equiv.sumArrowEquivProdArrow α β γ f).1 = f ∘ Sum.inl :=
  rfl

/-- The second part of a function on `α ⊕ β`. -/
private theorem sumArrow_snd {α β γ : Type} (f : α ⊕ β → γ) :
    (Equiv.sumArrowEquivProdArrow α β γ f).2 = f ∘ Sum.inr :=
  rfl

/-- A function on `α ⊕ β` read along the embedding of `α`. -/
private theorem comp_inl_emb {α β γ : Type} (f : α ⊕ β → γ) :
    f ∘ ⇑(Function.Embedding.inl : α ↪ α ⊕ β) = f ∘ Sum.inl :=
  rfl

namespace HilbertMB

namespace Kit

/-- **An operator placed on the first systems of `Q ⊕ Z`** is the operator times the identity
on the systems of `Z`. -/
theorem lift_inl_eq_kronecker {Q Z L : Type} [Fintype Q] [Fintype Z] [DecidableEq Q]
    [DecidableEq Z] [DecidableEq L] (N : Matrix (Q → L) (Q → L) ℂ) :
    lift Function.Embedding.inl N = (N ⊗ₖ (1 : Matrix (Z → L) (Z → L) ℂ)).submatrix
      (Equiv.sumArrowEquivProdArrow Q Z L) (Equiv.sumArrowEquivProdArrow Q Z L) := by
  ext σ τ
  rw [lift_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  have h : (∀ b, (∀ a, Function.Embedding.inl a ≠ b) → σ b = τ b) ↔
      σ ∘ Sum.inr = τ ∘ Sum.inr := by
    refine ⟨fun h => funext fun z => h (Sum.inr z) fun a => Sum.inl_ne_inr, fun h b hb => ?_⟩
    rcases b with a | z
    · exact absurd rfl (hb a)
    · exact congrFun h z
  simp only [sumArrow_fst, sumArrow_snd, comp_inl_emb]
  by_cases h' : σ ∘ Sum.inr = τ ∘ Sum.inr
  · rw [ite_eq_left (h.2 h')]
    simp [h']
  · rw [ite_eq_right (mt h.1 h')]
    simp [h']

end Kit

end HilbertMB

namespace PauliLift

/-- **A Pauli operator of `Q ⊕ Z` acting on systems of `S ⊆ Q` only** is a Pauli operator of
the systems `S`, placed on the first systems. -/
theorem exists_lift_inl_of_mem_pauliMats {Q Z : Type} [Fintype Q] [DecidableEq Q] [Fintype Z]
    [DecidableEq Z] {S : Finset Q} {Y : Matrix (Q ⊕ Z → F2) (Q ⊕ Z → F2) ℂ}
    (hY : Y ∈ pauliMats (S.map Function.Embedding.inl)) :
    ∃ Y₁ ∈ pauliMats S, Y = HilbertMB.Kit.lift Function.Embedding.inl Y₁ := by
  obtain ⟨P, hP, rfl⟩ := hY
  have hr : ∀ z, P.x (Sum.inr z) = 0 ∧ P.z (Sum.inr z) = 0 := fun z => by
    by_contra h
    have := hP (GenPauli.mem_support.2 (not_and_or.1 h))
    simp at this
  refine ⟨Pauli.toMatrix ⟨P.x ∘ Sum.inl, P.z ∘ Sum.inl, P.phase⟩, ⟨_, fun b hb => ?_, rfl⟩, ?_⟩
  · have hb' := GenPauli.mem_support.1 hb
    have := hP ((GenPauli.mem_support (i := Sum.inl b)).2 hb')
    simpa using this
  · rw [HilbertMB.Kit.lift_inl_eq_kronecker]
    ext σ τ
    rw [submatrix_apply, kroneckerMap_apply, Pauli.toMatrix_apply, Pauli.toMatrix_apply,
      Matrix.one_apply]
    have hd : P.z ⬝ᵥ τ = (P.z ∘ Sum.inl) ⬝ᵥ (τ ∘ Sum.inl) := by
      simp [dotProduct, Fintype.sum_sum_type, (hr _).2]
    have he : σ = τ + P.x ↔ σ ∘ Sum.inl = τ ∘ Sum.inl + P.x ∘ Sum.inl ∧
        σ ∘ Sum.inr = τ ∘ Sum.inr := by
      constructor
      · rintro rfl
        exact ⟨rfl, funext fun z => by simp [(hr z).1]⟩
      · rintro ⟨h1, h2⟩
        funext b
        rcases b with a | z
        · exact congrFun h1 a
        · simpa [(hr z).1] using congrFun h2 z
    simp only [sumArrow_fst, sumArrow_snd, hd, he]
    split_ifs <;> simp_all

end PauliLift

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : CMCircuit n (B → F2) M Out)
  {X : Type} [Fintype X] [DecidableEq X] {φ : (X → F2) → ℂ} {hφ : star φ ⬝ᵥ φ = 1}
  (F : Finset (Fin (n + 2)))

/-- **The Pauli branches of a circuit with idle environment blocks** (Corollary 10.2) whose
Pauli operators act outside the environment blocks are the Pauli branches of the circuit,
placed on the systems of its blocks, with the same outcomes. -/
theorem exists_lift_of_mem_branchSet_addEnv (blk : Fin (n + 2) → Finset B) :
    ∀ (l : List (Fin (n + 2))) (m : M) (o : (C.addEnv X φ hφ).OPath l)
      {T : Matrix (B ⊕ X → F2) (B ⊕ X → F2) ℂ},
      T ∈ (C.addEnv X φ hφ).branchSet F
          (fun x _ => PauliLift.pauliMats ((blk x).map Function.Embedding.inl)) l m o →
      ∃ T₁ ∈ C.branchSet F (fun x _ => PauliLift.pauliMats (blk x)) l m (C.opathOfEnv l o),
        T = HilbertMB.Kit.lift Function.Embedding.inl T₁
  | [], _, _, _, h => ⟨1, rfl, by rw [h, HilbertMB.Kit.lift_one]⟩
  | x :: l, m, o, _, h => by
    obtain ⟨t, ht, h⟩ := h
    obtain ⟨t₁, ht₁, rfl⟩ := exists_lift_of_mem_branchSet_addEnv blk l (C.upd x m o.1) o.2 ht
    rcases h with ⟨hx, Y, hY, q, rfl⟩ | ⟨hx, rfl⟩
    · obtain ⟨Y₁, hY₁, rfl⟩ := PauliLift.exists_lift_inl_of_mem_pauliMats hY
      refine ⟨t₁ * (Y₁ * C.gate x m q), ⟨t₁, ht₁, Or.inl ⟨hx, Y₁, hY₁, q, rfl⟩⟩, ?_⟩
      rw [HilbertMB.Kit.lift_mul, HilbertMB.Kit.lift_mul]
      rfl
    · refine ⟨t₁ * C.gate x m o.1, ⟨t₁, ht₁, Or.inr ⟨hx, rfl⟩⟩, ?_⟩
      rw [HilbertMB.Kit.lift_mul]
      rfl

variable {C F}

/-- A branch of a list of locations is a branch of an equal list, with the outcomes read along
it. -/
theorem mem_branchSet_opathCast {T₀ : Fin (n + 2) → M → Set (Matrix (B → F2) (B → F2) ℂ)}
    {l l' : List (Fin (n + 2))} (hl : l = l') {m : M} {o : C.OPath l}
    {T : Matrix (B → F2) (B → F2) ℂ} (h : T ∈ C.branchSet F T₀ l m o) :
    T ∈ C.branchSet F T₀ l' m (C.opathCast hl o) := by
  subst hl
  exact h

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip Compile

section EnvSplit

variable {B X Lb Rb : Type}

/-- **Operators on the blocks `B ⊕ X`**, products of operators on the blocks of `B` and of `X`
on the logical systems and on the syndromes, regrouped by blocks. -/
theorem kronecker_envSplit (A₁ : Matrix (B → Lb) (B → Lb) ℂ) (A₂ : Matrix (X → Lb) (X → Lb) ℂ)
    (N₁ : Matrix (B → Rb) (B → Rb) ℂ) (N₂ : Matrix (X → Rb) (X → Rb) ℂ) :
    (A₁ ⊗ₖ A₂).submatrix (Equiv.sumArrowEquivProdArrow B X Lb)
        (Equiv.sumArrowEquivProdArrow B X Lb) ⊗ₖ
      (N₁ ⊗ₖ N₂).submatrix (Equiv.sumArrowEquivProdArrow B X Rb)
        (Equiv.sumArrowEquivProdArrow B X Rb) =
    ((A₁ ⊗ₖ N₁) ⊗ₖ (A₂ ⊗ₖ N₂)).submatrix (envSplit B X Lb Rb) (envSplit B X Lb Rb) := by
  ext ⟨l, s⟩ ⟨l', s'⟩
  simp only [submatrix_apply, kroneckerMap_apply, envSplit, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply, sumArrow_fst, sumArrow_snd]
  ring

variable [Fintype X] [DecidableEq Lb] [DecidableEq Rb]

/-- Operators on the blocks of `B`, times the identity on the blocks of `X`, regrouped. -/
theorem kronecker_one_envSplit (A₁ : Matrix (B → Lb) (B → Lb) ℂ)
    (N₁ : Matrix (B → Rb) (B → Rb) ℂ) :
    (A₁ ⊗ₖ (1 : Matrix (X → Lb) (X → Lb) ℂ)).submatrix (Equiv.sumArrowEquivProdArrow B X Lb)
        (Equiv.sumArrowEquivProdArrow B X Lb) ⊗ₖ
      (N₁ ⊗ₖ (1 : Matrix (X → Rb) (X → Rb) ℂ)).submatrix (Equiv.sumArrowEquivProdArrow B X Rb)
        (Equiv.sumArrowEquivProdArrow B X Rb) =
    ((A₁ ⊗ₖ N₁) ⊗ₖ (1 : Matrix ((X → Lb) × (X → Rb)) ((X → Lb) × (X → Rb)) ℂ)).submatrix
      (envSplit B X Lb Rb) (envSplit B X Lb Rb) := by
  rw [kronecker_envSplit, one_kronecker_one]

/-- The identity on the logical systems of the blocks `B ⊕ X` times an operator on the
syndromes of the blocks of `B`, regrouped. -/
theorem one_kronecker_envSplit [Fintype B] (N₁ : Matrix (B → Rb) (B → Rb) ℂ) :
    (1 : Matrix (B ⊕ X → Lb) (B ⊕ X → Lb) ℂ) ⊗ₖ
      (N₁ ⊗ₖ (1 : Matrix (X → Rb) (X → Rb) ℂ)).submatrix (Equiv.sumArrowEquivProdArrow B X Rb)
        (Equiv.sumArrowEquivProdArrow B X Rb) =
    (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ N₁) ⊗ₖ
      (1 : Matrix ((X → Lb) × (X → Rb)) ((X → Lb) × (X → Rb)) ℂ)).submatrix
      (envSplit B X Lb Rb) (envSplit B X Lb Rb) := by
  have h1 : (1 : Matrix (B ⊕ X → Lb) (B ⊕ X → Lb) ℂ) =
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ (1 : Matrix (X → Lb) (X → Lb) ℂ)).submatrix
        (Equiv.sumArrowEquivProdArrow B X Lb) (Equiv.sumArrowEquivProdArrow B X Lb) := by
    rw [one_kronecker_one, submatrix_one_equiv]
  rw [h1, kronecker_one_envSplit]

/-- The identity on the logical systems of the blocks `B ⊕ X` times an operator on the
syndromes of a block of `B`, regrouped. -/
theorem one_kronecker_place1_inl [Fintype B] [DecidableEq B] [DecidableEq X]
    (b : B) (N : Matrix Rb Rb ℂ) :
    (1 : Matrix (B ⊕ X → Lb) (B ⊕ X → Lb) ℂ) ⊗ₖ BlockCode.place1 (Sum.inl b : B ⊕ X) N =
      (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 b N) ⊗ₖ
        (1 : Matrix ((X → Lb) × (X → Rb)) ((X → Lb) × (X → Rb)) ℂ)).submatrix
        (envSplit B X Lb Rb) (envSplit B X Lb Rb) := by
  rw [place1_inl]
  exact one_kronecker_envSplit _

/-- An operator on the logical systems and syndromes of the blocks of `B` times the identity on
the blocks of `X`, as an operator on the logical systems times one on the syndromes. -/
theorem kronecker_envSplit_one_kronecker [Fintype B] (A : Matrix (B → Rb) (B → Rb) ℂ) :
    (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A) ⊗ₖ
        (1 : Matrix ((X → Lb) × (X → Rb)) ((X → Lb) × (X → Rb)) ℂ)).submatrix
        (envSplit B X Lb Rb) (envSplit B X Lb Rb) =
      (1 : Matrix (B ⊕ X → Lb) (B ⊕ X → Lb) ℂ) ⊗ₖ
        (A ⊗ₖ (1 : Matrix (X → Rb) (X → Rb) ℂ)).submatrix (Equiv.sumArrowEquivProdArrow B X Rb)
          (Equiv.sumArrowEquivProdArrow B X Rb) :=
  (one_kronecker_envSplit A).symm

variable [Fintype B] [DecidableEq B] [DecidableEq X] [Fintype Lb] [Fintype Rb]

/-- **The filters of blocks of `B` among the blocks `B ⊕ X`** are the filters on the blocks of
`B`, times the identity on the blocks of `X`. -/
theorem gFilt_map_inl {Y : Type} [Fintype Y] [DecidableEq Y] (Q : BlockCode Y Lb Rb)
    (S : Finset B) (ρ : B ⊕ X → ℕ) :
    Q.gFilt (S.map Function.Embedding.inl) ρ =
      (Q.gFilt S (ρ ∘ Sum.inl) ⊗ₖ (1 : Matrix (X → Rb) (X → Rb) ℂ)).submatrix
        (Equiv.sumArrowEquivProdArrow B X Rb) (Equiv.sumArrowEquivProdArrow B X Rb) := by
  rw [BlockCode.gFilt, piKron_sum_elim]
  have h1 : (fun b : B => if (Sum.inl b : B ⊕ X) ∈ S.map Function.Embedding.inl then
      Q.filt (ρ (Sum.inl b)) else 1) = fun b => if b ∈ S then Q.filt ((ρ ∘ Sum.inl) b) else 1 := by
    funext b
    simp
  have h2 : (fun x : X => if (Sum.inr x : B ⊕ X) ∈ S.map Function.Embedding.inl then
      Q.filt (ρ (Sum.inr x)) else (1 : Matrix Rb Rb ℂ)) = fun _ => 1 := by
    funext x
    simp
  rw [h1, h2, piKron_one]
  rfl

end EnvSplit

/-- **The blocks leaving a location of the layout with environment blocks**, outside the
environment blocks, are the blocks of `B` leaving it. -/
theorem Layout.outBlk_addEnv_sdiff {n : ℕ} {B Lk : Type} [Fintype Lk] [DecidableEq B]
    (Λ : Layout n B Lk) (X : Type) [Fintype X] [DecidableEq X] (T : Finset (Fin (n + 2)))
    (j : Fin (n + 2)) :
    (Λ.addEnv X T).outBlk j \ univ.map Function.Embedding.inr =
      (Λ.outBlk j).map Function.Embedding.inl := by
  ext (b | x)
  · simp [Layout.mem_outBlk, Sum.exists]
  · simp

namespace SegLevel

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' M' : Type} [Fintype B'] [DecidableEq B']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → F2) M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  (X : Type) [Fintype X] [DecidableEq X] (φ : (X → Lb) → ℂ) (hφ : star φ ⬝ᵥ φ = 1)
  (T : Finset (Fin (n + 2)))

/-- **The decoded operator of an operator placed on the physical systems of the blocks of `B`**
is its decoded operator in the level, times the identity on the decoded environment blocks. -/
theorem regDec_addEnv_lift (T₁ : Matrix (B' → F2) (B' → F2) ℂ) :
    (H.addEnv X φ hφ T).regDec (Kit.lift Function.Embedding.inl T₁) =
      (H.regDec T₁ ⊗ₖ (1 : Matrix ((X → Lb) × (X → Rb)) ((X → Lb) × (X → Rb)) ℂ)).submatrix
        (envSplit B X Lb Rb) (envSplit B X Lb Rb) := by
  have hu : gd H.code (Equiv.refl (X × W)) * (gd H.code (Equiv.refl (X × W)))ᴴ = 1 := by
    rw [gd, conjTranspose_submatrix, submatrix_mul_equiv, BlockCode.gDec_unitary,
      submatrix_id_id]
  change gd H.code (H.envEb X) * Kit.lift Function.Embedding.inl T₁ *
    (gd H.code (H.envEb X))ᴴ = _
  rw [Kit.lift_inl_eq_kronecker (Z := X × W), H.gd_envEb, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, hu]
  rfl

variable {H X φ hφ T}

/-- **The gadgets of the level with environment blocks are fault tolerant on their Pauli
branches** (Definitions 10.5, 10.10–10.18 for the Pauli branches, Definition 14.1 with the idle
blocks `X` as environment blocks), if those of the level are. -/
theorem isFTPauli_addEnv {t : ℕ} (h : H.IsFTPauli t ∅) :
    (H.addEnv X φ hφ T).IsFTPauli t (univ.map Function.Embedding.inr) := by
  have hcode : (H.addEnv X φ hφ T).code = H.code := rfl
  refine ⟨fun F' k hk m o T₂ hT => ?_, fun F' j m ρ hs o T₂ hT => ?_⟩
  · rcases k with k | p
    swap
    · exact absurd (by simp) hk
    simp only [pauliBr, H.envSys_addEnv, envBlk_sdiff] at hT
    obtain ⟨T₁, hT₁, rfl⟩ := C'.exists_lift_of_mem_branchSet_addEnv F' blk' _ m o hT
    have hT₁' : T₁ ∈ H.pauliBr ∅ F' (ecList H.e k) m
        (C'.opathCast (H.ecList_envE k) (C'.opathOfEnv _ o)) := by
      simp only [pauliBr, envSys_empty, sdiff_empty]
      exact CMCircuit.mem_branchSet_opathCast _ hT₁
    obtain ⟨h1, h2⟩ := h.ec F' k (notMem_empty _) m _ T₁ hT₁'
    have hN : nFaults F' (ecList (H.addEnv X φ hφ T).e (Sum.inl k)) =
        nFaults F' (ecList H.e k) :=
      congrArg _ (H.ecList_envE k)
    rw [hN, hcode, regDec_addEnv_lift, Layout.addEnv_lblk_inl]
    refine ⟨fun hs => ?_, fun r₀ hr₀ => ?_⟩
    · rw [one_kronecker_place1_inl, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul,
        h1 hs]
    · obtain ⟨A, hA⟩ := h2 r₀ hr₀
      refine ⟨(A ⊗ₖ 1).submatrix (Equiv.sumArrowEquivProdArrow B X Rb)
        (Equiv.sumArrowEquivProdArrow B X Rb), ?_⟩
      rw [one_kronecker_place1_inl, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one,
        hA, kronecker_envSplit_one_kronecker]
  · simp only [pauliBr, H.envSys_addEnv, envBlk_sdiff] at hT
    obtain ⟨T₁, hT₁, rfl⟩ := C'.exists_lift_of_mem_branchSet_addEnv F' blk' _ m o hT
    have hT₁' : T₁ ∈ H.pauliBr ∅ F' (gadList H.e j) m
        (C'.opathCast (H.gadList_envE j) (C'.opathOfEnv _ o)) := by
      simp only [pauliBr, envSys_empty, sdiff_empty]
      exact CMCircuit.mem_branchSet_opathCast _ hT₁
    have hN : nFaults F' (gadList (H.addEnv X φ hφ T).e j) = nFaults F' (gadList H.e j) :=
      congrArg _ (H.gadList_envE j)
    have hblk : (Λ.addEnv X T).blk j \ univ.map Function.Embedding.inr =
        (Λ.blk j).map Function.Embedding.inl :=
      envBlk_sdiff
    rw [hN, hblk, sum_map] at hs
    obtain ⟨⟨A, hA⟩, hO⟩ := h.gad F' j m (ρ ∘ Sum.inl) (by simpa using hs) _ T₁ hT₁'
    simp only [sdiff_empty] at hA hO
    rw [hN, hblk, Layout.outBlk_addEnv_sdiff, sum_map, hcode, gFilt_map_inl, gFilt_map_inl,
      regDec_addEnv_lift, one_kronecker_envSplit, one_kronecker_envSplit]
    refine ⟨⟨(A ⊗ₖ 1).submatrix (Equiv.sumArrowEquivProdArrow B X Rb)
      (Equiv.sumArrowEquivProdArrow B X Rb), ?_⟩, ?_⟩
    · rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one, hA, ← kronecker_one_envSplit,
        ← Kit.lift_inl_eq_kronecker]
      rfl
    · rw [submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_one]
      exact congrArg (fun M => (M ⊗ₖ 1).submatrix (envSplit B X Lb Rb) (envSplit B X Lb Rb)) hO

/-- **The hypothesis of Theorem 14.6 with environment blocks, from the Pauli branches of the
level** (Corollary 10.2, Theorem 10.3, Definitions 10.5, 10.10–10.18, 14.1): if the ideal
instruments of the compiled circuit act on the blocks of their locations and the gadgets of the
level are fault tolerant on their Pauli branches, the gadgets of the level with the idle
environment blocks `X` are fault tolerant inside every realization of the noise of
Definition 14.1 that reaches the environment blocks through their environments only. -/
theorem isFTE_addEnv_of_isFTPauli {t : ℕ} (hgate : C'.GateLocal blk') (h : H.IsFTPauli t ∅) :
    (H.addEnv X φ hφ T).IsFTE t (univ.map Function.Embedding.inr) :=
  isFTE_of_isFTPauli (by rw [H.envSys_addEnv]; exact gateLocal_addEnv_sdiff hgate _)
    (isFTPauli_addEnv h)

end SegLevel

end HilbertMB

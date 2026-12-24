/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.DistillationSteps
import FTQCLean.FT.GeneralCode.DistTree

/-!
# Protocol 13.4 for the Steane code: concrete steps 3 and 6–7, and the iteration (step 8)

`FTQCLean.FT.GeneralCode.DistillationGadget` proves Protocol 13.4 (Gottesman, p. 239) for the
Steane code with concrete steps 2 and 4–5 and abstract steps 3 and 6–7. This file makes steps 3
and 6–7 concrete circuits of fault-tolerant Steane gadgets, proves the protocol with per-block
fault budgets, and formalizes step 8 (iterating the gadget).

## The encoding network of the 15-qubit code

The logical `|+̄⟩` of the `[[15, 1, 3]]` code `QRM15` is the uniform superposition of the
punctured Reed–Muller code `R*(1, 4) = C_X ∪ (1 + C_X)`, whose words are
`x ↦ c + a · x` (`c ∈ 𝔽₂`, `a ∈ 𝔽₂⁴`, `x ∈ 𝔽₂⁴ \ 0`). We use the information set
`P = {e₀, e₁, e₂, e₃, 1111}` (`infoSet`):
* `encW u` is the unique word of `R*(1, 4)` with the values `u` on `P` (`encW_pt`, `encW_pAll`);
* `qA u = u + encW u + π_P u` is a linear involution (`qA_qA`) mapping the vectors supported on
  `P` onto `R*(1, 4)`, and `R*(1, 4)` onto the vectors supported on `P`
  (`qA_eq_zero_off_iff`);
* `qC` adds the bits on `e₀, …, e₃` to the bit on `1111`; after `qA` that bit is the logical bit
  `c` of the word (`qC_qA_pAll`).

`Amat`, `Cmat` are their matrices; `permMat Amat` is a CNOT network on the 15 blocks.

## Results

* `qA_qA`, `qA_eq_zero_off_iff`, `qC_qA_pAll`: the networks (`Amat`, `Dmat = Cmat Amat`).
* `uPrep_mulVec`: **the logical circuit of step 3** — `|0⟩^{⊗ 15}`, Hadamards on `P`, then the
  network `Amat` — prepares exactly `plusL`, the `|+̄⟩` of `QRM15` (no normalization factor).
* `mDec_eq_decL`: **the logical circuit of steps 6–7** — the network `Cmat Amat`, Hadamards on
  `e₀, …, e₃`, and the post-selected outcome `0` of the `Z̄` measurement of the 14 blocks other
  than `1111` — is exactly `decL`, the projection onto the code space followed by decoding.
* `ZeroBranch.isFTPrep`: Lemma 13.5 for `|0̄⟩` (cat-state measurements of `Z^{⊗7}` with Knill
  EC, post-selected on the majority outcome `0`).
* `NetBranch.isFTBlockPrep`: **step 3 as a concrete fault-tolerant circuit** — 15 Lemma 13.5
  preparations of `|0̄⟩` and one faulty transversal network (Hadamards and CNOTs, arbitrary
  faults on `s` positions, `prepNet_isFTBlockGate`) satisfy `IsFTBlockPrep plusL` with weight
  `∑ faults` on every block.
* `DecBranch.isBlockToOneLocal`: **steps 6–7 as a concrete fault-tolerant circuit** — Knill EC on
  each of the 15 blocks, the faulty transversal decoding network, and Lemma 13.5 measurements of
  `Z̄` on 14 blocks with outcome `0` — satisfy `IsBlockToOneLocal … decL`.
* `RoundBranch.isFTPrep` (and `RoundBranch.isFTPrep_of_total`, `RoundBranch.isFTPrep_of_enc`):
  **Protocol 13.4, steps 2–7, all concrete**, for an arbitrary step-1
  state whose ideal decoding has at most two bad magic states. The budgets are per block: on each
  block `j`, the faults of step 3, of the EC of step 2, of slot `j` and of the decoder's EC on block
  `j` are at most one; the decoder's own faults (all ECs, network, measurements) are at most one.
  This includes the book's "one fault anywhere in steps 2 or later" and allows, e.g., one fault in
  every slot.
* `RoundBranch.isFTPrep_iterate`: **step 8, one iteration**: if every input block except at most
  two is the output of a fault-tolerant preparation of `|T̄⟩` (for instance a previous round),
  another round is a fault-tolerant preparation of `|T̄⟩`.
* `SteaneTree`, `DistTree.Good`, `DistTree.isFTPrep`: **step 8, any number of rounds**: a tree of
  rounds (`DistTree`) over noisy step-1 states is a fault-tolerant preparation of `|T̄⟩` whenever
  each round is within its budget and has at most two children that are not good.
* `steane_protocol134_hypotheses`: all hypotheses are satisfiable (fault-free branches).

## Restrictions

* The CNOT networks are modelled by their linear maps on each position (one transversal location
  per qubit position, see `FTQCLean.FT.GeneralCode.DistillationSteps`).
* The measured blocks are post-selected on the outcome `0` of `Z̄` (the book's "throw the whole
  block out"); the variant keeping the `Z`-syndromes with a Pauli correction is not formalized.
* Code: the Steane code, `t = 1` (the slots of steps 4–5 use its transversal `S`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Protocol 13.4 (p. 239), Lemma 13.5, Section 13.5.1, Section 11.3.
-/

open Finset Matrix

namespace DistillSteps

open QCode DistillGadget DistillationHilbert MagicTwirl GateTeleportation

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-! ### The information set of `R*(1, 4)` -/

/-- The point `eᵢ` of `𝔽₂⁴ \ 0`. -/
def pt (i : Fin 4) : Q15 := ⟨Pi.single i 1, fun h => by simpa using congrFun h i⟩

/-- The point `1111` of `𝔽₂⁴ \ 0`. -/
def pAll : Q15 := ⟨fun _ => 1, fun h => by simpa using congrFun h 0⟩

theorem pt_apply (i k : Fin 4) : (pt i).val k = if k = i then 1 else 0 := by
  simp [pt, Pi.single_apply]

@[simp] theorem pAll_apply (k : Fin 4) : pAll.val k = 1 := rfl

theorem pt_injective : Function.Injective pt := by decide

theorem pt_ne_pAll (i : Fin 4) : pt i ≠ pAll := by
  revert i
  decide

/-- The blocks `e₀, …, e₃`. -/
def hSet : Finset Q15 := univ.image pt

/-- **The information set** `P = {e₀, e₁, e₂, e₃, 1111}`. -/
def infoSet : Finset Q15 := insert pAll hSet

theorem pt_mem_hSet (i : Fin 4) : pt i ∈ hSet := Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem pAll_notMem_hSet : pAll ∉ hSet := by
  simp only [hSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun i => pt_ne_pAll i

theorem pt_mem_infoSet (i : Fin 4) : pt i ∈ infoSet := Finset.mem_insert_of_mem (pt_mem_hSet i)

theorem pAll_mem_infoSet : pAll ∈ infoSet := Finset.mem_insert_self _ _

theorem mem_infoSet_iff {x : Q15} : x ∈ infoSet ↔ x = pAll ∨ ∃ i, x = pt i := by
  simp only [infoSet, hSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact or_congr Iff.rfl ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩

theorem card_hSet : hSet.card = 4 := by
  rw [hSet, Finset.card_image_of_injective _ pt_injective, Finset.card_univ, Fintype.card_fin]

theorem card_infoSet : infoSet.card = 5 := by
  rw [infoSet, Finset.card_insert_of_notMem pAll_notMem_hSet, card_hSet]

theorem mem_infoSet_of_ne {x : Q15} (hx : x ∈ infoSet) (hne : x ≠ pAll) : x ∈ hSet := by
  rcases Finset.mem_insert.1 hx with h | h
  · exact absurd h hne
  · exact h

/-! ### The systematic encoder of `R*(1, 4)` and the networks -/

theorem f2_two : (2 : F2) = 0 := by decide
theorem f2_three : (3 : F2) = 1 := by decide
theorem f2_five : (5 : F2) = 1 := by decide
theorem f2_six : (6 : F2) = 0 := by decide

/-- Normalize a ring identity over `𝔽₂`. -/
macro "f2_ring" : tactic =>
  `(tactic| (ring_nf <;> simp only [f2_two, f2_three, f2_five, f2_six, mul_zero, mul_one,
    zero_add, add_zero, zero_mul]))

/-- `𝔽₂` has characteristic two. -/
theorem f2_add_eq_zero_iff {a b : F2} : a + b = 0 ↔ a = b := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    decide

/-- The logical bit `c` read from the information set. -/
def cVal (u : Q15 → F2) : F2 := u pAll + ∑ i, u (pt i)

/-- The coefficients `aᵢ` read from the information set. -/
def aVal (u : Q15 → F2) (i : Fin 4) : F2 := u (pt i) + cVal u

/-- **The word of `R*(1, 4)` with the values `u` on the information set**:
`x ↦ c + ∑ᵢ xᵢ aᵢ`. -/
def encW (u : Q15 → F2) : Q15 → F2 := fun x => cVal u + ∑ i, x.val i * aVal u i

/-- The words `x ↦ c + a · x` of `R*(1, 4)`. -/
def rmWord (c : F2) (a : Fin 4 → F2) : Q15 → F2 := fun x => c + ∑ i, x.val i * a i

/-- Restriction to the information set. -/
def proj (u : Q15 → F2) : Q15 → F2 := fun x => if x ∈ infoSet then u x else 0

theorem sum_pt_mul (i : Fin 4) (f : Fin 4 → F2) : ∑ k, (pt i).val k * f k = f i := by
  simp only [pt_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

theorem sum_pAll_mul (f : Fin 4 → F2) : ∑ k, pAll.val k * f k = ∑ k, f k := by
  simp [pAll]

theorem encW_pt (u : Q15 → F2) (i : Fin 4) : encW u (pt i) = u (pt i) := by
  rw [encW, sum_pt_mul, aVal]
  f2_ring

theorem encW_pAll (u : Q15 → F2) : encW u pAll = u pAll := by
  rw [encW, sum_pAll_mul]
  simp only [aVal, cVal, Fin.sum_univ_four]
  f2_ring

theorem encW_eq_of_mem (u : Q15 → F2) {x : Q15} (hx : x ∈ infoSet) : encW u x = u x := by
  rcases mem_infoSet_iff.1 hx with rfl | ⟨i, rfl⟩
  · exact encW_pAll u
  · exact encW_pt u i

theorem rmWord_pt (c : F2) (a : Fin 4 → F2) (i : Fin 4) : rmWord c a (pt i) = c + a i := by
  rw [rmWord, sum_pt_mul]

theorem cVal_rmWord (c : F2) (a : Fin 4 → F2) : cVal (rmWord c a) = c := by
  simp only [cVal, rmWord_pt]
  simp only [rmWord, pAll_apply, one_mul, Fin.sum_univ_four]
  f2_ring

theorem encW_rmWord (c : F2) (a : Fin 4 → F2) : encW (rmWord c a) = rmWord c a := by
  have ha : ∀ i, aVal (rmWord c a) i = a i := fun i => by
    rw [aVal, rmWord_pt, cVal_rmWord]
    f2_ring
  funext x
  simp only [encW, ha, cVal_rmWord, rmWord]

theorem encW_eq_rmWord (u : Q15 → F2) : encW u = rmWord (cVal u) (aVal u) := rfl

theorem cVal_add (u v : Q15 → F2) : cVal (u + v) = cVal u + cVal v := by
  simp only [cVal, Pi.add_apply, Finset.sum_add_distrib]
  ring

theorem aVal_add (u v : Q15 → F2) (i : Fin 4) : aVal (u + v) i = aVal u i + aVal v i := by
  simp only [aVal, cVal_add, Pi.add_apply]
  ring

theorem encW_add (u v : Q15 → F2) : encW (u + v) = encW u + encW v := by
  funext x
  simp only [encW, cVal_add, aVal_add, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  ring

theorem cVal_smul (c : F2) (u : Q15 → F2) : cVal (c • u) = c * cVal u := by
  simp only [cVal, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem aVal_smul (c : F2) (u : Q15 → F2) (i : Fin 4) : aVal (c • u) i = c * aVal u i := by
  simp only [aVal, cVal_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem encW_smul (c : F2) (u : Q15 → F2) : encW (c • u) = c • encW u := by
  funext x
  simp only [encW, cVal_smul, aVal_smul, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem proj_add (u v : Q15 → F2) : proj (u + v) = proj u + proj v := by
  funext x
  simp only [proj, Pi.add_apply]
  split_ifs <;> simp

theorem proj_smul (c : F2) (u : Q15 → F2) : proj (c • u) = c • proj u := by
  funext x
  simp only [proj, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The prep network `qA u = u + encW u + π_P u` as a linear map. -/
def qA : (Q15 → F2) →ₗ[F2] (Q15 → F2) where
  toFun u := u + encW u + proj u
  map_add' u v := by
    rw [encW_add, proj_add]
    abel
  map_smul' c u := by
    rw [encW_smul, proj_smul, RingHom.id_apply, smul_add, smul_add]

theorem qA_apply (u : Q15 → F2) (x : Q15) : qA u x = u x + encW u x + proj u x := rfl

/-- `encW` only reads the information set. -/
theorem encW_proj (u : Q15 → F2) : encW (proj u) = encW u := by
  have hc : cVal (proj u) = cVal u := by
    simp only [cVal, proj, pAll_mem_infoSet, pt_mem_infoSet, ↓reduceIte]
  have ha : aVal (proj u) = aVal u := by
    funext i
    simp only [aVal, hc, proj, pt_mem_infoSet, ↓reduceIte]
  rw [encW_eq_rmWord, encW_eq_rmWord, hc, ha]

theorem proj_encW (u : Q15 → F2) : proj (encW u) = proj u := by
  funext x
  simp only [proj]
  split_ifs with hx
  · exact encW_eq_of_mem u hx
  · rfl

theorem qA_eq_on (u : Q15 → F2) {x : Q15} (hx : x ∈ infoSet) : qA u x = u x := by
  rw [qA_apply, encW_eq_of_mem u hx, proj, ite_eq_left hx]
  f2_ring

theorem qA_eq_off (u : Q15 → F2) {x : Q15} (hx : x ∉ infoSet) : qA u x = u x + encW u x := by
  rw [qA_apply, proj, ite_eq_right hx, add_zero]

/-- **The prep network is an involution.** -/
theorem qA_qA (u : Q15 → F2) : qA (qA u) = u := by
  have hp : proj (qA u) = proj u := by
    funext x
    simp only [proj]
    split_ifs with hx
    · exact qA_eq_on u hx
    · rfl
  have he : encW (qA u) = encW u := by rw [← encW_proj, hp, encW_proj]
  funext x
  rw [qA_apply, he, hp, qA_apply]
  f2_ring

/-- **`R*(1, 4)` is the image of the information set**: `qA v` vanishes off `P` exactly when `v`
is a word `x ↦ c + a · x`. -/
theorem qA_eq_zero_off_iff (v : Q15 → F2) :
    (∀ x, x ∉ infoSet → qA v x = 0) ↔ ∃ c a, v = rmWord c a := by
  constructor
  · intro h
    refine ⟨cVal v, aVal v, ?_⟩
    rw [← encW_eq_rmWord]
    funext x
    by_cases hx : x ∈ infoSet
    · exact (encW_eq_of_mem v hx).symm
    · have := h x hx
      rwa [qA_eq_off v hx, f2_add_eq_zero_iff] at this
  · rintro ⟨c, a, rfl⟩ x hx
    rw [qA_eq_off _ hx, encW_rmWord, f2_add_eq_zero_iff]

/-- The decoding network `qC`: add the bits on `e₀, …, e₃` to the bit on `1111`. -/
def qC : (Q15 → F2) →ₗ[F2] (Q15 → F2) where
  toFun u := u + Pi.single pAll (∑ i, u (pt i))
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
    split_ifs <;> ring
  map_smul' c u := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, RingHom.id_apply]
    split_ifs
    · rw [mul_add, Finset.mul_sum]
    · ring

theorem qC_apply (u : Q15 → F2) (x : Q15) :
    qC u x = u x + if x = pAll then ∑ i, u (pt i) else 0 := by
  simp [qC, Pi.single_apply]

theorem qC_qC (u : Q15 → F2) : qC (qC u) = u := by
  funext x
  have hpt : ∀ i, qC u (pt i) = u (pt i) := fun i => by
    rw [qC_apply, ite_eq_right (pt_ne_pAll i), add_zero]
  rw [qC_apply, qC_apply]
  simp only [hpt]
  split_ifs
  · f2_ring
  · simp only [add_zero]

theorem qC_qA_pAll (v : Q15 → F2) : qC (qA v) pAll = cVal v := by
  rw [qC_apply, ite_eq_left rfl, qA_eq_on v pAll_mem_infoSet]
  simp only [qA_eq_on v (pt_mem_infoSet _), cVal]

theorem qC_eq_off (u : Q15 → F2) {x : Q15} (hx : x ≠ pAll) : qC u x = u x := by
  rw [qC_apply, ite_eq_right hx, add_zero]

/-- The matrix of the prep network. -/
noncomputable def Amat : Matrix Q15 Q15 F2 := LinearMap.toMatrix' qA

/-- The matrix of `qC`. -/
noncomputable def Cmat : Matrix Q15 Q15 F2 := LinearMap.toMatrix' qC

theorem blkLin_F2 (M : Matrix Q15 Q15 F2) (u : Q15 → F2) : blkLin M u = M *ᵥ u := by
  funext a
  simp [blkLin, Matrix.mulVec, dotProduct]

theorem blkLin_Amat (u : Q15 → F2) : blkLin Amat u = qA u := by
  rw [blkLin_F2, Amat, LinearMap.toMatrix'_mulVec]

theorem blkLin_Cmat (u : Q15 → F2) : blkLin Cmat u = qC u := by
  rw [blkLin_F2, Cmat, LinearMap.toMatrix'_mulVec]

theorem Amat_mul_self : Amat * Amat = 1 := by
  rw [Amat, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  congr 1
  exact LinearMap.ext fun u => qA_qA u

theorem Cmat_mul_self : Cmat * Cmat = 1 := by
  rw [Cmat, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  congr 1
  exact LinearMap.ext fun u => qC_qC u

/-- The matrix of the decoding network `qC ∘ qA`. -/
noncomputable def Dmat : Matrix Q15 Q15 F2 := Cmat * Amat

/-- Its inverse. -/
noncomputable def Dinv : Matrix Q15 Q15 F2 := Amat * Cmat

theorem Dinv_mul_Dmat : Dinv * Dmat = 1 := by
  rw [Dinv, Dmat, Matrix.mul_assoc, ← Matrix.mul_assoc Cmat, Cmat_mul_self, Matrix.one_mul,
    Amat_mul_self]

theorem Dmat_mul_Dinv : Dmat * Dinv = 1 := by
  rw [Dinv, Dmat, Matrix.mul_assoc, ← Matrix.mul_assoc Amat, Amat_mul_self, Matrix.one_mul,
    Cmat_mul_self]

/-- Block-linear maps commute with the logical bit `L1 ≃ 𝔽₂`. -/
theorem eQ_blkLin (M : Matrix Q15 Q15 F2) (z : Q15 → L1) : eQ (blkLin M z) = M *ᵥ eQ z := by
  funext a
  rw [eQ_apply, blkLin_apply_apply, ← blkLin_F2]
  rfl

/-! ### The words of `R*(1, 4)` and the cosets of `C_X` -/

theorem mem_C_X_iff (x : Q15 → F2) : x ∈ QRM15.C_X ↔ ∃ a, x = rmWord 0 a := by
  rw [QRM15.C_X_eq_dual_binaryHammingCode, binaryHammingCode, LinearCode.dual_ofCheck,
    LinearCode.mem_ofGenerator]
  refine exists_congr fun a => ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    funext p
    simp [rmWord, vecMul, dotProduct, binaryHammingMatrix, mul_comm]
  · subst h
    funext p
    simp [rmWord, vecMul, dotProduct, binaryHammingMatrix, mul_comm]

theorem rmWord_add_one (c : F2) (a : Fin 4 → F2) : rmWord c a + 1 = rmWord (c + 1) a := by
  funext x
  simp only [rmWord, Pi.add_apply, Pi.one_apply]
  ring

theorem rmWord_inj_c {c c' : F2} {a a' : Fin 4 → F2} (h : rmWord c a = rmWord c' a') :
    c = c' := by
  have := congrArg cVal h
  rwa [cVal_rmWord, cVal_rmWord] at this

/-- **The coset `b 1 + C_X` in terms of the words**: `v + b 1 ∈ C_X` exactly when `v` is a word
of `R*(1, 4)` with logical bit `b`. -/
theorem add_smul_one_mem_C_X_iff (v : Q15 → F2) (b : F2) :
    v + b • 1 ∈ QRM15.C_X ↔ ∃ a, v = rmWord b a := by
  rw [mem_C_X_iff]
  refine exists_congr fun a => ⟨fun h => ?_, fun h => ?_⟩
  · funext x
    have := congrFun h x
    simp only [rmWord, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      zero_add] at this ⊢
    rw [← this]
    f2_ring
  · subst h
    funext x
    simp only [rmWord, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      zero_add]
    f2_ring

/-- In `𝔽₂`, subtraction is addition. -/
theorem f2_sub_eq_add (v w : Q15 → F2) : v - w = v + w := by
  funext x
  simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

/-! ### The logical circuits of steps 3 and 6–7 -/

/-- The logical Hadamard of one block. -/
noncomputable abbrev hL : Matrix L1 L1 ℂ := Clifford.hadamard (0 : Fin 1)

/-- `1/√2`. -/
noncomputable abbrev sq2inv : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem hL_apply (x y : L1) : hL x y = sq2inv * (-1 : ℂ) ^ ((x 0).val * (y 0).val) := by
  simp [hL, Clifford.hadamard, Qubit.onSite, Matrix.piKron_apply, Qubit.hadamard]

theorem hL_zero_left (y : L1) : hL 0 y = sq2inv := by
  rw [hL_apply]
  simp

theorem hL_zero_right (y : L1) : hL y 0 = sq2inv := by
  rw [hL_apply]
  simp

theorem sq2inv_sq : sq2inv ^ 2 = 2⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem sq2inv_pow_four : sq2inv ^ 4 = 4⁻¹ := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq2inv_sq]
  norm_num

theorem sq2inv_pow_five : sq2inv ^ 5 = sq2inv * 4⁻¹ := by
  rw [pow_succ, sq2inv_pow_four, mul_comm]

/-- Logical Hadamards on the blocks of `S`. -/
noncomputable def hadOnL (S : Finset Q15) : Matrix (Q15 → L1) (Q15 → L1) ℂ :=
  Matrix.piKron fun a => if a ∈ S then hL else 1

theorem l1_ext {x y : L1} : x = y ↔ x 0 = y 0 :=
  ⟨fun h => h ▸ rfl, fun h => funext fun i => by fin_cases i; exact h⟩

theorem prod_ite_mem (S : Finset Q15) (c : ℂ) (P : Q15 → Prop) [DecidablePred P] :
    ∏ a, (if a ∈ S then c else if P a then 1 else 0) =
      c ^ S.card * if ∀ a, a ∉ S → P a then 1 else 0 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  congr 1
  by_cases hP : ∀ a, a ∉ S → P a
  · rw [ite_eq_left hP, ite_eq_left fun a ha => hP a (by simpa using ha)]
  · rw [ite_eq_right hP, ite_eq_right fun h => hP fun a ha => h a (by simpa using ha)]

theorem hadOnL_apply_zero_right (S : Finset Q15) (τ : Q15 → L1) :
    hadOnL S τ 0 = sq2inv ^ S.card * if ∀ a, a ∉ S → τ a = 0 then 1 else 0 := by
  rw [← prod_ite_mem S sq2inv (fun a => τ a = 0), hadOnL, Matrix.piKron_apply]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte, Pi.zero_apply, hL_zero_right]
  · simp only [ha, ↓reduceIte, Pi.zero_apply, Matrix.one_apply]

theorem hadOnL_apply_of_left (S : Finset Q15) {τ : Q15 → L1} (hτ : ∀ a ∈ S, τ a = 0)
    (ρ : Q15 → L1) :
    hadOnL S τ ρ = sq2inv ^ S.card * if ∀ a, a ∉ S → τ a = ρ a then 1 else 0 := by
  rw [← prod_ite_mem S sq2inv (fun a => τ a = ρ a), hadOnL, Matrix.piKron_apply]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte, hτ a ha, hL_zero_left]
  · simp only [ha, ↓reduceIte, Matrix.one_apply]

theorem blkLin_Amat_eQ (σ : Q15 → L1) : eQ (blkLin Amat σ) = qA (eQ σ) := by
  rw [eQ_blkLin, ← blkLin_F2, blkLin_Amat]

theorem blkLin_Dmat_eQ (σ : Q15 → L1) : eQ (blkLin Dmat σ) = qC (qA (eQ σ)) := by
  rw [eQ_blkLin, Dmat, ← Matrix.mulVec_mulVec, ← blkLin_F2, ← blkLin_F2, blkLin_Amat,
    blkLin_Cmat]

theorem logicalKet_apply (b : F2) (v : Q15 → F2) :
    QRM15.logicalKet b v = 4⁻¹ * if ∃ a, v = rmWord b a then 1 else 0 := by
  have key : v - b • 1 ∈ QRM15.C_X ↔ ∃ a, v = rmWord b a := by
    rw [f2_sub_eq_add, add_smul_one_mem_C_X_iff]
  rw [QRM15.logicalKet, Pi.smul_apply, smul_eq_mul, CSSCode.cosetState]
  by_cases h : ∃ a, v = rmWord b a
  · rw [ite_eq_left (key.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (key.1 h')), ite_eq_right h]

/-- **The logical circuit of step 3**: `|0⟩` on every block, Hadamards on the information set
`P`, then the CNOT network `Amat`, prepare exactly `|+̄⟩` of the 15-qubit code. -/
theorem uPrep_mulVec :
    (permMat Amat L1 * hadOnL infoSet) *ᵥ blockVec (fun _ => (Pi.single 0 1 : L1 → ℂ)) =
      plusL := by
  classical
  funext σ
  set v := eQ σ with hv
  have hcond : (∀ a, a ∉ infoSet → blkLin Amat σ a = 0) ↔ ∃ c a, v = rmWord c a := by
    rw [← qA_eq_zero_off_iff]
    refine forall_congr' fun a => imp_congr_right fun _ => ?_
    rw [l1_ext]
    change eQ (blkLin Amat σ) a = 0 ↔ _
    rw [blkLin_Amat_eQ]
  have hblk : blockVec (fun _ : Q15 => (Pi.single 0 1 : L1 → ℂ)) = Pi.single 0 1 :=
    blockVec_single (fun _ => 0)
  rw [← Matrix.mulVec_mulVec, permMat_mulVec_apply Amat_mul_self Amat_mul_self, hblk]
  have hcol : (hadOnL infoSet *ᵥ Pi.single 0 1) (blkLin Amat σ) =
      hadOnL infoSet (blkLin Amat σ) 0 := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, hadOnL_apply_zero_right, card_infoSet, sq2inv_pow_five, plusL, Function.comp_apply,
    QRM15.encoder_mulVec, ← hv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, logicalKet_apply, ketPlus]
  have hc : ∀ c : F2, c = 0 ∨ c = 1 := F2.eq_zero_or_eq_one
  by_cases h0 : ∃ a, v = rmWord 0 a
  · have h1 : ¬ ∃ a, v = rmWord 1 a := fun ⟨a', ha'⟩ => by
      obtain ⟨a, ha⟩ := h0
      exact absurd (rmWord_inj_c (ha.symm.trans ha')) (by decide)
    rw [ite_eq_left (hcond.2 (h0.elim fun a ha => ⟨0, a, ha⟩)), ite_eq_left h0, ite_eq_right h1]
    ring
  · by_cases h1 : ∃ a, v = rmWord 1 a
    · rw [ite_eq_left (hcond.2 (h1.elim fun a ha => ⟨1, a, ha⟩)), ite_eq_right h0,
        ite_eq_left h1]
      ring
    · have hn : ¬ ∀ a, a ∉ infoSet → blkLin Amat σ a = 0 := fun h => by
        obtain ⟨c, a, ha⟩ := hcond.1 h
        rcases hc c with rfl | rfl
        · exact h0 ⟨a, ha⟩
        · exact h1 ⟨a, ha⟩
      rw [ite_eq_right hn, ite_eq_right h0, ite_eq_right h1]
      ring

/-- The decoder of the 15-qubit code ignores the projection onto the code space. -/
theorem decoder_mul_projector : QRM15.decoder * QRM15.toStabCode.projector = QRM15.decoder := by
  have h : QRM15.toStabCode.projector * QRM15.encoder = QRM15.encoder := by
    ext y a
    have := congrFun (Submodule.projMatrix_mulVec_of_mem _ (QRM15.logicalKet_mem_codeSpace a)) y
    rw [StabCode.projector_eq_projMatrix]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, QRM15.encoder] using this
  calc QRM15.decoder * QRM15.toStabCode.projector
      = (QRM15.toStabCode.projectorᴴ * QRM15.encoder)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, QRM15.decoder]
    _ = QRM15.decoder := by
        rw [StabCode.projector_eq_projMatrix, Submodule.conjTranspose_projMatrix,
          ← StabCode.projector_eq_projMatrix, h, QRM15.decoder]

theorem decL_apply (x : L1) (σ : Q15 → L1) :
    decL x σ = 4⁻¹ * if ∃ a, eQ σ = rmWord (x 0) a then 1 else 0 := by
  rw [decL, Matrix.submatrix_apply, decoder_mul_projector, QRM15.decoder,
    Matrix.conjTranspose_apply]
  change star (QRM15.logicalKet (x 0) (eQ σ)) = _
  rw [logicalKet_apply]
  split_ifs <;> simp

theorem contractExcept_zero_apply (x : L1) (τ : Q15 → L1) :
    contractExcept pAll (fun _ => (Pi.single 0 1 : L1 → ℂ)) x τ =
      if τ = Function.update (0 : Q15 → L1) pAll x then 1 else 0 := by
  rw [contractExcept_apply]
  have h : ∀ a, (if a = pAll then (if τ a = x then (1 : ℂ) else 0) else
      (Pi.single 0 1 : L1 → ℂ) (τ a)) =
      if τ a = Function.update (0 : Q15 → L1) pAll x a then 1 else 0 := by
    intro a
    by_cases ha : a = pAll
    · subst ha
      simp
    · simp [ha, Pi.single_apply]
  rw [Finset.prod_congr rfl fun a _ => h a, Finset.prod_boole]
  by_cases hτ : τ = Function.update (0 : Q15 → L1) pAll x
  · rw [ite_eq_left hτ, ite_eq_left fun a _ => congrFun hτ a]
  · rw [ite_eq_right hτ, ite_eq_right fun h' => hτ (funext fun a => h' a (Finset.mem_univ a))]

/-- **The logical circuit of steps 6–7**: the CNOT network `Dmat = Cmat Amat`, Hadamards on
`e₀, …, e₃`, and the outcome `0` of `Z` on the 14 blocks other than `1111` implement exactly
the projection onto the code space of the 15-qubit code followed by its decoding (`decL`). -/
theorem mDec_eq_decL :
    contractExcept pAll (fun _ => (Pi.single 0 1 : L1 → ℂ)) * (hadOnL hSet * permMat Dmat L1) =
      decL := by
  ext x σ
  set τ0 : Q15 → L1 := Function.update (0 : Q15 → L1) pAll x
  have hτp : τ0 pAll = x := Function.update_self _ _ _
  have hτa : ∀ a, a ≠ pAll → τ0 a = 0 := fun a hne => by
    simp only [τ0, Function.update_of_ne hne, Pi.zero_apply]
  have hτ0 : ∀ a ∈ hSet, τ0 a = 0 := fun a ha =>
    hτa a fun h => pAll_notMem_hSet (h ▸ ha)
  rw [Matrix.mul_apply, Finset.sum_eq_single τ0]
  · rw [contractExcept_zero_apply, ite_eq_left rfl, one_mul, mul_permMat_apply,
      hadOnL_apply_of_left hSet hτ0, card_hSet, sq2inv_pow_four, decL_apply]
    set v := eQ σ
    have hρ : eQ (blkLin Dmat σ) = qC (qA v) := blkLin_Dmat_eQ σ
    have hiff : (∀ a, a ∉ hSet → τ0 a = blkLin Dmat σ a) ↔ ∃ a, v = rmWord (x 0) a := by
      constructor
      · intro h
        have hoff : ∀ a, a ∉ infoSet → qA v a = 0 := fun a ha => by
          have hne : a ≠ pAll := fun e => ha (e ▸ pAll_mem_infoSet)
          have hnh : a ∉ hSet := fun hh => ha (Finset.mem_insert_of_mem hh)
          have h1 := congrFun (h a hnh) 0
          rw [hτa a hne] at h1
          rw [← qC_eq_off (qA v) hne, ← hρ]
          exact h1.symm
        obtain ⟨c, a', hv⟩ := (qA_eq_zero_off_iff v).1 hoff
        have hp := congrFun (h pAll pAll_notMem_hSet) 0
        rw [hτp] at hp
        have hc : x 0 = c := by
          rw [hp]
          change eQ (blkLin Dmat σ) pAll = c
          rw [hρ, qC_qA_pAll, hv, cVal_rmWord]
        exact ⟨a', hc ▸ hv⟩
      · rintro ⟨a', hv⟩ a ha
        rw [l1_ext]
        by_cases hap : a = pAll
        · subst hap
          rw [hτp]
          change x 0 = eQ (blkLin Dmat σ) pAll
          rw [hρ, qC_qA_pAll, hv, cVal_rmWord]
        · rw [hτa a hap]
          change (0 : F2) = eQ (blkLin Dmat σ) a
          have hni : a ∉ infoSet := fun hi => ha (mem_infoSet_of_ne hi hap)
          rw [hρ, qC_eq_off _ hap, (qA_eq_zero_off_iff v).2 ⟨x 0, a', hv⟩ a hni]
    by_cases h : ∃ a, v = rmWord (x 0) a
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]
  · intro τ _ hτ
    rw [contractExcept_zero_apply, ite_eq_right hτ, zero_mul]
  · simp

/-! ### Magic states with at most a few bad blocks -/

/-- The diagonal entries of `R_{π/8}`. -/
noncomputable def td (a : F2) : ℂ := Qubit.rot (Real.pi / 8) a a

theorem td_ne_zero (a : F2) : td a ≠ 0 := by
  simp [td, Qubit.rot, Complex.exp_ne_zero]

theorem transversalT_mulVec_apply (ξ : (Q15 → F2) → ℂ) (y : Q15 → F2) :
    (Clifford.transversalT Q15 *ᵥ ξ) y = (∏ j, td (y j)) * ξ y := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
  · rw [Clifford.transversalT, Matrix.piKron_apply]
    rfl
  · intro y' _ hy'
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hy'
    rw [Clifford.transversalT, Matrix.piKron_apply, Finset.prod_eq_zero (Finset.mem_univ j),
      zero_mul]
    rw [Qubit.rot, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
  · simp

theorem magicL_apply (x : L1) : magicL x = td (x 0) * sq2inv := by
  simp only [magicL, Function.comp_apply, magicStateT, Qubit.rot, Matrix.mulVec_diagonal, td,
    Matrix.diagonal_apply_eq, ketPlus]
  rfl

/-- **Product states with at most the blocks `E` bad lie in `localMagic E`**: if the state of
every block outside `E` is a multiple of `|T⟩`, the product state is a magic state with errors on
`E` only (the states on `E` are arbitrary). -/
theorem blockVec_mem_localMagic {E : Finset Q15} {χ : Q15 → L1 → ℂ}
    (hχ : ∀ j, j ∉ E → ∃ c : ℂ, χ j = c • magicL) : blockVec χ ∈ localMagic E := by
  classical
  choose! c hc using hχ
  refine Submodule.subset_span ⟨fun y => ∏ j, (if j ∈ E then χ j (e1.symm (y j)) * (td (y j))⁻¹
    else c j * sq2inv), fun y y' hyy => Finset.prod_congr rfl fun j _ => ?_, ?_⟩
  · by_cases hj : j ∈ E
    · simp only [hj, ↓reduceIte, hyy j hj]
    · simp only [hj, ↓reduceIte]
  · funext σ
    rw [Function.comp_apply, transversalT_mulVec_apply, ← Finset.prod_mul_distrib, blockVec_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ E
    · have he : e1.symm (eQ σ j) = σ j := l1_ext.2 rfl
      simp only [hj, ↓reduceIte, he]
      rw [mul_left_comm, mul_inv_cancel₀ (td_ne_zero _), mul_one]
    · simp only [hj, ↓reduceIte, hc j hj, Pi.smul_apply, smul_eq_mul, magicL_apply]
      rw [eQ_apply]
      ring

/-! ### The Steane gadgets of steps 3 and 6–7 -/

section Steane

open SteaneFTProtocol SteaneMagicT HilbertStrip.CodeSim PauliFrame CliffordCat

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
  {z : F.toLogicalFrame.ZeroState} {hMin : F.IsMinWeight}

/-- Physical Hadamards on the qubits of the blocks of `S` (one position of the blocks). -/
noncomputable def hadPos (S : Finset Q15) : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  Matrix.piKron fun a => if a ∈ S then hadOne else 1

theorem hadPos_unitary (S : Finset Q15) : (hadPos S)ᴴ * hadPos S = 1 := by
  have h : FT.transversal1 (fun a : Q15 => if a ∈ S then hadOne else 1) ∈
      Matrix.unitaryGroup (Q15 → F2) ℂ :=
    FT.transversal1_mem_unitaryGroup fun a => by
      split_ifs
      · exact hadOne_unitary
      · exact one_mem _
  simpa [Matrix.star_eq_conjTranspose, hadPos, FT.transversal1] using
    (Matrix.mem_unitaryGroup_iff'.1 h)

variable (hZ : F.zbar 0 = Steane713.logicalZ) (hX : F.xbar 0 = Steane713.logicalX)

include hZ hX in
/-- **Transversal Hadamards on the blocks of `S`** act on the encoded blocks as the logical
Hadamards on `S`. -/
theorem transversalOp_hadPos_mul_blockEnc (S : Finset Q15) :
    QCode.transversalOp (X := fun _ : Fin 7 => F2) (fun _ => hadPos S) *
        blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15 =
      blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15 * hadOnL S := by
  have h1 : QCode.transversalOp (X := fun _ : Fin 7 => F2) (fun _ => hadPos S) =
      Matrix.piKron fun a : Q15 =>
        Matrix.piKron fun _ : Fin 7 => (if a ∈ S then hadOne else 1 : Matrix F2 F2 ℂ) := by
    rw [piKron_piKron_eq_transversalOp]
    rfl
  rw [h1, blockEnc, Matrix.piKron_mul, hadOnL, Matrix.piKron_mul]
  refine congrArg _ ?_
  funext a
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte]
    exact hU_hadOne (z := z) hZ hX
  · simp only [ha, ↓reduceIte, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one]

include hZ hX in
/-- **A transversal CNOT network of the Steane code** is the logical network. -/
theorem transversalOp_permMat_mul_blockEnc {M Minv : Matrix Q15 Q15 F2} (h1 : Minv * M = 1)
    (h2 : M * Minv = 1) :
    QCode.transversalOp (X := fun _ : Fin 7 => F2) (fun _ => permMat M F2) *
        blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15 =
      blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15 * permMat M L1 :=
  CSSProtocol.transversalOp_permMat_mul_encoder (C := Steane713.css) (L := F.toLogicalFrame)
    (u := fun _ => 1) (v := fun _ => 1) (fun j => by fin_cases j; exact hX)
    (fun j => by fin_cases j; exact hZ) z h1 h2

include hZ hX in
/-- **The network of step 3 is a fault-tolerant block gate**: Hadamards on the information set,
then the CNOT network `Amat`, transversally, with arbitrary faults on `s` positions. -/
theorem prepNet_isFTBlockGate {Φ : Finset (Fin 7)} {s : ℕ} (hΦ : Φ.card ≤ s)
    {Fo : Fin 7 → Matrix (Q15 → F2) (Q15 → F2) ℂ} (hF : ∀ i ∉ Φ, Fo i = 1) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTBlockGate (permMat Amat L1 * hadOnL infoSet)
      (QCode.transversalOp (X := fun _ : Fin 7 => F2)
        fun i => Fo i * (permMat Amat F2 * hadPos infoSet)) s := by
  refine (F.toIdealDecoder z hMin steane_distGE).transversal_isFTBlockGate
    (V := fun _ => permMat Amat F2 * hadPos infoSet) (fun _ => ?_) ?_ hΦ hF
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (permMat Amat F2)ᴴ,
      permMat_unitary Amat_mul_self, Matrix.one_mul, hadPos_unitary]
  · rw [← QCode.transversalOp_mul (fun _ => permMat Amat F2) (fun _ => hadPos infoSet),
      Matrix.mul_assoc, transversalOp_hadPos_mul_blockEnc hZ hX, ← Matrix.mul_assoc,
      transversalOp_permMat_mul_blockEnc hZ hX Amat_mul_self Amat_mul_self, Matrix.mul_assoc]

include hZ hX in
/-- **The network of steps 6–7 is a fault-tolerant block gate**: the CNOT network `Dmat`, then
Hadamards on `e₀, …, e₃`, transversally, with arbitrary faults on `s` positions. -/
theorem decNet_isFTBlockGate {Φ : Finset (Fin 7)} {s : ℕ} (hΦ : Φ.card ≤ s)
    {Fo : Fin 7 → Matrix (Q15 → F2) (Q15 → F2) ℂ} (hF : ∀ i ∉ Φ, Fo i = 1) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTBlockGate (hadOnL hSet * permMat Dmat L1)
      (QCode.transversalOp (X := fun _ : Fin 7 => F2)
        fun i => Fo i * (hadPos hSet * permMat Dmat F2)) s := by
  refine (F.toIdealDecoder z hMin steane_distGE).transversal_isFTBlockGate
    (V := fun _ => hadPos hSet * permMat Dmat F2) (fun _ => ?_) ?_ hΦ hF
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (hadPos hSet)ᴴ,
      hadPos_unitary, Matrix.one_mul, permMat_unitary Dinv_mul_Dmat]
  · rw [← QCode.transversalOp_mul (fun _ => hadPos hSet) (fun _ => permMat Dmat F2),
      Matrix.mul_assoc, transversalOp_permMat_mul_blockEnc hZ hX Dinv_mul_Dmat Dmat_mul_Dinv,
      ← Matrix.mul_assoc, transversalOp_hadPos_mul_blockEnc hZ hX, Matrix.mul_assoc]

/-- **A Kraus branch of the Lemma 13.5 preparation of `|0̄⟩`**: Knill EC on an arbitrary input,
three cat-state measurements of `Z^⊗7` with Knill EC between them, post-selected on the majority
outcome `0`. -/
structure ZeroBranch where
  /-- The input. -/
  ψ : (Fin 7 → F2) → ℂ
  /-- The first EC branch. -/
  ec₀ : KnillBranch
  /-- The measurement branch. -/
  meas : MeasBranch
  outcome_eq : meas.outcome = 0

/-- The prepared (unnormalized) state of a `|0̄⟩` branch. -/
noncomputable def ZeroBranch.state (b : ZeroBranch) : (Fin 7 → F2) → ℂ :=
  zMeasOp b.meas *ᵥ (b.ec₀.op *ᵥ b.ψ)

/-- The number of faults of a `|0̄⟩` branch. -/
def ZeroBranch.faults (b : ZeroBranch) : ℕ := b.ec₀.Φ.card + b.meas.faults

include hZ hX in
/-- **Lemma 13.5 for `|0̄⟩`**: every branch is a fault-tolerant preparation of `|0̄⟩`. -/
theorem ZeroBranch.isFTPrep (b : ZeroBranch) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep (Pi.single 0 1) b.state b.faults := by
  have hmaj := b.outcome_eq
  unfold MeasBranch.outcome CatRound.bit at hmaj
  unfold ZeroBranch.state ZeroBranch.faults zMeasOp MeasBranch.faults CatRound.faults
  exact F.catRounds_isFTPrep z hMin steane_distGE (fun _ => zOne_mul_self) (hU_zOne hZ hX)
    (fun i => (b.meas.rounds i).hγ) (fun i => (b.meas.rounds i).hG)
    (fun i => (b.meas.rounds i).hM) (fun i => (b.meas.rounds i).m)
    (fun j _ => (b.meas.ecs j).isFTEC) b.ec₀.isFTEC
    (fun y => ⟨y 0, by rw [hmaj, logProj_zL, CSSProtocol.single_mulVec_eq]; rfl⟩) b.ψ

/-- **A Kraus branch of step 3 of Protocol 13.4**: 15 Lemma 13.5 preparations of `|0̄⟩`, then the
transversal network (Hadamards on the information set and the CNOT network `Amat`) with
arbitrary faults `Fo i` on the positions `Φ`. -/
structure NetBranch where
  /-- The preparations of `|0̄⟩`. -/
  zero : Q15 → ZeroBranch
  /-- The fault path of the network. -/
  Φ : Finset (Fin 7)
  /-- The bound on its number of faults. -/
  s : ℕ
  hΦ : Φ.card ≤ s
  /-- The fault operators. -/
  Fo : Fin 7 → Matrix (Q15 → F2) (Q15 → F2) ℂ
  hF : ∀ i ∉ Φ, Fo i = 1

/-- The output of a step-3 branch on the 15 blocks. -/
noncomputable def NetBranch.state (b : NetBranch) : (Q15 → Fin 7 → F2) → ℂ :=
  QCode.transversalOp (X := fun _ : Fin 7 => F2)
      (fun i => b.Fo i * (permMat Amat F2 * hadPos infoSet)) *ᵥ
    blockVec fun j => (b.zero j).state

/-- The number of faults of a step-3 branch. -/
def NetBranch.faults (b : NetBranch) : ℕ := ∑ j, (b.zero j).faults + b.s

include hZ hX in
/-- **Step 3 of Protocol 13.4 as a concrete fault-tolerant circuit**: every branch prepares
`|+̄⟩` of the 15-qubit code on the logical qubits of the 15 Steane blocks, with errors of weight
at most the number of faults on every block. -/
theorem NetBranch.isFTBlockPrep (b : NetBranch) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTBlockPrep plusL b.state (fun _ => b.faults) := by
  have : Nonempty Q15 := ⟨pAll⟩
  have h := (prepNet_isFTBlockGate (z := z) (hMin := hMin) hZ hX b.hΦ b.hF).isFTBlockPrep_blockVec
    (F.toIdealDecoder z hMin steane_distGE) (fun a => (b.zero a).isFTPrep hZ hX)
  rwa [uPrep_mulVec] at h

/-- **A Kraus branch of steps 6–7 of Protocol 13.4**: Knill EC on each of the 15 blocks, the
transversal decoding network (CNOT network `Dmat`, then Hadamards on `e₀, …, e₃`) with arbitrary
faults on the positions `Φ`, and the Lemma 13.5 measurement of `Z̄` on each block other than
`1111`, post-selected on the outcome `0`, keeping the rows `ρ` of the measured blocks. -/
structure DecBranch where
  /-- The EC branches. -/
  ec : Q15 → KnillBranch
  /-- The fault path of the network. -/
  Φ : Finset (Fin 7)
  /-- The bound on its number of faults. -/
  s : ℕ
  hΦ : Φ.card ≤ s
  /-- The fault operators. -/
  Fo : Fin 7 → Matrix (Q15 → F2) (Q15 → F2) ℂ
  hF : ∀ i ∉ Φ, Fo i = 1
  /-- The measurement branches (the one of `1111` is not used). -/
  meas : Q15 → MeasBranch
  outcome_eq : ∀ a, a ≠ pAll → (meas a).outcome = 0
  /-- The kept rows of the measured blocks. -/
  ρ : Q15 → Fin 7 → F2

/-- The Kraus operator of a branch of steps 6–7, from the 15 blocks to the block `1111`. -/
noncomputable def DecBranch.op (b : DecBranch) : Matrix (Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ :=
  contractExcept pAll (fun a => zMeasOp (b.meas a) (b.ρ a)) *
    QCode.transversalOp (X := fun _ : Fin 7 => F2)
      (fun i => b.Fo i * (hadPos hSet * permMat Dmat F2)) *
    Matrix.piKron fun a => (b.ec a).op

/-- The faults of a branch of steps 6–7 other than its EC: the network and the measurements. -/
def DecBranch.sDec (b : DecBranch) : ℕ := b.s + ∑ a ∈ univ.erase pAll, (b.meas a).faults

include hZ hX in
/-- **Steps 6–7 of Protocol 13.4 as a concrete fault-tolerant circuit**: every branch is a gadget
from the 15 blocks to one block with per-block budgets for the logical map `decL` (projection
onto the 15-qubit code space and decoding). -/
theorem DecBranch.isBlockToOneLocal (b : DecBranch) :
    (F.toIdealDecoder z hMin steane_distGE).IsBlockToOneLocal b.op decL
      (fun a => (b.ec a).Φ.card) b.sDec := by
  have hB := (F.toIdealDecoder z hMin steane_distGE).isBlockToOne_contract_gate pAll
    (decNet_isFTBlockGate hZ hX b.hΦ b.hF) (l := fun a => fun _ => (b.meas a).outcome)
    (K := fun a => zMeasOp (b.meas a)) (sM := fun a => (b.meas a).faults)
    (fun a _ => isFTMeas_zMeasOp hZ hX (b.meas a)) b.ρ
  have hM : contractExcept pAll (fun a => (Pi.single (fun _ => (b.meas a).outcome) 1 : L1 → ℂ)) *
      (hadOnL hSet * permMat Dmat L1) = decL := by
    rw [contractExcept_congr pAll (κ' := fun _ => Pi.single 0 1)
      (fun a ha => by rw [b.outcome_eq a ha]; rfl)]
    exact mDec_eq_decL
  rw [hM] at hB
  exact hB.isBlockToOneLocal_ec _ fun a => (b.ec a).isFTEC

/-- **A Kraus branch of one round of Protocol 13.4 (steps 2–7)**: Knill EC on each of the 15
magic blocks (step 2), a branch of step 3, the 15 Steane slots (steps 4–5) and a branch of
steps 6–7. -/
structure RoundBranch where
  /-- Step 3. -/
  prep : NetBranch
  /-- Step 2: the EC branches of the magic blocks. -/
  ec : Q15 → KnillBranch
  /-- Steps 4–5. -/
  slot : Q15 → SlotBranch
  /-- Steps 6–7. -/
  dec : DecBranch

/-- The Kraus operator of a round, from the 15 magic blocks to the output block. -/
noncomputable def RoundBranch.op (b : RoundBranch) :
    Matrix (Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ :=
  QCode.IdealDecoder.distillOp (fun j => (b.slot j).toSlot (z := z) (hMin := hMin) hZ hX)
      b.prep.state b.dec.op *
    Matrix.piKron fun j => (b.ec j).op

/-- The faults of a round on the block `j`: all of step 3, the EC of step 2 and of steps 6–7 on
the block, and the slot. -/
def RoundBranch.blockFaults (b : RoundBranch) (j : Q15) : ℕ :=
  b.prep.faults + (b.ec j).Φ.card + (b.slot j).faults + (b.dec.ec j).Φ.card

/-- The faults of steps 6–7 of a round (all ECs, the network, the measurements): the weight of
the output error. -/
def RoundBranch.outFaults (b : RoundBranch) : ℕ := ∑ j, (b.dec.ec j).Φ.card + b.dec.sDec

include hZ hX in
/-- **Protocol 13.4 for the Steane code with steps 2–7 all concrete fault-tolerant circuits**
(Gottesman, p. 239). The magic blocks are in an arbitrary state `Ψin` (step 1, not
fault-tolerant) whose ideal decoding after step 2 has errors on at most two blocks `E`. If on
every block the faults of step 3, of the ECs and of the slot are at most one, and the faults of
steps 6–7 are at most one, the round is a fault-tolerant preparation of `|T̄⟩` (PPP and PCP)
with output errors of weight at most the faults of steps 6–7. -/
theorem RoundBranch.isFTPrep (b : RoundBranch) (Ψin : (Q15 → Fin 7 → F2) → ℂ)
    {E : Finset Q15} (hE : E.card ≤ 2)
    (hV : ∀ k, ((F.toIdealDecoder z hMin steane_distGE).blockDec Q15).op k *ᵥ
      (Matrix.piKron (fun j => (b.ec j).op) *ᵥ Ψin) ∈ localMagic E)
    (hblk : ∀ j, b.blockFaults j ≤ 1) (hout : b.outFaults ≤ 1) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL
      (b.op (z := z) (hMin := hMin) hZ hX *ᵥ Ψin)
      b.outFaults := by
  have h := QCode.IdealDecoder.distillOp_isFTPrep_local
    (fun j => (b.slot j).toSlot (z := z) (hMin := hMin) hZ hX) (b.prep.isFTBlockPrep hZ hX)
    (b.dec.isBlockToOneLocal hZ hX) (fun j => (b.ec j).isFTEC) Ψin hV
    (localMagic_distillLogical hE _) (fun j => hblk j) hout
  rwa [RoundBranch.op, ← Matrix.mulVec_mulVec]

include hZ hX in
/-- **The book's budget**: at most one fault in total in steps 2–7 (the per-block budgets of
`RoundBranch.isFTPrep` are weaker). -/
theorem RoundBranch.isFTPrep_of_total (b : RoundBranch) (Ψin : (Q15 → Fin 7 → F2) → ℂ)
    {E : Finset Q15} (hE : E.card ≤ 2)
    (hV : ∀ k, ((F.toIdealDecoder z hMin steane_distGE).blockDec Q15).op k *ᵥ
      (Matrix.piKron (fun j => (b.ec j).op) *ᵥ Ψin) ∈ localMagic E)
    (hbud : b.prep.faults + ∑ j, ((b.ec j).Φ.card + (b.slot j).faults) + b.outFaults ≤ 1) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL
      (b.op (z := z) (hMin := hMin) hZ hX *ᵥ Ψin)
      b.outFaults := by
  refine b.isFTPrep hZ hX Ψin hE hV (fun j => ?_) (by omega)
  have h1 := Finset.single_le_sum (f := fun j => (b.ec j).Φ.card + (b.slot j).faults)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun j => (b.dec.ec j).Φ.card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  simp only [RoundBranch.outFaults] at hbud
  simp only [RoundBranch.blockFaults] at h1 h2 ⊢
  omega

include hZ hX in
/-- **Protocol 13.4 on encoded noisy magic states**: the magic blocks are a corrupted encoder of
logical magic states with errors on at most two blocks (`localMagic E`), with input errors of
weight `rM j` on block `j` corrected by the EC of step 2. -/
theorem RoundBranch.isFTPrep_of_enc (b : RoundBranch) {rM : Q15 → ℕ}
    {WM : Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ}
    (hWM : WM ∈ blockErrors (fun _ : Fin 7 => F2) rM) (hrM : ∀ j, rM j + (b.ec j).Φ.card ≤ 1)
    {E : Finset Q15} (hE : E.card ≤ 2) {y : (Q15 → L1) → ℂ} (hy : y ∈ localMagic E)
    (hblk : ∀ j, b.blockFaults j ≤ 1) (hout : b.outFaults ≤ 1) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL
      (b.op (z := z) (hMin := hMin) hZ hX *ᵥ
        ((WM * blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15) *ᵥ y))
      b.outFaults :=
  b.isFTPrep hZ hX _ hE (fun k => QCode.IdealDecoder.blockDec_piKron_ec_mem _
    (fun j => (b.ec j).isFTEC) hrM hWM hy k) hblk hout

/-! ### Step 8: iterating the gadget -/

/-- **The inputs of a round from previous rounds**: if every block outside `E` is a
fault-tolerant preparation of `|T̄⟩` (with `r j` faults, plus the faults of its EC at most one),
and the blocks of `E` are arbitrary, the ideal decoding after step 2 lies in `localMagic E`. -/
theorem blockDec_mem_localMagic_of_isFTPrep {ψ : Q15 → (Fin 7 → F2) → ℂ} {E : Finset Q15}
    {r : Q15 → ℕ}
    (hψ : ∀ j, j ∉ E → (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL (ψ j) (r j))
    (ec : Q15 → KnillBranch) (hr : ∀ j, j ∉ E → r j + (ec j).Φ.card ≤ 1)
    (k : Q15 → (F.toIdealDecoder z hMin steane_distGE).dec.Index) :
    ((F.toIdealDecoder z hMin steane_distGE).blockDec Q15).op k *ᵥ
      (Matrix.piKron (fun j => (ec j).op) *ᵥ blockVec ψ) ∈ localMagic E := by
  rw [QCode.piKron_mulVec_blockVec, QCode.IdealDecoder.blockDec_op, QCode.piKron_mulVec_blockVec]
  refine blockVec_mem_localMagic fun j hj => ?_
  have hrj := hr j hj
  obtain ⟨G, hG, hψG⟩ := (hψ j hj).exists_eq (F.toIdealDecoder z hMin steane_distGE) (by omega)
  obtain ⟨G', hG', hG'e⟩ :=
    (F.toIdealDecoder z hMin steane_distGE).exists_ec_mul_enc ((ec j).isFTEC) hG hrj
  obtain ⟨a, ha⟩ :=
    (F.toIdealDecoder z hMin steane_distGE).exists_scalar_of_le (by omega) hG' (k j)
  refine ⟨a, ?_⟩
  rw [Matrix.mul_assoc] at hG'e
  rw [hψG, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hG'e,
    ← Matrix.mul_assoc, ha, Matrix.smul_mulVec, Matrix.one_mulVec]

include hZ hX in
/-- **Step 8, one iteration**: if the inputs of a round are fault-tolerant preparations of
`|T̄⟩` (for instance outputs of previous rounds, by `RoundBranch.isFTPrep`) except on at most two
blocks `E`, which are arbitrary, the round is a fault-tolerant preparation of `|T̄⟩`. -/
theorem RoundBranch.isFTPrep_iterate (b : RoundBranch) {ψ : Q15 → (Fin 7 → F2) → ℂ}
    {E : Finset Q15} (hE : E.card ≤ 2) {r : Q15 → ℕ}
    (hψ : ∀ j, j ∉ E → (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL (ψ j) (r j))
    (hr : ∀ j, j ∉ E → r j + (b.ec j).Φ.card ≤ 1)
    (hblk : ∀ j, b.blockFaults j ≤ 1) (hout : b.outFaults ≤ 1) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL
      (b.op (z := z) (hMin := hMin) hZ hX *ᵥ blockVec ψ)
      b.outFaults :=
  b.isFTPrep hZ hX _ hE (blockDec_mem_localMagic_of_isFTPrep hψ b.ec hr) hblk hout

/-- **The distillation trees of the Steane code** (step 8): a leaf is a noisy magic block (step 1)
with a claimed number of faults; a node is a round of Protocol 13.4 applied to the outputs of 15
subtrees. -/
abbrev SteaneTree : Type := DistTree (((Fin 7 → F2) → ℂ) × ℕ) RoundBranch

/-- The faults of the leaves and rounds of the trees of the Steane code: a good leaf is a
fault-tolerant preparation of `|T̄⟩`; a round is within its budgets when at most one fault reaches
every block and steps 6–7 have at most one fault. -/
noncomputable def steaneBudget (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) :
    DistTree.Budget (((Fin 7 → F2) → ℂ) × ℕ) RoundBranch where
  t := 1
  goodLeaf a := (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL a.1 a.2
  leafOut := Prod.snd
  roundOut := RoundBranch.outFaults
  ec b j := (b.ec j).Φ.card
  ok b := (∀ j, b.blockFaults j ≤ 1) ∧ b.outFaults ≤ 1

/-- The (unnormalized) output state of a distillation tree. -/
noncomputable def DistTree.state (T : SteaneTree) : (Fin 7 → F2) → ℂ :=
  T.fold Prod.fst fun b ψ => b.op (z := z) (hMin := hMin) hZ hX *ᵥ blockVec ψ

/-- The claimed weight of the output error of a distillation tree. -/
def DistTree.outFaults (T : SteaneTree) : ℕ := T.root Prod.snd RoundBranch.outFaults

/-- **A good distillation tree**: a good leaf is a fault-tolerant preparation of `|T̄⟩`; a good
node is a round within its budget with at most two children that are not good (or whose output
error and EC faults exceed one). -/
def DistTree.Good (T : SteaneTree) : Prop := (steaneBudget z hMin).Good T

/-- **Step 8 of Protocol 13.4: any number of rounds.** The output of a good distillation tree is
a fault-tolerant preparation of `|T̄⟩` with output errors of weight at most the faults of its
last round. The subtrees that are not good are arbitrary. -/
theorem DistTree.isFTPrep (T : SteaneTree) (hT : T.Good (z := z) (hMin := hMin)) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL
      (T.state (z := z) (hMin := hMin) hZ hX) T.outFaults :=
  DistTree.Budget.Good.fold (P := (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL)
    (fun _ h => h)
    (fun b _ _ _ hE hψ hr hok => b.isFTPrep_iterate hZ hX hE hψ hr hok.1 hok.2) hT

end Steane

/-! ### The hypotheses are satisfiable -/

section Hypotheses

open SteaneFTProtocol SteaneMagicT HilbertStrip.CodeSim PauliFrame CliffordCat

/-- **The hypotheses are satisfiable**: frames with the transversal logical operators exist, and
the fault-free round of Protocol 13.4 (all of steps 2–7 concrete, with any input) has no faults,
so it satisfies all budgets. -/
theorem steane_protocol134_hypotheses :
    ∃ F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank),
      ∃ _ : F.toLogicalFrame.ZeroState, ∃ _ : F.IsMinWeight,
        F.zbar 0 = Steane713.logicalZ ∧ F.xbar 0 = Steane713.logicalX ∧
        ∃ b : RoundBranch, (∀ j, b.blockFaults j = 0) ∧ b.outFaults = 0 := by
  obtain ⟨F, hZ, hX, hMin⟩ := exists_frame_transversal
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  let kb : KnillBranch := ⟨0, 0, ∅, fun _ => 1,
    ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩
  let cr : CatRound := ⟨PauliFrame.CatMeasCircuit.catVec (Fin 7), 0, catVec_mem_filterSpace,
    ∅, fun _ => 1, fun _ _ => rfl, ∅, fun _ => 1, fun _ _ => rfl, 0⟩
  let mb : MeasBranch := ⟨fun _ => cr, fun _ => kb⟩
  have hmb : mb.outcome = 0 := by
    refine majority_eq (t := 1) ?_
    have : (Finset.range (2 * 1 + 1)).filter (fun i => (mb.rounds i).bit ≠ 0) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun i _ => ?_
      simp [mb, cr, CatRound.bit]
    rw [this, Finset.card_empty]
    exact Nat.zero_le _
  have hmf : mb.faults = 0 := by
    simp [mb, cr, kb, MeasBranch.faults, CatRound.faults]
  let zb : ZeroBranch := ⟨0, kb, mb, hmb⟩
  let nb : NetBranch := ⟨fun _ => zb, ∅, 0, le_rfl, fun _ => 1, fun _ _ => rfl⟩
  let sb : SlotBranch := ⟨⟨∅, 0, le_rfl, fun _ => 1, fun _ _ => rfl⟩, mb, 0,
    ⟨1, 0, one_mem_siteErrors 0⟩⟩
  let db : DecBranch := ⟨fun _ => kb, ∅, 0, le_rfl, fun _ => 1, fun _ _ => rfl, fun _ => mb,
    fun _ _ => hmb, fun _ => 0⟩
  refine ⟨F, z, hMin, hZ, hX, ⟨nb, fun _ => kb, fun _ => sb, db⟩, fun j => ?_, ?_⟩
  · simp [RoundBranch.blockFaults, nb, NetBranch.faults, zb, ZeroBranch.faults, kb, hmf, sb,
      SlotBranch.faults, db]
  · simp [RoundBranch.outFaults, db, DecBranch.sDec, kb, hmf]

end Hypotheses

end DistillSteps

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.Threshold
import FTQCLean.FT.ExRec.Hilbert.Memory.FragileLevel

/-!
# The rectangle of a magic-state injection in the tower of Steane compilations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.5 (a magic state
is produced by a gadget that is not fault tolerant) with Section 14.3 (Procedure 14.1,
Theorem 14.1 for the good rectangles) and Theorem 10.4.

The injection of the memory model is compiled to a 21-location encoder followed by error
correction. Its encoder locations are fragile: one fault there makes the injection bad. With
no fault in the encoder and at most one fault in the extended rectangle, the decoded rectangle
is the ideal injection.

The rectangle is that of the Steane code with `t = 1` in the memory model of the Clifford chain
(block-local CP faults seeing the selected gate, noiseless classical memory), a step for the
family of Theorem 10.4, which is `CRec.threshold_instrument`; Theorem 14.1 for general codes and
gadgets is `HilbertMB.BlockCode.mbSim_correct`. The definitions `QSpec.injKind`, with the
decidability of `QK.IsInj`, `QSpec.fragSites` and `QSpec.badSetI` apply to any circuit of the
memory model.

## Main declarations

* `HilbertMB.MemTower.QSpec.fragSites`, `injKind`, `badSetI`: the fragile locations, the two
  kinds of locations, the bad locations with injections.
* `HilbertMB.MemTower.injGad_eq`: the fault-free injection encoder is `|Ā⟩⟨x|` up to a constant.
* `HilbertMB.MemTower.QSpec.inj_decoded`, `rank_one_inj`: its output in decoded coordinates, and
  the rank-one form of the rectangle.
* `HilbertMB.MemTower.QSpec.rect_inj`, `rectsOKI`: the good rectangles, injections included.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh

section InjGadget

open Steane713 Hamming743

/-- The encoded magic state `|Ā⟩` of the Steane code, unnormalized: on a codeword `w` the
amplitude of the magic state at the parity of `w`. -/
noncomputable def magV (w : Fin 7 → F2) : ℂ :=
  if checkMatrix *ᵥ w = 0 then magicAmp (parity w) else 0

/-- The single-qubit factors of the first seven encoder locations of an injection that find the
bits `x`: `|A⟩⟨x 1|` on qubit `1` and `|0⟩⟨x i|` on the others. -/
noncomputable def injFac (x : Fin 7 → F2) (i : Fin 7) : Matrix F2 F2 ℂ :=
  if i = 1 then ketAbra (x i) else Matrix.single (0 : F2) (x i) (1 : ℂ)

/-- The single-qubit factors of the three Hadamards of the encoder: `H` on qubits `3, 5, 6`. -/
noncomputable def hadFac (i : Fin 7) : Matrix F2 F2 ℂ :=
  if i = 3 ∨ i = 5 ∨ i = 6 then hadM else 1

/-- The permutation of basis states of the two CNOTs `1 → 2`, `1 → 4` of the injection encoder. -/
def cxInj (σ : Fin 7 → F2) : Fin 7 → F2 := F2.cnotMap 1 4 (F2.cnotMap 1 2 σ)

/-- The basis state before the final encoding CNOTs, Hadamards and the two CNOTs of the injection
that leads to the basis state `w` after them, on the qubits that are not acted on by `H`. -/
def injPre (w : Fin 7 → F2) : Fin 7 → F2 :=
  cxInj fun i => if i = 3 ∨ i = 5 ∨ i = 6 then 0 else encInv w i

/-- The two CNOTs of the injection encoder are an involution on basis states. -/
theorem cxInj_cxInj : ∀ σ : Fin 7 → F2, cxInj (cxInj σ) = σ := by
  decide +kernel

/-- The preimage `injPre w` vanishes off qubit `1` exactly on codewords `w`, and then carries the
parity of `w` on qubit `1`. -/
theorem injPre_spec : ∀ w : Fin 7 → F2,
    ((∀ i, i ≠ 1 → injPre w i = 0) ↔ checkMatrix *ᵥ w = 0) ∧
      (checkMatrix *ᵥ w = 0 → injPre w 1 = parity w) := by
  decide +kernel

/-- The entries of the factors `injFac`. -/
theorem injFac_apply (x : Fin 7 → F2) (i : Fin 7) (a b : F2) :
    injFac x i a b = (if b = x i then 1 else 0) *
      (if i = 1 then magicAmp a else if a = 0 then 1 else 0) := by
  unfold injFac
  by_cases hi : i = 1
  · simp only [hi, ↓reduceIte, ketAbra, of_apply]
    by_cases hb : b = x 1 <;> simp [hb]
  · simp only [hi, ↓reduceIte, Matrix.single_apply]
    by_cases hb : b = x i <;> by_cases ha : a = 0 <;> simp [hb, ha, eq_comm]

/-- The entries of the product of the factors `injFac x`: the column is `x`, and the row is
supported on qubit `1`, where it carries the magic amplitude. -/
theorem piKron_injFac_apply (x y v : Fin 7 → F2) :
    piKron (injFac x) y v = (if v = x then 1 else 0) *
      (if ∀ i, i ≠ 1 → y i = 0 then magicAmp (y 1) else 0) := by
  rw [piKron_apply, Finset.prod_congr rfl fun i _ => injFac_apply x i (y i) (v i),
    Finset.prod_mul_distrib, Finset.prod_ite_zero, Finset.prod_const_one]
  congr 1
  · by_cases hv : v = x
    · rw [ite_eq_left fun i _ => congrFun hv i, ite_eq_left hv]
    · rw [ite_eq_right fun h => hv (funext fun i => h i (mem_univ i)), ite_eq_right hv]
  · by_cases hy : ∀ i, i ≠ 1 → y i = 0
    · rw [ite_eq_left hy, Finset.prod_eq_single 1 (fun i _ hi => by simp [hi, hy i hi])
        (fun h => absurd (mem_univ _) h)]
      simp
    · rw [ite_eq_right hy]
      push Not at hy
      obtain ⟨i, hi, hyi⟩ := hy
      exact Finset.prod_eq_zero (mem_univ i) (by simp [hi, hyi])


/-- The CNOTs of the injection do not change the qubits `3, 5, 6`. -/
theorem cxInj_of_356 (σ : Fin 7 → F2) {i : Fin 7} (hi : i = 3 ∨ i = 5 ∨ i = 6) :
    cxInj σ i = σ i := by
  have h4 : i ≠ 4 := by rcases hi with rfl | rfl | rfl <;> decide
  have h2 : i ≠ 2 := by rcases hi with rfl | rfl | rfl <;> decide
  simp only [cxInj, F2.cnotMap, Function.update_of_ne h4, Function.update_of_ne h2]

/-- The entry of the product of the Hadamards of the encoder from a state with zeros on
`3, 5, 6` is the constant `encK`. -/
theorem prod_hadFac_zero (u : Fin 7 → F2) :
    piKron hadFac u (fun i => if i = 3 ∨ i = 5 ∨ i = 6 then 0 else u i) = encK := by
  rw [piKron_apply, Fin.prod_univ_seven]
  have h0 : ¬((0 : Fin 7) = 3 ∨ (0 : Fin 7) = 5 ∨ (0 : Fin 7) = 6) := by decide
  have h1 : ¬((1 : Fin 7) = 3 ∨ (1 : Fin 7) = 5 ∨ (1 : Fin 7) = 6) := by decide
  have h2 : ¬((2 : Fin 7) = 3 ∨ (2 : Fin 7) = 5 ∨ (2 : Fin 7) = 6) := by decide
  have h4 : ¬((4 : Fin 7) = 3 ∨ (4 : Fin 7) = 5 ∨ (4 : Fin 7) = 6) := by decide
  simp only [hadFac, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h4]
  simp [hadM, hb, encK]
  ring

/-- The entries of the injection encoder before its last nine CNOTs: only the states with zeros on
the qubits `3, 5, 6` contribute. -/
theorem injRest_apply (x u v : Fin 7 → F2) :
    (piKron hadFac * (DepthOne.permM cxInj * piKron (injFac x))) u v =
      encK * piKron (injFac x) (cxInj fun i => if i = 3 ∨ i = 5 ∨ i = 6 then 0 else u i) v := by
  set us : Fin 7 → F2 := fun i => if i = 3 ∨ i = 5 ∨ i = 6 then 0 else u i
  rw [Matrix.mul_apply, Finset.sum_eq_single us, prod_hadFac_zero,
    permM_mul_apply_of_invol cxInj_cxInj]
  · intro u' _ hu'
    rw [permM_mul_apply_of_invol cxInj_cxInj]
    by_cases h : ∀ i, ¬(i = 3 ∨ i = 5 ∨ i = 6) → u' i = u i
    · have : ∃ i, (i = 3 ∨ i = 5 ∨ i = 6) ∧ u' i ≠ 0 := by
        by_contra hc
        push Not at hc
        refine hu' (funext fun i => ?_)
        by_cases hi : i = 3 ∨ i = 5 ∨ i = 6
        · simp only [us, hi, ↓reduceIte]
          exact hc i hi
        · simp only [us, hi, ↓reduceIte]
          exact h i hi
      obtain ⟨i, hi, hne⟩ := this
      have hi1 : i ≠ 1 := by rcases hi with rfl | rfl | rfl <;> decide
      have hz : ¬∀ i, i ≠ 1 → cxInj u' i = 0 := fun h' =>
        hne ((cxInj_of_356 u' hi).symm.trans (h' i hi1))
      rw [piKron_injFac_apply, ite_eq_right hz, mul_zero, mul_zero]
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      rw [piKron_apply, Finset.prod_eq_zero (mem_univ i), zero_mul]
      simp [hadFac, hi, Ne.symm hne]
  · exact fun h => absurd (mem_univ _) h


/-- The product of the factors `injFac x` read at the preimage of `w` is the encoded magic state at
`w` on the column `x`. -/
theorem piKron_injFac_injPre (x w v : Fin 7 → F2) :
    piKron (injFac x) (injPre w) v = if v = x then magV w else 0 := by
  rw [piKron_injFac_apply, magV]
  obtain ⟨h1, h2⟩ := injPre_spec w
  by_cases hv : v = x
  · rw [ite_eq_left hv, ite_eq_left hv, one_mul]
    by_cases hc : checkMatrix *ᵥ w = 0
    · rw [ite_eq_left (h1.2 hc), ite_eq_left hc, h2 hc]
    · rw [ite_eq_right (fun h => hc (h1.1 h)), ite_eq_right hc]
  · rw [ite_eq_right hv, ite_eq_right hv, zero_mul]

/-- **The fault-free injection encoder** (Gottesman, Section 13.5): every Kraus operator of the
21 encoder locations, with any outcomes, is `encK • |Ā⟩⟨x|` for some basis state `x` of the
seven qubits. -/
theorem injGad_eq {R : Type} (rs : ℕ → R) (Y : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (hY : ∀ t < 21, ∃ o, Y t = ((injOp t : QOp (Fin 7) R)).gate (rs t) o) :
    ∃ x : Fin 7 → F2, prodUpTo Y 21 = encK • SteaneCh.colOp magV x := by
  obtain ⟨o0, h0⟩ := hY 0 (by norm_num)
  obtain ⟨o1, h1⟩ := hY 1 (by norm_num)
  obtain ⟨o2, h2⟩ := hY 2 (by norm_num)
  obtain ⟨o3, h3⟩ := hY 3 (by norm_num)
  obtain ⟨o4, h4⟩ := hY 4 (by norm_num)
  obtain ⟨o5, h5⟩ := hY 5 (by norm_num)
  obtain ⟨o6, h6⟩ := hY 6 (by norm_num)
  obtain ⟨_, h7⟩ := hY 7 (by norm_num)
  obtain ⟨_, h8⟩ := hY 8 (by norm_num)
  obtain ⟨_, h9⟩ := hY 9 (by norm_num)
  obtain ⟨_, h10⟩ := hY 10 (by norm_num)
  obtain ⟨_, h11⟩ := hY 11 (by norm_num)
  obtain ⟨_, h12⟩ := hY 12 (by norm_num)
  obtain ⟨_, h13⟩ := hY 13 (by norm_num)
  obtain ⟨_, h14⟩ := hY 14 (by norm_num)
  obtain ⟨_, h15⟩ := hY 15 (by norm_num)
  obtain ⟨_, h16⟩ := hY 16 (by norm_num)
  obtain ⟨_, h17⟩ := hY 17 (by norm_num)
  obtain ⟨_, h18⟩ := hY 18 (by norm_num)
  obtain ⟨_, h19⟩ := hY 19 (by norm_num)
  obtain ⟨_, h20⟩ := hY 20 (by norm_num)
  change Y 0 = place1 0 (Matrix.single (0 : F2) (o0 : F2) (1 : ℂ)) at h0
  change Y 1 = place1 1 (ketAbra o1) at h1
  change Y 2 = place1 2 (Matrix.single (0 : F2) (o2 : F2) (1 : ℂ)) at h2
  change Y 3 = place1 3 (Matrix.single (0 : F2) (o3 : F2) (1 : ℂ)) at h3
  change Y 4 = place1 4 (Matrix.single (0 : F2) (o4 : F2) (1 : ℂ)) at h4
  change Y 5 = place1 5 (Matrix.single (0 : F2) (o5 : F2) (1 : ℂ)) at h5
  change Y 6 = place1 6 (Matrix.single (0 : F2) (o6 : F2) (1 : ℂ)) at h6
  change Y 7 = cxQ 1 2 at h7
  change Y 8 = cxQ 1 4 at h8
  change Y 9 = place1 3 hadM at h9
  change Y 10 = place1 5 hadM at h10
  change Y 11 = place1 6 hadM at h11
  change Y 12 = cxQ 3 0 at h12
  change Y 13 = cxQ 3 1 at h13
  change Y 14 = cxQ 3 2 at h14
  change Y 15 = cxQ 5 0 at h15
  change Y 16 = cxQ 5 1 at h16
  change Y 17 = cxQ 5 4 at h17
  change Y 18 = cxQ 6 0 at h18
  change Y 19 = cxQ 6 2 at h19
  change Y 20 = cxQ 6 4 at h20
  let x : Fin 7 → F2 := ![o0, o1, o2, o3, o4, o5, o6]
  refine ⟨x, ?_⟩
  have hP1 : prodUpTo Y 7 = piKron (injFac x) := by
    simp only [prodUpTo_succ, prodUpTo_zero, Matrix.mul_one]
    rw [h0, h1, h2, h3, h4, h5, h6]
    rw [show place1 (0 : Fin 7) (Matrix.single (0 : F2) (o0 : F2) (1 : ℂ)) =
      piKron (Function.update (fun _ => 1) 0 (Matrix.single (0 : F2) (o0 : F2) (1 : ℂ)))
      from rfl]
    simp only [place1_mul_piKron]
    congr 1
    funext i
    fin_cases i <;> simp [injFac, x]
  have hC : prodUpTo (fun t => Y (7 + t)) 2 = DepthOne.permM cxInj := by
    simp only [prodUpTo_succ, prodUpTo_zero, Matrix.mul_one]
    rw [h7, h8]
    simp only [cxQ, permM_mul]
    rfl
  have hH : prodUpTo (fun t => Y (9 + t)) 3 = piKron hadFac := by
    simp only [prodUpTo_succ, prodUpTo_zero, Matrix.mul_one]
    rw [h9, h10, h11]
    rw [show place1 (3 : Fin 7) hadM = piKron (Function.update (fun _ => 1) 3 hadM) from rfl]
    simp only [place1_mul_piKron]
    congr 1
    funext i
    fin_cases i <;> simp [hadFac]
  have hP2 : prodUpTo (fun t => Y (12 + t)) 9 = DepthOne.permM encMap := by
    simp only [prodUpTo_succ, prodUpTo_zero, Matrix.mul_one]
    rw [h12, h13, h14, h15, h16, h17, h18, h19, h20]
    simp only [cxQ, permM_mul]
    rfl
  rw [show (21 : ℕ) = 12 + 9 from rfl, prodUpTo_add, hP2, show (12 : ℕ) = 9 + 3 from rfl,
    prodUpTo_add, hH, show (9 : ℕ) = 7 + 2 from rfl, prodUpTo_add, hC, hP1]
  ext w v
  rw [Matrix.mul_apply, Finset.sum_eq_single (encInv w) (fun u _ hu => by
    rw [DepthOne.permM_apply, ite_eq_right fun h => hu (by rw [h, encInv_encMap]), zero_mul])
    (fun h => absurd (mem_univ _) h), DepthOne.permM_apply, ite_eq_left (encMap_encInv w).symm,
    one_mul, injRest_apply, Matrix.smul_apply, SteaneCh.colOp, Matrix.of_apply, smul_eq_mul]
  exact congrArg (encK * ·) (piKron_injFac_injPre x w v)


/-- The logical magic state with zero syndrome. -/
noncomputable def magL (p : (Fin 1 → F2) × (κS → F2)) : ℂ :=
  magicAmp (p.1 0) * (Pi.single 0 1 : (κS → F2) → ℂ) p.2

/-- A Kronecker product applied to a product vector is the product of the images. -/
theorem kron_mulVec_prod {α β α' β' : Type} [Fintype α'] [Fintype β'] (L : Matrix α α' ℂ)
    (M : Matrix β β' ℂ) (a : α' → ℂ) (b : β' → ℂ) :
    (L ⊗ₖ M) *ᵥ (fun p : α' × β' => a p.1 * b p.2) = fun p => (L *ᵥ a) p.1 * (M *ᵥ b) p.2 := by
  funext p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- The decoding unitary of the Steane code sends the logical magic state with zero syndrome to a
nonzero multiple of the encoded magic state. -/
theorem embed_mulVec_magL :
    DepthOne.sCode.Dᴴ *ᵥ magL = DepthOne.sZero.vec 0 • magV := by
  funext y
  rw [Stab.blockCode_D, conjTranspose_conjTranspose, mulVec, dotProduct,
    Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul, magV]
  simp only [magL, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, AdaptiveCM.embed_zero_apply]
  by_cases hc : checkMatrix *ᵥ y = 0
  · rw [ite_eq_left hc, Finset.sum_eq_single (fun _ => parity y)]
    · rw [ite_eq_left ⟨hc, rfl⟩]
    · intro x _ hx
      rw [ite_eq_right fun h => hx (funext fun i => by rw [Fin.fin_one_eq_zero i, ← h.2]),
        zero_mul]
    · exact fun h => absurd (mem_univ _) h
  · rw [ite_eq_right hc]
    exact Finset.sum_eq_zero fun x _ => by rw [ite_eq_right fun h => hc h.1, zero_mul]


/-- The zero-syndrome amplitude of the Steane frame is nonzero. -/
theorem sZero_vec_ne_zero : DepthOne.sZero.vec 0 ≠ 0 := by
  intro h
  have e := congrFun (congrFun (DepthOne.sFrame.conjTranspose_embed_mul_embed DepthOne.sZero)
    (0, 0)) (0, 0)
  rw [Matrix.mul_apply, one_apply_eq] at e
  simp only [conjTranspose_apply, AdaptiveCM.embed_zero_apply, h, zero_mul, star_zero,
    mul_zero, Finset.sum_const_zero] at e
  exact zero_ne_one e

/-- The projector on the magic state `|A⟩` of one qubit. -/
noncomputable def projA : Matrix F2 F2 ℂ := ketAbra 0 * (ketAbra 0)ᴴ

/-- The entries of the projector on `|A⟩`. -/
theorem projA_apply (a b : F2) : projA a b = magicAmp a * star (magicAmp b) := by
  rw [projA, Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [ketAbra]
  · intro c _ hc
    simp [ketAbra, hc]
  · exact fun h => absurd (mem_univ _) h

/-- The projector on `|A⟩`, read on one logical qubit, fixes `|A⟩`. -/
theorem projA_mulVec :
    projA.submatrix eF.symm eF.symm *ᵥ (fun x : Fin 1 → F2 => magicAmp (x 0)) =
      fun x => magicAmp (x 0) := by
  funext x
  rw [mulVec, dotProduct, ← eF.sum_comp]
  have he : ∀ a : F2, eF.symm (eF a) = a := eF.symm_apply_apply
  have he0 : ∀ a : F2, eF a 0 = a := fun a => he a
  simp only [submatrix_apply, he, he0, projA_apply]
  rw [Fintype.sum_eq_add (0 : F2) 1 (by decide) (fun c hc => absurd (F2.eq_zero_or_eq_one c) (by
    tauto))]
  have hx : eF.symm x = x 0 := rfl
  rw [hx]
  linear_combination (magicAmp (x 0)) * magicAmp_norm


/-- An operator fixing the logical magic state with zero syndrome fixes, after the decoding
unitary, the encoded magic state. -/
theorem conj_mulVec_magV {K : Matrix ((Fin 1 → F2) × (κS → F2)) ((Fin 1 → F2) × (κS → F2)) ℂ}
    (hK : K *ᵥ magL = magL) :
    (DepthOne.sCode.Dᴴ * K * DepthOne.sCode.D) *ᵥ magV = magV := by
  have h : (DepthOne.sCode.Dᴴ * K * DepthOne.sCode.D) *ᵥ (DepthOne.sCode.Dᴴ *ᵥ magL) =
      DepthOne.sCode.Dᴴ *ᵥ magL := by
    rw [mulVec_mulVec, Matrix.mul_assoc (DepthOne.sCode.Dᴴ * K), DepthOne.sCode.D_unitary,
      Matrix.mul_one, ← mulVec_mulVec, hK]
  rw [embed_mulVec_magL, mulVec_smul] at h
  exact smul_right_injective _ sZero_vec_ne_zero h

/-- The logical magic state with zero syndrome is a product vector. -/
theorem magL_eq : magL = fun p => (fun x : Fin 1 → F2 => magicAmp (x 0)) p.1 *
    (Pi.single 0 1 : (κS → F2) → ℂ) p.2 := rfl

/-- The logical projector on `|A⟩` fixes the encoded magic state. -/
theorem phiL_projA_mulVec_magV :
    phiL (projA.submatrix eF.symm eF.symm) *ᵥ magV = magV := by
  refine conj_mulVec_magV ?_
  rw [magL_eq]
  refine (kron_mulVec_prod (projA.submatrix eF.symm eF.symm)
    (1 : Matrix (κS → F2) (κS → F2) ℂ) (fun x : Fin 1 → F2 => magicAmp (x 0))
    (Pi.single 0 1)).trans ?_
  rw [projA_mulVec, one_mulVec]

/-- Every filter of the Steane code fixes the encoded magic state. -/
theorem phiF_mulVec_magV (s : ℕ) : phiF s *ᵥ magV = magV := by
  refine conj_mulVec_magV ?_
  rw [magL_eq]
  refine (kron_mulVec_prod (1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) (DepthOne.sCode.filt s)
    (fun x : Fin 1 → F2 => magicAmp (x 0)) (Pi.single 0 1)).trans ?_
  rw [one_mulVec]
  have h := DepthOne.sCode.filt_zero s
  change DepthOne.sCode.filt s *ᵥ Pi.single 0 1 = Pi.single 0 1 at h
  rw [h]


section RawD

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Eb : Type}

omit [Fintype Q] in
/-- The data qubits of `q` in the coordinates `regE` along the data block. -/
theorem regE_fst_ιD (q : Q) (v : Fin 7 → F2) (u : (Compl (ιD q) → F2) × (Q × MQ → Eb))
    (i : Fin 7) : (regE (ιD_injective q) Eb (v, u)).1 (q, dq i) = v i :=
  glueE_inl (eSplit (ιD_injective q)) v u.1 i

omit [Fintype Q] in
/-- The qubits outside the data block of `q` in the coordinates `regE` along the data block. -/
theorem regE_fst_complD (q : Q) (v : Fin 7 → F2) (u : (Compl (ιD q) → F2) × (Q × MQ → Eb))
    (g : Compl (ιD q)) : (regE (ιD_injective q) Eb (v, u)).1 g.val = u.1 g :=
  glueE_inr (eSplit (ιD_injective q)) v u.1 g

omit [Fintype Q] in
/-- Two configurations in the coordinates `regE` along the data block of `q` agree off the data
qubits exactly when their remaining coordinates agree. -/
theorem restEq_regE_ιD_iff (q : Q) (v w : Fin 7 → F2)
    (u u' : (Compl (ιD q) → F2) × (Q × MQ → Eb)) :
    RestEq q (regE (ιD_injective q) Eb (v, u)) (regE (ιD_injective q) Eb (w, u')) ↔ u = u' := by
  constructor
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun g => ?_) h2
    have := h1 g.val fun i h => g.property i h.symm
    rwa [regE_fst_complD, regE_fst_complD] at this
  · rintro rfl
    refine ⟨fun x hx => ?_, rfl⟩
    have := regE_fst_complD q v u ⟨x, fun i h => hx i h.symm⟩
    have h' := regE_fst_complD q w u ⟨x, fun i h => hx i h.symm⟩
    exact this.trans h'.symm

set_option synthInstance.maxSize 1024 in
/-- An operator on the data qubits of `q` in the coordinates `regE` along the data block is
that operator tensored with the identity. -/
theorem rawOp_submatrix_regE_ιD [DecidableEq Eb] (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (q : Q) :
    (rawOp (Eb := Eb) Φ q).submatrix (regE (ιD_injective q) Eb) (regE (ιD_injective q) Eb) =
      Φ ⊗ₖ (1 : Matrix ((Compl (ιD q) → F2) × (Q × MQ → Eb))
        ((Compl (ιD q) → F2) × (Q × MQ → Eb)) ℂ) := by
  ext ⟨v, u⟩ ⟨w, u'⟩
  have hdat : ∀ (v : Fin 7 → F2) (u : (Compl (ιD q) → F2) × (Q × MQ → Eb)),
      (fun i => (regE (ιD_injective q) Eb (v, u)).1 (q, dq i)) = v :=
    fun v u => funext fun i => regE_fst_ιD q v u i
  rw [submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  unfold rawOp
  rw [hdat, hdat]
  simp only [restEq_regE_ιD_iff]
  by_cases h : u = u'
  · simp [h]
  · simp [h]

set_option synthInstance.maxSize 1024 in
/-- **From the slices to a raw operator**: an operator `Φ` on the data qubits of `q` fixing `P`
fixes every raw operator whose slices along the data block of `q` have their columns in `P`. -/
theorem rawOp_mul_eq_of_mem_colSub_ιD [Fintype Eb]
    {Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} (q : Q)
    {P : Submodule ℂ ((Fin 7 → F2) → ℂ)} (hΦ : ∀ v ∈ P, Φ *ᵥ v = v)
    {N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ}
    (h : ∀ u u' : (Compl (ιD q) → F2) × (Q × MQ → Eb),
      esl u u' (N.submatrix (regE (ιD_injective q) Eb) (regE (ιD_injective q) Eb)) ∈
        colSub P) :
    rawOp (Eb := Eb) Φ q * N = N := by
  classical
  set ψ := regE (ιD_injective q) Eb
  have key : (rawOp Φ q * N).submatrix ψ ψ = N.submatrix ψ ψ := by
    rw [← submatrix_mul_equiv (rawOp Φ q) N ψ ψ ψ, rawOp_submatrix_regE_ιD]
    refine esl_ext fun u u' => ?_
    rw [esl_kron_one_mul]
    exact mul_eq_of_mem_colSub hΦ (h u u')
  have h2 := congrArg (fun M => M.submatrix ψ.symm ψ.symm) key
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h2

end RawD


/-- A multiple of `|Ā⟩⟨x|` has its columns in the span of `|Ā⟩`. -/
theorem smul_ketBra_mem_colSub (c : ℂ) (x : Fin 7 → F2) :
    c • SteaneCh.colOp magV x ∈ colSub (Submodule.span ℂ {magV}) := by
  intro d'
  refine Submodule.mem_span_singleton.2 ⟨if d' = x then c else 0, funext fun d => ?_⟩
  by_cases h : d' = x <;> simp [SteaneCh.colOp, h]

/-- The slices of a Kraus operator of a placed gadget lie in the span of the paths of the gadget
through its fault-free and faulty locations. -/
theorem placedReal_esl_mem {Q R : Type} [Fintype Q] [DecidableEq Q] {Q' : Type} [Fintype Q']
    [DecidableEq Q'] {op : ℕ → QOp Q R} {N : ℕ} {ι : Q → Q'} {hι : Function.Injective ι}
    {Mr Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ}
    (P : PlacedReal op N hι Mr Eb F) (mr : Mr) (p : (P.gad.fam mr).idx)
    (u u' : (Compl ι → F2) × (Q' → Eb)) :
    esl u u' ((((P.gad.fam mr).op p)).submatrix (regE hι Eb) (regE hι Eb)) ∈
      Submodule.span ℂ (pathSet (mLocSet op F) N (P.rd mr) (P.rd (P.gad.nxt mr p))) := by
  have h := fun mr => P.toE.esl_mem mr
  rw [P.toE_gad] at h
  exact h mr p u u'

/-- **The fault-free injection encoder in a realization**: every slice of a Kraus operator of the
placed encoder, without fault, has its columns in the span of `|Ā⟩`. -/
theorem cmInj_mem_placed {Q' : Type} [Fintype Q'] [DecidableEq Q'] {ι : Fin 7 → Q'}
    {hι : Function.Injective ι} {R Mr Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ}
    (P : PlacedReal (injOp : ℕ → QOp (Fin 7) R) 21 hι Mr Eb F) (hF : ∀ m < 21, m ∉ F)
    (mr : Mr) (p : (P.gad.fam mr).idx) (u u' : (Compl ι → F2) × (Q' → Eb)) :
    esl u u' ((((P.gad.fam mr).op p)).submatrix (regE hι Eb) (regE hι Eb)) ∈
      colSub (Submodule.span ℂ {magV}) := by
  refine Submodule.span_le.2 ?_ (placedReal_esl_mem P mr p u u')
  rintro _ ⟨rs, Y, -, -, hY, rfl⟩
  obtain ⟨x, hx⟩ := injGad_eq rs Y fun t ht => by
    obtain ⟨o, -, ho⟩ := mLocSet_good (hY t ht) (hF t ht)
    exact ⟨o, ho⟩
  rw [SetLike.mem_coe, hx]
  exact smul_ketBra_mem_colSub encK x


/-- The injection encoder reads no memory. -/
theorem iK_lens {Q : Type} [DecidableEq Q] (q : Q) (l : ℕ) :
    LensOK (ιD q) (fun _ => ()) (injOp l : QOp (Fin 7) Unit) :=
  fun _ _ _ _ _ => rfl

namespace QSpec

section InjStretch

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}

/-- **The injection encoder inside every realization of the compiled circuit**: without fault in
the 21 encoder locations of an injection on `q`, every slice of a Kraus operator of that stretch
along the data block of `q` has its columns in the span of `|Ā⟩`. -/
theorem inj_mem (r : A.compile.circuit.LocalRealization A.compile.blk Eb F') {j : Fin (n + 2)}
    {q : Q} (hk : A.kind j = .inj q) (hF : ∀ m < 21, m ∉ A.stretchFaults F' j 0 21)
    (mr : r.Mr) (p : ((CKFam.chain r.toRealization.locN (A.off j) 21).fam mr).idx)
    (u u' : (Compl (ιD q) → F2) × (Q × MQ → Eb)) :
    esl u u' ((((CKFam.chain r.toRealization.locN (A.off j) 21).fam mr).op p).submatrix
      (regE (ιD_injective q) Eb) (regE (ιD_injective q) Eb)) ∈
      colSub (Submodule.span ℂ {magV}) := by
  have hk' : ∀ l < 21, A.compile.kind ((fun l => A.segLoc j (0 + l)) (0 + l)) =
      conv (ιD q) (fun _ => ()) (injOp l : QOp (Fin 7) Unit) := fun l hl => by
    have h1 : 0 + (0 + l) < (A.kind j).len := by rw [hk]; simp only [QK.len]; omega
    simp only
    rw [kind_segLoc A h1, hk, segOp_inj, segInj, ite_eq_left (by omega)]
    simp only [Nat.zero_add]
    rfl
  have hP := A.placedOf_gad r (injOp : ℕ → QOp (Fin 7) Unit) 21 (ιD_injective q) (fun _ => ())
    (fun l => A.segLoc j (0 + l)) hk' (fun l _ => iK_lens q l) (A.off j) fun l hl => by
      rw [segLoc_val A (by rw [hk]; simp only [QK.len]; omega)]
      omega
  have key : ∀ (K : CKFam ((Q × MQ → F2) × (Q × MQ → Eb)) r.Mr)
      (_ : (A.placedOf r (injOp : ℕ → QOp (Fin 7) Unit) 21 (ιD_injective q) (fun _ => ())
        (fun l => A.segLoc j (0 + l)) hk' (fun l _ => iK_lens q l)).gad = K)
      (p : (K.fam mr).idx),
      esl u u' (((K.fam mr).op p).submatrix (regE (ιD_injective q) Eb)
          (regE (ιD_injective q) Eb)) ∈ colSub (Submodule.span ℂ {magV}) := by
    rintro K rfl p
    exact cmInj_mem_placed (A.placedOf r (injOp : ℕ → QOp (Fin 7) Unit) 21 (ιD_injective q)
      (fun _ => ()) (fun l => A.segLoc j (0 + l)) hk' (fun l _ => iK_lens q l))
      (F := filtF (fun l => A.segLoc j (0 + l)) F' 21) hF mr p u u'
  exact key _ hP p

/-- An operator fixing `|Ā⟩` fixes its span. -/
theorem mem_span_magV_fix {Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} (h : Φ *ᵥ magV = magV) :
    ∀ v ∈ Submodule.span ℂ {magV}, Φ *ᵥ v = v := by
  intro v hv
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [mulVec_smul, h]

/-- **The output of a fault-free injection encoder, in decoded coordinates**: whatever the input,
every Kraus operator of the encoder of an injection on `q` outputs the logical `|A⟩` on `q` with
a syndrome of `q` passing the `0`-filter. -/
theorem inj_decoded (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') (e₀ : EM Eb)
    {j : Fin (n + 2)} {q : Q} (hk : A.kind j = .inj q)
    (hF : ∀ m < 21, m ∉ A.stretchFaults F' j 0 21) {L : List (Fin (A.nc + 2))}
    (hL : L = finRng (A.nc + 2) (A.off j) 21) (m : Q × MQ → F2)
    (p : A.compile.PathIdx r.toViewRealization L) :
    (place1 q projA ⊗ₖ place1 q ((cB Eb e₀).filt 0)) *
        (Wd Q e₀ * A.compile.pathOp r.toViewRealization L m p * (Wd Q e₀)ᴴ) =
      Wd Q e₀ * A.compile.pathOp r.toViewRealization L m p * (Wd Q e₀)ᴴ := by
  have hbd : A.off j + 21 ≤ A.nc + 2 := by
    have := A.off_add_len_le_nc j
    rw [hk] at this
    simp only [QK.len] at this
    omega
  obtain ⟨p', e1, -⟩ := A.pathOp_finRng r (A.off j) 21 hbd L hL m p
  rw [e1]
  have hv := A.inj_mem r.toLocal hk hF m p'
  have hLog : rawOp (phiL (projA.submatrix eF.symm eF.symm)) q *
      ((CKFam.chain r.toLocal.toRealization.locN (A.off j) 21).fam m).op p' =
      ((CKFam.chain r.toLocal.toRealization.locN (A.off j) 21).fam m).op p' :=
    rawOp_mul_eq_of_mem_colSub_ιD q (mem_span_magV_fix phiL_projA_mulVec_magV) hv
  have hFl : rawFilt 0 q *
      ((CKFam.chain r.toLocal.toRealization.locN (A.off j) 21).fam m).op p' =
      ((CKFam.chain r.toLocal.toRealization.locN (A.off j) 21).fam m).op p' :=
    rawOp_mul_eq_of_mem_colSub_ιD q (mem_span_magV_fix (phiF_mulVec_magV 0)) hv
  have hsplit : place1 q projA ⊗ₖ place1 q ((cB Eb e₀).filt 0) =
      (place1 q projA ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt 0)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hsplit, Matrix.mul_assoc, mul_Wd_conj_eq_of_raw e₀ (Wd_filt_eq e₀ _ q) hFl,
    mul_Wd_conj_eq_of_raw e₀ (Wd_log_eq e₀ q projA) hLog]

end InjStretch

end QSpec

/-- The first seven locations of the injection encoder: the injection on qubit `1` and resets on
the others. -/
theorem iK_of_lt_seven {Q : Type} (q : Q) (i : Fin 7) :
    iK q i.val = if i = 1 then .inj (q, dq i) else .prep (q, dq i) := by
  fin_cases i <;> rfl

/-- The gate of an injection is `|A⟩⟨o|` for its recorded outcome `o`. -/
theorem gate_inj_eq {X : Type} [Fintype X] [DecidableEq X] {x : X} :
    ∀ b : QK X, b = .inj x → ∀ (m : X → F2) (o : b.op.O),
      b.op.gate m o = place1 x (ketAbra (outBit b o))
  | _, rfl, _, _ => rfl

/-- The gate of an injection does not depend on the memory. -/
theorem gate_inj_const {X : Type} [Fintype X] [DecidableEq X] {x : X} :
    ∀ b : QK X, b = .inj x → ∀ m m' : X → F2, b.op.gate m = b.op.gate m'
  | _, rfl, _, _ => rfl

/-- `|A⟩⟨c|` is supported on column `c`. -/
theorem colSupp_ketAbra (c : F2) : ColSupp (ketAbra c * 1) c := fun z z' hz => by
  rw [Matrix.mul_one, ketAbra, of_apply] at hz
  split_ifs at hz with h
  · exact h
  · exact absurd rfl hz

/-- The adjoint of `|A⟩⟨0|` has its range in `|0⟩`. -/
theorem hZ_mul_ketAbra_conj : hZ 0 * (ketAbra 0)ᴴ = (ketAbra 0)ᴴ := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, ketAbra, hZ, Matrix.of_apply, F2.sum_eq]
  by_cases ha : a = 0
  · subst ha
    simp
  · simp [ha]

/-- `|A⟩⟨0|` times the matrix unit `|0⟩⟨x|` is `|A⟩⟨x|`. -/
theorem ketAbra_mul_single (x : F2) : ketAbra 0 * Matrix.single 0 x (1 : ℂ) = ketAbra x := by
  ext a b
  simp only [Matrix.mul_apply, ketAbra, of_apply, Matrix.single_apply, F2.sum_eq]
  by_cases hb : b = x
  · subst hb
    simp
  · simp [hb, Ne.symm hb]

/-- The projector on `|A⟩` is idempotent. -/
theorem projA_mul_self : projA * projA = projA := by
  have h : ketAbra 0 * ((ketAbra 0)ᴴ * ketAbra 0) = ketAbra 0 := by
    rw [ketAbra_conj_mul]
    ext a b
    simp only [Matrix.mul_diagonal, ketAbra, of_apply]
    by_cases hb : b = 0 <;> simp [hb]
  rw [projA, Matrix.mul_assoc, ← Matrix.mul_assoc (ketAbra 0)ᴴ, ← Matrix.mul_assoc, h]

set_option synthInstance.maxSize 256 in
/-- **The rank-one step of an injection rectangle**: a block-local decoded operator `G` on the
block `q` whose output is the logical `|A⟩` on `q` and passes the `f`-filter, and which, on the
inputs passing the `s`-filter, reads the logical value `x`, is `|A⟩⟨x| ⊗ A₀` on those inputs,
and its output there passes every filter `t ≥ f`. -/
theorem rank_one_inj {Q Eb : Type} [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb]
    (e₀ : EM Eb) {q : Q} {x : F2} {s f : ℕ}
    {G : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ} (hG : IsBlockLocal G {q})
    (hout : (place1 q projA ⊗ₖ place1 q ((cB Eb e₀).filt f)) * G = G)
    (hin : G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
        (place1 q (hZ x) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) =
      G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s))) :
    (∃ A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) =
        place1 q (ketAbra x) ⊗ₖ A0) ∧
    ∀ t, f ≤ t → ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt t)) *
      (G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s))) =
      G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) := by
  have hloc : IsBlockLocal (G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ
      place1 q ((cB Eb e₀).filt s))) {q} :=
    hG.mul (isBlockLocal_kronecker (Matrix.isSupportedOn_one _) (isSupportedOn_place1 q _))
  have hPG : (place1 q projA ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) * G = G := by
    conv_lhs => rw [← hout]
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, place1_mul, projA_mul_self]
    exact hout
  have hK : IsBlockLocal ((place1 q (ketAbra 0)ᴴ ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) *
      (G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)))) {q} :=
    (isBlockLocal_kronecker (isSupportedOn_place1 q _) (Matrix.isSupportedOn_one _)).mul hloc
  obtain ⟨A0, hA0⟩ := eq_single_kronecker_of_proj hK
    (by rw [← Matrix.mul_assoc, ← mul_kronecker_mul, place1_mul, hZ_mul_ketAbra_conj,
      Matrix.mul_one]) (by rw [Matrix.mul_assoc, hin])
  refine ⟨⟨A0, ?_⟩, fun t ht => ?_⟩
  · have hM : G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) =
        (place1 q (ketAbra 0) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) *
          ((place1 q (ketAbra 0)ᴴ ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) *
            (G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)))) := by
      rw [← Matrix.mul_assoc, ← mul_kronecker_mul, place1_mul, Matrix.mul_one, ← projA,
        ← Matrix.mul_assoc, hPG]
    rw [hM, hA0, ← mul_kronecker_mul, place1_mul, ketAbra_mul_single, Matrix.one_mul]
  · conv_lhs => rw [← hout]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, place1_mul,
      (cB Eb e₀).filt_mono _ _ ht, hout]

namespace QSpec

section InjCols

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')

/-- The locations of the segment of an injection on `q` at the offsets `0, …, 6` reset or inject
the data qubits of `q`. -/
theorem kind_segLoc_inj_col {j : Fin (n + 2)} {q : Q} (hk : A.kind j = .inj q) (i : Fin 7) :
    A.compile.kind (A.segLoc j i.val) = .prep (q, dq i) ∨
      A.compile.kind (A.segLoc j i.val) = .inj (q, dq i) := by
  have hlen : i.val < (A.kind j).len := by rw [hk]; simp only [QK.len]; omega
  rw [kind_segLoc A hlen, hk, segOp_inj, segInj, ite_eq_left (by omega)]
  change conv (ιD q) (fun _ => ()) (injOp i.val : QOp (Fin 7) Unit) = _ ∨ _
  rw [← iK, iK_of_lt_seven]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **The first seven columns of an injection read a bit fixed by the Kraus indices**: as
`readCols_prep`, the seventh column being the injection on qubit `1`. -/
theorem readCols_inj (e₀ : EM Eb) {j : Fin (n + 2)} {q : Q} (hlen : 7 ≤ (A.kind j).len)
    (hkind : ∀ i : Fin 7, A.compile.kind (A.segLoc j i.val) = .prep (q, dq i) ∨
      A.compile.kind (A.segLoc j i.val) = .inj (q, dq i)) {s : ℕ}
    (hs : s + (A.stretchFaults F' j 0 7).card ≤ 1)
    (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j) 7)) :
    ∃ x : F2, ∀ m : Q × MQ → F2,
      Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p *
          (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) =
        Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p *
          (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
          (place1 q (hZ x) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) := by
  have hs' : s + (A.colF F' j).card ≤ 1 := by rw [A.card_colF]; exact hs
  have hle := A.off_add_len_le_nc j
  refine Exists.elim (A.dsl_readPrep r (A.off j) q 1 (A.colF F' j)
    (fun y k => outBit (A.compile.kind y) (r.outc y ((A.compile.kind y).op.gate 0) k))
    (fun i y hy m' k => ?_) 7 le_rfl (by omega) _ rfl p) fun w hw => ⟨decodeBit w, fun m => ?_⟩
  swap
  · apply decoded_of_raw e₀ q s
    rw [hZ_submatrix_eF]
    exact raw_of_slices q _ _ fun u u' => mul_place1_of_mem_span q 1 w (A.colF F' j) _ _
      (fun W hW => piKron_mul_phiF_eq hs' fun i hi z z' hz =>
        hW i hi z z' (by rwa [Matrix.mul_one])) (hw m u u')
  have hseg := A.segLoc_eq_of_val hlen i y hy
  have hk : A.compile.kind y = .prep (q, dq i) ∨ A.compile.kind y = .inj (q, dq i) := by
    rw [hseg]; exact hkind i
  rcases hk with hk | hk
  · refine ⟨Matrix.IsSupportedOn.mono (r.loc_local y m' k)
      (supp_col_single q i (b := A.compile.kind y) (by rw [hk]; rfl)), fun hi => ?_⟩
    rw [gate_prep_const _ hk m' 0]
    obtain ⟨Aop, hAop, -⟩ := r.ideal y (hseg ▸ A.colF_notMem hi) 0
    exact ⟨_, Aop k, (hAop k).trans (congrArg (· ⊗ₖ Aop k) (gate_prep_eq _ hk 0 _)),
      colSupp_ket0bra _⟩
  · refine ⟨Matrix.IsSupportedOn.mono (r.loc_local y m' k)
      (supp_col_single q i (b := A.compile.kind y) (by rw [hk]; rfl)), fun hi => ?_⟩
    rw [gate_inj_const _ hk m' 0]
    obtain ⟨Aop, hAop, -⟩ := r.ideal y (hseg ▸ A.colF_notMem hi) 0
    exact ⟨_, Aop k, (hAop k).trans (congrArg (· ⊗ₖ Aop k) (gate_inj_eq _ hk 0 _)),
      colSupp_ketAbra _⟩

/-- **The first seven columns of an injection at the head of a longer path**: as
`readCols_prep_append`. -/
theorem readCols_inj_append (e₀ : EM Eb) {j : Fin (n + 2)} {q : Q} (hlen : 7 ≤ (A.kind j).len)
    (hkind : ∀ i : Fin 7, A.compile.kind (A.segLoc j i.val) = .prep (q, dq i) ∨
      A.compile.kind (A.segLoc j i.val) = .inj (q, dq i)) {s : ℕ}
    (hs : s + (A.stretchFaults F' j 0 7).card ≤ 1) {L rest : List (Fin (A.nc + 2))}
    (hL : L = finRng (A.nc + 2) (A.off j) 7 ++ rest) (p : A.compile.PathIdx r.toViewRealization L) :
    ∃ x : F2, ∀ m : Q × MQ → F2,
      Wd Q e₀ * A.compile.pathOp r.toViewRealization L m p * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
          (place1 q (hZ x) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) =
        Wd Q e₀ * A.compile.pathOp r.toViewRealization L m p * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) := by
  subst hL
  obtain ⟨pa, pb, hab⟩ := A.compile.pathOp_append r.toViewRealization _ _ p
  obtain ⟨x, hx⟩ := A.readCols_inj r e₀ hlen hkind hs pa
  refine ⟨x, fun m => ?_⟩
  rw [(hab m).1, Wd_conj_mul, Matrix.mul_assoc (Wd Q e₀ * _ * _),
    Matrix.mul_assoc (Wd Q e₀ * _ * _), ← hx m]

end InjCols

end QSpec

end InjGadget

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)

instance (a : QK Q) : Decidable a.IsInj := by
  cases a <;> simp only [QK.IsInj] <;> infer_instance

/-- The fragile gadget locations: the `21` encoder locations of an injection. -/
def fragSites (j : Fin (n + 2)) : Finset (Fin 459) :=
  if (A.kind j).IsInj then univ.filter fun a => a.val < 21 else ∅

/-- The kind of a location for the two rates: `true` for an injection. -/
def injKind (j : Fin (n + 2)) : Bool := decide (A.kind j).IsInj

/-- The bad locations with injections: those of Procedure 14.1, and the injections with a
faulty encoder location. -/
noncomputable def badSetI (F' : Finset (Fin (A.nc + 2))) : Finset (Fin (n + 2)) :=
  A.badSet F' ∪ fragBad A.siteE A.fragSites F'

/-- The correctness of the good rectangles, injections included. -/
def RectsOKI : Prop :=
  ∀ (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb) (F' : Finset (Fin (A.nc + 2)))
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') (j : Fin (n + 2)),
    j ∉ A.badSetI F' → ∃ G : CMCircuit.GoodLoc (A.decRect e₀ r (A.procCut F')) j,
      G.Pf = (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)

/-- An injection outside the bad locations has no faulty encoder location. -/
theorem notMem_stretchFaults_inj {F' : Finset (Fin (A.nc + 2))} {j : Fin (n + 2)}
    (hj : j ∉ A.badSetI F') {q : Q}
    (hk : A.kind j = .inj q) : ∀ m < 21, m ∉ A.stretchFaults F' j 0 21 := by
  intro l hl hmem
  simp only [stretchFaults, filtF, mem_filter, mem_range] at hmem
  refine hj (Finset.mem_union_right _ ?_)
  simp only [fragBad, mem_filter, mem_univ, true_and]
  have hlt : l < (A.kind j).len := by rw [hk]; simp only [QK.len]; omega
  have hloc : A.locEq.symm (A.segLoc j (0 + l)) = ⟨j, ⟨l, hlt⟩⟩ := by
    rw [segLoc, Equiv.symm_apply_apply]
    congr 2
    omega
  refine ⟨⟨l, by omega⟩, ?_, Finset.mem_map.2 ⟨_, hmem.2, ?_⟩⟩
  · rw [fragSites, ite_eq_left (by rw [hk]; trivial)]
    simpa using hl
  · change A.siteOf (A.locEq.symm _).1 (A.locEq.symm _).2 = _
    rw [hloc]
    simp only [siteOf]
    refine dite_eq_right fun ⟨x, hx, _⟩ => ?_
    rw [ecPos_of_lt_gLen _ (by rw [hk]; exact hl)] at hx
    cases hx

set_option synthInstance.maxSize 256 in
/-- **The rectangle of an injection** without encoder fault and with at most one fault in its
extended rectangle: decoded, it is the ideal injection on the simulated qubit. -/
theorem rect_inj {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') (e₀ : EM Eb)
    {j : Fin (n + 2)} (hj : j ∉ A.badSetI F') {q : Q} (hk : A.kind j = .inj q) (d : Q → F2)
    (p : (A.decRect e₀ r (A.procCut F')).P j) :
    ∃ (x : F2) (A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ),
      (A.decRect e₀ r (A.procCut F')).op j d p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        place1 q (ketAbra x) ⊗ₖ A' := by
  have hj' : j ∉ A.badSet F' := fun h => hj (Finset.mem_union_left _ h)
  have hF := A.notMem_stretchFaults_inj hj hk
  have hblk : A.blk j = {q} := by rw [blk, hk]; rfl
  have hg : gLen (A.kind j) = 21 := by rw [hk]; rfl
  have hlen : (A.kind j).len = 247 := by rw [hk]; rfl
  have h0 : A.stretchFaults F' j 0 21 = ∅ :=
    Finset.eq_empty_of_forall_notMem fun m hm =>
      hF m (Finset.mem_range.1 (Finset.mem_filter.1 hm).1) hm
  have hcard : (A.stretchFaults F' j 0 (gLen (A.kind j))).card = 0 := by
    rw [hg, h0, Finset.card_empty]
  have hbud := A.budget_gad F' hj'
  rw [hblk, Finset.sum_singleton, hcard] at hbud
  have hPin : (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j) =
      (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt (A.sLead F' j q)) := by
    rw [hblk, gFilt_singleton]
  obtain ⟨p1, -, hcomp⟩ := A.rect_of_gad e₀ r hj' d p
  rw [hPin] at hcomp
  rw [hPin]
  have hout := A.inj_decoded r e₀ hk hF
    (L := finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (by rw [hg]) (canon d) p1
  have hGloc : IsBlockLocal (Wd Q e₀ * A.compile.pathOp r.toViewRealization
      (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ) {q} := by
    refine isBlockLocal_Wd_conj e₀ (A.compile.isBlockLocal_pathOp r _ _ (fun y hy => ?_) _ p1)
    rw [hg] at hy
    obtain ⟨l, hl, rfl⟩ := A.segLoc_of_mem (s := 0) (by simpa using hy) (by omega)
    intro z hz
    rw [blk, kind_segLoc A (by omega), hk, segOp_inj, segInj, ite_eq_left (by omega)] at hz
    simp [iK_supp q (0 + l) z hz]
  have hs7 : A.sLead F' j q + (A.stretchFaults F' j 0 7).card ≤ 1 := by
    have h7 : A.stretchFaults F' j 0 7 = ∅ :=
      Finset.subset_empty.1 (h0 ▸ A.stretchFaults_mono j 0 (by omega : 7 ≤ 21))
    rw [h7, Finset.card_empty]
    omega
  obtain ⟨x, hx⟩ := A.readCols_inj_append r e₀ (by omega : 7 ≤ (A.kind j).len)
    (A.kind_segLoc_inj_col hk) hs7 (by rw [hg]; exact finRng_add 7 14) p1
  obtain ⟨⟨A0, hA0⟩, hP⟩ := rank_one_inj e₀ hGloc hout (hx (canon d))
  refine ⟨x, hcomp _ A0 hA0 fun b hb => ?_⟩
  rw [hblk, Finset.mem_singleton] at hb
  subst hb
  rw [hblk, Finset.sum_singleton]
  exact hP _ (Nat.zero_le _)

/-- **The relabelling of an injection by the bit it finds**: a location equal to the injection
on `q` has, for every bit `x`, an outcome whose gate is `|A⟩⟨x|` on `q` and whose memory update
is that of any other outcome. -/
theorem exists_inj_label {q : Q} :
    ∀ b : QK Q, b = .inj q → ∃ e : F2 → b.op.O, ∀ (m : Q → F2) (x : F2),
      b.op.gate m (e x) = place1 q (ketAbra x) ∧ ∀ o, b.op.upd m (e x) = b.op.upd m o
  | _, rfl => ⟨id, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩


set_option synthInstance.maxSize 256 in
open CMCircuitRelabel in
/-- **A correct good rectangle from Kraus-level correctness with relabelled outcomes**, at one
realization: if every Kraus operator of the decoded rectangle of `j` acts on the inputs passing
the leading-EC filters as the ideal Kraus operator of some outcome (with the memory update of the
rectangle's outcome) times a syndrome operator, the rectangle of `j` is a correct good
rectangle. -/
theorem exists_goodLoc_of_kraus {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb)
    {F' : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') (j : Fin (n + 2))
    (lab' : (A.decRect e₀ r (A.procCut F')).P j → A.circuit.O j)
    (hlab : ∀ d p, A.circuit.upd j d (lab' p) =
      A.circuit.upd j d ((A.decRect e₀ r (A.procCut F')).lab j p))
    (hK : ∀ d p, ∃ Aop : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      (A.decRect e₀ r (A.procCut F')).op j d p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        A.circuit.gate j d (lab' p) ⊗ₖ Aop) :
    ∃ G : CMCircuit.GoodLoc (A.decRect e₀ r (A.procCut F')) j,
      G.Pf = (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j) := by
  choose Aop hAop using hK
  refine ⟨goodLoc_of_relab (A.decRect e₀ r (A.procCut F')) j lab' hlab
    (CMCircuit.goodLoc_ofKraus (R := relab (A.decRect e₀ r (A.procCut F')) j lab') (j := j)
    (P := (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) (A := Aop) A.gateLocal
    ((cB Eb e₀).gFilt_isHermitian _ _) ((cB Eb e₀).gFilt_mul_self _ _)
    (Matrix.isSupportedOn_piKron_ite _ _) fun m p => ?_), rfl⟩
  erw [hAop m p, relab_lab]

/-- **Theorem 14.1 for the tower with injections**: every location outside `badSetI` has a
correct rectangle. -/
theorem rectsOKI : A.RectsOKI := by
  intro Eb _ _ e₀ F' r j hj
  have hj' : j ∉ A.badSet F' := fun h => hj (Finset.mem_union_left _ h)
  cases hk : A.kind j with
  | prep q => exact A.rectsOKAt_prep j ⟨q, hk⟩ Eb e₀ F' r hj'
  | measZ q => exact A.rectsOKAt_measZ j ⟨q, hk⟩ Eb e₀ F' r hj'
  | measX q => exact A.rectsOKAt_measX j ⟨q, hk⟩ Eb e₀ F' r hj'
  | had q => exact A.rectsOKAt_of_isUnitary (by rw [hk]; trivial) Eb e₀ F' r hj'
  | cx q q' => exact A.rectsOKAt_of_isUnitary (by rw [hk]; trivial) Eb e₀ F' r hj'
  | pauli q f => exact A.rectsOKAt_of_isUnitary (by rw [hk]; trivial) Eb e₀ F' r hj'
  | phase q f => exact A.rectsOKAt_of_isUnitary (by rw [hk]; trivial) Eb e₀ F' r hj'
  | inj q =>
    obtain ⟨e, he⟩ := exists_inj_label (A.kind j) hk
    choose x A' hA' using fun p => A.rect_inj r e₀ hj hk 0 p
    refine A.exists_goodLoc_of_kraus e₀ r j (fun p => e (x p)) (fun d p => (he d (x p)).2 _)
      fun d p => ⟨A' p, ?_⟩
    change _ = (A.kind j).op.gate d (e (x p)) ⊗ₖ A' p
    rw [(he d (x p)).1, congrFun ((A.decRect e₀ r (A.procCut F')).congr j d 0
      (gate_inj_const _ hk d 0)) p]
    exact hA' p

end QSpec

end MemTower

end HilbertMB

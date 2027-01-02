/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.EnvLayout
/-!
# A level with environment blocks: memory, input and readout

For a level compiled from gadgets and environment blocks `X` in the state `φ`
(`FTQCLean.FT.ExRec.SharedEnvironment.EnvLayout`), the compiled circuit with the physical systems of
the environment blocks is `C'.addEnv (X × W)` on the encoded state of the environment blocks. Its
memory is that of `C'`, so the memory fields of `SegLevel` are those of the level; its input
and readout are decoded block by block, the environment blocks with trivial syndromes.

## Main definitions

* `SegLevel.envC'`: the compiled circuit with the systems of the environment blocks.
* `CMCircuit.opathOfEnv`: the outcomes along a list of locations, read in the circuit without
  environment blocks.
* `SegLevel.envDlab`: the decoded outcome of a gadget; `SegLevel.envDlabF`: the same in the
  frames of the blocks of `B`.
* `SegLevel.envFr`, `SegLevel.envFrIn`, `SegLevel.envInP`: the frames of the blocks and the
  frame values marking their input, default on the environment blocks, and the projections
  passed by the input, the identity on the environment blocks.
* `SegLevel.envSyn0`: the syndromes of the encoded input, trivial on the environment blocks.
* `HilbertMB.envSplit`: the decoded registers of the blocks `B ⊕ X` split into those of `B` and
  of `X`; the \*-decoder of the level with environment blocks is the Kronecker product of the
  \*-decoders of the level and of the environment blocks (`SegLevel.gd_envEb`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.1, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : CMCircuit n (B → Lb) M Out) {X : Type} [Fintype X] [DecidableEq X]
  {φ : (X → Lb) → ℂ} {hφ : star φ ⬝ᵥ φ = 1}

/-- The outcomes along a list of locations of the circuit with environment blocks, as outcomes
of the circuit. -/
def opathOfEnv : ∀ l : List (Fin (n + 2)), (C.addEnv X φ hφ).OPath l → C.OPath l
  | [], _ => ()
  | _ :: l, o => (o.1, opathOfEnv l o.2)

/-- The outcomes along a list of locations, read along an equal list. -/
def opathCast {l l' : List (Fin (n + 2))} (h : l = l') (o : C.OPath l) : C.OPath l' :=
  h ▸ o

/-- The memory after a list of locations of the circuit with environment blocks is the memory
after the same locations of the circuit, with the same outcomes. -/
theorem runMem_addEnv : ∀ (l : List (Fin (n + 2))) (m : M) (o : (C.addEnv X φ hφ).OPath l),
    (C.addEnv X φ hφ).runMem l m o = C.runMem l m (C.opathOfEnv l o)
  | [], _, _ => rfl
  | _ :: l, _, o => runMem_addEnv l _ o.2

/-- The memory after the locations of a list does not change when the outcomes are read along
an equal list. -/
theorem runMem_opathCast {l l' : List (Fin (n + 2))} (h : l = l') (m : M) (o : C.OPath l) :
    C.runMem l' m (C.opathCast h o) = C.runMem l m o := by
  subst h
  rfl

/-- The input of the circuit with environment blocks is the input of the circuit next to the
state of the environment blocks. -/
theorem inState_addEnv :
    (C.addEnv X φ hφ).inState =
      sumKron (Z := fun _ => Lb) (W := fun _ => Lb) C.inState (vecMulVec φ (star φ)) := by
  ext σ τ
  simp only [CMCircuit.inState, CMCircuit.addEnv, CMCircuit.envInput, vecMulVec_apply,
    sumKron_apply, Pi.star_apply, star_mul', Function.comp_def]
  ring

/-- Two memories selecting the same instruments of the circuit along a list select the same
instruments of the circuit with environment blocks. -/
theorem sameGates_addEnv : ∀ (l : List (Fin (n + 2))) (m₁ m₂ : M)
    (o : (C.addEnv X φ hφ).OPath l),
    C.SameGates l m₁ m₂ (C.opathOfEnv l o) → (C.addEnv X φ hφ).SameGates l m₁ m₂ o
  | [], _, _, _, _ => trivial
  | _ :: l, _, _, o, h =>
    ⟨HilbertMB.addEnv_gate_eq_iff.mpr h.1, sameGates_addEnv l _ _ o.2 h.2⟩

/-- Two locations independent through the memory of the circuit are independent through the
memory of the circuit with environment blocks. -/
theorem memIndep_addEnv {x y : Fin (n + 2)} (h : C.MemIndep x y) :
    (C.addEnv X φ hφ).MemIndep x y := fun m =>
  ⟨fun o => HilbertMB.addEnv_gate_eq_iff.mpr ((h m).1 o),
    fun o => HilbertMB.addEnv_gate_eq_iff.mpr ((h m).2.1 o), (h m).2.2⟩

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip Compile

section Place

variable {B X Y : Type} [Fintype B] [Fintype X]

/-- A product of operators on the blocks `B ⊕ X` is the Kronecker product of the products on
the blocks of `B` and on the blocks of `X`. -/
theorem piKron_sum_elim (K : B ⊕ X → Matrix Y Y ℂ) :
    piKron K = sumKron (Z := fun _ => Y) (W := fun _ => Y) (piKron fun b => K (Sum.inl b))
      (piKron fun x => K (Sum.inr x)) := by
  ext σ τ
  simp only [piKron_apply, sumKron_apply, Fintype.prod_sum_type]

variable [DecidableEq B] [DecidableEq X] [DecidableEq Y]

/-- An operator on a block of `B` is, on the blocks `B ⊕ X`, its Kronecker product with the
identity on the blocks of `X`. -/
theorem place1_inl (b : B) (N : Matrix Y Y ℂ) :
    BlockCode.place1 (Sum.inl b : B ⊕ X) N =
      sumKron (Z := fun _ => Y) (W := fun _ => Y) (BlockCode.place1 b N) 1 := by
  rw [BlockCode.place1, piKron_sum_elim, BlockCode.place1,
    show (1 : Matrix (X → Y) (X → Y) ℂ) = piKron fun _ => 1 from piKron_one.symm]
  congr 2
  funext c
  simp [Function.update_apply]

/-- An operator on a block of `X` is, on the blocks `B ⊕ X`, the Kronecker product of the
identity on the blocks of `B` with it. -/
theorem place1_inr (x : X) (N : Matrix Y Y ℂ) :
    BlockCode.place1 (Sum.inr x : B ⊕ X) N =
      sumKron (Z := fun _ => Y) (W := fun _ => Y) 1 (BlockCode.place1 x N) := by
  rw [BlockCode.place1, piKron_sum_elim, BlockCode.place1,
    show (1 : Matrix (B → Y) (B → Y) ℂ) = piKron fun _ => 1 from piKron_one.symm]
  congr 2
  funext c
  simp [Function.update_apply]

end Place

/-- The decoded registers of the blocks `B ⊕ X`, split into those of the blocks of `B` and those
of the blocks of `X`. -/
def envSplit (B X Lb Rb : Type) :
    (B ⊕ X → Lb) × (B ⊕ X → Rb) ≃ ((B → Lb) × (B → Rb)) × ((X → Lb) × (X → Rb)) :=
  (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow B X Lb)
    (Equiv.sumArrowEquivProdArrow B X Rb)).trans (Equiv.prodProdProdComm _ _ _ _)

/-- **The \*-decoder of a register is an isometry.** -/
theorem conjTranspose_gd_mul_gd {B B' W Lb Lb' Rb : Type} [Fintype B] [DecidableEq B]
    [Fintype B'] [Fintype W] [DecidableEq W] [Fintype Lb] [DecidableEq Lb]
    [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb] [DecidableEq Rb]
    (Q : BlockCode (W → Lb') Lb Rb) (eb : B' ≃ B × W) : (gd Q eb)ᴴ * gd Q eb = 1 := by
  rw [gd, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    BlockCode.gDec_isometry, submatrix_one_equiv]

namespace SegLevel

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)
  (X : Type) [Fintype X] [DecidableEq X] (φ : (X → Lb) → ℂ) (hφ : star φ ⬝ᵥ φ = 1)
  (T : Finset (Fin (n + 2)))

/-- **The compiled circuit with the physical systems of the environment blocks**, in the
encoded state of the environment blocks. -/
noncomputable def envC' : CMCircuit n' (B' ⊕ X × W → Lb') M' Out :=
  C'.addEnv (X × W) (encEnv H.code X φ) (encEnv_norm H.code hφ)

/-- The decoded outcome of the gadget of `j` in the level with environment blocks. -/
noncomputable def envDlab (j : Fin (n + 2))
    (o : (H.envC' X φ hφ).OPath (gadList (H.envE X T) j)) : C.O j :=
  H.dlab j (C'.opathCast (H.gadList_envE j) (C'.opathOfEnv _ o))

/-- The decoded outcome of the gadget of `j` in the level with environment blocks, read in the
frames of the blocks of `B`. -/
noncomputable def envDlabF (j : Fin (n + 2)) (f : B ⊕ X → Fr)
    (o : (H.envC' X φ hφ).OPath (gadList (H.envE X T) j)) : C.O j :=
  H.dlabF j (f ∘ Sum.inl) (C'.opathCast (H.gadList_envE j) (C'.opathOfEnv _ o))

/-- **The frames of the level with environment blocks**: those of the level on the blocks of
`B`, the default frame on the environment blocks. -/
def envFr (m : M') : B ⊕ X → Fr :=
  Sum.elim (H.fr m) fun _ => default

/-- The frame values marking the input of the blocks of the level with environment blocks:
those of the level on the blocks of `B`, the default frame (an encoded input) on the environment
blocks. -/
def envFrIn : B ⊕ X → Fr :=
  Sum.elim H.frIn fun _ => default

/-- The projections of the level with environment blocks passed by its input: those of the
level on the blocks of `B`, the identity on the environment blocks. -/
def envInP : B ⊕ X → Matrix Lb Lb ℂ :=
  Sum.elim H.inP fun _ => 1

/-- **The syndromes of the encoded input of the level with environment blocks**: those of the
level, and the trivial syndrome on every environment block. -/
noncomputable def envSyn0 : Matrix (B ⊕ X → Rb) (B ⊕ X → Rb) ℂ :=
  (H.syn0 ⊗ₖ H.code.synZeroG X).submatrix (Equiv.sumArrowEquivProdArrow B X Rb)
    (Equiv.sumArrowEquivProdArrow B X Rb)

variable {X φ hφ T}

/-! ### Memory -/

/-- The EC locations of a link are independent through the memory of the later locations
before the consumer of the link. -/
theorem env_mem_comm (x y : Fin (n' + 2)) (k : Lk ⊕ EnvLink T X)
    (hx : IsEC (H.envE X T) x k) (hxy : x < y)
    (hy : segOf (H.envE X T) (Λ.addEnv X T) y < (Λ.addEnv X T).W.cons k)
    (hyk : ¬ IsEC (H.envE X T) y k) : (H.envC' X φ hφ).MemIndep x y := by
  rcases k with k | p
  · rw [H.segOf_envE, Layout.addEnv_cons_inl] at hy
    exact CMCircuit.memIndep_addEnv C' (H.mem_comm x y k (H.isEC_envE_inl.mp hx) hxy hy
      fun h => hyk (H.isEC_envE_inl.mpr h))
  · exact absurd hx H.not_isEC_envE_inr

/-- The EC locations do not change the decoded memory. -/
theorem env_ec_mdec (x : Fin (n' + 2)) (k : Lk ⊕ EnvLink T X) (hx : IsEC (H.envE X T) x k)
    (m : M') (o : (H.envC' X φ hφ).O x) : H.mdec ((H.envC' X φ hφ).upd x m o) = H.mdec m := by
  rcases k with k | p
  · exact H.ec_mdec x k (H.isEC_envE_inl.mp hx) m o
  · exact absurd hx H.not_isEC_envE_inr

/-- The gadget of `j` updates the decoded memory as `j` with its decoded outcome, read in the
frames of its blocks. -/
theorem env_gad_upd (j : Fin (n + 2)) (m : M')
    (o : (H.envC' X φ hφ).OPath (gadList (H.envE X T) j)) :
    H.mdec ((H.envC' X φ hφ).runMem (gadList (H.envE X T) j) m o) =
      (C.addEnv X φ hφ).upd j (H.mdec m) (H.envDlabF X φ hφ T j (H.envFr X m) o) := by
  rw [show (H.envC' X φ hφ).runMem _ m o = C'.runMem _ m (C'.opathOfEnv _ o) from
    C'.runMem_addEnv _ m o, ← C'.runMem_opathCast (H.gadList_envE j), H.gad_upd]
  rfl

/-- The decoded outcome in the default frames is the decoded outcome. -/
theorem envDlabF_default (j : Fin (n + 2))
    (o : (H.envC' X φ hφ).OPath (gadList (H.envE X T) j)) :
    H.envDlabF X φ hφ T j (fun _ => default) o = H.envDlab X φ hφ T j o :=
  H.dlab_eq j _

/-- The decoded outcome of the gadget of `j` reads the frames of the blocks of `j` only. -/
theorem envDlabF_local (j : Fin (n + 2)) (f₁ f₂ : B ⊕ X → Fr)
    (o : (H.envC' X φ hφ).OPath (gadList (H.envE X T) j))
    (h : ∀ b ∈ (Λ.addEnv X T).blk j, f₁ b = f₂ b) :
    H.envDlabF X φ hφ T j f₁ o = H.envDlabF X φ hφ T j f₂ o :=
  H.dlabF_local j _ _ _ fun b hb => h (Sum.inl b) (inl_mem_envBlk.mpr hb)

/-! ### Frames -/

/-- The initial frames of the level with environment blocks are the default frames. -/
theorem envFr_m0 : H.envFr X (H.envC' X φ hφ).m0 = fun _ => default := by
  funext b
  rcases b with b | x
  · exact congrFun H.fr_m0 b
  · rfl

/-- A location of the compiled circuit changes the frames of its blocks only. -/
theorem envFr_local (x : Fin (n' + 2)) (m : M') (o : (H.envC' X φ hφ).O x)
    (b : B ⊕ X) (hb : b ∉ H.envFb X T x) :
    H.envFr X ((H.envC' X φ hφ).upd x m o) b = H.envFr X m b := by
  rcases b with b | x'
  · exact H.fr_local x m o b fun h => hb (inl_mem_envBlk.mpr h)
  · rfl

/-- The frames of the blocks of a location after it are a function of their frames before it,
the selected instrument and the outcome. -/
theorem envFr_upd (x : Fin (n' + 2)) (m₁ m₂ : M') (o : (H.envC' X φ hφ).O x)
    (h : ∀ b ∈ H.envFb X T x, H.envFr X m₁ b = H.envFr X m₂ b)
    (hg : (H.envC' X φ hφ).gate x m₁ = (H.envC' X φ hφ).gate x m₂) (b : B ⊕ X)
    (hb : b ∈ H.envFb X T x) :
    H.envFr X ((H.envC' X φ hφ).upd x m₁ o) b = H.envFr X ((H.envC' X φ hφ).upd x m₂ o) b := by
  rcases b with b | x'
  · exact H.fr_upd x m₁ m₂ o (fun b hb => h (Sum.inl b) (inl_mem_envBlk.mpr hb))
      (addEnv_gate_eq_iff.mp hg) b (inl_mem_envBlk.mp hb)
  · rfl

/-- The instruments selected along a rectangle depend on the initial memory only through the
instrument it selects at its location. -/
theorem env_rect_gate (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (m₁ m₂ : M')
    (h : (C.addEnv X φ hφ).gate j (H.mdec m₁) = (C.addEnv X φ hφ).gate j (H.mdec m₂))
    (o : (H.envC' X φ hφ).OPath (rectList (H.envE X T) (Λ.addEnv X T) Bd j)) :
    (H.envC' X φ hφ).SameGates (rectList (H.envE X T) (Λ.addEnv X T) Bd j) m₁ m₂ o := by
  have h' := addEnv_gate_eq_iff.mp h
  have key : ∀ l, l = rectList H.e Λ Bd j → ∀ o : C'.OPath l, C'.SameGates l m₁ m₂ o := by
    rintro l rfl o
    exact H.rect_gate Bd j m₁ m₂ h' o
  exact C'.sameGates_addEnv _ m₁ m₂ o (key _ (H.rectList_envE Bd j) _)

/-! ### Input and readout -/

omit [DecidableEq X] in
/-- **The \*-decoder of the level with environment blocks** is the Kronecker product of the
\*-decoder of the level and the \*-decoder of the environment blocks. -/
theorem gd_envEb : gd H.code (H.envEb X) =
    (gd H.code H.eb ⊗ₖ gd H.code (Equiv.refl (X × W))).submatrix (envSplit B X Lb Rb)
      (Equiv.sumArrowEquivProdArrow B' (X × W) Lb') := by
  ext ⟨l, s⟩ σ
  simp only [gd, BlockCode.gDec, submatrix_apply, kroneckerMap_apply, piKron_apply,
    Fintype.prod_sum_type]
  rfl

/-- Conjugating by the \*-decoder of the level with environment blocks an operator `M₁ ⊗ M₂` on
the decoded registers of the blocks of `B` and of `X` conjugates `M₁` by the \*-decoder of the
level and `M₂` by the \*-decoder of the environment blocks. -/
theorem gd_envEb_conj (M₁ : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ)
    (M₂ : Matrix ((X → Lb) × (X → Rb)) ((X → Lb) × (X → Rb)) ℂ) :
    (gd H.code (H.envEb X))ᴴ * (M₁ ⊗ₖ M₂).submatrix (envSplit B X Lb Rb) (envSplit B X Lb Rb) *
        gd H.code (H.envEb X) =
      (((gd H.code H.eb)ᴴ * M₁ * gd H.code H.eb) ⊗ₖ
          ((gd H.code (Equiv.refl (X × W)))ᴴ * M₂ * gd H.code (Equiv.refl (X × W)))).submatrix
        (Equiv.sumArrowEquivProdArrow B' (X × W) Lb')
        (Equiv.sumArrowEquivProdArrow B' (X × W) Lb') := by
  rw [H.gd_envEb, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- The syndromes of the encoded input of the level with environment blocks are positive
semidefinite. -/
theorem envSyn0_psd : (H.envSyn0 X).PosSemidef := by
  exact (H.syn0_psd.kronecker (posSemidef_vecMulVec_self_star _)).submatrix _

/-- The syndromes of the encoded input of the level with environment blocks have trace one. -/
theorem envSyn0_trace : (H.envSyn0 X).trace = 1 := by
  rw [envSyn0, trace_submatrix_equiv, trace_kronecker, H.syn0_trace, BlockCode.synZeroG_trace,
    one_mul]

/-- The syndromes of the encoded input pass the `0`-filter of every block whose input is not
raw. -/
theorem envSyn0_filt (b : B ⊕ X) (hb : H.frRaw (H.envFrIn X b) = false) :
    BlockCode.place1 b (H.code.filt 0) * H.envSyn0 X = H.envSyn0 X := by
  have hS : H.envSyn0 X =
      sumKron (Z := fun _ => Rb) (W := fun _ => Rb) H.syn0 (H.code.synZeroG X) := rfl
  rcases b with b | x
  · rw [place1_inl, hS, sumKron_mul, H.syn0_filt b hb, Matrix.one_mul]
  · rw [place1_inr, hS, sumKron_mul, BlockCode.place1_filt_mul_synZeroG, Matrix.one_mul]

/-- The input of the circuit with environment blocks passes the projections of the level with
environment blocks. -/
theorem envInP_in (b : B ⊕ X) :
    BlockCode.place1 b (H.envInP X b) * (C.addEnv X φ hφ).inState =
      (C.addEnv X φ hφ).inState := by
  rcases b with b | x
  · rw [envInP, Sum.elim_inl, place1_inl, C.inState_addEnv, sumKron_mul, H.inP_in, Matrix.one_mul]
  · rw [envInP, Sum.elim_inr, BlockCode.place1_one, Matrix.one_mul]

/-- The input of the compiled circuit with environment blocks is the encoded input. -/
theorem env_input_eq :
    (H.envC' X φ hφ).inState =
      (gd H.code (H.envEb X))ᴴ * ((C.addEnv X φ hφ).inState ⊗ₖ H.envSyn0 X) *
        gd H.code (H.envEb X) := by
  have hmid : (C.addEnv X φ hφ).inState ⊗ₖ H.envSyn0 X =
      ((C.inState ⊗ₖ H.syn0) ⊗ₖ
        vecMulVec (fun x : (X → Lb) × (X → Rb) =>
            φ x.1 * if x.2 = fun _ => H.code.zero then 1 else 0)
          (star fun x : (X → Lb) × (X → Rb) =>
            φ x.1 * if x.2 = fun _ => H.code.zero then 1 else 0)).submatrix
        (envSplit B X Lb Rb) (envSplit B X Lb Rb) := by
    ext ⟨l, s⟩ ⟨l', s'⟩
    simp only [CMCircuit.inState, CMCircuit.addEnv, CMCircuit.envInput, envSyn0,
      BlockCode.synZeroG, vecMulVec_apply, kroneckerMap_apply, submatrix_apply, envSplit,
      Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodProdProdComm_apply, Prod.map,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Pi.single_apply, Pi.star_apply, star_mul',
      apply_ite (star : ℂ → ℂ), star_one, star_zero]
    ring
  rw [hmid, gd_envEb_conj, ← H.input_eq, mul_vecMulVec, vecMulVec_mul,
    ← conjTranspose_conjTranspose (gd H.code (Equiv.refl (X × W))), ← star_mulVec,
    conjTranspose_conjTranspose, ← encEnv]
  ext σ τ
  simp only [envC', CMCircuit.inState, CMCircuit.addEnv, CMCircuit.envInput, vecMulVec_apply,
    kroneckerMap_apply, submatrix_apply, Pi.star_apply, star_mul',
    Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk]
  ring

/-- The readout of the compiled circuit with environment blocks is that of the circuit with
environment blocks on the decoded register. -/
theorem env_read_dec (d : M) (o : Out) :
    Matrix.diagonal (fun σ : B' ⊕ X × W → Lb' =>
        if H.rd d (σ ∘ Sum.inl) = o then (1 : ℂ) else 0) =
      (gd H.code (H.envEb X))ᴴ *
        (Matrix.diagonal (fun σ : B ⊕ X → Lb =>
            if (C.addEnv X φ hφ).read d σ = o then (1 : ℂ) else 0) ⊗ₖ
          (1 : Matrix (B ⊕ X → Rb) (B ⊕ X → Rb) ℂ)) * gd H.code (H.envEb X) := by
  have hmid : Matrix.diagonal (fun σ : B ⊕ X → Lb =>
        if (C.addEnv X φ hφ).read d σ = o then (1 : ℂ) else 0) ⊗ₖ
          (1 : Matrix (B ⊕ X → Rb) (B ⊕ X → Rb) ℂ) =
      ((Matrix.diagonal (fun σ : B → Lb => if C.read d σ = o then (1 : ℂ) else 0) ⊗ₖ
        (1 : Matrix (B → Rb) (B → Rb) ℂ)) ⊗ₖ
          (1 : Matrix ((X → Lb) × (X → Rb)) ((X → Lb) × (X → Rb)) ℂ)).submatrix
        (envSplit B X Lb Rb) (envSplit B X Lb Rb) := by
    simp only [← diagonal_one, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
    congr 1
    funext p
    simp only [mul_one]
    rfl
  rw [hmid, gd_envEb_conj, ← H.read_dec, Matrix.mul_one, conjTranspose_gd_mul_gd]
  simp only [← diagonal_one, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
  congr 1
  funext σ
  simp [Equiv.sumArrowEquivProdArrow]

omit [DecidableEq X] in
/-- **An operator on the systems of every block of the level with environment blocks** is the
product of the operators on the systems of the blocks of `B` and of the environment blocks. -/
theorem blkOp_envEb {Y : Type} (K : B ⊕ X → Matrix (W → Y) (W → Y) ℂ) :
    blkOp (H.envEb X) K = sumKron (Z := fun _ => Y) (W := fun _ => Y)
      (blkOp H.eb fun b => K (Sum.inl b)) (blkOp (Equiv.refl (X × W)) fun x => K (Sum.inr x)) := by
  ext σ τ
  simp only [blkOp, submatrix_apply, sumKron_apply, piKron_apply, Fintype.prod_sum_type]
  rfl

/-- The frame operators of the level with environment blocks commute with the readout
projections of its compiled circuit. -/
theorem env_read_frame (f : B ⊕ X → Fr) (d : M) (o : Out) :
    Commute (blkOp (H.envEb X) fun b => H.frU (f b))
      (Matrix.diagonal fun σ : B' ⊕ X × W → Lb' =>
        if H.rd d (σ ∘ Sum.inl) = o then (1 : ℂ) else 0) := by
  have hdiag : Matrix.diagonal (fun σ : B' ⊕ X × W → Lb' =>
        if H.rd d (σ ∘ Sum.inl) = o then (1 : ℂ) else 0) =
      sumKron (Z := fun _ => Lb') (W := fun _ => Lb')
        (Matrix.diagonal fun σ : B' → Lb' => if H.rd d σ = o then (1 : ℂ) else 0) 1 := by
    rw [sumKron, ← diagonal_one, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
    congr 1
    funext σ
    simp only [mul_one]
    rfl
  rw [H.blkOp_envEb, hdiag]
  change sumKron _ _ * sumKron _ _ = sumKron _ _ * sumKron _ _
  rw [sumKron_mul, sumKron_mul, (H.read_frame (fun b => f (Sum.inl b)) d o).eq, Matrix.mul_one,
    Matrix.one_mul]

end SegLevel

end HilbertMB

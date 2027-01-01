/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Steane.Kit
import FTQCLean.FT.Generic.Kit.UnivFrag
import FTQCLean.FT.ExRec.Hilbert.Memory.InjRect
import FTQCLean.FT.ExRec.Hilbert.Memory.ReaderColumns
import FTQCLean.FT.Generic.Kit.Bridge

/-!
# The injection gadget of the Steane kit

The gadget of the injection of a magic state is the encoder `MemEC.injOp` of the injected
state on the data qubits. It is not fault tolerant; without faults it prepares the encoded
magic state. Its only location of fragile shape is the injection of the physical magic state.

Without faults every location of a realization acts as its instrument times an operator on the
environment, so the Kraus operator of a path is the product of the instruments along the path
times an environment operator. For the injection gadget that product is `encK • |Ā⟩⟨x|` on the
data qubits of the block, and `|Ā⟩⟨x|` satisfies the GPP and GCP of the Steane code for the
Kraus operator `|A⟩⟨dec x|` of the injection.

## Main statements

* `SteaneKit.steane_inj`: the injection gadget is correct without faults.
* `SteaneKit.isInj_ec`, `isInj_gsh`, `card_isInj_gsh`: the fragile shapes in the gadgets.
* `Kit.gadFT0_of_isGaMB`: a gadget is correct without faults when, in every realization without
  faults, the environment slices of its Kraus operators satisfy the GPP and GCP of the block code
  for the Kraus operator of an outcome read by `fin`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.3, 13.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip.CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] (C : CMCircuit n L M Out)

/-- The product of the Kraus operators of the locations of a list, with given outcomes, each
location acting on the memory updated by the locations before it. -/
noncomputable def gPath : ∀ l : List (Fin (n + 2)), M → C.OPath l → Matrix L L ℂ
  | [], _, _ => 1
  | x :: l, m, o => gPath l (C.upd x m o.1) o.2 * C.gate x m o.1

/-- The product of the Kraus operators along a list is an ordered product of Kraus operators of
the locations of the list. -/
theorem exists_gPath_eq_prodUpTo : ∀ (l : List (Fin (n + 2))) (m : M) (o : C.OPath l),
    ∃ Y : ℕ → Matrix L L ℂ,
      (∀ k (hk : k < l.length), ∃ (m' : M) (o' : C.O l[k]), Y k = C.gate l[k] m' o') ∧
      C.gPath l m o = HilbertMB.SteaneCh.prodUpTo Y l.length
  | [], _, _ => ⟨fun _ => 1, fun k hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  | x :: l, m, o => by
    obtain ⟨Y, hY, he⟩ := exists_gPath_eq_prodUpTo l (C.upd x m o.1) o.2
    refine ⟨fun k => if k = 0 then C.gate x m o.1 else Y (k - 1), fun k hk => ?_, ?_⟩
    · cases k with
      | zero => exact ⟨m, o.1, rfl⟩
      | succ k => simpa using hY k (by simpa using hk)
    · change C.gPath l _ o.2 * C.gate x m o.1 = HilbertMB.SteaneCh.prodUpTo _ (l.length + 1)
      rw [he, Nat.add_comm l.length 1, HilbertMB.SteaneCh.prodUpTo_add]
      refine congrArg₂ (· * ·) (HilbertMB.SteaneCh.prodUpTo_congr fun t _ => ?_) ?_
      · simp
      · simp [HilbertMB.SteaneCh.prodUpTo]

namespace ViewRealization

variable {C} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
  (r : C.ViewRealization R F)

/-- **Without faults a path acts as its instruments**: the Kraus operator of a path through
locations outside the faulty set is the product of the Kraus operators of the locations, with
the outcomes of the path, times an operator on the environment. -/
theorem exists_pOp_eq_gPath_kronecker : ∀ (l : List (Fin (n + 2))), (∀ x ∈ l, x ∉ F) →
    ∀ (m : M) (p : r.PIdx l), ∃ E : Matrix R R ℂ,
      r.pOp l m p = C.gPath l m (r.pOut l m p) ⊗ₖ E
  | [], _, _, _ => ⟨1, one_kronecker_one.symm⟩
  | x :: l, hl, m, p => by
    obtain ⟨A, hA, -⟩ := r.ideal x (hl x List.mem_cons_self) m
    obtain ⟨E, hE⟩ := exists_pOp_eq_gPath_kronecker l
      (fun y hy => hl y (List.mem_cons_of_mem x hy)) _ p.2
    refine ⟨E * A p.1, ?_⟩
    change r.pOp l _ p.2 * r.op x (C.gate x m) p.1 =
      (C.gPath l _ (r.pOut l _ p.2) * C.gate x m (r.outc x (C.gate x m) p.1)) ⊗ₖ (E * A p.1)
    have hA1 : r.op x (C.gate x m) p.1 = C.gate x m (r.outc x (C.gate x m) p.1) ⊗ₖ A p.1 :=
      hA p.1
    rw [hE, hA1, ← mul_kronecker_mul]
    rfl

end ViewRealization

end HilbertStrip.CMCircuit

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)
  [Inhabited Lb] {t : ℕ}

/-- **A gadget is correct without faults when its Kraus operators satisfy the GPP and GCP of the
block code** (Gottesman, Definitions 10.10, 10.11): if, in every realization of the gadget
alone without faults with locations acting on their systems and the environment, there is a
labelling `lab` of the outcome paths by outcomes of the shape, read by `fin`, such that every
environment slice of the Kraus operator of every path satisfies the GPP and GCP of the code of
the blocks for the Kraus operator of the label of its branch, the gadget is correct without
faults. -/
theorem gadFT0_of_isGaMB (σ : A'.Sh) (p : A'.P σ)
    (h : ∀ {R : Type} [Fintype R] [DecidableEq R]
      (r : (K.gadC σ p).ViewRealization R (∅ : Finset (Fin (K.ng σ + 2)))),
      (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
      ∀ s : Fin (A'.ar σ) → Sc, ∃ lab : (K.gadC σ p).OPath (List.finRange (K.ng σ + 2)) → A'.O σ,
        (∀ o, A'.vis σ (lab o) =
          K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) s o)) ∧
        ∀ (u u' : R) (pth : r.PIdx (List.finRange (K.ng σ + 2))),
          K.code.IsGaMB t univ (A'.gate σ p (lab (r.pOut (List.finRange (K.ng σ + 2)) s pth)))
            ((EnvSlice.esl u u' (r.pOp (List.finRange (K.ng σ + 2)) s pth)).submatrix
              (Equiv.curry (Fin (A'.ar σ)) W Lb).symm (Equiv.curry (Fin (A'.ar σ)) W Lb).symm) 0) :
    K.GadFT0 t σ p := by
  classical
  intro R _ _ r hloc s ρ hρ
  obtain ⟨lab, hfin, hG⟩ := h r hloc s
  rw [show (fun o => K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) s o)) =
      fun o => A'.vis σ (lab o) from funext fun o => (hfin o).symm]
  have hρ' : ∑ b ∈ univ, ρ b + 0 ≤ t := by simpa using hρ
  set α := (Equiv.prodAssoc (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Rb) R).symm
  set V := gd K.code (Equiv.refl (Fin (A'.ar σ) × W)) ⊗ₖ (1 : Matrix R R ℂ)
  set N := fun pth => r.pOp (List.finRange (K.ng σ + 2)) s pth
  set Pin := (1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
    K.code.gFilt (univ : Finset (Fin (A'.ar σ))) ρ
  set Pout := (1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
    K.code.gFilt (univ : Finset (Fin (A'.ar σ))) (fun _ => ∑ c, ρ c)
  have hgdec : ∀ pth, K.gdec (N pth) = (V * N pth * Vᴴ).submatrix α α := fun _ => rfl
  have hPin : (1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
      (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ)) =
      (Pin ⊗ₖ (1 : Matrix R R ℂ)).submatrix α α :=
    (kronecker_assoc' _ _ _).symm
  have hPout : (1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
      (K.code.gFilt univ (fun _ => ∑ c, ρ c) ⊗ₖ (1 : Matrix R R ℂ)) =
      (Pout ⊗ₖ (1 : Matrix R R ℂ)).submatrix α α :=
    (kronecker_assoc' _ _ _).symm
  have hc : ∀ pth (u u' : R), ∃ Y, EnvSlice.esl u u' (V * N pth * Vᴴ * (Pin ⊗ₖ 1)) =
      A'.gate σ p (lab (r.pOut (List.finRange (K.ng σ + 2)) s pth)) ⊗ₖ Y := fun pth u u' => by
    rw [EnvSlice.esl_mul_kron_one, esl_gd_conj]
    exact (hG u u' pth).gcp ρ hρ'
  choose Y hY using hc
  refine gadIdeal_of_kraus (A'.gate_proj σ p) (A'.vis σ) ?_ ?_
    (K.sum_conjTranspose_gdec_mul _ (r.sum_pOp_conjTranspose_mul _ s))
    (fun pth => Matrix.of fun x y => Y pth x.2 y.2 x.1 y.1) (fun pth => ?_) (fun pth => ?_)
  · rw [IsHermitian, conjTranspose_kronecker, (K.code.gFilt_isHermitian _ _).eq,
      conjTranspose_one]
  · rw [← mul_kronecker_mul, K.code.gFilt_mul_self, Matrix.one_mul]
  · rw [hgdec, hPin, submatrix_mul_equiv]
    exact submatrix_prodAssoc_eq_kronecker (hY pth)
  · rw [hgdec, hPin, hPout, submatrix_mul_equiv, submatrix_mul_equiv]
    refine congrArg (fun M => M.submatrix α α) (EnvSlice.esl_ext fun u u' => ?_)
    rw [EnvSlice.esl_kron_one_mul, EnvSlice.esl_mul_kron_one, esl_gd_conj, ← Matrix.mul_assoc]
    simpa only [add_zero] using (hG u u' pth).gpp ρ hρ'

end Kit

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit PauliFrame.TInjection

variable {u : Prop}

/-- The fragile shapes: the injections. -/
def isInj : SSh u → Bool
  | .inj _ => true
  | _ => false

/-! ### The Kraus operators of the injection gadget without faults -/

/-- The data qubits of the block of a gadget on one block. -/
def ιI : Fin 7 → Fin 1 × MQ := fun j => (0, dq j)

theorem ιI_injective : Function.Injective ιI := fun _ _ h => dq_injective (Prod.ext_iff.1 h).2

/-- A Kraus operator of a location on the data qubits of one block, with one slot of memory per
qubit, is a Kraus operator of the location placed on the data qubits. -/
theorem slotOp_ιI_gate (a : QOp (Fin 7) Unit) (m : Fin 1 × MQ → F2)
    (o : (slotOp ιI (fun _ => ()) a).O) :
    ∃ o' : a.O, (slotOp ιI (fun _ => ()) a).gate m o = liftI ιI (a.gate () o') := by
  revert o
  rw [slotOp_eq_conv]
  exact fun o => ⟨_, conv_gate (fun _ => ()) ιI_injective a m o⟩

/-- Every Kraus operator of the location `i` of the injection gadget is a Kraus operator of the
location `i` of the encoder `injOp`, placed on the data qubits of the block. -/
theorem gadC_inj_gate (h : u) (p : (alphabet u).P (SSh.inj h : SSh u))
    (i : Fin ((steaneKit u).ng (SSh.inj h) + 2)) (m : Fin 1 → MQ → F2)
    (o : ((steaneKit u).gadC (SSh.inj h) p).O i) :
    ∃ o' : (injOp i.val : QOp (Fin 7) Unit).O,
      ((steaneKit u).gadC (SSh.inj h) p).gate i m o = liftI ιI ((injOp i.val).gate () o') := by
  have e1 : ((steaneKit u).gadC (SSh.inj h) p).gate i m o =
      (gq (SSh.inj h) i.val).gate (p, unc m) (toO _ (injOK_gq _ _) o) :=
    lift_gate_shOf (gq (SSh.inj h) i.val) (injOK_gq _ _) (cxNe_gq _ _) (p, unc m) o
  rw [e1]
  obtain ⟨o', -, ho'⟩ := QOp.mapMem_gate (get := Prod.snd) (set := fun r s => (r.1, s))
    (fun _ => rfl) (injQ (0 : Fin 1) i.val) (p, unc m) (toO _ _ o)
  obtain ⟨o'', ho''⟩ := slotOp_ιI_gate (injOp i.val) (unc m) o'
  exact ⟨o'', ho'.trans ho''⟩

/-- **The injection gadget without faults** (Gottesman, Section 13.5): the product of the Kraus
operators of the locations of the injection gadget along any outcome path is `encK • |Ā⟩⟨x|`
on the data qubits of the block, for a basis state `x` of the seven data qubits. -/
theorem exists_gPath_inj (h : u) (p : (alphabet u).P (SSh.inj h : SSh u)) (m : Fin 1 → MQ → F2)
    (o : ((steaneKit u).gadC (SSh.inj h) p).OPath
      (List.finRange ((steaneKit u).ng (SSh.inj h) + 2))) :
    ∃ x : Fin 7 → F2, ((steaneKit u).gadC (SSh.inj h) p).gPath
      (List.finRange ((steaneKit u).ng (SSh.inj h) + 2)) m o = liftI ιI (encK • SteaneCh.colOp magV
        x) := by
  obtain ⟨Y, hY, he⟩ := CMCircuit.exists_gPath_eq_prodUpTo _ _ m o
  have key : ∀ (i : Fin ((steaneKit u).ng (SSh.inj h) + 2)) (t : ℕ), i.val = t →
      ∀ o'' : (injOp i.val : QOp (Fin 7) Unit).O,
        ∃ o', (injOp i.val : QOp (Fin 7) Unit).gate () o'' =
          (injOp t : QOp (Fin 7) Unit).gate () o' := by
    rintro i t rfl o''
    exact ⟨o'', rfl⟩
  have hZ : ∀ t, ∃ Z : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ, t < 21 →
      Y t = liftI ιI Z ∧ ∃ o', Z = (injOp t : QOp (Fin 7) Unit).gate () o' := by
    intro t
    by_cases ht : t < 21
    · obtain ⟨m', o', hy⟩ := hY t (by rw [List.length_finRange]; exact ht)
      obtain ⟨o'', ho''⟩ := gadC_inj_gate h p _ m' o'
      exact ⟨_, fun _ => ⟨hy.trans ho'', key _ t (by simp) o''⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose Z hZ using hZ
  obtain ⟨x, hx⟩ := injGad_eq (fun _ => ()) Z fun t ht => (hZ t ht).2
  refine ⟨x, ?_⟩
  refine he.trans ?_
  rw [← hx, ← prodUpTo_liftI' ιI_injective]
  exact prodUpTo_congr fun t ht => (hZ t ht).1

/-! ### The GPP and GCP of the encoded magic state -/

/-- Conjugating by a unitary `D` an operator multiplied on both sides: `P (D N D†) Q` is the
conjugate of `(D† P D) N (D† Q D)`. -/
theorem mul_unitary_conj_mul {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    {D : Matrix X Y ℂ} (hD : D * Dᴴ = 1) (P Q : Matrix X X ℂ) (N : Matrix Y Y ℂ) :
    P * (D * N * Dᴴ) * Q = D * (Dᴴ * P * D * N * (Dᴴ * Q * D)) * Dᴴ := by
  simp only [← Matrix.mul_assoc, hD, Matrix.one_mul]
  rw [Matrix.mul_assoc _ D Dᴴ, hD, Matrix.mul_one]

/-- Conjugating by a unitary `D` an operator multiplied on the left: `P (D N D†)` is the
conjugate of `(D† P D) N`. -/
theorem mul_unitary_conj {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    {D : Matrix X Y ℂ} (hD : D * Dᴴ = 1) (P : Matrix X X ℂ) (N : Matrix Y Y ℂ) :
    P * (D * N * Dᴴ) = D * (Dᴴ * P * D * N) * Dᴴ := by
  simp only [← Matrix.mul_assoc, hD, Matrix.one_mul]

/-- An operator on a qubit and a register with `G = (|A⟩⟨A| ⊗ 1) G (|l⟩⟨l| ⊗ 1)` is
`|A⟩⟨l| ⊗ A₀` for an operator `A₀` on the register. -/
theorem exists_eq_ketAbra_kronecker {S : Type} [Fintype S] [DecidableEq S]
    {G : Matrix (F2 × S) (F2 × S) ℂ} {l : F2}
    (hG : (projA ⊗ₖ (1 : Matrix S S ℂ)) * G * (hZ l ⊗ₖ (1 : Matrix S S ℂ)) = G) :
    ∃ A0 : Matrix S S ℂ, G = ketAbra l ⊗ₖ A0 := by
  refine ⟨Matrix.of fun s s' => ∑ a, star (magicAmp a) * G (a, s) (l, s'), ?_⟩
  ext ⟨a, s⟩ ⟨b, s'⟩
  conv_lhs => rw [← hG]
  by_cases hb : b = l
  · subst hb
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, hZ, projA_apply, ketAbra,
      Finset.mul_sum, mul_assoc]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, hZ, ketAbra, hb]

/-- **The encoded magic state satisfies the GPP and GCP of the Steane code** (Gottesman,
Section 13.5): `|Ā⟩⟨x|` on the seven data qubits outputs states passing every filter, and on
inputs passing the `r`-filter, `r ≤ 1`, it acts as `|A⟩⟨dec x|` on the logical qubit times an
operator on the syndrome. -/
theorem isGab_ketBra_magV (x : Fin 7 → F2) :
    sCodeF.IsGab 1 (ketAbra (decodeBit x)) (SteaneCh.colOp magV x) 0 := by
  have hcol : SteaneCh.colOp magV x ∈ colSub (Submodule.span ℂ {magV}) := by
    simpa using smul_ketBra_mem_colSub 1 x
  have hF : ∀ r, phiF r * SteaneCh.colOp magV x = SteaneCh.colOp magV x := fun r =>
    mul_eq_of_mem_colSub (QSpec.mem_span_magV_fix (phiF_mulVec_magV r)) hcol
  have hA : phiL (projA.submatrix (Equiv.funUnique (Fin 1) F2) (Equiv.funUnique (Fin 1) F2)) *
    SteaneCh.colOp magV x = SteaneCh.colOp magV x :=
    mul_eq_of_mem_colSub (QSpec.mem_span_magV_fix phiL_projA_mulVec_magV) hcol
  have hW : SteaneCh.colOp magV x * piKron (fun i => hZ (x i)) = SteaneCh.colOp magV x := by
    ext w v
    rw [Matrix.mul_apply, Finset.sum_eq_single x (fun v' _ hv => by simp [SteaneCh.colOp, hv])
      (by simp)]
    by_cases hv : v = x
    · subst hv
      simp [SteaneCh.colOp, hZ]
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ v i := by
        by_contra hc
        push Not at hc
        exact hv (funext fun i => (hc i).symm)
      rw [piKron_apply, Finset.prod_eq_zero (mem_univ i) (by simp [hZ, hi])]
      simp [SteaneCh.colOp, hv]
  have hR : ∀ r, sCodeF.D * SteaneCh.colOp magV x * sCodeF.Dᴴ * ((1 : Matrix F2 F2 ℂ) ⊗ₖ
    sCodeF.filt r) =
      sCodeF.D * (SteaneCh.colOp magV x * phiF r) * sCodeF.Dᴴ := fun r => by
    have h := mul_unitary_conj_mul sCodeF.D_unitary 1 ((1 : Matrix F2 F2 ℂ) ⊗ₖ sCodeF.filt r)
      (SteaneCh.colOp magV x)
    rwa [Matrix.one_mul, Matrix.mul_one, sCodeF.D_isometry, Matrix.one_mul,
      sCodeF_conj_filt] at h
  constructor
  · intro r _
    rw [Matrix.mul_assoc _ (sCodeF.D * _ * _), hR, mul_unitary_conj sCodeF.D_unitary,
      sCodeF_conj_filt, ← Matrix.mul_assoc (phiF _), hF]
  · intro r hr
    have hrp := piKron_mul_phiF_eq (W := fun i => hZ (x i)) (w := x) (Fs := ∅) (s := r)
      (by simpa using hr) fun i _ z z' hz => by
        by_contra h
        simp [hZ, h] at hz
    have hX : SteaneCh.colOp magV x * phiF r =
        SteaneCh.colOp magV x * phiF r * phiL (AdaptiveCM.projL (decodeBit x)) := by
      calc SteaneCh.colOp magV x * phiF r = SteaneCh.colOp magV x * (piKron (fun i => hZ (x i)) *
        phiF r) := by
            rw [← Matrix.mul_assoc, hW]
        _ = SteaneCh.colOp magV x * (piKron (fun i => hZ (x i)) * phiF r *
              phiL (AdaptiveCM.projL (decodeBit x))) := by rw [← hrp]
        _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW]
    have hAx : sCodeF.Dᴴ * (projA ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) * sCodeF.D *
        (SteaneCh.colOp magV x * phiF r) = SteaneCh.colOp magV x * phiF r := by
      rw [sCodeF_conj_log, ← Matrix.mul_assoc]
      exact congrArg (· * phiF r) hA
    have hZx : SteaneCh.colOp magV x * phiF r *
        (sCodeF.Dᴴ * (hZ (decodeBit x) ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) * sCodeF.D) =
        SteaneCh.colOp magV x * phiF r := by
      rw [sCodeF_conj_log, hZ_submatrix_eF]
      exact hX.symm
    rw [hR]
    refine exists_eq_ketAbra_kronecker ?_
    rw [mul_unitary_conj_mul sCodeF.D_unitary, hAx, hZx]

/-! ### Slices between configurations of the workspace -/

/-- Off the data qubits, a configuration of a block depends only on its workspace. -/
theorem eqW_symm_of_ne (d d' : Fin 7 → F2) (w : MemTower.QSpec.WSM) {q : MQ} (hq : ∀ j, dq j ≠ q) :
    eqW.symm (d, w) q = eqW.symm (d', w) q := by
  rcases q with ⟨i, j⟩ | k
  · fin_cases i
    · exact absurd rfl (hq j)
    · rfl
    · rfl
  · rfl

/-- Two configurations of a block agreeing off the data qubits have the same workspace. -/
theorem eq_of_eqW_symm (d d' : Fin 7 → F2) (w w' : MemTower.QSpec.WSM)
    (h : ∀ q, (∀ j, dq j ≠ q) → eqW.symm (d, w) q = eqW.symm (d', w') q) : w = w' := by
  have e : eqW.symm (d, w) = eqW.symm (d, w') := funext fun q => by
    by_cases hq : ∃ j, dq j = q
    · obtain ⟨j, rfl⟩ := hq
      rfl
    · push Not at hq
      rw [h q hq, eqW_symm_of_ne d' d w' hq]
  exact (Prod.ext_iff.1 (eqW.symm.injective e)).2

/-- Two configurations of one block agree off its data qubits exactly when their workspaces
agree. -/
theorem offImg_ιI_iff (d d' : Fin 1 → Fin 7 → F2) (w w' : Fin 1 → MemTower.QSpec.WSM) :
    F2.EqOffRange ιI ((Equiv.curry (Fin 1) MQ F2).symm fun b => eqW.symm (d b, w b))
      ((Equiv.curry (Fin 1) MQ F2).symm fun b => eqW.symm (d' b, w' b)) ↔ w = w' := by
  constructor
  · intro h
    funext b
    rw [Fin.fin_one_eq_zero b]
    refine eq_of_eqW_symm (d 0) (d' 0) _ _ fun q hq => h (0, q) fun j hj => hq j ?_
    exact (Prod.ext_iff.1 hj).2
  · rintro rfl ⟨b, q⟩ hq
    rw [Fin.fin_one_eq_zero b]
    exact eqW_symm_of_ne (d 0) (d' 0) (w 0) fun j hj =>
      hq j (Prod.ext (Subsingleton.elim _ _) hj)

/-- **The output of the injection gadget satisfies the GPP and GCP of the code of the block**:
`|Ā⟩⟨x|` placed on the data qubits of the block, the identity on the workspace, satisfies them
for the Kraus operator `|A⟩⟨dec x|` of the injection. -/
theorem isGaMB_inj (x : Fin 7 → F2) :
    steaneCode.IsGaMB 1 univ (place1 (0 : Fin 1) (ketAbra (decodeBit x)))
      ((liftI ιI (SteaneCh.colOp magV x)).submatrix (Equiv.curry (Fin 1) MQ F2).symm
        (Equiv.curry (Fin 1) MQ F2).symm) 0 := by
  refine isGaMB_steaneCode (Matrix.isSupportedOn_univ _) fun w w' => ?_
  have e : (Matrix.of fun d d' : Fin 1 → Fin 7 → F2 =>
      (liftI ιI (SteaneCh.colOp magV x)).submatrix (Equiv.curry (Fin 1) MQ F2).symm
        (Equiv.curry (Fin 1) MQ F2).symm (fun b => eqW.symm (d b, w b))
        (fun b => eqW.symm (d' b, w' b))) =
      (if w = w' then (1 : ℂ) else 0) • place1 (0 : Fin 1) (SteaneCh.colOp magV x) := by
    ext d d'
    simp only [Matrix.of_apply, submatrix_apply, liftI, Matrix.smul_apply, if_congr
      (offImg_ιI_iff d d' w w') rfl rfl]
    by_cases hw : w = w'
    · simp only [hw, ite_true, one_smul, place1, piKron_apply, Fin.prod_univ_one,
        Function.update_self]
      rfl
    · simp [hw]
  rw [e]
  refine IsGaMB.smul ?_ _
  rw [Finset.univ_unique]
  exact (isGab_ketBra_magV x).isGaMB_place1 (0 : Fin 1)

/-- **The injection gadget is correct without faults** (Gottesman, Section 13.3). -/
theorem steane_inj (h : u) (p : (alphabet u).P (SSh.inj h : SSh u)) :
    (steaneKit u).GadFT0 1 (SSh.inj h : SSh u) p := by
  refine Kit.gadFT0_of_isGaMB _ _ _ fun r _ s => ?_
  choose xo hxo using fun o => exists_gPath_inj h p s o
  refine ⟨fun o => decodeBit (xo o), fun _ => rfl, fun e e' pth => ?_⟩
  obtain ⟨E, hE⟩ := r.exists_pOp_eq_gPath_kronecker _ (fun _ _ => Finset.notMem_empty _) s pth
  have key : steaneCode.IsGaMB 1 univ
      (place1 (0 : Fin 1) (ketAbra (decodeBit (xo (r.pOut _ s pth)))))
      ((E e e' • liftI ιI (encK • SteaneCh.colOp magV (xo (r.pOut _ s pth)))).submatrix
        (Equiv.curry (Fin 1) MQ F2).symm (Equiv.curry (Fin 1) MQ F2).symm) 0 := by
    rw [liftI_smul, submatrix_smul, submatrix_smul]
    exact ((isGaMB_inj _).smul _).smul _
  rw [← hxo] at key
  rw [hE, EnvSlice.esl_kron]
  exact key

/-- The shape of a location that is not an injection is not an injection. -/
theorem isInj_shOf {α R : Type} (a : QOp α R) (h : InjOK u a) (ha : NotInj a) :
    isInj (shOf a h) = false := by
  cases a with
  | inj q => exact absurd rfl (ha q)
  | _ => rfl

/-- A location placed with one slot of memory per qubit is an injection only if the location
is. -/
theorem notInj_slotOp {α R V : Type} [DecidableEq V] (ι : α → V) (rd : (V → F2) → R)
    (a : QOp α R) (h : NotInj a) : NotInj (slotOp ι rd a) := by
  intro x e
  cases a with
  | inj a => exact h a rfl
  | _ => cases e

/-- The EC gadget has no injection. -/
theorem isInj_ec (i : Fin ((steaneKit u).ne + 2)) : isInj ((steaneKit u).ec.sh i) = false :=
  isInj_shOf _ _ (notInj_slotOp _ _ _ (notInj_ecOp i.val))

/-- A location of the gadget of a measurement is not an injection. -/
theorem notInj_measG {P : Type} (x : Bool) (i : ℕ) : NotInj (measG (P := P) x i) := by
  unfold measG
  split_ifs
  · refine notInj_mapMem _ _ _ ?_
    unfold measQ
    split_ifs <;> intro _ e <;> cases e
  · exact notInj_mapMem _ _ _ (notInj_slotOp _ _ _ (notInj_vOp _))
  · intro _ e
    cases e

/-- The gadgets of the shapes other than the injection have no injection. -/
theorem isInj_gsh (σ : SSh u) (hσ : isInj σ = false) (i : Fin ((steaneKit u).ng σ + 2)) :
    isInj ((steaneKit u).gsh σ i) = false := by
  refine isInj_shOf _ _ ?_
  cases σ with
  | prep => exact notInj_mapMem _ _ _ (notInj_slotOp _ _ _ (notInj_vOp _))
  | measZ => exact notInj_measG false _
  | measX => exact notInj_measG true _
  | inj _ => exact absurd hσ (by simp [isInj])
  | _ => intro _ e; cases e

/-- The locations of the encoder of an injected state other than the location `1` are not
injections. -/
theorem notInj_injOp {R : Type} {t : ℕ} (ht : t ≠ 1) : NotInj (injOp t : QOp (Fin 7) R) := by
  unfold injOp
  split
  all_goals first
    | exact notInj_encOp _
    | exact absurd rfl ht
    | (intro _ e; cases e)

/-- The gadget of a shape has at most one injection. -/
theorem card_isInj_gsh (σ : SSh u) :
    #{i : Fin ((steaneKit u).ng σ + 2) | isInj ((steaneKit u).gsh σ i) = true} ≤ 1 := by
  cases hσ : isInj σ
  · simp [isInj_gsh σ hσ]
  · refine Finset.card_le_one.2 fun i hi j hj => Fin.ext ?_
    cases σ with
    | inj h =>
      have key : ∀ k : Fin ((steaneKit u).ng (.inj h) + 2),
          isInj ((steaneKit u).gsh (.inj h) k) = true → k.val = 1 := fun k hk => by
        by_contra hne
        have h2 : isInj ((steaneKit u).gsh (.inj h) k) = false :=
          isInj_shOf _ _ (notInj_mapMem _ _ _ (notInj_slotOp _ _ _ (notInj_injOp hne)))
        rw [h2] at hk
        cases hk
      rw [key i (mem_filter.1 hi).2, key j (mem_filter.1 hj).2]
    | _ => simp [isInj] at hσ

end SteaneKit

end HilbertMB

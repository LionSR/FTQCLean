/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.TwoCode.Blocks
import FTQCLean.FT.MeasurementFree.Universal.TwoCode.Simulation
/-!
# Theorem 14.1 for blocks with different codes, up to the labels (Section 15.3.1)

The simulation `FT(C)` of a channel circuit `C` whose blocks carry different codes `Q b` (in
the measurement-free tower: a quantum code on the quantum blocks, a classical code on the
bits; Gottesman, Section 15.3.1, p. 287), with EC gadgets satisfying the ECRP and ECCP of the
code of their block and gadgets satisfying the GPP and the GCP up to the labels
(`BlockCode.IsGaCoh`). Every exRec with at most `t` faults is correct up to the labels: its
rectangle acts on the filtered inputs as a sum over the labels of the Kraus operators of the
ideal channel times operators on the syndromes.

## Main definitions

* `BlockCode.mbSimCoh Q C Λ t Le Lg σ0`: the simulation.

## Main statements

* `BlockCode.mbSimCoh_correctL` (**Theorem 14.1 up to the labels**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1, Definitions 10.5, 10.6, 10.10, 10.11, 10.17, 10.18, 14.4, 14.5,
Theorem 14.1, eqs. (14.9)–(14.14).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace BlockCode

variable {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Lb]
  [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] (Q : B → BlockCode Y Lb Rb)

/-- **The simulation `FT(C)` of a channel circuit by blocks with the codes `Q b`, up to the
labels** (Gottesman, Definitions 10.5, 10.6, with Section 15.3.1): the \*-decoder is the
product of the decoders of the blocks; the physical initial state is the encoded input of `C`
with the decoded syndrome registers in the state `σ0`; the EC gadget of a link is any
trace-preserving map whose Kraus operators act on the block of the link and satisfy the ECRP
and ECCP of its code; the gadget of a location is any trace-preserving map whose Kraus
operators satisfy the GPP and the GCP up to the labels for the ideal channel of the location. -/
noncomputable def mbSimCoh {n : ℕ} {Out : Type} (C : ChCircuit n (B → Lb) Out) {Lk : Type}
    (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type) (σ0 : Matrix (B → Rb) (B → Rb) ℂ)
    (hσ0 : σ0.PosSemidef) (hσ1 : σ0.trace = 1) :
    MBSim C.shadow Λ (fun _ : B => Y) (B → Rb) Le Lg where
  dec := fDec Q
  dec_isometry := fDec_isometry Q
  dec_unitary := fDec_unitary Q
  initState := (fDec Q)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * fDec Q
  initEnv := σ0
  initEnv_psd := hσ0
  initEnv_trace := hσ1
  dec_initState := by
    simp only [← Matrix.mul_assoc, fDec_unitary, Matrix.one_mul]
    rw [Matrix.mul_assoc, fDec_unitary, Matrix.mul_one]
    rfl
  admEC k Fs K := K.IsTP ∧
    ∀ a, ∃ N, K.op a = place1 (Λ.lblk k) N ∧ (Q (Λ.lblk k)).IsECb t N Fs.card
  admGad j Fs K := K.IsTP ∧ ∀ a, IsGaCoh Q t (Λ.blk j) (C.gate j) (K.op a) Fs.card
  isTP_of_admEC _ _ _ h := h.1
  isTP_of_admGad _ _ _ h := h.1
  supp_of_admEC k _ _ h a := by
    obtain ⟨N, hN, -⟩ := h.2 a
    rw [hN]
    exact isSupportedOn_place1 _ _
  supp_of_admGad _ _ _ h a := (h.2 a).supp

variable {n : ℕ} {Out : Type} {C : ChCircuit n (B → Lb) Out} {Lk : Type} [Fintype Lk]
  [DecidableEq Lk] {Λ : Layout n B Lk} {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] {σ0 : Matrix (B → Rb) (B → Rb) ℂ} {hσ0 : σ0.PosSemidef}
  {hσ1 : σ0.trace = 1}

/-- **Theorem 14.1 up to the labels, for the exRecs with few faults of any simulation by blocks
with different codes** (Gottesman, Theorem 14.1, eqs. (14.9)–(14.14), with Section 15.3.1): let
the \*-decoder be the product of the decoders of the blocks and the initial state the encoded
input of `C` with the syndromes `σ0` passing the `0`-filters; let every Kraus operator `N` of an EC
gadget with `s` faults on the block `b` have a property `p b N s` implying the ECRP, and let the
gadget of `j` have the GPP and the GCP up to the labels. If the rectangles of gadgets and EC
gadgets with these properties are correct up to the labels, so is the exRec of `j`. -/
theorem exists_cohGoodData_of_fewFaults {P : MBSim C.shadow Λ (fun _ : B => Y) (B → Rb) Le Lg}
    (hdec : P.dec = fDec Q)
    (hinit : P.initState = (fDec Q)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * fDec Q)
    (hσf : ∀ b, place1 b ((Q b).filt 0) * σ0 = σ0) (hff : Λ.FedOrFresh)
    {p : B → Matrix Y Y ℂ → ℕ → Prop}
    (hp : ∀ b N s, s ≤ t → p b N s → ((1 : Matrix Lb Lb ℂ) ⊗ₖ (Q b).filt s) *
      ((Q b).D * N * (Q b).Dᴴ) = (Q b).D * N * (Q b).Dᴴ)
    {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ) {j : Fin (n + 2)} {cut : Lk → Bool}
    (hc : Λ.FewFaults Φ t j cut)
    (hEC : ∀ k a, ∃ N, (r.ec k).op a = place1 (Λ.lblk k) N ∧
      p (Λ.lblk k) N (ecFaults Φ k).card)
    (hG : ∀ a, IsGaCoh Q t (Λ.blk j) (C.gate j) ((r.gad j).op a) (gadFaults Φ j).card)
    (hrect : ∀ {G₁ : Matrix (B → Y) (B → Y) ℂ} (K : B → Matrix Y Y ℂ),
      IsGaCoh Q t (Λ.blk j) (C.gate j) G₁ (gadFaults Φ j).card →
      (∀ c, K c = 1 ∨ (c ∈ Λ.blk j ∧ ∃ s', ∑ b ∈ Λ.blk j, Λ.leadFaults Φ j b +
        (gadFaults Φ j).card + s' ≤ t ∧ p c (K c) s')) →
      ∃ A : (C.gate j).idx → Matrix (B → Rb) (B → Rb) ℂ,
        fDec Q * (piKron K * G₁) * (fDec Q)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
          fFilt Q (Λ.blk j) (Λ.leadFaults Φ j)) = ∑ g, (C.gate j).op g ⊗ₖ A g) :
    Nonempty (MBSim.CohGoodData P r j cut) := by
  have h : ∀ a, ∃ A : (C.gate j).idx → Matrix (B → Rb) (B → Rb) ℂ,
      P.dec * (r.rectK j cut).op a * P.decᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        fFilt Q (Λ.blk j) (Λ.leadFaults Φ j)) = ∑ g, (C.gate j).op g ⊗ₖ A g := fun a => by
    obtain ⟨K, hK, hKc⟩ := r.rectK_op_eq hEC hc a
    rw [hdec, hK]
    exact hrect K (hG a.1) hKc
  choose A hA using h
  exact ⟨{ Pf := fFilt Q (Λ.blk j) (Λ.leadFaults Φ j)
           Q := fun k => physFilt Q (Λ.lblk k) 1 (ecFaults Φ k).card
           Qi := fun b => physFilt Q b 1 0
           A := A
           Pf_herm := fFilt_isHermitian Q _ _
           Pf_idem := fFilt_mul_self Q _ _
           Pf_local := fFilt_supp Q _ _
           lead := fun k hk => physFilt_lead Q fun a => by
             obtain ⟨N, hN, h⟩ := hEC k a
             exact ⟨N, hN, hp _ _ _ (hc.card_ecFaults_le hk) h⟩
           fresh := fun b _ _ => by
             rw [hinit]
             exact physFilt_fresh Q isHermitian_one (by rw [place1_one, Matrix.one_mul]) (hσf b)
           filt := fun σ hσ hσi => by
             rw [hdec]
             exact location_one_kronecker_fFilt_mul_eq Q (hff j) hσ hσi
           rect := hA }⟩

/-- **Theorem 14.1 for blocks with different codes, up to the labels, with local filters**
(Gottesman, Theorem 14.1, eqs. (14.9)–(14.14), with Section 15.3.1): for the simulation of a
channel circuit by blocks with the codes `Q b` and any initial syndrome state passing the
`0`-filters, every exRec with at most `t` faults is correct up to the labels: every Kraus
operator of its rectangle acts on the inputs passing the filters of its leading EC gadgets and
fresh blocks as a sum over the labels of the Kraus operators of the ideal channel times
operators on the syndromes, the syndrome filter acting on the blocks of the location only. -/
theorem mbSimCoh_correctL (hff : Λ.FedOrFresh)
    (hσf : ∀ b, place1 b ((Q b).filt 0) * σ0 = σ0) :
    (mbSimCoh Q C Λ t Le Lg σ0 hσ0 hσ1).CorrectCohL
      (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) :=
  fun _ r _ _ hgood =>
    have hc := Layout.fewFaults_of_not_countBad hgood
    exists_cohGoodData_of_fewFaults Q rfl rfl hσf hff
      (p := fun b N s => (Q b).IsECb t N s) (fun _ _ _ hs h => h.ecrp hs) r hc
      (fun k => (r.ec_adm k).2) (r.gad_adm _).2 fun K hG hK => rectF_correct Q hG hc.1 K hK

end BlockCode

end HilbertMB

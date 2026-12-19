/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.TwoCode
import FTQCSkel.FT.MFUniversal.TwoSim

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

* `BlockCode.listK_op_eqF`: EC gadgets on distinct blocks compose to a product operator.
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

omit [Fintype Lk] in
variable {Q} in
/-- **The EC gadgets of links on distinct blocks compose to a product operator**, each factor
the identity or an EC gadget of the code of its block. -/
theorem listK_op_eqF {Φ : Finset (Site n Lk Le Lg)}
    (r : (mbSimCoh Q C Λ t Le Lg σ0 hσ0 hσ1).Realization Φ)
    (s : Finset Lk) (hs : ∀ k ∈ s, ∀ k' ∈ s, Λ.lblk k = Λ.lblk k' → k = k')
    (a : (r.listK s).idx) :
    ∃ K : B → Matrix Y Y ℂ, (r.listK s).op a = piKron K ∧
      ∀ c, K c = 1 ∨ ∃ k ∈ s, Λ.lblk k = c ∧ (Q c).IsECb t (K c) (ecFaults Φ k).card := by
  have key : ∀ l : List Lk, l.Nodup → (∀ k ∈ l, k ∈ s) →
      ∀ a : (KFam.listComp (l.map r.ec)).idx, ∃ K : B → Matrix Y Y ℂ,
        (KFam.listComp (l.map r.ec)).op a = piKron K ∧
        ∀ c, K c = 1 ∨ ∃ k ∈ l, Λ.lblk k = c ∧ (Q c).IsECb t (K c) (ecFaults Φ k).card := by
    intro l
    induction l with
    | nil =>
      intro _ _ a
      exact ⟨fun _ => 1, by rw [piKron_one]; rfl, fun _ => Or.inl rfl⟩
    | cons k₀ l ih =>
      intro hnd hsub a
      obtain ⟨K, hK, hKc⟩ := ih (List.nodup_cons.1 hnd).2
        (fun k hk => hsub k (List.mem_cons_of_mem _ hk)) a.1
      obtain ⟨N, hN, hEC⟩ := (r.ec_adm k₀).2 a.2
      have hK0 : K (Λ.lblk k₀) = 1 := by
        rcases hKc (Λ.lblk k₀) with h | ⟨k, hk, hkb, -⟩
        · exact h
        · exfalso
          have := hs k (hsub k (List.mem_cons_of_mem _ hk)) k₀ (hsub k₀ List.mem_cons_self) hkb
          exact (List.nodup_cons.1 hnd).1 (this ▸ hk)
      refine ⟨Function.update K (Λ.lblk k₀) N, ?_, fun c => ?_⟩
      · change (r.ec k₀).op a.2 * (KFam.listComp (l.map r.ec)).op a.1 = _
        rw [hK, hN, place1_mul_piKron, hK0, Matrix.mul_one]
      · by_cases hc : c = Λ.lblk k₀
        · subst hc
          exact Or.inr ⟨k₀, List.mem_cons_self, rfl, by rw [Function.update_self]; exact hEC⟩
        · rw [Function.update_of_ne hc]
          rcases hKc c with h | ⟨k, hk, hkb, hE⟩
          · exact Or.inl h
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hkb, hE⟩
  obtain ⟨K, hK, hKc⟩ := key s.toList (Finset.nodup_toList s)
    (fun k hk => Finset.mem_toList.1 hk) a
  exact ⟨K, hK, fun c => (hKc c).imp_right fun ⟨k, hk, h⟩ => ⟨k, Finset.mem_toList.1 hk, h⟩⟩

-- SKEL unit=g15.mt_exrec size=L route=as mbSimCh_correctL; rectF_correct, fDec_conj_place1_filter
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
      (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) := by
  sorry

end BlockCode

end HilbertMB

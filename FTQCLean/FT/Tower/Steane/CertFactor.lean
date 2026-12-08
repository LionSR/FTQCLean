/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.CertGate

/-!
# The certificate of the fault-free fragments of the Steane gadgets

Every fragment of the Steane gadgets, at a record where its branch operator does not annihilate
its input with frame `0`, factors through its ideal output up to a junk state on its ancillas
(`Gadgets.TableauCert0`). The record is then detector-consistent, so its syndromes are trivial
(`Steane.gateRule_syn_of_det`, `Steane.ecRule_syn_of_det`) and its tracked frame is `0`. The
kernel checks run on the numbered fragments (`Steane.numFrag`); the columnwise fragments of the
transversal gates and measurements are carried to them by `Steane.isoG`. The output is
described by a list of signed Pauli operators: the tableau run of the logical
operation on the reference qubits (gates and preparations), the eigenstate of the measured
operator with the outcome read from the record (measurements), or the input itself (error
correction). The factorization is then a finite check on data found by an elimination over `F₂`
(`Reflect.factorCert_of_checkCert`), decided by the kernel.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 12.3 and 13.1
(the Steane code, its transversal gates and measurements, its verified preparations and its
error correction); Aliferis–Gottesman–Preskill, quant-ph/0504218, §3.

## Main definitions

* `FTQCLean.Tower.Steane.steaneCert`: the certificate of the fault-free fragments.

## Main statements

* `FTQCLean.Tower.Steane.gate_cert`, `FTQCLean.Tower.Steane.prep_cert`,
  `FTQCLean.Tower.Steane.meas_cert`, `FTQCLean.Tower.Steane.ec_cert`: the factorizations.
* `FTQCLean.Tower.Steane.steaneCert_R`, `FTQCLean.Tower.Steane.steaneCert_Rec`: the
  detector-consistent records have trivial syndromes.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower.Steane

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

/-- The ancilla numbers of the gate fragment of a kind. -/
def gAnc (k : Kind) : List ℕ := (List.range 14).map (7 * k.arity + ·)

/-- The finite check of the gate fragments that neither prepare nor measure. -/
theorem gate_check (k : Kind) (hp : ¬k.IsPrep) (hm : ¬k.IsMeas) :
    checkCert (gpos k) (gAnc k) (runG k) (gateTm k) 0
      (search (gpos k) (gAnc k) (runG k) (gateTm k)) = true := by
  cases k <;> first | exact absurd trivial hp | exact absurd trivial hm | decide +kernel

/-- The factorization of the numbered copy of a gate fragment that neither prepares nor
measures. -/
theorem gate_cert_num (k : Kind) (hp : ¬k.IsPrep) (hm : ¬k.IsMeas) (t : (numFrag k).Loc → F2) :
    ∃ χ, (numFrag k).locOp t * gIn0 k = junkMat Function.Embedding.inr χ
      (encLoc (steane.gateBlk k) Sum.inr (fun _ => steaneEnc 0) *
        (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0) := by
  apply exists_eq_junkMat_of_cert
  refine factorCert_of_checkCert (numG k) (NG k) (enum_NG k) (fun _ => rfl) (gateOps k)
    (valid_gateOps k) Function.Embedding.inr (gAnc k)
    (fun j => List.mem_map.2 ⟨j, List.mem_range.2 j.isLt, rfl⟩) ?_
    (S0m k) (gateTm k) _ _ t (fun e he => fixes_S0m k hp e he _) (fixes_gateTm k hp t) 0
    ?_ _ (gate_check k hp hm)
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    exact ⟨⟨i, List.mem_range.1 hi⟩, rfl⟩
  · rw [decV_zero]
    have h := vec_encG_mul_zero (n := k.arity) (Anc := Fin 14) steaneV c8 steaneV_zero
      ((⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0)
    rw [← steaneEnc_zero] at h
    have h2 := mul_ne_zero (pow_ne_zero k.arity (show c8 ≠ 0 by simp [c8]))
      (locMat_zero_zero_ne_zero k hm)
    rw [← h] at h2
    exact h2

/-- **The factorization of a gate fragment** that neither prepares nor measures: its output is
its input followed by the logical gate, up to a junk state on the ancillas. The columnwise
fragment is carried to its numbered copy (`Steane.isoG`, `Frag.Iso.locOp_eq`). -/
theorem gate_cert (k : Kind) (hp : ¬k.IsPrep) (hm : ¬k.IsMeas) (t : (steane.gate k).Loc → F2) :
    ∃ χ, (steane.gate k).locOp t * encLoc (steane.gateBlk k) Sum.inr (fun _ => steaneEnc 0) =
      junkMat Function.Embedding.inr χ
      (encLoc (steane.gateBlk k) Sum.inr (fun j => steaneEnc (blockFrame (steane.track k 0 t) j)) *
        (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0) := by
  have h0 : steane.track k 0 t = 0 := CSS.gate_track steaneData k hm hp t
  have h1 : (fun j => steaneEnc (blockFrame (steane.track k 0 t) j)) = fun _ => steaneEnc 0 := by
    funext j
    rw [h0]
    exact congrArg steaneEnc (blockFrame_zero (B := Fin 7) j)
  have hL : (steane.gate k).locOp t = (numFrag k).locOp (t ∘ (isoG k hp).e) :=
    (isoG k hp).locOp_eq t
  rw [h1, hL]
  exact gate_cert_num k hp hm _

/-! ### Preparations -/

/-- The logical preparation on the reference qubit followed by a measurement of `Z` with
outcome `0`, as raw instructions. -/
def prepL (k : Kind) : List RawOp := [refOp k (gBase k), ⟨.measZ, gBase k, gBase k⟩]

/-- The description of the output of a preparation, as masks: the logical preparation run on the
reference qubit of the input with frame `0`. -/
def prepTm (k : Kind) : List MP := (runM (gpos k) (prepL k) 1000 (encS0m 1)).map (stripM 1000)

theorem valid_prepL (k : Kind) (hk : k.IsPrep) : ∀ o ∈ prepL k, (NR k).Valid o := by
  have : (prepL k).all (fun o => decide ((NR k).Valid o)) = true := by
    cases k <;> first | exact absurd hk id | decide
  simpa using this

theorem prod_toOps_prepL (k : Kind) (hk : k.IsPrep) :
    (((NR k).toOps (prepL k) (valid_prepL k hk)).map (·.locMat 0)).prod =
      (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
        ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj := by
  cases k <;> try exact absurd hk id
  all_goals
    refine (Num.prod_map_toOps_pair (NR _) _ _ (valid_prepL _ hk) _).trans ?_
    congr 1
    rw [← measProj_Z_zero]
    rfl

theorem prep_check (k : Kind) (hk : k.IsPrep) :
    checkCert (gpos k) (gAnc k) (runG k) (prepTm k) 0
      (search (gpos k) (gAnc k) (runG k) (prepTm k)) = true := by
  cases k <;> first | exact absurd hk id | decide +kernel

/-- The input with frame `0` of a preparation, which is fresh. -/
noncomputable def gFresh (k : Kind) :
    Matrix (Fin k.arity × Fin 7 ⊕ Fin 14 → F2) (Fin k.arity → F2) ℂ :=
  encLoc (steane.gateBlk k) Sum.inr (fun _ => freshEnc steane.B)

/-- **The factorization of a preparation**: its output is the encoded fresh qubit prepared by the
logical preparation, up to a junk state on the ancillas. -/
theorem prep_cert (k : Kind) (hk : k.IsPrep) (t : (numFrag k).Loc → F2)
    (hE : (numFrag k).locOp t * gFresh k ≠ 0) :
    ∃ χ, (numFrag k).locOp t * gFresh k = junkMat Function.Embedding.inr χ
      (encLoc (steane.gateBlk k) Sum.inr (fun j => steaneEnc (blockFrame (gateTrack k 0 t) j)) *
        ((⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
          ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj)) := by
  have hk1 : k.arity = 1 := by cases k <;> first | exact absurd hk id | rfl
  have hR := gateRule_syn_of_det k hk
    (mem_detRecords_of_ne_zero (numFrag k) _ _ t (fun e he => fixes_S0m_prep k hk e he _) hE)
  rw [gateTrack_zero_of_syn k hR]
  simp only [blockFrame_zero]
  have hT := fixes_runM_ref (NR k) (NG k) (enum_NG k) (fun _ => rfl) (prepL k) (valid_prepL k hk)
    1000 (posRec (numFrag k) t) (posRec_numFrag_eq_zero k t) (encS0m 1) (gIn0 k)
    (fun e he => fixes_encS0m k hk1 e he _)
  rw [prod_toOps_prepL k hk] at hT
  apply exists_eq_junkMat_of_cert
  refine factorCert_of_checkCert (numG k) (NG k) (enum_NG k) (fun _ => rfl) (gateOps k)
    (valid_gateOps k) Function.Embedding.inr (gAnc k)
    (fun j => List.mem_map.2 ⟨j, List.mem_range.2 j.isLt, rfl⟩) ?_
    (S0m k) (prepTm k) _ _ t (fun e he => fixes_S0m_prep k hk e he _) hT 0
    ?_ _ (prep_check k hk)
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    exact ⟨⟨i, List.mem_range.1 hi⟩, rfl⟩
  · rw [decV_zero]
    have h := vec_encG_mul_zero (n := k.arity) (Anc := Fin 14) steaneV c8 steaneV_zero
      ((⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
        ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj)
    rw [← steaneEnc_zero] at h
    have h3 : ((⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
        ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj) 0 0 ≠ 0 := by
      rw [mul_placeAt_freshProj_zero]
      exact locMat_zero_zero_ne_zero k (by cases k <;> first | exact absurd hk id | exact id)
    have h2 := mul_ne_zero (pow_ne_zero k.arity (show c8 ≠ 0 by simp [c8])) h3
    rw [← h] at h2
    exact h2

/-! ### Measurements -/

/-- The description of the output of a measurement, as masks, after the ancillas and the
qubits of the block: the reference qubit is in the eigenstate of the measured operator with the
outcome read from the record. -/
def measLast : Kind → MP
  | .measX => ⟨2 ^ 21, 0, 0, rowPos 0 3⟩
  | _ => ⟨0, 2 ^ 21, 0, rowPos 0 3⟩

/-- The description of the output of a measurement, as masks: every qubit of the fragment is
`0` and the reference qubit is in the eigenstate of the measured operator. -/
def measTm (k : Kind) : List MP := (List.range 21).map zM ++ [measLast k]

/-- The base configuration of the output of a measurement with outcome `m`: the reference qubit
is `m` for a measurement of `Z`, and every qubit is `0` for a measurement of `X`. -/
def measCm (k : Kind) (m : F2) : ℕ :=
  match k with
  | .measZ => if m = 0 then 0 else 2 ^ 21
  | _ => 0

theorem meas_check (k : Kind) (hk : k.IsMeas) (m : F2) :
    checkCert (gpos k) (List.range 21) (runG k) (measTm k) (measCm k m)
      (search (gpos k) (List.range 21) (runG k) (measTm k)) = true := by
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;>
  cases k <;> first | exact absurd hk id | decide +kernel

/-- The output of a measurement with outcome `m` on a block in `|0…0⟩`. -/
theorem mOut_apply (k : Kind) (m : F2) (x : Fin 1 × Fin 7 ⊕ Fin 14 → F2) (y : Fin 1 → F2) :
    (encLoc (fun (j : Fin 1) (b : Fin 7) => (.inl (j, b) : Fin 1 × Fin 7 ⊕ Fin 14)) Sum.inr
      (fun _ => measEnc (Fin 7) k m) *
        ManyBody.placeAt (X := fun _ : Fin 1 => F2) 0 (measP k m)) x y =
      if x = 0 then star (measPsi k m (y 0)) else 0 := by
  rw [mul_apply]
  simp only [placeAt_fin1_apply, encLoc, Finset.univ_unique, Finset.prod_singleton, measEnc,
    measP]
  by_cases hx : x = 0
  · subst hx
    simp only [Pi.zero_apply, implies_true, ↓reduceIte, one_mul]
    have h : (fun _ : Fin 7 => (0 : F2)) = 0 := rfl
    simp only [h, ↓reduceIte]
    refine ((Equiv.funUnique (Fin 1) F2).sum_comp
      (fun w => star (measPsi k m w) * (measPsi k m w * star (measPsi k m (y 0))))).trans ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, norm_measPsi, one_mul]
  · rw [ite_eq_right (fun h => absurd h hx)]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases ha : ∀ a, x (Sum.inr a) = 0
    · have hb : (fun b => x (Sum.inl ((0 : Fin 1), b))) ≠ 0 := by
        intro hb
        apply hx
        funext q
        rcases q with ⟨j, b⟩ | a
        · rw [Subsingleton.elim j 0]
          exact congrFun hb b
        · exact ha a
      simp [hb]
    · simp [ha]

theorem dq_NG_lt (k : Kind) (hk : k.IsMeas) (i : ℕ) (hi : i < 21) :
    ∃ q, (NG k).dq i = Sum.inl q := by
  have h : i < 7 * k.arity + 14 := by
    cases k <;> first | exact absurd hk id | exact hi
  exact ⟨(numG k).dq i, by simp [NG, Num.sum, h]⟩

/-- The factorization of the numbered copy of a measurement: its output is the block in
`|0…0⟩` with the reference qubit in the eigenstate of the measured operator with the outcome read
from the record, up to a junk state on the whole fragment. -/
theorem meas_cert_num (k : Kind) (hk : k.IsMeas) (t : (numFrag k).Loc → F2)
    (hE : (numFrag k).locOp t * gIn0 k ≠ 0) :
    ∃ χ, (numFrag k).locOp t * gIn0 k = junkMat (Function.Embedding.refl _) χ
      (encLoc (steane.gateBlk k) Sum.inr (fun _ => measEnc (Fin 7) k (logicalValue (strG k t 0))) *
        (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat (logicalValue (strG k t 0))) := by
  have hp : ¬k.IsPrep := by cases k <;> first | exact absurd hk id | exact id
  have hR := synVec_strG_of_det k hk
    (mem_detRecords_of_ne_zero (numFrag k) _ _ t (fun e he => fixes_S0m k hp e he _) hE)
  have hrd := logicalValue_of_syn k hR
  generalize logicalValue (strG k t 0) = m at hrd ⊢
  rw [locMat_meas k hk]
  have hW : ∀ u : (Fin k.arity × Fin 7 ⊕ Fin 14) ⊕ Fin k.arity → F2,
      Tableau.vec (encLoc (steane.gateBlk k) Sum.inr (fun _ => measEnc (Fin 7) k m) *
      ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ (measP k m)) u =
      if (fun q => u (Sum.inl q)) = 0 then star (measPsi k m (u (Sum.inr ⟨0, k.arity_pos⟩)))
      else 0 := by
    cases k <;> first | exact absurd hk id | exact fun u => mOut_apply _ _ _ _
  have hcov : ∀ i < 22, (NG k).ι ((NG k).dq i) = i := fun i hi =>
    (enum_NG k).cover i (List.mem_range.2 (by cases k <;> first | exact absurd hk id | exact hi))
  have hdq : (NG k).dq 21 = Sum.inr ⟨0, k.arity_pos⟩ := by
    cases k <;> first | exact absurd hk id | rfl
  apply exists_eq_junkMat_of_cert
  refine factorCert_of_checkCert (numG k) (NG k) (enum_NG k) (fun _ => rfl) (gateOps k)
    (valid_gateOps k) (Function.Embedding.refl _) (List.range 21) ?_ ?_ (S0m k) (measTm k) _ _ t
    (fun e he => fixes_S0m k hp e he _) ?_ (measCm k m) ?_ _ (meas_check k hk m)
  · intro j
    have := numG_lt k j
    exact List.mem_range.2 (by cases k <;> first | exact absurd hk id | exact this)
  · cases k <;> first | exact absurd hk id | decide +kernel
  · intro g hg
    simp only [measTm, List.map_append, List.mem_append, List.map_map, List.mem_map,
      List.mem_range, List.map_cons, List.map_nil, List.mem_singleton] at hg
    rcases hg with ⟨i, hi, rfl⟩ | rfl
    · refine fixes_zM (NG k) (hcov i (by omega)) [] _ _ fun u hu => ?_
      replace hu := (hW u).symm.trans_ne hu
      obtain ⟨q, hq⟩ := dq_NG_lt k hk i hi
      rw [hq, sgnBit_nil]
      by_cases h : (fun q => u (Sum.inl q)) = 0
      · exact congrFun h q
      · exact absurd (ite_eq_right fun h' => absurd h' h) hu
    · cases k <;> try exact absurd hk id
      · refine fixes_zM (NG _) (hcov 21 (by omega)) _ _ _ fun u hu => ?_
        replace hu := (hW u).symm.trans_ne hu
        change _ = sgnBit (rowPos 0 3) (posRec (numFrag .measZ) t)
        rw [hdq, ← hrd]
        by_cases h : (fun q => u (Sum.inl q)) = 0
        · rw [ite_eq_left h] at hu
          by_contra h'
          exact hu (by simp [measPsi, h'])
        · exact absurd (ite_eq_right fun h' => absurd h' h) hu
      · refine fixes_xM (NG _) (hcov 21 (by omega)) _ _ _ fun u => ?_
        change _ = sgnC (sgnBit (rowPos 0 3) (posRec (numFrag .measX) t)) * _
        rw [hdq, ← hrd]
        refine (hW _).trans (Eq.trans ?_ (congrArg (sgnC m * ·) (hW u)).symm)
        simp only [Pi.add_apply, Pi.single_apply, reduceCtorEq, ↓reduceIte, add_zero]
        split_ifs
        · simp only [measPsi, star_mul', star_c2, star_sgnC]
          generalize u (Sum.inr ⟨0, Kind.measX.arity_pos⟩) = w
          rcases F2.eq_zero_or_eq_one m with rfl | rfl <;>
            rcases F2.eq_zero_or_eq_one w with rfl | rfl <;> norm_num
          rw [show (2 : F2) = 0 by decide, sgnC_zero, mul_one]
        · simp
  · refine (hW _).trans_ne ?_
    cases k <;> try exact absurd hk id
    · rcases F2.eq_zero_or_eq_one m with rfl | rfl
      · rw [show measCm .measZ 0 = 0 by decide, decV_zero]
        split_ifs with h
        · simp [measPsi]
        · exact absurd rfl h
      · have h1 : decV (NG .measZ) (measCm .measZ 1) = Pi.single (Sum.inr ⟨0, by decide⟩) 1 := by
          rw [show measCm .measZ 1 = 2 ^ 21 by decide, decV_two_pow _ (hcov 21 (by omega)), hdq]
        rw [h1, ite_eq_left (funext fun q => by simp)]
        simp [measPsi]
    · rw [show measCm .measX m = 0 from rfl, decV_zero]
      split_ifs with h
      · simp [measPsi, c2]
      · exact absurd rfl h

theorem not_isPrep_of_isMeas {k : Kind} (hk : k.IsMeas) : ¬k.IsPrep := by
  cases k <;> first | exact absurd hk id | exact id

/-- The string of outcomes of a columnwise measurement is the string of outcomes of its numbered
copy. -/
theorem str_eq_strG (k : Kind) (hk : k.IsMeas) (t : (steane.gate k).Loc → F2) :
    steaneData.str k t = strG k (t ∘ (isoG k (not_isPrep_of_isMeas hk)).e) 0 := by
  funext i
  have hp := not_isPrep_of_isMeas hk
  have h7 : (gateOps k).length = 7 := by cases k <;> first | exact absurd hk id | rfl
  have hi : i.val < (numFrag k).order.length := by
    simpa [numFrag, Num.frag, h7] using i.isLt
  have h := (isoG k hp).getElem_order i.val hi
  simp only [numFrag, Num.frag, List.getElem_finRange] at h
  have hl : 0 + i.val < (gateOps k).length := by omega
  have he : (isoG k hp).e ⟨0 + i.val, hl⟩ =
      (steane.gate k).order[i.val]'(by rw [(isoG k hp).length_order]; exact hi) := by
    rw [h]; congr 1; exact Fin.ext (by simp)
  simp only [strG, hl, ↓reduceDIte]
  change _ = t ((isoG k hp).e _)
  rw [he]
  cases k <;> first | exact absurd hk id | (fin_cases i <;> rfl)

/-- The readout of a measurement fragment at frame `0` is the logical value of the string of
outcomes of its numbered copy. -/
theorem readout_eq (k : Kind) (hk : k.IsMeas) (t : (steane.gate k).Loc → F2) :
    steane.readout k 0 t = logicalValue (strG k (t ∘ (isoG k (not_isPrep_of_isMeas hk)).e) 0) := by
  rw [← str_eq_strG k hk t]
  cases k <;> try exact absurd hk id
  all_goals
    change logicalValue (steaneData.str _ t + (0 : steaneData.B → F2)) = _
    exact congrArg logicalValue (add_zero _)

/-- **The factorization of a measurement**: its output is the block in `|0…0⟩` with the
reference qubit in the eigenstate of the measured operator with the outcome read from the
record, up to a junk state on the whole fragment. -/
theorem meas_cert (k : Kind) (hk : k.IsMeas) (t : (steane.gate k).Loc → F2)
    (hE : (steane.gate k).locOp t * encLoc (steane.gateBlk k) Sum.inr (fun _ => steaneEnc 0) ≠ 0) :
    ∃ χ, (steane.gate k).locOp t * encLoc (steane.gateBlk k) Sum.inr (fun _ => steaneEnc 0) =
      junkMat (Function.Embedding.refl _) χ
      (encLoc (steane.gateBlk k) Sum.inr (fun _ => measEnc (Fin 7) k (steane.readout k 0 t)) *
        (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat (steane.readout k 0 t)) := by
  have hL : (steane.gate k).locOp t =
      (numFrag k).locOp (t ∘ (isoG k (not_isPrep_of_isMeas hk)).e) :=
    (isoG k (not_isPrep_of_isMeas hk)).locOp_eq t
  rw [readout_eq k hk t, hL]
  rw [hL] at hE
  exact meas_cert_num k hk _ hE

/-- The ancilla numbers of error correction. -/
def eAnc : List ℕ := (List.range 35).map (7 + ·)

set_option maxRecDepth 4000 in
theorem ec_check : checkCert epos eAnc runE ecS0m 0 (search epos eAnc runE ecS0m) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
/-- **The factorization of error correction**: its output is its input, up to a junk state on
the ancillas. -/
theorem ec_cert (t : ecFrag.Loc → F2)
    (hE : steane.ec.locOp t * encLoc steane.ecBlk Sum.inr (fun _ => steaneEnc 0) ≠ 0) :
    ∃ χ, steane.ec.locOp t * encLoc steane.ecBlk Sum.inr (fun _ => steaneEnc 0) =
      junkMat Function.Embedding.inr χ
        (encLoc steane.ecBlk Sum.inr (fun _ => steaneEnc (ecTrack 0 t))) := by
  have hR := ecRule_syn_of_det
    (mem_detRecords_of_ne_zero ecFrag _ _ t (fun e he => fixes_ecS0m e he _) hE)
  rw [ecTrack_zero_of_syn hR]
  apply exists_eq_junkMat_of_cert
  refine factorCert_of_checkCert numE NE enum_NE (fun _ => rfl) ecOps valid_ecOps
    Function.Embedding.inr eAnc
    (fun j => List.mem_map.2 ⟨j, List.mem_range.2 j.isLt, rfl⟩) ?_
    ecS0m ecS0m _ _ t (fun e he => fixes_ecS0m e he _) (fun e he => fixes_ecS0m e he _) 0
    ?_ _ ec_check
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    exact ⟨⟨i, List.mem_range.1 hi⟩, rfl⟩
  · have h : c8 ≠ 0 := by simp [c8]
    rw [← kerInd_zero NE HE c8, ← vec_eIn, ← decV_zero NE] at h
    exact h

/-! ### The certificate -/

theorem steaneEnc_eq (f : Symp (Fin 7) F2) :
    steaneEnc f = Pauli.toMatrix (GenPauli.ofSymp f) * steaneEnc 0 := by
  rw [steaneEnc_zero]
  rfl

/-- **The certificate of the fault-free fragments of the Steane gadgets** at frame `0`. -/
noncomputable def steaneCert : steane.TableauCert0 where
  enc := steaneEnc
  enc_isometry := steaneEnc_isometry
  enc_frame := steaneEnc_eq
  measEnc := measEnc (Fin 7)
  measEnc_zero _ _ _ _ h := measEnc_ne_zero _ h
  measEnc_proj := measEnc_proj (Fin 7)
  gate_cert k hp hm t _ := gate_cert k hp hm t
  prep_cert k hk t hE := by
    cases k <;> first | exact absurd hk id | exact prep_cert _ hk t hE
  meas_cert k hk t hE := meas_cert k hk t hE
  ec_cert t hE := ec_cert t hE
  S₀ k := (S0m k).map (decP (NG k))
  ecS₀ := ecS0m.map (decP NE)
  S₀_fixes k hk := fixes_S0m k hk
  S₀_fixes_prep k hk := fixes_S0m_prep k hk
  ecS₀_fixes := fixes_ecS0m

end FTQCLean.Tower.Steane

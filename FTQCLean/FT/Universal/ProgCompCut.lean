/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ProgCompSlices

/-!
# The consumer at a cut of the filled program of a composite

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 and
Sections 13.4 and 15.8.3. The program on qubits of a composite of factories and a consumer
(`FProg.prog`) runs in the time steps `progTime` of a schedule `θ` of the composite, with wait
locations filling the idle steps (`QSpec.wfill`). Cut it before the step `2 i + 2`, with faults
only at injections, none of them in a malignant set of leaves of a factory. Let `X` be the qubits
of the consumer used before the step `i`, and let the factories of the magic qubits of `X` have run
before `i`. Then the runs of the prefix with the outcomes `b` have their slices along `X`
proportional to one vector of the qubits of `X`: the consumer before `i` on the branch of the
outcomes that `b` shows at the measurements of the records, applied to `|T⟩` on the magic qubits
and `|0⟩` on the others (`FProg.act_wfill_le_sliceSub`).

## Main definitions

* `FProg.recBit`: the outcome that the bits at the locations of the program show for the record of
  a location of the circuit.
* `FProg.usedX`: the qubits of the consumer used before a step.

## Main statements

* `FProg.exists_kind_measZ`: every measurement of the circuit has the measurement of its record in
  the program.
* `FProg.act_wfill_le_sliceSub`: **the slices of the runs of the prefix of the filled program.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.4 and 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

namespace FProg

open CSSTower HTower STower MTower MInj SteaneCh DistillTower DistillCircuit Kit

variable {Out : Type}

/-! ### The records in the program -/

section Records

variable (A : FCircuit Out) (J : Finset A.C.Q)

/-- **The measurement of the record of a measurement of the circuit is a location of the
program.** -/
theorem exists_kind_measZ {x : A.C.L × Op A.C.Q} (hx : x ∈ A.C.prog) (hm : isMeas x.2 = true) :
    ∃ j, (prog A J).kind j = .measZ (.inr (some x.1)) := by
  obtain ⟨l, op⟩ := x
  cases op with
  | meas q =>
    have hmem : (QK.measZ (.inr (some l)) : QK (UQ A)) ∈ progKs A J := by
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(l, .meas q), hx, ?_⟩)
      simp [trOp]
    obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨⟨n, by omega⟩, ?_⟩
    change kindOfList _ (progKs A J) n = _
    rw [kindOfList, List.getD_eq_getElem _ _ hn, he]
  | prep q => simp [isMeas] at hm
  | cnot a b h => simp [isMeas] at hm
  | wait q => simp [isMeas] at hm

open Classical in
/-- **The outcome of the record of the location `l`** shown by the bits `b` at the locations of
the program: the bit at a measurement of the record. -/
noncomputable def recBit (b : Fin ((progKs A J).length + 2) → F2) (l : A.C.L) : F2 :=
  if h : ∃ j, (prog A J).kind j = .measZ (.inr (some l)) then b h.choose else 0

variable {A J}

/-- Outcomes that agree with the bits at the measurements of the records are the outcomes of the
records. -/
theorem recBit_eq {b : Fin ((progKs A J).length + 2) → F2} {o : A.C.L → F2}
    (ho : ∀ j l, (prog A J).kind j = .measZ (.inr (some l)) → o l = b j) {l : A.C.L}
    (h : ∃ j, (prog A J).kind j = .measZ (.inr (some l))) : recBit A J b l = o l := by
  unfold recBit
  split_ifs
  exact (ho _ _ h.choose_spec).symm

end Records

/-! ### The first steps of the qubits -/

section First

variable {L Q : Type} [DecidableEq Q] (θ : L → ℕ) (P : List (L × Op Q)) (q : Q)

/-- A qubit used by a location before the step `i` is first used before `i`. -/
theorem firstT_lt_of_mem {i : ℕ} {y : L × Op Q} (hy : y ∈ P) (hq : q ∈ y.2.supp)
    (hi : θ y.1 < i) : firstT θ P q < i :=
  ((firstT_spec θ hy hq).2 y hy hq).trans_lt hi

/-- A qubit used only before the step `i > 0` is first used before `i`. -/
theorem firstT_lt_of_forall {i : ℕ} (h : ∀ y ∈ P, q ∈ y.2.supp → θ y.1 < i) (hi : 0 < i) :
    firstT θ P q < i := by
  by_cases hex : ∃ y ∈ P, q ∈ y.2.supp
  · obtain ⟨y, hy, hq⟩ := hex
    exact firstT_lt_of_mem θ P q hy hq (h y hy hq)
  · push Not at hex
    have hnil : (P.filter fun x => decide (q ∈ x.2.supp)) = [] :=
      List.filter_eq_nil_iff.2 fun y hy => by simpa using hex y hy
    rw [firstT, hnil]
    simpa using hi

end First

theorem supp_map {Q Q' : Type} (g : Q → Q') (hg : Function.Injective g) (op : Op Q) :
    (op.map g hg).supp = op.supp.map g := by
  cases op <;> rfl

/-! ### The cut of the program of a composite -/

section Comp

variable {Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac)

/-- The program on qubits of the composite, its leaves reset by injections. -/
noncomputable abbrev cprog : QSpec (UQ (comp A M F)) (progKs (comp A M F) (leafSet A M F)).length
    Out :=
  prog (comp A M F) (leafSet A M F)

/-- The time steps of the program of the composite for the schedule `θ`. -/
noncomputable abbrev ctime (θ : (comp A M F).C.L → ℕ) :
    Fin ((progKs (comp A M F) (leafSet A M F)).length + 2) → ℕ :=
  progTime (comp A M F) (leafSet A M F) θ

/-- **The qubits of the consumer used before the step `i`.** -/
noncomputable def usedX (θ : (comp A M F).C.L → ℕ) (i : ℕ) : Finset A.C.Q :=
  ((A.C.prog.filter fun x => decide (θ (.inr x.1) < i)).flatMap fun x => x.2.supp).toFinset

variable {A M F}

theorem mem_usedX {θ : (comp A M F).C.L → ℕ} {i : ℕ} {q : A.C.Q} :
    q ∈ usedX A M F θ i ↔ ∃ x ∈ A.C.prog, θ (.inr x.1) < i ∧ q ∈ x.2.supp := by
  simp [usedX, List.mem_flatMap, and_assoc]

/-- The outcomes read by the branch of the consumer before `i` are those of the records. -/
theorem consV_recBit {θ : (comp A M F).C.L → ℕ} {i : ℕ} {J : Finset (comp A M F).C.Q}
    {b : Fin ((progKs (comp A M F) J).length + 2) → F2} {o : (comp A M F).C.L → F2}
    (ho : ∀ j l, (prog (comp A M F) J).kind j = .measZ (.inr (some l)) → o l = b j) :
    consV A M F θ i o = consV A M F θ i (recBit (comp A M F) J b) := by
  funext l
  simp only [consV]
  cases hc : (decide (θ (.inr l) < i) && A.C.prog.any fun x => decide (x.1 = l) && isMeas x.2)
  · simp
  · rw [Bool.and_eq_true, any_meas_iff] at hc
    obtain ⟨-, op, hop, hm⟩ := hc
    rw [recBit_eq ho (exists_kind_measZ (comp A M F) J (x := (.inr l, op.map Sum.inl
      Sum.inl_injective)) (mem_consBlk A M F hop) (by rwa [isMeas_map]))]

/-- **The slices of the runs of the prefix of the filled program of a composite along the qubits
used by the consumer** (Gottesman, Definition 10.1 and Sections 13.4, 15.8.3). The program of the
composite, its leaves reset by injections, runs in the time steps of the schedule `θ`, its idle
steps filled with wait locations; its prefix is cut before the step `2 i + 2`. The faults `Fw` are
at injections, those of no factory form a malignant set, and the bits `b` vanish off the
measurements. Let the factory of every magic qubit used by the consumer before `i` have run before
`i`, and let the preparations of the consumer be on qubits that are not magic and that no earlier
location touches. Then the runs of the prefix with the bits `b` map every vector to one whose slices
along the qubits `X` used by the consumer before `i` are multiples of the consumer before `i` on the
branch of the records shown by `b`, applied to `|T⟩` on the magic qubits and `|0⟩` on the others. -/
theorem act_wfill_le_sliceSub (hP : Plain (comp A M F)) (θ : (comp A M F).C.L → ℕ) (i : ℕ)
    (hfin : ∀ r, M.ι r ∈ usedX A M F θ i → ∀ l, θ (.inl (r, l)) < i)
    (hfresh : A.C.prog.Pairwise fun y x => ∀ q, x.2 = .prep q → q ∉ y.2.supp)
    (hprep : ∀ x ∈ A.C.prog, ∀ q, x.2 = .prep q → ∀ r, M.ι r ≠ q)
    (Fw : Fin (((cprog A M F).wn
      (ctime A M F θ)) + 2) → Prop)
    (bw : Fin (((cprog A M F).wn
      (ctime A M F θ)) + 2) → F2)
    (hFw : ∀ y, Fw y → (((cprog A M F).wfill
      (ctime A M F θ)).kind y).IsInj)
    (hbw : ∀ y, (∀ q, ((cprog A M F).wfill
      (ctime A M F θ)).kind y ≠ .measZ q) → bw y = 0)
    (hgood : ∀ r, ∀ S ∈ F.mal, ¬ ∀ x ∈ S,
      Fw ((cprog A M F).wpos (ctime A M F θ)
        (rpos (comp A M F) (leafSet A M F) (.inl (leafQ A M F (r, x)))))) :
    act (runOps (((List.finRange (((cprog A M F).wn
        (ctime A M F θ)) + 2)).filter fun y =>
          decide (((cprog A M F).wtime
            (ctime A M F θ)) y < 2 * i + 2)).map fun y =>
        ((((cprog A M F).wfill
          (ctime A M F θ)).kind y).op, Fw y, bw y)) 0) ⊤ ≤
      sliceSub (splitX (compX A M F (usedX A M F θ i)))
        (ℂ ∙ preVec A M F (usedX A M F θ i) θ i (consV A M F θ i
          (recBit (comp A M F) (leafSet A M F) (bw ∘
            (cprog A M F).wpos
              (ctime A M F θ))))) := by
  classical
  set wp := (cprog A M F).wpos (ctime A M F θ) with hwp
  set rp := rpos (comp A M F) (leafSet A M F) with hrp
  rw [act_le]
  intro N hN y _
  have h1 := QSpec.runOps_wfill_le _ _ (2 * i + 2) Fw bw hFw 0 hN
  have hF' : ∀ j, Fw (wp j) → ((cprog A M F).kind j).IsInj := fun j h => by
    have := hFw _ h
    rwa [hwp, QSpec.wfill_kind_wpos] at this
  have hb' : ∀ j, (∀ q, (cprog A M F).kind j ≠ .measZ q) → bw (wp j) = 0 :=
    fun j h => hbw _ fun q => by rw [hwp, QSpec.wfill_kind_wpos]; exact h q
  obtain ⟨o, ho, h2⟩ := runOps_prog_filter_le (comp A M F) (leafSet A M F) θ i
    (Fw ∘ wp) (bw ∘ wp) hF' hb' (comp A M F).C.nodup
  have hFl : ∀ u, ((Fw ∘ wp) ∘ rp) u →
      u ∈ (leafSet A M F).map ⟨Sum.inl, Sum.inl_injective⟩ := fun u hu => by
    have h := hF' _ hu
    rw [hrp, (progSt_rpos (comp A M F) (leafSet A M F) θ u).1, resetK] at h
    split_ifs at h with hm
    · exact hm
    · exact absurd h (by simp [QK.IsInj])
  have hpos : ∀ r, M.ι r ∈ usedX A M F θ i → 0 < i := fun r hr => by
    obtain ⟨x, -, hx, -⟩ := mem_usedX.1 hr
    omega
  have hX0 : ∀ q ∈ usedX A M F θ i, (∀ r, M.ι r ≠ q) →
      (Sum.inl q : (comp A M F).C.Q) ∉ leafSet A M F ∧
      resetT (comp A M F) θ (.inl (.inl q)) < 2 * i + 2 := fun q hq hq' => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨⟨r, x⟩, -, he⟩ := Finset.mem_image.1 h
      exact hq' r (gr_eq_inl he)
    · obtain ⟨x, hx, hxi, hqx⟩ := mem_usedX.1 hq
      have := firstT_lt_of_mem θ (compProg A M F) (Sum.inl q) (mem_consBlk A M F hx)
        (by rw [supp_map]; exact List.mem_map_of_mem hqx) hxi
      simp only [resetT]
      omega
  have hXT : ∀ r, M.ι r ∈ usedX A M F θ i → (∀ l, θ (.inl (r, l)) < i) ∧
      (∀ x, leafQ A M F (r, x) ∈ leafSet A M F ∧
        resetT (comp A M F) θ (.inl (leafQ A M F (r, x))) < 2 * i + 2) ∧
      ∀ S ∈ F.mal, ¬ S ⊆ univ.filter fun x =>
        ((Fw ∘ wp) ∘ rp) (.inl (leafQ A M F (r, x))) :=
      fun r hr => by
    refine ⟨hfin r hr, fun x => ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩,
      fun S hS hsub => hgood r S hS fun x hx => (Finset.mem_filter.1 (hsub hx)).2⟩
    suffices h : firstT θ (compProg A M F) (leafQ A M F (r, x)) < i by
      simp only [resetT]
      omega
    by_cases hout : F.leaf x = F.out
    · obtain ⟨y, hy, hyi, hqy⟩ := mem_usedX.1 hr
      refine firstT_lt_of_mem θ (compProg A M F) _ (mem_consBlk A M F hy) ?_ hyi
      rw [supp_map, leafQ, hout, gr_out]
      exact List.mem_map_of_mem hqy
    · refine firstT_lt_of_forall θ (compProg A M F) _ (fun z hz hqz => ?_) (hpos r hr)
      rcases mem_compProg hz with ⟨r', w, -, rfl⟩ | ⟨w, -, rfl⟩
      · rw [supp_map] at hqz
        obtain ⟨a, -, ha⟩ := List.mem_map.1 hqz
        have e : gr A M F r (F.leaf x) = .inr (r, F.leaf x) := by simp [gr, hout]
        rw [leafQ, e] at ha
        obtain ⟨hr', -⟩ := gr_eq_inr ha
        rw [hr']
        exact hfin r hr _
      · rw [supp_map] at hqz
        obtain ⟨a, -, ha⟩ := List.mem_map.1 hqz
        have e : gr A M F r (F.leaf x) = .inr (r, F.leaf x) := by simp [gr, hout]
        rw [leafQ, e] at ha
        exact absurd ha Sum.inl_ne_inr
  have hcons : ∀ x ∈ A.C.prog, θ (.inr x.1) < i → ∀ q ∈ x.2.supp, q ∈ usedX A M F θ i :=
    fun x hx hxi q hq => mem_usedX.2 ⟨x, hx, hxi, hq⟩
  have h4 := mulVec_mem_sliceSub_prefix A M F hP (leafSet A M F) θ i
    ((Fw ∘ wp) ∘ rp) hFl (usedX A M F θ i)
    hX0 hXT hcons hfresh hprep o (h2 h1) y
  rwa [consV_recBit ho] at h4

end Comp

end FProg

end MemTower

end HilbertMB

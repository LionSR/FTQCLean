/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.Events

/-!
# The probabilities of the circuit sum to one

Every event of the circuit is a complete measurement that depends only on earlier outcomes. So the
Born probabilities `ConstantOverheadProtocol.circuitProb` of all records and values sum to one. This
holds for every set of faulty locations. It does not need that the factories succeed.

## Main statements

* `ConstantOverheadProtocol.sum_cellOp`: every event is a complete measurement.
* `ConstantOverheadProtocol.foldl_ext`: the errors at the outputs of the teleportations can act just
  before the next round, when all outcomes on which they depend are known.
* `ConstantOverheadProtocol.sum_circuitProb_eq_one`: the probabilities sum to one.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 2–7. The source describes the protocol in words. The operators and the
order of the events are the formulation of this library.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule CSSTower
  STower MTower MagicRealize CDist DistillTower QCoh
open scoped ComplexOrder

namespace ConstantOverheadProtocol

section Total

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D a : ℕ} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
  {G : ∀ x, List (RGate (FacReg act Q D a x))} {k : ℕ} {pt : β → Fin D} {clk : JointClock G k pt}
  {Z : Type} [Fintype Z] {d : Z → RegLoc β Q Cp Cb S D}
  {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)}
  (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)
  {ctrl : Record β Q Cp Cb act D → ℕ → Fin a}
  (hctrl : ∀ (t : ℕ) r r', (∀ i : Fin D, i.val < t → r i = r' i) → ctrl r t = ctrl r' t)

/-- The operator of a location on the branch `m`, with the gate and the fault of the record `c`. -/
noncomputable def facP (E : JointStrategy clk d Φ) (c : ∀ v, Cell Cp Cb G k v)
    (l : Σ x, FacLoc G k x) (m : Bool) : Matrix (Phy G k → F2) (Phy G k → F2) ℂ :=
  DistillTower.liftM (Sigma.mk l.1) (skraus ((facC G k l.1).C.basis l.2)
    (((facC G k l.1).slice ((facC G k l.1).dec ((cellRec c).1 l.1))).had l.2)
    (((facC G k l.1).slice ((facC G k l.1).dec ((cellRec c).1 l.1))).ph l.2)
    ((facC G k l.1).C.dg l.2) ((facC G k l.1).C.opAt l.2) (E.fac (cellRec c) l.1 l.2) m)

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Z] in
/-- It depends only on outcomes of a smaller rank. -/
theorem facP_congr (E : JointStrategy clk d Φ) {c c' : ∀ v, Cell Cp Cb G k v}
    {l : Σ x, FacLoc G k x} (h : ∀ u, rk clk u < rk clk (.inl (.inl l)) → c u = c' u) (m : Bool) :
    facP E c l m = facP E c' l m := by
  obtain ⟨h1, h2, h3⟩ := facOp_params E h
  unfold facP
  rw [h1, h2, h3]

theorem cellOp_fac (E : JointStrategy clk d Φ) {c c' : ∀ v, Cell Cp Cb G k v}
    {l : Σ x, FacLoc G k x} (h : ∀ u, rk clk u < rk clk (.inl (.inl l)) → c u = c' u) :
    cellOp Pp τp Pb τb ctrl E c (.inl (.inl l)) =
      if (c (.inl (.inl l)) : Bool × Bool).1 = recBit ((facC G k l.1).C.opAt l.2)
        ((c (.inl (.inl l)) : Bool × Bool).2 + flipOf ((facC G k l.1).C.basis l.2)
          (E.fac (cellRec c') l.1 l.2)) then
        facP E c' l (c (.inl (.inl l)) : Bool × Bool).2 else 0 := by
  rw [← facP_congr E h, ← (facOp_params E h).1]
  rfl

include hctrl in
theorem cellOp_round (E : JointStrategy clk d Φ) {c c' : ∀ v, Cell Cp Cb G k v} {t : Fin D}
    (h : ∀ u, rk clk u < rk clk (.inl (.inr (.inl t))) → c u = c' u) :
    cellOp Pp τp Pb τb ctrl E c (.inl (.inr (.inl t))) =
      DistillTower.liftM (outPl G k) (roundO Pp τp Pb τb pt (ctrl (cellRec c').2)
        (ownErr E (cellRec c')) (corO G k (cellRec c').1) (cellRec c).2 t) := by
  have h2 := same_of_rk (r := rk clk (.inl (.inr (.inl t)))) (n := clk.check t)
    (Nat.le_succ _) h
  refine (roundOp_eq G k Pp τp Pb τb _ _ _ _ _).trans (congrArg _ (roundO_congr Pp τp Pb τb
    (fun i hi => ctrl_eq hctrl h2 hi.le) (fun b l hl => ownErr_eq E ?_)
    (fun b hb => corO_eq (clk := clk) ?_)
    rfl))
  · change clk.Same (clk.check (roundOf l)) _ _
    rwa [hl]
  · change clk.Same (clk.check (pt b).val) _ _
    rwa [hb]

include hctrl in
theorem cellOp_tele (E : JointStrategy clk d Φ) {c c' : ∀ v, Cell Cp Cb G k v} {t : Fin D}
    (h : ∀ u, rk clk u < rk clk (.inl (.inr (.inr t))) → c u = c' u) :
    cellOp Pp τp Pb τb ctrl E c (.inl (.inr (.inr t))) =
      DistillTower.liftM (outPl G k) (teleO (ctrl (cellRec c').2)
        (noOut (ownErr E (cellRec c'))) (corO G k (cellRec c').1) (cellRec c).2 t) := by
  have h2 := same_of_rk (r := rk clk (.inl (.inr (.inr t)))) (n := clk.bell t) (Nat.le_succ _) h
  have h3 := h2.mono (clk.check_lt t).le
  exact (teleOp_eq G k _ _ _ _).trans (congrArg _ (teleO_congr
    (fun i hi => ctrl_eq hctrl h3 hi) (fun b q => ownErr_eq E h2) (fun b q => rfl) (corO_eq h3)
    rfl))

include hctrl in
theorem cellOp_out (E : JointStrategy clk d Φ) {c c' : ∀ v, Cell Cp Cb G k v} {t : Fin D}
    (h : ∀ u, rk clk u < rk clk (.inr t) → c u = c' u) :
    cellOp Pp τp Pb τb ctrl E c (.inr t) = cellOp Pp τp Pb τb ctrl E c' (.inr t) := by
  have h2 : clk.Same (clk.check (t + 1)) (cellRec c) (cellRec c') :=
    same_of_rk (r := rk clk (.inr t)) (Nat.le_add_of_sub_le le_rfl) h
  have h3 : teleP (Q := Q) act (ctrl (cellRec c).2) t = teleP act (ctrl (cellRec c').2) t := by
    funext ⟨i, w⟩
    unfold teleP
    rw [homeO_congr fun i hi => ctrl_eq hctrl h2 (hi.le.trans (Nat.le_succ _)),
      ctrl_eq hctrl h2 (Nat.le_succ _)]
  have h4 : ∀ b q, ownErr E (cellRec c) (.inr (.inl (b, t, q))) =
      ownErr E (cellRec c') (.inr (.inl (b, t, q))) := fun b q => ownErr_eq E h2
  simp only [cellOp, outOp, h3, h4]

include hctrl in
/-- **Every event depends only on its own outcome and on those of a smaller rank.** -/
theorem cellOp_congr (E : JointStrategy clk d Φ) (v) (c c' : ∀ v, Cell Cp Cb G k v)
    (h : ∀ u, rk clk u < rk clk v → c u = c' u) (hv : c v = c' v) :
    cellOp Pp τp Pb τb ctrl E c v = cellOp Pp τp Pb τb ctrl E c' v := by
  rcases v with (l | t | t) | t
  · rw [cellOp_fac Pp τp Pb τb E h, cellOp_fac Pp τp Pb τb E (c' := c') fun _ _ => rfl, hv]
  · rw [cellOp_round Pp τp Pb τb hctrl E h,
      cellOp_round Pp τp Pb τb hctrl E (c' := c') fun _ _ => rfl]
    exact congrArg _ (roundO_congr Pp τp Pb τb (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) hv)
  · rw [cellOp_tele Pp τp Pb τb hctrl E h,
      cellOp_tele Pp τp Pb τb hctrl E (c' := c') fun _ _ => rfl]
    exact congrArg _ (teleO_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl hv)
  · exact cellOp_out Pp τp Pb τb hctrl E h

include hctrl in
/-- **Every event is a complete measurement.** -/
theorem sum_cellOp [DecidableEq (Event G k ⊕ Fin D)] (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    (E : JointStrategy clk d Φ) (v)
    (c : ∀ v, Cell Cp Cb G k v) :
    ∑ r, (cellOp Pp τp Pb τb ctrl E (Function.update c v r) v)ᴴ *
      cellOp Pp τp Pb τb ctrl E (Function.update c v r) v = 1 := by
  have h : ∀ r u, rk clk u < rk clk v → Function.update c v r u = c u := fun r u hu =>
    Function.update_of_ne (by rintro rfl; exact hu.false) _ _
  rcases v with (l | t | t) | t
  · simp only [cellOp_fac Pp τp Pb τb E (h _), Function.update_self]
    have h6 : ∑ m, (facP E c l m)ᴴ * facP E c l m = 1 :=
      sum_liftM_conj (g := fun q => (⟨l.1, q⟩ : Phy G k)) (fun q q' h => by simpa using h)
        (ATower.sum_skraus_conj _ _ _ _ _ _)
    refine Eq.trans ?_ h6
    refine (Fintype.sum_prod_type_right _).trans (sum_congr rfl fun m _ => ?_)
    refine (Fintype.sum_eq_single (recBit ((facC G k l.1).C.opAt l.2)
      (m + flipOf ((facC G k l.1).C.basis l.2) (E.fac (cellRec c) l.1 l.2)))
      fun s hs => ?_).trans ?_
    · rw [ite_eq_right hs, Matrix.mul_zero]
    · rw [ite_eq_left rfl]
  · simp only [cellOp_round Pp τp Pb τb hctrl E (h _)]
    have h6 : ∀ r, Function.update c (.inl (.inr (Sum.inl t))) r (.inl (.inr (Sum.inl t))) = r :=
      fun r => Function.update_self _ _ _
    exact sum_liftM_conj (outPl_injective G k) (sum_roundO hτ pt _ _ _ t _ h6)
  · simp only [cellOp_tele Pp τp Pb τb hctrl E (h _)]
    have h6 : ∀ r, Function.update c (.inl (.inr (Sum.inr t))) r (.inl (.inr (Sum.inr t))) = r :=
      fun r => Function.update_self _ _ _
    exact sum_liftM_conj (outPl_injective G k) (sum_teleO _ _ _ t _ h6)
  · simp only [cellOp_out Pp τp Pb τb hctrl E (h _)]
    exact sum_liftM_conj (M := Unit) (outPl_injective G k) (sum_liftM_conj (M := Unit)
      (teleP_injective _ t) (sum_conjTranspose_mul_eq_one fun ψ => by simp [vecNormSq_pmat]))

variable {V : Type} [DecidableEq V]

/-- An order that follows the finer clock is causal for the common clock. -/
theorem IsCausalOrder.of_fine {w : List (Event G k)} (h : IsCausalOrder (fine clk) w) :
    IsCausalOrder clk w where
  nodup := h.nodup
  complete := h.complete
  prog := h.prog
  main v c hv := by
    refine h.main v c ?_
    have hM : 0 < scale G k := by simp [scale]
    have h2 : ∀ c : Fin D ⊕ Fin D, Event.time (fine clk) (.inr c) =
        scale G k * Event.time clk (.inr c) := by rintro (t | t) <;> rfl
    rcases v with l | c'
    · have h3 := Nat.mul_le_mul_left (scale G k) (Nat.succ_le_of_lt hv)
      have h4 := tm_lt_scale l.1 l.2
      rw [Nat.mul_succ] at h3
      rw [h2]
      change scale G k * clk.fac l.1 l.2 + (wordTower (G l.1).get k k).tm l.2 < _
      change scale G k * clk.fac l.1 l.2 + scale G k ≤ _ at h3
      omega
    · rw [h2, h2]
      exact Nat.mul_lt_mul_of_pos_left hv hM

/-- An event, and the error at the output of a teleportation after it. -/
def ext : Event G k → List (Event G k ⊕ Fin D)
  | .inr (.inr t) => [.inl (.inr (.inr t)), .inr t]
  | v => [.inl v]

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
theorem isLocalMat_outOp (hact : ∀ t b, act t b → (pt b).val < t + 1) (ctrl : ℕ → Fin a)
    (e : RegLoc β Q Cp Cb S D → Pauli2) (t : Fin D) :
    IsLocalMat (usedBy (G := G) (k := k) pt t) (outOp G k ctrl e t) := by
  have h : ∀ w, useStep pt (outPl G k (teleP act (Q := Q) ctrl t w)).1 ≤ t := by
    intro w
    obtain ⟨i, b, q⟩ := w
    fin_cases i
    · have h0 := useStep_home (G := G) (k := k) ctrl (Nat.le_of_lt_succ (hact _ _ b.property)) q
      rwa [home_eq] at h0
    · exact le_rfl
    · exact le_rfl
  rw [outOp, ← liftM_comp _ (outPl_injective G k)]
  exact isLocalMat_liftM _ _ fun w => mem_filter.2 ⟨mem_univ _, h w⟩

/-- **The output errors can act later.** In an order of the finer clock, the error at the output of
a teleportation commutes with everything that acts before the next round. So there is an order of
the rank with the same state. -/
theorem foldl_ext (hact : ∀ t b, act t b → (pt b).val < t + 1) (E : JointStrategy clk d Φ)
    {w : List (Event G k)} (hw : IsOrder (fine clk) w) : ∃ w' : List (Event G k ⊕ Fin D),
      w'.Nodup ∧ (∀ v, v ∈ w') ∧ w'.Pairwise (fun u v => rk clk u ≤ rk clk v) ∧
      ∀ (c : ∀ v, Cell Cp Cb G k v) ρ,
        w'.foldl (fun ρ v => cellOp Pp τp Pb τb ctrl E c v * ρ *
          (cellOp Pp τp Pb τb ctrl E c v)ᴴ) ρ =
        (w.flatMap ext).foldl (fun ρ v => cellOp Pp τp Pb τb ctrl E c v * ρ *
          (cellOp Pp τp Pb τb ctrl E c v)ᴴ) ρ := by
  let le : Event G k ⊕ Fin D → Event G k ⊕ Fin D → Bool := fun u v =>
    decide (rk clk u ≤ rk clk v)
  have htr : ∀ u v w, le u v → le v w → le u w := fun u v w h h' => by
    simp only [le, decide_eq_true_eq] at *
    exact h.trans h'
  have hto : ∀ u v, le u v || le v u := fun u v => by
    simpa [le] using le_total (rk clk u) (rk clk v)
  have hp := List.mergeSort_perm (w.flatMap ext) le
  have hM : 2 ≤ scale G k := Nat.le_add_left _ _
  have hmem : ∀ {a : Event G k} {x}, x ∈ ext a → x = .inl a ∨
      ∃ t, a = .inr (.inr t) ∧ x = .inr t := by
    rintro (l | t | t) x hx <;> simp [ext] at hx ⊢ <;> tauto
  have hself : ∀ a : Event G k, (.inl a : Event G k ⊕ Fin D) ∈ ext a := by
    rintro (l | t | t) <;> simp [ext]
  have hbell : ∀ t : Fin D, rk clk (.inl (.inr (.inr t))) ≤ rk clk (.inr t) := fun t => by
    have h := Nat.mul_le_mul_left (scale G k) (Nat.succ_le_of_lt (clk.bell_lt t))
    rw [Nat.mul_succ] at h
    change scale G k * clk.bell t ≤ scale G k * clk.check (t + 1) - 1
    omega
  have hnd : (w.flatMap ext).Nodup := by
    refine List.nodup_flatMap.2 ⟨?_, hw.nodup.imp fun hab x hx hx' => ?_⟩
    · rintro (l | t | t) _ <;> simp [ext]
    · rcases hmem hx with rfl | ⟨t, rfl, rfl⟩ <;> rcases hmem hx' with h | ⟨t', rfl, h⟩
      · exact hab (Sum.inl_injective h)
      · cases h
      · cases h
      · exact hab (by rw [Sum.inr_injective h])
  refine ⟨(w.flatMap ext).mergeSort le, hp.nodup_iff.2 hnd, fun v => hp.mem_iff.2 ?_,
    (List.pairwise_mergeSort htr hto _).imp fun h => by simpa [le] using h, fun c ρ => ?_⟩
  · rcases v with v | t
    · exact List.mem_flatMap.2 ⟨v, hw.complete v, hself v⟩
    · exact List.mem_flatMap.2 ⟨.inr (.inr t), hw.complete _, by simp [ext]⟩
  symm
  refine CausalProduct.foldl_conj_congr (cellOp Pp τp Pb τb ctrl E c) hnd hp.symm ?_ ρ
  have key : (w.flatMap ext).Pairwise fun u v => Commute (cellOp Pp τp Pb τb ctrl E c u)
      (cellOp Pp τp Pb τb ctrl E c v) ∨ rk clk u ≤ rk clk v := by
    refine List.pairwise_flatMap.2 ⟨?_, (hw.sorted.and hw.nodup).imp ?_⟩
    · rintro (l | t | t) _
      · simp [ext]
      · simp [ext]
      · simp only [ext, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
        exact Or.inr (hbell t)
    · rintro u v ⟨huv, hne⟩ x hx x' hx'
      have h1 : rk clk (.inl v) ≤ rk clk x' := by
        rcases hmem hx' with rfl | ⟨t, rfl, rfl⟩
        · exact le_rfl
        · exact hbell t
      rcases hmem hx with rfl | ⟨t, rfl, rfl⟩
      · exact Or.inr (le_trans huv h1)
      · have h3 : ∀ {n}, clk.check (t + 1) ≤ n → scale G k * n ≤ rk clk (.inl v) →
            rk clk (.inr t) ≤ rk clk x' := fun {n} hn h => by
          have h4 := Nat.mul_le_mul_left (scale G k) hn
          change scale G k * clk.check (t + 1) - 1 ≤ _
          omega
        rcases v with l | t' | t'
        · left
          rcases hmem hx' with rfl | ⟨t', h, -⟩
          swap
          · cases h
          have h4 : IsLocalMat ((opSupp ((facC G k l.1).C.opAt l.2)).image (Sigma.mk l.1))
              (cellOp Pp τp Pb τb ctrl E c (.inl (.inl l))) := by
            simp only [cellOp]
            split_ifs
            · exact isLocalMat_facOp _ _ _ _
            · exact isLocalMat_zero _
          refine ((h4.commute (isLocalMat_outOp hact _ _ t))
            (disjoint_left.2 fun q hq hq' => ?_)).symm
          obtain ⟨b, -, rfl⟩ := mem_image.1 hq
          have h5 := (fine clk).deliver l.1 l.2
          have h6 := (fine clk).check_mono (mem_filter.1 hq').2
          have h7 := (fine clk).check_lt t
          exact absurd (h5.trans_le h6) (not_lt.2 (h7.le.trans huv))
        · refine Or.inr (h3 (n := clk.check t') (clk.check_mono ?_) le_rfl)
          exact (fine clk).bell_lt_check (lt_of_le_of_ne huv (by
            intro h
            cases time_main_injective (fine clk) (a₁ := .inr t) (a₂ := .inl t') h))
        · refine Or.inr (h3 (n := clk.bell t') ((clk.check_mono ?_).trans (clk.check_lt t').le)
            le_rfl)
          exact (fine clk).bell_lt_bell (lt_of_le_of_ne huv fun h => hne (congrArg Sum.inr
            (time_main_injective (fine clk) h)))
  refine List.pairwise_iff_forall_sublist.2 fun {u v} huv => ?_
  exact (List.pairwise_iff_forall_sublist.1 key huv).imp_right fun h =>
    List.pair_sublist_mergeSort htr hto (decide_eq_true h) huv

/-- The probability of a record and a branch, from the operators of the events. A branch whose
record is another one has the probability zero. -/
theorem foldl_cellOp (E : JointStrategy clk d Φ) {w : List (Event G k)} (hc : ∀ v, v ∈ w)
    (c : ∀ v, Cell Cp Cb G k v) :
    trace ((w.flatMap ext).foldl (fun ρ v => cellOp Pp τp Pb τb ctrl E c v * ρ *
          (cellOp Pp τp Pb τb ctrl E c v)ᴴ) (firstState G k)) =
      if ∀ x, ((facC G k x).slice ((facC G k x).dec ((cellRec c).1 x))).qrecord
          (E.fac (cellRec c) x) (cellBr c x) = (cellRec c).1 x then
        trace (endState Pp τp Pb τb ctrl E w (cellRec c) (cellBr c)) else 0 := by
  have hq : ∀ x l, ((facC G k x).slice ((facC G k x).dec ((cellRec c).1 x))).qrecord
      (E.fac (cellRec c) x) (cellBr c x) l = recBit ((facC G k x).C.opAt l) (cellBr c x l +
        flipOf ((facC G k x).C.basis l) (E.fac (cellRec c) x l)) := fun x l =>
    qrec_apply _ _ (facC G k x).C.nodup _ ((facC G k x).C.opAt_mem l)
  split_ifs with h
  · unfold endState
    rw [List.foldl_flatMap]
    refine congrArg trace (List.foldl_ext _ _ _ fun ρ v _ => ?_)
    rcases v with l | t | t
    · have h2 : cellOp Pp τp Pb τb ctrl E c (.inl (.inl l)) =
          eventOp Pp τp Pb τb ctrl E (cellRec c) (cellBr c) (.inl l) :=
        ite_eq_left ((congrFun (h l.1) l.2).symm.trans (hq l.1 l.2))
      simp only [ext, List.foldl_cons, List.foldl_nil, h2]
    · rfl
    · have h2 := outOp_mul (ctrl (cellRec c).2) (ownErr E (cellRec c)) (cellRec c) t
      simp only [ext, List.foldl_cons, List.foldl_nil, cellOp, eventOp]
      rw [← h2, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  · push Not at h
    obtain ⟨x, hx⟩ := h
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    have h2 : cellOp Pp τp Pb τb ctrl E c (.inl (.inl ⟨x, l⟩)) = 0 :=
      ite_eq_right fun h => hl ((hq x l).trans h.symm)
    rw [CausalProduct.foldl_conj, List.prod_eq_zero, Matrix.zero_mul, Matrix.zero_mul, trace_zero]
    refine List.mem_map.2 ⟨_, List.mem_reverse.2 (List.mem_flatMap.2 ⟨_, hc (.inl ⟨x, l⟩), ?_⟩), h2⟩
    simp [ext]

/-- **The probabilities of the circuit sum to one**, for every set of faulty locations and every
strategy of the adversary. A factory may fail. -/
theorem sum_circuitProb_eq_one [Fintype V]
    (hctrl : ∀ (t : ℕ) r r', (∀ i : Fin D, i.val < t → r i = r' i) → ctrl r t = ctrl r' t)
    (hτ : IsMeasuringCSS Pp.H Pb.H τp τb) (hact : ∀ t b, act t b → (pt b).val < t + 1)
    (decB : ∀ T, Decoder (spacetime Pb T))
    (read : Record β Q Cp Cb act D → (β × Q → F2) → V) (E : JointStrategy clk d Φ)
    {w : List (Event G k)} (hw : IsCausalOrder clk w) :
    ∑ v, ∑ y, circuitProb Pp τp Pb τb decB ctrl read E w y v = 1 := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_isOrder (fine clk)
  obtain ⟨w', h1, h2, h3, h4⟩ := foldl_ext (ctrl := ctrl) Pp τp Pb τb hact E hw₀
  have h5 := CausalProduct.sum_trace_foldl (R := Cell Cp Cb G k)
    (K := cellOp Pp τp Pb τb ctrl E) (rk := rk clk) (cellOp_congr Pp τp Pb τb hctrl E)
    (sum_cellOp Pp τp Pb τb hctrl hτ E) h1 h2 h3 (firstState G k)
  simp only [h4, foldl_cellOp Pp τp Pb τb E hw₀.complete] at h5
  let _ : Fintype (JointRecord G k Cp Cb × FacRecord G k) := instFintypeProd _ _
  rw [trace_firstState, ← Equiv.sum_comp (cellEquiv (G := G) (k := k) (Cp := Cp) (Cb := Cb)),
    Fintype.sum_prod_type] at h5
  rw [← h5, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [circuitProb_eq Pp τp Pb τb hact decB ctrl read E hw hw₀.isCausalOrder.of_fine]
  unfold circuitProb
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : ∀ x, ((facC G k x).slice ((facC G k x).dec (y.1 x))).qrecord (E.fac y x) (m x) =
      y.1 x
  · refine Eq.trans ?_ (ite_eq_left h).symm
    exact (sum_congr rfl fun v _ => ite_eq_left h).trans (sum_fiberwise _ _ _)
  · refine Eq.trans ?_ (ite_eq_right h).symm
    exact (sum_congr rfl fun v _ => ite_eq_right h).trans sum_const_zero

end Total

end ConstantOverheadProtocol

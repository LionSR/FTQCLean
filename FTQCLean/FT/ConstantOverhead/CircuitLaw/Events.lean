/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.Complete
import FTQCLean.FT.Noise.Location.CausalInstrument

/-!
# The events of the circuit with their outcomes

Every event of the circuit `ConstantOverheadProtocol.circuitProb` gets its own outcome (`Cell`), a
rank (`rk`), and an operator (`cellOp`) that depends on this outcome and on those of events of a
smaller rank. The error at the output of a teleportation can depend on outcomes of factories that
are later than the Bell record. So it is an event of its own, just before the next round.

## Main definitions

* `ConstantOverheadProtocol.Cell`: the outcomes of an event.
* `ConstantOverheadProtocol.cellOp`: the operator of an event.
* `ConstantOverheadProtocol.rk`: the rank of an event.

## Main statements

* `ConstantOverheadProtocol.outOp_mul`: a teleportation is the one without output error, and then
  this error.
* `ConstantOverheadProtocol.same_of_rk`: outcomes of a smaller rank contain those of an
  earlier time.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 2–7. The source describes the protocol in words. The operators and the
order of the events are the formulation of this library.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule CSSTower
  STower MTower MagicRealize CDist DistillTower QCoh
open scoped ComplexOrder

namespace ConstantOverheadProtocol

section Record

/-- The cell of a measurement in the record of a branch. -/
def recBit {Q : Type} : Op Q → Bool → Bool
  | .meas _, c => c
  | _, _ => false

/-- The record of a branch at one location. -/
theorem qrec_apply {Q L : Type} [DecidableEq L] (b : L → Bool) (F : L → Fault)
    {P : List (L × Op Q)} (hn : (P.map Prod.fst).Nodup) (m : L → Bool) {p : L × Op Q}
    (hp : p ∈ P) : qrec b F P m p.1 = recBit p.2 (m p.1 + flipOf (b p.1) (F p.1)) := by
  induction P using List.reverseRecOn with
  | nil => cases hp
  | append_singleton P x ih =>
    rw [List.map_append, List.nodup_append] at hn
    rw [qrec_snoc]
    rcases List.mem_append.1 hp with h | h
    · have hx : p.1 ≠ x.1 := hn.2.2 _ (List.mem_map_of_mem h) _ (by simp)
      obtain ⟨l, op⟩ := x
      cases op with
      | meas q => exact (Function.update_of_ne hx _ _).trans (ih hn.1 h)
      | _ => exact ih hn.1 h
    · obtain rfl := List.mem_singleton.1 h
      have h2 : qrec b F P m p.1 = false := HTower.qrec_notMem b F (fun h =>
        hn.2.2 _ h p.1 (by simp) rfl) m
      obtain ⟨l, op⟩ := p
      cases op with
      | meas q => exact Function.update_self _ _ _
      | _ => exact h2

end Record

section Events

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D a : ℕ} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
  {G : ∀ x, List (RGate (FacReg act Q D a x))} {k : ℕ} {pt : β → Fin D} {clk : JointClock G k pt}
  {Z : Type} [Fintype Z] {d : Z → RegLoc β Q Cp Cb S D}
  {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)}
  (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)

variable (G k Cp Cb) in
/-- The outcomes of one event. For a location of a factory: its cell in the record, and the branch
of its measurement. The error at the output of a teleportation is an event without outcomes. -/
def Cell : Event G k ⊕ Fin D → Type
  | .inl (.inl _) => Bool × Bool
  | .inl (.inr (.inl _)) => (β × Cp → F2) × (β × Cb → F2)
  | .inl (.inr (.inr t)) => (ActReg act Q t → F2) × (ActReg act Q t → F2)
  | .inr _ => Unit

instance (v) : Fintype (Cell Cp Cb G k v) := by
  unfold Cell; split <;> infer_instance
instance (v) : DecidableEq (Cell Cp Cb G k v) := by
  unfold Cell; split <;> infer_instance
instance (v) : Nonempty (Cell Cp Cb G k v) := by
  unfold Cell; split <;> infer_instance

/-- The record of all events. -/
def cellRec (c : ∀ v, Cell Cp Cb G k v) : JointRecord G k Cp Cb :=
  (fun x l => (c (.inl (.inl ⟨x, l⟩)) : Bool × Bool).1,
    fun t => (c (.inl (.inr (.inl t))), c (.inl (.inr (.inr t)))))

/-- The branches of the measurements in the factories. -/
def cellBr (c : ∀ v, Cell Cp Cb G k v) : FacRecord G k :=
  fun x l => (c (.inl (.inl ⟨x, l⟩)) : Bool × Bool).2

/-- The cells of a record and a branch. -/
def cellEquiv : JointRecord G k Cp Cb × FacRecord G k ≃ (∀ v, Cell Cp Cb G k v) where
  toFun p v := match v with
    | .inl (.inl ⟨x, l⟩) => (p.1.1 x l, p.2 x l)
    | .inl (.inr (.inl t)) => (p.1.2 t).1
    | .inl (.inr (.inr t)) => (p.1.2 t).2
    | .inr _ => ()
  invFun c := (cellRec c, cellBr c)
  left_inv _ := rfl
  right_inv c := by
    funext v
    rcases v with (⟨x, l⟩ | t | t) | t <;> rfl

/-- The errors without those at the outputs of the teleportations. -/
def noOut (e : RegLoc β Q Cp Cb S D → Pauli2) : RegLoc β Q Cp Cb S D → Pauli2
  | .inr (.inl _) => 0
  | l => e l

/-- The error at the output of the teleportation of the step `t`, as an operator of its own. -/
noncomputable def outOp (G : ∀ x, List (RGate (FacReg act Q D a x))) (k : ℕ) (ctrl : ℕ → Fin a)
    (e : RegLoc β Q Cp Cb S D → Pauli2) (t : Fin D) :
    Matrix (Phy G k → F2) (Phy G k → F2) ℂ :=
  DistillTower.liftM (outPl G k) (DistillTower.liftM (teleP act ctrl t)
    (pmat (fun w => if w.1 = 2 then (e (.inr (.inl (w.2.1, t, w.2.2)))).1.1 else 0)
      fun w => if w.1 = 2 then (e (.inr (.inl (w.2.1, t, w.2.2)))).1.2 else 0))

/-- The operator `K` whose measured qubits are left in the basis states `mZ` and `mX`. -/
def resetM {A : Type} [Fintype A] (mX mZ : A → F2) (K : Matrix (A → F2) (Fin 3 × A → F2) ℂ) :
    Matrix (Fin 3 × A → F2) (Fin 3 × A → F2) ℂ :=
  fun u v => if (fun q => u (0, q)) = mZ ∧ (fun q => u (1, q)) = mX
    then K (fun q => u (2, q)) v else 0

/-- A Pauli operator on the output acts before or after the measured qubits are reset. -/
theorem pmat_mul_reset {A : Type} [Fintype A] [DecidableEq A] (mX mZ x z : A → F2)
    (K : Matrix (A → F2) (Fin 3 × A → F2) ℂ) :
    pmat (fun w : Fin 3 × A => if w.1 = 2 then x w.2 else 0)
        (fun w => if w.1 = 2 then z w.2 else 0) *
      resetM mX mZ K = resetM mX mZ (pmat x z * K) := by
  have h : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (a b : I → F2)
      (N : Matrix (I → F2) J ℂ) u v, (pmat a b * N) u v = F2.sign ℂ (b ⬝ᵥ (u + a)) * N (u + a) v :=
    fun a b N u v => pmat_mulVec_apply a b (fun w => N w v) u
  funext u v
  rw [h, resetM, resetM, h]
  have h0 : ∀ i : Fin 3, i ≠ 2 → ∀ q, (u + fun w : Fin 3 × A => if w.1 = 2 then x w.2 else 0) (i, q)
      = u (i, q) := fun i hi q => by simp [hi]
  have h2 : ∀ q, (u + fun w : Fin 3 × A => if w.1 = 2 then x w.2 else 0) (2, q)
      = u (2, q) + x q := fun q => by simp
  have h3 : (fun w : Fin 3 × A => if w.1 = 2 then z w.2 else 0) ⬝ᵥ
      (u + fun w : Fin 3 × A => if w.1 = 2 then x w.2 else 0) = z ⬝ᵥ ((fun q => u (2, q)) + x) := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp
  simp only [h0 0 (by decide), h0 1 (by decide), h2, h3]
  split_ifs
  · rfl
  · rw [mul_zero]

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
/-- A teleportation is the teleportation without its output error, and then this error. -/
theorem outOp_mul (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (y : JointRecord G k Cp Cb) (t : Fin D) :
    outOp G k ctrl e t * teleOp G k ctrl (noOut e) y t = teleOp G k ctrl e y t := by
  rw [teleOp_eq, teleOp_eq, outOp, ← liftM_mul (outPl_injective G k)]
  refine congrArg _ ((liftM_mul (teleP_injective ctrl t) _ (resetM (y.2 t).2.1 (y.2 t).2.2
    (teleK ctrl (noOut e) (corO G k y.1) y.2 t))).symm.trans (congrArg _ ?_))
  refine (pmat_mul_reset _ _ (fun q : ActReg act Q t =>
    (e (.inr (.inl (q.1, t, q.2)))).1.1) (fun q => (e (.inr (.inl (q.1, t, q.2)))).1.2) _).trans ?_
  have h : teleK ctrl (noOut e) (corO G k y.1) y.2 t = contract (knillEquiv _) (y.2 t).2.2
      (y.2 t).2.1 * (cnotMat 0 1 * pmat (fun w => (telePre ctrl e (corO G k y.1) t w).1)
        fun w => (telePre ctrl e (corO G k y.1) t w).2) :=
    (congrArg (· * _) (pmat_zero_zero (Q := ActReg act Q t))).trans (Matrix.one_mul _)
  rw [h]
  rfl

/-- The first state is normalized. -/
theorem trace_firstState : trace (firstState G k) = 1 := by
  refine (trace_piMat (P := fun x => (facC G k x).C.Q)
    fun x => MInj.embed (facC G k x).ι sigmaT).trans ?_
  exact prod_eq_one fun x _ => (MInj.isDensity_embed (facC G k x).inj isDensity_sigmaT).trace_eq

omit [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] in
/-- The places of the blocks depend only on earlier choices. -/
theorem homeO_congr {ctrl ctrl' : ℕ → Fin a} {n : ℕ} (h : ∀ i < n, ctrl i = ctrl' i)
    (x : β × Q) : homeO (D := D) act ctrl n x = homeO act ctrl' n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [homeO]
    rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

/-- A round depends only on the errors in it, on the earlier choices, on the corrections of the
blocks that it gets, and on its own outcomes. -/
theorem roundO_congr {ctrl ctrl' : ℕ → Fin a} {e e' : RegLoc β Q Cp Cb S D → Pauli2}
    {co co' : ∀ x, FacReg act Q D a x → F2 × F2} {y y' : Record β Q Cp Cb act D} {t : Fin D}
    (h1 : ∀ i < t.val, ctrl i = ctrl' i)
    (h2 : ∀ b l, roundOf l = t.val → e (.inl (b, l)) = e' (.inl (b, l)))
    (h3 : ∀ b, pt b = t → co (.inr b) = co' (.inr b)) (h4 : (y t).1 = (y' t).1) :
    roundO Pp τp Pb τb pt ctrl e co y t = roundO Pp τp Pb τb pt ctrl' e' co' y' t := by
  have h5 : newPauli (fun b => (pt b).val) t (fun b q => co (.inr b) q) =
      newPauli (fun b => (pt b).val) t fun b q => co' (.inr b) q := by
    unfold newPauli
    refine congrArg₂ pmat ?_ ?_ <;> funext x <;> split_ifs with h
    · exact congrArg Prod.fst (congrFun (h3 _ (Fin.ext h)) x.2)
    · rfl
    · exact congrArg Prod.snd (congrFun (h3 _ (Fin.ext h)) x.2)
    · rfl
  unfold roundO
  rw [h4, h5, roundOnly_congr h2]
  simp only [homeO_congr (D := D) (act := act) (Q := Q) h1]

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
/-- A teleportation depends only on its errors, on the choices up to its step, on the correction of
its ancilla, and on its own outcomes. -/
theorem teleO_congr {ctrl ctrl' : ℕ → Fin a} {e e' : RegLoc β Q Cp Cb S D → Pauli2}
    {co co' : ∀ x, FacReg act Q D a x → F2 × F2} {y y' : Record β Q Cp Cb act D} {t : Fin D}
    (h1 : ∀ i ≤ t.val, ctrl i = ctrl' i)
    (h2 : ∀ b q, e (.inr (.inr (b, t, q))) = e' (.inr (.inr (b, t, q))))
    (h2' : ∀ b q, e (.inr (.inl (b, t, q))) = e' (.inr (.inl (b, t, q))))
    (h3 : co (.inl (t, ctrl t)) = co' (.inl (t, ctrl t))) (h4 : (y t).2 = (y' t).2) :
    teleO ctrl e co y t = teleO ctrl' e' co' y' t := by
  have h5 : teleP (Q := Q) act ctrl t = teleP act ctrl' t := by
    funext ⟨i, w⟩
    unfold teleP
    rw [homeO_congr fun i hi => h1 i hi.le, h1 t le_rfl]
  have h6 : telePre ctrl e co t = telePre ctrl' e' co' t := by
    funext ⟨i, w⟩
    unfold telePre
    rw [h3, h2, h1 t le_rfl]
  unfold teleO teleK
  rw [h4, h5, h6]
  simp only [h2']

/-- More than the number of time steps of every factory. -/
noncomputable def scale (G : ∀ x, List (RGate (FacReg act Q D a x))) (k : ℕ) : ℕ :=
  ∑ x, (wordTower (G x).get k k).tE + 2

theorem tm_lt_scale (x) (l : FacLoc G k x) : (wordTower (G x).get k k).tm l + 1 < scale G k := by
  have h1 := inTime_wordTower (G x).get k k l
  have h2 := single_le_sum (f := fun x => (wordTower (G x).get k k).tE)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
  simp only [scale]
  omega

/-- **The clock with the time steps inside the factories.** Two locations of a factory can have the
same time on the common clock, and a gate can depend on an outcome with that time. Here the later
time step of the factory has the later time. -/
noncomputable def fine (clk : JointClock G k pt) : JointClock G k pt where
  fac x l := scale G k * clk.fac x l + (wordTower (G x).get k k).tm l
  check t := scale G k * clk.check t
  bell t := scale G k * clk.bell t
  mono x l l' h := Nat.add_le_add (Nat.mul_le_mul_left _ (clk.mono x l l' h)) h
  check_lt t := Nat.mul_lt_mul_of_pos_left (clk.check_lt t) (by simp [scale])
  bell_lt t := Nat.mul_lt_mul_of_pos_left (clk.bell_lt t) (by simp [scale])
  deliver x l := by
    have h1 := tm_lt_scale x l
    have h2 := Nat.mul_le_mul_left (scale G k) (Nat.succ_le_of_lt (clk.deliver x l))
    rw [Nat.mul_succ] at h2
    omega

/-- The rank of an event. The error at the output of a teleportation comes just before the next
round. -/
noncomputable def rk (clk : JointClock G k pt) : Event G k ⊕ Fin D → ℕ
  | .inl v => Event.time (fine clk) v
  | .inr t => scale G k * clk.check (t + 1) - 1

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
/-- **What an event can see**: the records with a smaller rank contain those of an earlier time. -/
theorem same_of_rk {c c' : ∀ v, Cell Cp Cb G k v} {n r : ℕ} (hr : scale G k * n ≤ r + 1)
    (h : ∀ u, rk clk u < r → c u = c' u) : clk.Same n (cellRec c) (cellRec c') := by
  have hM : 2 ≤ scale G k := Nat.le_add_left _ _
  have h2 : ∀ {i : ℕ}, i < n → scale G k * i + scale G k ≤ r + 1 := fun {i} hi => by
    have h3 := Nat.mul_le_mul_left (scale G k) (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at h3
    omega
  refine ⟨fun x l hl => ?_, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · refine congrArg (fun z : Bool × Bool => z.1) (h (.inl (.inl ⟨x, l⟩)) ?_)
    have h3 := h2 hl
    have h4 := tm_lt_scale x l
    change scale G k * clk.fac x l + (wordTower (G x).get k k).tm l < r
    omega
  · refine h (.inl (.inr (.inl t))) ?_
    have h3 := h2 ht
    change scale G k * clk.check t < r
    omega
  · refine h (.inl (.inr (.inr t))) ?_
    have h3 := h2 ht
    change scale G k * clk.bell t < r
    omega

/-- **The operator of an event** on its outcomes and the earlier ones. -/
noncomputable def cellOp (ctrl : Record β Q Cp Cb act D → ℕ → Fin a) (E : JointStrategy clk d Φ)
    (c : ∀ v, Cell Cp Cb G k v) : Event G k ⊕ Fin D → Matrix (Phy G k → F2) (Phy G k → F2) ℂ
  | .inl (.inl l) =>
    if (cellRec c).1 l.1 l.2 = recBit ((facC G k l.1).C.opAt l.2) (cellBr c l.1 l.2 +
        flipOf ((facC G k l.1).C.basis l.2) (E.fac (cellRec c) l.1 l.2)) then
      facOp G k (cellRec c).1 (E.fac (cellRec c)) (cellBr c) l else 0
  | .inl (.inr (.inl t)) =>
    roundOp G k Pp τp Pb τb pt (ctrl (cellRec c).2) (ownErr E (cellRec c)) (cellRec c) t
  | .inl (.inr (.inr t)) =>
    teleOp G k (ctrl (cellRec c).2) (noOut (ownErr E (cellRec c))) (cellRec c) t
  | .inr t => outOp G k (ctrl (cellRec c).2) (ownErr E (cellRec c)) t

section Causal
variable {ctrl : Record β Q Cp Cb act D → ℕ → Fin a}
  (hctrl : ∀ (t : ℕ) r r', (∀ i : Fin D, i.val < t → r i = r' i) → ctrl r t = ctrl r' t)

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
include hctrl in
theorem ctrl_eq {y y' : JointRecord G k Cp Cb} {t i : ℕ} (h : clk.Same (clk.check t) y y')
    (hi : i ≤ t) : ctrl y.2 i = ctrl y'.2 i :=
  hctrl i _ _ fun j hj => h.2.eq_of_lt j (hj.trans_le hi)

omit [Fintype Cp] [Fintype Cb] in
theorem ownErr_eq (E : JointStrategy clk d Φ) {y y' : JointRecord G k Cp Cb}
    {l : RegLoc β Q Cp Cb S D} (h : clk.Same (clk.sees l) y y') : ownErr E y l = ownErr E y' l :=
  sum_congr rfl fun z hz => E.main_causal z y y' (by rwa [(mem_filter.1 hz).2])

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
theorem corO_eq {y y' : JointRecord G k Cp Cb} {x : (Fin D × Fin a) ⊕ β}
    (h : clk.Same (clk.check (useStep pt x)) y y') : corO G k y.1 x = corO G k y'.1 x := by
  have h2 : y.1 x = y'.1 x := funext fun l => h.1 x l (clk.deliver x l)
  funext q
  simp only [corO, facCor, h2]

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
omit [Fintype Z] in
/-- The fault at a location of a factory and the gate there depend only on earlier outcomes. -/
theorem facOp_params (E : JointStrategy clk d Φ) {c c' : ∀ v, Cell Cp Cb G k v}
    {l : Σ x, FacLoc G k x} (h : ∀ u, rk clk u < rk clk (.inl (.inl l)) → c u = c' u) :
    E.fac (cellRec c) l.1 l.2 = E.fac (cellRec c') l.1 l.2 ∧
    ((facC G k l.1).slice ((facC G k l.1).dec ((cellRec c).1 l.1))).had l.2 =
      ((facC G k l.1).slice ((facC G k l.1).dec ((cellRec c').1 l.1))).had l.2 ∧
    ((facC G k l.1).slice ((facC G k l.1).dec ((cellRec c).1 l.1))).ph l.2 =
      ((facC G k l.1).slice ((facC G k l.1).dec ((cellRec c').1 l.1))).ph l.2 := by
  refine ⟨E.fac_causal _ _ _ _ (same_of_rk (r := rk clk (.inl (.inl l))) ?_ h), ?_⟩
  · change _ ≤ scale G k * clk.fac l.1 l.2 + _ + 1
    omega
  · refine (lag_wordTower (G l.1).get k k).gates (fun t ht => ?_)
      (((facC G k l.1).causal.eq_iff _ _).2 rfl) (((facC G k l.1).causal.eq_iff _ _).2 rfl)
    refine congrArg (fun z : Bool × Bool => z.1) (h (.inl (.inl ⟨l.1, t⟩)) ?_)
    have h3 : (wordTower (G l.1).get k k).tm t < (wordTower (G l.1).get k k).tm l.2 := by omega
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (clk.mono _ _ _ h3.le)) h3
end Causal

end Events

end ConstantOverheadProtocol

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.PlacedRound
import FTQCLean.FT.Tower.Unencode.LiftTensor

/-!
# The main computation as one operator on the outputs of the factories

The factories can act before the main computation (`isCausalOrder_facL`). The operators of the main
computation act on the outputs of the factories only. Their product is `mainO`.

## Main statements

* `ConstantOverheadProtocol.isCausalOrder_facL`: the order "factories, then main computation".
* `ConstantOverheadProtocol.prod_mainL`: the operators of the main computation are `mainO`.
* `ConstantOverheadProtocol.endState_append`: the last state in this order.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 2–7. The source does not state these lemmas.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule CSSTower
  STower MTower MagicRealize CDist DistillTower QCoh
open scoped ComplexOrder

namespace ConstantOverheadProtocol

section Main

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D a : ℕ} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
  (G : ∀ x, List (RGate (FacReg act Q D a x))) (k : ℕ)
  (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)

/-- The outputs of the factories in the register of all qubits. -/
noncomputable def outPl (q : OutReg act Q D a) : Phy G k := ⟨q.1, (facC G k q.1).o q.2⟩

theorem outPl_injective : Function.Injective (outPl G k) := by
  rintro ⟨x, q⟩ ⟨x', q'⟩ h
  obtain rfl : x = x' := congrArg Sigma.fst h
  have h1 : (facC G k x).o q = (facC G k x).o q' := by simpa [outPl] using h
  rw [(facC G k x).oinj h1]

theorem home_eq (ctrl : ℕ → Fin a) (n : ℕ) (x : β × Q) :
    home G k ctrl n x = outPl G k (homeO act ctrl n x) := by
  obtain ⟨b, q⟩ := x
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [home, homeO]
    split_ifs
    · rfl
    · exact ih

/-- The operator `roundOp` on the outputs of the factories, with the known corrections `co`. -/
noncomputable def roundO (pt : β → Fin D) (ctrl : ℕ → Fin a)
    (e : RegLoc β Q Cp Cb S D → Pauli2) (co : ∀ x, FacReg act Q D a x → F2 × F2)
    (y : Record β Q Cp Cb act D) (t : Fin D) :
    Matrix (OutReg act Q D a → F2) (OutReg act Q D a → F2) ℂ :=
  open Classical in
  if ∀ b, t < pt b → (∀ i, (y t).1.1 (b, i) = 0) ∧ ∀ j, (y t).1.2 (b, j) = 0 then
    DistillTower.liftM (fun x : Born (fun b => (pt b).val) (t + 1) × Q =>
        homeO act ctrl t (x.1.val, x.2))
      (matOf (extractionRound (blockMat _ Pp.H) (blockSched _ τp) (blockMat _ Pb.H)
          (blockSched _ τb)
          (fun n => blkPauli Subtype.val 0 ((noisyFaults Pp τp Pb τb (roundOnly e t)).val.1 t n))
          (fun n => blkPauli Subtype.val 0 ((noisyFaults Pp τp Pb τb (roundOnly e t)).val.2 t n))
          (onBlk Subtype.val (y t).1.1) (onBlk Subtype.val (y t).1.2)) *
        newPauli (fun b => (pt b).val) t fun b q => co (.inr b) q)
  else 0

/-- The places of a teleportation among the outputs of the factories. -/
def teleP (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (ctrl : ℕ → Fin a) (t : Fin D)
    (w : Fin 3 × ActReg act Q t) : OutReg act Q D a :=
  match w.1 with
  | 0 => homeO act ctrl t (w.2.1, w.2.2)
  | 1 => ⟨.inl (t, ctrl t), ((0, w.2) : Fin 2 × ActReg act Q t)⟩
  | 2 => ⟨.inl (t, ctrl t), ((1, w.2) : Fin 2 × ActReg act Q t)⟩

/-- The Pauli operators before the gates of a teleportation: the known correction of the ancilla
and the error at its measured half. -/
def telePre (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (co : ∀ x, FacReg act Q D a x → F2 × F2) (t : Fin D) (w : Fin 3 × ActReg act Q t) : F2 × F2 :=
  match w.1 with
  | 0 => 0
  | 1 => co (.inl (t, ctrl t)) ((0, w.2) : Fin 2 × ActReg act Q t) +
      (e (.inr (.inr (w.2.1, t, w.2.2)))).1
  | 2 => co (.inl (t, ctrl t)) ((1, w.2) : Fin 2 × ActReg act Q t)

/-- The Kraus operator of a teleportation, from the three blocks to the output. -/
noncomputable def teleK (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (co : ∀ x, FacReg act Q D a x → F2 × F2) (y : Record β Q Cp Cb act D) (t : Fin D) :
    Matrix (ActReg act Q t → F2) (Fin 3 × ActReg act Q t → F2) ℂ :=
  pmat (fun q => (e (.inr (.inl (q.1, t, q.2)))).1.1)
      (fun q => (e (.inr (.inl (q.1, t, q.2)))).1.2) *
    (contract (knillEquiv _) (y t).2.2 (y t).2.1 *
      (cnotMat 0 1 * pmat (fun w => (telePre ctrl e co t w).1) fun w => (telePre ctrl e co t w).2))

/-- The operator `teleOp` on the outputs of the factories. -/
noncomputable def teleO (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (co : ∀ x, FacReg act Q D a x → F2 × F2) (y : Record β Q Cp Cb act D) (t : Fin D) :
    Matrix (OutReg act Q D a → F2) (OutReg act Q D a → F2) ℂ :=
  DistillTower.liftM (teleP act ctrl t)
    fun u v => if (fun q => u (0, q)) = (y t).2.2 ∧ (fun q => u (1, q)) = (y t).2.1
      then teleK ctrl e co y t (fun q => u (2, q)) v else 0

/-- The known corrections of the factories. -/
noncomputable def corO (s : FacRecord G k) (x : (Fin D × Fin a) ⊕ β) (q : FacReg act Q D a x) :
    F2 × F2 := (F2.ofBool ((facCor G k s x).1 q), F2.ofBool ((facCor G k s x).2 q))

theorem roundOp_eq (pt : β → Fin D) (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (y : JointRecord G k Cp Cb) (t : Fin D) : roundOp G k Pp τp Pb τb pt ctrl e y t =
      DistillTower.liftM (outPl G k) (roundO Pp τp Pb τb pt ctrl e (corO G k y.1) y.2 t) := by
  unfold roundOp roundO
  split_ifs
  · rw [← liftM_comp _ (outPl_injective G k)]
    simp only [home_eq, newPauli, corO, Fin.ext_iff]
    rfl
  · rw [liftM_zero]

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
theorem teleOp_eq (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (y : JointRecord G k Cp Cb) (t : Fin D) : teleOp G k ctrl e y t =
      DistillTower.liftM (outPl G k) (teleO ctrl e (corO G k y.1) y.2 t) := by
  unfold teleOp teleO
  refine Eq.trans ?_ (liftM_comp _ (outPl_injective G k) _)
  have h1 : telePlace G k ctrl t = outPl G k ∘ teleP act ctrl t := by
    funext ⟨i, w⟩
    fin_cases i
    · exact home_eq G k ctrl t _
    · rfl
    · rfl
  rw [h1]
  congr 1

/-- The operator of the main computation before the step `n`. -/
noncomputable def mainO (pt : β → Fin D) (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (co : ∀ x, FacReg act Q D a x → F2 × F2) (y : Record β Q Cp Cb act D) :
    ℕ → Matrix (OutReg act Q D a → F2) (OutReg act Q D a → F2) ℂ
  | 0 => 1
  | n + 1 => if h : n < D then teleO ctrl e co y ⟨n, h⟩ *
      (roundO Pp τp Pb τb pt ctrl e co y ⟨n, h⟩ * mainO pt ctrl e co y n) else
        mainO pt ctrl e co y n

/-- The events of the main computation before the step `n`, in their order. -/
def mainL (D : ℕ) : ℕ → List (Fin D ⊕ Fin D)
  | 0 => []
  | n + 1 => if h : n < D then mainL D n ++ [.inl ⟨n, h⟩, .inr ⟨n, h⟩] else mainL D n

variable {G k} {pt : β → Fin D} {clk : JointClock G k pt}
  {Z : Type} [Fintype Z] [DecidableEq Z] {d : Z → RegLoc β Q Cp Cb S D}
  {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)} {V : Type} [DecidableEq V]

omit [DecidableEq Z] in
theorem prod_mainL (ctrl : Record β Q Cp Cb act D → ℕ → Fin a) (E : JointStrategy clk d Φ)
    (y : JointRecord G k Cp Cb) (m : FacRecord G k) (n : ℕ) :
    (((mainL D n).map (.inr : _ → Event G k)).reverse.map
      (eventOp Pp τp Pb τb ctrl E y m)).prod = DistillTower.liftM (outPl G k)
        (mainO Pp τp Pb τb pt (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 n) := by
  have ho := outPl_injective G k
  induction n with
  | zero => simp [mainL, mainO, liftM_one ho]
  | succ n ih =>
    rw [mainL, mainO]
    split_ifs
    · rw [liftM_mul ho, liftM_mul ho, ← ih, ← roundOp_eq, ← teleOp_eq, List.map_append,
        List.reverse_append, List.map_append, List.prod_append]
      simp [eventOp, Matrix.mul_assoc]
    · exact ih

/-! ### Factories first -/

theorem mainL_mem {n : ℕ} {c : Fin D ⊕ Fin D} :
    c ∈ mainL D n ↔ (Sum.elim id id c).val < n := by
  induction n with
  | zero => simp [mainL]
  | succ n ih =>
    rw [mainL]
    split_ifs with h
    · rcases c with t | t <;> simp [ih, Fin.ext_iff, le_iff_lt_or_eq]
    · rw [ih]
      have := (Sum.elim id id c).isLt
      omega

theorem mainL_pairwise (clk : JointClock G k pt) (n : ℕ) : (mainL D n).Pairwise fun c c' =>
    Event.time clk (.inr c) < Event.time clk (.inr c') := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [mainL]
    split_ifs with h
    · refine List.pairwise_append.2 ⟨ih, ?_, fun c hc c' hc' => ?_⟩
      · simpa [Event.time] using clk.check_lt n
      · have h1 := mainL_mem.1 hc
        have h2 : Event.time clk (.inr c) < clk.check n := by
          rcases c with t | t
          · exact (clk.check_lt t).trans ((clk.bell_lt t).trans_le (clk.check_mono h1))
          · exact (clk.bell_lt t).trans_le (clk.check_mono h1)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl
        · exact h2
        · exact h2.trans (clk.check_lt n)
    · exact ih

/-- The locations of all factories, one factory after the other. -/
noncomputable def facL (G : ∀ x, List (RGate (FacReg act Q D a x))) (k : ℕ) :
    List (Σ x, FacLoc G k x) :=
  (univ : Finset ((Fin D × Fin a) ⊕ β)).toList.flatMap fun x =>
    (facC G k x).C.prog.map fun p => ⟨x, p.1⟩

/-- **The factories can act before the main computation.** -/
theorem isCausalOrder_facL (clk : JointClock G k pt) :
    IsCausalOrder clk ((facL G k).map .inl ++ (mainL D D).map .inr) := by
  have hmem : ∀ l : Σ x, FacLoc G k x, l ∈ facL G k := fun ⟨x, l⟩ =>
    List.mem_flatMap.2 ⟨x, mem_toList.2 (mem_univ _),
      List.mem_map.2 ⟨_, (facC G k x).C.opAt_mem l, rfl⟩⟩
  have hnd : (facL G k).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun x _ => ?_, ?_⟩
    · have h := (facC G k x).C.nodup.map (f := fun l => (⟨x, l⟩ : Σ x, FacLoc G k x))
        sigma_mk_injective
      rwa [List.map_map] at h
    · refine (nodup_toList _).imp fun hxy v hv hv' => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hv
      obtain ⟨p', -, h⟩ := List.mem_map.1 hv'
      exact hxy (congrArg Sigma.fst h).symm
  have hm : ∀ c, c ∈ mainL D D := fun c => mainL_mem.2 (Sum.elim id id c).isLt
  have hp := mainL_pairwise clk D
  refine ⟨List.nodup_append.2 ⟨hnd.map Sum.inl_injective, (hp.imp fun h e =>
    (e ▸ h).false).map _ fun _ _ h => Sum.inr_injective.ne h, ?_⟩, ?_, fun x => ?_, ?_⟩
  · rintro v hv v' hv' rfl
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hv
    obtain ⟨c, -, h⟩ := List.mem_map.1 hv'
    cases h
  · rintro (l | c)
    · exact List.mem_append_left _ (List.mem_map_of_mem (hmem l))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hm c))
  · refine List.pairwise_iff_forall_sublist.2 fun {p p'} hpp => Or.inr ?_
    have h2 := List.mem_map_of_mem (f := fun x => (facC G k x).C.prog.map fun p =>
      (⟨x, p.1⟩ : Σ x, FacLoc G k x)) (mem_toList.2 (mem_univ x))
    exact (((hpp.map fun p => (⟨x, p.1⟩ : Σ x, FacLoc G k x)).trans
      (List.sublist_flatten_of_mem h2)).map _).trans (List.sublist_append_left _ _)
  · rintro (l | c') c h
    · exact (List.singleton_sublist.2 (List.mem_map_of_mem (hmem l))).append
        (List.singleton_sublist.2 (List.mem_map_of_mem (hm c)))
    · refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      have hne : c' ≠ c := fun e => (e ▸ h).false
      exact ((List.pair_sublist_or (hm c') (hm c) hne).resolve_right fun h' =>
        (List.pairwise_iff_forall_sublist.1 hp h').asymm h).map _

/-- The unnormalized state of the factories after all their locations. -/
noncomputable def facState (E : JointStrategy clk d Φ) (y : JointRecord G k Cp Cb)
    (m : FacRecord G k) : Matrix (Phy G k → F2) (Phy G k → F2) ℂ :=
  (((facL G k).reverse.map (facOp G k y.1 (E.fac y) m)).prod) * firstState G k *
    (((facL G k).reverse.map (facOp G k y.1 (E.fac y) m)).prod)ᴴ

/-- The errors of the outputs of the factories. -/
noncomputable def errO (E : JointStrategy clk d Φ) (B : ∀ x, Branch (G x).get k k (inPart Φ x))
    (y : JointRecord G k Cp Cb) (x : (Fin D × Fin a) ⊕ β) (q : FacReg act Q D a x) : F2 × F2 :=
  (F2.ofBool (((B x).err (E.fac y x) (y.1 x)).1 q), F2.ofBool (((B x).err (E.fac y x) (y.1 x)).2 q))

/-- The output of the factory `x`: the state of its word with the known correction `v` and the
error `w`. -/
noncomputable def outS (G : ∀ x, List (RGate (FacReg act Q D a x)))
    (v w : ∀ x, FacReg act Q D a x → F2 × F2) (x : (Fin D × Fin a) ⊕ β) :
    (FacReg act Q D a x → F2) → ℂ :=
  pmat (fun q => (v x q).1 + (w x q).1) (fun q => (v x q).2 + (w x q).2) *ᵥ wordState (G x).get

/-- The product of the outputs of all factories. -/
noncomputable def outAll (G : ∀ x, List (RGate (FacReg act Q D a x)))
    (v w : ∀ x, FacReg act Q D a x → F2 × F2) (u : OutReg act Q D a → F2) : ℂ :=
  ∏ x, outS G v w x fun q => u ⟨x, q⟩

omit [Fintype β] [DecidableEq β] [DecidableEq Cp] in
/-- The flip of a final measurement is the error at its location. -/
theorem outErr_eq (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) (q : Q) :
    outErr Pp τp Pb τb e b q = (e (.inl (b, .inr (.inr (.inr (.inr (.inr q))))))).1.1 := by
  unfold outErr bitSecVec secVec
  rw [sum_eq_single (.inr (.inr (.inr (.inr (.inr q)))))]
  · simp [coef, bitErr, swapLoc]
  · rintro (l | l | l | l | l | l) - hl
    · simp [coef]
    · simp [coef]
    · refine ite_eq_right fun h => ?_
      obtain ⟨_, _, h⟩ := mem_hookSet.1 h
      cases h
    · simp [coef]
    · have h (k) : (.inr (.inr q) : ExtLoc Q Cb S D) ∉ hookSet Pp.H τp l.1 k l.2.2 := fun h => by
        obtain ⟨_, _, h⟩ := mem_hookSet.1 h
        cases h
      simp [coef, h]
    · exact ite_eq_right fun h => hl (by cases h; rfl)
  · simp

/-- If a check outcome of an undelivered block is not zero, then the operator is zero. -/
theorem mainO_eq_zero (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (co : ∀ x, FacReg act Q D a x → F2 × F2) (y : Record β Q Cp Cb act D)
    (h0 : ¬ ∀ t b, t < pt b → (∀ i, (y t).1.1 (b, i) = 0) ∧ ∀ j, (y t).1.2 (b, j) = 0) :
    mainO Pp τp Pb τb pt ctrl e co y D = 0 := by
  push Not at h0
  obtain ⟨t, b, hb, h⟩ := h0
  suffices h1 : ∀ n, t.val < n → mainO Pp τp Pb τb pt ctrl e co y n = 0 from h1 D t.isLt
  intro n hn
  induction n with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    rw [mainO]
    split_ifs with h2
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h3 | h3
      · rw [ih h3, Matrix.mul_zero, Matrix.mul_zero]
      · obtain rfl : t = ⟨n, h2⟩ := Fin.ext h3
        rw [roundO, ite_eq_right fun h4 => ?_, Matrix.zero_mul, Matrix.mul_zero]
        obtain ⟨j, hj⟩ := h (h4 b hb).1
        exact hj ((h4 b hb).2 j)
    · exact ih (by have := t.isLt; omega)

omit [DecidableEq Z] in
theorem endState_append (ctrl : Record β Q Cp Cb act D → ℕ → Fin a) (E : JointStrategy clk d Φ)
    (y : JointRecord G k Cp Cb) (m : FacRecord G k) :
    endState Pp τp Pb τb ctrl E ((facL G k).map .inl ++ (mainL D D).map .inr) y m =
      DistillTower.liftM (outPl G k)
          (mainO Pp τp Pb τb pt (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 D) * facState E y m *
        (DistillTower.liftM (outPl G k)
          (mainO Pp τp Pb τb pt (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 D))ᴴ := by
  have hf : ∀ (w : List (Event G k)) (ρ : Matrix (Phy G k → F2) (Phy G k → F2) ℂ),
      w.foldl (fun ρ v => eventOp Pp τp Pb τb ctrl E y m v * ρ *
        (eventOp Pp τp Pb τb ctrl E y m v)ᴴ) ρ =
        (w.reverse.map (eventOp Pp τp Pb τb ctrl E y m)).prod * ρ *
          ((w.reverse.map (eventOp Pp τp Pb τb ctrl E y m)).prod)ᴴ := by
    intro w
    induction w with
    | nil => intro ρ; simp
    | cons v w ih =>
      intro ρ
      rw [List.foldl_cons, ih, List.reverse_cons, List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_singleton, conjTranspose_mul,
        Matrix.mul_assoc]
  rw [← prod_mainL Pp τp Pb τb ctrl E y m, endState, List.foldl_append, hf, hf]
  have h1 : (((facL G k).map (.inl : _ → Event G k)).reverse.map
      (eventOp Pp τp Pb τb ctrl E y m)) = (facL G k).reverse.map (facOp G k y.1 (E.fac y) m) := by
    rw [← List.map_reverse, List.map_map]
    rfl
  rw [h1]
  rfl

end Main

end ConstantOverheadProtocol

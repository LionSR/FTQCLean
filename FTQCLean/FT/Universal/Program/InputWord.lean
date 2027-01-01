/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program.InputRegisterRuns
import FTQCLean.FT.Universal.Schedule.LinCons
import FTQCLean.FT.Universal.Program.SharpWord

/-!
# Clifford + `T` words on an input register

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 13.3-13.5 (`T` gates
by injection of magic states that the circuit distils from raw ones), Sections 15.1.1 and 15.8.3.

The program of a Clifford + `T` word (`FProg.uProg`) with an input register (`QSpec.withRegister`)
applies the word to the state of the register. Its fault runs, for faults at the injections of raw
magic states that contain no malignant set of any factory, measure the word applied to the input:
on an input that the word maps to the basis state `|o⟩` every such run records the outcome `o`.

## Main definitions

* `FProg.wordMat gl`: the matrix of a word.
* `FProg.uProgIn gl r φ`: the program of a word on the input `φ` of its register.
* `FProg.wordIn gl o`: the input that the word maps to `|o⟩`.

## Main statements

* `FProg.exists_consK_unprep_comp`: a branch of a consumer fed by factories, on an input register.
* `FProg.runsIn_uProgIn`: **the fault runs on good fault paths record the outcome of the word.**
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip MemEC BlockCode CSSTower HTower STower MTower MInj DistillTower MagicRealize
  CDist

/-! ### Replacing preparations in placed locations -/

section Op

variable {Q Q' : Type} [DecidableEq Q] [DecidableEq Q']

omit [DecidableEq Q] in
theorem unOp_map_of_notMem {R : Finset Q'} {e : Q → Q'} (he : Function.Injective e)
    (h : ∀ q, e q ∉ R) (op : Op Q) : unOp R (op.map e he) = op.map e he := by
  cases op with
  | prep q => exact ite_eq_right (h q)
  | _ => rfl

theorem unOp_map {R : Finset Q} {R' : Finset Q'} {e : Q → Q'} (he : Function.Injective e)
    (h : ∀ q, e q ∈ R' ↔ q ∈ R) (op : Op Q) :
    unOp R' (op.map e he) = (unOp R op).map e he := by
  cases op with
  | prep q =>
    change (if e q ∈ R' then Op.wait (e q) else .prep (e q)) = _
    rw [unOp_prep]
    simp only [h]
    split_ifs <;> rfl
  | _ => rfl

theorem unOp_of_ne_prep {R : Finset Q} {op : Op Q} (h : ∀ q, op ≠ .prep q) : unOp R op = op := by
  cases op with
  | prep q => exact absurd rfl (h q)
  | _ => rfl

end Op

/-- The operator of a branch of a circuit without some preparations. -/
theorem consK_unprep {O : Type} (B : FCircuit O) (R : Finset B.C.Q) (m : B.C.L → Bool) :
    consK (unprep B R) m = skprod B.C.basis (B.had (qrec B.C.basis 0 B.C.prog m))
      (B.ph (qrec B.C.basis 0 B.C.prog m)) B.C.dg 0
        (B.C.prog.map fun x => (x.1, unOp R x.2)) m := by
  rw [← qrec_unprep B R m]
  rfl

/-- The operator of two consecutive mapped blocks of locations. -/
theorem skprod_map_append_mulVec {Q L : Type} [Fintype Q] [DecidableEq Q]
    {β had ph dg : L → Bool} {P₁ P₂ P₁' P₂' : List (L × Op Q)} {f : L × Op Q → L × Op Q}
    {m : L → Bool} {K : Matrix (Q → F2) (Q → F2) ℂ} {v w : (Q → F2) → ℂ} (h₁ : P₁.map f = P₁')
    (h₂ : P₂.map f = P₂') (hw : skprod β had ph dg 0 P₁' m *ᵥ v = w)
    (hK : skprod β had ph dg 0 P₂' m = K) :
    skprod β had ph dg 0 ((P₁ ++ P₂).map f) m *ᵥ v = K *ᵥ w := by
  rw [List.map_append, h₁, h₂, DistillCircuit.skprod_append_mulVec, hw, hK]

/-! ### A consumer fed by factories -/

section Comp

variable {Out Rm κ : Type} [Fintype Rm] [DecidableEq Rm] [Fintype κ] [DecidableEq κ]

/-- The operator that prepares a register commutes with the operators on other qubits. -/
theorem liftM_mulVec_regM {Q₀ Q : Type} [Fintype Q₀] [Fintype Q] [DecidableEq Q]
    {g : Q₀ → Q} (hg : Function.Injective g) {reg : κ → Q} (h : ∀ q i, g q ≠ reg i)
    (K : Matrix (Q₀ → F2) (Q₀ → F2) ℂ) (φ : (κ → F2) → ℂ) (v : (Q → F2) → ℂ) :
    liftM g K *ᵥ (regM reg φ *ᵥ v) = regM reg φ *ᵥ (liftM g K *ᵥ v) := by
  classical
  funext τ
  rw [liftM_mulVec hg, regM_mulVec, liftM_mulVec hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : Function.extend g u τ ∘ reg = τ ∘ reg := funext fun i =>
    Function.extend_apply' _ _ _ fun ⟨q, e⟩ => h q i e
  have h2 : clr reg τ ∘ g = τ ∘ g := funext fun q => ite_eq_right fun ⟨i, e⟩ => h q i e.symm
  have h3 : clr reg (Function.extend g u τ) = Function.extend g u (clr reg τ) := by
    funext q'
    by_cases hq : ∃ q, g q = q'
    · obtain ⟨q, rfl⟩ := hq
      rw [hg.extend_apply, clr, ite_eq_right fun ⟨i, e⟩ => h q i e.symm, hg.extend_apply]
    · rw [Function.extend_apply' _ _ _ hq, clr, clr, Function.extend_apply' _ _ _ hq]
  rw [regM_mulVec, h1, h2, h3]
  ring

/-- The operator that prepares a register commutes with a sequence of operators on other qubits. -/
theorem foldl_liftM_regM {J Q₀ Q : Type} [Fintype Q₀] [Fintype Q] [DecidableEq Q]
    {g : J → Q₀ → Q} (hg : ∀ j, Function.Injective (g j)) {reg : κ → Q}
    (h : ∀ j q i, g j q ≠ reg i) (K : J → Matrix (Q₀ → F2) (Q₀ → F2) ℂ) (φ : (κ → F2) → ℂ) :
    ∀ (l : List J) (u : (Q → F2) → ℂ),
      l.foldl (fun u j => liftM (g j) (K j) *ᵥ u) (regM reg φ *ᵥ u) =
        regM reg φ *ᵥ l.foldl (fun u j => liftM (g j) (K j) *ᵥ u) u
  | [], _ => rfl
  | j :: l, u => by
    rw [List.foldl_cons, List.foldl_cons, ← foldl_liftM_regM hg h K φ l,
      liftM_mulVec_regM (hg j) (h j)]

variable (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac)

/-- The locations of one factory of the composite on a branch. -/
theorem skprod_facBlk (m : (Rm × F.L) ⊕ A.C.L → Bool) (k : Fin (Fintype.card Rm)) :
    skprod (compC A M F).basis (compHad A F (qrec (compC A M F).basis 0 (compProg A M F) m))
      (compPh A F (qrec (compC A M F).basis 0 (compProg A M F) m)) (compC A M F).dg 0
      (facBlk A M F k) m = liftM (gr A M F ((eR (Rm := Rm)).symm k))
        (F.kraus fun l => m (.inl ((eR (Rm := Rm)).symm k, l))) := by
  have e : facBlk A M F k = (F.prog.map fun x => (x.1, x.2.map (gr A M F
      ((eR (Rm := Rm)).symm k)) (gr_injective A M F _))).map
        fun x => ((Sum.inl ((eR (Rm := Rm)).symm k, x.1) : (Rm × F.L) ⊕ A.C.L), x.2) := by
    simp [facBlk, List.map_map, Function.comp_def]
  have e1 : (compPh A F (qrec (compC A M F).basis 0 (compProg A M F) m) ∘
      fun l => (Sum.inl ((eR (Rm := Rm)).symm k, l) : (Rm × F.L) ⊕ A.C.L)) =
        F.ph (qrec (fun _ => false) 0 F.prog
          fun l => m (.inl ((eR (Rm := Rm)).symm k, l))) := by
    funext l
    simp only [Function.comp_apply, compPh, Sum.elim_inl]
    refine congrArg (F.ph · l) ?_
    funext l'
    rw [compRec_inl]
  rw [e, skprod_mapL (fun l => (Sum.inl ((eR (Rm := Rm)).symm k, l) : (Rm × F.L) ⊕ A.C.L)),
    e1, Fac.kraus, liftM_skprod (gr_injective A M F _)]
  rfl

/-- **A branch of a consumer fed by factories, on an input register** (Gottesman, Section 13.4):
the preparations of the consumer on the register being replaced by waits, the register being in the
state `φ`, with `|T⟩` on every good leaf, any states on the bad leaves and `|0⟩` on the other
qubits of the consumer, if the bad leaves of every factory contain no malignant set, the consumer
acts on its qubits as on perfect magic states, in a product with the qubits of the factories. -/
theorem exists_consK_unprep_comp {reg : κ → A.C.Q} (hreg : ∀ r i, M.ι r ≠ reg i)
    (φ : (κ → F2) → ℂ) {ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ} (B : Rm → Finset F.Lv)
    (hB : ∀ r, ∀ S ∈ F.mal, ¬ S ⊆ B r) (hψ : ∀ r x, x ∉ B r → FacT ψ (leafQ A M F (r, x)))
    (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt ψ (.inl q)) (m : (comp A M F).C.L → Bool) :
    ∃ w : (Rm × F.Q → F2) → ℂ,
      consK (unprep (comp A M F) (univ.image fun i => (Sum.inl (reg i) : (comp A M F).C.Q))) m *ᵥ
        (regM (fun i => (Sum.inl (reg i) : (comp A M F).C.Q)) φ *ᵥ ψ) =
      fun τ => (consK (unprep A (univ.image reg)) (m ∘ Sum.inr) *ᵥ (regM reg φ *ᵥ phiT M.ι))
        (τ ∘ Sum.inl) * w (τ ∘ Sum.inr) := by
  set reg' : κ → A.C.Q ⊕ (Rm × F.Q) := fun i => Sum.inl (reg i) with hreg'
  set R : Finset (A.C.Q ⊕ (Rm × F.Q)) := univ.image reg' with hR
  have hgr : ∀ (r : Rm) (q : F.Q) (i : κ), gr A M F r q ≠ reg' i := fun r q i =>
    gr_ne_inl A M F fun r' => hreg r' i
  set K := consK (unprep A (univ.image reg)) (m ∘ Sum.inr) with hK
  set v := facState A M F (fun rl => m (.inl rl)) ψ with hv
  -- the factories are not changed
  have hfac : ((List.finRange (Fintype.card Rm)).flatMap (facBlk A M F)).map
      (fun x => (x.1, unOp R x.2)) = (List.finRange (Fintype.card Rm)).flatMap (facBlk A M F) := by
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
    obtain ⟨k, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    refine Prod.ext rfl (unOp_map_of_notMem (gr_injective A M F _) (fun q hq => ?_) _)
    obtain ⟨i, -, e⟩ := mem_image.1 hq
    exact hgr _ _ _ e.symm
  have hcons : (consBlk (Rm := Rm) A F).map (fun x => (x.1, unOp R x.2)) =
      ((unprep A (univ.image reg)).C.prog.map fun x => (x.1, x.2.map Sum.inl
        Sum.inl_injective)).map fun x => ((Sum.inr x.1 : (Rm × F.L) ⊕ A.C.L), x.2) := by
    simp only [consBlk, List.map_map]
    refine List.map_congr_left fun x _ => Prod.ext rfl ?_
    refine unOp_map Sum.inl_injective (fun q => ?_) x.2
    simp [hR, hreg']
  -- the branch: the factories, then the consumer
  have hbr : consK (unprep (comp A M F) R) m *ᵥ (regM reg' φ *ᵥ ψ) =
      liftM Sum.inl K *ᵥ (regM reg' φ *ᵥ v) := by
    have e0 : consK (unprep (comp A M F) R) m = skprod (compC A M F).basis
        (compHad A F (qrec (compC A M F).basis 0 (compProg A M F) m))
        (compPh A F (qrec (compC A M F).basis 0 (compProg A M F) m)) (compC A M F).dg 0
        ((compProg A M F).map fun x => (x.1, unOp R x.2)) m := by
      exact consK_unprep (comp A M F) R m
    have e1 : qrec (compC A M F).basis 0 (compProg A M F) m ∘ Sum.inr =
        qrec A.C.basis 0 (unprep A (univ.image reg)).C.prog (m ∘ Sum.inr) := by
      funext l
      rw [Function.comp_apply, compRec_inr, qrec_unprep]
    have hconsK : skprod (compC A M F).basis
        (compHad A F (qrec (compC A M F).basis 0 (compProg A M F) m))
        (compPh A F (qrec (compC A M F).basis 0 (compProg A M F) m)) (compC A M F).dg 0
        ((consBlk (Rm := Rm) A F).map fun x => (x.1, unOp R x.2)) m = liftM Sum.inl K := by
      rw [hcons, skprod_mapL Sum.inr, hK, consK, liftM_skprod Sum.inl_injective]
      simp only [compHad, compPh, Function.comp_def, Sum.elim_inr]
      rw [← Function.comp_def (qrec (compC A M F).basis 0 (compProg A M F) m) Sum.inr, e1]
      rfl
    have hw : skprod (compC A M F).basis
        (compHad A F (qrec (compC A M F).basis 0 (compProg A M F) m))
        (compPh A F (qrec (compC A M F).basis 0 (compProg A M F) m)) (compC A M F).dg 0
        ((List.finRange (Fintype.card Rm)).flatMap (facBlk A M F)) m *ᵥ (regM reg' φ *ᵥ ψ) =
          regM reg' φ *ᵥ v := by
      refine (skprod_flatMap_mulVec _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
        (foldl_liftM_regM (fun k => gr_injective A M F _) (fun k q i => hgr _ q i) _ φ _ ψ))
      refine List.foldl_ext _ _ _ fun u k _ => ?_
      exact congrArg (· *ᵥ u) (skprod_facBlk A M F m k)
    exact (congrArg (· *ᵥ (regM reg' φ *ᵥ ψ)) e0).trans
      (skprod_map_append_mulVec hfac rfl hw hconsK)
  -- the output of the factories
  have hT : ∀ r, FacT v (.inl (M.ι r)) := fun r => by
    have h := seq_facT F (fun k => gr A M F ((eR (Rm := Rm)).symm k))
      (fun k => gr_injective A M F _)
      (fun k k' a b e => (eR (Rm := Rm)).symm.injective (gr_eq_imp A M F e))
      (fun k => B ((eR (Rm := Rm)).symm k)) (fun k l => m (.inl ((eR (Rm := Rm)).symm k, l)))
      (List.finRange _) (List.nodup_finRange _) ψ (fun k _ x hx => hψ _ x hx)
      (eR r) (List.mem_finRange _) (by rw [Equiv.symm_apply_apply]; exact hB r)
    rw [Equiv.symm_apply_apply, gr_out] at h
    exact h
  have h0 : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt v (.inl q) :=
    fun q hq => foldl_zeroAt _ (fun k => gr_injective A M F _) _ _
      (fun k _ a => gr_ne_inl A M F hq) ψ (hz q hq)
  have hP : (∏ _r : Rm, GateTeleportation.magicStateT 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => GateTeleportation.magicStateT_ne_zero 0
  refine ⟨fun y => v (Sum.elim (0 : A.C.Q → F2) y) / ∏ _r : Rm, GateTeleportation.magicStateT 0,
    hbr.trans (funext fun τ => ?_)⟩
  rw [liftM_mulVec Sum.inl_injective, mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  set σ := Function.extend Sum.inl u τ with hσ
  have h1 := prod_form A M v hT h0 (clr reg' σ)
  have h2 : clr reg' σ ∘ Sum.inl = clr reg u := by
    have h3 : σ ∘ Sum.inl = u := Function.extend_comp Sum.inl_injective u τ
    rw [← h3]
    funext q
    simp [clr, hreg']
  have h4 : clr reg' σ ∘ Sum.inr = τ ∘ Sum.inr := by
    rw [← extend_inl_comp A u τ]
    funext q
    simp [clr, hreg', ← hσ]
  have h5 : σ ∘ reg' = u ∘ reg := by
    rw [← Function.extend_comp Sum.inl_injective u τ]
    rfl
  rw [h2, h4] at h1
  rw [regM_mulVec, regM_mulVec, h5, eq_div_of_mul_eq hP h1]
  ring

end Comp

/-! ### The consumer of a word -/

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The matrix of a word.** -/
noncomputable def wordMat (gl : List (RGate ι)) : Matrix (ι → F2) (ι → F2) ℂ :=
  (gl.reverse.map RGate.mat).prod

theorem wordMat_mem_unitaryGroup (gl : List (RGate ι)) :
    wordMat gl ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
  Submonoid.list_prod_mem _ fun g hg => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hg
    exact RGate.mat_mem_unitaryGroup g

/-- No gadget of a word prepares a qubit. -/
theorem ops_ne_prep {ι α : Type} (g : RGate ι) (i : α) (j : Fin 3) (q : ι ⊕ α) :
    g.ops i j ≠ .prep q := by
  cases g <;> fin_cases j <;> exact fun h => by cases h

/-- No location of the word itself prepares a qubit. -/
theorem circ_ne_prep {ι : Type} [Fintype ι] {k : ℕ} (g : Fin k → RGate ι) :
    ∀ x ∈ progG g ++ progM, ∀ q, x.2 ≠ .prep q := by
  intro x hx q
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact ops_ne_prep _ _ _ _
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact fun h => by cases h

/-- The labels of the consumer: input waits, preparations, the locations of the word. -/
abbrev CLab {k : ℕ} (g : Fin k → RGate ι) : Type :=
  TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι))

/-- The input waits of the consumer. -/
noncomputable def waitL {k : ℕ} (g : Fin k → RGate ι) : List (CLab g × Op (ι ⊕ Fin k)) :=
  (univ : Finset (TIdx g)).toList.map fun p => (.inl p, .wait (tQ g p))

/-- The preparations of the consumer. -/
noncomputable def prepL {k : ℕ} (g : Fin k → RGate ι) : List (CLab g × Op (ι ⊕ Fin k)) :=
  (univ : Finset (ι ⊕ CIdx g)).toList.map fun p => (.inr (.inl p), .prep (pQ g p))

/-- The locations of the word in the consumer. -/
noncomputable def wordL {k : ℕ} (g : Fin k → RGate ι) : List (CLab g × Op (ι ⊕ Fin k)) :=
  (progG g ++ progM).map fun x : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k) => (.inr (.inr x.1), x.2)

/-- The program of the consumer: the input waits, the preparations, the word. -/
theorem prog_ccirc_eq_append {k : ℕ} (g : Fin k → RGate ι) :
    (ccirc g).C.prog = waitL g ++ (prepL g ++ wordL g) := by
  rw [prog_ccirc]
  simp only [consProg, waitL, prepL, wordL, progG, progM, List.map_append, List.map_map]
  rfl

/-- The locations of the consumer that prepare a qubit have no flags. -/
theorem flags_ccirc_of_prep {k : ℕ} (g : Fin k → RGate ι) {x : (ccirc g).C.L × Op (ccirc g).C.Q}
    (hx : x ∈ (ccirc g).C.prog) {q : (ccirc g).C.Q} (hq : x.2 = .prep q)
    (r : (ccirc g).C.L → Bool) : (ccirc g).had r x.1 = false ∧ (ccirc g).ph r x.1 = false := by
  replace hx : x ∈ waitL g ++ (prepL g ++ wordL g) := prog_ccirc_eq_append g ▸ hx
  rcases (List.mem_append.1 hx).imp_right List.mem_append.1 with hx | hx | hx
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨rfl, rfl⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨rfl, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact absurd hq (circ_ne_prep g y hy q)

/-- The record of a measurement of the consumer is its outcome. -/
theorem qrec_ccirc {k : ℕ} (g : Fin k → RGate ι) (m : (ccirc g).C.L → Bool)
    {l : Fin k × Fin 3 ⊕ ι} {q : ι ⊕ Fin k} (h : (l, .meas q) ∈ progG g ++ progM) :
    qrec (ccirc g).C.basis 0 (ccirc g).C.prog m (.inr (.inr l)) = m (.inr (.inr l)) := by
  refine qrec_meas (ccirc g).C.basis m (.inr (.inr l)) q (ccirc g).C.prog 0 (ccirc g).C.nodup ?_
  rw [prog_ccirc_eq_append]
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩))

/-- The input of the consumer: `φ` on the register, magic states on the ancillas of the
injections. -/
theorem regM_mulVec_phiT {k : ℕ} (g : Fin k → RGate ι) (φ : (ι → F2) → ℂ) :
    regM (Sum.inl : ι → ι ⊕ Fin k) φ *ᵥ phiT (tQ g) =
      (MagicTwirl.tPhase⁻¹) ^ Fintype.card (TIdx g) • psi0 g φ := by
  funext u
  have h1 : clr (Sum.inl : ι → ι ⊕ Fin k) u ∘ Sum.inl = 0 := funext fun q => by simp [clr]
  have h2 : ∀ i, clr (Sum.inl : ι → ι ⊕ Fin k) u (.inr i) = u (.inr i) := fun i => by simp [clr]
  have h3 : (Pi.single 0 1 : (ι → F2) → ℂ)
      (fun q => clr (Sum.inl : ι → ι ⊕ Fin k) u (.inl q)) = 1 := by
    rw [Pi.single_apply]
    exact ite_eq_left h1
  rw [regM_mulVec, phiT_tQ, Pi.smul_apply, smul_eq_mul]
  simp only [psi0, MagicRealize.pst, h2, h3, Function.comp_def]
  ring

/-- **A branch of the consumer on an input that the word maps to `|o⟩`** is zero unless it records
the outcome `o`. -/
theorem consK_unprep_ccirc_eq_zero {k : ℕ} (g : Fin k → RGate ι) {φ : (ι → F2) → ℂ}
    {o : ι → F2}
    (hφ : ∀ x ≠ o, (List.finRange k).foldl (fun φ i => (g i).mat *ᵥ φ) φ x = 0)
    (m : (ccirc g).C.L → Bool)
    (hm : (ccirc g).C.readout (qrec (ccirc g).C.basis 0 (ccirc g).C.prog m) ≠ o) :
    consK (unprep (ccirc g) (univ.image (Sum.inl : ι → ι ⊕ Fin k))) m *ᵥ
      (regM (Sum.inl : ι → ι ⊕ Fin k) φ *ᵥ phiT (tQ g)) = 0 := by
  have hr1 : ∀ i, (g i).isT → qrec (ccirc g).C.basis 0 (ccirc g).C.prog m
      (.inr (.inr (.inl (i, 1)))) = m (.inr (.inr (.inl (i, 1)))) := fun i hi => by
    refine qrec_ccirc g m (q := .inr i) (List.mem_append_left _ (List.mem_map.2 ⟨(i, 1),
      List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩, ?_⟩))
    revert hi
    cases g i <;> simp [RGate.isT, RGate.ops]
  have hr2 : ∀ q : ι, qrec (ccirc g).C.basis 0 (ccirc g).C.prog m
      (.inr (.inr (.inr q))) = m (.inr (.inr (.inr q))) := fun q =>
    qrec_ccirc g m (q := .inl q) (List.mem_append_right _ (List.mem_map.2 ⟨q, by simp, rfl⟩))
  have hm' : (fun q : ι => F2.ofBool (m (.inr (.inr (.inr q))))) ≠ o := fun e => hm (by
    rw [← e]
    exact funext fun q => congrArg F2.ofBool (hr2 q))
  refine (congrArg _ (regM_mulVec_phiT g φ)).trans ((mulVec_smul _ _ _).trans
    (smul_eq_zero_of_right _ ?_))
  set R : Finset (ι ⊕ Fin k) := univ.image Sum.inl with hR
  refine (congrArg (· *ᵥ psi0 g φ) (consK_unprep (ccirc g) R m)).trans ?_
  generalize qrec (ccirc g).C.basis 0 (ccirc g).C.prog m = r at hr1
  have hz : ∀ i : CIdx g, ZeroAt (psi0 g φ) (.inr i.val) := fun i τ hτ => by
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i.val) ?_)
    simp [nu0, i.property, hτ]
  obtain ⟨c₁, h₁⟩ := exists_skprod_smul (β := (ccirc g).C.basis) (had := (ccirc g).had r)
    (ph := (ccirc g).ph r) (dg := (ccirc g).C.dg) (φ := psi0 g φ) m
    ((waitL g).map fun x => (x.1, unOp R x.2)) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨rfl, rfl, rfl, Or.inl ⟨_, rfl⟩⟩
  obtain ⟨c₂, h₂⟩ := exists_skprod_smul (β := (ccirc g).C.basis) (had := (ccirc g).had r)
    (ph := (ccirc g).ph r) (dg := (ccirc g).C.dg) (φ := psi0 g φ) m
    ((prepL g).map fun x => (x.1, unOp R x.2)) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy
      refine ⟨rfl, rfl, rfl, ?_⟩
      rcases q with j | i
      · exact Or.inl ⟨.inl j, ite_eq_left (mem_image_of_mem _ (mem_univ j))⟩
      · exact Or.inr ⟨.inr i.val, ite_eq_right (by simp [hR, pQ]), hz i⟩
  have h₃ : skprod (ccirc g).C.basis ((ccirc g).had r) ((ccirc g).ph r) (ccirc g).C.dg 0
      ((wordL g).map fun x => (x.1, unOp R x.2)) m *ᵥ psi0 g φ = 0 := by
    have e1 : (wordL g).map (fun x => (x.1, unOp R x.2)) = wordL g := by
      rw [wordL, List.map_map]
      exact List.map_congr_left fun x hx => Prod.ext rfl (unOp_of_ne_prep (circ_ne_prep g x hx))
    refine (congrArg (fun P => skprod (ccirc g).C.basis ((ccirc g).had r) ((ccirc g).ph r)
      (ccirc g).C.dg 0 P m *ᵥ psi0 g φ) e1).trans ?_
    refine (congrArg (· *ᵥ psi0 g φ) (skprod_mapL (fun l => (Sum.inr (Sum.inr l) : CLab g)) _ _ _ _
      _ (progG g ++ progM) m)).trans ?_
    have h4 := KL_mulVec_psi0 g (r ∘ fun l => (Sum.inr (Sum.inr l) : (ccirc g).C.L))
      (m ∘ fun l => (Sum.inr (Sum.inr l) : (ccirc g).C.L)) hr1 φ
    refine h4.trans (funext fun s => ?_)
    split_ifs with hs
    · refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
      refine hφ _ fun e => hm' ?_
      rw [← e]
      exact funext fun q => (hs q).symm
    · rfl
  have h₅ : (ccirc g).C.prog.map (fun x => (x.1, unOp R x.2)) =
      (waitL g).map (fun x => (x.1, unOp R x.2)) ++ ((prepL g).map (fun x => (x.1, unOp R x.2)) ++
        (wordL g).map fun x => (x.1, unOp R x.2)) :=
    (congrArg (List.map _) (prog_ccirc_eq_append g)).trans (List.map_append.trans
      (congrArg _ List.map_append))
  refine (congrArg (fun P => skprod (ccirc g).C.basis ((ccirc g).had r) ((ccirc g).ph r)
      (ccirc g).C.dg 0 P m *ᵥ psi0 g φ) h₅).trans ?_
  exact (skprod_smul_smul h₁ h₂ h₃).trans (smul_zero _)

/-! ### The program of a word on an input register -/

/-- The register of the program of a word. -/
def wordReg (gl : List (RGate ι)) (r : ℕ) (i : ι) : (wordCirc gl r).C.Q :=
  .inl (.inl i)

theorem wordReg_injective (gl : List (RGate ι)) (r : ℕ) : Function.Injective (wordReg gl r) :=
  fun _ _ h => Sum.inl_injective (Sum.inl_injective h)

theorem wordRegQ_injective (gl : List (RGate ι)) (r : ℕ) :
    Function.Injective fun i => (Sum.inl (wordReg gl r i) : WQ gl r) :=
  Sum.inl_injective.comp (wordReg_injective gl r)

/-- **The program of a Clifford + `T` word on an input register** (Gottesman, Sections 13.3-13.5):
the program `uProg gl r` without its preparations on the register, which starts in the state
`φ`. -/
noncomputable def uProgIn (gl : List (RGate ι)) (r : ℕ) (φ : (ι → F2) → ℂ)
    (hφ : star φ ⬝ᵥ φ = 1) :
    QSpec (WQ gl r)
      (progKs (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length
      (ι → F2) :=
  (uProg gl r).withRegister (wordRegQ_injective gl r) φ hφ

/-- The register carries no raw magic state. -/
theorem wordReg_notMem_leafSet (gl : List (RGate ι)) (r : ℕ) (i : ι) :
    wordReg gl r i ∉ leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r) := fun h => by
  obtain ⟨y, -, e⟩ := mem_image.1 h
  exact gr_ne_inl (ccirc gl.get) (cmag gl.get) (Fac.depth r)
    (fun r' h => Sum.inl_ne_inr h.symm) e

/-- The preparations of the register in the composite have no flags. -/
theorem flags_wordCirc_of_prep (gl : List (RGate ι)) (r : ℕ) : ∀ x ∈ (wordCirc gl r).C.prog,
    ∀ q ∈ univ.image (wordReg gl r), x.2 = .prep q →
      ∀ κ, (wordCirc gl r).had κ x.1 = false ∧ (wordCirc gl r).ph κ x.1 = false := by
  intro x hx q hq hxq κ
  obtain ⟨i, -, rfl⟩ := mem_image.1 hq
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨k, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨⟨l, op⟩, -, rfl⟩ := List.mem_map.1 hx
    cases op with
    | prep q =>
      exact absurd (Op.prep.inj hxq) (gr_ne_inl (ccirc gl.get) (cmag gl.get) (Fac.depth r)
        fun r' h => Sum.inl_ne_inr h.symm)
    | _ => cases hxq
  · obtain ⟨⟨l, op⟩, hl, rfl⟩ := List.mem_map.1 hx
    cases op with
    | prep q => exact flags_ccirc_of_prep gl.get hl rfl _
    | _ => cases hxq

/-- **The input that a word maps to `|o⟩`.** -/
noncomputable def wordIn (gl : List (RGate ι)) (o : ι → F2) : (ι → F2) → ℂ :=
  (wordMat gl)ᴴ *ᵥ Pi.single o 1

theorem wordMat_mulVec_wordIn (gl : List (RGate ι)) (o : ι → F2) :
    wordMat gl *ᵥ wordIn gl o = Pi.single o 1 := by
  rw [wordIn, mulVec_mulVec, ← star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.1 (wordMat_mem_unitaryGroup gl), one_mulVec]

theorem wordIn_norm (gl : List (RGate ι)) (o : ι → F2) :
    star (wordIn gl o) ⬝ᵥ wordIn gl o = 1 := by
  rw [wordIn, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec, vecMul_vecMul,
    ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 (wordMat_mem_unitaryGroup gl),
    vecMul_one]
  simp [dotProduct, Pi.single_apply]

/-- **The input `|0…0⟩` as a superposition of the inputs `wordIn`**: the amplitudes are those of the
state of the word. -/
theorem ket0_eq_sum (gl : List (RGate ι)) : (Pi.single 0 1) = ∑ o, wordVec gl o • wordIn gl o := by
  have h1 : wordVec gl = wordMat gl *ᵥ (Pi.single 0 1) := by
    rw [wordVec, foldl_finRange_get, ← prod_reverse_mulVec]
    rfl
  have h2 : (wordMat gl)ᴴ *ᵥ wordVec gl = (Pi.single 0 1) := by
    rw [h1, mulVec_mulVec, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.1 (wordMat_mem_unitaryGroup gl), one_mulVec]
  have h3 : wordVec gl = ∑ o, wordVec gl o • (Pi.single o 1 : (ι → F2) → ℂ) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← h2, h3, mulVec_sum]
  exact sum_congr rfl fun o _ => mulVec_smul _ _ _

theorem ket0_norm : star (Pi.single 0 1 : (ι → F2) → ℂ) ⬝ᵥ (Pi.single 0 1) = 1 := by
  simp [dotProduct, Pi.single_apply]

open Classical in
/-- The final states whose memory shows the outcome `o`. -/
noncomputable def outSub (gl : List (RGate ι)) (r : ℕ) (o : ι → F2) (m : WQ gl r → F2) :
    Submodule ℂ ((WQ gl r → F2) → ℂ) :=
  if (wordCirc gl r).C.readout (recOf (wordCirc gl r) m) = o then ⊤ else ⊥

theorem mem_outSub {gl : List (RGate ι)} {r : ℕ} {o : ι → F2} {m : WQ gl r → F2}
    {v : (WQ gl r → F2) → ℂ}
    (h : (wordCirc gl r).C.readout (recOf (wordCirc gl r) m) ≠ o → v = 0) :
    v ∈ outSub gl r o m := by
  unfold outSub
  split_ifs with hm
  · trivial
  · exact (Submodule.mem_bot ℂ).2 (h hm)

theorem eq_zero_of_mem_outSub {gl : List (RGate ι)} {r : ℕ} {o : ι → F2} {m : WQ gl r → F2}
    {v : (WQ gl r → F2) → ℂ} (hv : v ∈ outSub gl r o m)
    (h : (wordCirc gl r).C.readout (recOf (wordCirc gl r) m) ≠ o) : v = 0 := by
  unfold outSub at hv
  rwa [ite_eq_right h, Submodule.mem_bot] at hv

/-- **The fault runs on good fault paths record the outcome of the word** (Gottesman,
Sections 13.3-13.5): on the input that the word maps to `|o⟩`, every fault run on a good fault path
that does not record the outcome `o` ends in the zero vector. -/
theorem runsIn_uProgIn (gl : List (RGate ι)) (r : ℕ) (o : ι → F2)
    {Φ : Finset (Fin ((progKs (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get)
      (Fac.depth r))).length + 2))}
    (hΦ : Φ ∈ goodPaths (ccirc gl.get) (cmag gl.get) (Fac.depth r)) :
    (uProgIn gl r (wordIn gl o) (wordIn_norm gl o)).RunsIn Φ (outSub gl r o) := by
  classical
  refine runsIn_withRegister (wordCirc gl r) (plain_wordCirc gl r)
    (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r)) (wordReg_injective gl r)
    (wordReg_notMem_leafSet gl r) (flags_wordCirc_of_prep gl r) _ (wordIn_norm gl o)
    (fun j hj => (isInj_kindOfList_progKs_iff _ _ _).1 (hΦ.1 j hj)) fun ψ hz hT m => ?_
  refine mem_outSub fun hm => ?_
  rw [recOf_memOf] at hm
  obtain ⟨w, hw⟩ := exists_consK_unprep_comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)
    (reg := (Sum.inl : ι → ι ⊕ Fin gl.length)) (fun _ _ h => Sum.inl_ne_inr h.symm)
    (wordIn gl o) (ψ := ψ)
    (fun i => univ.filter fun x => leafLoc (ccirc gl.get) (cmag gl.get) (Fac.depth r) i x ∈ Φ)
    (fun i S hS hS' => hΦ.2 i S hS fun j hj => by
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hj
      exact (mem_filter.1 (hS' hx)).2)
    (fun i x hx => hT _ (mem_image_of_mem _ (mem_univ (i, x))) fun j hj e => hx
      (mem_filter.2 ⟨mem_univ _, by rwa [show leafLoc (ccirc gl.get) (cmag gl.get)
        (Fac.depth r) i x = j from Fin.ext e.symm]⟩))
    (fun q hq => hz _ fun hm => by
      obtain ⟨⟨i, y⟩, -, hy⟩ := Finset.mem_image.mp hm
      simp only [leafQ, gr] at hy
      split_ifs at hy
      exact hq i (Sum.inl_injective hy)) m
  have h0 := consK_unprep_ccirc_eq_zero gl.get (φ := wordIn gl o) (o := o) (fun x hx => by
    rw [foldl_finRange_get, ← prod_reverse_mulVec]
    change (wordMat gl *ᵥ wordIn gl o) x = 0
    rw [wordMat_mulVec_wordIn, Pi.single_eq_of_ne hx]) (m ∘ Sum.inr) fun e => hm ?_
  · refine funext fun τ => ?_
    have h1 := (congrFun hw (τ ∘ Sum.inl)).trans
      ((congrArg (· * _) (congrFun h0 _)).trans (zero_mul _))
    exact (ite_congr rfl (fun _ => h1) fun _ => rfl).trans (ite_self _)
  · rw [← e]
    refine congrArg (ccirc gl.get).C.readout (funext fun l => ?_)
    exact compRec_inr _ _ _ _ _

end Word

end FProg

end MemTower

end HilbertMB

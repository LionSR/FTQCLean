/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.GateSet
import FTQCLean.FT.Universal.Program.PlainComp

/-!
# The circuit of a Clifford + `T` word without its final measurements

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Sections 13.2,
13.3.2 and 13.4. The circuit with feed-forward of a Clifford + `T` word (`CDist.ccirc`,
`DistillTower.comp`) measures its register at the end. Under coherent noise the final state itself
is needed: the runs of different fault paths interfere, and the outcome of the final measurement may
not be read into the classical memory before their superposition is taken. This file describes the
same circuit without the final measurements, again as a circuit with feed-forward
(`MTower.FCircuit`) with distillation factories (`DistillTower.comp`), and shows that on good raw
magic states the register ends in the state of the word on `|0…0⟩`, in a product with the other
qubits, on every branch.

## Main definitions

* `FProg.gcirc`, `FProg.gcons`, `FProg.gmag`: the gadgets of the word, with the preparations and
  the input waits, and its magic register.
* `FProg.gword`: the same fed by factories with `r` rounds of distillation.
* `FProg.wordVec`: the state of the word on `|0…0⟩`.

## Main statements

* `FProg.norm_wordVec_sq`: the measurement distribution of `wordVec` is `wordLaw`.
* `FProg.exists_consK_gcons`: the final state of a branch of the consumer on perfect magic states.
* `FProg.exists_consK_comp`: the final state of a branch of the composite, on raw magic states of
  which no factory has a malignant set of bad ones.
* `FProg.plain_gword`, `FProg.length_gword_le`: the translation into the memory model, the size.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip MemEC BlockCode CSSTower HTower STower MTower MInj DistillTower MagicRealize
  CDist

section Circuit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι)

/-- The locations of the gadgets of a word: the gadget of the gate `g i` has the locations `(i, 0)`,
`(i, 1)`, `(i, 2)` and the ancilla `i`. -/
def gprog : List ((Fin k × Fin 3) × CSSTower.Op (ι ⊕ Fin k)) :=
  (List.finRange k ×ˢ List.finRange 3).map fun p => (p, (g p.1).ops p.1 p.2)

omit [Fintype ι] [DecidableEq ι] in
/-- The gadgets are the locations of `MagicRealize.circ` before the final measurements. -/
theorem progG_eq : progG g = (gprog g).map fun x => (Sum.inl x.1, x.2) := by
  simp [progG, gprog, Function.comp_def]

/-- **The circuit of a Clifford + `T` word without its final measurements**: the locations of
`MagicRealize.circ` before the final measurements, with the same feed-forward. -/
noncomputable def gcirc : FCircuit Unit where
  C :=
    { Q := ι ⊕ Fin k
      L := Fin k × Fin 3
      prog := gprog g
      nodup := by
        have h : (gprog g).map Prod.fst = List.finRange k ×ˢ List.finRange 3 := by
          simp [gprog, Function.comp_def]
        rw [h]
        exact (List.nodup_finRange k).product (List.nodup_finRange 3)
      complete := fun l => List.mem_map.2 ⟨(l, (g l.1).ops l.1 l.2), List.mem_map.2
        ⟨l, List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩, rfl⟩
      basis := fun _ => false
      readout := fun _ => ()
      had := hadL g ∘ Sum.inl
      ph := phL g 0 ∘ Sum.inl
      dg := dgL g ∘ Sum.inl }
  had _ := hadL g ∘ Sum.inl
  ph r := phL g (Sum.elim r 0) ∘ Sum.inl
  rk := rkL (ι := ι) ∘ Sum.inl
  causal :=
    { sorted := by
        have h := (List.pairwise_append.1 (sorted_prog g)).1
        rw [progG_eq, List.pairwise_map] at h
        exact h
      flags := fun r r' s h => causal_flags g _ _ (.inl s) fun j hj => by
        rcases j with j | q
        · exact h j hj
        · rfl }

/-- The word without its final measurements, `|0⟩` prepared on its register and on the ancillas of
the Hadamard gates and `CNOT`s. -/
noncomputable def gpre : FCircuit Unit := withPre (gcirc g) (prepPre (pQ g))

/-- **The consumer of magic states**: `gpre g` with an input wait on every magic qubit. -/
noncomputable def gcons : FCircuit Unit := withWaits (gpre g) (tQ g)

/-- Every gate acts on a magic qubit or on a prepared qubit. -/
theorem gpre_pf (κ : (gpre g).C.L → Bool) :
    HTower.PrepFirstH (fun l => (gpre g).had κ l || (gpre g).ph κ l) (Set.range (tQ g))
      (gpre g).C.prog := by
  have e : (gpre g).C.prog = (prepPre (pQ g)).prog.map (fun x => (Sum.inl x.1, x.2)) ++
      (gcirc g).C.prog.map (fun x => (Sum.inr x.1, x.2)) := rfl
  have hu : Set.range (tQ g) ∪ prepSet ((prepPre (pQ g)).prog.map
      (fun x => ((Sum.inl x.1 : (prepPre (pQ g)).Lp ⊕ (gcirc g).C.L), x.2))) = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    have hp : ∀ x : ι ⊕ CIdx g, pQ g x ∈ prepSet ((prepPre (pQ g)).prog.map
        (fun x => ((Sum.inl x.1 : (prepPre (pQ g)).Lp ⊕ (gcirc g).C.L), x.2))) := fun x =>
      ⟨Sum.inl x, List.mem_map.mpr ⟨(x, .prep (pQ g x)),
        List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), rfl⟩, rfl⟩⟩
    rcases q with j | i
    · exact Or.inr (hp (.inl j))
    · by_cases hi : (g i).isT = true
      · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
      · exact Or.inr (hp (.inr ⟨i, hi⟩))
  rw [e]
  refine HTower.PrepFirstH.append (prepFirstH_preps _ fun x hx => ?_) ?_
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, rfl⟩
  · exact (prepFirstH_univ _ _).mono fun q _ => Set.eq_univ_iff_forall.mp hu q

/-- **The magic register of the word**: the ancillas of the injections, each with an input wait. -/
noncomputable def gmag : MagicIn (gcons g) (TIdx g) :=
  MagicIn.ofWaits (gpre g) (tQ_injective g) (gpre_pf g)

/-- The circuit of a word without its final measurements is covered by the translation. -/
theorem plain_gcirc : Plain (gcirc g) where
  basis _ := rfl
  had _ _ := rfl
  excl κ l h := (plain_circ g).excl (Sum.elim κ 0) (.inl l) h

/-- The consumer is covered by the translation. -/
theorem plain_gcons : Plain (gcons g) :=
  plain_withWaits (A := gpre g) _
    (plain_withPre (A := gcirc g) (prepPre (pQ g)) (fun _ => rfl) (plain_gcirc g))

/-- The number of locations of the consumer. -/
theorem card_gcons_L :
    Fintype.card (gcons g).C.L + Fintype.card ι = Fintype.card (ccirc g).C.L := by
  change Fintype.card (TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3))) + _ =
    Fintype.card (TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι)))
  simp only [Fintype.card_sum]
  omega

end Circuit

/-! ### The final state of a branch -/

section State

/-- **Waits, and preparations of `|0⟩` on qubits in `|0⟩`, change no vector** up to a factor, on
every branch. -/
theorem exists_skprod_smul {Q L : Type} [Fintype Q] [DecidableEq Q] {β had ph dg : L → Bool}
    {φ : (Q → F2) → ℂ} (m : L → Bool) (P : List (L × CSSTower.Op Q))
    (h : ∀ x ∈ P, β x.1 = false ∧ had x.1 = false ∧ ph x.1 = false ∧
      ((∃ q, x.2 = .wait q) ∨ ∃ q, x.2 = .prep q ∧ ZeroAt φ q)) :
    ∃ c : ℂ, skprod β had ph dg 0 P m *ᵥ φ = c • φ := by
  suffices H : ∀ (P : List (L × CSSTower.Op Q)), (∀ x ∈ P, β x.1 = false ∧ had x.1 = false ∧
      ph x.1 = false ∧ ((∃ q, x.2 = .wait q) ∨ ∃ q, x.2 = .prep q ∧ ZeroAt φ q)) → ∀ c : ℂ,
      ∃ c' : ℂ, P.foldl (fun v x => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2
        ((0 : L → Fault) x.1) (m x.1) *ᵥ v) (c • φ) = c' • φ by
    obtain ⟨c, hc⟩ := H P h 1
    refine ⟨c, ?_⟩
    rw [skprod_mulVec, ← hc, one_smul]
  intro P
  induction P with
  | nil => exact fun _ c => ⟨c, rfl⟩
  | cons x P ih =>
    intro h c
    obtain ⟨⟨h1, h2, h3, h4⟩, hP⟩ := List.forall_mem_cons.1 h
    have hx : ∃ a : ℂ, skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 ((0 : L → Fault) x.1)
        (m x.1) *ᵥ φ = a • φ := by
      rw [h1, h2, h3]
      obtain ⟨l, op⟩ := x
      rcases h4 with ⟨q, rfl⟩ | ⟨q, rfl, hq⟩
      · simp only [Pi.zero_apply, skraus_wait]
        cases m l
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
      · have e : skraus false false false (dg l) (.prep q) ((0 : L → Fault) l) (m l) =
            baseKraus false (.prep q) (m l) := by
          simp only [Pi.zero_apply, skraus, hkraus_zero, HTower.baseH]
        change ∃ a : ℂ, skraus false false false (dg l) (.prep q) ((0 : L → Fault) l) (m l) *ᵥ φ = _
        rw [e, baseKraus_prep_mulVec]
        have hk := Matrix.single_zero_one_apply
        have hv : ∀ b : Bool, ∀ τ, (place1 q (Matrix.single (0 : F2) (F2.ofBool b)
            (1 : ℂ)) *ᵥ φ) τ =
            if τ q = 0 then φ (Function.update τ q (F2.ofBool b)) else 0 := by
          intro b τ
          rw [place1_mulVec_apply, Finset.sum_eq_single (F2.ofBool b) (fun z _ hz => by
            simp [hk, hz]) fun h => absurd (mem_univ _) h]
          simp [hk]
        cases m l
        · refine ⟨1, funext fun τ => ?_⟩
          rw [hv, one_smul]
          split_ifs with h0
          · rw [show F2.ofBool false = τ q from h0.symm, Function.update_eq_self]
          · exact (hq τ h0).symm
        · refine ⟨0, funext fun τ => ?_⟩
          rw [hv, zero_smul, hq _ (by simp [F2.ofBool]), ite_self]
          rfl
    obtain ⟨a, ha⟩ := hx
    rw [List.foldl_cons, mulVec_smul, ha, smul_smul]
    exact ih hP _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The state of a Clifford + `T` word** on `|0…0⟩`. -/
noncomputable def wordVec (gl : List (RGate ι)) : (ι → F2) → ℂ :=
  (List.finRange gl.length).foldl (fun φ i => (gl.get i).mat *ᵥ φ) (Pi.single 0 1)

/-- The measurement distribution of `wordVec` is the outcome law of the word. -/
theorem norm_wordVec_sq (gl : List (RGate ι)) (x : ι → F2) :
    ‖wordVec gl x‖ ^ 2 = wordLaw gl x := by
  have h := adaptLaw_ccirc_word gl
  rw [adaptLaw_ccirc, adaptLaw_circ] at h
  exact congrFun h x

/-- Two parts of a program that act as scalars, before a third. -/
theorem skprod_smul_smul {Q L : Type} [Fintype Q] [DecidableEq Q] {β had ph dg : L → Bool}
    {φ χ : (Q → F2) → ℂ} {m : L → Bool} {P₁ P₂ P₃ : List (L × CSSTower.Op Q)} {c₁ c₂ : ℂ}
    (h₁ : skprod β had ph dg 0 P₁ m *ᵥ φ = c₁ • φ) (h₂ : skprod β had ph dg 0 P₂ m *ᵥ φ = c₂ • φ)
    (h₃ : skprod β had ph dg 0 P₃ m *ᵥ φ = χ) :
    skprod β had ph dg 0 (P₁ ++ (P₂ ++ P₃)) m *ᵥ φ = (c₁ * c₂) • χ := by
  rw [DistillCircuit.skprod_append_mulVec, h₁, DistillCircuit.skprod_append_mulVec, mulVec_smul,
    h₂, smul_smul, mulVec_smul, h₃]

/-- The program of the consumer: the input waits, the preparations, the gadgets. -/
theorem prog_gcons {k : ℕ} (g : Fin k → RGate ι) : (gcons g).C.prog =
    (waitPre (tQ g)).prog.map (fun x => ((Sum.inl x.1 : (gcons g).C.L), x.2)) ++
      ((prepPre (pQ g)).prog.map (fun x => ((Sum.inr (Sum.inl x.1) : (gcons g).C.L), x.2)) ++
        (gprog g).map fun x => ((Sum.inr (Sum.inr x.1) : (gcons g).C.L), x.2)) :=
  congrArg ((waitPre (tQ g)).prog.map (fun x => ((Sum.inl x.1 : (gcons g).C.L), x.2)) ++ ·)
    (List.map_append.trans (congrArg₂ (· ++ ·) List.map_map List.map_map))

/-- The record of the measurement of an injection is its outcome. -/
theorem qrec_gcons {k : ℕ} (g : Fin k → RGate ι) (m : (gcons g).C.L → Bool) (i : Fin k)
    (hi : (g i).isT) : qrec (gcons g).C.basis 0 (gcons g).C.prog m (.inr (.inr (i, 1))) =
      m (.inr (.inr (i, 1))) := by
  refine qrec_meas (gcons g).C.basis m (.inr (.inr (i, 1))) (.inr i) (gcons g).C.prog 0
    (gcons g).C.nodup ?_
  have h : ((i, 1), CSSTower.Op.meas (.inr i)) ∈ gprog g := by
    refine List.mem_map.2 ⟨(i, 1), List.mem_product.2
      ⟨List.mem_finRange _, List.mem_finRange _⟩, ?_⟩
    revert hi
    cases g i <;> simp [RGate.isT, RGate.ops]
  rw [prog_gcons]
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩))

/-- The gadgets of the consumer act as those of `MagicRealize.circ`. -/
theorem skprod_gprog {k : ℕ} (g : Fin k → RGate ι) (r m : (gcons g).C.L → Bool)
    (v : (ι ⊕ Fin k → F2) → ℂ) : skprod (gcons g).C.basis ((gcons g).had r) ((gcons g).ph r)
      (gcons g).C.dg 0
      ((gprog g).map fun x => ((Sum.inr (Sum.inr x.1) : (gcons g).C.L), x.2)) m *ᵥ v =
    (progG g).foldl (fun v x => skraus ((fun _ => false) x.1) (hadL g x.1)
      (phL g (Sum.elim (fun p => r (.inr (.inr p))) 0) x.1) (dgL g x.1) x.2
      ((0 : Fin k × Fin 3 ⊕ ι → Fault) x.1)
      ((Sum.elim (fun p => m (.inr (.inr p))) 0 : Fin k × Fin 3 ⊕ ι → Bool) x.1) *ᵥ v) v := by
  rw [skprod_mulVec, List.foldl_map, progG_eq, List.foldl_map]
  rfl

/-- **The final state of a branch of the consumer** on perfect magic states: the state of the word
on the register, in a product with the ancillas. -/
theorem exists_consK_gcons (gl : List (RGate ι)) (m : (gcons gl.get).C.L → Bool) :
    ∃ w : (Fin gl.length → F2) → ℂ, consK (gcons gl.get) m *ᵥ phiT (tQ gl.get) =
      fun u => wordVec gl (u ∘ Sum.inl) * w (u ∘ Sum.inr) := by
  have hr := qrec_gcons gl.get m
  change ∃ w : (Fin gl.length → F2) → ℂ, skprod (gcons gl.get).C.basis
    ((gcons gl.get).had (qrec (gcons gl.get).C.basis 0 (gcons gl.get).C.prog m))
    ((gcons gl.get).ph (qrec (gcons gl.get).C.basis 0 (gcons gl.get).C.prog m))
    (gcons gl.get).C.dg 0 (gcons gl.get).C.prog m *ᵥ phiT (tQ gl.get) = _
  generalize qrec (gcons gl.get).C.basis 0 (gcons gl.get).C.prog m = r at hr
  obtain ⟨c₁, h₁⟩ := exists_skprod_smul (β := (gcons gl.get).C.basis) (had := (gcons gl.get).had r)
    (ph := (gcons gl.get).ph r) (dg := (gcons gl.get).C.dg) (φ := phiT (tQ gl.get)) m
    ((waitPre (tQ gl.get)).prog.map fun x => ((Sum.inl x.1 : (gcons gl.get).C.L), x.2))
    fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨rfl, rfl, rfl, Or.inl ⟨_, rfl⟩⟩
  obtain ⟨c₂, h₂⟩ := exists_skprod_smul (β := (gcons gl.get).C.basis) (had := (gcons gl.get).had r)
    (ph := (gcons gl.get).ph r) (dg := (gcons gl.get).C.dg) (φ := phiT (tQ gl.get)) m
    ((prepPre (pQ gl.get)).prog.map fun x => ((Sum.inr (Sum.inl x.1) : (gcons gl.get).C.L), x.2))
    fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨rfl, rfl, rfl, Or.inr ⟨_, rfl, zeroAt_phiT gl.get q⟩⟩
  have hφ : phiT (tQ gl.get) =
      (MagicTwirl.tPhase⁻¹) ^ Fintype.card (TIdx gl.get) • pst (Pi.single 0 1) (nu0 gl.get) :=
    funext (phiT_tQ gl.get)
  have h₄ := foldl_gadgets gl.get (Sum.elim (fun p => r (.inr (.inr p))) 0)
    (Sum.elim (fun p => m (.inr (.inr p))) 0) (fun i hi => hr i hi) (List.finRange gl.length) 1
    (Pi.single 0 1) (nu0 gl.get) (List.nodup_finRange _) fun i _ hT => ite_eq_left hT
  rw [one_smul, ← foldl_progG, ← skprod_gprog] at h₄
  refine ⟨fun u => (MagicTwirl.tPhase⁻¹) ^ Fintype.card (TIdx gl.get) * (c₁ * c₂) *
    (1 * ((List.finRange gl.length).map fun i =>
      ∏ j, (gl.get i).cf j (m (.inr (.inr (i, j))))).prod) *
      ∏ i, (List.finRange gl.length).foldl
        (fun ν i => (gl.get i).upd i (m (.inr (.inr (i, 1)))) ν) (nu0 gl.get) i (u i), ?_⟩
  rw [prog_gcons]
  refine (skprod_smul_smul h₁ h₂ ((congrArg _ hφ).trans
    ((mulVec_smul _ _ _).trans (congrArg _ h₄)))).trans (funext fun u => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, MagicRealize.pst, wordVec, Function.comp_def, Sum.elim_inl]
  ring

/-- **The final state of a branch of a consumer fed by factories** (Gottesman, Section 13.4): on an
input with `|T⟩` on every good leaf, any states on the bad leaves and `|0⟩` on the other qubits of
the consumer, if the bad leaves of every factory contain no malignant set, the consumer acts on its
qubits as on perfect magic states, in a product with the qubits of the factories. -/
theorem exists_consK_comp {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
    (M : MagicIn A Rm) (F : Fac) {ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ} (B : Rm → Finset F.Lv)
    (hB : ∀ r, ∀ S ∈ F.mal, ¬ S ⊆ B r) (hψ : ∀ r x, x ∉ B r → FacT ψ (leafQ A M F (r, x)))
    (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt ψ (.inl q)) (m : (comp A M F).C.L → Bool) :
    ∃ w : (Rm × F.Q → F2) → ℂ, consK (comp A M F) m *ᵥ ψ =
      fun τ => (consK A (m ∘ Sum.inr) *ᵥ phiT M.ι) (τ ∘ Sum.inl) * w (τ ∘ Sum.inr) := by
  have hT : ∀ r, FacT (facState A M F (fun rl => m (.inl rl)) ψ) (.inl (M.ι r)) := fun r => by
    have h := seq_facT F (fun k => gr A M F ((eR (Rm := Rm)).symm k))
      (fun k => gr_injective A M F _)
      (fun k k' a b e => (eR (Rm := Rm)).symm.injective (gr_eq_imp A M F e))
      (fun k => B ((eR (Rm := Rm)).symm k)) (fun k l => m (.inl ((eR (Rm := Rm)).symm k, l)))
      (List.finRange _) (List.nodup_finRange _) ψ (fun k _ x hx => hψ _ x hx)
      (eR r) (List.mem_finRange _) (by rw [Equiv.symm_apply_apply]; exact hB r)
    rw [Equiv.symm_apply_apply, gr_out] at h
    exact h
  have h0 : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt (facState A M F (fun rl => m (.inl rl)) ψ) (.inl q) :=
    fun q hq => foldl_zeroAt _ (fun k => gr_injective A M F _) _ _
      (fun k _ a => gr_ne_inl A M F hq) ψ (hz q hq)
  have hP : (∏ _r : Rm, GateTeleportation.magicStateT 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => GateTeleportation.magicStateT_ne_zero 0
  refine ⟨fun y => facState A M F (fun rl => m (.inl rl)) ψ (Sum.elim (0 : A.C.Q → F2) y) /
    ∏ _r : Rm, GateTeleportation.magicStateT 0, (comp_branch A M F m ψ).trans (funext fun τ => ?_)⟩
  rw [liftM_mulVec Sum.inl_injective, mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 := prod_form A M _ hT h0 (Function.extend Sum.inl u τ)
  rw [Function.extend_comp Sum.inl_injective, extend_inl_comp] at h1
  rw [eq_div_of_mul_eq hP h1]
  ring

/-- **The circuit of a Clifford + `T` word without its final measurements**, each `T` gate by
injection of a magic state distilled by `r` rounds of the `15`-qubit code. -/
noncomputable abbrev gword (gl : List (RGate ι)) (r : ℕ) : FCircuit Unit :=
  comp (gcons gl.get) (gmag gl.get) (Fac.depth r)

/-- The circuit is covered by the translation into the memory model. -/
theorem plain_gword (gl : List (RGate ι)) (r : ℕ) : Plain (gword gl r) :=
  plain_comp _ _ _ (plain_gcons gl.get) (fac_excl_depth r)

/-- **The program of the word without its final measurements** has at most `locU r k m` locations,
idle ones included. -/
theorem length_gword_le (gl : List (RGate ι)) (r : ℕ) (J : Finset (gword gl r).C.Q) :
    (progKs (gword gl r) J).length + 2 ≤ locU r gl.length (Fintype.card ι) := by
  have hb := length_bodyKs_le (gword gl r)
  have hQ : Fintype.card (gword gl r).C.Q = Fintype.card ι + gl.length +
      Fintype.card (TIdx gl.get) * Fintype.card (Fac.depth r).Q := by
    change Fintype.card ((ι ⊕ Fin gl.length) ⊕ (TIdx gl.get × (Fac.depth r).Q)) = _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hL : Fintype.card (gword gl r).C.L ≤
      Fintype.card (TIdx gl.get) * Fintype.card (Fac.depth r).L +
        (4 * gl.length + 2 * Fintype.card ι) := by
    change Fintype.card ((TIdx gl.get × (Fac.depth r).L) ⊕ (gcons gl.get).C.L) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod, ← card_ccirc_L gl.get, ← card_gcons_L]
    omega
  have ht := card_TIdx_le gl.get
  have h1 := card_Q_depth r
  have h2 := card_L_depth r
  have hx : 1 ≤ 15 ^ r := Nat.one_le_pow _ _ (by norm_num)
  rw [progKs, List.length_append, length_resetKs, card_UQ, locU]
  rw [hQ]
  nlinarith [Nat.mul_le_mul hx ht]

/-- **The final state of a branch of the word**: if the bad raw magic states of every factory
contain no malignant set, the register ends in the state of the word, in a product with the other
qubits. -/
theorem exists_consK_gword (gl : List (RGate ι)) (r : ℕ) {ψ : ((gword gl r).C.Q → F2) → ℂ}
    (B : TIdx gl.get → Finset (Fac.depth r).Lv)
    (hB : ∀ i, ∀ S ∈ (Fac.depth r).mal, ¬ S ⊆ B i)
    (hψ : ∀ i x, x ∉ B i → FacT ψ (leafQ (gcons gl.get) (gmag gl.get) (Fac.depth r) (i, x)))
    (hz : ∀ q, (∀ i, tQ gl.get i ≠ q) → ZeroAt ψ (.inl q)) (m : (gword gl r).C.L → Bool) :
    ∃ w : (Fin gl.length ⊕ (TIdx gl.get × (Fac.depth r).Q) → F2) → ℂ,
      consK (gword gl r) m *ᵥ ψ = fun τ => wordVec gl (fun i => τ (.inl (.inl i))) *
        w (Sum.elim (fun i => τ (.inl (.inr i))) fun i => τ (.inr i)) := by
  obtain ⟨w, hw⟩ := exists_consK_comp (gcons gl.get) (gmag gl.get) (Fac.depth r) B hB hψ hz m
  obtain ⟨w', hw'⟩ := exists_consK_gcons gl (m ∘ Sum.inr)
  refine ⟨fun y => w' (y ∘ Sum.inl) * w (y ∘ Sum.inr), hw.trans (funext fun τ => ?_)⟩
  have h := congrFun hw' (τ ∘ Sum.inl)
  refine (congrArg (· * w (τ ∘ Sum.inr)) h).trans ?_
  exact mul_assoc _ _ _

end State


end FProg

end MemTower

end HilbertMB

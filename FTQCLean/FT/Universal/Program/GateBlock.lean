/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program.InputWord

/-!
# A Clifford + `T` word applied to a register

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Sections 13.3-13.5 with Section 15.8.3. The program of a Clifford + `T` word without its final
measurements (`FProg.wordProg`) with an input register (`QSpec.withRegister`) applies the word to
the state of the register: every fault run with faults at the injections of raw magic states that
contain no malignant set of any factory ends in the image of the input on the register, in a product
with a vector of the other qubits. This vector does not depend on the input. So the program is a
gadget that another program can use on some of its qubits, with the preparation of its ancillas
and the distillation of its magic states just before the gate.

## Main definitions

* `FProg.gateLoc`, `FProg.gatePos`: a gate as a gate on a register of one or two qubits.

## Main statements

* `FProg.runsIn_wordProgIn`: the final states of the fault runs on good fault paths.
* `FProg.exists_mulVec_regInp_eq`: **the ancillas end in a state that does not depend on the
  input.**
* `FProg.liftM_gateLoc`: a gate is the gate on its qubits.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip MemEC BlockCode CSSTower HTower STower MTower MInj DistillTower MagicRealize
  CDist

/-! ### The final states -/

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem map_append_append_eq {α β : Type} (f : α → β) (l₁ l₂ : List α) {l₃ : List α} {l : List β}
    (h : l₃.map f = l) : (l₁ ++ (l₂ ++ l₃)).map f = l₁.map f ++ (l₂.map f ++ l) := by
  rw [List.map_append, List.map_append, h]

theorem smul_smul_smul_apply_eq {α : Type} {f : α → ℂ} {u : α} {x y : ℂ} (a b c : ℂ)
    (h : f u = x * y) : (a • b • c • f) u = x * (a * b * c * y) := by
  simp only [Pi.smul_apply, smul_eq_mul, h]
  ring

/-- **The final state of a branch of the consumer on an input register**: the word applied to the
state of the register, in a product with the ancillas. -/
theorem exists_consK_unprep_gcons (gl : List (RGate ι)) (φ : (ι → F2) → ℂ)
    (m : (gcons gl.get).C.L → Bool) :
    ∃ w : (Fin gl.length → F2) → ℂ,
      consK (unprep (gcons gl.get) (univ.image (Sum.inl : ι → ι ⊕ Fin gl.length))) m *ᵥ
        (regM (Sum.inl : ι → ι ⊕ Fin gl.length) φ *ᵥ phiT (tQ gl.get)) =
      fun u => (wordMat gl *ᵥ φ) (u ∘ Sum.inl) * w (u ∘ Sum.inr) := by
  have hr := qrec_gcons gl.get m
  set R : Finset (ι ⊕ Fin gl.length) := univ.image Sum.inl with hR
  have h0 := consK_unprep (gcons gl.get) R m
  generalize qrec (gcons gl.get).C.basis 0 (gcons gl.get).C.prog m = r at hr h0
  have hz : ∀ i : CIdx gl.get, ZeroAt (psi0 gl.get φ) (.inr i.val) := fun i τ hτ => by
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i.val) ?_)
    exact (congrFun (ite_eq_right i.property) _).trans (ite_eq_right hτ)
  obtain ⟨c₁, h₁⟩ := exists_skprod_smul (β := (gcons gl.get).C.basis) (had := (gcons gl.get).had r)
    (ph := (gcons gl.get).ph r) (dg := (gcons gl.get).C.dg) (φ := psi0 gl.get φ) m
    (((waitPre (tQ gl.get)).prog.map fun x => ((Sum.inl x.1 : (gcons gl.get).C.L), x.2)).map
      fun x => (x.1, unOp R x.2)) fun x hx => by
      obtain ⟨x, h1, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨rfl, rfl, rfl, Or.inl ⟨_, rfl⟩⟩
  obtain ⟨c₂, h₂⟩ := exists_skprod_smul (β := (gcons gl.get).C.basis) (had := (gcons gl.get).had r)
    (ph := (gcons gl.get).ph r) (dg := (gcons gl.get).C.dg) (φ := psi0 gl.get φ) m
    (((prepPre (pQ gl.get)).prog.map fun x =>
      ((Sum.inr (Sum.inl x.1) : (gcons gl.get).C.L), x.2)).map fun x => (x.1, unOp R x.2))
    fun x hx => by
      obtain ⟨x, h1, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy
      refine ⟨rfl, rfl, rfl, ?_⟩
      rcases q with j | i
      · exact Or.inl ⟨.inl j, ite_eq_left (mem_image_of_mem _ (mem_univ j))⟩
      · exact Or.inr ⟨.inr i.val, ite_eq_right (by simp [hR, pQ]), hz i⟩
  have h₃ : ((gprog gl.get).map fun x => ((Sum.inr (Sum.inr x.1) : (gcons gl.get).C.L), x.2)).map
      (fun x => (x.1, unOp R x.2)) =
        (gprog gl.get).map fun x => ((Sum.inr (Sum.inr x.1) : (gcons gl.get).C.L), x.2) := by
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact Prod.ext rfl (unOp_of_ne_prep fun q => ops_ne_prep _ _ _ _)
  have h₄ := foldl_gadgets gl.get (Sum.elim (fun p => r (.inr (.inr p))) 0)
    (Sum.elim (fun p => m (.inr (.inr p))) 0) (fun i hi => hr i hi) (List.finRange gl.length) 1
    φ (nu0 gl.get) (List.nodup_finRange _) fun i _ hT => ite_eq_left hT
  rw [one_smul, ← foldl_progG, ← skprod_gprog, foldl_finRange_get, ← prod_reverse_mulVec] at h₄
  refine ⟨fun u => (MagicTwirl.tPhase⁻¹) ^ Fintype.card (TIdx gl.get) * (c₁ * c₂) *
    (1 * ((List.finRange gl.length).map fun i =>
      ∏ j, (gl.get i).cf j (m (.inr (.inr (i, j))))).prod) *
      ∏ i, (List.finRange gl.length).foldl
        (fun ν i => (gl.get i).upd i (m (.inr (.inr (i, 1)))) ν) (nu0 gl.get) i (u i), ?_⟩
  refine (congrArg _ (regM_mulVec_phiT gl.get φ)).trans ((mulVec_smul _ _ _).trans ?_)
  have h₅ := (congrArg (List.map fun x : (gcons gl.get).C.L × Op (ι ⊕ Fin gl.length) =>
    (x.1, unOp R x.2)) (prog_gcons gl.get)).trans (map_append_append_eq _ _ _ h₃)
  refine (congrArg _ ((congrArg (· *ᵥ psi0 gl.get φ) (h0.trans (congrArg (fun P =>
    skprod _ _ _ _ 0 P m) h₅))).trans (skprod_smul_smul h₁ h₂ h₄))).trans (funext fun u => ?_)
  exact smul_smul_smul_apply_eq _ _ _ rfl

/-- The register of the program of a word without its final measurements. -/
def gwordReg (gl : List (RGate ι)) (r : ℕ) (i : ι) : (gword gl r).C.Q :=
  .inl (.inl i)

/-- The register carries no raw magic state. -/
theorem gwordReg_notMem_leafSet (gl : List (RGate ι)) (r : ℕ) (i : ι) :
    gwordReg gl r i ∉ leafSet (gcons gl.get) (gmag gl.get) (Fac.depth r) := fun h => by
  obtain ⟨y, -, e⟩ := mem_image.1 h
  exact gr_ne_inl (gcons gl.get) (gmag gl.get) (Fac.depth r)
    (fun r' h => Sum.inl_ne_inr h.symm) e

/-- The preparations of the register in the composite have no flags. -/
theorem flags_gword_of_prep (gl : List (RGate ι)) (r : ℕ) : ∀ x ∈ (gword gl r).C.prog,
    ∀ q ∈ univ.image (gwordReg gl r), x.2 = .prep q →
      ∀ κ, (gword gl r).had κ x.1 = false ∧ (gword gl r).ph κ x.1 = false := by
  intro x hx q hq hxq κ
  obtain ⟨i, -, rfl⟩ := mem_image.1 hq
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨k, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨⟨l, op⟩, -, rfl⟩ := List.mem_map.1 hx
    cases op with
    | prep q =>
      exact absurd (Op.prep.inj hxq) (gr_ne_inl (gcons gl.get) (gmag gl.get) (Fac.depth r)
        fun r' h => Sum.inl_ne_inr h.symm)
    | _ => cases hxq
  · obtain ⟨⟨l, op⟩, hl, rfl⟩ := List.mem_map.1 hx
    have hl' : (l, op) ∈ (waitPre (tQ gl.get)).prog.map
        (fun x => ((Sum.inl x.1 : (gcons gl.get).C.L), x.2)) ++
          ((prepPre (pQ gl.get)).prog.map
            (fun x => ((Sum.inr (Sum.inl x.1) : (gcons gl.get).C.L), x.2)) ++
              (gprog gl.get).map fun x => ((Sum.inr (Sum.inr x.1) : (gcons gl.get).C.L), x.2)) :=
      prog_gcons gl.get ▸ hl
    rcases (List.mem_append.1 hl').imp_right List.mem_append.1 with h | h | h
    · obtain ⟨y, -, e⟩ := List.mem_map.1 h
      cases e
      exact ⟨rfl, rfl⟩
    · obtain ⟨y, -, e⟩ := List.mem_map.1 h
      cases e
      exact ⟨rfl, rfl⟩
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      cases e
      cases hop : (gl.get z.1).ops z.1 z.2 with
      | prep q => exact absurd hop (ops_ne_prep _ _ _ _)
      | _ => rw [hop] at hxq; cases hxq

/-- **The fault runs on good fault paths apply the word to the register** (Gottesman,
Sections 13.3-13.5): on the input `φ` every fault run on a good fault path ends in the image of `φ`
on the register, in a product with the other qubits. -/
theorem runsIn_wordProgIn (gl : List (RGate ι)) (r : ℕ) {φ : (ι → F2) → ℂ}
    (hφ : star φ ⬝ᵥ φ = 1) {Φ : Finset (Fin (lenG gl r + 2))}
    (hΦ : Φ ∈ goodPaths (gcons gl.get) (gmag gl.get) (Fac.depth r)) :
    ((wordProg gl r).withRegister (gReg_injective gl r) φ hφ).RunsIn Φ
      fun _ => prodSub (gReg gl r) (wordMat gl *ᵥ φ) := by
  classical
  refine runsIn_withRegister (gword gl r) (plain_gword gl r)
    (leafSet (gcons gl.get) (gmag gl.get) (Fac.depth r)) (reg := gwordReg gl r)
    (fun _ _ h => Sum.inl_injective (Sum.inl_injective h))
    (gwordReg_notMem_leafSet gl r) (flags_gword_of_prep gl r) _ hφ
    (fun j hj => (isInj_kindOfList_progKs_iff _ _ _).1 (hΦ.1 j hj)) fun ψ hz hT m => ?_
  obtain ⟨w, hw⟩ := exists_consK_unprep_comp (gcons gl.get) (gmag gl.get) (Fac.depth r)
    (reg := (Sum.inl : ι → ι ⊕ Fin gl.length)) (fun _ _ h => Sum.inl_ne_inr h.symm)
    φ (ψ := ψ)
    (fun i => univ.filter fun x => leafLoc (gcons gl.get) (gmag gl.get) (Fac.depth r) i x ∈ Φ)
    (fun i S hS hS' => hΦ.2 i S hS fun j hj => by
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hj
      exact (mem_filter.1 (hS' hx)).2)
    (fun i x hx => hT _ (mem_image_of_mem _ (mem_univ (i, x))) fun j hj e => hx
      (mem_filter.2 ⟨mem_univ _, by rwa [show leafLoc (gcons gl.get) (gmag gl.get)
        (Fac.depth r) i x = j from Fin.ext e.symm]⟩))
    (fun q hq => hz _ fun hm => by
      obtain ⟨⟨i, y⟩, -, hy⟩ := Finset.mem_image.mp hm
      simp only [leafQ, gr] at hy
      split_ifs at hy
      exact hq i (Sum.inl_injective hy)) m
  obtain ⟨w', hw'⟩ := exists_consK_unprep_gcons gl φ (m ∘ Sum.inr)
  generalize cfgOf (gword gl r) (qrec (gword gl r).C.basis 0 (gword gl r).C.prog m) = c
  refine Set.mem_of_eq_of_mem ?_ (mem_prodSub (reg := gReg gl r) (φ := wordMat gl *ᵥ φ)
    (w := fun τ => if τ ∘ Sum.inr = c then
      w' (fun i => τ (.inl (.inl (.inr i)))) * w (fun i => τ (.inl (.inr i))) else 0)
    fun τ τ' h => ?_)
  · funext τ
    have h1 := (congrFun hw (τ ∘ Sum.inl)).trans
      (congrArg (· * w (fun i => τ (.inl (.inr i)))) (congrFun hw' fun q => τ (.inl (.inl q))))
    by_cases hc : τ ∘ Sum.inr = c
    · exact (ite_eq_left hc).trans (h1.trans ((mul_assoc _ _ _).trans
        (congrArg (_ * ·) (ite_eq_left hc).symm)))
    · exact (ite_eq_right hc).trans ((mul_zero _).symm.trans
        (congrArg (_ * ·) (ite_eq_right hc).symm))
  · have h1 : τ ∘ Sum.inr = τ' ∘ Sum.inr := funext fun q => h _ fun i => Sum.inl_ne_inr
    have h2 : (fun i => τ (.inl (.inl (.inr i)))) = fun i => τ' (.inl (.inl (.inr i))) :=
      funext fun i => h _ fun j e =>
        Sum.inl_ne_inr (Sum.inl_injective (Sum.inl_injective e))
    have h3 : (fun i => τ (.inl (.inr i))) = fun i => τ' (.inl (.inr i)) :=
      funext fun i => h _ fun j e => Sum.inl_ne_inr (Sum.inl_injective e)
    simp only [h1, h2, h3]

end Word

/-! ### Linear maps with product values -/

section Product

variable {Q κ : Type} [Fintype Q] [DecidableEq Q] [Fintype κ] [DecidableEq κ]

theorem regInp_smul (reg : κ → Q) (c : ℂ) (φ : (κ → F2) → ℂ) :
    regInp reg (c • φ) = c • regInp reg φ := by
  funext τ
  simp only [regInp, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem regInp_add (reg : κ → Q) (φ φ' : (κ → F2) → ℂ) :
    regInp reg (φ + φ') = regInp reg φ + regInp reg φ' := by
  funext τ
  simp only [regInp, Pi.add_apply]
  split_ifs <;> simp

/-- **An operator that maps every state `φ` of a register, with the other qubits in `|0⟩`, to `U φ`
in a product with the other qubits**, `U` unitary, leaves the other qubits in a state that does not
depend on `φ`. -/
theorem exists_mulVec_regInp_eq {reg : κ → Q} (hreg : Function.Injective reg)
    {N : Matrix (Q → F2) (Q → F2) ℂ} {U : Matrix (κ → F2) (κ → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (κ → F2) ℂ)
    (h : ∀ φ : (κ → F2) → ℂ, star φ ⬝ᵥ φ = 1 → N *ᵥ regInp reg φ ∈ prodSub reg (U *ᵥ φ)) :
    ∃ w : ({q // ¬ ∃ i, reg i = q} → F2) → ℂ, ∀ φ : (κ → F2) → ℂ,
      N *ᵥ regInp reg φ = fun τ => (U *ᵥ φ) (τ ∘ reg) * w fun q => τ q.val := by
  classical
  -- every vector, by scaling
  have h' : ∀ φ : (κ → F2) → ℂ, N *ᵥ regInp reg φ ∈ prodSub reg (U *ᵥ φ) := by
    intro φ
    by_cases h0 : φ = 0
    · have h1 : regInp reg φ = 0 := by
        subst h0
        exact funext fun τ => ite_self _
      rw [h1, mulVec_zero]
      exact Submodule.zero_mem _
    · obtain ⟨c, v, hv, hc, -⟩ := Kit.exists_smul_eq_of_ne_zero h0
      obtain ⟨w, hw⟩ := h v hv
      refine ⟨w, ?_⟩
      rw [hc, regInp_smul, mulVec_smul, mulVec_smul, hw]
      exact funext fun τ => (mul_assoc _ _ _).symm
  have hU1 : ∀ ψ, U *ᵥ (Uᴴ *ᵥ ψ) = ψ := fun ψ => by
    rw [mulVec_mulVec, ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 hU, one_mulVec]
  have hU2 : ∀ ψ, Uᴴ *ᵥ (U *ᵥ ψ) = ψ := fun ψ => by
    rw [mulVec_mulVec, ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.1 hU, one_mulVec]
  choose W hW using fun ψ => h' (Uᴴ *ᵥ ψ)
  simp only [hU1] at hW
  let e : (κ → F2) → (κ → F2) → ℂ := fun z => Pi.single z 1
  let glue : (κ → F2) → ({q // ¬ ∃ i, reg i = q} → F2) → Q → F2 := fun z y q =>
    if hq : ∃ i, reg i = q then z hq.choose else y ⟨q, hq⟩
  have hg1 : ∀ z y, glue z y ∘ reg = z := fun z y => funext fun i => by
    have hi : ∃ j, reg j = reg i := ⟨i, rfl⟩
    simp only [glue, Function.comp_apply, dite_eq_left hi]
    exact congrArg z (hreg hi.choose_spec)
  have hg2 : ∀ z y, (fun q : {q // ¬ ∃ i, reg i = q} => glue z y q.val) = y := fun z y =>
    funext fun q => dite_eq_right q.property
  have hW' : ∀ ψ z y, (N *ᵥ regInp reg (Uᴴ *ᵥ ψ)) (glue z y) = ψ z * W ψ y := fun ψ z y =>
    (congrFun (hW ψ) _).trans (congrArg₂ (· * ·) (congrArg ψ (hg1 z y))
      (congrArg (W ψ) (hg2 z y)))
  -- one state of the other qubits for all basis states
  have key : ∀ z, W (e z) = W (e 0) := by
    intro z
    by_cases hz : z = 0
    · rw [hz]
    funext y
    have h1 : ∀ x, (N *ᵥ regInp reg (Uᴴ *ᵥ (e z + e 0))) (glue x y) =
        e z x * W (e z) y + e 0 x * W (e 0) y := fun x => by
      rw [mulVec_add, regInp_add, mulVec_add, Pi.add_apply, hW', hW']
    have h2 := (h1 z).symm.trans (hW' _ z y)
    have h3 := (h1 0).symm.trans (hW' _ 0 y)
    simp only [e, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hz,
      Pi.single_eq_of_ne (Ne.symm hz), one_mul, zero_mul, add_zero, zero_add] at h2 h3
    exact h2.trans h3.symm
  refine ⟨W (e 0), fun φ => ?_⟩
  have h1 : φ = ∑ z, (U *ᵥ φ) z • (Uᴴ *ᵥ e z) := by
    conv_lhs => rw [← hU2 φ]
    have h2 : U *ᵥ φ = ∑ z, (U *ᵥ φ) z • e z := by
      funext x
      simp [e, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h2, mulVec_sum]
    exact sum_congr rfl fun z _ => mulVec_smul _ _ _
  have h3 : N *ᵥ regInp reg φ = ∑ z, (U *ᵥ φ) z • N *ᵥ regInp reg (Uᴴ *ᵥ e z) := by
    conv_lhs => rw [h1, regInp_sum, mulVec_sum]
    exact sum_congr rfl fun z _ => mulVec_smul _ _ _
  rw [h3]
  funext τ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hW, key, e, Pi.single_apply]
  simp

end Product

/-! ### A gate on its qubits -/

section Local

variable {κ : Type}

/-- The number of qubits of a gate. -/
def gateAr : RGate κ → ℕ
  | .cx _ _ _ => 2
  | _ => 1

/-- **A gate as a gate on a register of its own qubits.** -/
def gateLoc : (g : RGate κ) → RGate (Fin (gateAr g))
  | .had _ => .had (0 : Fin 1)
  | .t _ => .t (0 : Fin 1)
  | .tdg _ => .tdg (0 : Fin 1)
  | .cx _ _ _ => .cx (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one

/-- The qubits of a gate. -/
def gatePos : (g : RGate κ) → Fin (gateAr g) → κ
  | .had j => fun _ => j
  | .t j => fun _ => j
  | .tdg j => fun _ => j
  | .cx c u _ => ![c, u]

theorem gatePos_injective : ∀ g : RGate κ, Function.Injective (gatePos g)
  | .had _ | .t _ | .tdg _ => Function.injective_of_subsingleton (α := Fin 1) _
  | .cx _ _ h => Matrix.injective_pair_iff_ne.2 h

theorem gateAr_le : ∀ g : RGate κ, gateAr g ≤ 2
  | .had _ | .t _ | .tdg _ => one_le_two
  | .cx _ _ _ => le_rfl

variable [Fintype κ] [DecidableEq κ]

/-- **A gate is the gate on its qubits**, the identity on the others. -/
theorem liftM_gateLoc : ∀ g : RGate κ, liftM (gatePos g) (gateLoc g).mat = g.mat
  | .had j => liftM_onSite (gatePos_injective (.had j)) (0 : Fin 1) _
  | .t j => liftM_onSite (gatePos_injective (.t j)) (0 : Fin 1) _
  | .tdg j => liftM_onSite (gatePos_injective (.tdg j)) (0 : Fin 1) _
  | .cx _ _ h => liftM_cnot (Matrix.injective_pair_iff_ne.2 h) (a := (0 : Fin 2))
      (c := (1 : Fin 2)) Fin.zero_ne_one

end Local

end FProg

end MemTower

end HilbertMB

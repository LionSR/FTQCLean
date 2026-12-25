/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Univ157RegRuns
import FTQCLean.FT.LineCP5.RandomGadget

/-!
# The runs of the reference circuit are runs of the circuit

Let `E` be a circuit with a register `ι`, and `G` its reference circuit (`QHam.refC`). The part of
a fault run of `G` on locations of `E` with the copies in `|x⟩` is a multiple of a fault run of
`E` from the state `|x⟩` of the register. Hence the combination of these parts with the
coefficients `φ x` is a fault run of `E` from the state `φ` (`QHam.regL_mem`).

## Main definitions

* `QHam.regL`: the combination of the parts of an amplitude vector of `G`.

## Main statements

* `QHam.exists_eq_liftM`: a local operator on moved qubits is a moved local operator.
* `QHam.regL_mem`: the fault runs of `E` from the state `φ` of the register.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MInj
  DistillTower

variable {Out : Type}

/-! ### Local operators on moved qubits -/

section Restr

variable {Q Q' : Type} {e : Q → Q'}

/-- The operator on the moved qubits, with the other qubits in `|0⟩`. -/
noncomputable def restrM (e : Q → Q') (A : Matrix (Q' → F2) (Q' → F2) ℂ) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  fun y y' => A (Function.extend e y 0) (Function.extend e y' 0)

theorem restrM_liftM (he : Function.Injective e) (B : Matrix (Q → F2) (Q → F2) ℂ) :
    restrM e (liftM e B) = B := by
  funext y y'
  refine (liftM_apply_of_agree B fun z hz => ?_).trans ?_
  · rw [extend_off _ _ hz, extend_off _ _ hz]
  · rw [extend_comp he, extend_comp he]

/-- **A local operator on moved qubits is a moved operator.** -/
theorem liftM_restrM [DecidableEq Q'] (he : Function.Injective e) {S : Finset Q}
    {A : Matrix (Q' → F2) (Q' → F2) ℂ} (hA : IsLocalMat (S.image e) A) :
    liftM e (restrM e A) = A := by
  funext x y
  by_cases h : ∀ z, z ∉ Set.range e → x z = y z
  · rw [liftM_apply_of_agree _ h]
    set z : Q' → F2 := x + Function.extend e (x ∘ e) 0 with hz
    have hself : ∀ a b : F2, b + (a + b) = a := by decide
    have hz0 : ∀ q ∈ S.image e, z q = 0 := by
      intro q hq
      obtain ⟨q', -, rfl⟩ := mem_image.mp hq
      have e1 : Function.extend e (x ∘ e) 0 (e q') = x (e q') := he.extend_apply _ _ q'
      rw [hz, Pi.add_apply, e1]
      exact CharTwo.add_self_eq_zero _
    have h1 : Function.extend e (x ∘ e) 0 + z = x := by
      funext q
      exact hself (x q) _
    have h2 : Function.extend e (y ∘ e) 0 + z = y := by
      funext q
      by_cases hq : q ∈ Set.range e
      · obtain ⟨q', rfl⟩ := hq
        have h3 : z (e q') = 0 := by
          have e1 : Function.extend e (x ∘ e) 0 (e q') = x (e q') := he.extend_apply _ _ q'
          rw [hz, Pi.add_apply, e1]
          exact CharTwo.add_self_eq_zero _
        rw [Pi.add_apply, h3, add_zero]
        exact he.extend_apply _ _ q'
      · rw [Pi.add_apply, extend_off _ _ hq, hz, Pi.add_apply, extend_off _ _ hq, h q hq]
        change 0 + (y q + 0) = y q
        rw [zero_add, add_zero]
    have := hA.2 (Function.extend e (x ∘ e) 0) (Function.extend e (y ∘ e) 0) z hz0
    rw [h1, h2] at this
    exact this.symm
  · rw [liftM_apply_of_not _ h]
    push Not at h
    obtain ⟨q, hq, hne⟩ := h
    refine (hA.1 x y ⟨q, fun hm => hq ?_, hne⟩).symm
    obtain ⟨q', -, rfl⟩ := mem_image.mp hm
    exact ⟨q', rfl⟩

/-- The restriction of a local operator is local. -/
theorem isLocalMat_restrM [DecidableEq Q'] (he : Function.Injective e) {S : Finset Q}
    {A : Matrix (Q' → F2) (Q' → F2) ℂ} (hA : IsLocalMat (S.image e) A) :
    IsLocalMat S (restrM e A) := by
  refine ⟨fun y y' ⟨q, hq, hne⟩ => ?_, fun y y' z hz => ?_⟩
  · refine hA.1 _ _ ⟨e q, fun hm => hq ?_, ?_⟩
    · obtain ⟨q', hq', h⟩ := mem_image.mp hm
      exact he h ▸ hq'
    · rw [he.extend_apply, he.extend_apply]
      exact hne
  · have h1 : ∀ v : Q → F2, Function.extend e (v + z) 0 =
        Function.extend e v 0 + Function.extend e z 0 := fun v => by
      funext q
      by_cases hq : q ∈ Set.range e
      · obtain ⟨q', rfl⟩ := hq
        rw [Pi.add_apply, he.extend_apply, he.extend_apply, he.extend_apply]
        rfl
      · rw [Pi.add_apply, extend_off _ _ hq, extend_off _ _ hq, extend_off _ _ hq]
        exact (add_zero _).symm
    unfold restrM
    rw [h1, h1]
    refine hA.2 _ _ _ fun q hq => ?_
    obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
    rw [he.extend_apply]
    exact hz q' hq'

end Restr

/-! ### The runs of the reference circuit -/

section Ref

variable {R : Type} [Fintype R] [DecidableEq R] {E : STower.Circuit Out} {ι : R → E.Q}

/-- **The reference circuit ends with `E`.** -/
theorem isCTail_refC (E : STower.Circuit Out) (ι : R → E.Q) :
    IsCTail (refC E ι) E Sum.inr Sum.inl (bellProg E ι) where
  injL := Sum.inr_injective
  inj := Sum.inl_injective
  eq := refC_prog E ι
  ideal := fun x => funext fun b => skraus_map (Q' := (refC E ι).Q) Sum.inl_injective _ _ _ _ x.2 b

/-- **The combination of the parts of an amplitude vector** of the reference circuit at the record
`c` of the prefix, with the coefficients `φ t` at the value `t` of the copies. -/
noncomputable def regL (E : STower.Circuit Out) (ι : R → E.Q) (φ : (R → F2) → ℂ)
    (c : R × Fin 3 → Bool) :
    (Cfg (refC E ι).L (refC E ι).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q → ℂ) where
  toFun ζ y := ∑ t : R → F2, φ t * ζ (Sum.elim c y.1, Sum.elim y.2 t)
  map_add' ζ ζ' := funext fun y => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a ζ := funext fun y => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun t _ => mul_left_comm _ _ _

omit [DecidableEq R] in
/-- All pairs of the register and its copies are entangled: the register holds the value of the
copies. -/
theorem isPaired_iff {Q : Type} {ι : R → Q} (hι : Function.Injective ι) (z : Q → F2)
    (t : R → F2) : IsPaired ι (univ : Finset R).toList (Sum.elim z t) ↔ z = ext ι t := by
  constructor
  · rintro ⟨h1, -, h3⟩
    funext q
    by_cases hq : q ∈ Set.range ι
    · obtain ⟨r, rfl⟩ := hq
      exact (h1 r (mem_toList.mpr (mem_univ r))).trans (congrFun (ext_comp hι t) r).symm
    · exact (h3 q hq).trans (ext_off t fun ⟨r, hr⟩ => hq ⟨r, hr⟩).symm
  · rintro rfl
    refine ⟨fun r _ => congrFun (ext_comp hι t) r, fun r hr => ?_, fun q hq => ?_⟩
    · exact absurd (mem_toList.mpr (mem_univ r)) hr
    · exact ext_off t fun ⟨r, hr⟩ => hq ⟨r, hr⟩

/-- **The fault runs of the reference circuit on locations of `E` give fault runs of `E` from
every state of the register.** -/
theorem regL_mem (hι : Function.Injective ι) (φ : (R → F2) → ℂ) (c : R × Fin 3 → Bool)
    (Ω : Finset E.L) {ζ : Cfg (refC E ι).L (refC E ι).Q → ℂ}
    (hζ : ζ ∈ runSpanC (refC E ι) (Ω.image Sum.inr)) :
    regL E ι φ c ζ ∈ runR E Ω (inpR ι φ) := by
  classical
  refine (Submodule.span_le (p := (runR E Ω (inpR ι φ)).comap (regL E ι φ c))).mpr ?_ hζ
  rintro _ ⟨N, hN, rfl⟩
  set N' : E.L → Bool → Matrix (E.Q → F2) (E.Q → F2) ℂ := fun l b =>
    restrM Sum.inl (N (Sum.inr l) b) with hN'
  have hmem : ∀ x ∈ E.prog, ((Sum.inr x.1, x.2.map Sum.inl Sum.inl_injective) :
      (refC E ι).L × Op (refC E ι).Q) ∈ (refC E ι).prog := fun x hx => by
    rw [refC_prog]
    exact List.mem_append_right _ ((mem_mapP _).mpr ⟨x, hx, rfl⟩)
  have hloc : ∀ x ∈ E.prog, ∀ b,
      IsLocalMat ((opSupp x.2).image (Sum.inl : E.Q → E.Q ⊕ R)) (N (Sum.inr x.1) b) :=
    fun x hx b => (BS5Line.opSupp_map (Q' := E.Q ⊕ R) _ Sum.inl_injective x.2) ▸
      (frames_mono _ (subset_univ _) hN _ (hmem x hx)).2 (mem_univ _) b
  have hlift : ∀ l : E.L, N (Sum.inr l) = fun b => liftM Sum.inl (N' l b) := fun l => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (E.complete l)
    exact funext fun b =>
      (liftM_restrM (Q' := E.Q ⊕ R) Sum.inl_injective (hloc x hx b)).symm
  have hfr : N' ∈ Frames E Ω := fun x hx => by
    refine ⟨fun hxΩ => funext fun b => ?_, fun _ b =>
      isLocalMat_restrM Sum.inl_injective (hloc x hx b)⟩
    have h1 : N (Sum.inr x.1) = _ := (hN _ (hmem x hx)).1 fun hm => by
      obtain ⟨l, hl, e⟩ := mem_image.mp hm
      exact hxΩ (Sum.inr_injective e ▸ hl)
    change restrM Sum.inl (N (Sum.inr x.1) b) = _
    rw [h1]
    exact (congrArg (restrM Sum.inl) (congrFun ((isCTail_refC E ι).ideal x) b)).trans
      (restrM_liftM Sum.inl_injective _)
  have hpre : ∀ (x : R × Fin 3) (op), ((Sum.inl x, op) : (refC E ι).L × Op (refC E ι).Q) ∈
      bellProg E ι → N (Sum.inl x) = idealK (refC E ι) (Sum.inl x, op) := fun x op hx => by
    refine (hN (Sum.inl x, op) ?_).1 fun hm => ?_
    · rw [refC_prog]
      exact List.mem_append_left _ hx
    · obtain ⟨l, -, e⟩ := mem_image.mp hm
      exact Sum.inr_ne_inl e
  obtain ⟨a, ha⟩ := exists_nprod_bell (N := fun x => N (Sum.inl x)) hι
    (fun r => (hpre _ _ (mem_bellProg.mpr ⟨r, Or.inl rfl⟩)).trans
      (skraus_prep true false false false (Sum.inr r)))
    (fun r => (hpre _ _ (mem_bellProg.mpr ⟨r, Or.inr (Or.inl rfl)⟩)).trans
      (skraus_prep false false false false (Sum.inl (ι r))))
    (fun r => (hpre _ _ (mem_bellProg.mpr ⟨r, Or.inr (Or.inr rfl)⟩)).trans
      (QCoh.skraus_cnot false false false false _)) c (univ : Finset R).toList (nodup_toList _)
  have key : regL E ι φ c (runC (refC E ι).prog N) =
      a • runF (cfgOf (inpR ι φ)) E.prog N' := by
    funext y
    have h1 : ∀ t : R → F2, runC (refC E ι).prog N (Sum.elim c y.1, Sum.elim y.2 t) =
        (nprod N' E.prog y.1 *ᵥ fun z => if z = ext ι t then a else 0) y.2 := fun t => by
      refine (runC_circuit_apply (refC E ι) N _).trans ?_
      refine ((isCTail_refC E ι).nprod_mulVec hlift (N₀ := N) (fun _ _ => rfl) _ _ _).trans ?_
      refine congrArg (fun f => (nprod N' E.prog y.1 *ᵥ f) y.2) (funext fun z => ?_)
      have e1 : Function.extend Sum.inl z (Sum.elim y.2 t) = Sum.elim z t :=
        (eq_iff_agree (e := Sum.inl) _ _).mpr ⟨fun q hq => (extend_off _ _ hq).trans (by
          rcases q with q | r
          · exact absurd ⟨q, rfl⟩ hq
          · rfl), extend_comp Sum.inl_injective _ _⟩
      have e2 := nprod_map Sum.inl N (bellPre ι).prog (Sum.elim c y.1)
      refine (congrArg₂ (fun K v => (K *ᵥ Pi.single 0 1) v) e2 e1).trans ?_
      refine (ha (Sum.elim z t)).trans ?_
      exact if_congr (isPaired_iff hι z t) rfl rfl
    change ∑ t : R → F2, φ t * runC (refC E ι).prog N (Sum.elim c y.1, Sum.elim y.2 t) = _
    simp only [h1]
    refine Eq.trans ?_ (congrArg (a * ·) (runF_circuit_apply E (inpR ι φ) N' y)).symm
    simp only [mulVec, dotProduct, inpR, isoM, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun t _ => ?_
    split_ifs
    · ring
    · ring
  change regL E ι φ c (runC (refC E ι).prog N) ∈ runR E Ω (inpR ι φ)
  rw [key]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨N', hfr, rfl⟩)

end Ref

end QHam

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Universal.RegRuns
import FTQCLean.FT.Hamiltonian.Universal.Weight
import FTQCLean.FT.Tower.Coherent.FeedForward

/-!
# The embedding of the runs with an encoded register

Let `E` be a circuit with a register `ι`, and `G` its reference circuit (`QHam.refC`). The
amplitude vectors of the simulation of `E` are embedded in those of the simulation of `G` with its
waiting steps, once for every value `x` of the copies of the register: a configuration of the
simulation of `G` whose copies hold codewords of `x` and whose prefix has the record `0` gets the
amplitude of its part in the simulation of `E`, times the amplitude of the prefix
(`QHam.embK`, `QHam.kAmp`).

## Main definitions

* `QHam.recut`: the part of a configuration in the simulation of `E`.
* `QHam.kAmp`, `QHam.embK`: the amplitude of the prefix, and the embedding.

## Main statements

* `QHam.sum_embK`: the fault runs of the simulation of `E` from the codeword states are parts of a
  fault run of the simulation of `G`.
* `QHam.exists_embK_inner`: the embedding is a multiple of an isometry.
* `QHam.embK_flip`: a logical flip of a copy changes the value of the copies.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63).
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MInj
  DistillTower

variable {Out : Type}

/-! ### Sums over the fibres of a homomorphism with a section -/

/-- **A sum over the fibres of a homomorphism** of a weight that is constant along a section. -/
theorem sum_fibre {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] (ρ : X → Y) (s : Y → X) (hρ : ∀ p y, ρ (p + s y) = ρ p + y) (w : X → ℂ)
    (hw : ∀ p y, w (p + s y) = w p) (f : Y → ℂ) :
    ∑ p, w p * f (ρ p) = (∑ p, if ρ p = 0 then w p else 0) * ∑ y, f y := by
  have h1 : ∀ y, ∑ p, (if ρ p = 0 then w p else 0) = ∑ p, if ρ p = y then w p else 0 :=
    fun y => Fintype.sum_equiv (Equiv.addRight (s y)) _ _ fun p => by
      rw [Equiv.coe_addRight, hρ, hw]
      exact if_congr (add_eq_right (b := y)).symm rfl rfl
  have h2 : (∑ p, if ρ p = 0 then w p else 0) * ∑ y, f y =
      ∑ y, ∑ p, (if ρ p = y then w p else 0) * f y := by
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by rw [h1 y, sum_mul]
  rw [h2, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

section Amp

variable {R : Type} [Fintype R] [DecidableEq R] {E : STower.Circuit Out} {ι : R → E.Q}

/-- The part of a configuration of the simulation of the reference circuit in the simulation of
`E`. -/
noncomputable def recut (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ)
    (p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q) : Cfg (sft E).L (sft E).Q :=
  (fun s => p.1 (Sum.inl ((isTail_refC h).eSite s)), fun q => p.2 ((isTail_refC h).eFQ q))

/-- The word of the copy of the register qubit `r`. -/
noncomputable def cpW (σ : (refC E ι).L → ℕ)
    (p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q) (r : R) : W7 :=
  wdB p.2 (copyB _ _ _ r)

open Classical in
/-- The weight of the configurations whose record vanishes on the prefix. -/
noncomputable def recWt (σ : (refC E ι).L → ℕ)
    (p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q) : ℂ :=
  if ∀ s : Site (refC E ι).fixC.prog, IsPre s → recS (refC E ι) σ p s = false then 1 else 0

/-- It is a weight of the \*-decoder. -/
theorem isWeight_recWt (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ) :
    IsWeight (refC E ι) σ (recWt σ) := by
  refine isWeight_rec (refC E ι) σ IsPre ?_
  rintro s ⟨x, hx⟩ l q i hl rfl
  have hl' : l = Sum.inl x := hx
  subst hl'
  exact opOf_inl_ne_meas h x q hl

open Classical in
/-- A combination of states selected by codewords, as a sum over the values of the codewords. -/
theorem mulVec_exact {n : Type} [Fintype n] (a : ℂ) (w : R → W7) (K : Matrix n n ℂ)
    (enc : (R → Bool) → n → ℂ) (y : n) :
    (K *ᵥ fun z => if ∀ r, syn (w r) = 0 then a * enc (fun r => par (w r)) z else 0) y =
      ∑ x, (if ∀ r, Exact (w r) (x r) then a else 0) * (K *ᵥ enc x) y := by
  split_ifs with hsyn
  · rw [Fintype.sum_eq_single (fun r => par (w r)) fun x hx => ?_, ite_eq_left fun r =>
      ⟨hsyn r, rfl⟩]
    · exact congrFun (mulVec_smul K a _) _
    · rw [ite_eq_right fun hx' => hx (funext fun r => (hx' r).2.symm), zero_mul]
  · rw [sum_eq_zero fun x _ => by
      rw [ite_eq_right fun hx' => hsyn fun r => (hx' r).1, zero_mul]]
    exact congrFun (mulVec_zero K) _

open Classical in
/-- **The amplitude of the prefix** at a configuration of the simulation of the reference circuit
whose copies hold codewords of `x`. -/
noncomputable def kAmp (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ) (x : R → Bool)
    (p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q) : ℂ :=
  recWt σ p * if (∀ c, p.1 (Sum.inr c) = false) ∧ ∀ r, Exact (cpW σ p r) (x r) then
    preSt E ι (fun s => p.1 (Sum.inl s)) (clrB h p.2) else 0

/-- **The embedding of the amplitude vectors of the simulation of `E`** in those of the simulation
of the reference circuit, for the value `x` of the copies. -/
noncomputable def embK (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ)
    (x : R → Bool) : (Cfg (sft E).L (sft E).Q → ℂ) →ₗ[ℂ]
      (Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q → ℂ) where
  toFun ξ p := kAmp h σ x p * ξ (recut h σ p)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem embK_apply (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ) (x : R → Bool)
    (ξ : Cfg (sft E).L (sft E).Q → ℂ) (p) :
    embK h σ x ξ p = kAmp h σ x p * ξ (recut h σ p) := rfl

/-! ### The fault runs -/

/-- **The codeword state `|x̄⟩`** on the register blocks of the simulation of `E`, with `|0⟩` on all
other qubits (unnormalized). -/
noncomputable def encS (E : STower.Circuit Out) (ι : R → E.Q) (x : R → Bool) :
    ((sft E).Q → F2) → ℂ :=
  encW (L := E.L) (Lk := Lnk E.prog) ι x

/-- The copies are not qubits of the simulation of `E`. -/
theorem copyB_notMem_range (h : PrepFirstS (Set.range ι) E.prog) (r : R) (i : Fin 7) :
    ((copyB _ _ _ r, i) : FQ (refC E ι).fixC.prog) ∉ Set.range (isTail_refC h).eFQ := by
  rintro ⟨⟨b, j⟩, hb⟩
  rcases b with q | b | b
  · exact Sum.inl_ne_inr (Sum.inl_injective (congrArg Prod.fst hb))
  · exact Sum.inr_ne_inl (congrArg Prod.fst hb)
  · exact Sum.inr_ne_inl (congrArg Prod.fst hb)

/-- The part of a configuration on the ancillas of the prefix does not depend on the qubits of
the simulation of `E`. -/
theorem clrB_congr (h : PrepFirstS (Set.range ι) E.prog) {y y' : FQ (refC E ι).fixC.prog → F2}
    (hy : ∀ q, q ∉ Set.range (isTail_refC h).eFQ → (∀ r, q.1 ≠ copyB _ _ _ r) → y' q = y q) :
    clrB h y' = clrB h y := by
  funext q
  simp only [clrB]
  split_ifs with hq
  · rfl
  · push Not at hq
    exact hy q hq.2 hq.1

open Classical in
/-- The state after the prefix with the qubits of the simulation of `E` overwritten. -/
theorem preSt_extend (hι : Function.Injective ι) (h : PrepFirstS (Set.range ι) E.prog)
    (s : (refS E ι).L → Bool) (y : FQ (refC E ι).fixC.prog → F2) (z : FQ E.prog → F2) :
    preSt E ι s (Function.extend (isTail_refC h).eFQ z y) =
      if ∀ r, syn (wdB y (copyB _ _ _ r)) = 0 then
        preSt E ι s (clrB h y) * encW ι (fun r => par (wdB y (copyB _ _ _ r))) z else 0 := by
  have h1 : ∀ r, wdB (Function.extend (isTail_refC h).eFQ z y) (copyB _ _ _ r) =
      wdB y (copyB _ _ _ r) := fun r => funext fun i =>
    congrArg F2.toBool (extend_off z y (copyB_notMem_range h r i))
  have h2 : clrB h (Function.extend (isTail_refC h).eFQ z y) = clrB h y :=
    clrB_congr h fun q hq _ => extend_off z y hq
  have h3 : Function.extend (isTail_refC h).eFQ z y ∘ (isTail_refC h).eFQ = z :=
    Function.extend_comp (isTail_refC h).eFQ_injective z y
  refine (preSt_apply hι h s _).trans ?_
  refine if_congr (forall_congr' fun r => ?_) (congrArg₂ (· * ·) (congrArg (preSt E ι s) h2)
    (congrArg₂ (encW ι) (funext fun r => congrArg par (h1 r)) h3)) rfl
  exact iff_of_eq (congrArg (fun w => syn w = 0) (h1 r))

/-- **The fault runs of the simulation of `E` from the codeword states are the parts of a fault run
of the simulation of the reference circuit** at the configurations whose record vanishes on the
prefix. -/
theorem sum_embK (hι : Function.Injective ι) (h : PrepFirstS (Set.range ι) E.prog)
    {σ : (refC E ι).L → ℕ} (hσ : IsSched (refS E ι).prog (sftTime (refC E ι).fixC σ))
    {Φ : Finset (sft E).L}
    {M : (sft E).L → Bool → Matrix ((sft E).Q → F2) ((sft E).Q → F2) ℂ}
    (hM : M ∈ Frames (sft E) Φ) (p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q) :
    recWt σ p * runC (ftW (refC E ι) σ).prog
        (gluM (isTail_refC h).eSite (isTail_refC h).eFQ (sftTime (refC E ι).fixC σ) M) p =
      ∑ x, embK h σ x (runF (cfgOf (encS E ι x)) (sft E).prog M) p := by
  classical
  rw [runC_gluM _ (isCTail_refS h) hσ hM p]
  by_cases hc : ∀ c, p.1 (Sum.inr c) = false
  · rw [ite_eq_left hc]
    set s : (refS E ι).L → Bool := fun s => p.1 (Sum.inl s) with hs
    have h1 : (fun z => (nprod (idealM (refS E ι)) (preP E ι) s *ᵥ Pi.single 0 1)
        (Function.extend (isTail_refC h).eFQ z p.2)) = fun z =>
          if ∀ r, syn (cpW σ p r) = 0 then
            preSt E ι s (clrB h p.2) * encS E ι (fun r => par (cpW σ p r)) z else 0 :=
      funext fun z => preSt_extend hι h s p.2 z
    have h2 := mulVec_exact (preSt E ι s (clrB h p.2)) (cpW σ p)
      (nprod M (sft E).prog (recut h σ p).1) (encS E ι) (recut h σ p).2
    refine (congrArg (fun f => recWt σ p *
      (nprod M (sft E).prog (recut h σ p).1 *ᵥ f) (recut h σ p).2) h1).trans ?_
    rw [h2, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    refine Eq.trans ?_ (congrArg (kAmp h σ x p * ·)
      (runF_circuit_apply (sft E) (encS E ι x) M (recut h σ p))).symm
    rw [← mul_assoc]
    refine congrArg (· * _) (congrArg (recWt σ p * ·) ?_)
    exact if_congr (and_iff_right hc).symm rfl rfl
  · rw [ite_eq_right hc, mul_zero, sum_eq_zero fun x _ => ?_]
    rw [embK_apply, kAmp, ite_eq_right fun hx => hc hx.1, mul_zero, zero_mul]

/-! ### The embedding is a multiple of an isometry -/

/-- The amplitude of the prefix depends on the prefix, the waits and the copies only. -/
theorem kAmp_congr (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ) (x : R → Bool)
    {p p' : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q}
    (h1 : ∀ s : Site (refC E ι).fixC.prog, IsPre s → p'.1 (Sum.inl s) = p.1 (Sum.inl s))
    (h2 : ∀ c, p'.1 (Sum.inr c) = p.1 (Sum.inr c))
    (h3 : ∀ q, q ∉ Set.range (isTail_refC h).eFQ → p'.2 q = p.2 q) :
    kAmp h σ x p' = kAmp h σ x p := by
  classical
  have e1 : recWt σ p' = recWt σ p := by
    refine if_congr (forall_congr' fun s => forall_congr' fun hs => ?_) rfl rfl
    exact iff_of_eq (congrArg (· = false)
      (QFF.regRec_apply_congr (ftW (refC E ι) σ).prog (h1 s hs)))
  have e2 : cpW σ p' = cpW σ p := funext fun r => funext fun i =>
    congrArg F2.toBool (h3 _ (copyB_notMem_range h r i))
  have e3 : preSt E ι (fun s => p'.1 (Sum.inl s)) (clrB h p'.2) =
      preSt E ι (fun s => p.1 (Sum.inl s)) (clrB h p.2) := by
    refine congrArg₂ (fun K y => (K *ᵥ (Pi.single 0 1 : _ → ℂ)) y) ?_
      (clrB_congr h fun q hq _ => h3 q hq)
    exact nprod_congr_reg _ fun a ha => h1 _ (isPre_of_mem_preP ha)
  simp only [kAmp, e1, e2, e3, h2]

/-- A configuration of the simulation of `E` as one of the simulation of the reference circuit,
with `0` elsewhere. -/
noncomputable def secC (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ)
    (y : Cfg (sft E).L (sft E).Q) : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q :=
  (Sum.elim (Function.extend (isTail_refC h).eSite y.1 fun _ => false) fun _ => false,
    Function.extend (isTail_refC h).eFQ y.2 fun _ => 0)

theorem recut_add_secC (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ)
    (p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q) (y : Cfg (sft E).L (sft E).Q) :
    recut h σ (p + secC h σ y) = recut h σ p + y :=
  Prod.ext (funext fun s => congrArg (p.1 (Sum.inl ((isTail_refC h).eSite s)) + ·)
      ((isTail_refC h).eSite_injective.extend_apply y.1 (fun _ => false) s))
    (funext fun q => congrArg (p.2 ((isTail_refC h).eFQ q) + ·)
      ((isTail_refC h).eFQ_injective.extend_apply y.2 (fun _ => 0) q))

theorem kAmp_add_secC (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ)
    (x : R → Bool) (p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q)
    (y : Cfg (sft E).L (sft E).Q) : kAmp h σ x (p + secC h σ y) = kAmp h σ x p := by
  refine kAmp_congr h σ x (fun s hs => ?_) (fun c => Bool.add_false _) fun q hq => ?_
  · have e : Function.extend (isTail_refC h).eSite y.1 (fun _ => false) s = false :=
      Function.extend_apply' _ _ _ fun ⟨s₀, h0⟩ => not_isPre_eSite h s₀ (h0 ▸ hs)
    exact (congrArg (p.1 (Sum.inl s) + ·) e).trans (Bool.add_false _)
  · have e : Function.extend (isTail_refC h).eFQ y.2 (fun _ => 0) q = 0 := extend_off y.2 _ hq
    exact (congrArg (p.2 q + ·) e).trans (add_zero _)

/-- The amplitude of the prefix does not vanish at the clear configuration. -/
theorem kAmp_zero_ne_zero (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ) :
    kAmp h σ 0 0 ≠ 0 := by
  have e1 : recWt (E := E) (ι := ι) σ 0 = 1 := ite_eq_left fun s _ => by
    by_contra hne
    exact Bool.false_ne_true (regRec_eq_true (Bool.eq_true_of_not_eq_false hne)).2
  have e2 : clrB h 0 = 0 := funext fun q => by
    simp only [clrB]
    split_ifs <;> rfl
  rw [kAmp, e1, one_mul, ite_eq_left ⟨fun _ => rfl, fun r => exact_zero⟩]
  exact e2.symm ▸ preSt_zero_ne_zero h

/-- **The embedding for the value `0` of the copies is a multiple of an isometry.** -/
theorem exists_embK_inner (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ξ ξ', ∑ p, star (embK h σ 0 ξ p) * embK h σ 0 ξ' p =
      (κ : ℂ) * ∑ q, star (ξ q) * ξ' q := by
  classical
  have h0 : recut h σ 0 = 0 := rfl
  refine ⟨∑ p, if recut h σ p = 0 then ‖kAmp h σ 0 p‖ ^ 2 else 0, ?_, fun ξ ξ' => ?_⟩
  · refine sum_pos' (fun p _ => ?_) ⟨0, mem_univ _, ?_⟩
    · split_ifs
      · positivity
      · exact le_rfl
    · rw [ite_eq_left h0]
      exact pow_pos (norm_pos_iff.mpr (kAmp_zero_ne_zero h σ)) 2
  · have e := sum_fibre (recut h σ) (secC h σ) (recut_add_secC h σ)
      (fun p => ((‖kAmp h σ 0 p‖ ^ 2 : ℝ) : ℂ)) (fun p y => by rw [kAmp_add_secC])
      fun q => star (ξ q) * ξ' q
    refine Eq.trans (sum_congr rfl fun p _ => ?_) (e.trans ?_)
    · rw [embK_apply, embK_apply, star_mul', mul_mul_mul_comm, Complex.ofReal_pow,
        ← Complex.conj_mul']
      rfl
    · rw [Complex.ofReal_sum]
      refine congrArg (· * _) (sum_congr rfl fun p _ => ?_)
      split_ifs <;> simp

/-! ### Logical flips of the copies -/

/-- **A logical flip of the copy of `r` changes the value of the copies at `r`.** -/
theorem embK_flip (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ) (x : R → Bool)
    (r : R) (o) (ξ : Cfg (sft E).L (sft E).Q → ℂ)
    (p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q) :
    embK h σ (Function.update x r (!x r)) ξ
        (p.1, p.2 + qubWord (dataQub (refC E ι) σ (Sum.inr r)) (oddRep o)) =
      embK h σ x ξ p := by
  classical
  set u := qubWord (dataQub (refC E ι) σ (Sum.inr r)) (oddRep o) with hu
  have hu1 : ∀ q : FQ (refC E ι).fixC.prog, (∀ r, q.1 ≠ copyB _ _ _ r) → u q = 0 := fun q hq =>
    qubWord_apply_of_ne _ fun i hi => hq r (congrArg Prod.fst hi).symm
  have hw : ∀ r', cpW σ (p.1, p.2 + u) r' =
      if r' = r then cpW σ p r + oddRep o else cpW σ p r' := by
    intro r'
    funext i
    change F2.toBool (p.2 _ + u _) = _
    by_cases hr : r' = r
    · subst hr
      have e : u (copyB _ _ _ r', i) = if oddRep o i then 1 else 0 :=
        qubWord_apply (c := dataQub (refC E ι) σ (Sum.inr r'))
          (fun i j h => congrArg Prod.snd h) (oddRep o) i
      rw [e, ite_eq_left rfl]
      have hb : ∀ (a : F2) (b : Bool), F2.toBool (a + if b then 1 else 0) = F2.toBool a + b := by
          decide
      exact hb _ _
    · have e : u (copyB _ _ _ r', i) = 0 := qubWord_apply_of_ne _ fun j hj =>
        hr (Sum.inr_injective (Sum.inl_injective (congrArg Prod.fst hj))).symm
      rw [e, add_zero, ite_eq_right hr]
      rfl
  have hE : ∀ (w : W7) (b : Bool), Exact (w + oddRep o) (!b) ↔ Exact w b := fun w b => by
    have h1 := oddRep_exact o
    unfold Exact
    rw [syn_add, par_add, h1.1, h1.2, add_zero]
    generalize par w = c
    revert b c
    exact fun b c => and_congr_right fun _ => by revert b c; decide
  have e1 : (∀ r', Exact (cpW σ (p.1, p.2 + u) r') (Function.update x r (!x r) r')) ↔
      ∀ r', Exact (cpW σ p r') (x r') := forall_congr' fun r' => by
    rw [hw]
    by_cases hr : r' = r
    · subst hr
      rw [ite_eq_left rfl, Function.update_self]
      exact hE _ _
    · rw [ite_eq_right hr, Function.update_of_ne hr]
  have e2 : clrB h (p.2 + u) = clrB h p.2 := clrB_congr h fun q _ hq =>
    (congrArg (p.2 q + ·) (hu1 q hq)).trans (add_zero _)
  have e3 : recut h σ (p.1, p.2 + u) = recut h σ p := Prod.ext rfl (funext fun q =>
    (congrArg (p.2 ((isTail_refC h).eFQ q) + ·) (hu1 _ fun r' hr' =>
      copyB_notMem_range h r' q.2 ⟨q, Prod.ext hr' rfl⟩)).trans (add_zero _))
  rw [embK_apply, embK_apply, e3]
  refine congrArg (· * ξ (recut h σ p)) (congrArg (recWt σ p * ·) ?_)
  exact if_congr (and_congr_right fun _ => e1)
    (congrArg (preSt E ι fun s => p.1 (Sum.inl s)) e2) rfl

end Amp

end QHam

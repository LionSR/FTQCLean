/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.BornOperators
import FTQCLean.FT.ConstantOverhead.Protocol.Correction

/-!
# The main computation follows the model

The state before every step is a product: the state of the model at the places of the blocks, the
outputs of the factories that are not used yet, and a state of the other qubits (`Inv`).

## Main statements

* `ConstantOverheadProtocol.Inv.step`: a round and a teleportation keep this form.
* `ConstantOverheadProtocol.mainO_mulVec`: the state at the end.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 2–7. The source does not state these lemmas.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule CSSTower
  STower MTower MagicRealize CDist DistillTower QCoh
open scoped ComplexOrder

namespace ConstantOverheadProtocol

section Norms

variable {A B P : Type} [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]

omit [Fintype P] [DecidableEq P] in
theorem Free.prod {g : B → P} {ι : Type*} (s : Finset ι) {r : ι → (P → F2) → ℂ}
    (h : ∀ i ∈ s, Free g (r i)) : Free g fun u => ∏ i ∈ s, r i u := fun u u' hu =>
  prod_congr rfl fun i hi => h i hi u u' hu

/-- The norm of a factor of a product state. -/
theorem sum_norm_drop {g : A → P} (hg : Function.Injective g) {f : (A → F2) → ℂ}
    (hf : vecNormSq f = 1) {r : (P → F2) → ℂ} (hr : Free g r) :
    ∑ u, ‖r u‖ ^ 2 = 2 ^ Fintype.card A * ∑ u, ‖f (u ∘ g) * r u‖ ^ 2 := by
  have h := sum_mul_free hg (fun a => ‖f a‖ ^ 2) (r := fun u => ‖r u‖ ^ 2)
    fun u u' h => by rw [hr u u' h]
  rw [show ∑ a, ‖f a‖ ^ 2 = 1 from (vecNormSq_eq_sum_norm_sq f).symm.trans hf, one_mul] at h
  rw [← h]
  simp only [norm_mul, mul_pow]

end Norms

section Step

theorem vecNormSq_prodBlk {γ Q : Type} [Fintype γ] [DecidableEq γ] [Fintype Q] [DecidableEq Q]
    {χ : γ → (Q → F2) → ℂ} (h : ∀ c, vecNormSq (χ c) = 1) : vecNormSq (prodBlk χ) = 1 := by
  simp only [vecNormSq_eq_sum_norm_sq]; unfold prodBlk
  rw [← Equiv.sum_comp (Equiv.curry γ Q F2).symm]
  simp only [norm_prod, ← prod_pow]
  exact (prod_univ_sum (fun _ => univ) fun c (y : Q → F2) => ‖χ c y‖ ^ 2).symm.trans
    (prod_eq_one fun c _ => (vecNormSq_eq_sum_norm_sq _).symm.trans (h c))

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D a : ℕ} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]

/-- The outputs of the factories that are used in the step `n` or later. -/
noncomputable def restO (pt : β → Fin D) (φ : ∀ x, (FacReg act Q D a x → F2) → ℂ) (n : ℕ)
    (u : OutReg act Q D a → F2) : ℂ :=
  ∏ x with n ≤ useStep pt x, φ x fun q => u ⟨x, q⟩

/-- The qubits that the first `n` steps leave alone or that hold the blocks after them. -/
def Held (pt : β → Fin D) (ctrl : ℕ → Fin a) (n : ℕ) (q : OutReg act Q D a) : Prop :=
  n ≤ useStep pt q.1 ∨ ∃ x : Born (fun b => (pt b).val) n × Q, homeO act ctrl n (x.1.val, x.2) = q

omit [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] [∀ t, DecidablePred (act t)] in
theorem free_factor {A : Type} {g : A → OutReg act Q D a} {x : (Fin D × Fin a) ⊕ β}
    (h : ∀ i, (g i).1 ≠ x) (φ : (FacReg act Q D a x → F2) → ℂ) :
    Free g fun u : OutReg act Q D a → F2 => φ fun q => u ⟨x, q⟩ :=
  free_comp (h := fun q => (⟨x, q⟩ : OutReg act Q D a))
    (fun i _ hi => h i (congrArg Sigma.fst hi)) φ

omit [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] in
theorem homeO_useStep {pt : β → Fin D} {n : ℕ} {b : β} (hb : (pt b).val ≤ n) (ctrl : ℕ → Fin a)
    (q : Q) : useStep pt (homeO (D := D) act ctrl n (b, q)).1 < n + 1 := by
  suffices h : useStep pt (homeO (D := D) act ctrl n (b, q)).1 ≤ max n (pt b).val by omega
  clear hb
  induction n with
  | zero => exact le_max_right _ _
  | succ n ih =>
    rw [homeO]
    split_ifs
    · exact (Nat.le_succ n).trans (le_max_left _ _)
    · exact ih.trans (max_le_max_right _ (Nat.le_succ n))

omit [DecidableEq β] [Fintype Q] [DecidableEq Q] [∀ t, DecidablePred (act t)] in
/-- The factories of the step `n`: the outputs of the new blocks, of the used factory `i₀` and of
the other factories. -/
theorem restO_eq (pt : β → Fin D) (φ : ∀ x, (FacReg act Q D a x → F2) → ℂ) (n : Fin D)
    (i₀ : Fin a) (u : OutReg act Q D a → F2) : restO pt φ n u =
      (∏ b with pt b = n, φ (.inr b) fun q => u ⟨.inr b, q⟩) *
        ((φ (.inl (n, i₀)) fun q => u ⟨.inl (n, i₀), q⟩) *
          ((∏ i with i ≠ i₀, φ (.inl (n, i)) fun q => u ⟨.inl (n, i), q⟩) *
            restO pt φ (n + 1) u)) := by
  classical
  have h1 : (univ.filter fun x : (Fin D × Fin a) ⊕ β => n.val ≤ useStep pt x) =
      (univ.filter fun x => useStep pt x = n.val) ∪
        univ.filter fun x => n.val + 1 ≤ useStep pt x := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  have h2 : ∀ f : (Fin D × Fin a) ⊕ β → ℂ, ∏ x with useStep pt x = n.val, f x =
      (∏ b with pt b = n, f (.inr b)) * ∏ i, f (.inl (n, i)) := fun f => by
    rw [prod_filter, Fintype.prod_sum_type, Fintype.prod_prod_type, mul_comm, prod_filter]
    refine congrArg₂ _ (prod_congr rfl fun b _ => ?_) ((prod_eq_single n (fun t _ ht =>
      prod_eq_one fun i _ => ite_eq_right fun h => ht (Fin.ext h)) (by simp)).trans ?_)
    · simp only [useStep, Sum.elim_inr, Fin.ext_iff]
      by_cases h : (pt b).val = n <;> simp [h]
    · simp
  rw [restO, h1, prod_union (disjoint_filter.2 fun x _ h h' => by omega),
    h2 fun x => φ x fun q => u ⟨x, q⟩, mul_assoc,
    ← mul_prod_erase univ _ (mem_univ i₀), mul_assoc]
  rw [show (univ : Finset (Fin a)).erase i₀ = univ.filter fun i => i ≠ i₀ by ext; simp]
  rfl

variable (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)

omit [DecidableEq β] [Fintype Q] [DecidableEq Q] in
/-- The delivery adds the outputs of the factories of the new blocks. -/
theorem deliver_home {pt : β → Fin D} (hact : ∀ t b, act t b → (pt b).val < t + 1)
    (ctrl : ℕ → Fin a) (n : Fin D) (φ : β → (Q → F2) → ℂ)
    (ψ : (Born (fun b => (pt b).val) n × Q → F2) → ℂ) (u : OutReg act Q D a → F2) :
    deliver φ (fun b => (pt b).val) n ψ
        (fun x => u (homeO act ctrl n (x.1.val, x.2))) =
      (∏ b with pt b = n, φ b fun q => u ⟨.inr b, q⟩) *
        ψ fun x => u (homeO act ctrl n (x.1.val, x.2)) := by
  refine congrArg (· * _) ?_
  rw [prod_filter]
  have h1 := Finset.prod_coe_sort (univ.filter fun b : β => (pt b).val < n.val + 1)
    fun b => if pt b = n then φ b fun q => u ⟨.inr b, q⟩ else 1
  have h2 : ∏ b, (if pt b = n then φ b fun q => u ⟨.inr b, q⟩ else 1) =
      ∏ b with (pt b).val < n.val + 1, if pt b = n then φ b fun q => u ⟨.inr b, q⟩ else 1 :=
    (prod_subset (subset_univ _) fun b _ hb => ite_eq_right fun h => hb (by simp [h])).symm
  rw [h2, ← h1]
  refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun b => by simp) _ _ fun b => ?_
  change _ = if pt b.val = n then _ else _
  simp only [Fin.ext_iff]
  split_ifs with hb
  · exact congrArg _ (funext fun q => congrArg u (homeO_unborn hact ctrl hb.ge q))
  · rfl

/-! ### The errors of the joint computation in one step -/

variable {G : ∀ x, List (RGate (FacReg act Q D a x))} {k : ℕ} {pt : β → Fin D}
  {clk : JointClock G k pt} {Z : Type} [Fintype Z] [DecidableEq Z] {d : Z → RegLoc β Q Cp Cb S D}
  {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)}

omit [Fintype Cp] [Fintype Cb] in
/-- The errors of the blocks: the own ones and those of their first states. -/
theorem jointErr_inl (ctrl : Record β Q Cp Cb act D → ℕ → Fin a) (E : JointStrategy clk d Φ)
    (B : ∀ x, Branch (G x).get k k (inPart Φ x)) (y : JointRecord G k Cp Cb) (b : β)
    (l : CSSLoc Q Cp Cb S D) : jointErr ctrl E B y (.inl (b, l)) = ownErr E y (.inl (b, l)) +
      ∑ q, if l = .inl (q, 0, pt b) then (errO E B y (.inr b) q, 0) else 0 := by
  classical
  unfold jointErr ownErr
  refine congrArg _ ?_
  rw [← sum_filter]
  refine (sum_nbij (fun q => (⟨.inr b, q⟩ : Σ x, FacReg act Q D a x)) (fun q hq => ?_)
    (fun q _ q' _ h => by cases h; rfl) (fun j hj => ?_) fun q _ => rfl).symm
  · exact mem_filter.2 ⟨mem_univ _,
      congrArg (fun l => (.inl (b, l) : RegLoc β Q Cp Cb S D)) (mem_filter.1 hq).2.symm, trivial⟩
  · obtain ⟨x | b', q⟩ := j
    · have := (mem_filter.1 (mem_coe.1 hj)).2.1
      simp only [facPlace, ancPlaceC, ancPlace] at this
      split_ifs at this
    · have := (mem_filter.1 (mem_coe.1 hj)).2.1
      simp only [facPlace, Sum.inl.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨q, mem_coe.2 (mem_filter.2 ⟨mem_univ _, rfl⟩), rfl⟩

omit [Fintype Cp] [Fintype Cb] in
/-- The errors of a teleportation: the own ones and those of the used factory. -/
theorem jointErr_inr (ctrl : Record β Q Cp Cb act D → ℕ → Fin a) (E : JointStrategy clk d Φ)
    (B : ∀ x, Branch (G x).get k k (inPart Φ x)) (y : JointRecord G k Cp Cb) (t : Fin D)
    (w : Fin 2 × ActReg act Q t) :
    jointErr ctrl E B y (ancPlace act ⟨t, w⟩) = ownErr E y (ancPlace act ⟨t, w⟩) +
      (errO E B y (.inl (t, ctrl y.2 t)) w, 0) := by
  classical
  unfold jointErr ownErr
  refine congrArg _ ?_
  rw [sum_eq_single (⟨.inl (t, ctrl y.2 t), w⟩ : Σ x, FacReg act Q D a x)]
  · rfl
  · rintro ⟨⟨t', i⟩ | b, q⟩ hj hne
    · obtain ⟨h1, h2⟩ := (mem_filter.1 hj).2
      have h3 := ancPlace_injective act h1
      cases h3
      obtain rfl : ctrl y.2 t' = i := h2
      exact absurd rfl hne
    · have := (mem_filter.1 hj).2.1
      simp only [facPlace, ancPlace] at this
      split_ifs at this
  · intro h
    exact absurd (mem_filter.2 ⟨mem_univ _, rfl, rfl⟩) h

/-- **The invariant** of the main computation before the step `n`: the state is a product of the
state of the model at the places of the blocks, of the outputs of the factories that are not used
yet, and of a state `s` of the other qubits. -/
structure Inv {C : CSSCode Q} {decP : ∀ T, Decoder (spacetime Pp T)}
    {decB : ∀ T, Decoder (spacetime Pb T)} {V : Type}
    {e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2}
    (R : AdaptiveRun Pp τp Pb τb C decP decB act e V)
    (hact : ∀ t b, act t b → (pt b).val < t + 1) (ctrl : ℕ → Fin a) (r : Record β Q Cp Cb act D)
    (φ : ∀ x, (FacReg act Q D a x → F2) → ℂ) (χ : β → (Q → F2) → ℂ) (n : ℕ)
    (Ψ : (OutReg act Q D a → F2) → ℂ) (c : ℂ) (s : (OutReg act Q D a → F2) → ℂ) : Prop where
  norm : ‖c‖ ^ 2 * R.ancNorm r n = 1
  free : Free (Subtype.val : {q // Held pt ctrl n q} → OutReg act Q D a) s
  sum : ∑ u, ‖restO pt φ n u * s u‖ ^ 2 =
    2 ^ Fintype.card (Born (fun b => (pt b).val) n × Q)
  state : Ψ = fun u => (c * bornRun Pp τp Pb τb C act (fun b => (pt b).val) hact (R.steps r)
    (R.F r) (R.G r) (recP r) (recB r) χ n fun x => u (homeO act ctrl n (x.1.val, x.2))) *
      (restO pt φ n u * s u)

theorem vecNormSq_wordState {x : (Fin D × Fin a) ⊕ β} {Ψ : Finset (FacLoc G k x)}
    (h : ¬ Fails (G x).get k k Ψ) : vecNormSq (wordState (G x).get) = 1 := by
  refine Complex.ofReal_injective ?_
  rw [vecNormSq_eq_dotProduct, Complex.ofReal_one]
  exact star_wordState_dotProduct h

theorem vecNormSq_outS {v w : ∀ x, FacReg act Q D a x → F2 × F2} (x : (Fin D × Fin a) ⊕ β)
    {Ψ : Finset (FacLoc G k x)} (h : ¬ Fails (G x).get k k Ψ) : vecNormSq (outS G v w x) = 1 :=
  (Pauli.vecNormSq_toMatrix_mulVec _ _).trans (vecNormSq_wordState h)

/-- **The state after the round `t`.** -/
theorem roundO_mulVec {C : CSSCode Q} {decP : ∀ T, Decoder (spacetime Pp T)}
    {decB : ∀ T, Decoder (spacetime Pb T)} {V : Type}
    {ctrl : Record β Q Cp Cb act D → ℕ → Fin a} (E : JointStrategy clk d Φ)
    (B : ∀ x, Branch (G x).get k k (inPart Φ x)) (y : JointRecord G k Cp Cb)
    {e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2}
    (he : e y.2 = jointErr ctrl E B y) (R : AdaptiveRun Pp τp Pb τb C decP decB act e V)
    (t : Fin D)
    (h0 : ∀ b, t < pt b → (∀ i, (y.2 t).1.1 (b, i) = 0) ∧ ∀ j, (y.2 t).1.2 (b, j) = 0)
    (ψ : (Born (fun b => (pt b).val) t × Q → F2) → ℂ) (c : ℂ)
    {r : (OutReg act Q D a → F2) → ℂ}
    (hr : Free (fun x : Born (fun b => (pt b).val) (t + 1) × Q =>
      homeO act (ctrl y.2) t (x.1.val, x.2)) r) :
    ∃ c₁ : ℂ, ‖c₁‖ = 1 ∧
      roundO Pp τp Pb τb pt (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 t *ᵥ (fun u =>
        (c * (deliver (fun b => outS G (corO G k y.1) (errO E B y) (.inr b))
          (fun b => (pt b).val) t ψ fun x => u (homeO act (ctrl y.2) t (x.1.val, x.2)))) * r u) =
      fun u => (c * c₁ * extractionRound (blockMat _ Pp.H) (blockSched _ τp) (blockMat _ Pb.H)
        (blockSched _ τb) (fun k => blkPauli Subtype.val 0 (R.F y.2 t k))
        (fun k => blkPauli Subtype.val 0 (R.G y.2 t k)) (onBlk Subtype.val (recP y.2 t))
        (onBlk Subtype.val (recB y.2 t)) (deliver (fun b => wordState (G (.inr b)).get)
          (fun b => (pt b).val) t ψ : (Born (fun b => (pt b).val) (t + 1) × Q → F2) → ℂ)
          fun x => u (homeO act (ctrl y.2) t (x.1.val, x.2))) * r u := by
  obtain ⟨c₁, hc₁, h⟩ := round_eq Pp τp Pb τb (fun b => (pt b).val) t
    (roundFaults_noisyFaults Pp τp Pb τb (ownErr E y) t) (he ▸ R.round y.2 t)
    (fun b => corO G k y.1 (.inr b)) (fun b => errO E B y (.inr b)) fun b l hl => by
      refine ((jointErr_inl ctrl E B y b l).trans (congrArg _ ?_))
      refine sum_congr rfl fun q _ => ?_
      by_cases hb : (pt b).val = t.val
      · obtain rfl : pt b = t := Fin.ext hb
        simp
      · rw [ite_eq_right fun h => hb (by subst h; exact hl), ite_eq_right fun h => hb h.1]
  refine ⟨c₁, hc₁, ?_⟩
  have hinj : Function.Injective fun x : Born (fun b => (pt b).val) (t + 1) × Q =>
      homeO (D := D) act (ctrl y.2) t (x.1.val, x.2) := fun x x' hx => by
    have := homeO_injective _ _ hx
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  rw [roundO, ite_eq_left h0]
  have h1 := liftM_mulVec_mul hinj (matOf (extractionRound (blockMat _ Pp.H) (blockSched _ τp)
    (blockMat _ Pb.H) (blockSched _ τb)
    (fun n => blkPauli Subtype.val 0
      ((noisyFaults Pp τp Pb τb (roundOnly (ownErr E y) t)).val.1 t n))
    (fun n => blkPauli Subtype.val 0
      ((noisyFaults Pp τp Pb τb (roundOnly (ownErr E y) t)).val.2 t n))
    (onBlk Subtype.val (y.2 t).1.1) (onBlk Subtype.val (y.2 t).1.2)) *
      newPauli (fun b => (pt b).val) t fun b q => corO G k y.1 (.inr b) q)
    (c • deliver (fun b => outS G (corO G k y.1) (errO E B y) (.inr b)) (fun b => (pt b).val) t ψ)
    hr
  refine h1.trans (funext fun u => congrArg (· * r u) ?_)
  rw [Matrix.mulVec_smul]
  have h2 := h (onBlk Subtype.val (y.2 t).1.1) (onBlk Subtype.val (y.2 t).1.2)
    (fun b => wordState (G (.inr b)).get) ψ
  refine (congrArg (fun f : (Born (fun b => (pt b).val) (t + 1) × Q → F2) → ℂ =>
    (c • f) (u ∘ fun x => homeO act (ctrl y.2) t (x.1.val, x.2))) h2).trans ?_
  simp only [Pi.smul_apply, smul_eq_mul, recP, recB, t.isLt, dite_true, mul_assoc]
  rfl

omit [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] in
theorem teleP_injective (ctrl : ℕ → Fin a) (t : Fin D) :
    Function.Injective (teleP (Q := Q) act ctrl t) := by
  have hlt : ∀ x : β × Q, (homeO (D := D) act ctrl t x).1 ≠ .inl (t, ctrl t) :=
    fun x hx => (homeO_lt _ hx).false
  rintro ⟨i, b, q⟩ ⟨i', b', q'⟩ h
  fin_cases i <;> fin_cases i'
  · have := homeO_injective ctrl t h
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1, rfl⟩ := this
    obtain rfl := Subtype.ext h1
    rfl
  · exact absurd (congrArg Sigma.fst h) (hlt _)
  · exact absurd (congrArg Sigma.fst h) (hlt _)
  · exact absurd (congrArg Sigma.fst h).symm (hlt _)
  · cases h
    rfl
  · cases h
  · exact absurd (congrArg Sigma.fst h).symm (hlt _)
  · cases h
  · cases h
    rfl

omit [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] in
theorem teleP_ne (ctrl : ℕ → Fin a) (t : Fin D) (x : Fin 3 × ActReg act Q t) {b : β}
    (hb : ¬ act t b) (q : Q) : teleP act ctrl t x ≠ homeO act ctrl t (b, q) := by
  have hlt : ∀ x : β × Q, (homeO (D := D) act ctrl t x).1 ≠ .inl (t, ctrl t) :=
    fun x hx => (homeO_lt _ hx).false
  obtain ⟨i, b', q'⟩ := x
  intro h
  fin_cases i
  · have := homeO_injective ctrl t h
    simp only [Prod.mk.injEq] at this
    exact hb (this.1 ▸ b'.property)
  · exact absurd (congrArg Sigma.fst h).symm (hlt _)
  · exact absurd (congrArg Sigma.fst h).symm (hlt _)

/-- **The state after the teleportation `t`.** -/
theorem teleO_mulVec {C : CSSCode Q} {decP : ∀ T, Decoder (spacetime Pp T)}
    {decB : ∀ T, Decoder (spacetime Pb T)} {V : Type}
    (hact : ∀ t b, act t b → (pt b).val < t + 1)
    {ctrl : Record β Q Cp Cb act D → ℕ → Fin a} (E : JointStrategy clk d Φ)
    (B : ∀ x, Branch (G x).get k k (inPart Φ x)) (y : JointRecord G k Cp Cb)
    {e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2}
    (he : e y.2 = jointErr ctrl E B y) (R : AdaptiveRun Pp τp Pb τb C decP decB act e V)
    (t : Fin D) {z : ℂ} (hz : wordState (G (.inl (t, ctrl y.2 t))).get =
      z • vecState ((R.steps y.2 t).U * (blockCSS {b // act t b} C).toStabCode.projector))
    (X : (Born (fun b => (pt b).val) (t + 1) × Q → F2) → ℂ)
    {r : (OutReg act Q D a → F2) → ℂ} (hr : Free (teleP act (ctrl y.2) t) r) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ teleO (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 t *ᵥ (fun u =>
        X (fun x => u (homeO act (ctrl y.2) t (x.1.val, x.2))) *
          ((outS G (corO G k y.1) (errO E B y) (.inl (t, ctrl y.2 t))
            fun q => u ⟨.inl (t, ctrl y.2 t), q⟩) * r u)) =
      fun u => (w * z * onPart (bornSplit Q (fun b => (pt b).val) (t + 1) (act t) (hact t))
          ((R.steps y.2 t).apply (blockCSS {b // act t b} C).toStabCode) X
          fun x => u (homeO act (ctrl y.2) (t + 1) (x.1.val, x.2))) *
        ((if (fun i => u (teleP act (ctrl y.2) t (0, i))) = (y.2 t).2.2 ∧
            (fun i => u (teleP act (ctrl y.2) t (1, i))) = (y.2 t).2.1 then 1 else 0) * r u) := by
  have hj := jointErr_inr ctrl E B y t
  have hF := R.follows y.2
  obtain ⟨w, hw, h⟩ := tele_eq_step (blockCSS {b // act t b} C).toStabCode (R.steps y.2 t) z
    (R.supp y.2 t) (errO E B y (.inl (t, ctrl y.2 t))) (corO G k y.1 (.inl (t, ctrl y.2 t)))
    (fun q => (ownErr E y (.inr (.inr (q.1, t, q.2)))).1)
    (fun q => (ownErr E y (.inr (.inl (q.1, t, q.2)))).1)
    (sympExt (funext fun x => (hF.outx t t.isLt x).trans (by
        rw [he]; exact congrArg (fun P : Pauli2 => P.1.1) (hj (1, x))))
      (funext fun x => (hF.outz t t.isLt x).trans (by
        rw [he]; exact congrArg (fun P : Pauli2 => P.1.2) (hj (1, x)))))
    (sympExt (funext fun x => (hF.recx t t.isLt x).trans (by
        rw [he]; exact congrArg (fun P : Pauli2 => P.1.1) (hj (0, x))))
      (funext fun x => (hF.recz t t.isLt x).trans (by
        rw [he]; exact congrArg (fun P : Pauli2 => P.1.2) (hj (0, x)))))
    (telePre (ctrl y.2) (ownErr E y) (corO G k y.1) t) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  refine ⟨w, hw, ?_⟩
  refine (liftM_tele (bornSplit Q (fun b => (pt b).val) (t + 1) (act t) (hact t))
    (f := fun x => homeO act (ctrl y.2) t (x.1.val, x.2))
    (f' := fun x => homeO act (ctrl y.2) (t + 1) (x.1.val, x.2))
    (h := fun q : Fin 2 × ActReg act Q t => (⟨.inl (t, ctrl y.2 t), q⟩ : OutReg act Q D a))
    (teleP act (ctrl y.2) t) (teleP_injective _ t) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x j => teleP_ne _ t x j.1.property j.2) (fun i => dite_eq_left ⟨t.isLt, i.1.property⟩)
    (fun j => dite_eq_right fun h => j.1.property h.2)
    (teleK (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 t) (y.2 t).2.2 (y.2 t).2.1 X
    (outS G (corO G k y.1) (errO E B y) (.inl (t, ctrl y.2 t))) hr).trans (funext fun u => ?_)
  · refine congrArg₂ _ ?_ rfl
    have h5 : (fun ψ => teleK (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 t *ᵥ
        tensor (dataAncEquiv _) ψ (outS G (corO G k y.1) (errO E B y) (.inl (t, ctrl y.2 t)))) =
        fun ψ => (w * z) • (R.steps y.2 t).apply (blockCSS {b // act t b} C).toStabCode ψ := by
      funext ψ
      rw [← h ψ, outS, hz, teleK, (R.bell y.2 t).1, (R.bell y.2 t).2]
      rfl
    rw [h5]
    rfl

/-- **One step of the main computation keeps the invariant.** -/
theorem Inv.step {C : CSSCode Q} {decP : ∀ T, Decoder (spacetime Pp T)}
    {decB : ∀ T, Decoder (spacetime Pb T)} {V : Type}
    (hact : ∀ t b, act t b → (pt b).val < t + 1)
    {ctrl : Record β Q Cp Cb act D → ℕ → Fin a} (E : JointStrategy clk d Φ)
    (B : ∀ x, Branch (G x).get k k (inPart Φ x))
    (hΦ : ∀ x, ¬ Fails (G x).get k k (inPart Φ x)) (y : JointRecord G k Cp Cb)
    {e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2}
    (he : e y.2 = jointErr ctrl E B y) (R : AdaptiveRun Pp τp Pb τb C decP decB act e V)
    (t : Fin D) {z : ℂ} (hz : wordState (G (.inl (t, ctrl y.2 t))).get =
      z • vecState ((R.steps y.2 t).U * (blockCSS {b // act t b} C).toStabCode.projector))
    (h0 : ∀ b, t < pt b → (∀ i, (y.2 t).1.1 (b, i) = 0) ∧ ∀ j, (y.2 t).1.2 (b, j) = 0)
    {Ψ : (OutReg act Q D a → F2) → ℂ} {c : ℂ} {s : (OutReg act Q D a → F2) → ℂ}
    (h : Inv Pp τp Pb τb R hact (ctrl y.2) y.2 (outS G (corO G k y.1) (errO E B y))
      (fun b => wordState (G (.inr b)).get) t Ψ c s) :
    ∃ c' s', Inv Pp τp Pb τb R hact (ctrl y.2) y.2 (outS G (corO G k y.1) (errO E B y))
      (fun b => wordState (G (.inr b)).get) (t + 1)
      (teleO (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 t *ᵥ
        (roundO Pp τp Pb τb pt (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 t *ᵥ Ψ)) c' s' := by
  have e1 (c b N F O R s : ℂ) : c * b * (N * (F * (O * R)) * s) =
    c * (N * b) * (F * (O * (R * s))) := by ring
  have e2 (N F O R s : ℂ) : N * (F * (O * (R * s))) = N * (F * (O * R)) * s := by ring
  have e3 (c c₁ w z b f O R s : ℂ) : c * c₁ * (w * z * b * (f * (O * (R * s)))) =
    c * c₁ * (w * z) * b * (R * (f * (O * s))) := by ring
  set φ := outS G (corO G k y.1) (errO E B y)
  set i₀ := ctrl y.2 t
  have hφ : ∀ x, vecNormSq (φ x) = 1 := fun x => vecNormSq_outS x (hΦ x)
  let o : (OutReg act Q D a → F2) → ℂ := fun u =>
    ∏ i with i ≠ i₀, φ (.inl (t, i)) fun q => u ⟨.inl (t, i), q⟩
  let T : (OutReg act Q D a → F2) → ℂ := fun u => o u * (restO pt φ (t + 1) u * s u)
  -- the qubits that the state of the others does not depend on
  have hfree : ∀ {A : Type} {g : A → OutReg act Q D a}, (∀ x, Held pt (ctrl y.2) t (g x)) →
      (∀ x i, i ≠ i₀ → (g x).1 ≠ .inl (t, i)) → (∀ x, useStep pt (g x).1 < t.val + 1) →
      Free g T := fun h1 h2 h3 =>
    (Free.prod _ fun i hi => free_factor (fun x => h2 x i (mem_filter.1 hi).2) _).mul
      ((Free.prod _ fun x hx => free_factor (fun j hj => by
        have := (mem_filter.1 hx).2
        have := h3 j
        rw [hj] at this
        omega) _).mul (h.free.mono fun x => ⟨⟨_, h1 x⟩, rfl⟩))
  have hhome : ∀ (b : β) (q : Q), (pt b).val < t.val + 1 →
      Held pt (ctrl y.2) t (homeO act (ctrl y.2) t (b, q)) ∧
      (∀ i, (homeO (D := D) act (ctrl y.2) t (b, q)).1 ≠ .inl (t, i)) ∧
        useStep pt (homeO (D := D) act (ctrl y.2) t (b, q)).1 < t.val + 1 := by
    intro b q hb
    refine ⟨?_, fun i hi => (homeO_lt _ hi).false, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | hb
      · exact .inr ⟨(⟨b, hb⟩, q), rfl⟩
      · exact .inl (by rw [homeO_unborn hact _ hb.ge]; exact hb.ge)
    · exact homeO_useStep (Nat.lt_succ_iff.1 hb) _ q
  have hr1 : Free (fun x : Born (fun b => (pt b).val) (t + 1) × Q =>
      homeO act (ctrl y.2) t (x.1.val, x.2)) fun u =>
        φ (.inl (t, i₀)) (fun q => u ⟨.inl (t, i₀), q⟩) * T u :=
    (free_factor (g := fun x : Born (fun b => (pt b).val) (t + 1) × Q =>
      homeO act (ctrl y.2) t (x.1.val, x.2))
      (fun x => (hhome x.1.val x.2 x.1.property).2.1 i₀) _).mul
      (hfree (g := fun x : Born (fun b => (pt b).val) (t + 1) × Q =>
        homeO act (ctrl y.2) t (x.1.val, x.2)) (fun x => (hhome x.1.val x.2 x.1.property).1)
        (fun x i _ => (hhome x.1.val x.2 x.1.property).2.1 i)
        fun x => (hhome x.1.val x.2 x.1.property).2.2)
  have hr2 : Free (teleP act (ctrl y.2) t) T := by
    refine hfree ?_ ?_ ?_ <;> rintro ⟨i, b, q⟩ <;> fin_cases i
    · exact (hhome b q (hact t b b.property)).1
    · exact .inl le_rfl
    · exact .inl le_rfl
    · exact fun i _ => (hhome b q (hact t b b.property)).2.1 i
    · exact fun i hi h => hi (by cases h; rfl)
    · exact fun i hi h => hi (by cases h; rfl)
    · exact (hhome b q (hact t b b.property)).2.2
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_self _
  -- the state
  have hΨ : Ψ = fun u => (c * deliver (fun b => φ (.inr b)) (fun b => (pt b).val) t
      (bornRun Pp τp Pb τb C act (fun b => (pt b).val) hact (R.steps y.2) (R.F y.2) (R.G y.2)
        (recP y.2) (recB y.2) (fun b => wordState (G (.inr b)).get) t)
      fun x => u (homeO act (ctrl y.2) t (x.1.val, x.2))) *
        (φ (.inl (t, i₀)) (fun q => u ⟨.inl (t, i₀), q⟩) * T u) := by
    rw [h.state]
    funext u
    have h1 := deliver_home hact (ctrl y.2) t (fun b => φ (.inr b))
      (bornRun Pp τp Pb τb C act (fun b => (pt b).val) hact (R.steps y.2) (R.F y.2) (R.G y.2)
        (recP y.2) (recB y.2) (fun b => wordState (G (.inr b)).get) t) u
    refine Eq.trans ?_ (congrArg (fun x : ℂ => (c * x) * _) h1.symm)
    simp only [T, o]
    rw [restO_eq pt φ t i₀]
    exact e1 _ _ _ _ _ _ _
  obtain ⟨c₁, hc₁, h1⟩ := roundO_mulVec Pp τp Pb τb E B y he R t h0
    (bornRun Pp τp Pb τb C act (fun b => (pt b).val) hact (R.steps y.2) (R.F y.2) (R.G y.2)
        (recP y.2) (recB y.2) (fun b => wordState (G (.inr b)).get) t) c hr1
  obtain ⟨w, hw, h2⟩ := teleO_mulVec Pp τp Pb τb hact E B y he R t hz (extractionRound
    (blockMat _ Pp.H) (blockSched _ τp) (blockMat _ Pb.H) (blockSched _ τb)
    (fun k => blkPauli Subtype.val 0 (R.F y.2 t k)) (fun k => blkPauli Subtype.val 0 (R.G y.2 t k))
    (onBlk Subtype.val (recP y.2 t)) (onBlk Subtype.val (recB y.2 t))
    (deliver (fun b => wordState (G (.inr b)).get) (fun b => (pt b).val) t
      (bornRun Pp τp Pb τb C act (fun b => (pt b).val) hact (R.steps y.2) (R.F y.2) (R.G y.2)
        (recP y.2) (recB y.2) (fun b => wordState (G (.inr b)).get) t))) hr2
  let v : Fin 2 × ActReg act Q t → OutReg act Q D a := fun x =>
    teleP act (ctrl y.2) t (x.1.castSucc, x.2)
  let f : (Fin 2 × ActReg act Q t → F2) → ℂ := fun x =>
    if (fun i => x (0, i)) = (y.2 t).2.2 ∧ (fun i => x (1, i)) = (y.2 t).2.1 then 1 else 0
  refine ⟨c * c₁ * (w * z), fun u => f (u ∘ v) * (o u * s u), ?_, ?_, ?_, ?_⟩
  · -- the norm of the factor
    have hn : ‖z‖ ^ 2 * vecNormSq (vecState ((R.steps y.2 t).U *
        (blockCSS {b // act t b} C).toStabCode.projector)) = 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← vecNormSq_smul, ← hz]
      exact vecNormSq_wordState (hΦ (.inl (t, i₀)))
    have h3 := h.norm
    rw [AdaptiveRun.ancNorm] at h3 ⊢
    rw [prod_range_succ, norm_mul, norm_mul, norm_mul, hc₁, hw, mul_one, one_mul, mul_pow]
    linear_combination ‖z‖ ^ 2 * vecNormSq (vecState ((R.steps y.2 t).U *
        (blockCSS {b // act t b} C).toStabCode.projector)) * h3 + hn
  · -- the qubits that are held after the step
    have hq : ∀ q : {q // Held pt (ctrl y.2) (t + 1) q}, Held pt (ctrl y.2) t q.val ∧
        (∀ i, i ≠ i₀ → q.val.1 ≠ .inl (t, i)) ∧ ∀ x, q.val ≠ v x := by
      rintro ⟨q, hq | ⟨⟨⟨b, hb⟩, q'⟩, rfl⟩⟩
      · refine ⟨.inl (Nat.le_of_succ_le hq), fun i _ hi => ?_, fun x hx => ?_⟩
        · rw [show q.1 = _ from hi] at hq
          exact absurd hq (Nat.not_succ_le_self _)
        · rw [show q = _ from hx] at hq
          obtain ⟨i, b, q'⟩ := x
          fin_cases i
          · exact absurd (hhome b q' (hact t b b.property)).2.2 (not_lt.2 hq)
          · exact absurd hq (Nat.not_succ_le_self _)
      · by_cases hb' : act t b
        · have he : homeO (D := D) act (ctrl y.2) (t + 1) (b, q') =
              ⟨.inl (t, i₀), ((1, ⟨b, hb'⟩, q') : Fin 2 × ActReg act Q t)⟩ :=
            dite_eq_left ⟨t.isLt, hb'⟩
          simp only [he]
          refine ⟨.inl le_rfl, fun i hi h => hi (by cases h; rfl), ?_⟩
          rintro ⟨i, b', q''⟩ hx
          fin_cases i
          · exact (hhome b' q'' (hact t b' b'.property)).2.1 i₀ (congrArg Sigma.fst hx).symm
          · cases hx
        · have he : homeO (D := D) act (ctrl y.2) (t + 1) (b, q') =
              homeO act (ctrl y.2) t (b, q') := dite_eq_right fun h => hb' h.2
          simp only [he]
          exact ⟨(hhome b q' hb).1, fun i _ => (hhome b q' hb).2.1 i,
            fun x hx => teleP_ne _ t _ hb' q' hx.symm⟩
    exact (free_comp (fun q x => (hq q).2.2 x) f).mul
      ((Free.prod _ fun i hi => free_factor (fun q => (hq q).2.1 i (mem_filter.1 hi).2) _).mul
        (h.free.mono fun q => ⟨⟨_, (hq q).1⟩, rfl⟩))
  · -- the norm of the rest
    have hv : Function.Injective v := fun x x' hx => by
      have := teleP_injective _ t hx
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Fin.castSucc_injective _ this.1) this.2
    have hf : vecNormSq f = 1 := by
      have h3 : ∀ x : Fin 2 × ActReg act Q t → F2, ((fun i => x (0, i)) = (y.2 t).2.2 ∧
          (fun i => x (1, i)) = (y.2 t).2.1) ↔
          x = fun p => if p.1 = 0 then (y.2 t).2.2 p.2 else (y.2 t).2.1 p.2 := fun x => by
        refine ⟨fun h => funext fun ⟨i, p⟩ => ?_, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
        fin_cases i
        · exact congrFun h.1 p
        · exact congrFun h.2 p
      simp [vecNormSq_eq_sum_norm_sq, f, h3, apply_ite]
    have n1 := sum_norm_drop hv hf (hr2.mono fun x => ⟨_, rfl⟩)
    have n2 := sum_norm_drop (g := fun q : FacReg act Q D a (.inl (t, i₀)) =>
      (⟨.inl (t, i₀), q⟩ : OutReg act Q D a)) sigma_mk_injective (hφ (.inl (t, i₀)))
      (hr2.mono fun x : Fin 2 × ActReg act Q t => ⟨(x.1.succ, x.2), by
        obtain ⟨i, x⟩ := x
        fin_cases i <;> rfl⟩)
    have n3 := sum_norm_drop (g := fun x : {b // pt b = t} × Q =>
      (⟨.inr x.1.val, x.2⟩ : OutReg act Q D a)) (fun x x' hx => by
        obtain ⟨⟨b, hb⟩, q⟩ := x
        obtain ⟨⟨b', hb'⟩, q'⟩ := x'
        cases hx
        rfl) (vecNormSq_prodBlk fun b : {b // pt b = t} => hφ (.inr b.val))
      (hr1.mono fun x => ⟨(⟨x.1.val, Nat.lt_succ_of_le (congrArg Fin.val x.1.property).le⟩, x.2),
        homeO_unborn hact _ (congrArg Fin.val x.1.property).ge _⟩)
    have n4 : ∀ u, prodBlk (fun b : {b // pt b = t} => φ (.inr b.val))
        (u ∘ fun x : {b // pt b = t} × Q => (⟨.inr x.1.val, x.2⟩ : OutReg act Q D a)) *
          (φ (.inl (t, i₀)) (fun q => u ⟨.inl (t, i₀), q⟩) * T u) = restO pt φ t u * s u := by
      intro u
      have h3 := prod_subtype (univ.filter fun b => pt b = t) (p := fun b => pt b = t)
        (F := inferInstance) (by simp) fun b => φ (.inr b) fun q => u ⟨.inr b, q⟩
      rw [restO_eq pt φ t i₀, h3]
      exact e2 _ _ _ _ _
    simp only [n4, h.sum] at n3
    have n5 : Fintype.card (Born (fun b => (pt b).val) (t + 1) × Q) =
        Fintype.card ({b // pt b = t} × Q) +
          Fintype.card (Born (fun b => (pt b).val) t × Q) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ← add_mul,
        Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
        ← card_union_of_disjoint (disjoint_filter.2 fun b _ h h' => by simp [h] at h')]
      refine congrArg (#· * _) (Finset.ext fun b => ?_)
      simp only [mem_filter, mem_univ, true_and, mem_union, Fin.ext_iff]
      omega
    have n6 := mul_left_cancel₀ (by positivity) (n1.symm.trans n2)
    rw [n5, pow_add, ← n3]
    refine Eq.trans (sum_congr rfl fun u _ => ?_) n6
    refine congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
    simp only [T]
    ring
  · rw [hΨ]
    refine (congrArg _ h1).trans ?_
    refine Eq.trans ?_ ((mulVec_smul _ (c * c₁) _).trans ((congrArg _ h2).trans ?_))
    · refine congrArg _ (funext fun u => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · funext u
      exact e3 _ _ _ _ _ _ _ _ _

end Step

section Main

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D a : ℕ} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
  (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)
  {G : ∀ x, List (RGate (FacReg act Q D a x))} {k : ℕ} {pt : β → Fin D}
  {clk : JointClock G k pt} {Z : Type} [Fintype Z] [DecidableEq Z] {d : Z → RegLoc β Q Cp Cb S D}
  {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)} {V : Type}
variable {C : CSSCode Q} {decP : ∀ T, Decoder (spacetime Pp T)}
  {decB : ∀ T, Decoder (spacetime Pb T)}

/-- **The main computation on the outputs of the factories is that of the model** (`bornRun`), at
the places of the blocks, times a state `r` of the other qubits and a factor `c` that normalizes the
ancillas. -/
theorem mainO_mulVec (hact : ∀ t b, act t b → (pt b).val < t + 1)
    {ctrl : Record β Q Cp Cb act D → ℕ → Fin a} (E : JointStrategy clk d Φ)
    (B : ∀ x, Branch (G x).get k k (inPart Φ x))
    (hΦ : ∀ x, ¬ Fails (G x).get k k (inPart Φ x)) (y : JointRecord G k Cp Cb)
    {U : ∀ x : Fin D × Fin a, Matrix (ActReg act Q x.1 → F2) (ActReg act Q x.1 → F2) ℂ}
    (hG : ∀ x, ∃ z : ℂ, wordState (G (.inl x)).get = z • vecState (U x *
      (blockCSS {b // act x.1 b} C).toStabCode.projector))
    {e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2}
    (he : e y.2 = jointErr ctrl E B y)
    (R : AdaptiveRun Pp τp Pb τb C decP decB act e V)
    (hU : ∀ t : Fin D, (R.steps y.2 t).U = U (t, ctrl y.2 t))
    (h0 : ∀ t b, t < pt b → (∀ i, (y.2 t).1.1 (b, i) = 0) ∧ ∀ j, (y.2 t).1.2 (b, j) = 0) :
    ∃ (c : ℂ) (r : (OutReg act Q D a → F2) → ℂ), ‖c‖ ^ 2 * R.ancNorm y.2 D = 1 ∧
      ∑ u, ‖r u‖ ^ 2 = 2 ^ Fintype.card (β × Q) ∧
      Free (homeO (Q := Q) act (ctrl y.2) D) r ∧
      mainO Pp τp Pb τb pt (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 D *ᵥ
        outAll G (corO G k y.1) (errO E B y) = fun u => (c * bornRun Pp τp Pb τb C act
          (fun b => (pt b).val) hact (R.steps y.2) (R.F y.2) (R.G y.2) (recP y.2) (recB y.2)
          (fun b => wordState (G (.inr b)).get) D
            fun x => u (homeO act (ctrl y.2) D (x.1.val, x.2))) * r u := by
  have key : ∀ n ≤ D, ∃ c s, Inv Pp τp Pb τb R hact (ctrl y.2) y.2
      (outS G (corO G k y.1) (errO E B y)) (fun b => wordState (G (.inr b)).get) n
      (mainO Pp τp Pb τb pt (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 n *ᵥ
        outAll G (corO G k y.1) (errO E B y)) c s := by
    intro n hn
    induction n with
    | zero =>
      have h1 : ∀ u, restO pt (outS G (corO G k y.1) (errO E B y)) 0 u =
          outAll G (corO G k y.1) (errO E B y) u := fun u => by simp [restO, outAll]
      refine ⟨1, fun _ => 1, by simp [AdaptiveRun.ancNorm], fun _ _ _ => rfl, ?_, ?_⟩
      · have h2 : ∑ u, ‖outAll G (corO G k y.1) (errO E B y) u‖ ^ 2 = 1 := by
          unfold outAll
          rw [← Equiv.sum_comp (Equiv.piCurry fun _ _ => F2).symm]
          simp only [norm_prod, ← prod_pow]
          exact (prod_univ_sum (fun _ => univ) fun x (v : FacReg act Q D a x → F2) =>
            ‖outS G (corO G k y.1) (errO E B y) x v‖ ^ 2).symm.trans
              (prod_eq_one fun x _ =>
                (vecNormSq_eq_sum_norm_sq _).symm.trans (vecNormSq_outS x (hΦ x)))
        have : IsEmpty (Born (fun b => (pt b).val) 0 × Q) :=
          ⟨fun x => Nat.not_lt_zero _ x.1.property⟩
        simp [h1, h2]
      · funext u
        simp [mainO, bornRun, h1]
    | succ n ih =>
      obtain ⟨c, s, h⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨z, hz⟩ := hG (⟨n, hn⟩, ctrl y.2 n)
      rw [← hU ⟨n, hn⟩] at hz
      obtain ⟨c', s', h'⟩ := h.step (t := ⟨n, hn⟩) Pp τp Pb τb hact E B hΦ y he R hz (h0 ⟨n, hn⟩)
      refine ⟨c', s', ?_⟩
      have h1 : mainO Pp τp Pb τb pt (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 (n + 1) = _ :=
        dite_eq_left hn
      rw [h1, ← mulVec_mulVec, ← mulVec_mulVec]
      exact h'
  obtain ⟨c, s, h⟩ := key D le_rfl
  have h1 : ∀ u, restO pt (outS G (corO G k y.1) (errO E B y)) D u = 1 := fun u => by
    refine prod_eq_one fun x hx => ?_
    have := (mem_filter.1 hx).2
    rcases x with x | b
    · exact absurd x.1.isLt (not_lt.2 this)
    · exact absurd (pt b).isLt (not_lt.2 this)
  have h2 := h.sum
  have h3 := h.state
  simp only [h1, one_mul] at h2 h3
  refine ⟨c, s, h.norm, h2.trans ?_, h.free.mono fun x => ⟨⟨_, .inr ⟨(⟨x.1, (pt x.1).isLt⟩, x.2),
    rfl⟩⟩, rfl⟩, h3⟩
  refine congrArg _ (Fintype.card_congr ((Equiv.subtypeUnivEquiv fun b => (pt b).isLt).prodCongr
    (Equiv.refl Q)))

end Main

end ConstantOverheadProtocol

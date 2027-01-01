/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program.CompSlices

/-!
# The Born weights of one time step

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (time steps,
qubits prepared before they are used, measurements at any time, gates chosen by the outcomes of
earlier steps) and Section 15.8.3.

The ideal outcome law of a circuit with classical feed-forward is computed time step by time step:
the weight of a branch up to the end of a step is the weight of its part before the step times the
weight of the outcomes of the measurements of the step. This file collects the facts about the
Kraus operators of lists of locations that this needs.

## Main statements

* `FProg.sum_mul_norm_sq_mulVec_slice`: the weighted squared norms, after an operator supported on
  `X`, of a vector whose slices along `X` are multiples of one vector are those of the block.
* `FProg.blockZt_liftM`: the block of an operator moved along an injective map of qubits.
* `FProg.skprod_eq_mul_filter`: a list of locations in two parts, the first applied first, when
  every location of the second part listed before one of the first acts on other qubits.
* `FProg.sum_norm_sq_skprod_step`: **the locations of one time step**, on distinct qubits, keep
  the squared norm of a vector up to the projections of their measurements on their outcomes.
* `FProg.ph_eq_of_causal`: the phase flag of a location does not see the records it does not read.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

namespace FProg

open CSSTower HTower STower ATower MTower DistillTower DistillCircuit Kit

/-! ### Weighted squared norms along a set of qubits -/

section Weights

variable {V : Type} [DecidableEq V] [Fintype V] (X : Finset V)

/-- **The squared norms after an operator supported on `X`** of a vector whose slices along `X`
are multiples `c z • α` of one vector, weighted by a function of the configuration on `X`: those of
the block of the operator applied to `α`, times `∑ ‖c z‖ ^ 2`. -/
theorem sum_mul_norm_sq_mulVec_slice {N : Matrix (V → F2) (V → F2) ℂ}
    (hN : N.IsSupportedOn (X := fun _ : V => F2) X) {w : (V → F2) → ℂ}
    {α : ({v // v ∈ X} → F2) → ℂ} {c : ({v // v ∉ X} → F2) → ℂ}
    (hc : ∀ z, slice (splitX X) z w = c z • α) (W : ({v // v ∈ X} → F2) → ℝ) :
    ∑ f, W (splitX X f).1 * ‖(N *ᵥ w) f‖ ^ 2 =
      (∑ z, ‖c z‖ ^ 2) * ∑ x, W x * ‖(blockX X N *ᵥ α) x‖ ^ 2 := by
  have h : ∀ x z, (N *ᵥ w) ((splitX X).symm (x, z)) = c z * (blockX X N *ᵥ α) x := by
    intro x z
    have e := congrFun (slice_mulVec_of_isSupportedOn X hN w z) x
    change (N *ᵥ w) ((splitX X).symm (x, z)) = _ at e
    rw [e, hc z, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [← (splitX X).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Equiv.apply_symm_apply, h, norm_mul, mul_pow]
  ring

/-- **The weighted squared norms after an operator supported on `X`, on `|T⟩` on the qubits
`ι r` and `|0⟩` on the others**: up to one constant, those of the block of the operator applied to
`|T⟩` on the qubits of `X` among the `ι r` and `|0⟩` on the other qubits of `X`. -/
theorem exists_sum_mul_norm_sq_mulVec_phiT {Rm : Type} [Fintype Rm] {ι : Rm → V}
    (hι : Function.Injective ι) : ∃ C : ℝ, ∀ N : Matrix (V → F2) (V → F2) ℂ,
      N.IsSupportedOn (X := fun _ : V => F2) X → ∀ W : ({v // v ∈ X} → F2) → ℝ,
        ∑ f, W (splitX X f).1 * ‖(N *ᵥ phiT ι) f‖ ^ 2 =
          C * ∑ x, W x * ‖blockZt X (univ.image ι) N x‖ ^ 2 := by
  obtain ⟨hT, h0, -⟩ := phiT_props hι
  have hw := mem_sliceSub_zt X (univ.image ι) (w := phiT ι)
    (fun v _ hv => h0 v fun r e => hv (e ▸ mem_image_of_mem ι (mem_univ r)))
    (fun v _ hv => by
      obtain ⟨r, -, rfl⟩ := mem_image.1 hv
      exact hT r)
  have hc : ∀ z, ∃ a : ℂ, a • zt X (univ.image ι) = slice (splitX X) z (phiT ι) := fun z =>
    Submodule.mem_span_singleton.1 ((mem_sliceSub _).1 hw z)
  choose c hc using hc
  exact ⟨∑ z, ‖c z‖ ^ 2, fun N hN W =>
    sum_mul_norm_sq_mulVec_slice X hN (fun z => (hc z).symm) W⟩

end Weights

/-! ### Blocks along an injective map of qubits -/

section Lift

variable {Q₀ V : Type} [DecidableEq Q₀] [DecidableEq V] {g : Q₀ → V}
  (hg : Function.Injective g) (X : Finset Q₀)

/-- The qubits of `X` and their images under an injective map. -/
noncomputable def mapSubEquiv : {q // q ∈ X} ≃ {u // u ∈ X.map ⟨g, hg⟩} :=
  Equiv.ofBijective (fun q => ⟨g q, mem_map_of_mem _ q.property⟩)
    ⟨fun a b h => Subtype.ext (hg (congrArg Subtype.val h)), fun u => by
      obtain ⟨q, hq, e⟩ := mem_map.1 u.property
      exact ⟨⟨q, hq⟩, Subtype.ext e⟩⟩

/-- A configuration of the images of `X`, `0` elsewhere, read along the map. -/
theorem splitX_symm_map_comp (y : {u // u ∈ X.map ⟨g, hg⟩} → F2) :
    (splitX (X.map ⟨g, hg⟩)).symm (y, 0) ∘ g = (splitX X).symm (y ∘ mapSubEquiv hg X, 0) := by
  funext q
  by_cases hq : q ∈ X
  · rw [Function.comp_apply, splitX_symm_of_mem _ _ _
      (show g q ∈ X.map ⟨g, hg⟩ from mem_map_of_mem _ hq), splitX_symm_of_mem X _ _ hq]
    rfl
  · have hq' : g q ∉ X.map ⟨g, hg⟩ := fun h => by
      obtain ⟨q', hq', e⟩ := mem_map.1 h
      exact hq (hg e ▸ hq')
    rw [Function.comp_apply, splitX_symm_of_not_mem _ _ _ hq', splitX_symm_of_not_mem X _ _ hq]
    rfl

variable [Fintype Q₀] [Fintype V]

/-- **The block of an operator moved along an injective map of qubits**, applied to `|T⟩` and
`|0⟩`, is the block of the operator. -/
theorem blockZt_liftM (T : Finset V) (K : Matrix (Q₀ → F2) (Q₀ → F2) ℂ)
    (y : {u // u ∈ X.map ⟨g, hg⟩} → F2) :
    blockZt (X.map ⟨g, hg⟩) T (DistillTower.liftM g K) y =
      blockZt X (univ.filter fun q => g q ∈ T) K (y ∘ mapSubEquiv hg X) := by
  simp only [blockZt, mulVec, dotProduct]
  refine Fintype.sum_equiv (Equiv.arrowCongr (mapSubEquiv hg X).symm (Equiv.refl F2)) _ _
    fun y' => ?_
  have hoff : ∀ y'' : {u // u ∈ X.map ⟨g, hg⟩} → F2, ∀ v, (∀ u, g u ≠ v) →
      (splitX (X.map ⟨g, hg⟩)).symm (y'', 0) v = 0 := fun y'' v hv => by
    have h : v ∉ X.map ⟨g, hg⟩ := fun h => by
      obtain ⟨q, -, e⟩ := mem_map.1 h
      exact hv q e
    rw [splitX_symm_of_not_mem _ _ _ h]
    rfl
  have hA : F2.EqOffRange g ((splitX (X.map ⟨g, hg⟩)).symm (y, 0))
      ((splitX (X.map ⟨g, hg⟩)).symm (y', 0)) := fun v hv => (hoff y v hv).trans (hoff y' v hv).symm
  have hb : blockX (X.map ⟨g, hg⟩) (DistillTower.liftM g K) y y' =
      blockX X K (y ∘ mapSubEquiv hg X) (y' ∘ mapSubEquiv hg X) := by
    simp only [blockX, DistillTower.liftM, Matrix.of_apply, hA, ↓reduceIte]
    rw [splitX_symm_map_comp, splitX_symm_map_comp]
  have hz : zt (X.map ⟨g, hg⟩) T y' = zt X (univ.filter fun q => g q ∈ T) (y' ∘ mapSubEquiv hg X) :=
    (Fintype.prod_equiv (mapSubEquiv hg X) _ _ fun q => by
      simp only [mem_filter, mem_univ, true_and]
      rfl).symm
  rw [hb, hz]
  rfl

end Lift

/-! ### Lists of locations in two parts -/

section Reorder

variable {L Q : Type} [Fintype Q] [DecidableEq Q] (β had ph dg : L → Bool) (m : L → Bool)

omit [Fintype Q] in
/-- Locations on disjoint lists of qubits have disjoint supports. -/
theorem disjoint_opSupp {a b : Op Q} (h : a.supp.Disjoint b.supp) :
    Disjoint (QCoh.opSupp a) (QCoh.opSupp b) :=
  Disjoint.mono (opSupp_subset fun _ hq => List.mem_toFinset.2 hq)
    (opSupp_subset fun _ hq => List.mem_toFinset.2 hq) (List.disjoint_toFinset_iff_disjoint.2 h)

/-- **A location commutes with the locations on other qubits.** -/
theorem commute_skraus_skprod (x : L × Op Q) : ∀ P : List (L × Op Q),
    (∀ y ∈ P, x.2.supp.Disjoint y.2.supp) →
      Commute (skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 ((0 : L → Fault) x.1) (m x.1))
        (skprod β had ph dg 0 P m)
  | [], _ => Commute.one_right _
  | y :: P, h => by
    rw [skprod_cons]
    exact (commute_skraus_skprod x P fun z hz => h z (List.mem_cons_of_mem _ hz)).mul_right
      ((QCoh.isLocalMat_skraus _ _ _ _ x.2 _).commute (QCoh.isLocalMat_skraus _ _ _ _ y.2 _)
        (disjoint_opSupp (h y List.mem_cons_self)))

/-- **A list of locations in two parts** (Definition 10.1): if every location with `p = false`
listed before a location with `p = true` acts on other qubits, the Kraus operator of the list
applies the locations with `p = true` first. -/
theorem skprod_eq_mul_filter (p : L × Op Q → Bool) : ∀ P : List (L × Op Q),
    P.Pairwise (fun x y => p x = false → p y = true → x.2.supp.Disjoint y.2.supp) →
      skprod β had ph dg 0 P m =
        skprod β had ph dg 0 (P.filter fun x => !p x) m * skprod β had ph dg 0 (P.filter p) m
  | [], _ => by simp [skprod]
  | x :: P, h => by
    rw [List.pairwise_cons] at h
    rw [skprod_cons, skprod_eq_mul_filter p P h.2]
    cases hx : p x
    · rw [List.filter_cons_of_pos (by simp [hx]), List.filter_cons_of_neg (by simp [hx]),
        skprod_cons, mul_assoc, ← (commute_skraus_skprod β had ph dg m x _
          fun y hy => h.1 y (List.mem_of_mem_filter hy) hx (List.mem_filter.1 hy).2).eq,
        ← mul_assoc]
    · rw [List.filter_cons_of_neg (by simp [hx]), List.filter_cons_of_pos hx, skprod_cons,
        mul_assoc]

end Reorder

/-! ### The locations of one time step -/

section Step

variable {L Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A location that is not a measurement keeps the squared norm** of a vector on the outcome
`0`, if a preparation finds its qubit in `|0⟩`. -/
theorem sum_norm_sq_skraus_of_isMeas_eq_false (h p d : Bool) {op : Op Q}
    (hop : isMeas op = false) {ξ : (Q → F2) → ℂ} (hξ : ∀ q, op = .prep q → ZeroAt ξ q) :
    ∑ f, ‖(skraus false h p d op 0 false *ᵥ ξ) f‖ ^ 2 = ∑ f, ‖ξ f‖ ^ 2 := by
  have h1 := ATower.sum_normSq_skraus false h p d op 0 ξ
  have h0 : skraus false h p d op 0 true *ᵥ ξ = 0 := by
    have e := skprod_mulVec_eq_zero (L := Unit) (fun _ => false) (fun _ => h) (fun _ => p)
      (fun _ => d) (fun _ => true) (P := [((), op)]) (fun _ _ => rfl)
      (List.pairwise_singleton _ _) List.mem_cons_self rfl hop hξ
    rw [skprod_cons_mulVec] at e
    change (1 : Matrix (Q → F2) (Q → F2) ℂ) *ᵥ _ = 0 at e
    rwa [Matrix.one_mulVec] at e
  rw [Fintype.sum_bool, h0] at h1
  simpa [Complex.normSq_eq_norm_sq] using h1

open Classical in
/-- **The locations of one time step** (Definition 10.1): on distinct qubits, with the outcome `0`
at every location that is not a measurement and every preparation on a qubit in `|0⟩`, they keep
the squared norm of a vector up to the projections of their measurements on their outcomes. -/
theorem sum_norm_sq_skprod_step (β had ph dg : L → Bool) (m : L → Bool) :
    ∀ W : List (L × Op Q), (∀ x ∈ W, β x.1 = false) →
      W.Pairwise (fun x y => x.2.supp.Disjoint y.2.supp) →
      (∀ x ∈ W, isMeas x.2 = false → m x.1 = false) → ∀ ξ : (Q → F2) → ℂ,
      (∀ x ∈ W, ∀ q, x.2 = .prep q → ZeroAt ξ q) →
      ∑ f, ‖(skprod β had ph dg 0 W m *ᵥ ξ) f‖ ^ 2 =
        ∑ f, if ∀ x ∈ W, ∀ q, x.2 = .meas q → f q = F2.ofBool (m x.1) then ‖ξ f‖ ^ 2 else 0 := by
  intro W
  induction W using List.reverseRecOn with
  | nil => intro _ _ _ ξ _; simp [skprod]
  | append_singleton W x ih =>
    intro hβ hW hm ξ hξ
    rw [List.pairwise_append] at hW
    have hx : x ∈ W ++ [x] := List.mem_append_right _ List.mem_cons_self
    have hdx : ∀ y ∈ W, x.2.supp.Disjoint y.2.supp := fun y hy =>
      (hW.2.2 y hy x List.mem_cons_self).symm
    have ih' := ih (fun y hy => hβ y (List.mem_append_left _ hy)) hW.1
      (fun y hy => hm y (List.mem_append_left _ hy))
    have hcond : ∀ f : Q → F2, (∀ y ∈ W ++ [x], ∀ q, y.2 = .meas q → f q = F2.ofBool (m y.1)) ↔
        (∀ y ∈ W, ∀ q, y.2 = .meas q → f q = F2.ofBool (m y.1)) ∧
          ∀ q, x.2 = .meas q → f q = F2.ofBool (m x.1) := fun f => by
      constructor
      · exact fun h => ⟨fun y hy => h y (List.mem_append_left _ hy), h x hx⟩
      · rintro ⟨h1, h2⟩ y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact h1 y hy
        · rw [List.mem_singleton.1 hy]
          exact h2
    have hS : (skprod β had ph dg 0 W m).IsSupportedOn (X := fun _ : Q => F2)
        (W.flatMap fun y => y.2.supp).toFinset :=
      isSupportedOn_skprod β had ph dg m W fun y hy q hq =>
        List.mem_toFinset.2 (List.mem_flatMap.2 ⟨y, hy, hq⟩)
    have hnot : ∀ q ∈ x.2.supp, q ∉ (W.flatMap fun y => y.2.supp).toFinset := fun q hq h => by
      obtain ⟨y, hy, hq'⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 h)
      exact hdx y hy hq hq'
    cases hmx : isMeas x.2
    · rw [skprod_snoc, ← Matrix.mulVec_mulVec, hβ x hx, hm x hx hmx, Pi.zero_apply,
        sum_norm_sq_skraus_of_isMeas_eq_false _ _ _ hmx fun q hq =>
          zeroAt_mulVec hS (hnot q (by rw [hq]; exact List.mem_singleton_self q)) (hξ x hx q hq),
        ih' ξ fun y hy => hξ y (List.mem_append_left _ hy)]
      have hv : ∀ (f : Q → F2) q, x.2 = .meas q → f q = F2.ofBool (m x.1) := fun f q hq => by
        rw [hq] at hmx
        exact absurd hmx (by simp [isMeas])
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [hcond f]
      exact if_congr (and_iff_left (hv f)).symm rfl rfl
    · obtain ⟨l, op⟩ := x
      cases op with
      | meas q =>
        have hc := commute_skraus_skprod β had ph dg m (l, .meas q) W hdx
        rw [skprod_snoc, hc.eq, ← Matrix.mulVec_mulVec]
        dsimp only [Pi.zero_apply]
        have hK : skraus (β l) (had l) (ph l) (dg l) (.meas q) 0 (m l) *ᵥ ξ =
            Pauli.measProj (Pauli.Z q) (F2.ofBool (m l)) *ᵥ ξ := by
          rw [hβ _ hx]
          simp only [skraus, hkraus, faultX_zero, faultZ_zero, toF_zero, CSSTower.pmat_zero_zero,
            one_mul, baseH, baseKraus, Bool.false_eq_true, ↓reduceIte]
        rw [hK, ih' _ fun y hy q' hq' τ hτ => by
          rw [MagicRealize.measZ_mulVec, hξ y (List.mem_append_left _ hy) q' hq' τ hτ, ite_self]]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [MagicRealize.measZ_mulVec]
        have hC := (hcond f).trans (and_congr_right' (b := ∀ q₁, Op.meas q = Op.meas q₁ →
          f q₁ = F2.ofBool (m l)) ⟨fun h => h q rfl, fun h q₁ e => Op.meas.inj e ▸ h⟩)
        rw [if_congr hC rfl rfl]
        by_cases h1 : ∀ y ∈ W, ∀ q, y.2 = .meas q → f q = F2.ofBool (m y.1)
        · by_cases h2 : f q = F2.ofBool (m l)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
              ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
              ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 h.2)]
            simp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 h.1)]
      | prep q => simp [isMeas] at hmx
      | cnot a c hac => simp [isMeas] at hmx
      | wait q => simp [isMeas] at hmx

end Step

/-! ### The flags read the records of earlier steps -/

section Flags

/-- **A flag that reads none of the records of `D`** does not see a change of the record on `D`. -/
theorem ph_eq_of_forall_phIndep {L : Type} (ph : (L → Bool) → L → Bool) (l : L)
    (D : Finset L) : ∀ κ κ' : L → Bool, (∀ z ∈ D, PhIndep ph z l) →
      (∀ w, w ∉ D → κ w = κ' w) → ph κ l = ph κ' l := by
  classical
  induction D using Finset.induction_on with
  | empty => exact fun κ κ' _ h => congrArg (ph · l) (funext fun w => h w (notMem_empty w))
  | @insert z D hz ih =>
    intro κ κ' hD h
    rw [hD z (mem_insert_self z D) κ (Function.update κ z (κ' z)) fun w hw =>
      (Function.update_of_ne hw _ _).symm]
    refine ih _ _ (fun z' hz' => hD z' (mem_insert_of_mem hz')) fun w hw => ?_
    by_cases hwz : w = z
    · rw [hwz, Function.update_self]
    · rw [Function.update_of_ne hwz]
      exact h w fun hm => (mem_insert.1 hm).elim hwz hw

/-- **The phase flag of a location does not see the records it does not read** (Definition 10.1,
item 5): if two records differ only at locations of smaller rank whose records the flag of `l`
does not read, the flag of `l` is the same on both. -/
theorem ph_eq_of_causal {Out : Type} (A : FCircuit Out) {l : A.C.L} {κ κ' : A.C.L → Bool}
    (h : ∀ j, A.rk j < A.rk l → κ j ≠ κ' j → PhIndep A.ph j l) : A.ph κ l = A.ph κ' l := by
  classical
  rw [(A.causal.flags κ (fun j => if A.rk j < A.rk l then κ j else κ' j) l fun j hj => by
    simp only [hj, ↓reduceIte]).2]
  refine ph_eq_of_forall_phIndep A.ph l (univ.filter fun j => A.rk j < A.rk l ∧ κ j ≠ κ' j) _ _
    (fun z hz => h z (mem_filter.1 hz).2.1 (mem_filter.1 hz).2.2) fun w hw => ?_
  by_cases hwl : A.rk w < A.rk l
  · simp only [hwl, ↓reduceIte]
    by_contra hne
    exact hw (mem_filter.2 ⟨mem_univ w, hwl, hne⟩)
  · simp only [hwl, ↓reduceIte]

end Flags

end FProg

end MemTower

end HilbertMB

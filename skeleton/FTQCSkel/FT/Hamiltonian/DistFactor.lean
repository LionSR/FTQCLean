/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistFine
import FTQCSkel.FT.Hamiltonian.DistGlue
import FTQCLean.FT.Hamiltonian.DistanceSupport
import FTQCLean.FT.Tower.CoherentDistill

/-!
# The factories output `|T⟩` in every good slice

The good part of a slice of the scheduled tower of the composite circuit is a combination of
fault runs on good fault paths, tensored with bath vectors. Their decoded Gram forms are those of
the level `0`, with operators on the bad leaves of each run (`QHam.gram_leaf_jlevelW`). Neither
bad leaf set contains a malignant set of a factory.

So on every branch whose factory flags are read from its own record, every factory outputs
`|T⟩` (the field `output` of a factory, Section 13.4). Take the logical records that share the
factory part of the slice. On these records, the decoded law of the good part is the consumer's
law under the flags of the slice, times a weight. This is the factorization that the gluing
lemma `QHam.statDist_le_of_qlaw` needs.

## Main definitions

* `QHam.goodW A M F n Ω`: no malignant set of the composite lies in the level-`0` bad set of `Ω`.
* `QHam.NoMal F S`: the set `S` of raw magic qubits contains no malignant set of any factory.

## Main statements

* `QHam.exists_qlaw_factor`: the factorization of the slices.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312); Sections 13.4-13.5 (distillation, malignant sets).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower GateTeleportation

section Span

variable {X : Type} [Fintype X] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Gram form on a set of outcomes gives the operator form there**: if every pair of vectors
of `S` has a Gram form proportional to `P` on the outcomes of `T`, then on `T` every vector in
the span of the `ξ ⊗ h`, `ξ ∈ S`, has an outcome distribution proportional to `P`. -/
theorem factor_of_gram_on {Out : Type} [DecidableEq Out] (f : X → Out) {P : Out → ℝ}
    (T : Set Out) {S : Set (X → ℂ)}
    (hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ o ∈ T, gramQ f ξ ξ' o = c * P o)
    {v : StateSp X H} (hv : v ∈ Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h}) :
    ∃ κ : ℝ, ∀ o ∈ T, outDistQ f v o = κ * P o := by
  obtain ⟨n, ξ, h, hξ, rfl⟩ := exists_sum_tensV hv
  have hc : ∀ i j, ∃ c : ℂ, ∀ o ∈ T, gramQ f (ξ i) (ξ j) o = c * P o := fun i j =>
    hS _ (hξ i) _ (hξ j)
  choose c hc using hc
  refine ⟨(∑ i, ∑ j, inner ℂ (h i) (h j) * c i j).re, fun o ho => ?_⟩
  have e' : ((outDistQ f (∑ i, tensV (ξ i) (h i)) o : ℝ) : ℂ) =
      (∑ i, ∑ j, inner ℂ (h i) (h j) * c i j) * (P o : ℂ) := by
    rw [outDistQ_sum_tensV, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [hc i j o ho]; ring
  have := congrArg Complex.re e'
  rwa [Complex.ofReal_re, Complex.re_mul_ofReal] at this

end Span

section Runs

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- A fault run from a clear register vanishes at the registers with a set cell outside its
program. -/
theorem runF_cfgOf_apply_eq_zero (φ : (Q → F2) → ℂ) (P : List (L × CSSTower.Op Q))
    (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) {c : L} (hc : c ∉ P.map Prod.fst)
    (p : Cfg L Q) (hp : p.1 c = true) : QRead.runF (QRead.cfgOf φ) P N p = 0 := by
  induction P using List.reverseRecOn generalizing p with
  | nil =>
    have hne : p.1 ≠ 0 := fun he => by simp [he] at hp
    simp [QRead.runF, QRead.cfgOf, hne]
  | append_singleton P x ih =>
    have hcx : c ≠ x.1 := fun he => hc (by simp [he])
    rw [QRead.runF_snoc, slotC]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [ih (fun h => hc (by simp [h])) _ (by
      change Function.update p.1 x.1 false c = true
      rwa [Function.update_of_ne hcx]), mul_zero]

end Runs

section Model

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The span of the fault runs from an input grows with the fault path. -/
theorem runSpanF_mono (D : STower.Circuit Out) {Φ Φ' : Finset D.L} (h : Φ ⊆ Φ')
    (ξ₀ : Cfg D.L D.Q → ℂ) (P : List (D.L × CSSTower.Op D.Q)) :
    QRead.runSpanF (H := H) D Φ ξ₀ P ≤ QRead.runSpanF D Φ' ξ₀ P :=
  Submodule.span_mono fun _ ⟨ξ, ⟨N, hN, hξ⟩, h₀, hw⟩ =>
    ⟨ξ, ⟨N, frames_mono D h hN, hξ⟩, h₀, hw⟩

/-- The combinations of fault runs from a clear register, tensored with bath vectors, vanish at
the registers with a set cell outside the program. -/
theorem apply_eq_zero_of_mem_runSpanF (D : STower.Circuit Out) {Φ : Finset D.L}
    (φ : (D.Q → F2) → ℂ) {P : List (D.L × CSSTower.Op D.Q)} {Ψ : StateSp (Cfg D.L D.Q) H}
    (hΨ : Ψ ∈ QRead.runSpanF (H := H) D Φ (QRead.cfgOf φ) P) {c : D.L}
    (hc : c ∉ P.map Prod.fst) (p : Cfg D.L D.Q) (hp : p.1 c = true) : Ψ p = 0 := by
  induction hΨ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨_, ⟨N, -, rfl⟩, h, rfl⟩ := hv
    change QRead.runF (QRead.cfgOf φ) P N p • h = 0
    rw [runF_cfgOf_apply_eq_zero φ P N hc p hp, zero_smul]
  | zero => rfl
  | add v w _ _ hv hw => rw [PiLp.add_apply, hv, hw, add_zero]
  | smul a v _ hv => rw [PiLp.smul_apply, hv, smul_zero]

/-- A bath operator, with the identity on register and qubits, keeps the fault runs from an
input. -/
theorem qbOp_one_mem_runSpanF (D : STower.Circuit Out) {Φ : Finset D.L}
    {ξ₀ : Cfg D.L D.Q → ℂ} {P : List (D.L × CSSTower.Op D.Q)} (E : H →L[ℂ] H)
    {Ψ : StateSp (Cfg D.L D.Q) H} (hΨ : Ψ ∈ QRead.runSpanF (H := H) D Φ ξ₀ P) :
    qbOp D.L 1 E Ψ ∈ QRead.runSpanF (H := H) D Φ ξ₀ P := by
  refine map_mem_span (qbOp D.L 1 E).toLinearMap (fun w hw => ?_) hΨ
  obtain ⟨ξ, hξ, h, rfl⟩ := hw
  refine Submodule.subset_span ⟨ξ, hξ, E h, ?_⟩
  ext p
  change qbOp D.L 1 E (tensV ξ h) p = _
  rw [qbOp_one_apply, tensV_apply, tensV_apply, map_smul]

/-- **A product of location operators keeps the fault runs from an input**: if the labels of
`P ++ ys` are distinct, and every location of `ys` is a location of the circuit carrying its
ideal operator outside `Φ` and a local operator in `Φ`, the time-ordered product of the
locations of `ys`, with the identity on the bath, maps the combinations of fault runs of `P` to
those of `P ++ ys`. -/
theorem prod_slotOp_mem_runSpanF (D : STower.Circuit Out) {Φ : Finset D.L}
    (ξ₀ : Cfg D.L D.Q → ℂ) (N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) :
    ∀ (ys P : List (D.L × CSSTower.Op D.Q)), ((P ++ ys).map Prod.fst).Nodup →
      (∀ x ∈ ys, x ∈ D.prog) →
      (∀ x ∈ ys, (x.1 ∉ Φ → N x.1 = idealK D x) ∧
        (x.1 ∈ Φ → ∀ b, IsLocalMat (opSupp x.2) (N x.1 b))) →
      ∀ Ψ ∈ QRead.runSpanF (H := H) D Φ ξ₀ P,
        (ys.map fun x =>
            slotOp x.1 (N x.1) fun _ => ContinuousLinearMap.id ℂ H).reverse.prod Ψ ∈
          QRead.runSpanF (H := H) D Φ ξ₀ (P ++ ys) := by
  intro ys
  induction ys with
  | nil =>
    intro P _ _ _ Ψ hΨ
    simpa using hΨ
  | cons x ys ih =>
    intro P hnd hprog hN Ψ hΨ
    have hx : x.1 ∉ P.map Prod.fst := by
      intro h
      rw [List.map_append, List.map_cons] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ h _ List.mem_cons_self rfl
    have hxp : x ∈ D.prog := hprog x List.mem_cons_self
    obtain ⟨hid, hloc⟩ := hN x List.mem_cons_self
    have hstep : slotOp x.1 (N x.1) (fun _ => ContinuousLinearMap.id ℂ H) Ψ ∈
        QRead.runSpanF (H := H) D Φ ξ₀ (P ++ [x]) := by
      by_cases hxΦ : x.1 ∈ Φ
      · exact QRead.fault_step_runF hxp hx hxΦ _ (hloc hxΦ) _ hΨ
      · rw [hid hxΦ]
        exact QRead.ideal_step_runF hxp hxΦ _ hΨ
    have h := ih (P ++ [x]) (by simpa using hnd) (fun z hz => hprog z (List.mem_cons_of_mem _ hz))
      (fun z hz => hN z (List.mem_cons_of_mem _ hz)) _ hstep
    rw [List.append_assoc, List.singleton_append] at h
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact h

variable [CompleteSpace H]

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

/-- **One time step keeps the fault runs from a clear register**: the evolution of the step `j`
with the coupling switched off outside `Ξ` maps the combinations of fault runs of the locations
before `j` from the register `φ`, on the fault path `Ξ`, to those of the locations before
`j + 1`. -/
theorem stepEvol_mem_runSpanF (Ξ : Finset (Option D.L)) (φ : (D.Q → F2) → ℂ) {j : ℕ}
    (hj : j < M.steps) {Ψ : StateSp (Cfg D.L D.Q) H}
    (hΨ : Ψ ∈ QRead.runSpanF D Ξ.eraseNone (QRead.cfgOf φ) (M.before j)) :
    M.stepEvol Ξ j Ψ ∈ QRead.runSpanF D Ξ.eraseNone (QRead.cfgOf φ) (M.before (j + 1)) := by
  obtain ⟨ι, _, E, N, hid, hloc, hEq⟩ := M.stepEvol_apply_clear Ξ hj
  have hclear : ∀ p : Cfg D.L D.Q, (∃ x ∈ M.layer j, p.1 x.1 = true) → Ψ p = 0 := by
    rintro p ⟨x, hx, hpx⟩
    refine apply_eq_zero_of_mem_runSpanF D φ hΨ (fun hmem => ?_) p hpx
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
    have h1 := (List.mem_filter.mp hy).2
    have h2 := (M.mem_layer.mp hx).2
    rw [hyx, decide_eq_true_eq] at h1
    omega
  have hnd : ((M.before j ++ M.layer j).map Prod.fst).Nodup := by
    rw [← M.before_succ]
    exact D.nodup.sublist (List.filter_sublist.map _)
  rw [hEq Ψ hclear, M.before_succ]
  exact Submodule.sum_mem _ fun i _ => qbOp_one_mem_runSpanF D (E i)
    (prod_slotOp_mem_runSpanF D _ (N i) (M.layer j) (M.before j) hnd
      (fun x hx => (M.mem_layer.mp hx).1)
      (fun x hx => ⟨fun h => hid i x hx (mt Finset.mem_eraseNone.mpr h),
        fun _ b => hloc i x hx b⟩) Ψ hΨ)

/-- **The evolution with the coupling switched off outside `Ξ`** sends `vec 0 φ h₀` to a
combination of fault runs of the circuit on `Ξ` from the register `φ`, tensored with bath
vectors. -/
theorem switchedEvolution_mem_runSpanF (Ξ : Finset (Option D.L)) (φ : (D.Q → F2) → ℂ)
    (h₀ : H) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ (vec 0 φ h₀) ∈
      QRead.runSpanF D Ξ.eraseNone (QRead.cfgOf φ) D.prog := by
  rw [M.switchedEvolution_eq]
  have key : ∀ j ≤ M.steps, tprod (M.stepEvol Ξ) j (vec 0 φ h₀) ∈
      QRead.runSpanF (H := H) D Ξ.eraseNone (QRead.cfgOf φ) (M.before j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [NonMarkovianModel.tprod_zero, one_apply_eq_self, M.before_zero, QRead.vec_eq_tensV]
      exact Submodule.subset_span ⟨_, ⟨idealM D, idealM_mem_frames D _, rfl⟩, h₀, rfl⟩
    | succ j ih =>
      intro hj
      exact M.stepEvol_mem_runSpanF Ξ φ hj (ih (Nat.le_of_succ_le hj))
  simpa only [M.before_steps] using key M.steps le_rfl

end HamModel

/-- **The fault-path operator of `Ω` from any register state**: from `vec 0 φ h₀` it gives a
combination of fault runs on `Ω` from the configuration with register `φ`, tensored with bath
vectors. -/
theorem HamModel.W_mem_runSpanF {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)
    (Ω : Finset D.L) (φ : (D.Q → F2) → ℂ) (h₀ : H) :
    M.W Ω (vec 0 φ h₀) ∈ QRead.runSpanF D Ω (QRead.cfgOf φ) D.prog := by
  rw [W, limitW, _root_.sum_apply]
  refine Submodule.sum_mem _ fun Ξ hΞ => ?_
  have hsub : Ξ.eraseNone ⊆ Ω := fun l hl => by
    have := Finset.mem_powerset.mp hΞ (Finset.mem_eraseNone.mp hl)
    simpa using this
  rw [_root_.smul_apply]
  exact Submodule.smul_of_tower_mem _ _
    (runSpanF_mono D hsub _ _ (M.switchedEvolution_mem_runSpanF Ξ φ h₀))

end Model

section Leaf

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The register `|T⟩^{⊗ R}` with one qubit set: `|T⟩` is a product state. -/
theorem tT_update (τ : R → F2) (x : R) (a : F2) :
    tT (Function.update τ x a) = magicStateT a * ∏ r ∈ univ.erase x, magicStateT (τ r) := by
  rw [tT, ← mul_prod_erase univ _ (mem_univ x), Function.update_self]
  congr 1
  exact prod_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)]

/-- **An operator local on `S` keeps `|T⟩` on the qubits outside `S`.** -/
theorem facT_mulVec_tT {S : Finset R} {X : Matrix (R → F2) (R → F2) ℂ} (hX : IsLocalMat S X)
    {x : R} (hx : x ∉ S) : FacT (X *ᵥ tT) x := by
  intro τ
  set e : R → F2 := Pi.single x 1 with he
  have hz : ∀ q ∈ S, e q = 0 := fun q hq =>
    Pi.single_eq_of_ne (fun h : q = x => hx (h ▸ hq)) _
  have h1 : Function.update τ x 1 = Function.update τ x 0 + e := by
    funext q
    by_cases hq : q = x
    · subst hq; simp [he]
    · simp [he, Function.update_of_ne hq, Pi.single_eq_of_ne hq]
  have hshift : ∀ y, X (Function.update τ x 0 + e) (y + e) = X (Function.update τ x 0) y :=
    fun y => hX.2 _ _ e hz
  rw [h1]
  simp only [mulVec, dotProduct, sum_mul]
  rw [← Equiv.sum_comp (Equiv.addRight e)
    (fun y => X (Function.update τ x 0 + e) y * tT y * magicStateT 0)]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight]
  rw [hshift]
  by_cases hy : y x = 0
  · have hyu : Function.update y x 0 = y := by rw [← hy, Function.update_eq_self]
    have hyu' : Function.update y x 1 = y + e := by
      funext q
      by_cases hq : q = x
      · subst hq; simp [he, hy]
      · simp [he, Function.update_of_ne hq, Pi.single_eq_of_ne hq]
    have ht := tT_update y x 1
    have ht0 := tT_update y x 0
    rw [hyu'] at ht
    rw [hyu] at ht0
    rw [mul_assoc, mul_assoc, ht, ht0]
    ring
  · rw [hX.1 _ y ⟨x, hx, by simpa using fun h => hy h.symm⟩]
    simp

end Leaf

section Iso

variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {ι : R → Q}

omit [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] in
/-- A configuration is the extension of its register exactly when it vanishes off the
register qubits. -/
theorem eq_ext_comp_iff (hι : Function.Injective ι) (σ : Q → F2) :
    σ = ext ι (σ ∘ ι) ↔ ∀ q, q ∉ Set.range ι → σ q = 0 := by
  constructor
  · intro h q hq
    rw [h, ext_off _ hq]
  · intro h
    funext q
    by_cases hq : q ∈ Set.range ι
    · obtain ⟨r, rfl⟩ := hq
      exact (congrFun (ext_comp hι (σ ∘ ι)) r).symm
    · rw [ext_off _ hq, h q hq]

omit [DecidableEq Q] in
/-- **The placed register state**: `(isoM ι u)(σ) = u (σ ∘ ι)` if `σ` vanishes off the register
qubits, `0` otherwise. -/
theorem isoM_mulVec_apply (hι : Function.Injective ι) (u : (R → F2) → ℂ) (σ : Q → F2) :
    (isoM ι *ᵥ u) σ = if σ = ext ι (σ ∘ ι) then u (σ ∘ ι) else 0 := by
  simp only [mulVec, dotProduct, isoM, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [sum_eq_single (σ ∘ ι)]
    · rw [ite_eq_left h]
    · intro t _ ht
      exact ite_eq_right fun he => ht (by rw [he, ext_comp hι])
    · simp
  · exact sum_eq_zero fun t _ => ite_eq_right fun he => h (by rw [he, ext_comp hι])

/-- Placing a register state keeps `|T⟩` on a register qubit. -/
theorem facT_isoM (hι : Function.Injective ι) {u : (R → F2) → ℂ} {x : R} (hu : FacT u x) :
    FacT (isoM ι *ᵥ u) (ι x) := by
  intro τ
  have hc : ∀ a, Function.update τ (ι x) a ∘ ι = Function.update (τ ∘ ι) x a := fun a =>
    Function.update_comp_eq_of_injective _ hι _ _
  have hr : ∀ a, (Function.update τ (ι x) a = ext ι (Function.update τ (ι x) a ∘ ι)) ↔
      ∀ q, q ∉ Set.range ι → τ q = 0 := fun a => by
    rw [eq_ext_comp_iff hι]
    refine forall_congr' fun q => imp_congr_right fun hq => ?_
    rw [Function.update_of_ne fun h => hq ⟨x, h.symm⟩]
  rw [isoM_mulVec_apply hι, isoM_mulVec_apply hι]
  by_cases h : ∀ q, q ∉ Set.range ι → τ q = 0
  · rw [ite_eq_left ((hr 1).mpr h), ite_eq_left ((hr 0).mpr h), hc, hc]
    exact hu _
  · rw [ite_eq_right (mt (hr 1).mp h), ite_eq_right (mt (hr 0).mp h), zero_mul, zero_mul]

omit [DecidableEq Q] in
/-- A placed register state is `|0⟩` off the register qubits. -/
theorem zeroAt_isoM (hι : Function.Injective ι) (u : (R → F2) → ℂ) {q : Q}
    (hq : q ∉ Set.range ι) : ZeroAt (isoM ι *ᵥ u) q := fun σ hσ => by
  rw [isoM_mulVec_apply hι, ite_eq_right fun h => hσ ((eq_ext_comp_iff hι σ).mp h q hq)]

end Iso

section Factor

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The good fault paths of the level `n`**: no malignant set of the composite (a location other
than an input wait, or a malignant set of leaves of a factory) lies in the level-`0` bad set. -/
def goodW (n : ℕ) (Ω : Finset (lvn A M F n).B.L) : Prop :=
  ¬ ∃ S ∈ malSet A M F, S ⊆ jbadToW (compMagic A M F) n Ω

noncomputable instance (n : ℕ) : DecidablePred (goodW A M F n) := Classical.decPred _

/-- **A set of raw magic qubits without malignant set**: for every magic qubit `r` of the
consumer, the leaves of its factory in the set contain no malignant set of the factory. -/
def NoMal (S : Finset (Rm × F.Lv)) : Prop :=
  ∀ r, ∀ T ∈ F.mal, ¬ ∀ v ∈ T, (r, v) ∈ S

/-- The level-`0` bad set of a good fault path consists of leaves. -/
theorem jbadToW_subset_leafW {n : ℕ} {Ω : Finset (lvn A M F n).B.L}
    (hΩ : goodW A M F n Ω) : jbadToW (compMagic A M F) n Ω ⊆ leafW A M F := by
  intro l hl
  rcases l with x | l
  · exact mem_image_of_mem _ (mem_univ x)
  · exact absurd ⟨{Sum.inr l}, mem_union_left _ (mem_image_of_mem _ (mem_univ l)),
      singleton_subset_iff.mpr hl⟩ hΩ

/-- The bad leaves of a good fault path contain no malignant set of a factory. -/
theorem noMal_leafBad {n : ℕ} {Ω : Finset (lvn A M F n).B.L}
    (hΩ : goodW A M F n Ω) : NoMal F (leafBad A M F n Ω) := by
  classical
  intro r T hT hall
  refine hΩ ⟨_, mem_union_right _ (mem_biUnion.mpr ⟨r, mem_univ _, mem_image_of_mem _ hT⟩), ?_⟩
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
  exact (mem_filter.mp (hall v hv)).2

/-- **The consumer's Kraus operator of the branch `mc` under the flags of `f`.** -/
noncomputable def consKf (f mc : A.C.L → Bool) : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ :=
  skprod A.C.basis (A.had f) (A.ph f) A.C.dg 0 A.C.prog mc

/-- **A branch of a slice of the composite**: with the flags of a record `κ` whose factory part
is the record of the branch `m`, the factories act on their own records, then the consumer acts
with the flags of the consumer's part of `κ`. -/
theorem comp_branch_slice (κ m : (Rm × F.L) ⊕ A.C.L → Bool)
    (hκ : ∀ rl, κ (.inl rl) = qrec (compC A M F).basis 0 (compProg A M F) m (.inl rl))
    (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) :
    skprod (compC A M F).basis (compHad A F κ) (compPh A F κ) (compC A M F).dg 0
        (compProg A M F) m *ᵥ ψ =
      liftM Sum.inl (consKf A (κ ∘ Sum.inr) (m ∘ Sum.inr)) *ᵥ
        facState A M F (fun rl => m (.inl rl)) ψ := by
  have hblk : ∀ k, skprod (compC A M F).basis (compHad A F κ) (compPh A F κ) (compC A M F).dg 0
      (facBlk A M F k) m = liftM (gr A M F ((eR (Rm := Rm)).symm k))
        (F.kraus fun l => m (.inl ((eR (Rm := Rm)).symm k, l))) := by
    intro k
    have e : facBlk A M F k = (F.prog.map fun x => (x.1, x.2.map (gr A M F
        ((eR (Rm := Rm)).symm k)) (gr_injective A M F _))).map
          fun x => ((Sum.inl ((eR (Rm := Rm)).symm k, x.1) : (Rm × F.L) ⊕ A.C.L), x.2) := by
      simp [facBlk, List.map_map, Function.comp_def]
    have e1 : (compPh A F κ ∘ fun l => (Sum.inl ((eR (Rm := Rm)).symm k, l) :
        (Rm × F.L) ⊕ A.C.L)) = F.ph (qrec (fun _ => false) 0 F.prog
          fun l => m (.inl ((eR (Rm := Rm)).symm k, l))) := by
      funext l
      simp only [Function.comp_apply, compPh, Sum.elim_inl]
      refine congrArg (F.ph · l) ?_
      funext l'
      rw [hκ, compRec_inl]
    rw [e, skprod_mapL (fun l => (Sum.inl ((eR (Rm := Rm)).symm k, l) : (Rm × F.L) ⊕ A.C.L)),
      e1, Fac.kraus, liftM_skprod (gr_injective A M F _)]
    rfl
  have hcons : skprod (compC A M F).basis (compHad A F κ) (compPh A F κ) (compC A M F).dg 0
      (consBlk (Rm := Rm) A F) m = liftM Sum.inl (consKf A (κ ∘ Sum.inr) (m ∘ Sum.inr)) := by
    have e : consBlk (Rm := Rm) A F = (A.C.prog.map fun x => (x.1, x.2.map Sum.inl
        Sum.inl_injective)).map fun x => ((Sum.inr x.1 : (Rm × F.L) ⊕ A.C.L), x.2) := by
      simp [consBlk, List.map_map, Function.comp_def]
    rw [e, skprod_mapL Sum.inr, consKf, liftM_skprod Sum.inl_injective]
    rfl
  rw [compProg, DistillCircuit.skprod_append_mulVec, skprod_flatMap_mulVec, hcons, facState]
  simp only [hblk]

/-- **Leaf faults without malignant set give a good input**: an operator local on a set of raw
magic qubits without malignant set, applied to `|T⟩^{⊗}` placed on the leaves, gives an input
that the factories turn into perfect magic states. -/
theorem goodIn_isoM_tT {S : Finset (Rm × F.Lv)} (hS : NoMal F S)
    {X : Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ} (hX : IsLocalMat S X) :
    QDistill.GoodIn A M F (isoM (leafQ A M F) *ᵥ (X *ᵥ tT)) :=
  QDistill.goodIn_of A M F _ (fun r => univ.filter fun x => (r, x) ∈ S)
    (fun r T hT hsub => hS r T hT fun _ hv => (mem_filter.mp (hsub hv)).2)
    (fun _ _ hx => facT_isoM (leafQ_injective A M F)
      (facT_mulVec_tT hX fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)))
    (fun _ hq => zeroAt_isoM (leafQ_injective A M F) _ fun ⟨_, h⟩ => gr_ne_inl A M F hq h)

omit [DecidableEq Rm] in
/-- **The inner product of two branches of the consumer**: on factory outputs with `|T⟩` on the
magic qubits and `|0⟩` on the other qubits of the consumer, the consumer's operator `K` gives
the inner product of `K` on perfect magic states, times that of the factory parts. -/
theorem dot_liftM_inl {Z : Type} [Fintype Z] [DecidableEq Z]
    (K : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) {w w' : (A.C.Q ⊕ Z → F2) → ℂ}
    (hT : ∀ r, FacT w (.inl (M.ι r))) (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt w (.inl q))
    (hT' : ∀ r, FacT w' (.inl (M.ι r))) (hz' : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt w' (.inl q)) :
    star (liftM Sum.inl K *ᵥ w) ⬝ᵥ (liftM Sum.inl K *ᵥ w') =
      (star (K *ᵥ phiT M.ι) ⬝ᵥ (K *ᵥ phiT M.ι)) *
        ∑ y : Z → F2, star (w (Sum.elim 0 y) / ∏ _r : Rm, magicStateT 0) *
          (w' (Sum.elim 0 y) / ∏ _r : Rm, magicStateT 0) := by
  have hP : (∏ _r : Rm, magicStateT 0) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => magicStateT_ne_zero 0
  have hv : ∀ {w : (A.C.Q ⊕ Z → F2) → ℂ}, (∀ r, FacT w (.inl (M.ι r))) →
      (∀ q, (∀ r, M.ι r ≠ q) → ZeroAt w (.inl q)) → ∀ τ, (liftM Sum.inl K *ᵥ w) τ =
        (K *ᵥ phiT M.ι) (τ ∘ Sum.inl) *
          (w (Sum.elim (0 : A.C.Q → F2) (τ ∘ Sum.inr)) / ∏ _r : Rm, magicStateT 0) := by
    intro w hT hz τ
    rw [liftM_mulVec Sum.inl_injective, mulVec, dotProduct, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    have h1 := prod_form A M w hT hz (Function.extend Sum.inl u τ)
    rw [extend_comp Sum.inl_injective, extend_inl_comp] at h1
    rw [eq_div_of_mul_eq hP h1]
    ring
  simp only [dotProduct, Pi.star_apply, hv hT hz, hv hT' hz']
  rw [MagicRealize.sum_sumArrow, sum_mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => ?_
  simp only [star_mul']
  change star ((K *ᵥ phiT M.ι) u) * star (w (Sum.elim 0 y) / _) *
    ((K *ᵥ phiT M.ι) u * (w' (Sum.elim 0 y) / _)) = _
  ring

/-- **The ideal Gram matrix between two vectors**: `⟨u, E_r w⟩ = ∑_{m ↦ r} ⟨K_m u, K_m w⟩`. -/
theorem dot_gE_mulVec {Out' : Type} (C : STower.Circuit Out') (u w : (C.Q → F2) → ℂ)
    (r : C.L → Bool) :
    star u ⬝ᵥ (gE C r *ᵥ w) = ∑ m, if C.qrecord 0 m = r then
      star (C.krausOf 0 m *ᵥ u) ⬝ᵥ (C.krausOf 0 m *ᵥ w) else 0 := by
  unfold gE
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [← mulVec_mulVec, star_mulVec_dot]
  · simp

/-- The pulled-back effect `gR` is the effect of the slice between the placed raw states. -/
theorem dot_gR (κ' κ : (compW A M F).C.L → Bool) (u w : (Rm × F.Lv → F2) → ℂ) :
    star u ⬝ᵥ (gR A M F κ' κ *ᵥ w) = star (isoM (leafQ A M F) *ᵥ u) ⬝ᵥ
      (gE ((lv0 A M F).slice κ') κ *ᵥ (isoM (leafQ A M F) *ᵥ w)) := by
  rw [gR, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  rfl

/-- **The consumer's law as a sum over its branches** on perfect magic states. -/
theorem pA_eq_sum (f o : A.C.L → Bool) :
    (pA A M f o : ℂ) = ∑ mc, if qrec A.C.basis 0 A.C.prog mc = o then
      star (consKf A f mc *ᵥ phiT M.ι) ⬝ᵥ (consKf A f mc *ᵥ phiT M.ι) else 0 := by
  rw [pA, embed_sigmaT M.inj, ← dot_gE]
  exact dot_gE_mulVec (reflag A.C (A.had f) (A.ph f) A.C.readout) _ _ o

/-- Fault-free input waits act as the identity. -/
theorem wK_zero_mulVec {Q Lw : Type} [Fintype Q] [DecidableEq Q] :
    ∀ (P : List (Lw × Op Q)), (∀ x ∈ P, ∃ q, x.2 = .wait q) → ∀ v : (Q → F2) → ℂ,
      wK (0 : Lw → Fault) P *ᵥ v = v
  | [], _, v => by simp [wK, skprod]
  | (l, op) :: P, hP, v => by
    obtain ⟨q, hq⟩ := hP (l, op) List.mem_cons_self
    simp only at hq
    subst hq
    rw [wK_cons, DistillCircuit.pmat_fault_noPauli (f := (0 : Lw → Fault) l) _
      DistillCircuit.noPauli_zero, one_mulVec]
    exact wK_zero_mulVec P (fun x hx => hP x (List.mem_cons_of_mem _ hx)) v

/-- **The Kraus operator of the branch `m` of the level `0` in the slice `κ'`**: the input
waits, then the composite with the flags of `κ'`. -/
noncomputable def lv0Kraus (κ' : (compW A M F).C.L → Bool)
    (m : (Rm × F.Lv) ⊕ ((Rm × F.L) ⊕ A.C.L) → Bool) :
    Matrix (A.C.Q ⊕ (Rm × F.Q) → F2) (A.C.Q ⊕ (Rm × F.Q) → F2) ℂ :=
  skprod (wBasis A M F) (Sum.elim (fun _ => false) (compHad A F (κ' ∘ Sum.inr)))
    (Sum.elim (fun _ => false) (compPh A F (κ' ∘ Sum.inr)))
    (Sum.elim (fun _ => false) (compC A M F).dg) 0 (wProg A M F) m

/-- **The pulled-back effect as a sum over the branches of the level `0`**:
`⟨u, gR κ' κ w⟩ = ∑_{m ↦ κ} ⟨K_m u, K_m w⟩`, the raw states placed on the leaves. -/
theorem dot_gR_eq_sum (κ' : (compW A M F).C.L → Bool)
    (κ : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) (u w : (Rm × F.Lv → F2) → ℂ) :
    star u ⬝ᵥ (gR A M F κ' κ *ᵥ w) = ∑ m : (Rm × F.Lv) ⊕ ((Rm × F.L) ⊕ A.C.L) → Bool,
      if qrec (wBasis A M F) 0 (wProg A M F) m = κ then
        star (lv0Kraus A M F κ' m *ᵥ (isoM (leafQ A M F) *ᵥ u)) ⬝ᵥ
          (lv0Kraus A M F κ' m *ᵥ (isoM (leafQ A M F) *ᵥ w)) else 0 := by
  have h := dot_gE_mulVec ((lv0 A M F).slice κ') (isoM (leafQ A M F) *ᵥ u)
    (isoM (leafQ A M F) *ᵥ w) κ
  refine (dot_gR A M F κ' κ u w).trans (h.trans ?_)
  refine sum_congr rfl fun m _ => ?_
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

/-- **A branch of the level `0` of a slice**: the input waits act as the identity on the
outcome `0` and as `0` otherwise, then the composite acts with the flags of the slice. -/
theorem lv0Kraus_elim_mulVec (κ' : (compW A M F).C.L → Bool) (mw : Rm × F.Lv → Bool)
    (m : (Rm × F.L) ⊕ A.C.L → Bool) (v : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) :
    lv0Kraus A M F κ' (Sum.elim mw m) *ᵥ v = if mw = 0 then
      skprod (compC A M F).basis (compHad A F (κ' ∘ Sum.inr)) (compPh A F (κ' ∘ Sum.inr))
        (compC A M F).dg 0 (compProg A M F) m *ᵥ v else 0 := by
  rw [lv0Kraus, wProg, DistillCircuit.skprod_append_mulVec, skprod_mapL Sum.inl,
    skprod_mapL Sum.inr]
  split_ifs with h
  · subst h
    exact congrArg _ (wK_zero_mulVec _ (fun x hx => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      exact ⟨_, rfl⟩) v)
  · obtain ⟨y, hy⟩ : ∃ y, mw y = true := by
      by_contra hc
      push Not at hc
      exact h (funext fun y => (by simpa using hc y : mw y = false))
    simp only [Function.comp_def, wBasis, Sum.elim_inl, Sum.elim_inr]
    rw [DistillCircuit.skprod_eq_zero_of_mem _ _ _ _ _ (P := waitList A M F)
      (x := (y, .wait (leafQ A M F y)))
      (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩) _
      (by simp [hy, skraus, hkraus, baseH, baseKraus]), zero_mulVec, mulVec_zero]

/-- **The factory part of the record of a branch of the factories**: nothing at the input
waits, the record of the branch of each factory at its locations. -/
def facRec (mf : Rm × F.L → Bool) : (Rm × F.Lv) ⊕ (Rm × F.L) → Bool :=
  Sum.elim (fun _ => false) fun rl => qrec (fun _ => false) 0 F.prog (fun l => mf (rl.1, l)) rl.2

/-- **The record of a branch of the level `0` of the composite**: nothing at the input waits,
the records of the factories on their branches, and the consumer's record. -/
theorem qrec_lv0_elim (mw : Rm × F.Lv → Bool) (mf : Rm × F.L → Bool) (mc : A.C.L → Bool) :
    qrec (wBasis A M F) 0 (wProg A M F) (Sum.elim mw (Sum.elim mf mc)) =
      Sum.elim (fun _ => false) (Sum.elim (fun rl => facRec F mf (.inr rl))
        (qrec A.C.basis 0 A.C.prog mc)) := by
  funext l
  rcases l with y | rl | j
  · rw [qrec_zero (wBasis A M F) (wProg A M F) (compW A M F).C.nodup, ite_eq_right]
    · rfl
    intro h
    obtain ⟨x, hx, hxl⟩ := List.any_eq_true.mp h
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hz
      simp [isMeas] at hxl
    · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
      simp at hxl
  · exact (wRec_inr A M F 0 (fun _ => rfl) _ _).trans (compRec_inl A M F _ rl.1 rl.2)
  · exact (wRec_inr A M F 0 (fun _ => rfl) _ _).trans (compRec_inr A M F _ j)

/-- **Leaf faults do not change the consumer's law in a slice.** Let `X` and `Y` act on sets of
raw magic qubits without malignant set. On the logical records with the factory part of `κ'`,
the ideal level-`0` effect in the slice `κ'`, between `X |T⟩^{⊗}` and `Y |T⟩^{⊗}`, is the
consumer's law under the flags of `κ'` times a constant. -/
theorem leaf_factor (κ' : (compW A M F).C.L → Bool) {S₁ S₂ : Finset (Rm × F.Lv)}
    (hS₁ : NoMal F S₁) (hS₂ : NoMal F S₂) {X Y : Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ}
    (hX : IsLocalMat S₁ X) (hY : IsLocalMat S₂ Y) :
    ∃ c : ℂ, ∀ κ, fac A M F κ = fac A M F κ' →
      star (X *ᵥ tT) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y *ᵥ tT)) =
        c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
  have hgX := goodIn_isoM_tT A M F hS₁ hX
  have hgY := goodIn_isoM_tT A M F hS₂ hY
  refine ⟨∑ mf, if fac A M F κ' = facRec F mf then ∑ y : Rm × F.Q → F2,
      star (facState A M F mf (isoM (leafQ A M F) *ᵥ (X *ᵥ tT)) (Sum.elim 0 y) /
        ∏ _r : Rm, magicStateT 0) *
      (facState A M F mf (isoM (leafQ A M F) *ᵥ (Y *ᵥ tT)) (Sum.elim 0 y) /
        ∏ _r : Rm, magicStateT 0) else 0, fun κ hκ => ?_⟩
  refine (dot_gR_eq_sum A M F κ' κ _ _).trans ?_
  rw [MagicRealize.sum_sumArrow, sum_eq_single 0,
    MagicRealize.sum_sumArrow, sum_mul]
  · refine sum_congr rfl fun mf _ => ?_
    by_cases hmf : fac A M F κ' = facRec F mf
    · rw [ite_eq_left hmf, pA_eq_sum, mul_sum]
      refine sum_congr rfl fun mc _ => ?_
      have hrec : qrec (wBasis A M F) 0 (wProg A M F) (Sum.elim 0 (Sum.elim mf mc)) = κ ↔
          qrec A.C.basis 0 A.C.prog mc = cons A M F κ := by
        rw [qrec_lv0_elim]
        constructor
        · intro h
          rw [← h]
          rfl
        · intro h
          funext l
          rcases l with y | rl | j
          · exact (congrFun (hκ.trans hmf) (.inl y)).symm
          · exact (congrFun (hκ.trans hmf) (.inr rl)).symm
          · exact congrFun h j
      have hk : ∀ v, lv0Kraus A M F κ' (Sum.elim 0 (Sum.elim mf mc)) *ᵥ v =
          liftM Sum.inl (consKf A (cons A M F κ') mc) *ᵥ facState A M F mf v := fun v => by
        rw [lv0Kraus_elim_mulVec, ite_eq_left rfl]
        exact comp_branch_slice A M F (κ' ∘ Sum.inr) (Sum.elim mf mc)
          (fun ⟨r, l⟩ => (congrFun hmf (.inr (r, l))).trans
            (compRec_inl A M F (Sum.elim mf mc) r l).symm) v
      by_cases hc : qrec A.C.basis 0 A.C.prog mc = cons A M F κ
      · rw [ite_eq_left (hrec.mpr hc), ite_eq_left hc, hk, hk,
          dot_liftM_inl A M _ (hgX mf).1 (hgX mf).2 (hgY mf).1 (hgY mf).2, mul_comm]
      · rw [ite_eq_right (mt hrec.mp hc), ite_eq_right hc, mul_zero]
    · rw [ite_eq_right hmf, zero_mul]
      refine sum_eq_zero fun mc _ => ite_eq_right fun h => hmf ?_
      have h' : Sum.elim (fun _ => false) (Sum.elim (fun rl => facRec F mf (.inr rl))
          (qrec A.C.basis 0 A.C.prog mc)) = κ := (qrec_lv0_elim A M F 0 mf mc).symm.trans h
      refine hκ.symm.trans ?_
      rw [← h']
      funext s
      rcases s with y | rl <;> rfl
  · intro mw _ hmw
    refine sum_eq_zero fun m _ => ?_
    simp only [lv0Kraus_elim_mulVec, ite_eq_right hmw, star_zero, zero_dotProduct, ite_self]
  · simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The factorization of the good slices** (Lemma 15.7 with the factories). For a model with
feed-forward of the level `n` and a bath state `h₀`, consider the good part of every slice `κ'`,
started from perfect `|T⟩` states. On the logical records with the factory part of `κ'`, its
decoded law is the consumer's law under the flags of `κ'` times a weight. -/
theorem exists_qlaw_factor (n : ℕ) {k : ℕ} (Mh : FFHamModel (lvn A M F n) H k) (h₀ : H)
    (κ' : (compW A M F).C.L → Bool) :
    ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlaw Mh (goodW A M F n) (vec 0 (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT) h₀) κ' κ =
        pA A M (cons A M F κ') (cons A M F κ) * a := by
  set D := (lvn A M F n).slice κ'
  set φ := isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT
  let S : Set (Cfg D.L D.Q → ℂ) := {ξ | ∃ Ω, goodW A M F n Ω ∧ ∃ N ∈ Frames D Ω,
    ξ = QRead.runF (QRead.cfgOf φ) D.prog N}
  have hv : (∑ Ω with goodW A M F n Ω, (Mh.slice κ').W Ω) (vec 0 φ h₀) ∈
      Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
    rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun Ω hΩ => Submodule.span_mono ?_
      (HamModel.W_mem_runSpanF (Mh.slice κ') Ω φ h₀)
    rintro w ⟨ξ, ⟨N, hN, rfl⟩, h, rfl⟩
    exact ⟨_, ⟨Ω, (mem_filter.mp hΩ).2, N, hN, rfl⟩, h, rfl⟩
  have hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ κ ∈ {κ | fac A M F κ = fac A M F κ'},
      gramQ (readQ D) ξ ξ' κ = c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
    rintro ξ ⟨Ω, hΩ, N, hN, rfl⟩ ξ' ⟨Ω', hΩ', N', hN', rfl⟩
    obtain ⟨m, X, Y, hX, hY, hg⟩ := gram_leaf_jlevelW A M F κ' n (jbadToW_subset_leafW A M F hΩ)
      (jbadToW_subset_leafW A M F hΩ') hN hN'
    choose c hc using fun i => leaf_factor A M F κ' (noMal_leafBad A M F hΩ)
      (noMal_leafBad A M F hΩ') (hX i) (hY i)
    refine ⟨∑ i, c i, fun κ hκ => ?_⟩
    rw [sum_mul]
    exact (hg tT tT κ).trans (sum_congr rfl fun i _ => hc i κ hκ)
  obtain ⟨a, ha⟩ := factor_of_gram_on (readQ D) {κ | fac A M F κ = fac A M F κ'} hS hv
  exact ⟨a, fun κ hκ => (ha κ hκ).trans (mul_comm _ _)⟩

end Factor

end QHam

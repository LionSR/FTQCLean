/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryControl
import FTQCLean.FT.Universal.Adaptive.CompLaw
import FTQCLean.FT.MeasurementFree.General.MeasuredWord
import FTQCLean.Quantum.Channel.QubitUnitaryChannels
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement

/-!
# Adaptive Clifford + `T` words as circuits with magic slots

Gottesman, Definition 10.1 and Section 13.2. An adaptive word (`CRec.ALetter`) is a list of gates
`H`, `T`, `T†`, `CNOT`, of `Z` measurements into record slots and of phase gates `S` that act when a
function of the records is true. Here it becomes a word of `H`, `S`, `T`, `CNOT` with a controller
(`BS5Fac.ctlF`) on the register and one more qubit for every record slot: a measurement is a `CNOT`
onto the qubit of its slot, which is measured next, and a phase gate whose condition is false
becomes the identity with the locations of `S`.

## Main definitions

* `BS5Fac.exT`: the adaptive word without `T†`, from `T† = S³ T` up to a phase.
* `BS5Fac.ctG`, `BS5Fac.wt`: the gates and the measurement times of an adaptive word.
* `BS5Fac.adaptF`: the circuit with magic slots of an adaptive word.

## Main statements

* `BS5Fac.ctl_ctG`: the gates depend on earlier outcomes only, and no gate acts after a measurement.
* `BS5Fac.sum_norm_word_ctG`: the outcome distribution of the word with a controller is that of the
  adaptive word.
* `BS5Fac.wf_adaptF`, `BS5Fac.tol_adaptF`: **the circuit is well formed, and on exact magic states
  it has the outcome distribution of the adaptive word.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.2 and 13.4.
-/

open Finset Matrix
open CRec (ALetter BStep bStep brRun brLaw SlotsInj awLaw wordB)
open MagicRealize (RGate)
open BS5Compile (CTGate word wv sD tD)

namespace BS5Fac

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] {k : ℕ}

/-! ### Gates on a part of the register -/

/-- A one-qubit gate on the first part of a register acts for fixed values of the second part. -/
theorem onSite_inl_mulVec (q : ι) (K : Matrix F2 F2 ℂ) (v : (ι ⊕ R → F2) → ℂ) (ρ : R → F2) :
    (fun x => (Qubit.onSite (.inl q : ι ⊕ R) K *ᵥ v) (Sum.elim x ρ)) =
      Qubit.onSite q K *ᵥ fun x => v (Sum.elim x ρ) := by
  funext x
  simp only [Qubit.onSite_mulVec, Sum.elim_inl, Sum.update_elim_inl]

/-- A `CNOT` on the first part of a register acts for fixed values of the second part. -/
theorem cnot_inl_mulVec {a b : ι} (h : a ≠ b) (v : (ι ⊕ R → F2) → ℂ) (ρ : R → F2) :
    (fun x => (Clifford.cnot (.inl a : ι ⊕ R) (.inl b) *ᵥ v) (Sum.elim x ρ)) =
      Clifford.cnot a b *ᵥ fun x => v (Sum.elim x ρ) := by
  funext x
  rw [AncillaMeas.cnot_mulVec_apply h,
    AncillaMeas.cnot_mulVec_apply (fun e => h (Sum.inl_injective e))]
  congr 1
  funext j
  rcases j with j | s
  · simp [Pi.single_apply]
  · simp

/-- **A rotation about the `Z` axis** is `diag(1, e^{2iθ})` up to a phase. -/
theorem exists_rot_eq_smul (θ : ℝ) (q : ι) : ∃ z : ℂ, ‖z‖ = 1 ∧
    Clifford.rot θ q = z • Qubit.onSite q (Matrix.diagonal fun a : F2 =>
      if a = 0 then 1 else Complex.exp (2 * θ * Complex.I)) := by
  refine ⟨Complex.exp (-(θ * Complex.I)), ?_, ?_⟩
  · rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  · rw [Clifford.rot, QubitUnitary.rot_eq_smul, Universality.onSite_smul]

/-- **The gate `T`** is `diag(1, e^{iπ/4})` up to a phase. -/
theorem exists_mat_t (q : ι) : ∃ z : ℂ, ‖z‖ = 1 ∧
    (RGate.t q).mat = z • Qubit.onSite q (Matrix.diagonal tD) := by
  obtain ⟨z, hz, h⟩ := exists_rot_eq_smul (Real.pi / 8) q
  refine ⟨z, hz, h.trans ?_⟩
  have e : Complex.exp (2 * (Real.pi / 8 : ℝ) * Complex.I) = BS5Compile.om := by
    rw [BS5Compile.om]
    congr 1
    push_cast
    ring
  rw [e]
  rfl

/-- **The phase gate `S`** is `diag(1, i)` up to a phase. -/
theorem exists_sgate (q : ι) : ∃ z : ℂ, ‖z‖ = 1 ∧
    STower.sgate false q = z • Qubit.onSite q (Matrix.diagonal sD) := by
  obtain ⟨z, hz, h⟩ := exists_rot_eq_smul (Real.pi / 4) q
  refine ⟨z, hz, h.trans ?_⟩
  have e : Complex.exp (2 * (Real.pi / 4 : ℝ) * Complex.I) = Complex.I := by
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1
    push_cast
    ring
  rw [e]
  rfl

/-- **`T† = S³ T`** up to a sign. -/
theorem mat_tdg (q : ι) : (RGate.tdg q).mat = (-1 : ℂ) •
    (STower.sgate false q * (STower.sgate false q * (STower.sgate false q * (RGate.t q).mat))) := by
  have h : STower.sgate false q * (STower.sgate false q * (STower.sgate false q *
      (RGate.t q).mat)) = Clifford.rot (Real.pi + -(Real.pi / 8)) q := by
    change Clifford.rot _ q * (Clifford.rot _ q * (Clifford.rot _ q * Clifford.rot _ q)) = _
    rw [Clifford.rot_mul_rot, Clifford.rot_mul_rot, Clifford.rot_mul_rot]
    congr 1
    ring
  rw [h, ← Clifford.rot_mul_rot]
  have h1 : Clifford.rot Real.pi q = (-1 : ℂ) • 1 := by
    have e : Qubit.rot Real.pi = (-1 : ℂ) • 1 := by
      rw [QubitUnitary.rot_eq_smul, Complex.exp_two_pi_mul_I]
      simp only [ite_self, Matrix.diagonal_one]
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [Clifford.rot, e, Universality.onSite_smul, Qubit.onSite_one]
  rw [h1, Matrix.smul_mul, Matrix.one_mul, smul_smul, neg_one_mul, neg_neg, one_smul]
  rfl

/-! ### Words without `T†` -/

omit [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] in
/-- **A letter without `T†`**: `T†` is replaced by `T` and three phase gates `S`. -/
def exL : ALetter ι R → List (ALetter ι R)
  | .gate (.tdg q) => [.gate (.t q), .sc q fun _ => true, .sc q fun _ => true, .sc q fun _ => true]
  | a => [a]

/-- **The word without `T†`.** -/
def exT (l : List (ALetter ι R)) : List (ALetter ι R) := l.flatMap exL

omit [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] in
theorem length_exT_le (l : List (ALetter ι R)) : (exT l).length ≤ 4 * l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have h : (exL a).length ≤ 4 := by
      unfold exL
      split <;> simp
    rw [exT, List.flatMap_cons, List.length_append, List.length_cons]
    exact (add_le_add h ih).trans_eq (by ring)

omit [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] in
/-- The word without `T†` writes the same record slots. -/
theorem filterMap_slot_exT (l : List (ALetter ι R)) :
    (exT l).filterMap ALetter.slot = l.filterMap ALetter.slot := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : (exL a).filterMap ALetter.slot = [a].filterMap ALetter.slot := by
      unfold exL
      split <;> rfl
    rw [exT, List.flatMap_cons, List.filterMap_append, h, ← List.singleton_append (l := l),
      List.filterMap_append]
    exact congrArg _ ih

omit [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] in
theorem ne_tdg_of_mem_exT {l : List (ALetter ι R)} {a : ALetter ι R} (h : a ∈ exT l) (q : ι) :
    a ≠ .gate (.tdg q) := by
  obtain ⟨b, -, h⟩ := List.mem_flatMap.mp h
  unfold exL at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp
  · next hb =>
    rw [List.mem_singleton.mp h]
    exact hb q

omit [Fintype R] in
/-- The steps of a letter without `T†` are the step of the letter up to a phase. -/
theorem exists_foldl_exL (a : ALetter ι R) : ∃ z : ℂ, ‖z‖ = 1 ∧
    ∀ Ψ, ((exL a).map ALetter.toB).foldl (fun Ψ a => bStep a Ψ) Ψ = z • bStep a.toB Ψ := by
  unfold exL
  split
  · next q =>
    refine ⟨-1, by simp, fun Ψ => ?_⟩
    funext ρ
    have h : STower.sgate false q * (STower.sgate false q * (STower.sgate false q *
        (RGate.t q).mat)) = (-1 : ℂ) • (RGate.tdg q).mat := by
      rw [mat_tdg, smul_smul, neg_one_mul, neg_neg, one_smul]
    change STower.sgate false q *ᵥ (STower.sgate false q *ᵥ (STower.sgate false q *ᵥ
      ((RGate.t q).mat *ᵥ Ψ ρ))) = (-1 : ℂ) • ((RGate.tdg q).mat *ᵥ Ψ ρ)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, mul_assoc, h,
      Matrix.smul_mulVec]
  · exact ⟨1, norm_one, fun Ψ => (one_smul ℂ _).symm⟩

/-- **The word without `T†` has the branches of the word** up to a phase. -/
theorem exists_brRun_exT (l : List (ALetter ι R)) : ∃ z : ℂ, ‖z‖ = 1 ∧
    brRun ((exT l).map ALetter.toB) = z • brRun (l.map ALetter.toB) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨1, norm_one, (one_smul ℂ _).symm⟩
  | append_singleton l a ih =>
    obtain ⟨z, hz, h⟩ := ih
    obtain ⟨z', hz', h'⟩ := exists_foldl_exL a
    refine ⟨z' * z, by rw [norm_mul, hz, hz', one_mul], ?_⟩
    rw [exT, List.flatMap_append, List.flatMap_singleton, List.map_append, CRec.brRun_append, h',
      List.map_append, List.map_singleton, CRec.brRun_append_singleton]
    exact (congrArg (fun Ψ => z' • bStep a.toB Ψ) h).trans (by rw [CRec.bStep_smul, smul_smul])

/-- **The word without `T†` has the same outcome distribution.** -/
theorem awLaw_exT {Out : Type} [DecidableEq Out] (l : List (ALetter ι R))
    (rd : (ι → F2) → (R → F2) → Out) : awLaw (exT l).get rd = awLaw l.get rd := by
  obtain ⟨z, hz, h⟩ := exists_brRun_exT l
  rw [awLaw, awLaw, CRec.wordB_get, CRec.wordB_get]
  exact CRec.brLaw_eq_of_brRun_eq_smul rd hz h

/-! ### The gates and the measurement times of an adaptive word -/

section Word

variable (g : Fin k → ALetter ι R)

/-- **The measurement times**: the qubit of a record slot is measured after the letter that writes
the slot, the qubits of the register and the slots that no letter writes at the end. -/
noncomputable def wt : ι ⊕ R → ℕ
  | .inl _ => k
  | .inr s => if h : ∃ j, (g j).slot = some s then h.choose.val + 1 else k

/-- **The gates of an adaptive word** for the outcomes `u`: a measurement is a `CNOT` onto the qubit
of its slot, and a controlled phase gate is `S` or the identity. (`T†` does not occur in the words
to which this applies, `BS5Fac.exT`.) -/
noncomputable def ctG (u : ι ⊕ R → F2) (i : Fin k) : CTGate (ι ⊕ R) :=
  match g i with
  | .gate (.had q) => .had (.inl q)
  | .gate (.t q) => .tg (.inl q)
  | .gate (.tdg q) => .tg (.inl q)
  | .gate (.cx a b h) => .cx (.inl a) (.inl b) fun e => h (Sum.inl_injective e)
  | .meas q s => .cx (.inl q) (.inr s) Sum.inl_ne_inr
  | .sc q f => if f (fun s => if wt g (.inr s) ≤ i.val then u (.inr s) else 0) then .ph (.inl q)
      else .idl (.inl q)

variable {g}

omit [Fintype ι] [DecidableEq ι] [Fintype R] in
theorem wt_le (q : ι ⊕ R) : wt g q ≤ k := by
  rcases q with q | s
  · exact le_rfl
  · simp only [wt]
    split_ifs with h
    · exact h.choose.isLt
    · exact le_rfl

omit [Fintype ι] [DecidableEq ι] [Fintype R] in
theorem wt_of_slot (hg : SlotsInj g) {j : Fin k} {s : R} (h : (g j).slot = some s) :
    wt g (.inr s) = j.val + 1 := by
  have h' : ∃ j, (g j).slot = some s := ⟨j, h⟩
  simp only [wt, h', ↓reduceDIte]
  rw [hg _ _ s h'.choose_spec h]

omit [Fintype ι] [DecidableEq ι] [Fintype R] in
/-- **An adaptive word is a word with a controller**: the gates depend on earlier outcomes only, and
no gate acts after a measurement. -/
theorem ctl_ctG (hg : SlotsInj g) : Ctl (ctG g) (wt g) := by
  refine ⟨fun u u' i => ?_, wt_le, fun u u' i h => ?_, fun u q i hq j hj => ?_⟩
  · unfold ctG
    split <;> first | rfl | (split_ifs <;> rfl)
  · unfold ctG
    split <;> try rfl
    have e : (fun s => if wt g (.inr s) ≤ i.val then u (.inr s) else 0) =
        fun s => if wt g (.inr s) ≤ i.val then u' (.inr s) else 0 := funext fun s => by
      split_ifs with hs
      · exact h _ hs
      · rfl
    rw [e]
  · rcases q with q | s
    · exact absurd i.isLt (not_lt.mpr hq)
    · have hs : ∀ s', (g i).slot = some s' → s ≠ s' := fun s' h' e => by
        have := wt_of_slot hg h'
        subst e
        omega
      unfold ctG at hj
      split at hj
      case h_5 q' s' hgi =>
        have := hs s' (by rw [hgi]; rfl)
        fin_cases j <;> simp_all [CTGate.ops, CSSTower.Op.supp]
      case h_6 => split_ifs at hj <;> fin_cases j <;> simp [CTGate.ops, CSSTower.Op.supp] at hj
      all_goals fin_cases j <;> simp [CTGate.ops, CSSTower.Op.supp] at hj

variable (g) in
/-- **The branches after the first `n` letters.** -/
noncomputable def brN (n : ℕ) : (R → F2) → (ι → F2) → ℂ :=
  brRun (((List.finRange k).take n).map fun i => (g i).toB)

theorem brN_succ {n : ℕ} (hn : n < k) : brN g (n + 1) = bStep (g ⟨n, hn⟩).toB (brN g n) := by
  rw [brN, BS5Compile.take_finRange_succ hn, List.map_append, List.map_singleton,
    CRec.brRun_append_singleton]
  rfl

/-- A slot that is not written yet holds `0`. -/
theorem brN_eq_zero (hg : SlotsInj g) : ∀ n, n ≤ k → ∀ (ρ : R → F2) (s : R),
    n < wt g (.inr s) → ρ s ≠ 0 → brN g n ρ = 0
  | 0, _, ρ, s, _, hρ => funext fun x => ite_eq_right fun h => hρ (congrFun h.1 s)
  | n + 1, hn, ρ, s, hs, hρ => by
    have ih := brN_eq_zero hg n (Nat.le_of_succ_le hn)
    rw [brN_succ hn]
    cases hG : g ⟨n, hn⟩ with
    | gate a =>
      change _ *ᵥ brN g n ρ = 0
      rw [ih ρ s (by omega) hρ, Matrix.mulVec_zero]
    | sc q f =>
      change _ *ᵥ brN g n ρ = 0
      rw [ih ρ s (by omega) hρ, Matrix.mulVec_zero]
    | meas q s' =>
      have h1 : s ≠ s' := by
        rintro rfl
        rw [wt_of_slot hg (j := ⟨n, hn⟩) (by rw [hG]; rfl)] at hs
        exact lt_irrefl _ hs
      funext x
      change (if x q = ρ s' then brN g n (Function.update ρ s' 0) x else 0) = 0
      rw [ih _ s (by omega) (by rwa [Function.update_of_ne h1]), Pi.zero_apply, ite_self]

theorem wv_succ_ctG (u : ι ⊕ R → F2) {n : ℕ} (hn : n < k) (ψ : (ι ⊕ R → F2) → ℂ) :
    wv (ctG g u) (n + 1) ψ = (ctG g u ⟨n, hn⟩).mat *ᵥ wv (ctG g u) n ψ := by
  rw [wv, BS5Compile.take_finRange_succ hn, List.foldl_append]
  rfl

/-- **The word with a controller follows the branches of the adaptive word**: for the outcomes `u`,
on the values `ρ` of the slots that agree with `u` at the slots written so far, the word of the
outcomes `u` has the amplitudes of the branch `ρ`, up to a phase. -/
theorem exists_wv_ctG (hg : SlotsInj g) (hd : ∀ i q, g i ≠ .gate (.tdg q)) (u : ι ⊕ R → F2) :
    ∀ n, n ≤ k → ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ρ : R → F2, (∀ s, wt g (.inr s) ≤ n → ρ s = u (.inr s)) →
      (fun x => wv (ctG g u) n (Pi.single 0 1) (Sum.elim x ρ)) = c • brN g n ρ
  | 0, _ => by
    refine ⟨1, norm_one, fun ρ _ => funext fun x => ?_⟩
    rw [one_smul]
    change (Pi.single 0 1 : (ι ⊕ R → F2) → ℂ) (Sum.elim x ρ) = if ρ = 0 ∧ x = 0 then 1 else 0
    rw [Pi.single_apply]
    refine if_congr ⟨fun h => ⟨funext fun s => congrFun h (.inr s), funext fun q =>
      congrFun h (.inl q)⟩, ?_⟩ rfl rfl
    rintro ⟨rfl, rfl⟩
    funext q
    rcases q with q | q <;> rfl
  | n + 1, hn => by
    obtain ⟨c, hc, ih⟩ := exists_wv_ctG hg hd u n (Nat.le_of_succ_le hn)
    simp only [wv_succ_ctG u hn, brN_succ hn]
    -- a gate `K` on a qubit of the register
    have key : ∀ (q : ι) (K : Matrix F2 F2 ℂ) (M : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ) (z : ℂ),
        ‖z‖ = 1 → (ctG g u ⟨n, hn⟩).mat = Qubit.onSite (.inl q) K →
        (∀ ρ, (∀ s, wt g (.inr s) ≤ n → ρ s = u (.inr s)) → brN g n ρ ≠ 0 →
          M ρ = z • Qubit.onSite q K) → ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ρ : R → F2,
            (∀ s, wt g (.inr s) ≤ n + 1 → ρ s = u (.inr s)) →
              (fun x => ((ctG g u ⟨n, hn⟩).mat *ᵥ wv (ctG g u) n (Pi.single 0 1)) (Sum.elim x ρ)) =
                c • (M ρ *ᵥ brN g n ρ) := by
      intro q K M z hz h1 h2
      refine ⟨c * z⁻¹, by rw [norm_mul, hc, norm_inv, hz, inv_one, one_mul], fun ρ hρ => ?_⟩
      have hρ' : ∀ s, wt g (.inr s) ≤ n → ρ s = u (.inr s) := fun s hs => hρ s (by omega)
      have hz0 : z ≠ 0 := fun h => by simp [h] at hz
      rw [h1, onSite_inl_mulVec, ih ρ hρ', Matrix.mulVec_smul]
      by_cases h0 : brN g n ρ = 0
      · rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero, smul_zero]
      · rw [h2 ρ hρ' h0, Matrix.smul_mulVec, smul_smul, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
    -- the records on a branch that is not zero
    have hrec : ∀ ρ, (∀ s, wt g (.inr s) ≤ n → ρ s = u (.inr s)) → brN g n ρ ≠ 0 →
        (fun s => if wt g (.inr s) ≤ n then u (.inr s) else 0) = ρ := fun ρ hρ h0 => by
      funext s
      split_ifs with hs
      · exact (hρ s hs).symm
      · by_contra h
        exact h0 (brN_eq_zero hg n (Nat.le_of_succ_le hn) ρ s (not_le.mp hs) (Ne.symm h))
    cases hG : g ⟨n, hn⟩ with
    | gate a =>
      cases a with
      | had q =>
        exact key q BS5Compile.hM (fun _ => (RGate.had q).mat) 1 norm_one
          (by simp only [ctG, hG]; rfl) fun _ _ _ => (one_smul ℂ _).symm
      | t q =>
        obtain ⟨z, hz, h⟩ := exists_mat_t q
        exact key q _ (fun _ => (RGate.t q).mat) z hz (by simp only [ctG, hG]; rfl) fun _ _ _ => h
      | tdg q => exact absurd hG (hd _ q)
      | cx a b hab =>
        refine ⟨c, hc, fun ρ hρ => ?_⟩
        have h1 : (ctG g u ⟨n, hn⟩).mat = Clifford.cnot (.inl a) (.inl b) := by
          simp only [ctG, hG]
          rfl
        rw [h1, cnot_inl_mulVec hab, ih ρ fun s hs => hρ s (by omega), Matrix.mulVec_smul]
        rfl
    | sc q f =>
      by_cases hf : f (fun s => if wt g (.inr s) ≤ n then u (.inr s) else 0) = true
      · obtain ⟨z, hz, h⟩ := exists_sgate q
        refine key q _ (fun ρ => if f ρ then STower.sgate false q else 1) z hz
          (by simp only [ctG, hG, hf, ↓reduceIte]; rfl) fun ρ hρ h0 => ?_
        rw [← hrec ρ hρ h0, hf]
        exact h
      · refine key q 1 (fun ρ => if f ρ then STower.sgate false q else 1) 1 norm_one
          (by simp only [ctG, hG, hf]; exact (Qubit.onSite_one _).symm) fun ρ hρ h0 => ?_
        rw [← hrec ρ hρ h0, ite_eq_right hf, Qubit.onSite_one, one_smul]
    | meas q s =>
      refine ⟨c, hc, fun ρ hρ => ?_⟩
      have h1 : (ctG g u ⟨n, hn⟩).mat = Clifford.cnot (.inl q) (.inr s) := by
        simp only [ctG, hG]
        rfl
      have hs : wt g (.inr s) = n + 1 := wt_of_slot hg (j := ⟨n, hn⟩) (by rw [hG]; rfl)
      funext x
      have e : Sum.elim x ρ + Pi.single (.inr s) (x q) =
          Sum.elim x (Function.update ρ s (ρ s + x q)) := by
        funext j
        rcases j with j | s'
        · simp
        · by_cases h : s' = s
          · subst h
            simp
          · simp [h]
      have h2 := congrFun (ih (Function.update ρ s (ρ s + x q)) fun s' hs' => by
        have h : s' ≠ s := by
          rintro rfl
          omega
        rw [Function.update_of_ne h]
        exact hρ s' (by omega)) x
      rw [h1, AncillaMeas.cnot_mulVec_apply Sum.inl_ne_inr, Sum.elim_inl, e, h2]
      change c * brN g n _ x = c * if x q = ρ s then brN g n (Function.update ρ s 0) x else 0
      split_ifs with hx
      · rw [hx, CharTwo.add_self_eq_zero]
      · rw [brN_eq_zero hg n (Nat.le_of_succ_le hn) _ s (by omega), Pi.zero_apply]
        rw [Function.update_self]
        exact fun h => hx (CharTwo.add_eq_zero.mp h).symm

/-- **The outcome distribution of the word with a controller is that of the adaptive word.** -/
theorem sum_norm_word_ctG {Out : Type} [DecidableEq Out] (hg : SlotsInj g)
    (hd : ∀ i q, g i ≠ .gate (.tdg q)) (rd : (ι → F2) → (R → F2) → Out) (o : Out) :
    (∑ u : ι ⊕ R → F2, if rd (fun q => u (.inl q)) (fun s => u (.inr s)) = o then
      ‖word (ctG g u) (Pi.single 0 1) u‖ ^ 2 else 0) = awLaw g rd o := by
  have h : ∀ u, ‖word (ctG g u) (Pi.single 0 1) u‖ =
      ‖brRun (wordB g) (fun s => u (.inr s)) fun q => u (.inl q)‖ := fun u => by
    obtain ⟨c, hc, h⟩ := exists_wv_ctG hg hd u k le_rfl
    have h1 := congrFun (h (fun s => u (.inr s)) fun _ _ => rfl) fun q => u (.inl q)
    have h2 : Sum.elim (fun q => u (.inl q)) (fun s => u (.inr s)) = u := Sum.elim_comp_inl_inr u
    rw [h2, BS5Compile.wv_k, brN, List.take_of_length_le (by simp)] at h1
    rw [h1, Pi.smul_apply, norm_smul, hc, one_mul]
    rfl
  simp only [h]
  rw [awLaw, brLaw, Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι R F2) _ _ fun u => rfl

end Word

/-! ### The circuit of an adaptive word -/

section Circuit

variable {Out : Type}

/-- **The circuit with magic slots of an adaptive word** `l` with the readout `rd` of the final
measurement of the register and of the records. -/
noncomputable def adaptF (l : List (ALetter ι R)) (rd : (ι → F2) → (R → F2) → Out) : FCirc Out :=
  ctlF (ctG (exT l).get) (wt (exT l).get) fun u => rd (fun q => u (.inl q)) fun s => u (.inr s)

variable {l : List (ALetter ι R)} (hl : (l.filterMap ALetter.slot).Nodup)
  (rd : (ι → F2) → (R → F2) → Out)

include hl

omit [Fintype ι] [DecidableEq ι] [Fintype R] in
/-- The gates and the measurement times of the word without `T†` are those of a word with a
controller. -/
theorem ctl_exT : Ctl (ctG (exT l).get) (wt (exT l).get) :=
  ctl_ctG (CRec.slotsInj_get (by rwa [filterMap_slot_exT]))

/-- The circuit is well formed. -/
theorem wf_adaptF : (adaptF l rd).WF := wf_ctlF (ctl_exT hl) _

/-- **The circuit on exact magic states has the outcome distribution of the adaptive word.** -/
theorem tol_adaptF [DecidableEq Out] : (adaptF l rd).Tol (fun B => B = ∅) (awLaw l.get rd) := by
  have h := tol_ctlF (ctl_exT hl) fun u => rd (fun q => u (.inl q)) fun s => u (.inr s)
  have e : (fun x => ∑ u, if rd (fun q => u (.inl q)) (fun s => u (.inr s)) = x then
      ‖word (ctG (exT l).get u) (Pi.single 0 1) u‖ ^ 2 else 0) = awLaw l.get rd :=
        funext fun o => by
    rw [sum_norm_word_ctG (CRec.slotsInj_get (by rwa [filterMap_slot_exT]))
      (fun i q => ne_tdg_of_mem_exT (List.get_mem _ i) q), awLaw_exT]
  rw [← e]
  exact h

end Circuit

end BS5Fac

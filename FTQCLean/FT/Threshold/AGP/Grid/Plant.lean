/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.CSSMagic
import FTQCLean.FT.Threshold.AGP.Grid.Arrive
import FTQCLean.FT.Tower.CSS.Inputs.Born
import FTQCLean.FT.Tower.CSS.Inputs.Lift

/-!
# Arriving states are preparations

The levels of the simulation of a universal circuit have magic states in their register from the
start, and wait locations at which these states arrive (`AGP.Grid.arrC`). Their circuit in time
steps prepares a magic state when it arrives. This file compares the two, branch by branch and for
every pattern of Pauli faults: the state of the circuit with preparations, with the magic states
planted on the qubits that it has not used yet, is the state of the circuit with the magic states as
its input (`AGP.Grid.arun_eq`). The bases of the measurements are chosen on earlier outcomes; in
the circuit with preparations they are chosen on the record so far.

## Main definitions

* `AGP.Grid.locF`: the Kraus operators of a location whose preparations may prepare magic states,
  with a Pauli fault.
* `AGP.Grid.arun`: **the record and the state of a branch of the circuit with preparations.**
* `AGP.Grid.plantM`: the operator that plants states on qubits in `|0⟩`.
* `AGP.Grid.magSt`: the product of the arriving states, and `|0⟩` on the other qubits.

## Main statements

* `AGP.Grid.arun_eq`: the states and the records of the two circuits after every location.
* `AGP.Grid.arun_prog`: **at the end the two circuits have the same records and states.**
* `AGP.Grid.magSt_extend`, `AGP.Grid.loadM_magSt`: the arriving states in a larger register.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.2 and 13.4.
-/

open Finset Matrix

namespace CSSInput

open CSSTower

variable {Out : Type} {C : Circuit Out} {bas : (C.L → Bool) → C.L → Bool} {rk : C.L → ℕ}

/-- **The basis of a location on the record so far** is the basis on the whole record. -/
theorem bas_qrec_prefix (hc : CausalB C bas rk) (F : C.L → Fault) (ω : C.L → Bool)
    {P P' : List (C.L × Op C.Q)} {x : C.L × Op C.Q} (h : C.prog = P ++ x :: P') :
    bas (qrec (bas (rs bas F ω)) F P ω) x.1 = bas (rs bas F ω) x.1 := by
  refine hc.bas _ _ _ fun j hj => ?_
  have h1 := congrFun (rs_spec hc F ω) j
  rw [h] at h1
  refine (HilbertMB.MemTower.qrec_append_of_notMem _ F P _ ω fun hj' => ?_).symm.trans h1
  have h2 := hc.sorted
  rw [h] at h2
  have h3 := (List.pairwise_cons.mp (List.pairwise_append.mp h2).2.1).1
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj'
  rcases List.mem_cons.mp hy with rfl | hy
  · exact lt_irrefl _ hj
  · exact absurd hj (Nat.not_lt.mpr (h3 y hy))

end CSSInput

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk wend WPre wpost Fault kraus kprod qrec qupd flipOf faultX faultZ
  pmat toF toF_apply)
open HilbertMB HilbertMB.Kit MInj BlockCode

/-! ### The states planted on unused qubits -/

section Plant

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The operator that plants the states `ν q` on the qubits `q ∈ S` in `|0⟩`**: the product of
the operators `|ν q⟩⟨0|`. -/
noncomputable def plantM (ν : Q → F2 → ℂ) (S : Finset Q) : Matrix (Q → F2) (Q → F2) ℂ :=
  piKron fun q => if q ∈ S then vecMulVec (ν q) (Pi.single 0 1) else 1

variable {ν : Q → F2 → ℂ} {S : Finset Q}

theorem prepM_eq_place1 (ν : F2 → ℂ) (q : Q) (m : Bool) :
    prepM ν q m = place1 q (vecMulVec ν (Pi.single (F2.ofBool m) 1)) := by
  ext x y
  rw [place1, piKron_update_apply, prepM, Matrix.of_apply, vecMulVec_apply, Pi.single_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, mul_ite, mul_one,
    mul_zero, mem_compl, mem_singleton]
  by_cases h1 : y q = F2.ofBool m <;> simp [h1]

theorem plantM_empty : plantM ν ∅ = 1 := by
  rw [plantM]
  simp [piKron_one]

theorem plantM_insert {q : Q} (hq : q ∉ S) :
    plantM ν (insert q S) = plantM ν S * prepM (ν q) q false := by
  rw [prepM_eq_place1, place1, plantM, plantM, piKron_mul]
  refine congrArg piKron (funext fun i => ?_)
  by_cases hi : i = q
  · subst hi
    simp [hq, F2.ofBool]
  · simp [hi]

/-- Operators on other qubits commute with the planting of the states. -/
theorem mul_plantM {K : Matrix (Q → F2) (Q → F2) ℂ} {T : Finset Q}
    (hK : Matrix.IsSupportedOn (X := fun _ : Q => F2) K T) (h : Disjoint T S) :
    K * plantM ν S = plantM ν S * K := by
  have h1 : Matrix.IsSupportedOn (X := fun _ : Q => F2) (plantM ν S) S :=
    Matrix.isSupportedOn_piKron_ite S _
  exact ManyBody.commute_of_mem_supportedOperators_of_disjoint hK h1 h

/-- **The magic states** `μ`, and `|0⟩` on the other qubits. -/
noncomputable def magSt (μ : Q → Option Bool) (x : Q → F2) : ℂ := ∏ q, magV (μ q) (x q)

omit [DecidableEq Q] in
/-- **The arriving states along an injection**: those of `μ` on the qubits `ι q`, and `|0⟩` on the
other qubits. -/
theorem magSt_extend {Q' : Type} [Fintype Q'] {ι : Q → Q'} (hι : Function.Injective ι)
    (μ : Q → Option Bool) (x : Q' → F2) [Decidable (∀ q', q' ∉ Set.range ι → x q' = 0)] :
    magSt (Function.extend ι μ fun _ => none) x =
      (∏ q, magV (μ q) (x (ι q))) * if ∀ q', q' ∉ Set.range ι → x q' = 0 then 1 else 0 := by
  have := Classical.decEq Q'
  have h1 : ∏ q' ∈ univ.image ι, magV (Function.extend ι μ (fun _ => none) q') (x q') =
      ∏ q, magV (μ q) (x (ι q)) := by
    rw [Finset.prod_image fun _ _ _ _ h => hι h]
    exact Finset.prod_congr rfl fun q _ => by rw [hι.extend_apply]
  have h2 : ∏ q' ∈ (univ.image ι)ᶜ, magV (Function.extend ι μ (fun _ => none) q') (x q') =
      if ∀ q', q' ∉ Set.range ι → x q' = 0 then 1 else 0 := by
    have h3 : ∀ q' ∈ (univ.image ι)ᶜ, magV (Function.extend ι μ (fun _ => none) q') (x q') =
        if x q' = 0 then 1 else 0 := fun q' hq' => by
      rw [Function.extend_apply' _ _ _ (by simpa using hq'), magV, Pi.single_apply]
    rw [Finset.prod_congr rfl h3]
    refine Finset.prod_ite_zero.trans ?_
    rw [Finset.prod_const_one]
    by_cases h : ∀ q', q' ∉ Set.range ι → x q' = 0
    · rw [ite_eq_left h, ite_eq_left (by simpa using h)]
    · rw [ite_eq_right h, ite_eq_right (by simpa using h)]
  rw [magSt, ← Finset.prod_mul_prod_compl (univ.image ι), h1, h2]

omit [DecidableEq Q] in
/-- The arriving states loaded into a larger register. -/
theorem loadM_magSt {Q' : Type} [Fintype Q'] [DecidableEq Q'] {ι : Q → Q'}
    (hι : Function.Injective ι) (μ : Q → Option Bool) :
    CSSInput.loadM ι (vecMulVec (magSt μ) (star (magSt μ))) =
      vecMulVec (magSt (Function.extend ι μ fun _ => none))
        (star (magSt (Function.extend ι μ fun _ => none))) := by
  classical
  have h1 : ∀ U : Q' → F2, magSt (Function.extend ι μ fun _ => none) U =
      if CSSInput.offL ι U = 0 then magSt μ (U ∘ ι) else 0 := fun U => by
    rw [magSt_extend hι, mul_ite, mul_one, mul_zero]
    refine if_congr ?_ rfl rfl
    rw [funext_iff]
    refine forall_congr' fun q' => ?_
    simp only [CSSInput.offL, Set.mem_range, Pi.zero_apply, ite_eq_left_iff]
  ext U V
  change (if CSSInput.offL ι U = 0 ∧ CSSInput.offL ι V = 0 then
    vecMulVec (magSt μ) (star (magSt μ)) (U ∘ ι) (V ∘ ι) else 0) = _
  simp only [vecMulVec_apply, Pi.star_apply, h1]
  split_ifs <;> simp_all

/-- The arriving states, selected by `ar`, that have not arrived in the states `s` of the qubits. -/
def unused (ar : Q → Bool) (s : Q → QSt) : Finset Q :=
  univ.filter fun q => s q = none ∧ ar q = true

omit [DecidableEq Q] in
theorem mem_unused {ar : Q → Bool} {s : Q → QSt} {q : Q} :
    q ∈ unused ar s ↔ s q = none ∧ ar q = true := by
  simp [unused]

theorem plantM_unused_zero {μ : Q → Option Bool} {ar : Q → Bool}
    (h : ∀ q, (μ q).isSome = true → ar q = true) :
    plantM (fun q => magV (μ q)) (unused ar fun _ => none) *ᵥ Pi.single 0 1 = magSt μ := by
  funext x
  rw [mulVec_single_one, Matrix.col_apply, plantM, piKron_apply, magSt]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hq : ar q = true
  · simp [mem_unused, hq, vecMulVec_apply]
  · have h1 : μ q = none := by
      by_contra hn
      exact hq (h q (Option.isSome_iff_ne_none.mpr hn))
    simp [mem_unused, hq, h1, magV, Matrix.one_apply, Pi.single_apply]

end Plant

/-! ### The branches of the circuit with preparations -/

section Run

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]

/-- **The Kraus operators of a location whose preparations may prepare magic states**, with the
Pauli fault `f`. -/
noncomputable def locF (μ : Q → Option Bool) (b : Bool) (op : CSSTower.Op Q) (f : Fault)
    (m : Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  pmat (toF (faultX op f)) (toF (faultZ op f)) * locM μ b op m

/-- **The record and the state, not normalized, of the branch `ω`** of the circuit with the Pauli
faults `F` that prepares the magic states `μ` and chooses its bases on the record so far. -/
noncomputable def arun (μ : Q → Option Bool) (bas : (L → Bool) → L → Bool) (F : L → Fault)
    (P : List (L × CSSTower.Op Q)) (ω : L → Bool) : (L → Bool) × ((Q → F2) → ℂ) :=
  P.foldl (fun s x => (qupd x.1 x.2 (ω x.1 + flipOf (bas s.1 x.1) (F x.1)) s.1,
    locF μ (bas s.1 x.1) x.2 (F x.1) (ω x.1) *ᵥ s.2)) (0, Pi.single 0 1)

variable {μ : Q → Option Bool} {bas : (L → Bool) → L → Bool} {F : L → Fault}

theorem arun_snoc (P : List (L × CSSTower.Op Q)) (x : L × CSSTower.Op Q) (ω : L → Bool) :
    arun μ bas F (P ++ [x]) ω =
      (qupd x.1 x.2 (ω x.1 + flipOf (bas (arun μ bas F P ω).1 x.1) (F x.1)) (arun μ bas F P ω).1,
        locF μ (bas (arun μ bas F P ω).1 x.1) x.2 (F x.1) (ω x.1) *ᵥ (arun μ bas F P ω).2) := by
  rw [arun, List.foldl_append]
  rfl

theorem arun_update {P : List (L × CSSTower.Op Q)} {l : L} (hl : l ∉ P.map Prod.fst)
    (ω : L → Bool) (c : Bool) : arun μ bas F P (Function.update ω l c) = arun μ bas F P ω :=
  CSSTower.foldl_congr_mem (fun x hx _ => by
    rw [Function.update_of_ne (fun h => hl (by
      rw [← h]
      exact List.mem_map_of_mem hx) : x.1 ≠ l)]) _

omit [DecidableEq L] in
/-- A location that prepares no magic state is the location of the CSS circuit. -/
theorem locF_eq_kraus {op : CSSTower.Op Q} (h : ∀ q, op = .prep q → μ q = none) (b : Bool)
    (f : Fault) (m : Bool) : locF μ b op f m = kraus b op f m := by
  cases op with
  | prep q => rw [locF, locM_prep_none (h q rfl), kraus]
  | _ => rfl

omit [DecidableEq L] in
/-- A fault acts on the qubits of its location only. -/
theorem isSupportedOn_fault (op : CSSTower.Op Q) (f : Fault) :
    Matrix.IsSupportedOn (X := fun _ : Q => F2) (pmat (toF (faultX op f)) (toF (faultZ op f)))
      op.supp.toFinset := by
  refine Matrix.IsSupportedOn.mono
    (Pauli.isSupportedOn_toMatrix (⟨_, _, 0⟩ : Pauli Q)) fun q hq => ?_
  by_contra hn
  have h1 := fault_off (fun h => hn (List.mem_toFinset.mpr h)) f
  exact (GenPauli.mem_support.mp hq).elim
    (fun h2 => h2 ((toF_apply _ _).trans (by rw [h1.1, F2.ofBool_false])))
    fun h2 => h2 ((toF_apply _ _).trans (by rw [h1.2, F2.ofBool_false]))

omit [DecidableEq L] in
/-- A location acts on its qubits only. -/
theorem isSupportedOn_locF (b : Bool) (op : CSSTower.Op Q) (f : Fault) (m : Bool) :
    Matrix.IsSupportedOn (X := fun _ : Q => F2) (locF μ b op f m) op.supp.toFinset :=
  (isSupportedOn_fault op f).mul (isSupportedOn_locM _ _ _)

omit [DecidableEq L] in
theorem pauli_wait_eq (q : Q) (f : Fault) (b m : Bool) : kraus b (.wait q) f m =
    if m then 0 else pmat (toF (faultX (.prep q) f)) (toF (faultZ (.prep q) f)) := by
  cases m
  · exact Matrix.mul_one _
  · exact Matrix.mul_zero _

variable {σ : L → Sch}

omit [Fintype Q] [DecidableEq Q] in
/-- The record does not depend on the preparations at which states arrive. -/
theorem qrec_unp (β : L → Bool) (F : L → Fault) (P : List (L × CSSTower.Op Q)) (ω : L → Bool) :
    qrec β F (P.map fun x => (x.1, unp (σ x.1).1 x.2)) ω = qrec β F P ω := by
  rw [qrec, qrec, List.foldl_map]
  refine CSSTower.foldl_congr_mem (fun x _ r => ?_) _
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q =>
    change qupd l (if (σ l).1.isSome then _ else _) _ _ = _
    split_ifs <;> rfl
  | _ => rfl

omit [DecidableEq L] in
/-- **An arriving state is prepared**; an arriving `|0⟩` needs the basis `false`. -/
theorem locF_prep {q : Q} {b : Bool} (h : μ q = none → b = false) (f : Fault) (m : Bool) :
    locF μ b (.prep q) f m = pmat (toF (faultX (.prep q) f)) (toF (faultZ (.prep q) f)) *
      prepM (magV (μ q)) q m := by
  cases hc : μ q with
  | some c => rw [locF, locM_prep_some hc]
  | none =>
    rw [locF, locM_prep_none hc, h hc]
    refine congrArg _ ?_
    refine Matrix.ext_of_mulVec_single fun y => funext fun x => ?_
    simp only [CSSTower.baseKraus, Bool.false_eq_true, ↓reduceIte]
    rw [← Matrix.mulVec_mulVec, CSSTower.pmat_zero_mulVec_apply, MagicRealize.measZ_mulVec,
      CSSTower.toF_single, mulVec_single_one, Matrix.col_apply, Pi.single_apply, prepM,
      Matrix.of_apply, magV, Pi.single_apply,
      ← ite_and, ← ite_and]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · have h1 : x q = 0 := by simpa using h.1
      refine ⟨⟨?_, fun i hi => ?_⟩, h1⟩
      · rw [← h.2]
        simp [h1]
      · rw [← h.2]
        simp [hi]
    · refine ⟨by simp [h.2], funext fun i => ?_⟩
      by_cases hi : i = q
      · subst hi
        simp [h.2, h.1.1]
      · simp [hi, h.1.2 i hi]

/-- **The circuit with preparations and the circuit with arriving states after every location**: if
the bases chosen on the record so far are the bases `β`, the records are the same, and the state of
the circuit with the magic states as its input is that of the circuit with preparations with the
magic states planted on the qubits that it has not used; these are in `|0⟩`. -/
theorem arun_eq {ar : Q → Bool} (har : ∀ q, (μ q).isSome = true → ar q = true)
    (ω β : L → Bool) : ∀ P : List (L × CSSTower.Op Q), Walk σ (fun _ => none) P →
    (∀ l q, (l, CSSTower.Op.prep q) ∈ P → ((σ l).1.isSome = ar q) ∧
      (ar q = true → μ q = none → β l = false)) →
    (∀ P₁ x P₂, P = P₁ ++ x :: P₂ → bas (qrec β F P₁ ω) x.1 = β x.1) →
    (arun μ bas F P ω).1 = qrec β F P ω ∧
      kprod β F (P.map fun x => (x.1, unp (σ x.1).1 x.2)) ω *ᵥ magSt μ =
        plantM (fun q => magV (μ q)) (unused ar (wend σ (fun _ => none) P)) *ᵥ
          (arun μ bas F P ω).2 ∧
      ∀ q, wend σ (fun _ => none) P q = none → ∀ y, (arun μ bas F P ω).2 y ≠ 0 → y q = 0 := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    refine fun _ _ _ => ⟨rfl, ?_, fun q _ y hy => ?_⟩
    · exact (one_mulVec _).trans (plantM_unused_zero har).symm
    · by_contra hq
      refine hy ((Pi.single_apply _ _ _).trans (ite_eq_right fun h => hq ?_))
      rw [h]
      rfl
  | append_singleton P x ih =>
    intro hw hμ hb
    obtain ⟨hw1, hw2, -⟩ := CSSTower.walk_append.mp hw
    obtain ⟨h1, h2, h3⟩ := ih hw1 (fun l q h => hμ l q (List.mem_append_left _ h))
      fun P₁ y P₂ h => hb P₁ y (P₂ ++ [x]) (by rw [h]; simp)
    have h4 : bas (arun μ bas F P ω).1 x.1 = β x.1 := by
      rw [h1]
      exact hb P x [] rfl
    have hμx : ∀ q, x.2 = .prep q → ((σ x.1).1.isSome = ar q) ∧
        (ar q = true → μ q = none → β x.1 = false) :=
      fun q h => hμ x.1 q (List.mem_append_right _ (by rw [← h]; exact List.mem_singleton_self x))
    rw [arun_snoc, h4, CSSTower.wend_append, CSSTower.qrec_snoc, h1, List.map_append,
      List.map_singleton, CSSTower.kprod_snoc, ← mulVec_mulVec, h2]
    generalize (arun μ bas F P ω).2 = u at h3 ⊢
    change _ ∧ _ = plantM _ (unused ar (wpost (σ x.1) (wend σ (fun _ => none) P) x.2)) *ᵥ _ ∧
      ∀ q, wpost (σ x.1) (wend σ (fun _ => none) P) x.2 q = none → _
    generalize wend σ (fun _ => none) P = s at hw2 h3 ⊢
    generalize β x.1 = b at hμx ⊢
    generalize F x.1 = f
    generalize ω x.1 = m
    clear h1 h2 h4 hμ hb ih hw hw1
    obtain ⟨l, op⟩ := x
    have hsupp : ∀ q ∈ op.supp, wpost (σ l) s op q ≠ none := by
      intro q hq
      cases op with
      | cnot a c hac =>
        rcases List.mem_cons.mp hq with rfl | hq
        · simp [wpost, hac, live]
        · obtain rfl := List.mem_singleton.mp hq
          simp [wpost, live]
      | _ =>
        obtain rfl := List.mem_singleton.mp hq
        simp [wpost, live]
    have hnone : ∀ q, wpost (σ l) s op q = none → q ∉ op.supp ∧ s q = none := fun q hq =>
      have h5 : q ∉ op.supp := fun h => hsupp q h hq
      ⟨h5, (CSSTower.wpost_of_notMem h5).symm.trans hq⟩
    refine ⟨rfl, ?_, fun q hq x hx => ?_⟩
    swap
    · obtain ⟨h5, h6⟩ := hnone q hq
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ)
        (f := fun y => locF μ b op f m x y * u y) hx
      rw [show x q = y q from by
        by_contra hn
        exact (left_ne_zero_of_mul hy) ((isSupportedOn_locF b op f m).1 x y
          ⟨q, fun h => h5 (List.mem_toFinset.mp h), hn⟩)]
      exact h3 q h6 y (right_ne_zero_of_mul hy)
    by_cases ha : ∃ q, op = .prep q ∧ ar q = true
    · obtain ⟨q, rfl, hq⟩ := ha
      have hs : s q = none := hw2
      have hσ : (σ l).1.isSome = true := (hμx q rfl).1.trans hq
      have hS : unused ar s = insert q (unused ar (wpost (σ l) s (.prep q))) := by
        ext i
        rw [mem_insert, mem_unused, mem_unused]
        by_cases hi : i = q
        · subst hi
          simp [hs, hq]
        · simp [wpost, hi]
      have hqS : q ∉ unused ar (wpost (σ l) s (.prep q)) := by simp [mem_unused, wpost, live]
      have hk : kraus b (unp (σ l).1 (.prep q)) f m =
          if m then 0 else pmat (toF (faultX (.prep q) f)) (toF (faultZ (.prep q) f)) := by
        rw [unp, ite_eq_left hσ]
        exact pauli_wait_eq q f b m
      dsimp only
      rw [hk, locF_prep ((hμx q rfl).2 hq)]
      cases m with
      | false =>
        rw [hS, plantM_insert hqS, mulVec_mulVec, mulVec_mulVec]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Matrix.mul_assoc, mul_plantM (isSupportedOn_fault (.prep q) f) (by
          simpa [CSSTower.Op.supp] using hqS),
          Matrix.mul_assoc]
      | true =>
        have h5 : prepM (magV (μ q)) q true *ᵥ u = 0 := by
          funext x
          refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hy : u y = 0
          · rw [hy, mul_zero]
          · refine mul_eq_zero_of_left (ite_eq_right fun h => ?_) _
            have h6 := h3 q hs y hy
            rw [h.1] at h6
            exact absurd h6 (by decide)
        simp only [↓reduceIte, zero_mulVec]
        rw [← mulVec_mulVec, h5, mulVec_zero, mulVec_zero]
    · have har0 : ∀ q, op = .prep q → ar q = false := fun q h => by
        by_contra hn
        exact ha ⟨q, h, by simpa using hn⟩
      have hμ0 : ∀ q, op = .prep q → μ q = none := fun q h => by
        by_contra hn
        exact ha ⟨q, h, har q (Option.isSome_iff_ne_none.mpr hn)⟩
      have hunp : unp (σ l).1 op = op := by
        cases op with
        | prep q =>
          exact ite_eq_right (by rw [show (σ l).1.isSome = ar q from (hμx q rfl).1, har0 q rfl]
                                 simp)
        | _ => rfl
      have hS : unused ar (wpost (σ l) s op) = unused ar s := by
        ext i
        rw [mem_unused, mem_unused]
        by_cases hi : i ∈ op.supp
        · have h5 : s i ≠ none ∨ ar i = false := by
            cases op with
            | prep q =>
              obtain rfl := List.mem_singleton.mp hi
              exact .inr (har0 i rfl)
            | wait q =>
              obtain rfl := List.mem_singleton.mp hi
              exact .inl (by rw [show s i = _ from hw2]; simp [live])
            | meas q =>
              obtain rfl := List.mem_singleton.mp hi
              exact .inl (by rw [show s i = _ from hw2.2]; simp [live])
            | cnot a c hac =>
              rcases List.mem_cons.mp hi with rfl | hi
              · exact .inl (by rw [show s i = _ from hw2.2.1]; simp [live])
              · obtain rfl := List.mem_singleton.mp hi
                exact .inl (by rw [show s i = _ from hw2.2.2]; simp [live])
          rcases h5 with h5 | h5 <;> simp [hsupp i hi, h5]
        · rw [CSSTower.wpost_of_notMem hi]
      have hd : Disjoint op.supp.toFinset (unused ar s) := by
        rw [← hS, Finset.disjoint_left]
        intro i hi h5
        exact hsupp i (List.mem_toFinset.mp hi) (mem_unused.mp h5).1
      dsimp only
      rw [hunp, hS, ← locF_eq_kraus hμ0, mulVec_mulVec, mulVec_mulVec,
        mul_plantM (isSupportedOn_locF b op f m) hd]

end Run

/-- After its preparation a qubit has been used. -/
theorem wend_ne_none {Q L : Type} [DecidableEq Q] {σ : L → Sch} {q : Q} :
    ∀ (P : List (L × CSSTower.Op Q)) (s : Q → QSt),
      (s q ≠ none ∨ ∃ l, (l, CSSTower.Op.prep q) ∈ P) → wend σ s P q ≠ none
  | [], _, h => h.resolve_right (by simp)
  | (l, op) :: P, s, h => by
    refine wend_ne_none P _ ?_
    rcases h with h | ⟨l', h⟩
    · refine .inl ?_
      cases op with
      | cnot a c hac =>
        simp only [wpost, Function.update_apply]
        split_ifs <;> simp [live, h]
      | _ =>
        simp only [wpost, Function.update_apply]
        split_ifs <;> simp [live, h]
    · rcases List.mem_cons.mp h with h | h
      · cases h
        exact .inl (by simp [wpost, live])
      · exact .inr ⟨l', h⟩

/-- A qubit that has been used is not prepared. -/
theorem prep_notMem {Q L : Type} [DecidableEq Q] {σ : L → Sch} {q : Q} {l : L} :
    ∀ (P : List (L × CSSTower.Op Q)) (s : Q → QSt), Walk σ s P → s q ≠ none →
      (l, CSSTower.Op.prep q) ∉ P
  | [], _, _, _ => by simp
  | (l', op) :: P, s, hw, h => by
    intro hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm
      exact h hw.1
    · exact prep_notMem P _ hw.2 (wend_ne_none [(l', op)] s (.inl h)) hm

/-- **A qubit is prepared once.** -/
theorem prep_unique {Q L : Type} [DecidableEq Q] {σ : L → Sch} {q : Q} {l l' : L} :
    ∀ (P : List (L × CSSTower.Op Q)) (s : Q → QSt), Walk σ s P → (l, CSSTower.Op.prep q) ∈ P →
      (l', CSSTower.Op.prep q) ∈ P → l = l'
  | [], _, _, h, _ => by simp at h
  | (l₀, op) :: P, s, hw, h, h' => by
    have key : ∀ l l', (l, CSSTower.Op.prep q) = (l₀, op) → (l', CSSTower.Op.prep q) ∉ P :=
      fun l l' h1 => prep_notMem P _ hw.2 (by cases h1; simp [wpost, live])
    rcases List.mem_cons.mp h with h1 | h1 <;> rcases List.mem_cons.mp h' with h2 | h2
    · cases h1
      cases h2
      rfl
    · exact absurd h2 (key _ _ h1)
    · exact absurd h1 (key _ _ h2)
    · exact prep_unique P _ hw.2 h1 h2

section Circ

variable {Out : Type} {C : CSSTower.Circuit Out} {σ : C.L → Sch} {μ : C.Q → Option Bool}
  {bas : (C.L → Bool) → C.L → Bool} {rk : C.L → ℕ}

/-- **The circuit with preparations and the circuit with the magic states as its input have the same
records and the same states**, branch by branch and for every pattern of Pauli faults, if every
qubit with a magic state is prepared at an arrival. -/
theorem arun_prog (hw : Walk σ (fun _ => none) C.prog)
    (hμ : ∀ q, (μ q).isSome = true →
      ∃ l, (l, CSSTower.Op.prep q) ∈ C.prog ∧ (σ l).1.isSome = true)
    (hb : ∀ r l q, (l, CSSTower.Op.prep q) ∈ C.prog → (σ l).1.isSome = true → μ q = none →
      bas r l = false)
    (hc : CSSInput.CausalB (arrC C σ) bas rk) (F : C.L → Fault) (ω : C.L → Bool) :
    arun μ bas F C.prog ω = (CSSInput.rs (C := arrC C σ) bas F ω,
      kprod (bas (CSSInput.rs (C := arrC C σ) bas F ω)) F (arrC C σ).prog ω *ᵥ magSt μ) := by
  classical
  let ar : C.Q → Bool := fun q =>
    decide (∃ l, (l, CSSTower.Op.prep q) ∈ C.prog ∧ (σ l).1.isSome = true)
  have har : ∀ l q, (l, CSSTower.Op.prep q) ∈ C.prog → (σ l).1.isSome = ar q := by
    intro l q hl
    refine Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true ⟨l, hl, h⟩, fun h => ?_⟩
    obtain ⟨l', hl', h'⟩ := of_decide_eq_true h
    rwa [prep_unique _ _ hw hl hl']
  obtain ⟨h1, h2, -⟩ := arun_eq (σ := σ) (μ := μ) (bas := bas) (F := F) (ar := ar)
    (fun q hq => decide_eq_true (hμ q hq)) ω
    (bas (CSSInput.rs (C := arrC C σ) bas F ω)) C.prog hw
    (fun l q hl => ⟨har l q hl, fun h h' => hb _ l q hl ((har l q hl).trans h) h'⟩)
    fun P₁ x P₂ h => by
      have h3 := CSSInput.bas_qrec_prefix hc F ω (P := P₁.map fun x => (x.1, unp (σ x.1).1 x.2))
        (x := (x.1, unp (σ x.1).1 x.2)) (P' := P₂.map fun x => (x.1, unp (σ x.1).1 x.2)) (by
          change C.prog.map _ = _
          rw [h, List.map_append, List.map_cons])
      rwa [qrec_unp] at h3
  have hS : unused ar (wend σ (fun _ => none) C.prog) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun q _ h => by
      obtain ⟨l, hl, -⟩ := of_decide_eq_true h.2
      exact wend_ne_none _ _ (.inr ⟨l, hl⟩) h.1
  rw [hS, plantM_empty, one_mulVec] at h2
  refine Prod.ext (h1.trans ?_) h2.symm
  rw [← qrec_unp (σ := σ)]
  exact CSSInput.rs_spec hc F ω

end Circ

end Grid

end AGP

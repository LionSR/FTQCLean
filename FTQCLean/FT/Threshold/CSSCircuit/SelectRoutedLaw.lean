/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedFix

/-!
# The circuit with classical control realizes the circuit with selected attempts

The circuit with classical control `CSSTower.SelectCircuit.routedCM` of a circuit with selected
attempts `D` runs the locations of `D` on its qubits, with the records as its classical memory, and
at every switch exchanges the slot qubit with the qubit of the chosen attempt. This file proves
that with a pattern of Pauli faults it has the outcome distribution of `D` with these faults
(`CSSTower.SelectCircuit.out_pauliRouted`): a branch has the Born probability of the branch of
the circuit `D.fix c` at the choices `c` made on its record
(`CSSTower.SelectCircuit.routedProb_eq_branchProb`), whose Born rule is the two-bit simulation
(`CSSTower.Circuit.bornLaw_eq_lawOf`), and the records of `D` with the choices made on a record `r`
are those of `D.fix c`.

So the noisy circuit `D` is realized in the noise of Definition 14.1 on the circuit with classical
control (`CSSTower.SelectCircuit.realizedAlong_routedCM`): the adversary of the book, acting at
every faulty location on the qubits of the location and a persistent environment, with the qubits
of a switch chosen by the memory, is at least as strong as the Pauli faults of `D`.

The comparison needs one condition on the order of `D` beyond its shape
(`CSSTower.SelectCircuit.SwitchFirst`): after a choice, the qubit of an attempt is not used again
before the switch of its slot qubit. It holds for every level of the tower of the compiled
circuits (`AGP.Compile.switchFirst_towerSel`).

## What this does not give

The realization runs from the Pauli faults of `D` to the noise of Definition 14.1, so it carries a
bound proved for every realization of Definition 14.1 on the circuit with classical control down
to the Pauli faults, not the converse. The threshold of the compiled circuits for the noise of
Definition 14.1 needs, in addition, the argument for general faults at the level of Kraus
operators (`HilbertStrip.CMCircuit.ViewRealization.exists_kron_of_pauliBranch`) together with
decoders of the code, which are not supplied here.

## Main statements

* `CSSTower.Circuit.prepFirst_of_firstUse`: a circuit whose qubits begin with a preparation, or
  with a wait after which they are not used, acts on prepared qubits only.
* `CSSTower.SelectCircuit.out_pauliRouted`: **the outcome distribution of the circuit with
  classical control with a pattern of Pauli faults is that of the circuit with selected attempts.**
* `CSSTower.SelectCircuit.realizedAlong_routedCM`: **the noisy circuit with selected attempts is
  realized in the noise of Definition 14.1 on the circuit with classical control.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.2, 14.1; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.3.
-/

open Finset Matrix

namespace CSSTower

open BitTower HilbertStrip

/-! ### Circuits acting on prepared qubits -/

section Prep

variable {Q L : Type}

/-- **A criterion for acting on prepared qubits**: every qubit of a location that is neither a
preparation nor a wait is in `S` or prepared earlier. -/
theorem prepFirst_of_split {S : Set Q} {P : List (L × Op Q)}
    (h : ∀ A x B, P = A ++ x :: B → x.2.isPrep = false → (∀ a, x.2 ≠ .wait a) →
      ∀ q ∈ x.2.supp, q ∈ S ∪ prepSet A) : PrepFirst S P := by
  induction P generalizing S with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    have hP : ∀ S' : Set Q, S ∪ prepSet [(l, op)] ⊆ S' → PrepFirst S' P := fun S' hS' =>
      ih fun A y B e hp hw q hq => by
        rcases h ((l, op) :: A) y B (by rw [e, List.cons_append]) hp hw q hq with hq' | hq'
        · exact Or.inl (hS' (Or.inl hq'))
        · rcases mem_prepSet_cons hq' with he | he
          · exact Or.inl (hS' (Or.inr ⟨l, by rw [← he]; exact List.mem_singleton_self _⟩))
          · exact Or.inr he
    have h0 : op.isPrep = false → (∀ a, op ≠ .wait a) → ∀ q ∈ op.supp, q ∈ S :=
      fun hp hw q hq => by simpa [prepSet] using h [] (l, op) P rfl hp hw q hq
    cases op with
    | prep q =>
      refine hP _ fun r hr => ?_
      rcases hr with hr | ⟨l', hl'⟩
      · exact Set.mem_insert_of_mem _ hr
      · simp only [List.mem_singleton, Prod.mk.injEq, Op.prep.injEq] at hl'
        rw [hl'.2]
        exact Set.mem_insert _ _
    | cnot a b hab =>
      refine ⟨h0 rfl (fun _ e => by cases e) a (by simp [Op.supp]),
        h0 rfl (fun _ e => by cases e) b (by simp [Op.supp]), hP S fun r hr => ?_⟩
      rcases hr with hr | ⟨l', hl'⟩
      · exact hr
      · simp at hl'
    | meas q =>
      refine ⟨h0 rfl (fun _ e => by cases e) q (by simp [Op.supp]), hP S fun r hr => ?_⟩
      rcases hr with hr | ⟨l', hl'⟩
      · exact hr
      · simp at hl'
    | wait q =>
      refine hP S fun r hr => ?_
      rcases hr with hr | ⟨l', hl'⟩
      · exact hr
      · simp at hl'

end Prep

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **A circuit acts on prepared qubits** when the first location acting on a qubit prepares it
or is a wait with no link out of it. -/
theorem prepFirst_of_firstUse
    (h : ∀ q j, firstUse (skel C.prog) q = some j → C.isPrepAt j = false →
      (∃ a, (j, Op.wait a) ∈ C.prog) ∧ ∀ k : C.Link, k.val.1 ≠ j) :
    PrepFirst ∅ C.prog := by
  refine prepFirst_of_split fun A x B e hp hw q hq => Or.inr ?_
  have hx : x ∈ C.prog := by rw [e]; simp
  by_cases hA : ∀ z ∈ A, q ∉ z.2.supp
  · exfalso
    have hf : firstUse (skel C.prog) q = some x.1 := by
      rw [e]
      exact firstUse_skel_append_cons hA hq
    have e' : C.prog = A ++ (x.1, x.2) :: B := e
    have hpx : C.isPrepAt x.1 = false := by
      simp [Circuit.isPrepAt, Circuit.locProg_eq e', hp]
    obtain ⟨a, ha⟩ := (h q x.1 hf hpx).1
    exact hw a (congrArg Prod.snd (List.inj_on_of_nodup_map C.nodup hx ha rfl))
  · push Not at hA
    obtain ⟨z, hz, hqz⟩ := hA
    have hnone : firstUse (skel A) q ≠ none := fun hn =>
      firstUse_skel_eq_none_iff.mp hn z hz hqz
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hnone
    obtain ⟨A1, op, A2, hA12, hqop, hA1⟩ := exists_of_firstUse_skel hj
    have e' : C.prog = A1 ++ (j, op) :: (A2 ++ x :: B) := by rw [e, hA12]; simp
    have hfj : firstUse (skel C.prog) q = some j := by
      rw [e']
      exact firstUse_skel_append_cons hA1 hqop
    cases hpj : C.isPrepAt j with
    | true =>
      have hop : op.isPrep = true := by
        simpa [Circuit.isPrepAt, Circuit.locProg_eq e'] using hpj
      cases op with
      | prep q' =>
        rw [List.mem_singleton.mp hqop]
        exact ⟨j, by rw [hA12]; simp⟩
      | cnot => simp [Op.isPrep] at hop
      | meas => simp [Op.isPrep] at hop
      | wait => simp [Op.isPrep] at hop
    | false =>
      exfalso
      have hlink : IsLink (skel C.prog) (j, q) := by
        refine ⟨?_, ?_⟩
        · rw [outs_skel_of_split C.nodup e']
          exact hqop
        · rw [nextUse_skel_of_split C.nodup e', Option.isSome_iff_ne_none]
          exact fun hn => firstUse_skel_eq_none_iff.mp hn x (by simp) hq
      exact (h q j hfj hpj).2 ⟨(j, q), hlink⟩ rfl

end Circuit

/-- A renamed location keeps its record. -/
theorem qupd_map {Q L : Type} [DecidableEq L] {f : Q → Q}
    (hf : Function.Injective f) (l : L) (op : Op Q) (c : Bool) (r : L → Bool) :
    qupd l (op.map f hf) c r = qupd l op c r := by
  cases op <;> rfl

/-- Two functions of a tape taking a value on the same tapes have the same law there. -/
theorem lawOf_congr_eq {α Y : Type} [Fintype α] [DecidableEq α] [DecidableEq Y]
    {g g' : (α → Bool) → Y} {y : Y} (h : ∀ ω, g ω = y ↔ g' ω = y) : lawOf g y = lawOf g' y := by
  unfold lawOf
  rw [Finset.filter_congr fun ω _ => h ω]

/-- **The law of a function of an outcome.** -/
theorem sum_lawOf_comp {α Y Z : Type} [Fintype α] [DecidableEq α] [Fintype Y] [DecidableEq Y]
    [DecidableEq Z] (g : (α → Bool) → Y) (f : Y → Z) (o : Z) :
    ∑ y with f y = o, lawOf g y = lawOf (f ∘ g) o := by
  unfold lawOf
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (s := univ.filter fun ω => (f ∘ g) ω = o)
    (t := univ.filter fun y => f y = o) (by intro ω hω; simpa using hω)]
  refine Finset.sum_congr rfl fun y hy => ?_
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun h => ⟨by rw [h]; simpa using hy, h⟩, fun h => h.2⟩

/-! ### The circuit at the choices made on a record -/

namespace SelectCircuit

variable {Out : Type} {D : SelectCircuit Out} (c : Choice D.Q D.L)

/-- A location of the circuit at fixed choices is a location of `D`, renamed. -/
theorem exists_of_mem_fixAux {z : D.L × Op D.Q} {P : List (D.L × Op D.Q)}
    (hz : z ∈ D.fixAux c P) :
    ∃ y ∈ P, ∃ (f : D.Q → D.Q) (hf : Function.Injective f), z = (y.1, y.2.map f hf) := by
  induction P with
  | nil => exact absurd hz List.not_mem_nil
  | cons x P ih =>
    simp only [fixAux, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, _, _, rfl⟩
    · obtain ⟨y, hy, f, hf, e⟩ := ih hz
      exact ⟨y, List.mem_cons_of_mem _ hy, f, hf, e⟩

/-- **The circuit at fixed choices acts on prepared qubits.** -/
theorem prepFirst_fix (hS : D.IsSwitched) (hG : D.ChoiceGap) (hU : D.AttemptsUsed)
    (hPI : D.PrepInitOrSlot) : PrepFirst ∅ (D.fix c).prog := by
  refine (D.fix c).prepFirst_of_firstUse fun q j hj hp => ?_
  obtain ⟨j, rfl⟩ : ∃ j' : D.L, j' = j := ⟨j, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q' : D.Q, q' = q := ⟨q, rfl⟩
  rcases Bool.eq_false_or_eq_true (D.isPlaceholder j) with hph | hph
  · refine ⟨?_, (idle_fix c hS hG hph).2⟩
    change ∃ a : D.Q, (j, Op.wait a) ∈ D.fixAux c D.prog
    have hj' : firstUse (skel (D.fixAux c D.prog)) q = some j := hj
    obtain ⟨a, ha, -⟩ := exists_wait_of_isPlaceholder hS hph
    obtain ⟨A, op, B, e, -, -⟩ := exists_of_firstUse_skel hj'
    have hjE : (j, op) ∈ D.fixAux c D.prog := by
      rw [e]
      simp
    obtain ⟨y, hy, f, hf, hyz⟩ := exists_of_mem_fixAux c hjE
    have hy1 : y.1 = j := (congrArg Prod.fst hyz).symm
    have hya : y = (j, Op.wait a) := List.inj_on_of_nodup_map D.nodup hy ha hy1
    subst hya
    have hop : op = Op.wait (f a) := congrArg Prod.snd hyz
    refine ⟨f a, ?_⟩
    rw [e, ← hop]
    simp
  · have := isPrepAt_fix_of_firstUse c hS hG hU hPI hph q hj
    rw [hp] at this
    exact absurd this Bool.false_ne_true

/-- **The circuit at fixed choices has the records of `D`.** -/
theorem qrec_fixAux (F : D.L → Fault) (ω : D.L → Bool) (P : List (D.L × Op D.Q)) :
    qrec D.basis F (D.fixAux c P) ω = qrec D.basis F P ω := by
  unfold qrec
  generalize (0 : D.L → Bool) = r
  induction P generalizing r with
  | nil => rfl
  | cons x P ih =>
    simp only [fixAux, List.foldl_cons, qupd_map]
    exact ih _

variable (D) in
/-- The circuit at fixed choices, with its records as the outcome. -/
abbrev fixRec : Circuit (D.L → Bool) where
  Q := D.Q
  L := D.L
  prog := (D.fix c).prog
  nodup := (D.fix c).nodup
  complete := (D.fix c).complete
  basis := D.basis
  readout := id

/-- **The Born probability of a record at the choices made on it is its probability in the
two-bit simulation of `D`.** -/
theorem sum_branchProb_fix (hS : D.IsSwitched) (hC : D.ChecksBefore) (hG : D.ChoiceGap)
    (hU : D.AttemptsUsed) (hPI : D.PrepInitOrSlot) (F : D.L → Fault) (r : D.L → Bool) :
    ∑ ω with qrec D.basis F D.prog ω = r, (D.fix (D.choicesOn r)).branchProb F ω =
      lawOf (D.record F) r := by
  have hP : PrepFirst ∅ (D.fixRec (D.choicesOn r)).prog := prepFirst_fix _ hS hG hU hPI
  have h1 := congrFun ((D.fixRec (D.choicesOn r)).bornLaw_eq_lawOf hP F) r
  have h2 : (D.fixRec (D.choicesOn r)).bornLaw F r =
      ∑ ω with qrec D.basis F D.prog ω = r, (D.fix (D.choicesOn r)).branchProb F ω := by
    unfold Circuit.bornLaw Circuit.qrecord
    refine Finset.sum_congr (Finset.filter_congr fun ω _ => ?_) fun _ _ => rfl
    exact iff_of_eq (congrArg (· = r) (qrec_fixAux (D.choicesOn r) F ω D.prog))
  rw [← h2, h1]
  refine lawOf_congr_eq (α := D.L) fun τ => ?_
  change (D.fix (D.choicesOn r)).record F τ = r ↔ D.record F τ = r
  rw [← D.recordWith_eq_fix _ (moveShape hS hG)]
  constructor
  · intro hτ
    change D.recOf (D.run F τ) = r
    rw [D.run_eq_runWith_of_fix hC F τ r fun _ _ _ _ l _ => congrFun hτ l]
    exact hτ
  · intro hτ
    have e1 : D.record F τ = D.recordWith (D.choicesOn (D.record F τ)) F τ :=
      congrArg D.recOf (D.run_eq_runWith hC F τ)
    rw [hτ] at e1
    exact e1.symm

variable [DecidableEq Out]

/-- **The outcome distribution of the circuit with classical control with a pattern of Pauli faults
is that of the circuit with selected attempts with these faults**, when every switch comes before
the later uses of the attempts. -/
theorem out_pauliRouted (hS : D.IsSwitched) (hC : D.ChecksBefore) (hG : D.ChoiceGap)
    (hU : D.AttemptsUsed) (hPI : D.PrepInitOrSlot) (hW : D.SwitchFirst)
    (h2 : 2 ≤ D.prog.length) (F : D.L → Fault) :
    (D.pauliRouted h2 F).out = lawOf (D.outcome F) := by
  funext o
  rw [out_pauliRouted_eq]
  simp_rw [routedProb_eq_branchProb hS hC hG hW]
  rw [← Finset.sum_fiberwise_of_maps_to (g := qrec D.basis F D.prog)
    (s := univ.filter fun ω => D.readout (qrec D.basis F D.prog ω) = o)
    (t := univ.filter fun r => D.readout r = o) fun ω hω => by simpa using hω]
  rw [show lawOf (D.outcome F) o = lawOf (D.readout ∘ D.record F) o from rfl,
    ← sum_lawOf_comp]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← sum_branchProb_fix hS hC hG hU hPI F r, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun ω hω => ?_
  · ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; simpa using hr, h⟩⟩
  · rw [(Finset.mem_filter.mp hω).2]

variable [Fintype Out]

/-- **The noisy circuit with selected attempts is realized in the noise of Definition 14.1 on the
circuit with classical control**, with the locations in their order: a pattern of Pauli faults
has the outcome distribution of a realization that acts at the faulty locations on the qubits of
the location, of the chosen attempt at a switch, and of one persistent environment. -/
theorem realizedAlong_routedCM (hS : D.IsSwitched) (hC : D.ChecksBefore) (hG : D.ChoiceGap)
    (hU : D.AttemptsUsed) (hPI : D.PrepInitOrSlot) (hW : D.SwitchFirst)
    (h2 : 2 ≤ D.prog.length) :
    D.noisy.RealizedAlong ((D.routedCM h2).noisySharedM (D.routedBlk h2))
      (AGP.Grid.locEquiv (C := D.toCircuit) h2).toEmbedding ∅ := by
  rintro Φ ⟨F, hF⟩
  have hF' : ∀ j ∉ Φ.map (AGP.Grid.locEquiv (C := D.toCircuit) h2).toEmbedding,
      F (D.locAt h2 j).1 = 0 := fun j hj =>
    hF _ fun h => hj (mem_map.mpr ⟨_, h, AGP.Grid.locEquiv_apply h2 j⟩)
  exact ⟨_, ⟨⟨Unit, inferInstance, inferInstance⟩, ⟨D.pauliRouted h2 F,
    D.meets_pauliRouted h2 F hF'⟩⟩, Finset.subset_union_right,
    out_pauliRouted hS hC hG hU hPI hW h2 F⟩

/-- **The noisy circuit with selected attempts is realized in the noise of Definition 14.1 on the
circuit with classical control**, for a circuit of the shape of the simulation. -/
theorem realizedAlong_routedCM_of_isShaped {M : ℕ} (hD : D.IsShaped M) (hW : D.SwitchFirst)
    (h2 : 2 ≤ D.prog.length) :
    D.noisy.RealizedAlong ((D.routedCM h2).noisySharedM (D.routedBlk h2))
      (AGP.Grid.locEquiv (C := D.toCircuit) h2).toEmbedding ∅ :=
  realizedAlong_routedCM hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2.1 hW h2

end SelectCircuit

end CSSTower

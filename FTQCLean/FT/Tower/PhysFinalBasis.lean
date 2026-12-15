/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysJunctionCirc
import FTQCLean.Machine.Schedule

/-!
# Final read-outs in chosen bases

The engine of `SingleShotBlocks.Phys.Spec` reads every block after the last round in a fixed
basis `finalBasis`. Here the final bases are chosen on the record, block by block in an order of
ranks, and the Born rule stays normalized.

The final bases enter the run only through the bases of the final read-outs (`Spec.basis`) and
through the controller's read-outs; the chain, the codes, the schedule, the labels and the
program of the engine do not depend on them. The engine built with other final bases is
therefore the engine of `E` with the final read-outs relabelled (`Spec.bornLawI_circJ_withFinal`,
a definitional identity once the recursion on the rounds is unfolded).

The final read-outs are listed by block, not by rank, so the Born rule for causally chosen bases
(`CSSInput.sum_adaptive_recDistI`, which asks for a program sorted by rank) does not apply
directly. Measurements of distinct qubits commute, so the final read-outs may be reordered by
rank without changing the Kraus operators or the records.

## Main results

* `CSSInput.kraus_meas_comm`: Kraus operators of measurements of distinct qubits commute.
* `CSSInput.kprod_append_perm`, `CSSInput.qrec_append_perm`: a permutation of final
  measurements of distinct qubits changes neither the Kraus operator nor the record of a program.
* `CSSInput.sum_adaptive_recDistI_of_final`: the Born rule with causally chosen bases is
  normalized for a program whose final segment consists of measurements of distinct qubits, in
  any order, when only the final locations have positive rank.
* `SingleShotBlocks.Phys.Spec.withFinal`: the run with other final bases.
* `SingleShotBlocks.Phys.Spec.bornLawI_circJ_withFinal`: with other final bases the engine with
  the pairs as inputs is that of `E`, its locations read in the new bases.
* `SingleShotBlocks.Phys.Spec.sum_adaptive_recDistI_circJ`: for final bases chosen on the record,
  each from the record before the final read-outs and at the final read-outs of the blocks of
  smaller rank, the Born probabilities of the records of the engine sum to `Re tr ρ`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 6, l.441 (the
correction depends on the result of the logical Bell measurement).
-/

open Matrix Finset CSSTower CSSInput

namespace CSSInput

/-! ### Measurements of distinct qubits commute -/

section Commute

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A measurement acts on its qubit only**: every Kraus operator of a measurement of `q`, with
any basis, Pauli fault and outcome, is supported on `{q}`. -/
theorem isSupportedOn_kraus_meas (β : Bool) (q : Q) (f : Fault) (m : Bool) :
    ManyBody.IsSupportedOn (X := fun _ : Q => F2) (kraus β (.meas q) f m) {q} := by
  have hP : ManyBody.IsSupportedOn (X := fun _ : Q => F2)
      (pmat (toF (faultX (.meas q) f)) (toF (faultZ (.meas q) f))) {q} := by
    refine (Pauli.isSupportedOn_toMatrix _).mono fun i hi => ?_
    rw [Finset.mem_singleton]
    by_contra h
    simp [faultX, faultZ, h, toF] at hi
  have hM : ManyBody.IsSupportedOn (X := fun _ : Q => F2) (baseKraus β (.meas q) m) {q} := by
    cases β
    · simpa [baseKraus, GenPauli.support_Z] using Pauli.isSupportedOn_measProj (Pauli.Z q) (bf m)
    · simpa [baseKraus, GenPauli.support_X] using Pauli.isSupportedOn_measProj (Pauli.X q) (bf m)
  exact hP.mul hM

/-- **Measurements of distinct qubits commute**, whatever their bases, faults and outcomes. -/
theorem kraus_meas_comm {q q' : Q} (h : q ≠ q') (β β' : Bool) (f f' : Fault) (m m' : Bool) :
    kraus β (.meas q) f m * kraus β' (.meas q') f' m' =
      kraus β' (.meas q') f' m' * kraus β (.meas q) f m :=
  (isSupportedOn_kraus_meas β q f m).commute_of_disjoint (isSupportedOn_kraus_meas β' q' f' m')
    (Finset.disjoint_singleton.2 h)

end Commute

/-! ### Final measurements in causally chosen bases -/

section Final

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]

/-- **Measurements of distinct qubits, with distinct labels**: any two distinct locations of `M`
are measurements of distinct qubits with distinct labels. -/
def MeasDisjoint (M : List (L × Op Q)) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x.1 ≠ y.1 ∧ ∃ q q', x.2 = .meas q ∧ y.2 = .meas q' ∧ q ≠ q'

omit [DecidableEq L] in
/-- **Reordering final measurements of distinct qubits does not change the Kraus operator of a
branch.** -/
theorem kprod_append_perm (β : L → Bool) (F : L → Fault) (P : List (L × Op Q))
    {M M' : List (L × Op Q)} (hp : M.Perm M') (hM : MeasDisjoint M) (m : L → Bool) :
    kprod β F (P ++ M) m = kprod β F (P ++ M') m := by
  unfold kprod
  rw [List.foldl_append, List.foldl_append]
  refine hp.foldl_eq' (fun x hx y hy z => ?_) _
  by_cases hxy : x = y
  · rw [hxy]
  obtain ⟨-, q, q', hq, hq', hne⟩ := hM x hx y hy hxy
  obtain ⟨l, o⟩ := x
  obtain ⟨l', o'⟩ := y
  simp only at hq hq'
  subst hq hq'
  simp only [← Matrix.mul_assoc, kraus_meas_comm hne.symm]

omit [Fintype Q] [DecidableEq Q] in
/-- **Reordering final measurements with distinct labels does not change the record of a
branch.** -/
theorem qrec_append_perm (β : L → Bool) (F : L → Fault) (P : List (L × Op Q))
    {M M' : List (L × Op Q)} (hp : M.Perm M') (hM : MeasDisjoint M) (m : L → Bool) :
    qrec β F (P ++ M) m = qrec β F (P ++ M') m := by
  unfold qrec
  rw [List.foldl_append, List.foldl_append]
  refine hp.foldl_eq' (fun x hx y hy z => ?_) _
  by_cases hxy : x = y
  · rw [hxy]
  obtain ⟨hl, q, q', hq, hq', -⟩ := hM x hx y hy hxy
  obtain ⟨l, o⟩ := x
  obtain ⟨l', o'⟩ := y
  simp only at hq hq' hl
  subst hq hq'
  exact Function.update_comm hl _ _ _

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
/-- A list sorted by a predicate (no location with the predicate before one without) is its part
without the predicate followed by its part with the predicate. -/
theorem eq_filter_append_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Pairwise (fun x y => p x = true → p y = true) →
      l = l.filter (fun x => !p x) ++ l.filter p
  | [], _ => rfl
  | a :: t, h => by
    rw [List.pairwise_cons] at h
    have ih := eq_filter_append_filter p h.2
    by_cases ha : p a = true
    · have h1 : t.filter (fun x => !p x) = [] :=
        List.filter_eq_nil_iff.2 fun y hy => by simp [h.1 y hy ha]
      have h2 : t.filter p = t := List.filter_eq_self.2 fun y hy => h.1 y hy ha
      simp [ha, h1, h2]
    · simp only [Bool.not_eq_true] at ha
      simp only [List.filter_cons, ha, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact congrArg _ ih

end Final

section FinalCircuit

variable {Out : Type} (C : Circuit Out)

/-- **The Born rule with causal adaptive bases of final measurements is normalized.** Let the
locations of a circuit marked by `fin` come after all others and be measurements of distinct
qubits, and let the basis rule `bas` be causal for a rank `rk` that vanishes off the marked
locations: the basis of a location depends only on the records of the locations of smaller rank.
Then the Born probabilities of the records of `C` on the input `ρ`, each computed with the bases
chosen on that record, sum to `Re tr ρ`, for every Pauli fault pattern. The marked
measurements need not be sorted by rank: measurements of distinct qubits commute, and they are
read in the order of their ranks (`CSSInput.sum_adaptive_recDistI`). -/
theorem sum_adaptive_recDistI_of_final (fin : C.L → Bool)
    (hsort : C.prog.Pairwise fun x y => fin x.1 = true → fin y.1 = true)
    (hmeas : ∀ x ∈ C.prog, ∀ y ∈ C.prog, fin x.1 = true → fin y.1 = true → x ≠ y →
      ∃ q q', x.2 = .meas q ∧ y.2 = .meas q' ∧ q ≠ q')
    {bas : (C.L → Bool) → C.L → Bool} {rk : C.L → ℕ} (hrk : ∀ l, fin l = false → rk l = 0)
    (hbas : ∀ r r' s, (∀ j, rk j < rk s → r j = r' j) → bas r s = bas r' s)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) :
    ∑ r, recDistI (rebase C (bas r)) ρ F r = (trace ρ).re := by
  set P := C.prog.filter fun x => !fin x.1
  set M := C.prog.filter fun x => fin x.1
  have hsplit : C.prog = P ++ M := eq_filter_append_filter (fun x : C.L × Op C.Q => fin x.1) hsort
  have hM : MeasDisjoint M := by
    intro x hx y hy hxy
    have hx' := List.mem_filter.1 hx
    have hy' := List.mem_filter.1 hy
    refine ⟨fun hl => hxy (List.inj_on_of_nodup_map C.nodup hx'.1 hy'.1 hl), ?_⟩
    exact hmeas x hx'.1 y hy'.1 hx'.2 hy'.2 hxy
  let le : C.L × Op C.Q → C.L × Op C.Q → Bool := fun x y => decide (rk x.1 ≤ rk y.1)
  set M' := M.mergeSort le
  have hp : M.Perm M' := (List.mergeSort_perm M le).symm
  have hperm : C.prog.Perm (P ++ M') := hsplit ▸ hp.append_left P
  let C' : Circuit Out :=
    { Q := C.Q
      L := C.L
      prog := P ++ M'
      nodup := (hperm.map Prod.fst).nodup_iff.1 C.nodup
      complete := fun l => (hperm.map Prod.fst).mem_iff.1 (C.complete l)
      basis := C.basis
      readout := C.readout }
  have hP0 : ∀ x ∈ P, rk x.1 = 0 := fun x hx =>
    hrk _ (by simpa using (List.mem_filter.1 hx).2)
  have hc : CausalB C' bas rk := by
    refine ⟨?_, hbas⟩
    refine List.pairwise_append.2 ⟨?_, ?_, fun x hx y _ => by rw [hP0 x hx]; exact Nat.zero_le _⟩
    · exact List.Pairwise.imp_of_mem (R := fun _ _ => True)
        (fun hx hy _ => by rw [hP0 _ hx, hP0 _ hy]) (List.pairwise_of_forall fun _ _ => trivial)
    · exact (List.pairwise_mergeSort (le := le) (fun a b c hab hbc => by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢; omega)
        (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) M).imp
          fun h => by simpa [le] using h
  have key : ∀ (b : C.L → Bool) (r : C.L → Bool),
      recDistI (rebase C b) ρ F r = recDistI (rebase C' b) ρ F r := by
    intro b r
    unfold recDistI Circuit.qrecord Circuit.krausOf
    change (trace (∑ m, if qrec b F C.prog m = r then kprod b F C.prog m * ρ *
        (kprod b F C.prog m)ᴴ else 0)).re =
      (trace (∑ m, if qrec b F (P ++ M') m = r then kprod b F (P ++ M') m * ρ *
        (kprod b F (P ++ M') m)ᴴ else 0)).re
    simp only [hsplit, kprod_append_perm b F P hp hM, qrec_append_perm b F P hp hM]
  simp only [key]
  exact sum_adaptive_recDistI hc ρ F

end FinalCircuit

end CSSInput

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### The run with other final bases -/

/-- **The run `E` with the final bases `b`**: the same chain, pairs, codes, checks and schedule,
block `i` measured after the last round in the basis `b i`. -/
def withFinal (b : Fin B → Bool) : Spec B T Nt Ni Q CX CZ :=
  { E with finalBasis := b }

@[simp]
theorem finalBasis_withFinal (b : Fin B → Bool) : (E.withFinal b).finalBasis = b :=
  rfl

/-- **The rank of a label for a rule of final bases**: `0` for every label before the final
read-outs, `rk i + 1` for the final read-outs of block `i`. -/
def finalRank (rk : Fin B → ℕ) : E.Lab → ℕ
  | .inl (.inr (t, (i, _))) => if (t : ℕ) = T then rk i + 1 else 0
  | _ => 0

/-- The bases of the labels before the final read-outs do not depend on the final bases. -/
theorem basis_withFinal_of_ne (b : Fin B → Bool) {l : E.Lab}
    (hl : ∀ i q, l ≠ E.lR (Fin.last T) i q) : (E.withFinal b).basis l = E.basis l := by
  rcases l with (⟨t, i, x | x⟩ | ⟨t, i, q⟩) | (x | x | x | x)
  · rfl
  · rfl
  · by_cases ht : (t : ℕ) = T
    · exact absurd (by rw [show t = Fin.last T from Fin.ext ht]; rfl) (hl i q)
    · simp only [basis, ht, ↓reduceIte]
      rfl
  all_goals rfl

theorem finalRank_of_ne (rk : Fin B → ℕ) {l : E.Lab} (hl : ∀ i q, l ≠ E.lR (Fin.last T) i q) :
    E.finalRank rk l = 0 := by
  rcases l with (l | ⟨t, i, q⟩) | l
  · rfl
  · by_cases ht : (t : ℕ) = T
    · exact absurd (by rw [show t = Fin.last T from Fin.ext ht]; rfl) (hl i q)
    · simp only [finalRank, ht, ↓reduceIte]
  · rfl

theorem finalRank_lR_last (rk : Fin B → ℕ) (i : Fin B) (q : Q) :
    E.finalRank rk (E.lR (Fin.last T) i q) = rk i + 1 := by
  simp only [finalRank, lR, Fin.val_last, ↓reduceIte]

theorem labPart_eq_two_iff {l : E.Lab} : E.labPart l = 2 ↔ ∃ i q, l = E.lR (Fin.last T) i q := by
  constructor
  · intro h
    rcases l with (l | ⟨t, i, q⟩) | (x | x | x | x)
    all_goals simp only [labPart] at h
    all_goals try omega
    split_ifs at h with ht
    · exact ⟨i, q, by rw [show t = Fin.last T from Fin.ext ht]; rfl⟩
    · omega
  · rintro ⟨i, q, rfl⟩
    simp [labPart, lR]

variable [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

/-! ### The final read-outs of the engine with the pairs as inputs -/

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The final read-outs come last in the program**, as the transversal measurement of every
block live at the end. -/
theorem prog_eq_append_finalSeg :
    E.prog = (E.initSeg ++ E.roundsUpTo T) ++ E.finalSeg :=
  rfl

omit [DecidableEq CX] [DecidableEq CZ] in
theorem labPart_ne_two_of_mem {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.initSeg ++ E.roundsUpTo T) : E.labPart x.1 ≠ 2 := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨iq, -, hq⟩ := fst_mem_of_mem_map hx
    rw [hq]
    simp [labPart, l0]
  · obtain ⟨t, -, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx with h
    · rw [(mem_roundProg hx).2]
      omega
    · simp at hx

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem eq_of_mem_finalSeg {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.finalSeg) :
    ∃ i q, x = (E.lR (Fin.last T) i q, .meas (.inl (i, q))) := by
  obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
  split_ifs at hx
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨i, q, rfl⟩
  · simp at hx

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The final read-outs come after every other location of the program.** -/
theorem pairwise_prog_final :
    E.prog.Pairwise fun x y => E.labPart x.1 = 2 → E.labPart y.1 = 2 := by
  have hF : ∀ y ∈ E.finalSeg, E.labPart y.1 = 2 := fun y hy => by
    obtain ⟨i, q, rfl⟩ := E.eq_of_mem_finalSeg hy
    exact (E.labPart_eq_two_iff).2 ⟨i, q, rfl⟩
  rw [prog_eq_append_finalSeg]
  refine List.pairwise_append.2 ⟨?_, ?_, fun x _ y hy _ => hF y hy⟩
  · exact List.pairwise_of_forall_mem_list fun x hx y _ h => absurd h (E.labPart_ne_two_of_mem hx)
  · exact List.pairwise_of_forall_mem_list fun x _ y hy _ => hF y hy

omit [DecidableEq CX] [DecidableEq CZ] in
/-- A location of the program at a final read-out label is the measurement of its qubit. -/
theorem eq_of_mem_prog_final {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.prog)
    (h : E.labPart x.1 = 2) : ∃ i q, x = (E.lR (Fin.last T) i q, .meas (.inl (i, q))) := by
  rw [prog_eq_append_finalSeg] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact absurd h (E.labPart_ne_two_of_mem hx)
  · exact E.eq_of_mem_finalSeg hx

/-- **The final read-outs come last in the engine with the pairs as inputs.** -/
theorem pairwise_circProgJ_final :
    E.circProgJ.Pairwise fun x y => E.labPart x.1.val = 2 → E.labPart y.1.val = 2 := by
  have h1 : (unfoldL E.prog).Pairwise fun x y => E.labPart x.1 = 2 → E.labPart y.1 = 2 := by
    have h := (List.pairwise_map (f := Prod.fst)
      (R := fun l l' => E.labPart l = 2 → E.labPart l' = 2)).2 E.pairwise_prog_final
    rw [← map_fst_unfoldL] at h
    exact List.pairwise_map.1 h
  exact (List.pairwise_pmap _).2 ((h1.filter _).imp fun h _ _ => h)

/-- **The final read-outs of the engine with the pairs as inputs measure distinct qubits.** -/
theorem circProgJ_final_meas : ∀ x ∈ E.circProgJ, ∀ y ∈ E.circProgJ, E.labPart x.1.val = 2 →
    E.labPart y.1.val = 2 → x ≠ y → ∃ n n', x.2 = .meas n ∧ y.2 = .meas n' ∧ n ≠ n' := by
  have key : ∀ x ∈ E.circProgJ, E.labPart x.1.val = 2 → ∃ i q g,
      x.1.val = E.lR (Fin.last T) i q ∧ x.2 = .meas ((.inl (i, q) : Qubit B T Q CX CZ), g) := by
    intro x hx h
    obtain ⟨y, hy, rfl⟩ := List.mem_pmap.1 hx
    obtain ⟨z, hz, g, rfl⟩ := mem_unfoldL (List.mem_filter.1 hy).1
    obtain ⟨i, q, rfl⟩ := E.eq_of_mem_prog_final hz h
    exact ⟨i, q, _, rfl, rfl⟩
  intro x hx y hy hxf hyf hxy
  obtain ⟨i, q, g, hl, ho⟩ := key x hx hxf
  obtain ⟨i', q', g', hl', ho'⟩ := key y hy hyf
  refine ⟨_, _, ho, ho', fun hn => hxy ?_⟩
  have hiq := Sum.inl_injective (congrArg Prod.fst hn)
  simp only [Prod.mk.injEq] at hiq
  obtain ⟨rfl, rfl⟩ := hiq
  have hlab : x.1 = y.1 := Subtype.ext (by rw [hl, hl'])
  exact List.inj_on_of_nodup_map (E.circJ fun _ => ()).nodup hx hy hlab

-- The engines with other final bases agree with that of `E` once the recursion on the rounds is
-- unfolded.
set_option smartUnfolding false in
/-- **Other final bases only relabel the final read-outs**: the Born law of the engine with the
pairs as inputs built with the final bases `b` is that of the engine of `E`, each location read
in its basis under `b`. -/
theorem bornLawI_circJ_withFinal {Out : Type} [DecidableEq Out] (b : Fin B → Bool)
    (rdo : (E.Lab → Bool) → Out)
    (ρ : Matrix ((E.withFinal b).Name → F2) ((E.withFinal b).Name → F2) ℂ)
    (F : (E.withFinal b).labsJ → Fault) :
    bornLawI ((E.withFinal b).circJ rdo) ρ F =
      bornLawI (rebase (E.circJ rdo) fun l => (E.withFinal b).basis l.val) ρ F :=
  rfl

/-- **The Born rule of the engine with the pairs as inputs, with causally chosen final bases, is
normalized** (Gottesman `arXiv:1310.2984v3`, Section 6, l.441: the correction depends on the
result of the logical Bell measurement). Let the final basis `rule r i` of block `i` depend only
on the record `r` at the labels before the final read-outs and at the final read-outs of the
blocks of smaller rank `rk`. Then the Born probabilities of the records on the input `ρ`, each
computed with the final bases chosen on that record, sum to `Re tr ρ`, for every Pauli fault
pattern. -/
theorem sum_adaptive_recDistI_circJ {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (rule : (E.labsJ → Bool) → Fin B → Bool) (rk : Fin B → ℕ)
    (hrule : ∀ r r' i, (∀ l : E.labsJ, E.finalRank rk l.val ≤ rk i → r l = r' l) →
      rule r i = rule r' i)
    (ρ : Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : E.labsJ → Fault) :
    ∑ r, recDistI (rebase (E.circJ rdo) fun l => (E.withFinal (rule r)).basis l.val) ρ F r =
      (trace ρ).re := by
  refine sum_adaptive_recDistI_of_final (E.circJ rdo) (fun l => decide (E.labPart l.val = 2))
    ?_ ?_ (rk := fun l => E.finalRank rk l.val) ?_ ?_ ρ F
  · exact E.pairwise_circProgJ_final.imp fun h hx => decide_eq_true (h (of_decide_eq_true hx))
  · intro x hx y hy hxf hyf
    exact E.circProgJ_final_meas x hx y hy (of_decide_eq_true hxf) (of_decide_eq_true hyf)
  · intro l hl
    refine E.finalRank_of_ne rk fun i q he => ?_
    rw [he] at hl
    simp [labPart, lR] at hl
  · intro r r' s h
    by_cases hs : ∃ i q, s.val = E.lR (Fin.last T) i q
    · obtain ⟨i, q, hs⟩ := hs
      rw [hs]
      refine (((E.withFinal (rule r)).basis_lR_last i q).trans
        (hrule r r' i fun l hl => h l ?_)).trans ((E.withFinal (rule r')).basis_lR_last i q).symm
      rw [hs, finalRank_lR_last]
      omega
    · push Not at hs
      simp only [E.basis_withFinal_of_ne _ hs]

end SingleShotBlocks.Phys.Spec

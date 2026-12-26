/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Univ157Sites
import FTQCLean.FT.Hamiltonian.Univ157Register
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement

/-!
# The reference circuit of a circuit with a register

Let `E` be a circuit that acts on a register of input qubits `ι r`, whose state is arbitrary. Its
**reference circuit** has a second qubit `r'` for every `r`: it prepares `|+⟩` on `r'` and `|0⟩` on
`ι r`, applies a `CNOT` from `r'` to `ι r`, and then runs `E`. It has no input, and its first part
prepares the maximally entangled state `∑_x |x⟩|x⟩` of the register and its copy. The part of a
run of the reference circuit with the copy in `|x⟩` is a run of `E` from the state `|x⟩` of the
register (`QHam.exists_nprod_bell`).

The reference circuit is used to extend the decoder of Lemma 15.7 of the book, which is proved for
circuits without input, to all states of a register.

## Main definitions

* `QHam.refC`: the reference circuit.

## Main statements

* `QHam.prepFirstS_refC`: every location of the reference circuit acts on prepared qubits.
* `QHam.isTail_refC`: it ends with the given circuit.
* `QHam.exists_nprod_bell`: the runs of the reference circuit are runs of the given circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MInj
  DistillTower

variable {Out : Type}

/-! ### Programs that act on prepared qubits -/

section PrepFirst

variable {L Q : Type}

/-- More prepared qubits keep the condition that every location acts on prepared qubits. -/
theorem prepFirstS_mono {S S' : Set Q} (h : S ⊆ S') {P : List (L × Op Q)}
    (hP : PrepFirstS S P) : PrepFirstS S' P := by
  induction P generalizing S S' with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => exact ih (Set.insert_subset_insert h) hP
    | cnot a b hab => exact ⟨h hP.1, h hP.2.1, ih h hP.2.2⟩
    | meas q => exact ⟨h hP.1, ih h hP.2⟩
    | wait q => exact ⟨h hP.1, ih h hP.2⟩

/-- A moved program acts on prepared qubits. -/
theorem prepFirstS_mapP {L' Q' : Type} {eL : L → L'} {e : Q → Q'} (he : Function.Injective e)
    {S : Set Q} {S' : Set Q'} (hS : ∀ q ∈ S, e q ∈ S') {P : List (L × Op Q)}
    (hP : PrepFirstS S P) : PrepFirstS S' (mapP eL e he P) := by
  induction P generalizing S S' with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q =>
      refine ih (S := insert q S) (S' := insert (e q) S') (fun q' hq' => ?_) hP
      rcases hq' with rfl | hq'
      · exact Or.inl rfl
      · exact Or.inr (hS _ hq')
    | cnot a b hab => exact ⟨hS _ hP.1, hS _ hP.2.1, ih hS hP.2.2⟩
    | meas q => exact ⟨hS _ hP.1, ih hS hP.2⟩
    | wait q => exact ⟨hS _ hP.1, ih hS hP.2⟩

end PrepFirst

/-! ### The reference circuit -/

section Defs

variable {R Q : Type}

/-- The entangled pair of the register qubit `ι r` with its copy `r`. -/
def bellOp (ι : R → Q) (r : R) : List ((R × Fin 3) × Op (Q ⊕ R)) :=
  [((r, 0), .prep (Sum.inr r)), ((r, 1), .prep (Sum.inl (ι r))),
    ((r, 2), .cnot (Sum.inr r) (Sum.inl (ι r)) Sum.inr_ne_inl)]

/-- The three locations of an entangled pair. -/
theorem mem_bellOp {ι : R → Q} {r : R} {x : (R × Fin 3) × Op (Q ⊕ R)} :
    x ∈ bellOp ι r ↔ x = ((r, 0), .prep (Sum.inr r)) ∨ x = ((r, 1), .prep (Sum.inl (ι r))) ∨
      x = ((r, 2), .cnot (Sum.inr r) (Sum.inl (ι r)) Sum.inr_ne_inl) := by
  rw [bellOp, List.mem_cons, List.mem_cons, List.mem_singleton]

/-- The labels of the entangled pairs are distinct. -/
theorem nodup_bellOp (ι : R → Q) {rs : List R} (h : rs.Nodup) :
    ((rs.flatMap (bellOp ι)).map Prod.fst).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun r _ => ?_, h.pairwise_of_forall_ne fun r _ r' _ hne => ?_⟩
  · simp [bellOp]
  · simp only [bellOp, List.map_cons, List.map_nil, List.disjoint_left, Function.onFun,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) <;> simp [hne]

variable [Fintype R] [DecidableEq R]

/-- **The prefix of the reference circuit**: the entangled pairs of the register and its copy. -/
noncomputable def bellPre (ι : R → Q) : Pre (Q ⊕ R) where
  Lp := R × Fin 3
  prog := (univ : Finset R).toList.flatMap (bellOp ι)
  nodup := nodup_bellOp ι (nodup_toList _)
  complete := fun ⟨r, k⟩ => by
    rw [List.map_flatMap, List.mem_flatMap]
    refine ⟨r, mem_toList.mpr (mem_univ r), ?_⟩
    fin_cases k <;> simp [bellOp]
  basis x := decide (x.2 = 0)
  noMeas := by
    intro y hy
    obtain ⟨r, -, hy⟩ := List.mem_flatMap.mp hy
    simp only [bellOp, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> rfl

/-- **A circuit with idle further qubits.** -/
def extC (E : STower.Circuit Out) (R : Type) [Fintype R] [DecidableEq R] :
    STower.Circuit Out where
  Q := E.Q ⊕ R
  L := E.L
  prog := mapP id Sum.inl Sum.inl_injective E.prog
  nodup := by rw [map_fst_mapP, List.map_id]; exact E.nodup
  complete := fun l => by rw [map_fst_mapP, List.map_id]; exact E.complete l
  basis := E.basis
  readout := E.readout
  had := E.had
  ph := E.ph
  dg := E.dg

/-- **The reference circuit** of the circuit `E` with the register `ι`: the entangled pairs of the
register and its copy, then `E`. -/
noncomputable abbrev refC (E : STower.Circuit Out) (ι : R → E.Q) : STower.Circuit Out :=
  preCat (extC E R) (bellPre ι)

/-- The program of the prefix with the labels of the reference circuit. -/
noncomputable def bellProg (E : STower.Circuit Out) (ι : R → E.Q) :
    List ((refC E ι).L × Op (refC E ι).Q) :=
  (bellPre ι).prog.map fun x => (Sum.inl x.1, x.2)

variable {E : STower.Circuit Out} {ι : R → E.Q}

/-- The locations of the prefix. -/
theorem mem_bellProg {y : (refC E ι).L × Op (refC E ι).Q} :
    y ∈ bellProg E ι ↔ ∃ r, y = (Sum.inl (r, 0), .prep (Sum.inr r)) ∨
      y = (Sum.inl (r, 1), .prep (Sum.inl (ι r))) ∨
      y = (Sum.inl (r, 2), .cnot (Sum.inr r) (Sum.inl (ι r)) Sum.inr_ne_inl) := by
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨r, -, hx⟩ := List.mem_flatMap.mp hx
    rcases mem_bellOp.mp hx with rfl | rfl | rfl
    · exact ⟨r, Or.inl rfl⟩
    · exact ⟨r, Or.inr (Or.inl rfl)⟩
    · exact ⟨r, Or.inr (Or.inr rfl)⟩
  · rintro ⟨r, h⟩
    have hm : ∀ x ∈ bellOp ι r, ((Sum.inl x.1, x.2) : (refC E ι).L × Op (refC E ι).Q) ∈
        bellProg E ι := fun x hx =>
      List.mem_map.mpr ⟨x, List.mem_flatMap.mpr ⟨r, mem_toList.mpr (mem_univ r), hx⟩, rfl⟩
    rcases h with rfl | rfl | rfl
    · exact hm ((r, 0), .prep (Sum.inr r)) (by simp [bellOp])
    · exact hm ((r, 1), .prep (Sum.inl (ι r))) (by simp [bellOp])
    · exact hm ((r, 2), .cnot (Sum.inr r) (Sum.inl (ι r)) Sum.inr_ne_inl) (by simp [bellOp])

/-- The program of the reference circuit: the prefix, then the program of `E`, moved. -/
theorem refC_prog (E : STower.Circuit Out) (ι : R → E.Q) : (refC E ι).prog =
    bellProg E ι ++ mapP Sum.inr Sum.inl Sum.inl_injective E.prog := by
  refine congrArg (bellProg E ι ++ ·) ?_
  exact List.map_map

omit [Fintype R] [DecidableEq R] in
/-- The entangled pairs act on qubits prepared in them. -/
theorem prepFirstS_bell {L : Type} (f : R × Fin 3 → L) (ι : R → Q)
    {B : List (L × Op (Q ⊕ R))} :
    ∀ (rs : List R) (S : Set (Q ⊕ R)),
      PrepFirstS (S ∪ {q | ∃ r ∈ rs, q = Sum.inr r ∨ q = Sum.inl (ι r)}) B →
      PrepFirstS S ((rs.flatMap (bellOp ι)).map (fun x => (f x.1, x.2)) ++ B)
  | [], S, h => prepFirstS_mono (by
      rintro q (hq | ⟨r, hr, -⟩)
      · exact hq
      · exact absurd hr List.not_mem_nil) h
  | r :: rs, S, h => by
    refine ⟨Or.inr (Or.inl rfl), Or.inl rfl, ?_⟩
    refine prepFirstS_bell f ι rs _ (prepFirstS_mono ?_ h)
    rintro q (hq | ⟨r', hr', hq⟩)
    · exact Or.inl (Or.inr (Or.inr hq))
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · rcases hq with rfl | rfl
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨r', hr', hq⟩

/-- **Every location of the reference circuit acts on prepared qubits**, if every location of `E`
acts on the register or on prepared qubits. -/
theorem prepFirstS_refC (h : PrepFirstS (Set.range ι) E.prog) :
    PrepFirstS ∅ (refC E ι).prog := by
  rw [refC_prog]
  refine prepFirstS_bell Sum.inl ι _ ∅ (prepFirstS_mapP _ ?_ h)
  rintro _ ⟨r, rfl⟩
  exact Or.inr ⟨r, mem_toList.mpr (mem_univ r), Or.inr rfl⟩

/-- **The reference circuit ends with `E`.** -/
theorem isTail_refC (h : PrepFirstS (Set.range ι) E.prog) :
    IsTail Sum.inr Sum.inl (bellProg E ι) E.prog (refC E ι).fixC.prog where
  injL := Sum.inr_injective
  inj := Sum.inl_injective
  eq := by
    have h1 : (refC E ι).fixC.prog = (refC E ι).prog :=
      fixP_eq_self (by rw [Finset.coe_empty]; exact prepFirstS_refC h)
    exact h1.trans (refC_prog E ι)
  off := fun l hl => by
    obtain ⟨y, hy, hyl⟩ := List.mem_map.mp hl
    obtain ⟨r, rfl | rfl | rfl⟩ := mem_bellProg.mp hy <;> exact Sum.inl_ne_inr hyl

end Defs

/-! ### The operators of the prefix on clear qubits -/

section Ops

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Two clear values of a qubit: a bit is `0` or `1`. -/
theorem f2_cases (a : F2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- The preparation of `|+⟩` on a clear qubit. -/
theorem prepX_mulVec {ψ : (Q → F2) → ℂ} {q : Q} (h : ZeroAt ψ q) (b : Bool) (z : Q → F2) :
    (pkrS false q b *ᵥ ψ) z = 1 / 2 * ψ (Function.update z q 0) := by
  have e1 : ∀ v : (Q → F2) → ℂ, ∀ z, (xq q *ᵥ v) z = v (z + Pi.single q 1) := fun v z => by
    refine (pmat_mulVec_apply _ _ v z).trans ?_
    rw [zero_dotProduct, sg_zero, one_mul]
  have e2 : ∀ v : (Q → F2) → ℂ, ∀ z, (zq q *ᵥ v) z = sg (z q) * v z := fun v z => by
    refine (pmat_mulVec_apply _ _ v z).trans ?_
    rw [add_zero, single_dotProduct, one_mul]
  have e3 : ∀ c z, (prj (xq q) c *ᵥ ψ) z = 1 / 2 * (ψ z + sg c * ψ (z + Pi.single q 1)) := by
    intro c z
    rw [prj, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec]
    change (1 / 2 : ℂ) * (ψ z + sg c * (xq q *ᵥ ψ) z) = _
    rw [e1]
  have hu0 : z q = 0 → Function.update z q 0 = z := fun hz => by
    rw [← hz, Function.update_eq_self]
  have hu1 : z q = 1 → Function.update z q 0 = z + Pi.single q 1 := fun hz => by
    funext q'
    by_cases hq : q' = q
    · subst hq
      rw [Function.update_self, Pi.add_apply, Pi.single_eq_same, hz]
      rfl
    · rw [Function.update_of_ne hq, Pi.add_apply, Pi.single_eq_of_ne hq, add_zero]
  have hp : ∀ z : Q → F2, z q = 0 → ψ (z + Pi.single q 1) = 0 := fun z hz =>
    h _ (by rw [Pi.add_apply, Pi.single_eq_same, hz]; decide)
  change (pkr (zq q) (xq q) b *ᵥ ψ) z = _
  rcases f2_cases (z q) with hz | hz
  · rw [hu0 hz]
    cases b
    · simp only [pkr, mpow, Bool.false_eq_true, ite_false, Matrix.one_mul, bf_false]
      rw [e3, hp z hz]
      ring
    · simp only [pkr, mpow, ite_true, bf_true]
      rw [← mulVec_mulVec, e2, e3, hp z hz, hz, sg_zero]
      ring
  · have hψ : ψ z = 0 := h z (by rw [hz]; decide)
    rw [hu1 hz]
    cases b
    · simp only [pkr, mpow, Bool.false_eq_true, ite_false, Matrix.one_mul, bf_false]
      rw [e3, hψ, sg_zero]
      ring
    · simp only [pkr, mpow, ite_true, bf_true]
      rw [← mulVec_mulVec, e2, e3, hψ, hz, sg_one]
      ring

/-- The preparation of `|0⟩` on a clear qubit. -/
theorem prepZ_mulVec {ψ : (Q → F2) → ℂ} {q : Q} (h : ZeroAt ψ q) (b : Bool) (z : Q → F2) :
    (pkrS true q b *ᵥ ψ) z = if b then 0 else ψ z := by
  have h1 : ZeroOff (univ.erase q) ψ := fun y hy q' hq' => by
    have : q' = q := by simpa using hq'
    subst this
    by_contra hne
    exact hy (h y hne)
  have h2 := pkr_xz_mulVec_of_zeroOff h1 (q := q) (by simp) b
  refine (congrFun h2 z).trans ?_
  cases b
  · exact congrFun (one_mulVec ψ) z
  · exact congrFun (zero_mulVec ψ) z

end Ops

/-! ### The entangled state of the prefix -/

section Run

variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {ι : R → Q}

/-- The configurations of the entangled state after the pairs of `rs`: the register qubit and its
copy agree at the pairs of `rs`, and all other qubits are `0`. -/
def IsPaired (ι : R → Q) (rs : List R) (z : Q ⊕ R → F2) : Prop :=
  (∀ r ∈ rs, z (Sum.inl (ι r)) = z (Sum.inr r)) ∧
    (∀ r, r ∉ rs → z (Sum.inl (ι r)) = 0 ∧ z (Sum.inr r) = 0) ∧
    ∀ q, q ∉ Set.range ι → z (Sum.inl q) = 0

open Classical in
/-- **The state after the pairs of `rs`** is a multiple of the entangled state, for every record
of the prefix. -/
theorem exists_nprod_bell (hι : Function.Injective ι)
    {N : R × Fin 3 → Bool → Matrix (Q ⊕ R → F2) (Q ⊕ R → F2) ℂ}
    (k0 : ∀ r, N (r, 0) = pkrS false (Sum.inr r))
    (k1 : ∀ r, N (r, 1) = pkrS true (Sum.inl (ι r)))
    (k2 : ∀ r, N (r, 2) = fun b => if b then 0 else
      Clifford.cnot (Sum.inr r) (Sum.inl (ι r))) (s : R × Fin 3 → Bool) :
    ∀ rs : List R, rs.Nodup → ∃ a : ℂ, ∀ z,
      (nprod N (rs.flatMap (bellOp ι)) s *ᵥ (Pi.single 0 1 : (Q ⊕ R → F2) → ℂ)) z =
        if IsPaired ι rs z then a else 0 := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil =>
    refine fun _ => ⟨1, fun z => ?_⟩
    change ((1 : Matrix (Q ⊕ R → F2) (Q ⊕ R → F2) ℂ) *ᵥ _) z = _
    rw [one_mulVec, Pi.single_apply]
    refine if_congr ⟨?_, fun h => ?_⟩ rfl rfl
    · rintro rfl
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
    · funext q
      rcases q with q | r
      · by_cases hq : q ∈ Set.range ι
        · obtain ⟨r, rfl⟩ := hq
          exact (h.2.1 r List.not_mem_nil).1
        · exact h.2.2 q hq
      · exact (h.2.1 r List.not_mem_nil).2
  | append_singleton rs r ih =>
    intro hnd
    rw [List.nodup_append] at hnd
    have hr : r ∉ rs := fun h => hnd.2.2 r h r (List.mem_singleton_self r) rfl
    obtain ⟨a, ha⟩ := ih hnd.1
    set ψ := nprod N (rs.flatMap (bellOp ι)) s *ᵥ (Pi.single 0 1 : (Q ⊕ R → F2) → ℂ) with hψ
    have hz0 : ZeroAt ψ (Sum.inr r) := fun z hz => by
      rw [ha]
      exact ite_eq_right fun h => hz (h.2.1 r hr).2
    have hz1 : ZeroAt ψ (Sum.inl (ι r)) := fun z hz => by
      rw [ha]
      exact ite_eq_right fun h => hz (h.2.1 r hr).1
    have hz1' : ZeroAt (pkrS false (Sum.inr r) (s (r, 0)) *ᵥ ψ) (Sum.inl (ι r)) := by
      intro z hz
      rw [prepX_mulVec hz0, hz1 _ (by rwa [Function.update_of_ne Sum.inl_ne_inr]), mul_zero]
    have hstep : nprod N ((rs ++ [r]).flatMap (bellOp ι)) s *ᵥ
        (Pi.single 0 1 : (Q ⊕ R → F2) → ℂ) =
        N (r, 2) (s (r, 2)) *ᵥ (N (r, 1) (s (r, 1)) *ᵥ (N (r, 0) (s (r, 0)) *ᵥ ψ)) := by
      rw [List.flatMap_append, nprod_append, hψ, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
      refine congrArg (· *ᵥ (Pi.single 0 1 : (Q ⊕ R → F2) → ℂ)) ?_
      refine congrArg (· * nprod N (rs.flatMap (bellOp ι)) s) ?_
      simp only [nprod, bellOp, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.foldl_cons, List.foldl_nil, Matrix.mul_one, Matrix.mul_assoc]
    refine ⟨if s (r, 2) = false ∧ s (r, 1) = false then 1 / 2 * a else 0,
      fun z => ?_⟩
    rw [hstep, k0, k1, k2]
    cases h2 : s (r, 2)
    · simp only [Bool.false_eq_true, ite_false, true_and]
      rw [AncillaMeas.cnot_mulVec_apply Sum.inr_ne_inl, prepZ_mulVec hz1']
      cases h1 : s (r, 1)
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        rw [prepX_mulVec hz0, ha, mul_ite, mul_zero]
        refine if_congr ?_ rfl rfl
        set w := Function.update (z + Pi.single (Sum.inl (ι r)) (z (Sum.inr r)))
          (Sum.inr r) 0 with hw
        have w1 : ∀ r', w (Sum.inr r') = if r' = r then 0 else z (Sum.inr r') := by
          intro r'
          have h0 : (Pi.single (Sum.inl (ι r)) (z (Sum.inr r)) : Q ⊕ R → F2) (Sum.inr r') = 0 :=
            Pi.single_eq_of_ne Sum.inr_ne_inl _
          simp only [hw, Function.update_apply, Sum.inr.injEq, Pi.add_apply, h0, add_zero]
        have w2 : ∀ q, w (Sum.inl q) = if q = ι r then z (Sum.inl q) + z (Sum.inr r) else
            z (Sum.inl q) := by
          intro q
          simp only [hw, Function.update_of_ne (Sum.inl_ne_inr (a := q) (b := r)),
            Pi.add_apply, Pi.single_apply, Sum.inl.injEq]
          split_ifs <;> simp
        have hadd : ∀ x y : F2, x + y = 0 ↔ x = y := by decide
        constructor
        · rintro ⟨a1, a2, a3⟩
          refine ⟨fun r' hr' => ?_, fun r' hr' => ?_, fun q hq => ?_⟩
          · rcases List.mem_append.mp hr' with hr' | hr'
            · have hne : r' ≠ r := fun h => hr (h ▸ hr')
              have := a1 r' hr'
              rwa [w1, w2, ite_eq_right hne, ite_eq_right fun h => hne (hι h)] at this
            · rw [List.mem_singleton] at hr'
              subst hr'
              have := (a2 r' hr).1
              rwa [w2, ite_eq_left rfl, hadd] at this
          · have hne : r' ≠ r := fun h => hr' (h ▸ List.mem_append_right _
              (List.mem_singleton_self _))
            have := a2 r' fun h => hr' (List.mem_append_left _ h)
            rwa [w1, w2, ite_eq_right hne, ite_eq_right fun h => hne (hι h)] at this
          · have := a3 q hq
            rwa [w2, ite_eq_right fun h => hq ⟨r, h.symm⟩] at this
        · rintro ⟨a1, a2, a3⟩
          refine ⟨fun r' hr' => ?_, fun r' hr' => ?_, fun q hq => ?_⟩
          · have hne : r' ≠ r := fun h => hr (h ▸ hr')
            rw [w1, w2, ite_eq_right hne, ite_eq_right fun h => hne (hι h)]
            exact a1 r' (List.mem_append_left _ hr')
          · by_cases hne : r' = r
            · subst hne
              rw [w1, w2, ite_eq_left rfl, ite_eq_left rfl, hadd]
              exact ⟨a1 r' (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩
            · rw [w1, w2, ite_eq_right hne, ite_eq_right fun h => hne (hι h)]
              refine a2 r' fun h => ?_
              rcases List.mem_append.mp h with h | h
              · exact hr' h
              · exact hne (List.mem_singleton.mp h)
          · rw [w2, ite_eq_right fun h => hq ⟨r, h.symm⟩]
            exact a3 q hq
      · simp
    · simp only [ite_true, Bool.true_eq_false, false_and, ite_false, ite_self]
      exact congrFun (zero_mulVec _) z

end Run

end QHam

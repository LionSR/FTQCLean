/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistillLift

/-!
# Magic-state factories: rounds of 15-to-1 distillation as circuits with feed-forward

The 15-to-1 distillation-by-correction gadget of `FTQCLean.FT.Tower.DistillCircuit` outputs
exactly `|T⟩` when one of its fifteen input magic states is arbitrarily bad
(`DistillCircuit.gadget_output_T`). This file iterates it into a factory of `r` rounds (Gottesman,
Section 13.4: "we can repeat the procedure … the error rate decreases doubly exponentially") and
feeds the factories into any Clifford circuit with feed-forward that consumes magic states.

## Factories

`DistillTower.Fac` packages a factory: a Clifford circuit with causal feed-forward (all
locations in the `Z` basis) on its own qubits, its input qubits (the *leaves*, raw magic states,
never prepared), its output qubit, and a family `mal` of *malignant* sets of leaves, with the
**per-branch correctness** field `Fac.output`: if the set `B` of bad leaves contains no malignant
set and the input is `|T⟩` (in a product with the rest) on every other leaf, then on every
branch, with the corrections chosen on the record of the branch, the output qubit is exactly
`|T⟩` in a product with the rest. The bad leaves may carry arbitrary states, entangled with
everything.

* `DistillTower.Fac.leaf0`: no distillation; the output is the leaf; the leaf is malignant.
* `DistillTower.Fac.step F`: one more round. Fifteen copies of `F` (the copy `p` moved along an
  injective map of qubits, its output landing on the magic input `p` of the gadget), followed by
  the gadget. Its malignant sets are the unions of a malignant set of two distinct copies; their
  number is at most `105 |mal F|²` (`C(15, 2) = 105`), each of twice the size.
* `DistillTower.Fac.depth r`: `r` rounds, `15 ^ r` leaves, at most `105 ^ (2 ^ r - 1)` malignant
  sets of `2 ^ r` leaves each (`Fac.card_mal`, `Fac.card_S`): with leaves bad with probability
  at most `ε`, the output is bad with probability at most `(105 ε) ^ (2 ^ r) / 105`.

The correctness of `Fac.step` (`DistillTower.Fac.step_output`) is proved from that of `F` and
`DistillCircuit.gadget_output_T`: the copies act on disjoint qubits, each good copy puts `|T⟩` on
its output slice by slice (`DistillTower.seq_facT`), at most one copy is bad, and the gadget
tolerates one arbitrary bad input.

## Restrictions

The factories have no faults inside except at their leaves: the faults of the Clifford
locations of a factory are not tolerated here (in the tower they are rare, see
`FTQCLean.FT.Tower.DistillTower`). The statements are per branch and exact.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.3–13.4 (Protocol 13.4, distillation, iterated distillation).
-/

open Matrix Finset

namespace DistillTower

open CSSTower HTower STower ATower MTower MagicTwirl GateTeleportation DistillCircuit DistillCorrect

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-! ### The gadget on inputs in `|T⟩` -/

section Gadget

variable {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
theorem op_of_not_recL_stage (i : Fin 12) : ∀ x ∈ (DistillCircuit.stage i : List (DL × Op (DQ R))),
    recL x.1 = false → (∃ q, x.2 = .wait q) ∨ ∃ a c h, x.2 = .cnot a c h := by
  fin_cases i <;>
    simp [DistillCircuit.stage, DistillCircuit.st0, DistillCircuit.st1, DistillCircuit.st2,
      DistillCircuit.st3, DistillCircuit.st4, DistillCircuit.st5, DistillCircuit.st6,
      DistillCircuit.st7, DistillCircuit.st8, DistillCircuit.st9, DistillCircuit.st10,
      DistillCircuit.st11, recL, DistillCircuit.fanL, DistillCircuit.layerL, List.mem_flatMap,
      fanOp] <;>
    aesop

omit [Fintype R] [DecidableEq R] in
/-- The locations of the gadget without a record are gates. -/
theorem op_of_not_recL : ∀ x ∈ (DistillCircuit.prog : List (DL × Op (DQ R))), recL x.1 = false →
    (∃ q, x.2 = .wait q) ∨ ∃ a c h, x.2 = .cnot a c h := by
  intro x hx
  simp only [DistillCircuit.prog, List.mem_append] at hx
  rcases hx with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact op_of_not_recL_stage 0 x h
  · exact op_of_not_recL_stage 1 x h
  · exact op_of_not_recL_stage 2 x h
  · exact op_of_not_recL_stage 3 x h
  · exact op_of_not_recL_stage 4 x h
  · exact op_of_not_recL_stage 5 x h
  · exact op_of_not_recL_stage 6 x h
  · exact op_of_not_recL_stage 7 x h
  · exact op_of_not_recL_stage 8 x h
  · exact op_of_not_recL_stage 9 x h
  · exact op_of_not_recL_stage 10 x h
  · exact op_of_not_recL_stage 11 x h

theorem skraus_true_gate (β h p d : Bool) {op : Op (DQ R)}
    (hop : (∃ q, op = .wait q) ∨ ∃ a c h, op = .cnot a c h) :
    skraus β h p d op 0 true = 0 := by
  rcases hop with ⟨q, rfl⟩ | ⟨a, c, hac, rfl⟩
  · cases p <;> cases h <;> simp [skraus, hkraus, baseH, baseKraus]
  · simp [skraus, hkraus, baseH, baseKraus]

/-- **An invalid branch of the gadget has the Kraus operator `0`.** -/
theorem kr_eq_zero_of_not_valid (r m : DL → Bool) (hm : ¬ Valid m) :
    kr 0 r m (DistillCircuit.prog : List (DL × Op (DQ R))) = 0 := by
  simp only [DistillCircuit.Valid, not_forall] at hm
  obtain ⟨l, hl, hml⟩ := hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((circ (R := R)).complete l)
  refine skprod_eq_zero_of_mem _ _ _ _ _ hx m ?_
  have : m x.1 = true := by simpa using hml
  rw [this]
  exact skraus_true_gate _ _ _ _ (op_of_not_recL x hx hl)

/-- The magic qubits other than `j`. -/
noncomputable def magS (j : Q15) : Finset (DQ R) := (Finset.univ.erase j).image DQ.mag

omit [Fintype R] in
theorem mem_magS {j p : Q15} : (DQ.mag p : DQ R) ∈ magS j ↔ p ≠ j := by
  simp [magS, mag_injective.eq_iff]

theorem gT_ne_zero (a : F2) : gT a ≠ 0 := by
  rw [gT_eq]
  exact pow_ne_zero _ w8_ne_zero

omit [Fintype R] in
theorem reset_magShift (j : Q15) (y : Q15 → F2) (hy : y j = 0) (τ : DQ R → F2) :
    reset (magS j) (τ + magShift y) = reset (magS j) τ := by
  funext q
  cases q with
  | mag p =>
    by_cases hp : p = j
    · subst hp
      have : (DQ.mag p : DQ R) ∉ magS p := fun h => (mem_magS.mp h) rfl
      simp [reset, this, magShift, hy]
    · simp [reset, mem_magS.mpr hp]
  | _ => simp [reset, magShift, magS]

omit [Fintype R] in
/-- **Inputs in `|T⟩` on every magic qubit but `j` are of the form of
`DistillCircuit.gadget_output_T`.** -/
theorem gadget_input (v : (DQ R → F2) → ℂ) (j : Q15) (h : ∀ p, p ≠ j → FacT v (.mag p)) :
    (∀ τ, v τ = (∏ p, gT (τ (.mag p))) * (v τ / ∏ p, gT (τ (.mag p)))) ∧
    ∀ τ (y : Q15 → F2), y j = 0 → v (τ + magShift y) / (∏ p, gT ((τ + magShift y) (.mag p))) =
      v τ / ∏ p, gT (τ (.mag p)) := by
  have hN : ∀ τ : DQ R → F2, (∏ p, gT (τ (.mag p))) ≠ 0 := fun τ =>
    Finset.prod_ne_zero_iff.mpr fun p _ => gT_ne_zero _
  refine ⟨fun τ => (mul_div_cancel₀ _ (hN τ)).symm, fun τ y hy => ?_⟩
  set c0 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc0 : c0 ≠ 0 := by simp [c0]
  have hK : (∏ _q ∈ magS (R := R) j, magicStateT 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => magicStateT_ne_zero 0
  -- the closed form of the quotient
  have key : ∀ τ : DQ R → F2, v τ / (∏ p, gT (τ (.mag p))) *
      ((∏ _q ∈ magS (R := R) j, magicStateT 0) * gT (τ (.mag j))) =
        c0 ^ (Finset.univ.erase j).card * v (reset (magS j) τ) := by
    intro τ
    have hp := facT_prod (magS j) (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact h p (Finset.ne_of_mem_erase hp)) τ
    have e1 : ∏ q ∈ magS (R := R) j, magicStateT (τ q) =
        (∏ p ∈ Finset.univ.erase j, gT (τ (.mag p))) * c0 ^ (Finset.univ.erase j).card := by
      rw [magS, Finset.prod_image fun a _ b _ e => mag_injective e, ← Finset.prod_const,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ => magicStateT_apply _
    have e2 : ∏ p, gT (τ (.mag p)) =
        gT (τ (.mag j)) * ∏ p ∈ Finset.univ.erase j, gT (τ (.mag p)) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    rw [e1] at hp
    have hE : (∏ p ∈ Finset.univ.erase j, gT (τ (.mag p))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => gT_ne_zero _
    rw [e2]
    calc v τ / (gT (τ (.mag j)) * ∏ p ∈ Finset.univ.erase j, gT (τ (.mag p))) *
          ((∏ _q ∈ magS (R := R) j, magicStateT 0) * gT (τ (.mag j)))
        = (v τ * ∏ _q ∈ magS (R := R) j, magicStateT 0) /
            ∏ p ∈ Finset.univ.erase j, gT (τ (.mag p)) := by
          field_simp [gT_ne_zero (τ (.mag j))]
      _ = _ := by rw [hp]; field_simp
  have hτ : (τ + magShift y : DQ R → F2) (.mag j) = τ (.mag j) := by
    rw [Pi.add_apply]
    change τ (.mag j) + y j = _
    rw [hy, add_zero]
  have h1 := key (τ + magShift y)
  rw [reset_magShift j y hy, hτ, ← key τ] at h1
  exact mul_right_cancel₀ (mul_ne_zero hK (gT_ne_zero _)) h1

/-- **The gadget outputs `|T⟩` on inputs in `|T⟩` on every magic qubit but one**, on every
branch, with the corrections chosen on the true records. -/
theorem gadget_facT (v : (DQ R → F2) → ℂ) (j : Q15) (h : ∀ p, p ≠ j → FacT v (.mag p))
    (r m : DL → Bool) (hr : ∀ p, r (.mz p) = m (.mz p)) (hs : synR r = synR m) :
    FacT (kr 0 r m DistillCircuit.prog *ᵥ v) (.info 0) := by
  by_cases hm : Valid m
  · obtain ⟨hψ, hχ⟩ := gadget_input v j h
    exact gadget_output_T 0 r m v (fun _ => noPauli_zero) hm j _ hψ hχ (fun p _ => hr p)
      (by rw [hs])
  · rw [kr_eq_zero_of_not_valid r m hm, zero_mulVec]
    exact facT_zero _

end Gadget

/-! ### Factories -/

/-- **A magic-state factory**: a Clifford circuit with causal feed-forward on its own qubits, all
locations in the `Z` basis, whose input qubits (the *leaves*) are never prepared, with an output
qubit and a family of malignant sets of leaves; on every branch, with its corrections chosen on
the record of the branch, it outputs `|T⟩` when the bad leaves contain no malignant set and the
other leaves are in `|T⟩` (`output`). -/
structure Fac where
  /-- The qubits. -/
  Q : Type
  [fQ : Fintype Q]
  [dQ : DecidableEq Q]
  /-- The locations. -/
  L : Type
  [fL : Fintype L]
  [dL : DecidableEq L]
  /-- The leaves (the raw magic states). -/
  Lv : Type
  [fLv : Fintype Lv]
  [dLv : DecidableEq Lv]
  /-- The program. -/
  prog : List (L × Op Q)
  nodup : (prog.map Prod.fst).Nodup
  complete : ∀ l, l ∈ prog.map Prod.fst
  /-- The Hadamard flags. -/
  had : L → Bool
  /-- The phase flags on a record. -/
  ph : (L → Bool) → L → Bool
  /-- The dagger flags. -/
  dg : L → Bool
  /-- The time order. -/
  rk : L → ℕ
  /-- A bound on the ranks. -/
  D : ℕ
  rk_lt : ∀ l, rk l < D
  sorted : prog.Pairwise fun x y => rk x.1 ≤ rk y.1
  flags : ∀ r r' l, (∀ j, rk j < rk l → r j = r' j) → ph r l = ph r' l
  /-- The output qubit. -/
  out : Q
  /-- The leaf qubits. -/
  leaf : Lv → Q
  leaf_inj : Function.Injective leaf
  pf : ∀ r, PrepFirstH (fun l => had l || ph r l) (Set.range leaf) prog
  out_mem : out ∈ Set.range leaf ∪ prepSet prog
  /-- The number of rounds. -/
  dep : ℕ
  /-- The malignant sets of leaves. -/
  mal : Finset (Finset Lv)
  card_mal : mal.card ≤ 105 ^ (2 ^ dep - 1)
  card_S : ∀ S ∈ mal, S.card = 2 ^ dep
  output : ∀ B : Finset Lv, (∀ S ∈ mal, ¬ S ⊆ B) → ∀ ψ : (Q → F2) → ℂ,
    (∀ x, x ∉ B → FacT ψ (leaf x)) → ∀ m : L → Bool,
      FacT (skprod (fun _ => false) had (ph (qrec (fun _ => false) 0 prog m)) dg 0 prog m *ᵥ ψ)
        out

attribute [instance] Fac.fQ Fac.dQ Fac.fL Fac.dL Fac.fLv Fac.dLv

namespace Fac

/-- **The Kraus operator of the branch `m` of a factory**, its corrections chosen on the record
of the branch. -/
noncomputable def kraus (F : Fac) (m : F.L → Bool) : Matrix (F.Q → F2) (F.Q → F2) ℂ :=
  skprod (fun _ => false) F.had (F.ph (qrec (fun _ => false) 0 F.prog m)) F.dg 0 F.prog m

/-- **No distillation**: the output is the leaf, which is malignant. -/
def leaf0 : Fac where
  Q := Unit
  L := Empty
  Lv := Unit
  prog := []
  nodup := List.nodup_nil
  complete l := l.elim
  had _ := false
  ph _ _ := false
  dg _ := false
  rk _ := 0
  D := 0
  rk_lt l := l.elim
  sorted := List.Pairwise.nil
  flags _ _ l := l.elim
  out := ()
  leaf := id
  leaf_inj := Function.injective_id
  pf _ := trivial
  out_mem := Or.inl ⟨(), rfl⟩
  dep := 0
  mal := {{()}}
  card_mal := by simp
  card_S := by simp
  output B hB ψ hψ m := by
    have hB' : () ∉ B := fun h => hB {()} (Finset.mem_singleton_self _)
      (Finset.singleton_subset_iff.mpr h)
    have e : skprod (fun _ => false) (fun _ : Empty => false) (fun _ => false) (fun _ => false) 0
        ([] : List (Empty × Op Unit)) m = 1 := rfl
    rw [e, one_mulVec]
    exact hψ () hB'

end Fac

/-! ### One more round of distillation -/

section Step

variable (F : Fac)

/-- The index of a magic input of the gadget. -/
noncomputable def idx (p : Q15) : ℕ := (ptE.symm p).val

theorem idx_lt (p : Q15) : idx p < 15 := (ptE.symm p).isLt

theorem idx_injective : Function.Injective idx := fun _ _ h =>
  ptE.symm.injective (Fin.ext h)

/-- **The copy `p` of the factory inside the next round**: its output is the magic input `p`
of the gadget, its other qubits are in the environment of the gadget. -/
def subQ (p : Q15) (q : F.Q) : DQ (Q15 × F.Q) := if q = F.out then .mag p else .env (p, q)

theorem subQ_injective (p : Q15) : Function.Injective (subQ F p) := by
  intro q q' h
  unfold subQ at h
  by_cases hq : q = F.out <;> by_cases hq' : q' = F.out
  · rw [hq, hq']
  · simp [hq, hq'] at h
  · simp [hq, hq'] at h
  · simp only [hq, hq', ↓reduceIte, DQ.env.injEq, Prod.mk.injEq, true_and] at h
    exact h

theorem subQ_eq_imp {p p' : Q15} {q q' : F.Q} (h : subQ F p q = subQ F p' q') : p = p' := by
  unfold subQ at h
  split_ifs at h <;> simp_all

/-- The embedding of the leaves of a copy. -/
def pe {α : Type} (p : Q15) : α ↪ Q15 × α := ⟨fun x => (p, x), fun _ _ h => (Prod.mk.inj h).2⟩

/-- The program of the copy `p`. -/
def subProg (p : Q15) : List ((Q15 × F.L ⊕ DL) × Op (DQ (Q15 × F.Q))) :=
  F.prog.map fun x => (Sum.inl (p, x.1), x.2.map (subQ F p) (subQ_injective F p))

/-- The program of the next round: the fifteen copies, then the gadget. -/
noncomputable def stepProg : List ((Q15 × F.L ⊕ DL) × Op (DQ (Q15 × F.Q))) :=
  (List.finRange 15).flatMap (fun k => subProg F (ptE k)) ++
    (DistillCircuit.prog : List (DL × Op (DQ (Q15 × F.Q)))).map fun x => (Sum.inr x.1, x.2)

/-- The unordered pairs of magic inputs. -/
noncomputable def pairsQ : Finset (Q15 × Q15) := Finset.univ.filter fun pp => idx pp.1 < idx pp.2

theorem card_pairsQ : (pairsQ).card = 105 := by
  have : pairsQ = (Finset.univ.filter fun kk : Fin 15 × Fin 15 => kk.1 < kk.2).map
      (ptE.prodCongr ptE).toEmbedding := by
    ext ⟨p, p'⟩
    simp only [pairsQ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Prod.exists]
    constructor
    · intro h
      exact ⟨ptE.symm p, ptE.symm p', h, by simp⟩
    · rintro ⟨a, b, hab, he⟩
      obtain ⟨rfl, rfl⟩ : ptE a = p ∧ ptE b = p' := by simpa using he
      simpa [idx] using hab
  rw [this, Finset.card_map]
  decide

/-- The malignant sets of the next round: a malignant set of two distinct copies. -/
noncomputable def stepMal : Finset (Finset (Q15 × F.Lv)) :=
  pairsQ.biUnion fun pp => (F.mal ×ˢ F.mal).image fun SS => SS.1.map (pe pp.1) ∪ SS.2.map (pe pp.2)

theorem card_stepMal : (stepMal F).card ≤ 105 ^ (2 ^ (F.dep + 1) - 1) := by
  calc (stepMal F).card ≤ ∑ _pp ∈ pairsQ, (F.mal ×ˢ F.mal).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
    _ = 105 * (F.mal.card * F.mal.card) := by rw [Finset.sum_const, card_pairsQ,
        Finset.card_product, smul_eq_mul]
    _ ≤ 105 * (105 ^ (2 ^ F.dep - 1) * 105 ^ (2 ^ F.dep - 1)) := by
        gcongr <;> exact F.card_mal
    _ = 105 ^ (2 ^ (F.dep + 1) - 1) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        have : 1 ≤ 2 ^ F.dep := Nat.one_le_two_pow
        rw [pow_succ]
        omega

theorem card_S_stepMal : ∀ S ∈ stepMal F, S.card = 2 ^ (F.dep + 1) := by
  intro S hS
  simp only [stepMal, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product] at hS
  obtain ⟨pp, hpp, ⟨S1, S2⟩, ⟨h1, h2⟩, rfl⟩ := hS
  have hne : pp.1 ≠ pp.2 := fun e => by
    simp only [pairsQ, Finset.mem_filter, Finset.mem_univ, true_and, e] at hpp
    exact lt_irrefl _ hpp
  rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, F.card_S _ h1,
    F.card_S _ h2, pow_succ]
  · ring
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, -, hb⟩ := Finset.mem_map.mp hx'
    exact hne (congrArg Prod.fst hb).symm

/-- The Hadamard flags of the next round. -/
def stepHad : Q15 × F.L ⊕ DL → Bool := Sum.elim (fun pl => F.had pl.2) hadF

/-- The phase flags of the next round: each copy and the gadget read their own records. -/
def stepPh (r : Q15 × F.L ⊕ DL → Bool) : Q15 × F.L ⊕ DL → Bool :=
  Sum.elim (fun pl => F.ph (fun l => r (.inl (pl.1, l))) pl.2) (phF fun d => r (.inr d))

/-- The dagger flags of the next round. -/
def stepDg : Q15 × F.L ⊕ DL → Bool := Sum.elim (fun pl => F.dg pl.2) dgF

/-- The ranks of the next round: the copies one after the other, then the gadget. -/
noncomputable def stepRk : Q15 × F.L ⊕ DL → ℕ :=
  Sum.elim (fun pl => idx pl.1 * F.D + F.rk pl.2) fun d => 15 * F.D + DistillCircuit.rk d

/-- The leaves of the next round. -/
def stepLeaf (x : Q15 × F.Lv) : DQ (Q15 × F.Q) := subQ F x.1 (F.leaf x.2)

theorem rk_le_eleven (d : DL) : DistillCircuit.rk d ≤ 11 := by
  cases d <;> simp [DistillCircuit.rk]

theorem mem_subProg {p : Q15} {l : F.L} {op : Op F.Q} (h : (l, op) ∈ F.prog) :
    ((Sum.inl (p, l) : Q15 × F.L ⊕ DL), op.map (subQ F p) (subQ_injective F p)) ∈ stepProg F :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨ptE.symm p, List.mem_finRange _, by
    rw [Equiv.apply_symm_apply]
    exact List.mem_map.mpr ⟨(l, op), h, rfl⟩⟩)

theorem mem_stepProg_inr {d : DL} {op : Op (DQ (Q15 × F.Q))}
    (h : (d, op) ∈ (DistillCircuit.prog : List (DL × Op (DQ (Q15 × F.Q))))) :
    ((Sum.inr d : Q15 × F.L ⊕ DL), op) ∈ stepProg F :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(d, op), h, rfl⟩)

theorem stepProg_nodup : ((stepProg F).map Prod.fst).Nodup := by
  rw [stepProg, List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · rw [subProg, List.map_map]
      have : (Prod.fst ∘ fun x : F.L × Op F.Q => ((Sum.inl (ptE k, x.1) : Q15 × F.L ⊕ DL),
          x.2.map (subQ F (ptE k)) (subQ_injective F (ptE k)))) =
          (fun l => (Sum.inl (ptE k, l) : Q15 × F.L ⊕ DL)) ∘ Prod.fst := rfl
      rw [this, ← List.map_map]
      exact F.nodup.map fun a b h => (Prod.mk.inj (Sum.inl_injective h)).2
    · refine (List.nodup_finRange 15).imp fun {k k'} hne => ?_
      intro x hx hx'
      simp only [subProg, List.map_map, List.mem_map, Function.comp_apply] at hx hx'
      obtain ⟨y, -, rfl⟩ := hx
      obtain ⟨y', -, he⟩ := hx'
      exact hne (ptE.injective (Prod.mk.inj (Sum.inl_injective he)).1.symm)
  · rw [List.map_map]
    have : (Prod.fst ∘ fun x : DL × Op (DQ (Q15 × F.Q)) => ((Sum.inr x.1 : Q15 × F.L ⊕ DL),
        x.2)) = Sum.inr ∘ Prod.fst := rfl
    rw [this, ← List.map_map, map_fst_prog]
    exact labs_nodup.map Sum.inr_injective
  · intro a ha b hb
    simp only [List.mem_map, List.mem_flatMap, subProg] at ha hb
    obtain ⟨_, ⟨_, _, ⟨y, _, rfl⟩⟩, rfl⟩ := ha
    obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hb
    simp

theorem stepProg_complete (l : Q15 × F.L ⊕ DL) : l ∈ (stepProg F).map Prod.fst := by
  rcases l with ⟨p, l⟩ | d
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (F.complete l)
    exact List.mem_map.mpr ⟨_, mem_subProg F hx, rfl⟩
  · have := mem_labs d
    rw [← map_fst_prog (R := Q15 × F.Q)] at this
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp this
    exact List.mem_map.mpr ⟨_, mem_stepProg_inr F hx, rfl⟩

theorem stepRk_lt (l : Q15 × F.L ⊕ DL) : stepRk F l < 15 * F.D + 12 := by
  rcases l with ⟨p, l⟩ | d
  · have h1 := F.rk_lt l
    have h2 : idx p + 1 ≤ 15 := idx_lt p
    have h3 : (idx p + 1) * F.D ≤ 15 * F.D := Nat.mul_le_mul_right _ h2
    simp only [stepRk, Sum.elim_inl]
    nlinarith
  · have := rk_le_eleven d
    simp only [stepRk, Sum.elim_inr]
    omega

theorem stepProg_sorted :
    (stepProg F).Pairwise fun x y => stepRk F x.1 ≤ stepRk F y.1 := by
  rw [stepProg, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · refine pairwise_flatMap_blocks (List.finRange 15) (fun k => subProg F (ptE k))
      (fun x => stepRk F x.1) (fun k => k.val) F.D (List.pairwise_lt_finRange 15)
      (fun k _ => ?_) (fun k _ x hx => ?_)
    · rw [subProg, List.pairwise_map]
      refine F.sorted.imp fun h => ?_
      simp only [stepRk, Sum.elim_inl]
      omega
    · simp only [subProg, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      have := F.rk_lt y.1
      simp only [stepRk, Sum.elim_inl, idx, Equiv.symm_apply_apply]
      constructor
      · omega
      · rw [Nat.succ_mul]
        omega
  · rw [List.pairwise_map]
    refine prog_sorted.imp fun h => ?_
    simp only [stepRk, Sum.elim_inr]
    omega
  · intro a ha b hb
    simp only [List.mem_map, List.mem_flatMap, subProg] at ha hb
    obtain ⟨k, -, y, -, rfl⟩ := ha
    obtain ⟨z, -, rfl⟩ := hb
    have h1 := F.rk_lt y.1
    have h2 : idx (ptE k) + 1 ≤ 15 := idx_lt _
    have h3 : (idx (ptE k) + 1) * F.D ≤ 15 * F.D := Nat.mul_le_mul_right _ h2
    simp only [stepRk, Sum.elim_inl, Sum.elim_inr]
    nlinarith

theorem stepPh_flags (r r' : Q15 × F.L ⊕ DL → Bool) (l : Q15 × F.L ⊕ DL)
    (h : ∀ j, stepRk F j < stepRk F l → r j = r' j) : stepPh F r l = stepPh F r' l := by
  rcases l with ⟨p, l⟩ | d
  · refine F.flags _ _ l fun j hj => h (.inl (p, j)) ?_
    simp only [stepRk, Sum.elim_inl]
    omega
  · exact (causal_circ (R := Q15 × F.Q).flags (fun d => r (.inr d)) (fun d => r' (.inr d)) d
      fun j hj => h (.inr j) (by change 15 * F.D + _ < 15 * F.D + _; omega)).2

/-! #### Preparation before use -/

theorem mem_stage_of_mem_prog {R : Type} {x : DL × Op (DQ R)}
    (hx : x ∈ (DistillCircuit.prog : List (DL × Op (DQ R)))) :
    ∃ i, x ∈ (DistillCircuit.stage i : List (DL × Op (DQ R))) := by
  simp only [DistillCircuit.prog, List.mem_append] at hx
  rcases hx with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩, ⟨6, h⟩, ⟨7, h⟩, ⟨8, h⟩, ⟨9, h⟩,
    ⟨10, h⟩, ⟨11, h⟩]

theorem supp_ne_env_stage {R : Type} (i : Fin 12) :
    ∀ x ∈ (DistillCircuit.stage i : List (DL × Op (DQ R))), ∀ q ∈ x.2.supp, ∀ e, q ≠ DQ.env e := by
  fin_cases i <;>
    simp [DistillCircuit.stage, DistillCircuit.st0, DistillCircuit.st1, DistillCircuit.st2,
      DistillCircuit.st3, DistillCircuit.st4, DistillCircuit.st5, DistillCircuit.st6,
      DistillCircuit.st7, DistillCircuit.st8, DistillCircuit.st9, DistillCircuit.st10,
      DistillCircuit.st11, DistillCircuit.fanL, DistillCircuit.layerL, List.mem_flatMap,
      fanOp, Op.supp] <;>
    aesop

theorem prepFirstH_preps {Q L : Type} (had : L → Bool) :
    ∀ {S : Set Q} {P : List (L × Op Q)}, (∀ x ∈ P, ∃ q, x.2 = .prep q) → PrepFirstH had S P
  | _, [], _ => trivial
  | _, (l, op) :: P, h => by
    obtain ⟨q, hq⟩ := h (l, op) List.mem_cons_self
    simp only at hq
    subst hq
    change PrepFirstH had (insert q _) P
    exact prepFirstH_preps had fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- **The gadget prepares before use**, its magic inputs being given. -/
theorem gadget_pf {R L' : Type} (f : DL → L') (had : L' → Bool) {S : Set (DQ R)}
    (hS : ∀ p, DQ.mag p ∈ S) :
    PrepFirstH had S ((DistillCircuit.prog : List (DL × Op (DQ R))).map
      fun x => (f x.1, x.2)) := by
  have hmem : ∀ x, x ∈ (DistillCircuit.st2 ++ (DistillCircuit.st3 ++ (DistillCircuit.st4 ++
      (DistillCircuit.st5 ++ (DistillCircuit.st6 ++ (DistillCircuit.st7 ++ (DistillCircuit.st8 ++
      (DistillCircuit.st9 ++ (DistillCircuit.st10 ++ DistillCircuit.st11))))))))).map
        (fun x : DL × Op (DQ R) => (f x.1, x.2)) →
      ∃ y ∈ (DistillCircuit.prog : List (DL × Op (DQ R))), y.2 = x.2 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    refine ⟨y, ?_, rfl⟩
    simp only [DistillCircuit.prog, List.append_assoc]
    exact List.mem_append_right _ (List.mem_append_right _ hy)
  simp only [DistillCircuit.prog, List.append_assoc, List.map_append]
  refine PrepFirstH.append (prepFirstH_preps had fun x hx => ?_)
    (PrepFirstH.append (prepFirstH_preps had fun x hx => ?_) (prepFirstH_of_supp had ?_))
  · simp only [DistillCircuit.st0, DistillCircuit.layerL, List.map_map, List.mem_map] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact ⟨_, rfl⟩
  · simp only [DistillCircuit.st1, DistillCircuit.layerL, List.map_map, List.mem_map] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact ⟨_, rfl⟩
  · intro x hx q hq
    rw [← List.map_append, ← List.map_append, ← List.map_append, ← List.map_append,
      ← List.map_append, ← List.map_append, ← List.map_append, ← List.map_append,
      ← List.map_append] at hx
    obtain ⟨y, hy, hyx⟩ := hmem x hx
    obtain ⟨i, hi⟩ := mem_stage_of_mem_prog hy
    have hne := supp_ne_env_stage i y hi q (hyx ▸ hq)
    cases q with
    | code p =>
      refine Or.inl (Or.inr ⟨f (DL.prepC p), ?_⟩)
      exact List.mem_map.mpr ⟨(DL.prepC p, .prep (.code p)),
        List.mem_map.mpr ⟨ptE.symm p, List.mem_finRange _, by simp⟩, rfl⟩
    | mag p => exact Or.inl (Or.inl (hS p))
    | info i =>
      refine Or.inr ⟨f (DL.prepI i), ?_⟩
      exact List.mem_map.mpr ⟨(DL.prepI i, .prep (.info i)),
        List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, rfl⟩
    | env e => exact absurd rfl (hne e)

theorem prepFirstH_flatMap {Q L J : Type} (had : L → Bool) {S : Set Q} (blk : J → List (L × Op Q)) :
    ∀ (js : List J), (∀ j ∈ js, PrepFirstH had S (blk j)) → PrepFirstH had S (js.flatMap blk)
  | [], _ => trivial
  | j :: js, h => by
    rw [List.flatMap_cons]
    exact PrepFirstH.append (h j List.mem_cons_self)
      ((prepFirstH_flatMap had blk js fun j' hj' => h j' (List.mem_cons_of_mem _ hj')).mono
        Set.subset_union_left)

theorem subProg_eq (p : Q15) : subProg F p =
    (F.prog.map fun x => (x.1, x.2.map (subQ F p) (subQ_injective F p))).map
      fun x => ((Sum.inl (p, x.1) : Q15 × F.L ⊕ DL), x.2) := by
  simp [subProg, List.map_map, Function.comp_def]

theorem stepPf (r : Q15 × F.L ⊕ DL → Bool) :
    PrepFirstH (fun l => stepHad F l || stepPh F r l) (Set.range (stepLeaf F)) (stepProg F) := by
  rw [stepProg]
  refine PrepFirstH.append (prepFirstH_flatMap _ _ _ fun k _ => ?_) ?_
  · rw [subProg_eq]
    refine MInj.prepFirstH_map (fun l => (Sum.inl (ptE k, l) : Q15 × F.L ⊕ DL)) _ ?_
    refine (prepFirstH_mapQ (subQ_injective F (ptE k)) _
      (F.pf fun l => r (.inl (ptE k, l)))).mono ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(ptE k, x), rfl⟩
  · have hmag : ∀ p, (DQ.mag p : DQ (Q15 × F.Q)) ∈ Set.range (stepLeaf F) ∪
        prepSet ((List.finRange 15).flatMap fun k => subProg F (ptE k)) := by
      intro p
      have hm : DQ.mag p = subQ F p F.out := by simp [subQ]
      rcases F.out_mem with ⟨x, hx⟩ | ⟨l, hl⟩
      · exact Or.inl ⟨(p, x), by rw [stepLeaf, hx, ← hm]⟩
      · refine Or.inr ⟨.inl (p, l), ?_⟩
        rw [hm]
        exact List.mem_flatMap.mpr ⟨ptE.symm p, List.mem_finRange _, by
          rw [Equiv.apply_symm_apply]
          exact List.mem_map.mpr ⟨(l, .prep F.out), hl, rfl⟩⟩
    exact gadget_pf (R := Q15 × F.Q) (L' := Q15 × F.L ⊕ DL) Sum.inr _ hmag

theorem stepOut_mem :
    (DQ.info 0 : DQ (Q15 × F.Q)) ∈ Set.range (stepLeaf F) ∪ prepSet (stepProg F) := by
  have h1 : (DL.prepI 0, Op.prep (DQ.info 0)) ∈
      (DistillCircuit.st1 : List (DL × Op (DQ (Q15 × F.Q)))) :=
    List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩
  refine Or.inr ⟨.inr (.prepI 0), mem_stepProg_inr F ?_⟩
  simp only [DistillCircuit.prog, List.mem_append, h1, true_or, or_true]

/-! #### The records -/

theorem any_meas_iff {Q L : Type} [DecidableEq L] (P : List (L × Op Q)) (l : L) :
    (P.any fun x => decide (x.1 = l) && isMeas x.2) = true ↔
      ∃ op, (l, op) ∈ P ∧ isMeas op = true := by
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl, h⟩
    exact ⟨x.2, hx, h⟩
  · rintro ⟨op, hx, h⟩
    exact ⟨(l, op), hx, rfl, h⟩

theorem isMeas_map {Q Q' : Type} (g : Q → Q') (hg : Function.Injective g) (op : Op Q) :
    isMeas (op.map g hg) = isMeas op := by
  cases op <;> rfl

theorem stepRec_inl (m : Q15 × F.L ⊕ DL → Bool) (p : Q15) (l : F.L) :
    qrec (fun _ => false) 0 (stepProg F) m (.inl (p, l)) =
      qrec (fun _ => false) 0 F.prog (fun l => m (.inl (p, l))) l := by
  rw [qrec_zero _ _ (stepProg_nodup F), qrec_zero _ _ F.nodup]
  have : (∃ op, ((Sum.inl (p, l) : Q15 × F.L ⊕ DL), op) ∈ stepProg F ∧ isMeas op = true) ↔
      ∃ op, (l, op) ∈ F.prog ∧ isMeas op = true := by
    constructor
    · rintro ⟨op, hop, hm⟩
      rw [stepProg, List.mem_append] at hop
      rcases hop with hop | hop
      · simp only [List.mem_flatMap, subProg, List.mem_map] at hop
        obtain ⟨k, -, y, hy, he⟩ := hop
        simp only [Prod.mk.injEq, Sum.inl.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        exact ⟨y.2, hy, by rwa [isMeas_map] at hm⟩
      · simp at hop
    · rintro ⟨op, hop, hm⟩
      exact ⟨_, mem_subProg F hop, by rwa [isMeas_map]⟩
  by_cases h : ∃ op, (l, op) ∈ F.prog ∧ isMeas op = true
  · rw [ite_eq_left ((any_meas_iff _ _).mpr (this.mpr h)), ite_eq_left ((any_meas_iff _ _).mpr h)]
  · rw [ite_eq_right fun h' => h (this.mp ((any_meas_iff _ _).mp h')),
      ite_eq_right fun h' => h ((any_meas_iff _ _).mp h')]

theorem stepRec_meas (m : Q15 × F.L ⊕ DL → Bool) {d : DL} {q : DQ (Q15 × F.Q)}
    (hd : (d, .meas q) ∈ (DistillCircuit.prog : List (DL × Op (DQ (Q15 × F.Q))))) :
    qrec (fun _ => false) 0 (stepProg F) m (.inr d) = m (.inr d) := by
  rw [qrec_zero _ _ (stepProg_nodup F)]
  exact ite_eq_left ((any_meas_iff _ _).mpr ⟨_, mem_stepProg_inr F hd, rfl⟩)

theorem mz_mem (p : Q15) :
    (DL.mz p, .meas (.mag p)) ∈ (DistillCircuit.prog : List (DL × Op (DQ (Q15 × F.Q)))) := by
  have h1 : (DL.mz p, Op.meas (DQ.mag p)) ∈
      (DistillCircuit.st5 : List (DL × Op (DQ (Q15 × F.Q)))) :=
    List.mem_map.mpr ⟨ptE.symm p, List.mem_finRange _, by simp⟩
  simp only [DistillCircuit.prog, List.mem_append, h1, true_or, or_true]

theorem ms_mem (k : Fin 4) :
    (DL.ms k, .meas (.info k.succ)) ∈ (DistillCircuit.prog : List (DL × Op (DQ (Q15 × F.Q)))) := by
  have h1 : (DL.ms k, Op.meas (DQ.info k.succ)) ∈
      (DistillCircuit.st10 : List (DL × Op (DQ (Q15 × F.Q)))) :=
    List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩
  simp only [DistillCircuit.prog, List.mem_append, h1, true_or, or_true]

/-! #### Copies acting on disjoint qubits -/

theorem skprod_flatMap_mulVec {Q L J : Type} [Fintype Q] [DecidableEq Q]
    (β had ph dg : L → Bool) (Fl : L → Fault) (blk : J → List (L × Op Q)) (m : L → Bool) :
    ∀ (js : List J) (v : (Q → F2) → ℂ), skprod β had ph dg Fl (js.flatMap blk) m *ᵥ v =
      js.foldl (fun v j => skprod β had ph dg Fl (blk j) m *ᵥ v) v
  | [], v => by simp [skprod]
  | j :: js, v => by
    rw [List.flatMap_cons, skprod_append_mulVec, List.foldl_cons,
      skprod_flatMap_mulVec β had ph dg Fl blk m js]

theorem foldl_facT_of_ne {J Q Q₀ : Type} [Fintype Q] [DecidableEq Q] [Fintype Q₀] (g : J → Q₀ → Q)
    (hg : ∀ j, Function.Injective (g j))
    (K : J → Matrix (Q₀ → F2) (Q₀ → F2) ℂ) {q : Q} :
    ∀ (js : List J), (∀ j ∈ js, ∀ a, g j a ≠ q) → ∀ v, FacT v q →
      FacT (js.foldl (fun v j => liftM (g j) (K j) *ᵥ v) v) q
  | [], _, _, h => h
  | j :: js, hq, _, h => foldl_facT_of_ne g hg K js
      (fun j' hj' => hq j' (List.mem_cons_of_mem _ hj')) _
      (facT_liftM_of_ne (hg j) (hq j List.mem_cons_self) (K j) h)

theorem foldl_zeroAt {J Q Q₀ : Type} [Fintype Q] [DecidableEq Q] [Fintype Q₀] (g : J → Q₀ → Q)
    (hg : ∀ j, Function.Injective (g j))
    (K : J → Matrix (Q₀ → F2) (Q₀ → F2) ℂ) {q : Q} :
    ∀ (js : List J), (∀ j ∈ js, ∀ a, g j a ≠ q) → ∀ v, ZeroAt v q →
      ZeroAt (js.foldl (fun v j => liftM (g j) (K j) *ᵥ v) v) q
  | [], _, _, h => h
  | j :: js, hq, _, h => foldl_zeroAt g hg K js
      (fun j' hj' => hq j' (List.mem_cons_of_mem _ hj')) _
      (zeroAt_liftM (hg j) (hq j List.mem_cons_self) (K j) h)

/-- **Copies of a factory on disjoint qubits**: each good copy outputs `|T⟩`. -/
theorem seq_facT {J Q : Type} [Fintype Q] [DecidableEq Q] (F : Fac) (g : J → F.Q → Q)
    (hg : ∀ j, Function.Injective (g j)) (hd : ∀ j j' a b, g j a = g j' b → j = j')
    (B : J → Finset F.Lv) (mj : J → F.L → Bool) :
    ∀ (js : List J), js.Nodup → ∀ v, (∀ j ∈ js, ∀ x, x ∉ B j → FacT v (g j (F.leaf x))) →
      ∀ j ∈ js, (∀ S ∈ F.mal, ¬ S ⊆ B j) →
        FacT (js.foldl (fun v j => liftM (g j) (F.kraus (mj j)) *ᵥ v) v) (g j F.out)
  | [], _, _, _, j, hj, _ => absurd hj List.not_mem_nil
  | j0 :: js, hn, v, hv, j, hj, hgood => by
    rw [List.nodup_cons] at hn
    rw [List.foldl_cons]
    have hv1 : ∀ j' ∈ js, ∀ x, x ∉ B j' →
        FacT (liftM (g j0) (F.kraus (mj j0)) *ᵥ v) (g j' (F.leaf x)) := by
      intro j' hj' x hx
      refine facT_liftM_of_ne (hg j0) (fun a e => ?_) _ (hv j' (List.mem_cons_of_mem _ hj') x hx)
      exact hn.1 (hd j0 j' a _ e ▸ hj')
    rcases List.mem_cons.mp hj with rfl | hj
    · refine foldl_facT_of_ne g hg (fun j => F.kraus (mj j)) js (fun j' hj' a e => ?_) _ ?_
      · exact hn.1 (hd j' j a _ e ▸ hj')
      · refine facT_liftM_out (hg j) F.out _ v fun σ => ?_
        exact F.output (B j) hgood _ (fun x hx => facT_slice (hg j)
          (hv j List.mem_cons_self x hx) σ) (mj j)
    · exact seq_facT F g hg hd B mj js hn.2 _ hv1 j hj hgood

/-! #### The output of the next round -/

/-- **One more round of distillation is correct**: with at most one bad copy, the gadget outputs
`|T⟩` on every branch. -/
theorem step_output (B : Finset (Q15 × F.Lv)) (hB : ∀ S ∈ stepMal F, ¬ S ⊆ B)
    (ψ : (DQ (Q15 × F.Q) → F2) → ℂ) (hψ : ∀ x, x ∉ B → FacT ψ (stepLeaf F x))
    (m : Q15 × F.L ⊕ DL → Bool) :
    FacT (skprod (fun _ => false) (stepHad F) (stepPh F (qrec (fun _ => false) 0 (stepProg F) m))
      (stepDg F) 0 (stepProg F) m *ᵥ ψ) (.info 0) := by
  set R := qrec (fun _ => false) 0 (stepProg F) m with hR
  let Bs : Q15 → Finset F.Lv := fun p => Finset.univ.filter fun x => (p, x) ∈ B
  have hsub : ∀ (p : Q15) (S : Finset F.Lv), S ⊆ Bs p → S.map (pe p) ⊆ B := by
    intro p S hS x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have := hS hy
    simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hpair : ∀ p p' : Q15, idx p < idx p' → ∀ S ∈ F.mal, ∀ S' ∈ F.mal,
      S.map (pe p) ∪ S'.map (pe p') ∈ stepMal F := by
    intro p p' h S hS S' hS'
    refine Finset.mem_biUnion.mpr ⟨(p, p'), ?_, Finset.mem_image.mpr
      ⟨(S, S'), Finset.mem_product.mpr ⟨hS, hS'⟩, rfl⟩⟩
    simp only [pairsQ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  obtain ⟨j, hj⟩ : ∃ j, ∀ p, p ≠ j → ∀ S ∈ F.mal, ¬ S ⊆ Bs p := by
    by_contra hc
    push Not at hc
    obtain ⟨p1, -, S1, hS1, h1⟩ := hc (ptE 0)
    obtain ⟨p2, hne, S2, hS2, h2⟩ := hc p1
    rcases lt_or_gt_of_ne (fun e => hne (idx_injective e)) with hlt | hlt
    · exact hB _ (hpair p2 p1 hlt S2 hS2 S1 hS1)
        (Finset.union_subset (hsub _ _ h2) (hsub _ _ h1))
    · exact hB _ (hpair p1 p2 hlt S1 hS1 S2 hS2)
        (Finset.union_subset (hsub _ _ h1) (hsub _ _ h2))
  have hblk : ∀ k : Fin 15, skprod (fun _ => false) (stepHad F) (stepPh F R) (stepDg F) 0
      (subProg F (ptE k)) m = liftM (subQ F (ptE k)) (F.kraus fun l => m (.inl (ptE k, l))) := by
    intro k
    have e1 : (stepPh F R ∘ fun l => (Sum.inl (ptE k, l) : Q15 × F.L ⊕ DL)) =
        F.ph (qrec (fun _ => false) 0 F.prog fun l => m (.inl (ptE k, l))) := by
      funext l
      simp only [Function.comp_apply, stepPh, Sum.elim_inl]
      congr 1
      funext l'
      rw [hR, stepRec_inl]
    rw [subProg_eq, skprod_mapL (fun l => (Sum.inl (ptE k, l) : Q15 × F.L ⊕ DL)), e1, Fac.kraus,
      liftM_skprod]
    rfl
  rw [stepProg, skprod_append_mulVec, skprod_flatMap_mulVec]
  have hfold : (fun v k => skprod (fun _ => false) (stepHad F) (stepPh F R) (stepDg F) 0
      (subProg F (ptE k)) m *ᵥ v) = fun v k =>
        liftM (subQ F (ptE k)) (F.kraus fun l => m (.inl (ptE k, l))) *ᵥ v := by
    funext v k
    rw [hblk]
  rw [hfold]
  set w := (List.finRange 15).foldl (fun v k =>
    liftM (subQ F (ptE k)) (F.kraus fun l => m (.inl (ptE k, l))) *ᵥ v) ψ
  have hw : ∀ p, p ≠ j → FacT w (.mag p) := by
    intro p hp
    have := seq_facT F (fun k => subQ F (ptE k)) (fun k => subQ_injective F _)
      (fun k k' a b e => ptE.injective (subQ_eq_imp F e)) (fun k => Bs (ptE k))
      (fun k l => m (.inl (ptE k, l))) (List.finRange 15) (List.nodup_finRange 15) ψ
      (fun k _ x hx => hψ (ptE k, x) fun h => hx (by simp [Bs, h]))
      (ptE.symm p) (List.mem_finRange _) (by rw [Equiv.apply_symm_apply]; exact hj p hp)
    simpa [subQ] using this
  have hg : skprod (fun _ => false) (stepHad F) (stepPh F R) (stepDg F) 0
      ((DistillCircuit.prog : List (DL × Op (DQ (Q15 × F.Q)))).map
        fun x => ((Sum.inr x.1 : Q15 × F.L ⊕ DL), x.2)) m =
      kr 0 (fun d => R (.inr d)) (fun d => m (.inr d)) DistillCircuit.prog := by
    rw [skprod_mapL Sum.inr]
    rfl
  rw [hg]
  exact gadget_facT w j hw _ _ (fun p => stepRec_meas F m (mz_mem F p))
    (funext fun k => by simp only [synR]; rw [hR, stepRec_meas F m (ms_mem F k)])

theorem stepLeaf_injective : Function.Injective (stepLeaf F) := by
  rintro ⟨p, x⟩ ⟨p', x'⟩ h
  have hp := subQ_eq_imp F h
  subst hp
  exact Prod.ext rfl (F.leaf_inj (subQ_injective F p h))

end Step

namespace Fac

/-- **One more round of distillation**: fifteen copies of `F` feeding the gadget. -/
noncomputable def step (F : Fac) : Fac where
  Q := DQ (Q15 × F.Q)
  L := Q15 × F.L ⊕ DL
  Lv := Q15 × F.Lv
  prog := stepProg F
  nodup := stepProg_nodup F
  complete := stepProg_complete F
  had := stepHad F
  ph := stepPh F
  dg := stepDg F
  rk := stepRk F
  D := 15 * F.D + 12
  rk_lt := stepRk_lt F
  sorted := stepProg_sorted F
  flags := stepPh_flags F
  out := .info 0
  leaf := stepLeaf F
  leaf_inj := stepLeaf_injective F
  pf := stepPf F
  out_mem := stepOut_mem F
  dep := F.dep + 1
  mal := stepMal F
  card_mal := card_stepMal F
  card_S := card_S_stepMal F
  output := step_output F

/-- **The factory of `r` rounds of 15-to-1 distillation.** -/
noncomputable def depth : ℕ → Fac
  | 0 => leaf0
  | r + 1 => (depth r).step

theorem dep_depth : ∀ r, (depth r).dep = r
  | 0 => rfl
  | r + 1 => by
    change (depth r).dep + 1 = r + 1
    rw [dep_depth r]

/-- **The malignant sets of a factory, weighted**: with every leaf of rate at most `ε`, the
malignant sets weigh at most `105 ^ (2 ^ dep - 1) ε ^ (2 ^ dep)`. -/
theorem sum_mal_le (F : Fac) {ω : F.Lv → ℝ} {ε : ℝ} (h0 : ∀ x, 0 ≤ ω x)
    (hε : ∀ x, ω x ≤ ε) (hε0 : 0 ≤ ε) :
    ∑ S ∈ F.mal, ∏ x ∈ S, ω x ≤ 105 ^ (2 ^ F.dep - 1) * ε ^ (2 ^ F.dep) := by
  calc ∑ S ∈ F.mal, ∏ x ∈ S, ω x ≤ ∑ _S ∈ F.mal, ε ^ (2 ^ F.dep) := by
        refine Finset.sum_le_sum fun S hS => ?_
        calc ∏ x ∈ S, ω x ≤ ∏ _x ∈ S, ε := Finset.prod_le_prod₀ (fun x _ => h0 x) fun x _ => hε x
          _ = ε ^ (2 ^ F.dep) := by rw [Finset.prod_const, F.card_S S hS]
    _ = F.mal.card * ε ^ (2 ^ F.dep) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 105 ^ (2 ^ F.dep - 1) * ε ^ (2 ^ F.dep) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast F.card_mal) (pow_nonneg hε0 _)

end Fac

end DistillTower

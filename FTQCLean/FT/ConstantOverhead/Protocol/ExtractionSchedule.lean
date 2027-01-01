/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Circuit

/-!
# Valid schedules of the syndrome-extraction circuit

The extraction circuit of `FTQCLean.FT.ConstantOverhead.Protocol.Circuit` applies the CNOT from data
qubit `q` to the ancilla of check `j` at the time step `τ j q`. The theorems there hold for every
schedule `τ`. A schedule is **valid** when it can be run: every ancilla and every data qubit takes
part in at most one CNOT per time step.

If every check acts on at most `a` qubits and every qubit is in at most `d` checks, a greedy
colouring of the edges of the Tanner graph gives a valid schedule of depth `a + d - 1`
(`exists_valid`): an edge `(j, q)` meets at most `a - 1` other edges at `j` and `d - 1` at `q`, so
one of `a + d - 1` time steps is free. For the `X` checks of `hgp H H` with degrees at most `r`,
the depth is `3 r - 1` (`HGPSSF.exists_hgp_circuit_memory_valid_schedule`).

## Main statements

* `ExtractionSchedule.Valid`: every ancilla and every data qubit is in at most one CNOT per step.
* `ExtractionSchedule.exists_valid`: a valid schedule of depth `a + d - 1` exists.
* `HGPSSF.exists_hgp_circuit_memory_valid_schedule`: the circuit-level single-shot memory on
  `hgp H H` with a valid schedule of depth `3 r - 1`.
-/

open Finset Matrix Relation SingleShot SingleShotPerc

namespace ExtractionSchedule

variable {C Q : Type*}

/-- A **valid schedule**: the CNOTs of every check are at distinct time steps, and so are the
CNOTs of every data qubit. -/
def Valid (H : Matrix C Q F2) {S : ℕ} (τ : C → Q → Fin S) : Prop :=
  (∀ j q q', H j q ≠ 0 → H j q' ≠ 0 → q ≠ q' → τ j q ≠ τ j q') ∧
    (∀ j j' q, H j q ≠ 0 → H j' q ≠ 0 → j ≠ j' → τ j q ≠ τ j' q)

/-- A colouring of the edges in `F` in which edges sharing a check or a qubit differ. -/
def ValidOn (F : Finset (C × Q)) {S : ℕ} (τ : C × Q → Fin S) : Prop :=
  (∀ j q q', (j, q) ∈ F → (j, q') ∈ F → q ≠ q' → τ (j, q) ≠ τ (j, q')) ∧
    (∀ j j' q, (j, q) ∈ F → (j', q) ∈ F → j ≠ j' → τ (j, q) ≠ τ (j', q))

variable [DecidableEq C] [DecidableEq Q]

/-- **Greedy edge colouring.** If every check has at most `a ≥ 1` edges in `E` and every qubit at
most `d ≥ 1`, every subset of `E` has a valid colouring with `a + d - 1` colours. -/
theorem exists_validOn {E : Finset (C × Q)} {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hrow : ∀ j, #(E.filter (·.1 = j)) ≤ a) (hcol : ∀ q, #(E.filter (·.2 = q)) ≤ d) :
    ∀ F ⊆ E, ∃ τ : C × Q → Fin (a + d - 1), ValidOn F τ := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => ⟨0, by omega⟩, fun _ _ _ h => absurd h (notMem_empty _),
      fun _ _ _ h => absurd h (notMem_empty _)⟩
  | insert e F he ih =>
    intro hsub
    obtain ⟨τ, hrowv, hcolv⟩ := ih ((subset_insert _ _).trans hsub)
    have hFE : F ⊆ E := (subset_insert _ _).trans hsub
    have heE : e ∈ E := hsub (mem_insert_self _ _)
    set rowF := F.filter (·.1 = e.1)
    set colF := F.filter (·.2 = e.2)
    have hr : #rowF < a := by
      refine (card_lt_card ((ssubset_iff_of_subset
        (filter_subset_filter (fun x : C × Q => x.1 = e.1) hFE)).2
        ⟨e, mem_filter.2 ⟨heE, rfl⟩, fun h => he (mem_filter.1 h).1⟩)).trans_le (hrow e.1)
    have hc : #colF < d := by
      refine (card_lt_card ((ssubset_iff_of_subset
        (filter_subset_filter (fun x : C × Q => x.2 = e.2) hFE)).2
        ⟨e, mem_filter.2 ⟨heE, rfl⟩, fun h => he (mem_filter.1 h).1⟩)).trans_le (hcol e.2)
    have hforb : #(rowF.image τ ∪ colF.image τ) < #(univ : Finset (Fin (a + d - 1))) := by
      rw [card_univ, Fintype.card_fin]
      have h1 := card_union_le (rowF.image τ) (colF.image τ)
      have h2 : #(rowF.image τ) ≤ #rowF := card_image_le
      have h3 : #(colF.image τ) ≤ #colF := card_image_le
      omega
    obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card hforb
    have hne : ∀ x ∈ F, x ≠ e := fun x hx h => he (h ▸ hx)
    have hupd : ∀ x ∈ F, Function.update τ e k x = τ x := fun x hx =>
      Function.update_of_ne (hne x hx) _ _
    have hrowk : ∀ x ∈ F, x.1 = e.1 → k ≠ τ x := fun x hx h1 h =>
      hk (mem_union_left _ (mem_image.2 ⟨x, mem_filter.2 ⟨hx, h1⟩, h.symm⟩))
    have hcolk : ∀ x ∈ F, x.2 = e.2 → k ≠ τ x := fun x hx h1 h =>
      hk (mem_union_right _ (mem_image.2 ⟨x, mem_filter.2 ⟨hx, h1⟩, h.symm⟩))
    refine ⟨Function.update τ e k, fun j q q' h1 h2 hqq => ?_, fun j j' q h1 h2 hjj => ?_⟩
    · rcases mem_insert.1 h1 with e1 | h1 <;> rcases mem_insert.1 h2 with e2 | h2
      · exact absurd (Prod.mk.inj (e1.trans e2.symm)).2 hqq
      · rw [e1, Function.update_self, hupd _ h2]
        exact hrowk _ h2 (by rw [← e1])
      · rw [e2, Function.update_self, hupd _ h1]
        exact (hrowk _ h1 (by rw [← e2])).symm
      · rw [hupd _ h1, hupd _ h2]
        exact hrowv j q q' h1 h2 hqq
    · rcases mem_insert.1 h1 with e1 | h1 <;> rcases mem_insert.1 h2 with e2 | h2
      · exact absurd (Prod.mk.inj (e1.trans e2.symm)).1 hjj
      · rw [e1, Function.update_self, hupd _ h2]
        exact hcolk _ h2 (by rw [← e1])
      · rw [e2, Function.update_self, hupd _ h1]
        exact (hcolk _ h1 (by rw [← e2])).symm
      · rw [hupd _ h1, hupd _ h2]
        exact hcolv j j' q h1 h2 hjj

omit [DecidableEq C] [DecidableEq Q] in
/-- **Valid schedules exist.** If every check acts on at most `a ≥ 1` qubits and every qubit is
in at most `d ≥ 1` checks, there is a valid schedule of depth `a + d - 1`. -/
theorem exists_valid [Fintype C] [Fintype Q] (H : Matrix C Q F2) {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hrow : ∀ j, #(univ.filter (H j · ≠ 0)) ≤ a) (hcol : ∀ q, #(FlipDecoder.nbr H q) ≤ d) :
    ∃ τ : C → Q → Fin (a + d - 1), Valid H τ := by
  classical
  set E : Finset (C × Q) := univ.filter fun e => H e.1 e.2 ≠ 0
  have hrowE : ∀ j, #(E.filter (·.1 = j)) ≤ a := fun j => by
    refine le_trans (card_le_card_of_injOn Prod.snd (fun x hx => ?_) ?_) (hrow j)
    · rw [Finset.mem_coe, mem_filter, mem_filter] at hx
      rw [Finset.mem_coe, mem_filter]
      exact ⟨mem_univ _, hx.2 ▸ hx.1.2⟩
    · intro x hx y hy h
      rw [Finset.mem_coe, mem_filter] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) h
  have hcolE : ∀ q, #(E.filter (·.2 = q)) ≤ d := fun q => by
    refine le_trans (card_le_card_of_injOn Prod.fst (fun x hx => ?_) ?_) (hcol q)
    · rw [Finset.mem_coe, mem_filter, mem_filter] at hx
      rw [Finset.mem_coe, FlipDecoder.nbr, mem_filter]
      exact ⟨mem_univ _, hx.2 ▸ hx.1.2⟩
    · intro x hx y hy h
      rw [Finset.mem_coe, mem_filter] at hx hy
      exact Prod.ext h (hx.2.trans hy.2.symm)
  obtain ⟨τ, hrowv, hcolv⟩ := exists_validOn ha hd hrowE hcolE E subset_rfl
  refine ⟨fun j q => τ (j, q), fun j q q' h1 h2 hqq => ?_, fun j j' q h1 h2 hjj => ?_⟩
  · exact hrowv j q q' (mem_filter.2 ⟨mem_univ _, h1⟩) (mem_filter.2 ⟨mem_univ _, h2⟩) hqq
  · exact hcolv j j' q (mem_filter.2 ⟨mem_univ _, h1⟩) (mem_filter.2 ⟨mem_univ _, h2⟩) hjj

end ExtractionSchedule

namespace HGPSSF

open ExtractionSchedule ConstantOverheadCircuit SingleShotCirc

-- The location space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 1024 in
/-- **The circuit-level single-shot memory on hypergraph products with a valid schedule.** For
`121 ≤ c ≤ r` and `4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` has a hypergraph product
with at least `(n - c b)²` logical qubits and both distances greater than `A`, and a valid
schedule `τ` of depth `3 r - 1` of its `X`-check extraction circuit (every ancilla and every data
qubit is in at most one CNOT per step), such that the following holds. For any number `T` of
rounds, any `t ≥ 1` with `(11 + 10 r) t ≤ A + 1` and any stopped decoder states `decS`, if the
faulty locations of the circuit are local stochastic with rate `p ≤ p_circ(r, 3 r - 1)` and do
anything, the circuit with Pauli-frame single-shot decoding and a final perfect round has a
logical error with probability at most `(T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem exists_hgp_circuit_memory_valid_schedule {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(FlipDecoder.nbr H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∃ τ : (Fin c × Fin b) × (Fin b × Fin r) → Qb (Fin c × Fin b) (Fin b × Fin r) →
          Fin (r + r + r - 1),
        Valid (hgpHX H H) τ ∧
      ∀ (t T : ℕ), 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (decS : ((Fin c × Fin b) × (Fin b × Fin r) → F2) →
          ((Fin c × Fin b) × (Fin b × Fin r) → F2) × (Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS σ)) →
      ∀ (w : Finset (ExtLoc (Qb (Fin c × Fin b) (Fin b × Fin r))
          ((Fin c × Fin b) × (Fin b × Fin r)) (r + r + r - 1) T) → ℝ) (p : ℝ),
        IsLocalStochastic w (fun _ => p) → 0 ≤ p → p ≤ pcirc r (r + r + r - 1) →
      ∀ (ad : Finset (ExtLoc (Qb (Fin c × Fin b) (Fin b × Fin r))
          ((Fin c × Fin b) × (Fin b × Fin r)) (r + r + r - 1) T) →
          (ExtLoc (Qb (Fin c × Fin b) (Fin b × Fin r))
            ((Fin c × Fin b) × (Fin b × Fin r)) (r + r + r - 1) T → F2) → ℝ),
        (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
        ∑ ω, ∑ x, (if CircLogicalError (hgpHX H H) τ (stab H) decS (restrictTo ω x)
            then w ω * ad ω x else 0) ≤
          ((T : ℝ) + 1) * (2 * (Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  have hr : 1 ≤ r := by omega
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hmem⟩ :=
    exists_hgp_circuit_memory_threshold hc121 hc hA
  have hcn' : ∀ j, #(FlipDecoder.nbr H j) ≤ r := fun j => (hcn j).trans_le hc
  have hrn' : ∀ i, #(rn H i) ≤ r := fun i => (hrn i).le
  obtain ⟨τ, hτ⟩ := exists_valid (hgpHX H H) (a := r + r) (d := r) (by omega) hr
    (card_row_hgpHX_le hcn' hrn') (card_nbr_hgpHX_le hcn' hrn')
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, τ, hτ, fun t T ht1 ht decS hdecS w p hw hp0 hp ad had0
    had1 => hmem (r + r + r - 1) t T ht1 ht τ decS hdecS w p hw hp0 hp ad had0 had1⟩

end HGPSSF

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.EC

/-!
# The memory extended rectangle as a diagonal circuit

Two error-correction gadgets in sequence (`PhaseCodeThreshold.ExRec.mem`): the first teleports
the data block `D₁` into its ancilla block `A₁`, which is the data block of the second. The input
on `D₁` is arbitrary: no code-space hypothesis is made on it.

## Main statements

* `DiagCirc.parDep_of_fresh`: a block of fresh qubits (each in `|+⟩`) is in the code space.
* `DiagCirc.ECQ.sum_Z_A`: the phase faults the gadget leaves on its output block add up to
  `PhaseCodeThreshold.ecOut`.
* `DiagCirc.MemQ.mem_record`: every record of positive probability is an ideal record of positive
  amplitude, flipped as `PhaseCodeThreshold` says.
* `DiagCirc.MemQ.mem_decode`: with at most `t` phase faults the decoded outcomes of the records are
  the common outcomes of that ideal record.
-/

open Finset PhaseCodeThreshold PhaseRepetition

namespace DiagCirc

variable {Q : Type*} [DecidableEq Q]

omit [DecidableEq Q] in
/-- The flip of a measurement with accumulated faults `acc` is the flip without them plus the
accumulated fault on the measured qubit. -/
theorem toF2_flips_acc {ss : List (Step Q)} {k : ℕ} {q : Q} (hk : ss[k]? = some (.measX q))
    (acc : Q → Bool) (f : ℕ → Q → Bool) :
    F2.ofBool (flips ss acc f k) = F2.ofBool (acc q) + F2.ofBool (flips ss (fun _ => false) f k) :=
      by
  rw [toF2_flips_measX _ _ _ _ _ hk, toF2_flips_measX _ _ _ _ _ hk]
  simp [F2.ofBool]

/-- **A block of fresh qubits is in the code space**: amplitudes not depending on the bits of the
block at all depend on them only through their parity. -/
theorem parDep_of_fresh {B : Finset Q} {ψ : Vec Q} (h : ∀ q ∈ B, Fresh q ψ) : ParDep B ψ := by
  suffices H : ∀ x y, (∀ q ∉ B, x q = y q) → ψ x = ψ y from fun x y hxy _ => H x y hxy
  induction B using Finset.induction_on with
  | empty => intro x y hxy; rw [show x = y from funext fun q => hxy q (by simp)]
  | insert a B ha ih =>
    intro x y hxy
    have hB : ∀ q ∈ B, Fresh q ψ := fun q hq => h q (mem_insert_of_mem hq)
    by_cases hxa : x a = y a
    · refine ih hB x y fun q hq => ?_
      by_cases hqa : q = a
      · rw [hqa, hxa]
      · exact hxy q (by simp [hqa, hq])
    · rw [← h a (mem_insert_self a B) x]
      refine ih hB _ y fun q hq => ?_
      by_cases hqa : q = a
      · rw [hqa, flipAt, Function.update_self]
        revert hxa
        cases x a <;> cases y a <;> simp
      · rw [flipAt_of_ne hqa]
        exact hxy q (by simp [hqa, hq])

/-- **Transversal measurements outside a block keep it in the code space.** -/
theorem ParDep.evolve_trans [Fintype Q] {B : Finset Q} : ∀ (qs : List Q), (∀ q ∈ qs, q ∉ B) →
    ∀ (m : ℕ → Bool) {ψ : Vec Q}, ParDep B ψ →
      ParDep B (evolve (transSteps qs) (fun _ _ => false) m ψ)
  | [], _, _, _, h => h
  | q :: qs, hq, m, ψ, h => by
    simp only [transSteps, List.map_cons, evolve, zpat_false, stepOp]
    exact ParDep.evolve_trans qs (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) _
      (h.projX_of_not_mem (hq q (List.mem_cons_self ..)) _)

variable {β : Type} [Fintype β] {n : ℕ}

omit [DecidableEq Q] in
theorem mem_reps {dq : β × Fin n → Q} {anc : ℕ → Q} {s : Step Q} : ∀ {N : ℕ},
    s ∈ reps dq anc N → (∃ p k, s = .cz (dq p) (anc k)) ∨ ∃ k, s = .measX (anc k)
  | 0, hs => by simp [reps] at hs
  | N + 1, hs => by
    simp only [reps, roundSteps, czList, List.mem_append, List.mem_map, List.mem_singleton] at hs
    rcases hs with hs | ⟨q, ⟨p, -, rfl⟩, rfl⟩ | rfl
    · exact mem_reps hs
    · exact Or.inl ⟨p, N, rfl⟩
    · exact Or.inr ⟨N, rfl⟩

/-- The index of the measurement of the ancilla of round `k` in the error-correction gadget. -/
noncomputable abbrev ridx (t k : ℕ) : ℕ :=
  k * rlen (Fin 2) (2 * t + 1) + (ords (Fin 2) (2 * t + 1)).length

namespace ECQ

variable {t : ℕ} (E : ECQ Q t)

theorem ridx_lt {k : ℕ} (hk : k < 2 * t + 1) : ridx t k < nR t :=
  calc k * rlen (Fin 2) (2 * t + 1) + (ords (Fin 2) (2 * t + 1)).length
      < k * rlen (Fin 2) (2 * t + 1) + rlen (Fin 2) (2 * t + 1) := by simp [rlen]
    _ = (k + 1) * rlen (Fin 2) (2 * t + 1) := by ring
    _ ≤ (2 * t + 1) * rlen (Fin 2) (2 * t + 1) := Nat.mul_le_mul_right _ hk

omit [DecidableEq Q] in
theorem length_steps : E.steps.length = nR t + (2 * t + 1) := by
  simp [steps, length_reps_ec, transSteps]

omit [DecidableEq Q] in
theorem getElem?_steps_round {k : ℕ} (hk : k < 2 * t + 1) :
    E.steps[ridx t k]? = some (.measX (E.anc k)) := by
  rw [steps, List.getElem?_append_left (by rw [length_reps_ec]; exact ridx_lt hk)]
  exact getElem?_reps_meas E.dq E.anc hk

omit [DecidableEq Q] in
theorem getElem?_steps_data (i : Fin (2 * t + 1)) :
    E.steps[nR t + i]? = some (.measX (E.D i)) := by
  rw [steps, List.getElem?_append_right (by rw [length_reps_ec]; omega), length_reps_ec,
    Nat.add_sub_cancel_left]
  have hl : (i : ℕ) < (List.finRange (2 * t + 1)).length := by
    rw [List.length_finRange]; exact i.isLt
  rw [transSteps, List.map_map, List.getElem?_map, List.getElem?_eq_getElem hl]
  simp

omit [DecidableEq Q] in
theorem dq_ne {q : Q} (hD : ∀ i, E.D i ≠ q) (hA : ∀ i, E.A i ≠ q) (p : Fin 2 × Fin (2 * t + 1)) :
    E.dq p ≠ q := by
  unfold dq
  split_ifs
  · exact hD _
  · exact hA _

omit [DecidableEq Q] in
/-- The steps of the gadget do not touch a qubit outside it. -/
theorem avoids_steps {q : Q} (hD : ∀ i, E.D i ≠ q) (hA : ∀ i, E.A i ≠ q)
    (hanc : ∀ k, E.anc k ≠ q) : ∀ s ∈ E.steps, Avoids q s := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · rcases mem_reps hs with ⟨p, k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨E.dq_ne hD hA p, hanc k⟩
    · exact hanc k
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq'
    exact hD i

/-- The faults of the gadget do not touch a qubit outside it. -/
theorem Z_eq_false (ρ : ECLoc t → Pat) (e : Fin (2 * t + 1) → F2) {q : Q}
    (hD : ∀ i, E.D i ≠ q) (hA : ∀ i, E.A i ≠ q) (hanc : ∀ k, E.anc k ≠ q) (j : ℕ) :
    E.Z ρ e j q = false := by
  have h1 : repZ E.dq E.anc (rnd ρ) j q = false :=
    roundZ_eq_false _ (fun h => hanc _ h.symm) (fun p h => E.dq_ne hD hA p h.symm) _ _ _
  have h2 : ¬ ∃ i, (q = E.D i ∧ e i = 1) ∨ (q = E.A i ∧ (ρ (.inl i)).1 = 1) := by
    rintro ⟨i, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact hD i h.symm
    · exact hA i h.symm
  have h3 : ¬ ∃ i : Fin (2 * t + 1), j = nR t + i ∧ q = E.D i ∧ (ρ (.inr (.inr i))).1 = 1 := by
    rintro ⟨i, -, h, -⟩
    exact hD i h.symm
  simp [Z, h1, h2, h3]

/-- The phase faults of the rounds on a qubit of either block, over the rounds and any steps
after them. -/
theorem sum_repZ_block (ρ : ECLoc t → Pat) (b : Fin 2) (i : Fin (2 * t + 1)) (r : ℕ) :
    ∑ j ∈ range (nR t + r), F2.ofBool (repZ E.dq E.anc (rnd ρ) j (E.dq (b, i))) =
      measData (ecRounds ρ) b i := by
  rw [sum_range_add]
  have hz : ∑ x ∈ range r, F2.ofBool (repZ E.dq E.anc (rnd ρ) (nR t + x) (E.dq (b, i))) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    have hk : 2 * t + 1 ≤ (nR t + x) / rlen (Fin 2) (2 * t + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (Nat.le_add_right _ _)
    have h0 : rnd ρ ((nR t + x) / rlen (Fin 2) (2 * t + 1)) = fun _ => 0 := by
      funext l; simp [rnd, show ¬ ((nR t + x) / rlen (Fin 2) (2 * t + 1) < 2 * t + 1) by omega]
    rw [repZ, h0, roundZ_zero_pat]
    rfl
  rw [hz, add_zero, sum_repZ_data E.dq E.dq_injective E.anc E.dq_ne_anc (rnd ρ) (b, i)]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (rnd ρ k (.inr (.inl (b, i)))).1)]
  simp only [rnd, measData, roundData, ecRounds, Finset.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  simp [x.isLt]

/-- **The phase faults the gadget leaves on its output block** add up to `ecOut`: the faults of
its preparation and the ancilla-block components of the `CZ` faults. -/
theorem sum_Z_A (ρ : ECLoc t → Pat) (e : Fin (2 * t + 1) → F2) (i : Fin (2 * t + 1)) :
    ∑ j ∈ range E.steps.length, F2.ofBool (E.Z ρ e j (E.A i)) = ecOut ρ i := by
  rw [E.length_steps]
  simp only [Z, F2.ofBool_xor, sum_add_distrib]
  have hA : E.A i = E.dq (1, i) := by simp [dq]
  have h1 : ∑ j ∈ range (nR t + (2 * t + 1)), F2.ofBool (repZ E.dq E.anc (rnd ρ) j (E.A i)) =
      measData (ecRounds ρ) 1 i := by
    rw [hA]; exact E.sum_repZ_block ρ 1 i _
  have h2 : ∑ j ∈ range (nR t + (2 * t + 1)), F2.ofBool (decide (j = 0 ∧ ∃ i', (E.A i = E.D i' ∧
      e i' = 1) ∨ (E.A i = E.A i' ∧ (ρ (.inl i')).1 = 1))) = (ρ (.inl i)).1 := by
    rw [sum_eq_single 0 (fun j _ hj => by simp [hj, F2.ofBool])
      (fun h => absurd (mem_range.mpr (by omega)) h)]
    have : (∃ i', (E.A i = E.D i' ∧ e i' = 1) ∨ (E.A i = E.A i' ∧ (ρ (.inl i')).1 = 1)) ↔
        (ρ (.inl i)).1 = 1 := by
      constructor
      · rintro ⟨i', ⟨h, -⟩ | ⟨h, h'⟩⟩
        · exact absurd h.symm (E.hDA _ _)
        · rwa [E.hA h]
      · exact fun h => ⟨i, Or.inr ⟨rfl, h⟩⟩
    simp only [true_and, this, F2.ofBool_decide]
  have h3 : ∑ j ∈ range (nR t + (2 * t + 1)), F2.ofBool (decide (∃ i' : Fin (2 * t + 1),
      j = nR t + i' ∧ E.A i = E.D i' ∧ (ρ (.inr (.inr i'))).1 = 1)) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    have : ¬ ∃ i' : Fin (2 * t + 1), j = nR t + i' ∧ E.A i = E.D i' ∧
        (ρ (.inr (.inr i'))).1 = 1 := by
      rintro ⟨i', -, h, -⟩
      exact E.hDA _ _ h.symm
    simp [this, F2.ofBool]
  rw [h1, h2, h3, ecOut]
  ring

end ECQ

/-! ### The memory extended rectangle -/

/-- The qubits of the memory extended rectangle: two error-correction gadgets, the output block
of the first being the data block of the second, and otherwise disjoint. -/
structure MemQ (Q : Type*) (t : ℕ) where
  /-- The leading error correction. -/
  E₁ : ECQ Q t
  /-- The trailing error correction. -/
  E₂ : ECQ Q t
  hlink : E₂.D = E₁.A
  hAD : ∀ i j, E₂.A i ≠ E₁.D j
  hAanc : ∀ i k, E₂.A i ≠ E₁.anc k
  hancD : ∀ k j, E₂.anc k ≠ E₁.D j
  hancanc : ∀ k k', E₂.anc k ≠ E₁.anc k'

namespace MemQ

variable {t : ℕ} (M : MemQ Q t)

/-- The steps of the memory extended rectangle. -/
noncomputable def steps : List (Step Q) := M.E₁.steps ++ M.E₂.steps

/-- The phase faults of the two gadgets, located at `ρ : ECLoc t ⊕ ECLoc t → Pat` as in
`PhaseCodeThreshold.ExRec.mem`. The input errors are part of the arbitrary input state. -/
noncomputable def Z (ρ : ECLoc t ⊕ ECLoc t → Pat) : ℕ → Q → Bool := fun j =>
  if j < M.E₁.steps.length then M.E₁.Z (fun l => ρ (.inl l)) 0 j
  else M.E₂.Z (fun l => ρ (.inr l)) 0 (j - M.E₁.steps.length)

/-- **The records of the memory extended rectangle under phase faults.** Let the ancilla block
`A₁` of the leading error correction and the ancillas of both gadgets be fresh (`|+⟩`); the input
on the data block `D₁` is arbitrary. Every record `m` of positive probability under the phase
faults `ρ` is `m₀` plus the flips of `PhaseCodeThreshold`, for an ideal record `m₀` whose
fault-free run does not vanish:
* the rounds of the leading gadget read `measOut (ecRounds ρ₁) x₁`;
* the rounds of the trailing gadget read `measOut (ecRounds ρ₂) x₂`;
* the data qubits of the trailing gadget read `m' + (ecOut ρ₁ i + ecDataFlip ρ₂ i)`;
where `x₁`, `x₂`, `m'` are the outcomes of `m₀` in the first round of each gadget and on the
first data qubit of the trailing gadget. The data outcomes of the leading gadget are not
constrained: its input is arbitrary. -/
theorem mem_record [Fintype Q] (ρ : ECLoc t ⊕ ECLoc t → Pat) {ψ : Vec Q}
    (hA₁ : ∀ i, Fresh (M.E₁.A i) ψ) (hanc₁ : ∀ k, Fresh (M.E₁.anc k) ψ)
    (hanc₂ : ∀ k, Fresh (M.E₂.anc k) ψ) (m : ℕ → Bool) (hm : prob M.steps (M.Z ρ) m ψ ≠ 0) :
    ∃ m₀ : ℕ → Bool, evolve M.steps (fun _ _ => false) m₀ ψ ≠ 0 ∧
      (∀ k : Fin (2 * t + 1), F2.ofBool (m (ridx t k)) =
        measOut (ecRounds fun l => ρ (.inl l)) (F2.ofBool (m₀ (ridx t 0))) k) ∧
      (∀ k : Fin (2 * t + 1), F2.ofBool (m (M.E₁.steps.length + ridx t k)) =
        measOut (ecRounds fun l => ρ (.inr l)) (F2.ofBool (m₀ (M.E₁.steps.length + ridx t 0))) k) ∧
      ∀ i : Fin (2 * t + 1), F2.ofBool (m (M.E₁.steps.length + (ECQ.nR t + i))) =
        F2.ofBool (m₀ (M.E₁.steps.length + ECQ.nR t)) +
          ((ecOut fun l => ρ (.inl l)) i + ecDataFlip (fun l => ρ (.inr l)) i) := by
  rw [prob_faulty] at hm
  set fl := flips M.steps (fun _ => false) (M.Z ρ)
  set m₀ : ℕ → Bool := fun k => xor (m k) (fl k)
  set ℓ := M.E₁.steps.length
  have hne : evolve M.steps (fun _ _ => false) m₀ ψ ≠ 0 := fun h0 => hm (by simp [prob, h0])
  have hm' : ∀ k, m k = xor (m₀ k) (fl k) := fun k => by simp [m₀]
  refine ⟨m₀, hne, ?_⟩
  have hne' := hne
  rw [steps, evolve_append] at hne'
  set φ := evolve M.E₁.steps (fun _ _ => false) m₀ ψ with hφdef
  have hφ : φ ≠ 0 := fun h => hne' (by rw [h, evolve_zero])
  -- the ideal rounds of the leading gadget
  have hr₁ : ∀ k < 2 * t + 1, m₀ (ridx t k) = m₀ (ridx t 0) := by
    have hreps : evolve (reps M.E₁.dq M.E₁.anc (2 * t + 1)) (fun _ _ => false) m₀ ψ ≠ 0 :=
      fun h => hφ (by rw [hφdef, ECQ.steps, evolve_append, h, evolve_zero])
    intro k hk
    rw [ideal_record_eq M.E₁.dq M.E₁.dq_injective M.E₁.anc M.E₁.dq_ne_anc M.E₁.hanc hanc₁ m₀
      hreps k hk]
    simp [ridx]
  -- the input of the trailing gadget is in the code space, with fresh ancillas
  have hpd : ParDep M.E₂.dset φ := by
    have hds : M.E₂.dset = univ.image M.E₁.A := by simp [ECQ.dset, M.hlink]
    rw [hds, hφdef, ECQ.steps, evolve_append]
    refine ParDep.evolve_trans _ ?_ _ ?_
    · intro q hq
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
      simp only [mem_image, mem_univ, true_and, not_exists]
      exact fun j h => M.E₁.hDA i j h.symm
    · refine parDep_reps M.E₁.dq M.E₁.dq_injective M.E₁.anc M.E₁.dq_ne_anc M.E₁.hanc
        (Or.inl ?_) ?_ hanc₁ (parDep_of_fresh ?_) m₀ _
      · intro q hq
        obtain ⟨j, -, rfl⟩ := mem_image.mp hq
        simp only [List.mem_toFinset, List.mem_map]
        exact ⟨(1, j), by simp [ords], by simp [ECQ.dq]⟩
      · intro k h
        obtain ⟨j, -, hj⟩ := mem_image.mp h
        exact M.E₁.hAanc j k hj
      · intro q hq
        obtain ⟨j, -, rfl⟩ := mem_image.mp hq
        exact hA₁ j
  have hfr : ∀ k, Fresh (M.E₂.anc k) φ := fun k =>
    Fresh.evolve (M.E₁.avoids_steps (fun j => (M.hancD k j).symm)
      (fun i => by have := M.E₂.hDanc i k; rwa [M.hlink] at this)
      (fun k' => (M.hancanc k k').symm)) m₀ (hanc₂ k)
  obtain ⟨hr₂, hd₂⟩ := M.E₂.ideal_ec hpd hfr _ hne'
  -- the flips
  have hZ₂ : (fun i => M.Z ρ (ℓ + i)) = M.E₂.Z (fun l => ρ (.inr l)) 0 := by
    funext i; simp [Z, ℓ]
  have hsum : ∀ q, ∑ j ∈ range ℓ, F2.ofBool (M.Z ρ j q) =
      ∑ j ∈ range ℓ, F2.ofBool (M.E₁.Z (fun l => ρ (.inl l)) 0 j q) :=
    fun q => sum_congr rfl fun j hj => by simp [Z, mem_range.mp hj, ℓ]
  have hsplit : ∀ k, fl (ℓ + k) = flips M.E₂.steps (accEnd M.E₁.steps (fun _ => false) (M.Z ρ))
      (M.E₂.Z (fun l => ρ (.inr l)) 0) k := fun k => by
    rw [← hZ₂]; exact flips_append _ _ _ _ _
  have hf₁ : ∀ k (hk : k < 2 * t + 1), F2.ofBool (fl (ridx t k)) =
      roundFlip (ECQ.rnd (fun l => ρ (.inl l)) k) := by
    intro k hk
    have hlt : ridx t k < ℓ := by
      have := ECQ.ridx_lt hk; rw [show ℓ = _ from M.E₁.length_steps]; omega
    rw [show fl (ridx t k) = flips M.E₁.steps (fun _ => false) (M.Z ρ) (ridx t k) from
      flips_append_left _ _ _ _ _ hlt,
      toF2_flips_congr (M.E₁.getElem?_steps_round hk) _ (g := M.E₁.Z (fun l => ρ (.inl l)) 0),
      M.E₁.toF2_flips_round _ 0 hk]
    intro j hj
    have hj' : j < M.E₁.steps.length := lt_of_le_of_lt hj hlt
    simp [Z, hj']
  have hf₂ : ∀ k (hk : k < 2 * t + 1), F2.ofBool (fl (ℓ + ridx t k)) =
      roundFlip (ECQ.rnd (fun l => ρ (.inr l)) k) := by
    intro k hk
    rw [hsplit, toF2_flips_acc (M.E₂.getElem?_steps_round hk), M.E₂.toF2_flips_round _ 0 hk,
      toF2_accEnd, hsum, sum_eq_zero fun j _ => by
        rw [M.E₁.Z_eq_false _ _ (fun j => (M.hancD k j).symm)
          (fun i => by have := M.E₂.hDanc i k; rwa [M.hlink] at this)
          (fun k' => (M.hancanc k k').symm)]
        rfl]
    simp [F2.ofBool]
  have hfd : ∀ i : Fin (2 * t + 1), F2.ofBool (fl (ℓ + (ECQ.nR t + i))) =
      (ecOut fun l => ρ (.inl l)) i + ecDataFlip (fun l => ρ (.inr l)) i := by
    intro i
    rw [hsplit, toF2_flips_acc (M.E₂.getElem?_steps_data i), M.E₂.toF2_flips_data _ 0 i,
      toF2_accEnd, hsum, congrFun M.hlink i, M.E₁.sum_Z_A]
    simp [F2.ofBool]
  refine ⟨fun k => ?_, fun k => ?_, fun i => ?_⟩
  · rw [hm', F2.ofBool_xor, hr₁ k k.isLt, hf₁ k k.isLt, measOut]
    congr 2
    funext l
    simp [ECQ.rnd, ecRounds, k.isLt]
  · have h := hr₂ k k.isLt
    have h0 := hr₂ 0 (by omega)
    rw [hm', F2.ofBool_xor, h, ← h0, hf₂ k k.isLt, measOut]
    congr 2
    funext l
    simp [ECQ.rnd, ecRounds, k.isLt]
  · have h := hd₂ i
    rw [hm', F2.ofBool_xor, h, hfd i]

/-- **The decoded outcomes of the memory extended rectangle are ideal** (the support form of
Aliferis–Preskill, Lemma 2, for the records of `PhaseCodeThreshold.ExRec.mem` under phase
faults). With at most `t` phase faults, the majority of the rounds of each gadget and the majority
of the data outcomes of the trailing gadget, on every record of positive probability, are the
common outcomes of an ideal record whose fault-free run does not vanish. -/
theorem mem_decode [Fintype Q] (ρ : ECLoc t ⊕ ECLoc t → Pat) (h : count ρ ≤ t) {ψ : Vec Q}
    (hA₁ : ∀ i, Fresh (M.E₁.A i) ψ) (hanc₁ : ∀ k, Fresh (M.E₁.anc k) ψ)
    (hanc₂ : ∀ k, Fresh (M.E₂.anc k) ψ) (m : ℕ → Bool) (hm : prob M.steps (M.Z ρ) m ψ ≠ 0) :
    ∃ m₀ : ℕ → Bool, evolve M.steps (fun _ _ => false) m₀ ψ ≠ 0 ∧
      majority t (fun k : Fin (2 * t + 1) => F2.ofBool (m (ridx t k))) = F2.ofBool (m₀ (ridx t 0)) ∧
      majority t (fun k : Fin (2 * t + 1) => F2.ofBool (m (M.E₁.steps.length + ridx t k))) =
        F2.ofBool (m₀ (M.E₁.steps.length + ridx t 0)) ∧
      majority t (fun i : Fin (2 * t + 1) => F2.ofBool (m (M.E₁.steps.length + (ECQ.nR t + i)))) =
        F2.ofBool (m₀ (M.E₁.steps.length + ECQ.nR t)) := by
  obtain ⟨m₀, hne, h1, h2, h3⟩ := M.mem_record ρ hA₁ hanc₁ hanc₂ m hm
  have hg := memGood_of ρ h
  have hc : count (ecRounds fun l => ρ (.inl l)) ≤ t := by
    have := count_ecLoc fun l => ρ (.inl l)
    rw [count_sum] at h
    omega
  refine ⟨m₀, hne, ?_, ?_, ?_⟩
  · rw [funext h1]
    exact measDecode_eq hc _
  · rw [funext h2]
    exact (hg _ 0).1
  · rw [funext h3]
    exact (hg 0 _).2

end MemQ

end DiagCirc

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.Mem

/-!
# The logical `X̄` measurement extended rectangle as a diagonal circuit

Error correction, the repeated measurement of `X̄` on the output block, and error correction
(`PhaseCodeThreshold.ExRec.measX`). In the diagonal circuits `X̄` of a block is the parity of its
bits in the computational basis (`Z^{⊗n}`), and a round measures it (`DiagCirc.projX_czAll`).

The input on the data block `D₁` of the leading error correction is arbitrary, except that it
has the logical value `x`: it is supported on `par_{D₁} = x` (an `X̄` eigenstate; phase errors do
not change it). This is the record in which the logical input shows: the decoded outcome of the
`X̄` measurement is `x` plus the decoded outcome of the rounds of the leading error correction
(the frame update `Z̄^{m}` of teleportation flips `X̄`).

## Main statements

* `DiagCirc.suppPar_reps`, `DiagCirc.outcome_reps`: the first of the repeated rounds projects on a
  parity, and gives the parity of a state supported on one.
* `DiagCirc.MXQ.mx_record`: the records of positive probability under phase faults.
* `DiagCirc.MXQ.mx_decode`: with at most `t` phase faults, the decoded outcome of the `X̄`
  measurement is `x` plus the decoded outcome of the leading error correction, and the decoded
  outcomes of the trailing error correction are those of an ideal record.
-/

open Finset PhaseCodeThreshold PhaseRepetition

namespace DiagCirc

variable {Q : Type*} [DecidableEq Q] {β : Type} [Fintype β] {n : ℕ}

omit [DecidableEq Q] in
theorem avoids_of_reps {dq : β × Fin n → Q} {anc : ℕ → Q} {q : Q} (hdq : ∀ p, dq p ≠ q)
    (hanc : ∀ k, anc k ≠ q) {N : ℕ} : ∀ s ∈ reps dq anc N, Avoids q s := by
  intro s hs
  rcases mem_reps hs with ⟨p, k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨hdq p, hanc k⟩
  · exact hanc k

omit [DecidableEq Q] in
theorem reps_one_append (dq : β × Fin n → Q) (anc : ℕ → Q) {N : ℕ} (hN : 1 ≤ N) :
    ∃ rest, reps dq anc N = (czList ((ords β n).map dq) (anc 0) ++ [.measX (anc 0)]) ++ rest ∧
      ∀ s ∈ rest, s ∈ reps dq anc N := by
  obtain ⟨rest, hr⟩ := reps_append dq anc hN
  exact ⟨rest, by rw [hr]; simp [reps, roundSteps], fun s hs => by
    rw [hr]; exact List.mem_append_right _ hs⟩

theorem anc_not_mem (dq : β × Fin n → Q) (anc : ℕ → Q) (hanc : ∀ k p, dq p ≠ anc k) (k : ℕ) :
    anc k ∉ ((ords β n).map dq).toFinset := by
  simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
  exact fun p _ => hanc k p

/-- A set and its complement in a disjoint union: the parities add. -/
theorem suppPar_of_union {A C : Finset Q} (h : Disjoint A C) {a c : Bool} {ψ : Vec Q}
    (hU : SuppPar (A ∪ C) c ψ) (hA : SuppPar A a ψ) : SuppPar C (xor a c) ψ := by
  intro y hy
  have h1 := hU y hy
  rw [par_union h, hA y hy] at h1
  rw [← h1]
  generalize par C y = b
  cases a <;> cases b <;> rfl

variable [Fintype Q]

/-- **After the first of the repeated rounds** the state is supported on the parity read by it. -/
theorem suppPar_reps (dq : β × Fin n → Q) (hdq : Function.Injective dq) (anc : ℕ → Q)
    (hanc : ∀ k p, dq p ≠ anc k) {ψ : Vec Q} (h0 : Fresh (anc 0) ψ) (m : ℕ → Bool) {N : ℕ}
    (hN : 1 ≤ N) :
    SuppPar ((ords β n).map dq).toFinset (m (ords β n).length)
      (evolve (reps dq anc N) (fun _ _ => false) m ψ) := by
  obtain ⟨rest, hr, hrest⟩ := reps_one_append dq anc hN
  rw [hr, evolve_append, evolve_round _ (nodup_ords_map hdq)]
  refine SuppPar.evolve ?_ _ ?_
  · intro s hs q hq heq
    subst heq
    rcases mem_reps (hrest _ hs) with ⟨p, k, h⟩ | ⟨k, h⟩
    · cases h
    · injection h with h
      subst h
      exact anc_not_mem dq anc hanc k hq
  · have := suppPar_round (anc_not_mem dq anc hanc 0) h0 (m ((ords β n).map dq).length)
    simpa only [List.length_map] using this

/-- **The first of the repeated rounds reads the parity** of a state supported on one. -/
theorem outcome_reps (dq : β × Fin n → Q) (hdq : Function.Injective dq) (anc : ℕ → Q)
    (hanc : ∀ k p, dq p ≠ anc k) {ψ : Vec Q} (h0 : Fresh (anc 0) ψ) {c : Bool}
    (hc : SuppPar ((ords β n).map dq).toFinset c ψ) (m : ℕ → Bool) {N : ℕ} (hN : 1 ≤ N)
    (rest' : List (Step Q)) (hne : evolve (reps dq anc N ++ rest') (fun _ _ => false) m ψ ≠ 0) :
    m (ords β n).length = c := by
  obtain ⟨rest, hr, -⟩ := reps_one_append dq anc hN
  by_contra hm
  apply hne
  have hb : m ((ords β n).map dq).length = !c := by
    rw [List.length_map]
    revert hm
    cases m (ords β n).length <;> cases c <;> simp
  rw [hr, List.append_assoc, evolve_append, evolve_round _ (nodup_ords_map hdq), hb,
    projX_czAll_eq_zero (anc_not_mem dq anc hanc 0) h0 hc, evolve_zero]

namespace ECQ

variable {t : ℕ} (E : ECQ Q t)

omit [Fintype Q] in
theorem toFinset_dq :
    ((ords (Fin 2) (2 * t + 1)).map E.dq).toFinset = univ.image E.D ∪ univ.image E.A := by
  ext q
  simp only [List.mem_toFinset, List.mem_map, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨b, i⟩, -, rfl⟩
    fin_cases b
    · exact Or.inl ⟨i, by simp [dq]⟩
    · exact Or.inr ⟨i, by simp [dq]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(0, i), by simp [ords], by simp [dq]⟩
    · exact ⟨(1, i), by simp [ords], by simp [dq]⟩

omit [Fintype Q] in
theorem disjoint_DA : Disjoint (univ.image E.D) (univ.image E.A) := by
  rw [disjoint_left]
  intro q hq hq'
  obtain ⟨i, -, rfl⟩ := mem_image.mp hq
  obtain ⟨j, -, hj⟩ := mem_image.mp hq'
  exact E.hDA i j hj.symm

/-- **The output block after the gadget is in the code space**, whatever the input. -/
theorem parDep_A {ψ : Vec Q} (hA : ∀ i, Fresh (E.A i) ψ) (hanc : ∀ k, Fresh (E.anc k) ψ)
    (m : ℕ → Bool) : ParDep (univ.image E.A) (evolve E.steps (fun _ _ => false) m ψ) := by
  rw [steps, evolve_append]
  refine ParDep.evolve_trans _ ?_ _ ?_
  · intro q hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
    simp only [mem_image, mem_univ, true_and, not_exists]
    exact fun j h => E.hDA i j h.symm
  · refine parDep_reps E.dq E.dq_injective E.anc E.dq_ne_anc E.hanc (Or.inl ?_) ?_ hanc
      (parDep_of_fresh ?_) m _
    · rw [toFinset_dq]; exact subset_union_right
    · intro k h
      obtain ⟨j, -, hj⟩ := mem_image.mp h
      exact E.hAanc j k hj
    · intro q hq
      obtain ⟨j, -, rfl⟩ := mem_image.mp hq
      exact hA j

/-- **The logical value of the output block** after the gadget, in the ideal circuit: the input
value `x` plus the outcome of the first round. -/
theorem suppPar_A {ψ : Vec Q} {x : Bool} (hx : SuppPar (univ.image E.D) x ψ)
    (hanc : ∀ k, Fresh (E.anc k) ψ) (m : ℕ → Bool) :
    SuppPar (univ.image E.A) (xor x (m (ridx t 0)))
      (evolve E.steps (fun _ _ => false) m ψ) := by
  rw [steps, evolve_append]
  refine SuppPar.evolve ?_ _ ?_
  · intro s hs q hq heq
    subst heq
    obtain ⟨q', hq', h⟩ := List.mem_map.mp hs
    injection h with h
    subst h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq'
    obtain ⟨j, -, hj⟩ := mem_image.mp hq
    exact E.hDA i j hj.symm
  · refine suppPar_of_union E.disjoint_DA ?_ ?_
    · rw [← toFinset_dq]
      simpa [ridx] using suppPar_reps E.dq E.dq_injective E.anc E.dq_ne_anc (hanc 0) m
        (N := 2 * t + 1) (by omega)
    · refine SuppPar.evolve ?_ _ hx
      intro s hs q hq heq
      subst heq
      rcases mem_reps hs with ⟨p, k, h⟩ | ⟨k, h⟩
      · cases h
      · injection h with h
        subst h
        obtain ⟨i, -, hi⟩ := mem_image.mp hq
        exact E.hDanc i k hi

end ECQ

/-! ### The extended rectangle -/

/-- The qubits of the `X̄`-measurement extended rectangle: the memory extended rectangle and the
ancillas `ancX k` of the rounds of the `X̄` measurement of the block `A₁`. -/
structure MXQ (Q : Type*) (t : ℕ) extends MemQ Q t where
  /-- The ancillas of the rounds of the `X̄` measurement. -/
  ancX : ℕ → Q
  hancX : Function.Injective ancX
  hXD₁ : ∀ k i, ancX k ≠ E₁.D i
  hXA₁ : ∀ k i, ancX k ≠ E₁.A i
  hXanc₁ : ∀ k k', ancX k ≠ E₁.anc k'
  hXA₂ : ∀ k i, ancX k ≠ E₂.A i
  hXanc₂ : ∀ k k', ancX k ≠ E₂.anc k'

namespace MXQ

variable {t : ℕ} (M : MXQ Q t)

/-- The qubits of the `X̄` measurement: the block `A₁`. -/
def dqX : Fin 1 × Fin (2 * t + 1) → Q := fun p => M.E₁.A p.2

omit [DecidableEq Q] [Fintype Q] in
theorem dqX_injective : Function.Injective M.dqX :=
  fun _ _ h => Prod.ext (Subsingleton.elim _ _) (M.E₁.hA h)

omit [DecidableEq Q] [Fintype Q] in
theorem dqX_ne (k : ℕ) (p : Fin 1 × Fin (2 * t + 1)) : M.dqX p ≠ M.ancX k :=
  fun h => M.hXA₁ k p.2 h.symm

/-- The number of steps of the `X̄` measurement. -/
noncomputable abbrev nX (t : ℕ) : ℕ := (2 * t + 1) * rlen (Fin 1) (2 * t + 1)

/-- The index of the measurement of the ancilla of round `k` of the `X̄` measurement. -/
noncomputable abbrev ridxX (t k : ℕ) : ℕ :=
  k * rlen (Fin 1) (2 * t + 1) + (ords (Fin 1) (2 * t + 1)).length

/-- The steps: error correction, `2 t + 1` rounds of `X̄` on `A₁`, error correction. -/
noncomputable def steps : List (Step Q) :=
  M.E₁.steps ++ (reps M.dqX M.ancX (2 * t + 1) ++ M.E₂.steps)

/-- The locations, as in `PhaseCodeThreshold.ExRec.measX`. -/
abbrev Loc (t : ℕ) : Type := ECLoc t ⊕ MeasLoc (Fin 1) (2 * t + 1) t ⊕ ECLoc t

/-- The phase faults of the rounds of the `X̄` measurement. -/
def rndX (ρ : MeasLoc (Fin 1) (2 * t + 1) t → Pat) : ℕ → RoundLoc (Fin 1) (2 * t + 1) → Pat :=
  fun k l => if h : k < 2 * t + 1 then ρ (⟨k, h⟩, l) else 0

/-- The phase faults of the extended rectangle. -/
noncomputable def Z (ρ : Loc t → Pat) : ℕ → Q → Bool := fun j =>
  if j < M.E₁.steps.length then M.E₁.Z (fun l => ρ (.inl l)) 0 j
  else if j < M.E₁.steps.length + nX t then
    repZ M.dqX M.ancX (rndX fun l => ρ (.inr (.inl l))) (j - M.E₁.steps.length)
  else M.E₂.Z (fun l => ρ (.inr (.inr l))) 0 (j - M.E₁.steps.length - nX t)

omit [DecidableEq Q] [Fintype Q] in
theorem length_repsX : (reps M.dqX M.ancX (2 * t + 1)).length = nX t := length_reps _ _ _

/-- **The records of the `X̄`-measurement extended rectangle under phase faults**, for an input
of logical value `x` (supported on `par_{D₁} = x`) and otherwise arbitrary, with `A₁` and all
ancillas fresh. Every record `m` of positive probability is an ideal record `m₀` of positive
amplitude plus the flips of `PhaseCodeThreshold`:
* the rounds of the leading error correction read `measOut (ecRounds ρ₁) x₁`;
* the rounds of the `X̄` measurement read `measOut ρX (x + x₁)`;
* the rounds of the trailing error correction read `measOut (ecRounds ρ₂) x₂`;
* its data qubits read `m' + ((ecOut ρ₁ + measData ρX 0) i + ecDataFlip ρ₂ i)`;
where `x₁`, `x₂`, `m'` are outcomes of `m₀`. -/
theorem mx_record (ρ : Loc t → Pat) {ψ : Vec Q} {x : Bool}
    (hx : SuppPar (univ.image M.E₁.D) x ψ) (hA₁ : ∀ i, Fresh (M.E₁.A i) ψ)
    (hanc₁ : ∀ k, Fresh (M.E₁.anc k) ψ) (hancX : ∀ k, Fresh (M.ancX k) ψ)
    (hanc₂ : ∀ k, Fresh (M.E₂.anc k) ψ) (m : ℕ → Bool) (hm : prob M.steps (M.Z ρ) m ψ ≠ 0) :
    ∃ m₀ : ℕ → Bool, evolve M.steps (fun _ _ => false) m₀ ψ ≠ 0 ∧
      (∀ k : Fin (2 * t + 1), F2.ofBool (m (ridx t k)) =
        measOut (ecRounds fun l => ρ (.inl l)) (F2.ofBool (m₀ (ridx t 0))) k) ∧
      (∀ k : Fin (2 * t + 1), F2.ofBool (m (M.E₁.steps.length + ridxX t k)) =
        measOut (fun l => ρ (.inr (.inl l))) (F2.ofBool x + F2.ofBool (m₀ (ridx t 0))) k) ∧
      (∀ k : Fin (2 * t + 1), F2.ofBool (m (M.E₁.steps.length + (nX t + ridx t k))) =
        measOut (ecRounds fun l => ρ (.inr (.inr l)))
          (F2.ofBool (m₀ (M.E₁.steps.length + (nX t + ridx t 0)))) k) ∧
      ∀ i : Fin (2 * t + 1), F2.ofBool (m (M.E₁.steps.length + (nX t + (ECQ.nR t + i)))) =
        F2.ofBool (m₀ (M.E₁.steps.length + (nX t + ECQ.nR t))) +
          (((ecOut fun l => ρ (.inl l)) + measData (fun l => ρ (.inr (.inl l))) 0) i +
            ecDataFlip (fun l => ρ (.inr (.inr l))) i) := by
  rw [prob_faulty] at hm
  set fl := flips M.steps (fun _ => false) (M.Z ρ)
  set m₀ : ℕ → Bool := fun k => xor (m k) (fl k)
  have hne : evolve M.steps (fun _ _ => false) m₀ ψ ≠ 0 := fun h0 => hm (by simp [prob, h0])
  have hm' : ∀ k, m k = xor (m₀ k) (fl k) := fun k => by simp [m₀]
  refine ⟨m₀, hne, ?_⟩
  have hne₁ := hne
  rw [steps, evolve_append] at hne₁
  set φ₁ := evolve M.E₁.steps (fun _ _ => false) m₀ ψ with hφ₁
  have hne₂ := hne₁
  rw [evolve_append, length_repsX] at hne₂
  have hφ : φ₁ ≠ 0 := fun h => hne₁ (by rw [h, evolve_zero])
  -- the ideal rounds of the leading gadget
  have hr₁ : ∀ k < 2 * t + 1, m₀ (ridx t k) = m₀ (ridx t 0) := by
    have hreps : evolve (reps M.E₁.dq M.E₁.anc (2 * t + 1)) (fun _ _ => false) m₀ ψ ≠ 0 :=
      fun h => hφ (by rw [hφ₁, ECQ.steps, evolve_append, h, evolve_zero])
    intro k hk
    rw [ideal_record_eq M.E₁.dq M.E₁.dq_injective M.E₁.anc M.E₁.dq_ne_anc M.E₁.hanc hanc₁ m₀
      hreps k hk]
    simp [ridx]
  -- freshness through the leading gadget
  have hfrX : ∀ k, Fresh (M.ancX k) φ₁ := fun k =>
    Fresh.evolve (M.E₁.avoids_steps (fun i => (M.hXD₁ k i).symm) (fun i => (M.hXA₁ k i).symm)
      (fun k' => (M.hXanc₁ k k').symm)) m₀ (hancX k)
  have hA₂ : ∀ k i, M.dqX i ≠ M.E₂.anc k := fun k p h =>
    M.E₂.hDanc p.2 k (by rw [M.hlink]; exact h)
  -- the logical value of `A₁` after the leading gadget, read by the `X̄` measurement
  have hSX : ((ords (Fin 1) (2 * t + 1)).map M.dqX).toFinset = univ.image M.E₁.A := by
    ext q
    simp only [List.mem_toFinset, List.mem_map, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨p, -, rfl⟩; exact ⟨p.2, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(0, i), by simp [ords], rfl⟩
  have hsA : SuppPar ((ords (Fin 1) (2 * t + 1)).map M.dqX).toFinset (xor x (m₀ (ridx t 0)))
      φ₁ := by
    rw [hSX]; exact M.E₁.suppPar_A hx hanc₁ m₀
  have hpre : evolve (reps M.dqX M.ancX (2 * t + 1)) (fun _ _ => false)
      (fun k => m₀ (M.E₁.steps.length + k)) φ₁ ≠ 0 :=
    fun h => hne₂ (by rw [h, evolve_zero])
  have hrX : ∀ k < 2 * t + 1, m₀ (M.E₁.steps.length + ridxX t k) = xor x (m₀ (ridx t 0)) := by
    have h0 : m₀ (M.E₁.steps.length + (ords (Fin 1) (2 * t + 1)).length) =
        xor x (m₀ (ridx t 0)) :=
      outcome_reps M.dqX M.dqX_injective M.ancX M.dqX_ne (hfrX 0) hsA _ (N := 2 * t + 1)
        (by omega) M.E₂.steps hne₁
    intro k hk
    have h1 : m₀ (M.E₁.steps.length + ridxX t k) =
        m₀ (M.E₁.steps.length + (ords (Fin 1) (2 * t + 1)).length) :=
      ideal_record_eq M.dqX M.dqX_injective M.ancX M.dqX_ne M.hancX hfrX _ hpre k hk
    rw [h1, h0]
  -- the input of the trailing gadget
  have hpd : ParDep M.E₂.dset (evolve (reps M.dqX M.ancX (2 * t + 1)) (fun _ _ => false)
      (fun k => m₀ (M.E₁.steps.length + k)) φ₁) := by
    have hds : M.E₂.dset = univ.image M.E₁.A := by simp [ECQ.dset, M.hlink]
    rw [hds]
    refine parDep_reps M.dqX M.dqX_injective M.ancX M.dqX_ne M.hancX (Or.inl hSX.ge) ?_ hfrX
      (M.E₁.parDep_A hA₁ hanc₁ m₀) _ _
    intro k h
    obtain ⟨j, -, hj⟩ := mem_image.mp h
    exact M.hXA₁ k j hj.symm
  have hfr₂ : ∀ k, Fresh (M.E₂.anc k) (evolve (reps M.dqX M.ancX (2 * t + 1))
      (fun _ _ => false) (fun k => m₀ (M.E₁.steps.length + k)) φ₁) := fun k =>
    Fresh.evolve (avoids_of_reps (hA₂ k) (fun k' => M.hXanc₂ k' k)) _
      (Fresh.evolve (M.E₁.avoids_steps (fun j => (M.hancD k j).symm)
        (fun i => by have := M.E₂.hDanc i k; rwa [M.hlink] at this)
        (fun k' => (M.hancanc k k').symm)) m₀ (hanc₂ k))
  obtain ⟨hr₂, hd₂⟩ := M.E₂.ideal_ec hpd hfr₂ _ hne₂
  -- the faults of the three parts
  have hZ1 : ∀ j < M.E₁.steps.length, M.Z ρ j = M.E₁.Z (fun l => ρ (.inl l)) 0 j :=
    fun j hj => by simp [Z, hj]
  have hZX : ∀ j < nX t, M.Z ρ (M.E₁.steps.length + j) =
      repZ M.dqX M.ancX (rndX fun l => ρ (.inr (.inl l))) j := fun j hj => by simp [Z, hj]
  have hZ2 : (fun j => M.Z ρ (M.E₁.steps.length + (nX t + j))) =
      M.E₂.Z (fun l => ρ (.inr (.inr l))) 0 := by
    funext j; simp [Z]
  have hsum₁ : ∀ q, ∑ j ∈ range M.E₁.steps.length, F2.ofBool (M.Z ρ j q) =
      ∑ j ∈ range M.E₁.steps.length, F2.ofBool (M.E₁.Z (fun l => ρ (.inl l)) 0 j q) :=
    fun q => sum_congr rfl fun j hj => by rw [hZ1 j (mem_range.mp hj)]
  set acc₁ := accEnd M.E₁.steps (fun _ => false) (M.Z ρ) with hacc₁
  have hsplit₁ : ∀ j, fl (M.E₁.steps.length + j) =
      flips (reps M.dqX M.ancX (2 * t + 1) ++ M.E₂.steps) acc₁
        (fun i => M.Z ρ (M.E₁.steps.length + i)) j := fun j => flips_append _ _ _ _ _
  have hsplit₂ : ∀ j, fl (M.E₁.steps.length + (nX t + j)) =
      flips M.E₂.steps (accEnd (reps M.dqX M.ancX (2 * t + 1)) acc₁
        (fun i => M.Z ρ (M.E₁.steps.length + i))) (M.E₂.Z (fun l => ρ (.inr (.inr l))) 0) j :=
    fun j => by
      rw [hsplit₁, ← hZ2, ← M.length_repsX]
      exact flips_append _ _ _ _ _
  have haccX : ∀ k, F2.ofBool (acc₁ (M.ancX k)) = 0 := fun k => by
    rw [hacc₁, toF2_accEnd, hsum₁, sum_eq_zero fun j _ => by
      rw [M.E₁.Z_eq_false _ _ (fun i => (M.hXD₁ k i).symm) (fun i => (M.hXA₁ k i).symm)
        (fun k' => (M.hXanc₁ k k').symm)]
      rfl]
    simp [F2.ofBool]
  have hacc2 : ∀ k, F2.ofBool (acc₁ (M.E₂.anc k)) = 0 := fun k => by
    rw [hacc₁, toF2_accEnd, hsum₁, sum_eq_zero fun j _ => by
      rw [M.E₁.Z_eq_false _ _ (fun j => (M.hancD k j).symm)
        (fun i => by have := M.E₂.hDanc i k; rwa [M.hlink] at this)
        (fun k' => (M.hancanc k k').symm)]
      rfl]
    simp [F2.ofBool]
  have hRX0 : ∀ k, ∑ j ∈ range (reps M.dqX M.ancX (2 * t + 1)).length,
      F2.ofBool (M.Z ρ (M.E₁.steps.length + j) (M.E₂.anc k)) = 0 := fun k => by
    rw [M.length_repsX]
    refine sum_eq_zero fun j hj => ?_
    rw [hZX j (mem_range.mp hj), repZ,
      roundZ_eq_false _ (fun h => M.hXanc₂ _ k h.symm) (fun p h => hA₂ k p h.symm)]
    rfl
  have hRXA : ∀ i, ∑ j ∈ range (reps M.dqX M.ancX (2 * t + 1)).length,
      F2.ofBool (M.Z ρ (M.E₁.steps.length + j) (M.E₁.A i)) =
        measData (fun l => ρ (.inr (.inl l))) 0 i := fun i => by
    rw [M.length_repsX]
    rw [sum_congr rfl fun j hj => by rw [hZX j (mem_range.mp hj)]]
    rw [show M.E₁.A i = M.dqX (0, i) from rfl,
      sum_repZ_data M.dqX M.dqX_injective M.ancX M.dqX_ne _ (0, i) (2 * t + 1),
      ← Fin.sum_univ_eq_sum_range (fun k => (rndX _ k (.inr (.inl (0, i)))).1)]
    simp only [rndX, measData, roundData, Finset.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    simp [k.isLt]
  -- the flips
  have hf₁ : ∀ k (hk : k < 2 * t + 1), F2.ofBool (fl (ridx t k)) =
      roundFlip (ECQ.rnd (fun l => ρ (.inl l)) k) := by
    intro k hk
    have hlt : ridx t k < M.E₁.steps.length := by
      have := ECQ.ridx_lt hk; rw [M.E₁.length_steps]; omega
    rw [show fl (ridx t k) = flips M.E₁.steps (fun _ => false) (M.Z ρ) (ridx t k) from
      flips_append_left _ _ _ _ _ hlt,
      toF2_flips_congr (M.E₁.getElem?_steps_round hk) _ (g := M.E₁.Z (fun l => ρ (.inl l)) 0),
      M.E₁.toF2_flips_round _ 0 hk]
    intro j hj
    exact congrFun (hZ1 j (lt_of_le_of_lt hj hlt)) _
  have hfX : ∀ k (hk : k < 2 * t + 1), F2.ofBool (fl (M.E₁.steps.length + ridxX t k)) =
      roundFlip (rndX (fun l => ρ (.inr (.inl l))) k) := by
    intro k hk
    have hlt' : ridxX t k < nX t :=
      calc k * rlen (Fin 1) (2 * t + 1) + (ords (Fin 1) (2 * t + 1)).length
          < k * rlen (Fin 1) (2 * t + 1) + rlen (Fin 1) (2 * t + 1) := by simp [rlen]
        _ = (k + 1) * rlen (Fin 1) (2 * t + 1) := by ring
        _ ≤ (2 * t + 1) * rlen (Fin 1) (2 * t + 1) := Nat.mul_le_mul_right _ hk
    have hlt : ridxX t k < (reps M.dqX M.ancX (2 * t + 1)).length := by
      rw [M.length_repsX]; exact hlt'
    rw [hsplit₁, flips_append_left _ _ _ _ _ hlt,
      toF2_flips_acc (getElem?_reps_meas M.dqX M.ancX hk), haccX, zero_add,
      toF2_flips_congr (getElem?_reps_meas M.dqX M.ancX hk) _
        (g := repZ M.dqX M.ancX (rndX fun l => ρ (.inr (.inl l)))),
      toF2_flips_reps M.dqX M.ancX M.dqX_ne M.hancX _ hk]
    intro j hj
    exact congrFun (hZX j (lt_of_le_of_lt hj hlt')) _
  have hf₂ : ∀ k (hk : k < 2 * t + 1), F2.ofBool (fl (M.E₁.steps.length + (nX t + ridx t k))) =
      roundFlip (ECQ.rnd (fun l => ρ (.inr (.inr l))) k) := by
    intro k hk
    rw [hsplit₂, toF2_flips_acc (M.E₂.getElem?_steps_round hk), M.E₂.toF2_flips_round _ 0 hk,
      toF2_accEnd, hRX0, hacc2]
    simp
  have hfd : ∀ i : Fin (2 * t + 1), F2.ofBool (fl (M.E₁.steps.length + (nX t + (ECQ.nR t + i)))) =
      ((ecOut fun l => ρ (.inl l)) + measData (fun l => ρ (.inr (.inl l))) 0) i +
        ecDataFlip (fun l => ρ (.inr (.inr l))) i := by
    intro i
    rw [hsplit₂, toF2_flips_acc (M.E₂.getElem?_steps_data i), M.E₂.toF2_flips_data _ 0 i,
      toF2_accEnd, congrFun M.hlink i, hRXA, hacc₁, toF2_accEnd, hsum₁, M.E₁.sum_Z_A]
    simp only [F2.ofBool, Bool.false_eq_true, ↓reduceIte, zero_add, Pi.add_apply, Pi.zero_apply]
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun i => ?_⟩
  · rw [hm', F2.ofBool_xor, hr₁ k k.isLt, hf₁ k k.isLt, measOut]
    congr 2
    funext l
    simp [ECQ.rnd, ecRounds, k.isLt]
  · rw [hm', F2.ofBool_xor, hrX k k.isLt, F2.ofBool_xor, hfX k k.isLt, measOut]
    congr 2
    funext l
    simp [rndX, k.isLt]
  · have h : m₀ (M.E₁.steps.length + (nX t + ridx t k)) =
        m₀ (M.E₁.steps.length + (nX t + ridx t 0)) :=
      (hr₂ k k.isLt).trans (hr₂ 0 (by omega)).symm
    rw [hm', F2.ofBool_xor, h, hf₂ k k.isLt, measOut]
    congr 2
    funext l
    simp [ECQ.rnd, ecRounds, k.isLt]
  · have h : m₀ (M.E₁.steps.length + (nX t + (ECQ.nR t + i))) =
        m₀ (M.E₁.steps.length + (nX t + ECQ.nR t)) := hd₂ i
    rw [hm', F2.ofBool_xor, h, hfd i]

/-- **The decoded outcome of the logical `X̄` measurement is `x` plus the decoded outcome of the
leading error correction** (the support form of Aliferis–Preskill, Lemma 2, for the records of
`PhaseCodeThreshold.ExRec.measX` under phase faults). Let the input on `D₁` have logical value
`x` (be supported on `par_{D₁} = x`) and be otherwise arbitrary, and let `A₁` and all ancillas be
fresh. With at most `t` phase faults, on every record of positive probability: the majority of the
rounds of the `X̄` measurement is `x` plus the majority of the rounds of the leading error
correction, and the majorities of the rounds and of the data outcomes of the trailing error
correction are the common outcomes of an ideal record whose fault-free run does not vanish. -/
theorem mx_decode (ρ : Loc t → Pat) (h : count ρ ≤ t) {ψ : Vec Q} {x : Bool}
    (hx : SuppPar (univ.image M.E₁.D) x ψ) (hA₁ : ∀ i, Fresh (M.E₁.A i) ψ)
    (hanc₁ : ∀ k, Fresh (M.E₁.anc k) ψ) (hancX : ∀ k, Fresh (M.ancX k) ψ)
    (hanc₂ : ∀ k, Fresh (M.E₂.anc k) ψ) (m : ℕ → Bool) (hm : prob M.steps (M.Z ρ) m ψ ≠ 0) :
    ∃ m₀ : ℕ → Bool, evolve M.steps (fun _ _ => false) m₀ ψ ≠ 0 ∧
      majority t (fun k : Fin (2 * t + 1) => F2.ofBool (m (M.E₁.steps.length + ridxX t k))) =
        F2.ofBool x + majority t (fun k : Fin (2 * t + 1) => F2.ofBool (m (ridx t k))) ∧
      majority t (fun k : Fin (2 * t + 1) => F2.ofBool (m (ridx t k))) = F2.ofBool (m₀ (ridx t 0)) ∧
      majority t (fun k : Fin (2 * t + 1) =>
        F2.ofBool (m (M.E₁.steps.length + (nX t + ridx t k)))) =
          F2.ofBool (m₀ (M.E₁.steps.length + (nX t + ridx t 0))) ∧
      majority t (fun i : Fin (2 * t + 1) =>
        F2.ofBool (m (M.E₁.steps.length + (nX t + (ECQ.nR t + i))))) =
          F2.ofBool (m₀ (M.E₁.steps.length + (nX t + ECQ.nR t))) := by
  obtain ⟨m₀, hne, h1, h2, h3, h4⟩ := M.mx_record ρ hx hA₁ hanc₁ hancX hanc₂ m hm
  have hg := measXGood_of ρ h
  have hc : count (ecRounds fun l => ρ (.inl l)) ≤ t := by
    have := count_ecLoc fun l => ρ (.inl l)
    rw [count_sum] at h
    omega
  have hd1 : majority t (fun k : Fin (2 * t + 1) => F2.ofBool (m (ridx t k))) =
      F2.ofBool (m₀ (ridx t 0)) := by
    rw [funext h1]
    exact measDecode_eq hc _
  refine ⟨m₀, hne, ?_, hd1, ?_, ?_⟩
  · rw [hd1, funext h2]
    exact hg.1 _
  · rw [funext h3]
    exact (hg.2 _ 0).1
  · rw [funext h4]
    exact (hg.2 0 _).2

end MXQ

end DiagCirc

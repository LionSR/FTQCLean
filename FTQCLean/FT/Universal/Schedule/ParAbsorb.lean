/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.IdleAbsorption
import FTQCLean.FT.Universal.Schedule.ParSched

/-!
# Faulty wait locations are faults of the location they precede

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.3 (storage
errors at wait locations), Section 15.5.1 (a gate preceded by wait locations is a gate with a
larger error rate), with Definitions 10.2 and 14.1 for the noise.

In the filled circuit `QSpec.wfill` the wait locations before a location `j` act on the qubits
of `j` and directly precede it. A realization of the filled circuit with CP faults seeing the
selected gate is therefore a realization of the circuit itself: the location `j` of the circuit is
the composition of its waits and of `j`, faulty when one of them is. Under adversarial noise the
rate of `j` becomes at most the sum of the rates of its group.

This holds for block-local faults and for faults with one environment shared by all locations. The
latter is coupled to the locations in the order of the list, in which the waits before `j` directly
precede `j`, so that no two couplings are interchanged. No hypothesis on the schedule is needed.

## Main statements

* `QK.gate_idle`: the ideal wait location is the identity.
* `QSpec.exists_real_wfill`, `QSpec.exists_real_wfill_shared`: a realization of the filled circuit
  with faults confined to `F'` has the outcome distribution of a realization of the circuit with
  faults confined to the locations a location of `F'` is attributed to.
* `QSpec.exists_advNoise_of_wattr`: the same for adversarial noise, with the rates added over
  each group.
* `QSpec.profileReduces_wfill`, `QSpec.profileReduces_wfill_shared`: with groups of at most `D`
  locations, the rate of an injection is unchanged and the rate of the other locations is multiplied
  by at most `D`.
-/

open Finset
open scoped Kronecker Matrix

namespace HilbertMB

namespace MemTower

open HilbertStrip

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **The ideal wait location is the identity**, whatever the memory. -/
theorem QK.gate_idle (q : Q) (m : Q → F2) (o : (QK.idle q).op.O) :
    (QK.idle q).op.gate m o = 1 := by
  change BlockCode.place1 q (MemEC.phaseM 0) = 1
  have : MemEC.phaseM 0 = 1 := by
    rw [MemEC.phaseM, ← Matrix.diagonal_one]
    congr 1
    funext b
    simp
  rw [this, BlockCode.place1, Function.update_eq_self_iff.2 rfl]
  exact Matrix.piKron_one

/-- **Equal locations have the same operators and the same memory update**, up to the identification
of their outcomes. -/
theorem QK.exists_outcome_equiv {a b : QK Q} (h : a = b) :
    ∃ φ : a.op.O ≃ b.op.O, ∀ m o, b.op.gate m (φ o) = a.op.gate m o ∧
      b.op.upd m (φ o) = a.op.upd m o := by
  subst h
  exact ⟨Equiv.refl _, fun _ _ => ⟨rfl, rfl⟩⟩

namespace QSpec

/-! ### The filled circuit has additional identity locations -/

section Group

variable (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ)

/-- **The attribution is monotone**: the groups follow each other in the filled circuit. -/
theorem wattr_mono : Monotone (A.wattr τ) := fun a b h => by
  obtain ⟨⟨ja, ta⟩, rfl⟩ := (A.wEq τ).surjective a
  obtain ⟨⟨jb, tb⟩, rfl⟩ := (A.wEq τ).surjective b
  rw [wattr_wEq, wattr_wEq]
  exact not_lt.1 fun hlt => absurd h (not_le.2 ((A.wEq_lt_iff τ).2 (.inl hlt)))

/-- A location of the filled circuit is the last of its group, a location of the circuit, or a wait
location. -/
theorem wfill_kind_of_ne {y : Fin (A.wn τ + 2)}
    (hy : y ≠ A.wEq τ ⟨A.wattr τ y, A.wlast τ (A.wattr τ y)⟩) :
    ∃ q, (A.wfill τ).kind y = QK.idle q := by
  obtain ⟨⟨j, t⟩, rfl⟩ := (A.wEq τ).surjective y
  rw [wattr_wEq] at hy
  by_cases ht : t.val < (A.wcells τ j).length
  · exact ⟨_, A.wfill_kind_wait τ j t ht⟩
  · rw [A.eq_wlast_of_not_lt τ ht] at hy
    exact absurd rfl hy

/-- A location of the filled circuit acts on qubits of the location it is attributed to. -/
theorem blk_wfill_subset_blk_wattr (y : Fin (A.wn τ + 2)) :
    (A.wfill τ).blk y ⊆ A.blk (A.wattr τ y) := by
  obtain ⟨⟨j, t⟩, rfl⟩ := (A.wEq τ).surjective y
  rw [wattr_wEq]
  exact A.blk_wfill_subset τ j t

/-- **The locations of the circuit in the filled circuit** have their operators and memory
updates. -/
theorem exists_outcome_equiv_wfill (j : Fin (n + 2)) :
    ∃ φ : (A.wfill τ).circuit.O (A.wEq τ ⟨j, A.wlast τ j⟩) ≃ A.circuit.O j, ∀ m o,
      A.circuit.gate j m (φ o) = (A.wfill τ).circuit.gate (A.wEq τ ⟨j, A.wlast τ j⟩) m o ∧
        A.circuit.upd j m (φ o) = (A.wfill τ).circuit.upd (A.wEq τ ⟨j, A.wlast τ j⟩) m o :=
  QK.exists_outcome_equiv (A.wfill_kind_last τ j)

/-- **A wait location** applies the identity and does not change the memory. -/
theorem gate_upd_wfill_of_ne (y : Fin (A.wn τ + 2))
    (hy : y ≠ A.wEq τ ⟨A.wattr τ y, A.wlast τ (A.wattr τ y)⟩) (m o) :
    (A.wfill τ).circuit.gate y m o = 1 ∧ (A.wfill τ).circuit.upd y m o = m := by
  obtain ⟨q, h⟩ := A.wfill_kind_of_ne τ hy
  have key : ∀ (a : QK Q), a = QK.idle q → ∀ o : a.op.O, a.op.gate m o = 1 ∧ a.op.upd m o = m := by
    rintro _ rfl o
    exact ⟨QK.gate_idle q m o, rfl⟩
  exact key _ h o

end Group

/-! ### The realization of the circuit from a realization of the filled circuit -/

/-- **Lemma 14.5 for wait locations**, the final state: a realization of the filled circuit with
block-local faults has the final state of such a realization of the circuit, with faults confined to
the locations to which those of `F'` are attributed. -/
theorem exists_real_wfill_state (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {Eb : Type} [Fintype Eb]
    [DecidableEq Eb] {F' : Finset (Fin (A.wn τ + 2))}
    (r : (A.wfill τ).circuit.ViewLocalRealization (A.wfill τ).blk Eb F') :
    ∃ r₀ : A.circuit.ViewLocalRealization A.blk Eb (F'.image (A.wattr τ)),
      r₀.toRealization.state (n + 2) = r.toRealization.state (A.wn τ + 2) := by
  obtain ⟨r₀, h1, h2⟩ := CMCircuit.exists_real_of_idle (A.wattr_mono τ)
    (fun j => A.wattr_wEq τ j _) rfl rfl (A.exists_outcome_equiv_wfill τ)
    (A.gate_upd_wfill_of_ne τ) r.toViewRealization
  exact ⟨{ r₀ with
    loc_local := h2 (fun j =>
      { carrier := {N | IsBlockLocal N (A.blk j)}
        one_mem' := isBlockLocal_one' _
        mul_mem' := IsBlockLocal.mul })
      fun y m k => (r.loc_local y m k).mono (A.blk_wfill_subset_blk_wattr τ y) }, h1⟩

variable [Fintype Out] [DecidableEq Out]

omit [Fintype Out] in
/-- **Lemma 14.5 for wait locations**: a realization of the filled circuit with block-local CP
faults seeing the selected gate, confined to `F'`, has the outcome distribution of a
realization of the circuit in the same class, with faults confined to the locations to which
the locations of `F'` are attributed. -/
theorem exists_real_wfill (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ)
    {F' : Finset (Fin (A.wn τ + 2))}
    (r : (A.wfill τ).circuit.AnyViewRealization (A.wfill τ).blk F') :
    ∃ r₀ : A.circuit.AnyViewRealization A.blk (F'.image (A.wattr τ)),
      r₀.real.toViewRealization.out = r.real.toViewRealization.out := by
  obtain ⟨r₀, h⟩ := A.exists_real_wfill_state τ r.real
  exact ⟨⟨r.Eb, r₀⟩, CMCircuit.ViewRealization.out_eq_of_state_eq rfl h⟩

/-- **Lemma 14.5 for wait locations with one environment shared by all locations** (Gottesman,
Definition 14.1): the statement of `QSpec.exists_real_wfill` for this noise. -/
theorem exists_real_wfill_shared (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ)
    {F' : Finset (Fin (A.wn τ + 2))}
    (r : ((A.wfill τ).circuit.noisySharedAny (A.wfill τ).blk).Real F') :
    ∃ r₀ : (A.circuit.noisySharedAny A.blk).Real (F'.image (A.wattr τ)),
      (A.circuit.noisySharedAny A.blk).out r₀ =
        ((A.wfill τ).circuit.noisySharedAny (A.wfill τ).blk).out r :=
  CMCircuit.exists_real_noisySharedAny_of_idle (A.wattr_mono τ) (fun j => A.wattr_wEq τ j _) rfl rfl
    rfl (A.exists_outcome_equiv_wfill τ) (A.gate_upd_wfill_of_ne τ)
    (fun y => .inl (A.blk_wfill_subset_blk_wattr τ y)) r

omit [DecidableEq Out] in
/-- **Adversarial noise on the filled circuit is adversarial noise on the circuit**: same
outcome distribution, the rate of a location at most the sum of the rates of its group
(its wait locations and itself), if every realization on the filled circuit has the outcome
distribution of a realization on the circuit with the faults at the locations to which the faults
are attributed. -/
theorem exists_advNoise_of_wattr (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ)
    {N₁ : NoisyCircuit.{0, 0, 1} (Fin (A.wn τ + 2)) Out}
    {N₀ : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out}
    (sim : ∀ {F'} (r : N₁.Real F'), ∃ r0 : N₀.Real (F'.image (A.wattr τ)), N₀.out r0 = N₁.out r)
    {I : Type} [Fintype I] (ν : AdvNoise N₁ I) :
    ∃ ν₀ : AdvNoise N₀ I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ ∑ y with A.wattr τ y = L, ν.rate y := by
  let R : LevelReduction N₁ N₀ :=
    { bad := fun Φ => Φ.image (A.wattr τ)
      malignant := fun L => (univ.filter fun y => A.wattr τ y = L).map
        ⟨fun y => {y}, singleton_injective⟩
      sim := fun r => sim r
      exists_disjoint_witness := fun Φ => by
        refine ⟨fun L => if h : ∃ y ∈ Φ, A.wattr τ y = L then {h.choose} else ∅,
          fun L hL => ?_, fun L hL L' hL' hne => ?_⟩
        · have h : ∃ y ∈ Φ, A.wattr τ y = L := by simpa using hL
          simp only [h, ↓reduceDIte]
          exact ⟨mem_map.2 ⟨h.choose, mem_filter.2 ⟨mem_univ _, h.choose_spec.2⟩, rfl⟩,
            singleton_subset_iff.2 h.choose_spec.1⟩
        · have h : ∃ y ∈ Φ, A.wattr τ y = L := by simpa using hL
          have h' : ∃ y ∈ Φ, A.wattr τ y = L' := by simpa using hL'
          simp only [h, h', ↓reduceDIte, disjoint_singleton]
          intro he
          exact hne (h.choose_spec.2.symm.trans ((congrArg _ he).trans h'.choose_spec.2)) }
  refine ⟨R.reduce ν, R.reduce_out ν, fun L => le_of_eq ?_⟩
  rw [LevelReduction.reduce_rate]
  change ∑ S ∈ (univ.filter fun y => A.wattr τ y = L).map _, ∏ l ∈ S, ν.rate l = _
  rw [sum_map]
  simp

omit [DecidableEq Out] in
/-- **The two rates after absorbing the wait locations**: if every location is preceded by
fewer than `D` wait locations, noise with the rates `r` on the filled circuit is noise on the
circuit with the rate `r true` at the injections (they are preceded by no wait location) and
`D r false` at the other locations, for two classes of noise as in
`QSpec.exists_advNoise_of_wattr`. -/
theorem profileReduces_of_wattr (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {D : ℕ}
    (hD : ∀ j, A.wlen τ j ≤ D) {N₁ : NoisyCircuit.{0, 0, 1} (Fin (A.wn τ + 2)) Out}
    {N₀ : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out}
    (sim : ∀ {F'} (r : N₁.Real F'), ∃ r0 : N₀.Real (F'.image (A.wattr τ)), N₀.out r0 = N₁.out r)
    (I : Type) [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I N₁ N₀ (A.wfill τ).injKind A.injKind r
      (fun b => if b then r true else D * r false) := by
  intro ν hν
  obtain ⟨ν₀, ho, hr0⟩ := A.exists_advNoise_of_wattr τ sim ν
  refine ⟨ν₀, ho, fun L => (hr0 L).trans ?_⟩
  have h1 : ∑ y with A.wattr τ y = L, ν.rate y ≤ ∑ y with A.wattr τ y = L, r (A.injKind L) :=
    Finset.sum_le_sum fun y hy => by
      have := hν y
      rwa [A.injKind_wfill, (Finset.mem_filter.1 hy).2] at this
  rw [Finset.sum_const, A.card_fibre_wattr, nsmul_eq_mul] at h1
  refine h1.trans ?_
  cases hL : A.injKind L
  · simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hD L)) (hr false)
  · have hR : (A.kind L).IsReset := QK.IsInj.isReset (by simpa [injKind] using hL)
    simp [A.wlen_of_isReset τ hR]

/-- **The two rates after absorbing the wait locations**, for block-local noise. -/
theorem profileReduces_wfill (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {D : ℕ}
    (hD : ∀ j, A.wlen τ j ≤ D) (I : Type) [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I ((A.wfill τ).circuit.noisyViewAny (A.wfill τ).layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) (A.wfill τ).injKind A.injKind r
      (fun b => if b then r true else D * r false) :=
  A.profileReduces_of_wattr τ hD (fun r => A.exists_real_wfill τ r) I hr

/-- **The two rates after absorbing the wait locations**, for noise with one environment shared by
all locations (Gottesman, Definition 14.1). -/
theorem profileReduces_wfill_shared (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {D : ℕ}
    (hD : ∀ j, A.wlen τ j ≤ D) (I : Type) [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I ((A.wfill τ).circuit.noisySharedAny (A.wfill τ).layout.blk)
      (A.circuit.noisySharedAny A.layout.blk) (A.wfill τ).injKind A.injKind r
      (fun b => if b then r true else D * r false) :=
  A.profileReduces_of_wattr τ hD (fun r => A.exists_real_wfill_shared τ r) I hr

end QSpec

end MemTower

end HilbertMB

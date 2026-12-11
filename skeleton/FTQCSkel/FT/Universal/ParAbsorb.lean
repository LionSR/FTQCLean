/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Universal.ParSched

/-!
# Faulty wait locations are faults of the location they precede

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.3 (storage
errors at wait locations), Section 15.5.1 (a gate preceded by wait locations is a gate with a
larger error rate), with Definitions 10.2 and 14.1 for the noise.

In the filled circuit `QSpec.wfill` the wait locations before a location `j` act on the qubits
of `j` and directly precede it. A realization of the filled circuit with block-local CP faults
seeing the selected gate is therefore a realization of the circuit itself: the location `j`
of the circuit is the composition of its waits and of `j`, faulty when one of them is. Under
adversarial noise the rate of `j` becomes at most the sum of the rates of its group.

No hypothesis on the schedule is needed.

## Main statements

* `QK.gate_idle`: the ideal wait location is the identity.
* `QSpec.exists_real_wfill`: a realization of the filled circuit with faults confined to `F'`
  has the outcome distribution of a realization of the circuit with faults confined to the
  locations a location of `F'` is attributed to.
* `QSpec.exists_advNoise_wfill`: the same for adversarial noise, with the rates added over
  each group.
* `QSpec.profileReduces_wfill`: with groups of at most `D` locations, the rate of an injection
  is unchanged and the rate of the other locations is multiplied by at most `D`.
-/

open Finset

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

namespace QSpec

variable [Fintype Out] [DecidableEq Out]

-- SKEL unit=g10.par_absorb size=L route=merge the Kraus families of each group into one location
omit [Fintype Out] in
/-- **Lemma 14.5 for wait locations**: a realization of the filled circuit with block-local CP
faults seeing the selected gate, confined to `F'`, has the outcome distribution of a
realization of the circuit in the same class, with faults confined to the locations to which
the locations of `F'` are attributed. -/
theorem exists_real_wfill (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ)
    {F' : Finset (Fin (A.wn τ + 2))}
    (r : (A.wfill τ).circuit.AnyViewRealization (A.wfill τ).blk F') :
    ∃ r0 : A.circuit.AnyViewRealization A.blk (F'.image (A.wattr τ)),
      r0.real.toViewRealization.out = r.real.toViewRealization.out := by
  sorry

/-- **Adversarial noise on the filled circuit is adversarial noise on the circuit**: same
outcome distribution, the rate of a location at most the sum of the rates of its group
(its wait locations and itself). -/
theorem exists_advNoise_wfill (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise ((A.wfill τ).circuit.noisyViewAny (A.wfill τ).layout.blk) I) :
    ∃ ν₀ : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ ∑ y with A.wattr τ y = L, ν.rate y := by
  let R : LevelReduction ((A.wfill τ).circuit.noisyViewAny (A.wfill τ).layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) :=
    { bad := fun Φ => Φ.image (A.wattr τ)
      malignant := fun L => (univ.filter fun y => A.wattr τ y = L).map
        ⟨fun y => {y}, singleton_injective⟩
      sim := fun r => A.exists_real_wfill τ r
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

/-- **The two rates after absorbing the wait locations**: if every location is preceded by
fewer than `D` wait locations, noise with the rates `r` on the filled circuit is noise on the
circuit with the rate `r true` at the injections (they are preceded by no wait location) and
`D r false` at the other locations. -/
theorem profileReduces_wfill (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {D : ℕ}
    (hD : ∀ j, A.wlen τ j ≤ D) (I : Type) [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I ((A.wfill τ).circuit.noisyViewAny (A.wfill τ).layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) (A.wfill τ).injKind A.injKind r
      (fun b => if b then r true else D * r false) := by
  intro ν hν
  obtain ⟨ν₀, ho, hr0⟩ := A.exists_advNoise_wfill τ ν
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

end QSpec

end MemTower

end HilbertMB

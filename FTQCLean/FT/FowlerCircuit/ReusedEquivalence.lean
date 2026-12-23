/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LayeredRecords
import FTQCLean.FT.FowlerCircuit.ReusedAncillas
import FTQCLean.Semantics.CircuitBridge

/-!
# Errors have the same effect with reused ancillas and with new ancillas

`ReusedAncillas.lean` defines the syndrome extraction circuit of `1009.3686`, Fig. 1, in which the
ancillas are measured in every round and never reset. This file compares it with the circuit of
`LayeredCircuit.lean`, which has new ancillas in every round. The comparison goes backwards through
the layers. In the gate layers of a round both circuits do the same. At the end of a round the
circuit with new ancillas drops the errors of the ancillas, and the circuit with the same ancillas
keeps them.

The only assumption on the parity `w` is `ParallelSched.IgnoresAncillaStabilizers`: an operator on
the ancillas of a round that preserves their initial state has no effect at the start of the round.
All detection events and logical readouts of the surface code have this property.

## Main results

* `ParallelSched.flipParity_reuseMask`: **corresponding errors flip the same parities**.
* `ParallelSched.isCommutingCheck_reuseMask`: the parities commute with all measurements of the
  circuit with the same ancillas.
-/

open Matrix FlatCircuit Finset

namespace ParallelSched

variable {V A B : Type} {T : ℕ} [DecidableEq V] [DecidableEq A] [DecidableEq B]
variable [Fintype V] [Fintype A] [Fintype B]
variable (S : ParallelSched V A B) (O : Serialization V A B T) {τ : SinglePauliType}

/-! ### One layer -/

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] in
/-- The sum over the measurements of round `r`. -/
theorem sum_measLayer (r : Fin T) (f : Slot V A B T → F2) :
    ∑ σ, (if 5 * r.val + 4 ≤ time σ ∧ time σ < 5 * r.val + 5 then f σ else 0) =
      ∑ a, f (xMeas r a) + ∑ b, f (zMeas r b) := by
  have h1 : ∀ (r' : Fin T) (k : Fin 4),
      ¬ (5 * r.val + 4 ≤ 5 * r'.val + k.val ∧ 5 * r'.val + k.val < 5 * r.val + 5) := by
    intro r' k h; omega
  have h2 : ∀ r' : Fin T, 5 * r.val + 4 ≤ 5 * r'.val + 4 ∧ 5 * r'.val + 4 < 5 * r.val + 5 ↔
      r' = r := by
    intro r'; rw [Fin.ext_iff]; omega
  have h3 : ¬ (5 * r.val + 4 ≤ 5 * T ∧ 5 * T < 5 * r.val + 5) := by have := r.isLt; omega
  rw [sum_slot]
  simp only [time, h1, h2, h3, ite_false, sum_const_zero, zero_add, add_zero]
  rw [sum_eq_single r (by simp +contextual) (by simp),
    sum_eq_single r (by simp +contextual) (by simp)]
  simp

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] in
/-- The sum over the final measurements. -/
theorem sum_finalLayer (f : Slot V A B T → F2) :
    ∑ σ, (if 5 * T ≤ time σ then f σ else 0) = ∑ q, f (Sum.inr q) := by
  have h1 : ∀ (r : Fin T) (k : Fin 4), ¬ 5 * T ≤ 5 * r.val + k.val := by intro r k; omega
  have h2 : ∀ r : Fin T, ¬ 5 * T ≤ 5 * r.val + 4 := by intro r; omega
  rw [sum_slot]
  simp [time, h1, h2]

section Layer

variable {Q : Type} [Fintype Q] [DecidableEq Q] {I : Slot V A B T → CircuitInstr Q}
variable (w : Fin (O.flat I).numMeas → F2)

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] [DecidableEq Q] in
theorem slotFlip_mpp {σ : Slot V A B T} {P : Pauli Q} (h : I σ = .mpp P) (E : Pauli Q) :
    slotFlip O w E σ = maskAt O w σ * Symp.form E.toSymp P.toSymp := by
  simp only [slotFlip, h]

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] in
/-- **The measurement layer of round `r`**: the ancilla `xq a` of an `X`-check is measured in the
`X` basis and the ancilla `zq b` of a `Z`-check in the `Z` basis. -/
theorem flipParity_measLayer (r : Fin T) {xq : A → Q} {zq : B → Q}
    (hx : ∀ a, I (xMeas r a) = .mpp (Pauli.X (xq a)))
    (hz : ∀ b, I (zMeas r b) = .mpp (Pauli.Z (zq b))) (E : Pauli Q) :
    (O.flat I).flipParity w (layerStep O (5 * r.val + 4)) E =
      (∑ a, maskAt O w (xMeas r a) * E.z (xq a) + ∑ b, maskAt O w (zMeas r b) * E.x (zq b)) +
        (O.flat I).flipParity w (layerStep O (5 * (r.val + 1))) E := by
  rw [flipParity_layer O w E (κ₂ := 5 * r.val + 5) (by omega), sum_measLayer]
  · simp only [slotFlip_mpp O w (hx _), slotFlip_mpp O w (hz _), form_X, form_Z]
    rfl
  · rintro (⟨r', ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q) g h1 h2 hg
    · simp only [time] at h1 h2; omega
    · simp only [time] at h1 h2; omega
    · have h : r' = r := by simp only [time] at h1 h2; exact Fin.ext (by omega)
      subst h; cases (hx a).symm.trans hg
    · have h : r' = r := by simp only [time] at h1 h2; exact Fin.ext (by omega)
      subst h; cases (hz b).symm.trans hg
    · simp only [time] at h1 h2; have := r.isLt; omega

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] in
/-- **The layer of the final measurements.** -/
theorem flipParity_finalLayer {dqs : V → Q}
    (hq : ∀ q, I (Sum.inr q) = .mpp (τ.toPauli (dqs q))) (E : Pauli Q) :
    (O.flat I).flipParity w (layerStep O (5 * T)) E =
      ∑ q, maskAt O w (Sum.inr q) * Symp.form E.toSymp (τ.toPauli (dqs q) : Pauli Q).toSymp := by
  rw [flipParity_of_fixed O w E (by omega), sum_finalLayer]
  · simp only [slotFlip_mpp O w (hq _)]
  · rintro (⟨r', ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q) g h1 hg
    · simp only [time] at h1; omega
    · simp only [time] at h1; omega
    · simp only [time] at h1; omega
    · simp only [time] at h1; omega
    · cases (hq q).symm.trans hg

end Layer

/-! ### The ancillas of the circuit with new ancillas -/

variable {I : Slot V A B T → CircuitInstr (Qb V A B T)} (w : Fin (O.flat I).numMeas → F2)

/-- **Operators on the ancillas of a round that preserve their initial state have no effect** on the
parity `w` at the start of the round: products of `X` operators on the ancillas of the `X`-checks
and of `Z` operators on the ancillas of the `Z`-checks. -/
def IgnoresAncillaStabilizers : Prop :=
  ∀ (r : Fin T) (E : Pauli (QbR V A B)),
    (O.flat I).flipParity w (layerStep O (5 * r.val)) (fixPart r.val E) = 0

/-- The mask at the measurement of the ancilla of an `X`-check in round `r`, and zero after the last
round. -/
def xMaskAt (r : ℕ) (a : A) : F2 := if h : r < T then maskAt O w (xMeas ⟨r, h⟩ a) else 0

/-- The mask at the measurement of the ancilla of a `Z`-check in round `r`, and zero after the last
round. -/
def zMaskAt (r : ℕ) (b : B) : F2 := if h : r < T then maskAt O w (zMeas ⟨r, h⟩ b) else 0

variable {S}

theorem IsFresh.toPauliAut_flipPart (hI : S.IsFresh τ I) (r : ℕ) (E : Pauli (QbR V A B))
    {σ : Slot V A B T} {g : CliffordGate (Qb V A B T)} (hg : I σ = .gate g) :
    g.toPauliAut (flipPart r E) = flipPart r E := by
  rcases σ with ⟨r', ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q
  · rw [hI.round] at hg
    simp only [slotInstr] at hg
    split at hg <;> cases hg
    exacts [toPauliAut_cnot_eq_self _ rfl rfl, toPauliAut_pauli_one _]
  · rw [hI.round] at hg
    simp only [slotInstr] at hg
    split at hg <;> cases hg
    exacts [toPauliAut_cnot_eq_self _ rfl rfl, toPauliAut_pauli_one _]
  · rw [hI.round] at hg; cases hg
  · rw [hI.round] at hg; cases hg
  · rw [hI.final] at hg; cases hg

/-- After round `r` its ancillas are not used again. -/
theorem IsFresh.toPauliAut_fixPart (hI : S.IsFresh τ I) (r : ℕ) (E : Pauli (QbR V A B))
    {σ : Slot V A B T} (hσ : 5 * (r + 1) ≤ time σ) {g : CliffordGate (Qb V A B T)}
    (hg : I σ = .gate g) : g.toPauliAut (fixPart r E) = fixPart r E := by
  rcases σ with ⟨r', ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q
  · have h : r'.val ≠ r := by simp only [time] at hσ; omega
    rw [hI.round] at hg
    simp only [slotInstr] at hg
    split at hg <;> cases hg
    exacts [toPauliAut_cnot_eq_self _ (by simp [fixPart, h]) rfl, toPauliAut_pauli_one _]
  · have h : r'.val ≠ r := by simp only [time] at hσ; omega
    rw [hI.round] at hg
    simp only [slotInstr] at hg
    split at hg <;> cases hg
    exacts [toPauliAut_cnot_eq_self _ rfl (by simp [fixPart, h]), toPauliAut_pauli_one _]
  · rw [hI.round] at hg; cases hg
  · rw [hI.round] at hg; cases hg
  · rw [hI.final] at hg; cases hg

theorem IsFresh.slotFlip_flipPart (hI : S.IsFresh τ I) (r : ℕ) (E : Pauli (QbR V A B)) :
    (∀ r' a k, slotFlip O w (flipPart r E) (xSlot r' a k) = 0) ∧
    (∀ r' b k, slotFlip O w (flipPart r E) (zSlot r' b k) = 0) ∧
    (∀ r' a, slotFlip O w (flipPart r E) (xMeas r' a) =
      if r'.val = r then maskAt O w (xMeas r' a) * E.z (Sum.inr (Sum.inl a)) else 0) ∧
    (∀ r' b, slotFlip O w (flipPart r E) (zMeas r' b) =
      if r'.val = r then maskAt O w (zMeas r' b) * E.x (Sum.inr (Sum.inr b)) else 0) ∧
    ∀ q, slotFlip O w (flipPart r E) (Sum.inr q) = 0 := by
  refine ⟨fun r' a k => ?_, fun r' b k => ?_, fun r' a => ?_, fun r' b => ?_, fun q => ?_⟩
  · have h := hI.round (r', Sum.inl (a, k))
    rcases hq : S.sX a k with _ | q <;> simp only [slotInstr, hq] at h <;> simp only [slotFlip, h]
  · have h := hI.round (r', Sum.inr (Sum.inl (b, k)))
    rcases hq : S.sZ b k with _ | q <;> simp only [slotInstr, hq] at h <;> simp only [slotFlip, h]
  · rw [slotFlip_mpp O w (hI.round _), form_X]
    simp [flipPart]
  · rw [slotFlip_mpp O w (hI.round _), form_Z]
    simp [flipPart]
  · rw [slotFlip_mpp O w (hI.final q), form_toPauli]
    simp [flipPart]

/-- **An error that changes the measured value of an ancilla** flips the outcome of round `r`. -/
theorem IsFresh.flipParity_flipPart (hI : S.IsFresh τ I) (r : Fin T) (E : Pauli (QbR V A B)) :
    (O.flat I).flipParity w (layerStep O (5 * r.val)) (flipPart r.val E) =
      ∑ a, maskAt O w (xMeas r a) * E.z (Sum.inr (Sum.inl a)) +
        ∑ b, maskAt O w (zMeas r b) * E.x (Sum.inr (Sum.inr b)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI.slotFlip_flipPart O w r.val E
  rw [flipParity_of_fixed O w _ (by omega) fun σ g _ hg => hI.toPauliAut_flipPart _ _ hg, sum_slot]
  simp only [h1, h2, h3, h4, h5, ite_self, sum_const_zero, zero_add, add_zero, time, Fin.val_inj]
  rw [sum_eq_single r (by simp +contextual) (by simp),
    sum_eq_single r (by simp +contextual) (by simp)]
  simp

/-- An error on an ancilla after its measurement has no effect. -/
theorem IsFresh.flipParity_ancilla (hI : S.IsFresh τ I) (r : ℕ) (hr : r < T)
    (E : Pauli (QbR V A B)) :
    (O.flat I).flipParity w (layerStep O (5 * (r + 1))) (flipPart r E) = 0 ∧
      (O.flat I).flipParity w (layerStep O (5 * (r + 1))) (fixPart r E) = 0 := by
  constructor
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hI.slotFlip_flipPart O w r E
    rw [flipParity_of_fixed O w _ (by omega) fun σ g _ hg => hI.toPauliAut_flipPart _ _ hg,
      sum_slot]
    have h6 : ∀ (r' : Fin T) (x : F2),
        (if 5 * (r + 1) ≤ 5 * r'.val + 4 then if r'.val = r then x else 0 else 0) = 0 := by
      intro r' x
      split_ifs <;> first | omega | rfl
    simp [h1, h2, h3, h4, h5, time, h6]
  · rw [flipParity_of_fixed O w _ (by omega) fun σ g h hg => hI.toPauliAut_fixPart _ _ h hg]
    refine sum_eq_zero fun σ _ => ite_eq_right_iff.2 fun hσ => ?_
    rcases σ with ⟨r', ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q
    · have h := hI.round (r', Sum.inl (a, k))
      rcases hq : S.sX a k with _ | q <;> simp only [slotInstr, hq] at h <;>
        simp only [slotFlip, h]
    · have h := hI.round (r', Sum.inr (Sum.inl (b, k)))
      rcases hq : S.sZ b k with _ | q <;> simp only [slotInstr, hq] at h <;>
        simp only [slotFlip, h]
    · rw [slotFlip_mpp O w (hI.round _), form_X]
      simp [fixPart]
    · rw [slotFlip_mpp O w (hI.round _), form_Z]
      simp [fixPart]
    · rw [slotFlip_mpp O w (hI.final q), form_toPauli]
      simp [fixPart]

/-- After the measurements of round `r` only the error on the data qubits counts. -/
theorem IsFresh.flipParity_lift_end (hI : S.IsFresh τ I) (r : ℕ) (hr : r < T)
    (E : Pauli (QbR V A B)) :
    (O.flat I).flipParity w (layerStep O (5 * (r + 1))) (lift r E) =
      (O.flat I).flipParity w (layerStep O (5 * (r + 1))) (lift T E) := by
  obtain ⟨h1, h2⟩ := hI.flipParity_ancilla O w r hr E
  rw [flipParity_congr _ _ _ (lift_split r E).1 (lift_split r E).2, flipParity_mul,
    flipParity_mul, h1, h2, add_zero, add_zero]

/-- At the start of round `r` an error on the ancillas counts if it changes the measured values. -/
theorem IsFresh.flipParity_lift_start (hI : S.IsFresh τ I) (hw : IgnoresAncillaStabilizers O w)
    {r : ℕ} (hr : r ≤ T) (E : Pauli (QbR V A B)) :
    (O.flat I).flipParity w (layerStep O (5 * r)) (lift r E) =
      (∑ a, xMaskAt O w r a * E.z (Sum.inr (Sum.inl a)) +
        ∑ b, zMaskAt O w r b * E.x (Sum.inr (Sum.inr b))) +
        (O.flat I).flipParity w (layerStep O (5 * r)) (lift T E) := by
  rcases hr.lt_or_eq with h | rfl
  · rw [flipParity_congr _ _ _ (lift_split r E).1 (lift_split r E).2, flipParity_mul,
      flipParity_mul, hw ⟨r, h⟩ E, hI.flipParity_flipPart O w ⟨r, h⟩ E, add_zero, add_comm]
    simp only [xMaskAt, zMaskAt, dite_eq_left h]
  · simp [xMaskAt, zMaskAt]

/-! ### The comparison -/

variable (S τ)

theorem maskAt_reuseMask_x (r : Fin T) (a : A) :
    maskAt O (reuseMask (I' := S.slotInstrR τ) O w) (xMeas r a) =
      xMaskAt O w r.val a + xMaskAt O w (r.val + 1) a := by
  rw [maskAt_reuseMask O w (P := Pauli.X (Sum.inr (Sum.inl a))) rfl]
  simp only [xMaskAt, r.isLt, dite_true, nextSlot]
  split_ifs <;> rfl

theorem maskAt_reuseMask_z (r : Fin T) (b : B) :
    maskAt O (reuseMask (I' := S.slotInstrR τ) O w) (zMeas r b) =
      zMaskAt O w r.val b + zMaskAt O w (r.val + 1) b := by
  rw [maskAt_reuseMask O w (P := Pauli.Z (Sum.inr (Sum.inr b))) rfl]
  simp only [zMaskAt, r.isLt, dite_true, nextSlot]
  split_ifs <;> rfl

theorem maskAt_reuseMask_final (q : V) :
    maskAt O (reuseMask (I' := S.slotInstrR τ) O w) (Sum.inr q) = maskAt O w (Sum.inr q) := by
  rw [maskAt_reuseMask O w (P := τ.toPauli (Sum.inl q)) rfl]
  simp [nextSlot]

variable {S τ}

/-- The comparison at the start of the final layer. -/
theorem flipParity_reuseMask_final (hI : S.IsFresh τ I) (E : Pauli (QbR V A B)) :
    (S.circR O τ).flipParity (reuseMask O w) (layerStep O (5 * T)) E =
      (O.flat I).flipParity w (layerStep O (5 * T)) (lift T E) := by
  rw [flipParity_finalLayer O _ (dqs := Sum.inl) (fun _ => rfl),
    flipParity_finalLayer O _ (dqs := dq) hI.final]
  refine sum_congr rfl fun q _ => ?_
  rw [maskAt_reuseMask_final, form_toPauli, form_toPauli]
  rfl

/-- The comparison at the measurement layer of a round, from the start of the next round. -/
theorem flipParity_reuseMask_meas (hI : S.IsFresh τ I) (hw : IgnoresAncillaStabilizers O w)
    (r : Fin T)
    (h : ∀ E, (S.circR O τ).flipParity (reuseMask O w) (layerStep O (5 * (r.val + 1))) E =
      (O.flat I).flipParity w (layerStep O (5 * (r.val + 1))) (lift (r.val + 1) E))
    (E : Pauli (QbR V A B)) :
    (S.circR O τ).flipParity (reuseMask O w) (layerStep O (5 * r.val + 4)) E =
      (O.flat I).flipParity w (layerStep O (5 * r.val + 4)) (lift r.val E) := by
  rw [flipParity_measLayer O _ r (xq := fun a => Sum.inr (Sum.inl a))
      (zq := fun b => Sum.inr (Sum.inr b)) (fun _ => rfl) (fun _ => rfl) E, h,
    flipParity_measLayer O w r (xq := xa r) (zq := zb r) (fun _ => hI.round _)
      (fun _ => hI.round _),
    hI.flipParity_lift_start O w hw r.isLt, hI.flipParity_lift_end O w r.val r.isLt]
  simp only [maskAt_reuseMask_x, maskAt_reuseMask_z, lift, liftV, ite_true, add_mul,
    sum_add_distrib]
  have h1 : ∀ a, xMaskAt O w r.val a = maskAt O w (xMeas r a) := fun a => by simp [xMaskAt]
  have h2 : ∀ b, zMaskAt O w r.val b = maskAt O w (zMeas r b) := fun b => by simp [zMaskAt]
  simp only [h1, h2]
  grind

/-- The comparison in the gate layers of a round, from its measurement layer. -/
theorem flipParity_reuseMask_gates (hI : S.IsFresh τ I) {r : ℕ} (hr : r < T)
    (h : ∀ E, (S.circR O τ).flipParity (reuseMask O w) (layerStep O (5 * r + 4)) E =
      (O.flat I).flipParity w (layerStep O (5 * r + 4)) (lift r E)) {j : ℕ} (hj : j ≤ 4)
    (E : Pauli (QbR V A B)) :
    (S.circR O τ).flipParity (reuseMask O w) (layerStep O (5 * r + j)) E =
      (O.flat I).flipParity w (layerStep O (5 * r + j)) (lift r E) := by
  have key : ∀ s, s ≤ layerStep O (5 * r + 4) → layerStep O (5 * r) ≤ s → ∀ E,
      (S.circR O τ).flipParity (reuseMask O w) s E = (O.flat I).flipParity w s (lift r E) := by
    intro s hs
    induction hs using Nat.decreasingInduction with
    | self => exact fun _ => h
    | of_succ s hs ih =>
      intro h1 E
      have hlt : s < Fintype.card (Slot V A B T) := hs.trans_le (layerStep_le_card O _)
      obtain ⟨σ, rfl⟩ := O.exists_code_eq hlt
      have h2 : time σ < 5 * r + 4 := by
        rw [← not_le, ← layerStep_le_code_iff O]; omega
      obtain ⟨g, g', hg, hg', hE⟩ :=
        hI.exists_gate S hr ((layerStep_le_code_iff O _ σ).1 h1) h2
      have hl : O.code σ < (O.flat I).length := hlt.trans_eq (O.length_flat I).symm
      have hl' : O.code σ < (S.circR O τ).length :=
        hlt.trans_eq (O.length_flat (S.slotInstrR τ)).symm
      rw [flipParity_gate _ _ hl' ((O.getElem_flat_code _ σ hl').trans hg'),
        flipParity_gate _ _ hl ((O.getElem_flat_code _ σ hl).trans hg), ih (by omega), hE]
  exact key _ (layerStep_mono O (by omega)) (layerStep_mono O (by omega)) E

theorem flipParity_reuseMask_start (hI : S.IsFresh τ I) (hw : IgnoresAncillaStabilizers O w)
    {r : ℕ} (hr : r ≤ T) :
    ∀ E, (S.circR O τ).flipParity (reuseMask O w) (layerStep O (5 * r)) E =
      (O.flat I).flipParity w (layerStep O (5 * r)) (lift r E) := by
  induction hr using Nat.decreasingInduction with
  | self => exact flipParity_reuseMask_final O w hI
  | of_succ r hr ih =>
    exact flipParity_reuseMask_gates O w hI hr
      (flipParity_reuseMask_meas O w hI hw ⟨r, hr⟩ ih) (j := 0) (by omega)

/-- **Corresponding errors flip the same parities.** Let `E` be an error in round `r` of the circuit
in which all rounds use the same ancillas, before one of the gate layers or before the measurement
layer. It flips the parity `w` of the outcomes of the checks and of the final readouts exactly if
the same error, on the ancillas of round `r`, flips `w` in the circuit with new ancillas in every
round. -/
theorem flipParity_reuseMask (hI : S.IsFresh τ I) (hw : IgnoresAncillaStabilizers O w) {r : ℕ}
    (hr : r < T) {j : ℕ} (hj : j ≤ 4) (E : Pauli (QbR V A B)) :
    (S.circR O τ).flipParity (reuseMask O w) (layerStep O (5 * r + j)) E =
      (O.flat I).flipParity w (layerStep O (5 * r + j)) (lift r E) :=
  flipParity_reuseMask_gates O w hI hr (flipParity_reuseMask_meas O w hI hw ⟨r, hr⟩
    (flipParity_reuseMask_start O w hI hw hr)) hj E

/-! ### Commuting checks -/

/-- **The parities commute with all measurements** of the circuit in which all rounds use the same
ancillas: a measured operator, applied as an error right after its measurement, does not flip
them. -/
theorem isCommutingCheck_reuseMask (hI : S.IsFresh τ I) (hw : IgnoresAncillaStabilizers O w) :
    IsCommutingCheck (S.circR O τ) (reuseMask O w) := by
  rw [isCommutingCheck_iff_backPropSympAt]
  intro m
  rw [Symp.form_comm, ← dotProduct_pauliFlipVec_eq_form_backPropAt, dotProduct_pauliFlipVec,
    Fin.val_succ, ← code_slotOf O m]
  have hP := apply_slotOf O m
  generalize (S.circR O τ).measPauli m = P at hP
  generalize slotOf O m = σ at hP
  -- After its measurement the operator passes only measurements until the end of the layer.
  have hlayer : ∀ κ, time σ < κ → κ ≤ time σ + 1 →
      (∀ (σ' : Slot V A B T) P', time σ' = time σ → S.slotInstrR τ σ' = .mpp P' →
        Symp.form P.toSymp P'.toSymp = 0) →
      (∀ (σ' : Slot V A B T) g, time σ' = time σ → S.slotInstrR τ σ' ≠ .gate g) →
      (S.circR O τ).flipParity (reuseMask O w) (O.code σ + 1) P =
        (S.circR O τ).flipParity (reuseMask O w) (layerStep O κ) P := by
    intro κ h1 h2 h3 h4
    have h5 : O.code σ + 1 ≤ layerStep O κ := by
      by_contra h
      have := (layerStep_le_code_iff O κ σ).1 (by omega)
      omega
    have h6 : ∀ σ', O.code σ + 1 ≤ O.code σ' → O.code σ' < layerStep O κ →
        time σ' = time σ := by
      intro σ' h7 h8
      have h9 : time σ' < κ := by
        rw [← not_le, ← layerStep_le_code_iff O]; omega
      have h10 : ¬ time σ' < time σ := fun h => by have := O.code_lt_code h; omega
      omega
    rw [flipParity_steps O _ P (layerStep_le_card O κ) h5
      fun σ' g h7 h8 hg => absurd hg (h4 σ' g (h6 σ' h7 h8))]
    refine (add_eq_right (a := _)).2 (sum_eq_zero fun σ' _ => ite_eq_right_iff.2 fun h => ?_)
    rcases hσ' : S.slotInstrR τ σ' with g | P'
    · simp only [slotFlip, hσ']
    · rw [slotFlip_mpp O _ hσ', h3 σ' P' (h6 σ' h.1 h.2) hσ', mul_zero]
  have hround : ∀ r : Fin T, time σ = 5 * r.val + 4 →
      (∀ a, P.z (Sum.inr (Sum.inl a)) = 0) → (∀ b, P.x (Sum.inr (Sum.inr b)) = 0) →
      (∀ q, P.x (Sum.inl q) = 0) → (∀ q, P.z (Sum.inl q) = 0) →
      (S.circR O τ).flipParity (reuseMask O w) (O.code σ + 1) P = 0 := by
    intro r hr h1 h2 h3 h4
    have hslot : ∀ σ' : Slot V A B T, time σ' = time σ →
        (∃ a, S.slotInstrR τ σ' = .mpp (Pauli.X (Sum.inr (Sum.inl a)))) ∨
          ∃ b, S.slotInstrR τ σ' = .mpp (Pauli.Z (Sum.inr (Sum.inr b))) := by
      rintro (⟨r', ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q) h <;> rw [hr] at h <;> simp only [time] at h
      · omega
      · omega
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨b, rfl⟩
      · omega
    rw [hlayer (5 * (r.val + 1)) (by omega) (by omega)]
    · rw [flipParity_reuseMask_start O w hI hw r.isLt,
        hI.flipParity_lift_start O w hw r.isLt]
      simp only [h1, h2, mul_zero, sum_const_zero, zero_add]
      have h5 : ∀ r' : Fin T, r'.val ≠ T := fun r' => r'.isLt.ne
      rw [flipParity_congr _ _ _ (E' := 1)]
      · simp [flipParity]
      · funext j
        rcases j with q | ⟨r', a⟩ | ⟨r', b⟩ <;> simp [lift, liftV, h3, h5]
      · funext j
        rcases j with q | ⟨r', a⟩ | ⟨r', b⟩ <;> simp [lift, liftV, h4, h5]
    · intro σ' P' h5 h6
      rcases hslot σ' h5 with ⟨a, h7⟩ | ⟨b, h7⟩ <;> cases h7.symm.trans h6
      · rw [form_X, h1]
      · rw [form_Z, h2]
    · intro σ' g h5 h6
      rcases hslot σ' h5 with ⟨a, h7⟩ | ⟨b, h7⟩ <;> cases h7.symm.trans h6
  rcases σ with ⟨r, ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q
  · simp only [slotInstrR] at hP
    split at hP <;> cases hP
  · simp only [slotInstrR] at hP
    split at hP <;> cases hP
  · cases hP
    exact hround r rfl (by simp [GenPauli.X_def, GenPauli.ofX])
      (by simp [GenPauli.X_def, GenPauli.ofX]) (by simp [GenPauli.X_def, GenPauli.ofX])
      (by simp [GenPauli.X_def, GenPauli.ofX])
  · cases hP
    exact hround r rfl (by simp [GenPauli.Z_def, GenPauli.ofZ])
      (by simp [GenPauli.Z_def, GenPauli.ofZ]) (by simp [GenPauli.Z_def, GenPauli.ofZ])
      (by simp [GenPauli.Z_def, GenPauli.ofZ])
  · cases hP
    have hslot : ∀ σ' : Slot V A B T, time σ' = 5 * T → ∃ q', σ' = Sum.inr q' := by
      rintro (⟨r', ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q) h <;> simp only [time] at h
      · omega
      · omega
      · omega
      · omega
      · exact ⟨q, rfl⟩
    rw [hlayer (5 * T + 1) (Nat.lt_succ_self _) le_rfl, layerStep_last,
      flipParity_of_length_le _ _ (O.length_flat _).le]
    · intro σ' P' h1 h2
      obtain ⟨q', rfl⟩ := hslot σ' h1
      cases h2
      rw [form_toPauli]
      by_cases h : q' = q
      · subst h
        cases τ <;> simp [SinglePauliType.toPauli, GenPauli.X_def, GenPauli.Z_def, GenPauli.ofX,
          GenPauli.ofZ, Pauli.Y, CharTwo.add_self_eq_zero]
      · cases τ <;> simp [SinglePauliType.toPauli, GenPauli.X_def, GenPauli.Z_def, GenPauli.ofX,
          GenPauli.ofZ, Pauli.Y, h]
    · intro σ' g h1 h2
      obtain ⟨q', rfl⟩ := hslot σ' h1
      cases h2

end ParallelSched

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Threshold

/-!
# Circuit-level `Z`-memory from an arbitrary CSS input state

The `Z`-memory threshold of `FT/CircuitMemory/Threshold.lean` starts from a stabilizer state in
which every `Z`-check has a deterministic value, so the first outcome of every check is a
detector. Here a set `B` of `Z`-checks may be random on the input: their first outcomes are not
detectors (`detRowR`), and only the changes of their outcomes are. This is what happens when a
code is *grown* or two codes are *merged* by lattice surgery: the new checks across the seam
start with random outcomes, while their product, a logical operator of the old codes, is
deterministic.

The determinism of a `Z`-supported mask on the input now depends on the combination
`Σ_b zPart w b · hZ b + finPart w` of the checks it uses and of its final-readout part
(`deterministicCheck_of_zSupp'`); the locality and the cut certificates carry over, with
certificates that do not use the random checks.

## Main definitions

* `CSSExtraction.zPart`: the `Z`-check part of a measurement mask.
* `CSSExtraction.detRowR`, `CSSExtraction.detectorsR`, `CSSExtraction.memDemR`: the detectors and
  the detector error model with random-start checks `B`.

## Main results

* `CSSExtraction.deterministicCheck_of_zSupp'`: determinism of `Z`-supported masks.
* `CSSExtraction.detectorsR_isStateDeterministic`, `CSSExtraction.degree_memDemR_le`,
  `CSSExtraction.distGE_memDemR_hook`.
* `CSSExtraction.memoryR_decoded_tv_le_hook`: **the circuit-level threshold bound from an
  arbitrary CSS input state**.
-/

open Finset Matrix FlatCircuit ComposableFT

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

/-! ### The `Z`-check part of a mask -/

/-- The `Z`-check part of a measurement mask: the parity of the uses of each check, over all
rounds. -/
noncomputable def zPart (w : Fin (circ S T).numMeas → F2) (b : Fin S.nZ) : F2 :=
  ∑ r, w (mIdx (Sum.inl (r, b)))

theorem zPart_add (w w' : Fin (circ S T).numMeas → F2) : zPart (w + w') = zPart w + zPart w' :=
  funext fun b => by simp [zPart, Finset.sum_add_distrib]

theorem zPart_smul (c : F2) (w : Fin (circ S T).numMeas → F2) : zPart (c • w) = c • zPart w :=
  funext fun b => by simp [zPart, Finset.mul_sum]

theorem zPart_zero : zPart (0 : Fin (circ S T).numMeas → F2) = 0 :=
  funext fun b => by simp [zPart]

theorem zPart_sum {ι : Type*} (s : Finset ι) (w : ι → Fin (circ S T).numMeas → F2) :
    zPart (∑ i ∈ s, w i) = ∑ i ∈ s, zPart (w i) :=
  funext fun b => by
    simp only [zPart, Finset.sum_apply]
    exact Finset.sum_comm

theorem zPart_mZ (r : Fin (T + 1)) (b : Fin S.nZ) :
    zPart (mZ r b : Fin (circ S T).numMeas → F2) = Pi.single b 1 := by
  funext b'
  simp only [zPart, mZ, Pi.single_apply, mIdx_injective.eq_iff, Sum.inl.injEq, Prod.mk.injEq]
  by_cases h : b' = b <;> simp [h]

theorem zPart_mF (q : V) : zPart (mF q : Fin (circ S T).numMeas → F2) = 0 := by
  funext b'
  simp only [zPart, mF, Pi.single_apply, mIdx_injective.eq_iff, reduceCtorEq, ↓reduceIte,
    Finset.sum_const_zero, Pi.zero_apply]

theorem zPart_detRow (t : Fin (T + 2)) (b : Fin S.nZ) :
    zPart (detRow (t, b) : Fin (circ S T).numMeas → F2) =
      if t.val = 0 ∨ T < t.val then Pi.single b 1 else 0 := by
  simp only [detRow]
  split_ifs with h1 h2 h3 h3 h2
  · omega
  · rw [zPart_add, zPart_mZ, zPart_mZ, F2.vec_add_self]
  · rw [zPart_add, zPart_mZ, zPart_zero, add_zero]
  · omega
  · rw [zPart_add, zPart_sum, zPart_mZ]
    simp only [zPart_smul, zPart_mF, smul_zero, Finset.sum_const_zero, zero_add]
  · omega

theorem zPart_obsRow (zL : V → F2) : zPart (obsRow zL : Fin (circ S T).numMeas → F2) = 0 := by
  simp only [obsRow, zPart_sum, zPart_smul, zPart_mF, smul_zero, Finset.sum_const_zero]

/-! ### Determinism -/

/-- **A `Z`-supported mask is deterministic on the input state** if the combination of the checks
it uses and of its final-readout part lies in `A^⊥`, and its final-readout part commutes with
every `X`-check. -/
theorem deterministicCheck_of_zSupp' (A : LinearCode F2 V)
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) {w : Fin (circ S T).numMeas → F2} (hw : ZSupp w)
    (hcomb : (∑ b, zPart w b • S.hZ b) + finPart w ∈ A.dual)
    (hFX : ∀ a, S.hX a ⬝ᵥ finPart w = 0) :
    DeterministicCheck (circ S T) (stateCode A) w := by
  rw [DeterministicCheck, ← backPropSympAt_zero, backPropSympAt_eq_region hw, stateCode,
    CSSCode.mem_hat_toStabCode]
  refine ⟨by simp [GenPauli.toSymp_ofZ], ?_⟩
  simp only [GenPauli.toSymp_ofZ, Symp.z_mk]
  refine LinearCode.mem_dual.2 fun x hx => ?_
  obtain ⟨hxA, hxz⟩ := hx
  have hreg : x ⬝ᵥ region w (0 : Fin ((circ S T).length + 1)).val = ∑ ℓ : MLabel V S T,
      w (mIdx ℓ) * (x ⬝ᵥ (circ S T).zR 0 (code ℓ.slot) (Pi.single ℓ.qubit 1)) := by
    simp only [region, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero, dotProduct,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hreg, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hzm : ∀ (r : Fin (T + 1)) (b : Fin S.nZ),
      x ⬝ᵥ (circ S T).zR 0 (code (MLabel.slot (Sum.inl (r, b) : MLabel V S T)))
        (Pi.single (MLabel.qubit (Sum.inl (r, b) : MLabel V S T)) 1) =
        ∑ q, x (dq q) * S.hZ b q := by
    intro r b
    simp only [MLabel.slot, MLabel.qubit]
    rw [dotProduct_qb]
    have h1 : ∀ q, (circ S T).zR 0 (code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) :
        Slot V S T)) (Pi.single (zb r b) 1) (dq q) = S.hZ b q := by
      intro q
      rw [zR_single_zb_dq, Sched.hZ]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := code_zs_lt_code_zm (V := V) (T := T) r b k
      by_cases hq : S.sZ b k = some q
      · rw [ite_eq_left ⟨Nat.zero_le _, by omega, hq⟩, ite_eq_left hq]
      · rw [ite_eq_right (fun h => hq h.2.2), ite_eq_right hq]
    simp only [h1, zR_zero_zm_xa horth, hxz, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]
  have hfin : ∀ q₀ : V,
      x ⬝ᵥ (circ S T).zR 0 (code (MLabel.slot (Sum.inr q₀ : MLabel V S T)))
        (Pi.single (MLabel.qubit (Sum.inr q₀ : MLabel V S T)) 1) =
        x (dq q₀) + ∑ r, ∑ a, x (xa r a) * S.hX a q₀ := by
    intro q₀
    simp only [MLabel.slot, MLabel.qubit]
    rw [dotProduct_qb]
    simp only [zR_single_dq_dq, zR_zero_fin_xa, zR_circ_zb, hxz, zero_mul,
      Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp only [hzm, hfin, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have h2 : ∑ q, ∑ r, ∑ a, w (mIdx (Sum.inr q)) * (x (xa r a) * S.hX a q) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have := hFX a
    rw [dotProduct] at this
    calc ∑ q, w (mIdx (Sum.inr q)) * (x (xa r a) * S.hX a q) =
        x (xa r a) * ∑ q, S.hX a q * finPart w q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [finPart]
          ring
      _ = 0 := by rw [this, mul_zero]
  have h1 : ∑ r, ∑ b, ∑ q, w (mIdx (Sum.inl (r, b))) * (x (dq q) * S.hZ b q) +
      ∑ q, w (mIdx (Sum.inr q)) * x (dq q) = 0 := by
    refine Eq.trans ?_ (LinearCode.mem_dual.1 hcomb _ hxA)
    rw [dotProduct]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zPart, finPart,
      mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · conv_rhs => rw [Finset.sum_comm]
      conv_rhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun q _ => by ring
    · exact Finset.sum_congr rfl fun q _ => by ring
  rw [← add_assoc, h1, h2, add_zero]

/-! ### Detectors with random-start checks -/

/-- The detectors with random-start checks `B`: the first outcome of a check of `B` is not a
detector (its row is zero); all other detectors are those of the memory. -/
noncomputable def detRowR (B : Finset (Fin S.nZ)) (d : Fin (T + 2) × Fin S.nZ) :
    Fin (circ S T).numMeas → F2 :=
  if d.1.val = 0 ∧ d.2 ∈ B then 0 else detRow d

variable (S T) in
/-- The detectors and the logical observable with random-start checks `B`. -/
noncomputable def detectorsR (zL : V → F2) (B : Finset (Fin S.nZ)) :
    DetectorData (circ S T) (Fin (T + 2) × Fin S.nZ) Unit where
  det := Matrix.of fun d => detRowR B d
  obs := Matrix.of fun _ => obsRow zL

variable (S T) in
/-- The detector error model with random-start checks `B`. -/
noncomputable def memDemR (zL : V → F2) (B : Finset (Fin S.nZ)) :
    DistProblem (Fin (T + 2) × Fin S.nZ) Unit (Mech V S.nX S.nZ S.W T) :=
  dem (circ S T) (detectorsR S T zL B) (faultModel S T)

theorem zSupp_detRowR (B : Finset (Fin S.nZ)) (d : Fin (T + 2) × Fin S.nZ) :
    ZSupp (detRowR B d : Fin (circ S T).numMeas → F2) := by
  unfold detRowR
  split_ifs
  · exact zSupp_zero
  · exact zSupp_detRow d

/-- **The detectors and the observable are deterministic** on the input state `stateCode A` if
every `Z`-check outside `B` and the logical `zL` lie in `A^⊥`. -/
theorem detectorsR_isStateDeterministic (A : LinearCode F2 V) (zL : V → F2)
    (B : Finset (Fin S.nZ)) (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0)
    (hZA : ∀ b ∉ B, S.hZ b ∈ A.dual) (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) (hzLA : zL ∈ A.dual) :
    (detectorsR S T zL B).IsStateDeterministic (stateCode A) := by
  refine ⟨fun d => ?_, fun _ => ?_⟩
  · obtain ⟨t, b⟩ := d
    change DeterministicCheck (circ S T) (stateCode A) (detRowR B (t, b))
    unfold detRowR
    split_ifs with hB
    · refine deterministicCheck_of_zSupp' A horth zSupp_zero ?_ ?_
      · simp only [zPart_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
        exact A.dual.zero_mem
      · intro a
        exact dotProduct_zero _
    · refine deterministicCheck_of_zSupp' A horth (zSupp_detRow _) ?_ ?_
      · rw [zPart_detRow, finPart_detRow]
        by_cases h0 : t.val = 0
        · have hb : b ∉ B := fun h => hB ⟨h0, h⟩
          simp only [h0, true_or, ↓reduceIte, Nat.zero_le, Pi.single_apply, ite_smul, one_smul,
            zero_smul, Finset.sum_ite_eq', Finset.mem_univ, add_zero]
          exact hZA b hb
        · by_cases hT : T < t.val
          · simp only [h0, hT, or_true, ↓reduceIte, show ¬ t.val ≤ T by omega, Pi.single_apply,
              ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ]
            rw [F2.vec_add_self]
            exact A.dual.zero_mem
          · simp only [h0, hT, or_self, ↓reduceIte, show t.val ≤ T by omega, Pi.zero_apply,
              zero_smul, Finset.sum_const_zero, add_zero]
            exact A.dual.zero_mem
      · intro a
        rw [finPart_detRow]
        split_ifs
        · exact dotProduct_zero _
        · exact horth _ _
  · change DeterministicCheck (circ S T) (stateCode A) (obsRow zL)
    refine deterministicCheck_of_zSupp' A horth (zSupp_obsRow zL) ?_ ?_
    · rw [zPart_obsRow, finPart_obsRow]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
      exact hzLA
    · intro a; rw [finPart_obsRow]; exact hzL a

theorem isCommutingCheck_detR (zL : V → F2) (B : Finset (Fin S.nZ))
    (d : Fin (T + 2) × Fin S.nZ) :
    IsCommutingCheck (circ S T) ((detectorsR S T zL B).det.row d) :=
  isCommutingCheck_of_zSupp (zSupp_detRowR B d)

theorem isCommutingCheck_obsR (zL : V → F2) (B : Finset (Fin S.nZ)) (o : Unit) :
    IsCommutingCheck (circ S T) ((detectorsR S T zL B).obs.row o) :=
  isCommutingCheck_of_zSupp (zSupp_obsRow zL)

/-! ### Locality and degree -/

theorem memDemR_H_apply (zL : V → F2) (B : Finset (Fin S.nZ)) (c : Fin (T + 2) × Fin S.nZ)
    (μ : Mech V S.nX S.nZ S.W T) :
    (memDemR S T zL B).H c μ = detRowR B c ⬝ᵥ (faultModel S T).flipVec μ := rfl

theorem memDemR_H_eq (zL : V → F2) (B : Finset (Fin S.nZ)) (c : Fin (T + 2) × Fin S.nZ)
    (μ : Mech V S.nX S.nZ S.W T) :
    (memDemR S T zL B).H c μ = if c.1.val = 0 ∧ c.2 ∈ B then 0 else (memDem S T zL).H c μ := by
  rw [memDemR_H_apply, memDem_H_apply, detRowR]
  split_ifs
  · exact zero_dotProduct _
  · rfl

theorem H_supportR (zL : V → F2) (B : Finset (Fin S.nZ)) {d : Fin (T + 2) × Fin S.nZ}
    {μ : Mech V S.nX S.nZ S.W T} (h : (memDemR S T zL B).H d μ ≠ 0) : Rel d (mechLoc μ) := by
  rw [memDemR_H_eq] at h
  split_ifs at h
  · exact absurd rfl h
  · exact H_support zL h

/-- **The degree bound** with random-start checks: removing detectors does not increase it. -/
theorem degree_memDemR_le (zL : V → F2) (B : Finset (Fin S.nZ)) {cX cZ : ℕ}
    (hX : ∀ q, (univ.filter fun p : Fin S.nX × Fin S.W => S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (univ.filter fun p : Fin S.nZ × Fin S.W => S.sZ p.1 p.2 = some q).card ≤ cZ)
    (μ : Mech V S.nX S.nZ S.W T) :
    ((memDemR S T zL B).adjGraph.neighborFinset μ).card ≤ memDelta S.W cX cZ := by
  refine DistProblem.degree_le_of_footprint (memDemR S T zL B) mechLoc Rel
    (fun l => card_fiber_mechLoc_le l) (fun d => ?_) (fun l => ?_)
    (fun d μ h => H_supportR zL B h) μ
  · obtain ⟨t, b⟩ := d
    calc (univ.filter fun l => Rel (t, b) l).card
        ≤ ((univ.filter fun r => RoundOK t r) ×ˢ (univ.filter fun g => Nb b g)).card := by
          refine card_le_card fun l hl => ?_
          simp only [mem_filter, mem_univ, true_and] at hl
          exact mem_product.2 ⟨by simpa using hl.1, by simpa using hl.2⟩
      _ ≤ 2 * nbR S.W cX cZ := by
          rw [card_product]
          exact Nat.mul_le_mul (card_roundOK_le t) (card_nb_le hX hZ b)
  · obtain ⟨r, g⟩ := l
    calc (univ.filter fun d => Rel d (r, g)).card
        ≤ ((univ.filter fun t => RoundOK t r) ×ˢ (univ.filter fun b => Nb b g)).card := by
          refine card_le_card fun d hd => ?_
          simp only [mem_filter, mem_univ, true_and] at hd
          exact mem_product.2 ⟨by simpa using hd.1, by simpa using hd.2⟩
      _ ≤ 2 * nbC S.W cZ := by
          rw [card_product]
          exact Nat.mul_le_mul (card_roundOK_le' r) (card_nb_right_le hZ g)

/-! ### Distance -/

/-- Detectors plus observable is a readout parity, for coefficients vanishing on `B`. -/
theorem sum_lam_HR_add_L (zL : V → F2) (B : Finset (Fin S.nZ)) (lam : Fin S.nZ → F2)
    (hlam : ∀ b ∈ B, lam b = 0) (μ : Mech V S.nX S.nZ S.W T) :
    ∑ c : Fin (T + 2) × Fin S.nZ, lam c.2 * (memDemR S T zL B).H c μ +
        (memDemR S T zL B).L () μ =
      readoutFlip (zL + ∑ b, lam b • S.hZ b) μ := by
  rw [← sum_lam_H_add_L zL lam μ]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [memDemR_H_eq]
  split_ifs with h
  · rw [hlam _ h.2, zero_mul, zero_mul]
  · rfl

/-- **The circuit-level distance with random-start checks**: cut certificates whose coefficients
vanish on `B` carry over from the memory. -/
theorem distGE_memDemR_hook {d : ℕ} (zL : V → F2) (B : Finset (Fin S.nZ)) (z : Fin d → V → F2)
    (lam : Fin d → Fin S.nZ → F2) (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hlam : ∀ i, ∀ b ∈ B, lam i b = 0)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    (hXz : ∀ i a, S.hX a ⬝ᵥ z i = 0) : (memDemR S T zL B).DistGE d :=
  DistProblem.distGE_of_cuts _ (fun i c => lam i c.2) (fun i μ => readoutFlip (z i) μ)
    (fun i μ => by rw [hz]; exact sum_lam_HR_add_L zL B (lam i) (hlam i) μ)
    (readoutFlip_disj hdisj hhook hXz)

/-! ### The threshold bound -/

/-- **Circuit-level threshold for CSS `Z`-memory from an arbitrary CSS input state.** As
`memory_decoded_tv_le_hook`, except that the `Z`-checks of `B` need not be deterministic on the
input (`hZ b ∈ A^⊥` only for `b ∉ B`): their first outcomes are not detectors, and the cut
certificates do not use them. -/
theorem memoryR_decoded_tv_le_hook (A : LinearCode F2 V) (zL : V → F2) (B : Finset (Fin S.nZ))
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hZA : ∀ b ∉ B, S.hZ b ∈ A.dual)
    (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) (hzLA : zL ∈ A.dual) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.nX × Fin S.W =>
      S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.nZ × Fin S.W =>
      S.sZ p.1 p.2 = some q).card ≤ cZ)
    {d : ℕ} (hd1 : 1 ≤ d) (z : Fin d → V → F2) (lam : Fin d → Fin S.nZ → F2)
    (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b) (hlam : ∀ i, ∀ b ∈ B, lam i b = 0)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    {dec : Decoder (memDemR S T zL B)} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin S.nZ → F2) (o₀ : Unit → F2),
      ∀ {ψ : (Qb V S T → F2) → ℂ}, ψ ∈ (stateCode A).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech V S.nX S.nZ S.W T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circ S T) (detectorsR S T zL B) (faultModel S T) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w) (liftIdeal (PostSelect.dirac o₀)) ≤
            (Fintype.card (Mech V S.nX S.nZ S.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) :=
  qicCircuit_decoded_tv_le_of_isStateDeterministic (circ S T) measHermitian_circ
    (detectorsR S T zL B) (faultModel S T) (stateCode A)
    (detectorsR_isStateDeterministic A zL B horth hZA hzL hzLA)
    (isCommutingCheck_detR zL B) (isCommutingCheck_obsR zL B) hdec
    (degree_memDemR_le zL B hX hZ) (one_le_memDelta _ _ _)
    (distGE_memDemR_hook zL B z lam hz hlam hdisj hhook
      fun i a => by rw [hz]; exact hX_dotProduct_rep zL (lam i) horth hzL a) hd1

end CSSExtraction

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotMemory
import FTQCLean.FT.ConstantOverheadCircuit

/-!
# Single-shot decoding under circuit noise

`FTQCLean.FT.SingleShotMemory` bounds the logical error of a single-shot memory when the qubit
errors and syndrome errors of each round are local stochastic (the phenomenological model). This
file derives that model from the bounded-depth syndrome-extraction circuit of
`FTQCLean.FT.ConstantOverheadCircuit`.

## The circuit

Check `j` of `HX` has an ancilla that is the target of a CNOT from each data qubit `q` of the
check at the time step `τ j q < S`. In round `t` the circuit measures the outcomes
`measured HX τ x t`, where `x` are the flips of its locations (`ExtLoc`). The decoder keeps a
**Pauli frame** `frame`: the accumulated corrections, applied in software, or equivalently
applied to the data between rounds. In round `t` it reads the outcome corrected by the frame,
`measured + HX frame`, runs the stopped small-set-flip decoder `decS` on it, and adds the
correction it returns to the frame. After `T` rounds the data `dataBefore x T + frame T` is
decoded once more from its perfect syndrome (`circFinal`).

## Results

* `data_add_frame`, `circFinal_eq`: **the circuit is the phenomenological model.** After `t ≤ T`
  rounds the physical residual of the circuit is the residual `phys` of the single-shot rounds
  on the faults `faults x`. These are the data flips of each round and the outcome flips: the
  pattern `bitVec` of `ConstantOverheadCircuit` minus the readout bits.
* `spreadB`, `faults_restrictTo_subset`: a faulty location flips only the faults in its spread.
  `card_spreadB_le` bounds the spread by `c + 1`, and `card_touchB_le` bounds the locations that
  can flip one fault by `extK r S`.
* `isLocalStochastic_circuitFaults`: if the fault path is local stochastic with rate `p` and the
  faulty locations do anything (an adversary's kernel), the faults are local stochastic with rate
  `extRate r c S p = (extK r S · p) ^ (1 / (c + 1))`.
* `prob_circuit_logicalError_eq`: the probability of a logical error of the circuit is the
  probability of `LogicalError` under that law.

Sources:
* O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
  quantum expander codes*, `arXiv:1808.03821`, Section 2 (from circuit noise to local stochastic
  qubit and syndrome errors);
* D. Gottesman, *Fault-tolerant quantum computation with constant overhead*, `arXiv:1310.2984v3`,
  Section 4.
-/

open Finset Matrix Relation SingleShot SingleShotPerc ConstantOverheadCircuit

namespace SingleShotCirc

variable {κ Q : Type*} [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q] {S T : ℕ}

/-- A phenomenological fault as a bit of the spacetime pattern: the qubit error of round `t` is
the data flip of round `t`, the syndrome error is the outcome flip. -/
def emb : Fin T × (Q ⊕ κ) → Bit Q κ T
  | (t, .inl q) => .inl (q, t.castSucc)
  | (t, .inr j) => .inr (j, t)

omit [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q] in
theorem emb_injective : Function.Injective (emb : Fin T × (Q ⊕ κ) → Bit Q κ T) := by
  rintro ⟨t, q | j⟩ ⟨t', q' | j'⟩ h <;>
    simp only [emb, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.castSucc_inj,
      reduceCtorEq] at h
  · rw [h.1, h.2]
  · rw [h.1, h.2]

omit [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q] in
private theorem f2_ite_ne (a : F2) : (if a ≠ 0 then (1 : F2) else 0) = a := by
  revert a
  decide

variable (HX : Matrix κ Q F2) (τ : κ → Q → Fin S)

/-- The phenomenological faults of the location flips `x`: the data flips of each round and the
outcome flips. -/
def faults (x : ExtLoc Q κ S T → F2) : Finset (Fin T × (Q ⊕ κ)) :=
  univ.filter fun b => bitVec HX τ x (emb b) ≠ 0

omit [DecidableEq κ] [DecidableEq Q] in
theorem mem_faults {x : ExtLoc Q κ S T → F2} {b : Fin T × (Q ⊕ κ)} :
    b ∈ faults HX τ x ↔ bitVec HX τ x (emb b) ≠ 0 := by
  unfold faults
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

omit [Fintype κ] [DecidableEq κ] [DecidableEq Q] in
theorem bitVec_emb_inl (x : ExtLoc Q κ S T → F2) {t : ℕ} (ht : t < T) (q : Q) :
    bitVec HX τ x (emb (⟨t, ht⟩, .inl q)) = roundFlip x q ⟨t, ht⟩ := by
  simp only [emb, bitVec, Fin.val_castSucc, ht, ↓reduceDIte]

theorem errQ_slice_faults (x : ExtLoc Q κ S T → F2) {t : ℕ} (ht : t < T) :
    errQ (slice t (faults HX τ x)) = fun q => roundFlip x q ⟨t, ht⟩ := by
  funext q
  have hmem : q ∈ (slice t (faults HX τ x)).toLeft ↔ roundFlip x q ⟨t, ht⟩ ≠ 0 := by
    rw [mem_toLeft, mem_slice]
    constructor
    · rintro ⟨h, hb⟩
      rwa [mem_faults, bitVec_emb_inl] at hb
    · intro hb
      exact ⟨ht, by rwa [mem_faults, bitVec_emb_inl]⟩
  simp only [errQ]
  rw [← f2_ite_ne (roundFlip x q ⟨t, ht⟩)]
  exact if_congr hmem rfl rfl

theorem errC_slice_faults (x : ExtLoc Q κ S T → F2) {t : ℕ} (ht : t < T) :
    errC (slice t (faults HX τ x)) = fun j => bitVec HX τ x (.inr (j, ⟨t, ht⟩)) := by
  funext j
  have hmem : j ∈ (slice t (faults HX τ x)).toRight ↔
      bitVec HX τ x (.inr (j, ⟨t, ht⟩)) ≠ 0 := by
    rw [mem_toRight, mem_slice]
    constructor
    · rintro ⟨h, hb⟩
      exact (mem_faults HX τ).mp hb
    · intro hb
      exact ⟨ht, (mem_faults HX τ).mpr hb⟩
  simp only [errC]
  rw [← f2_ite_ne (bitVec HX τ x (.inr (j, ⟨t, ht⟩)))]
  exact if_congr hmem rfl rfl

/-- **The Pauli frame**: the corrections accumulated by the decoder. In round `t` it reads the
measured outcome corrected by the frame and adds the correction of the stopped decoder state. -/
def frame (decS : (κ → F2) → (κ → F2) × (Q → F2)) (x : ExtLoc Q κ S T → F2) : ℕ → Q → F2
  | 0 => 0
  | t + 1 => if h : t < T then
      frame decS x t + (decS (measured HX τ x ⟨t, h⟩ + HX *ᵥ frame decS x t)).2
    else frame decS x t

/-- **The circuit is the phenomenological model.** After `t ≤ T` rounds the physical residual of
the circuit, the data flips plus the frame, is the residual of the single-shot rounds on the
faults of the circuit. -/
theorem data_add_frame (decS : (κ → F2) → (κ → F2) × (Q → F2)) (x : ExtLoc Q κ S T → F2) :
    ∀ t ≤ T, dataBefore x t + frame HX τ decS x t = phys HX decS t (faults HX τ x) := by
  intro t
  induction t with
  | zero =>
    intro _
    funext q
    simp [dataBefore_zero, frame, phys]
  | succ t ih =>
    intro ht
    have h : t < T := ht
    specialize ih h.le
    have hQ := errQ_slice_faults HX τ x h
    have hC := errC_slice_faults HX τ x h
    have key1 : phys HX decS t (faults HX τ x) + errQ (slice t (faults HX τ x)) =
        dataBefore x (t + 1) + frame HX τ decS x t := by
      rw [← ih, hQ]
      funext q
      simp only [Pi.add_apply]
      rw [show t + 1 = (⟨t, h⟩ : Fin T).val + 1 from rfl, dataBefore_succ]
      ring
    have key2 : HX *ᵥ (dataBefore x (t + 1) + frame HX τ decS x t) +
        errC (slice t (faults HX τ x)) = measured HX τ x ⟨t, h⟩ + HX *ᵥ frame HX τ decS x t := by
      rw [hC]
      funext j
      simp only [Pi.add_apply, mulVec_add]
      rw [measured_eq HX τ x ⟨t, h⟩ j]
      ring
    change _ = phys HX decS t (faults HX τ x) + errQ (slice t (faults HX τ x)) +
      (decS (HX *ᵥ (phys HX decS t (faults HX τ x) + errQ (slice t (faults HX τ x))) +
        errC (slice t (faults HX τ x)))).2
    rw [key1, key2]
    simp only [frame, h, ↓reduceDIte]
    rw [add_assoc]

/-- The total physical error of the circuit: `T` noisy rounds, then a decoding of the data from
its perfect syndrome. -/
def circFinal (decS : (κ → F2) → (κ → F2) × (Q → F2)) (x : ExtLoc Q κ S T → F2) : Q → F2 :=
  dataBefore x T + frame HX τ decS x T +
    (decS (HX *ᵥ (dataBefore x T + frame HX τ decS x T))).2

theorem circFinal_eq (decS : (κ → F2) → (κ → F2) × (Q → F2)) (x : ExtLoc Q κ S T → F2) :
    circFinal HX τ decS x = physFinal HX decS (faults HX τ x) := by
  unfold circFinal physFinal
  rw [data_add_frame HX τ decS x T le_rfl]

/-! ### Spreading -/

/-- The faults a location can flip. -/
noncomputable def spreadB (l : ExtLoc Q κ S T) : Finset (Fin T × (Q ⊕ κ)) :=
  (spread HX τ l).preimage emb (emb_injective.injOn)

omit [Fintype Q] in
theorem mem_spreadB {l : ExtLoc Q κ S T} {b : Fin T × (Q ⊕ κ)} :
    b ∈ spreadB HX τ l ↔ emb b ∈ spread HX τ l :=
  mem_preimage

/-- On a fault path `ω`, the faults lie in the spreads of the locations of `ω`. -/
theorem faults_restrictTo_subset (ω : Finset (ExtLoc Q κ S T)) (x : ExtLoc Q κ S T → F2) :
    faults HX τ (restrictTo ω x) ⊆ eventFaultPath (spreadB HX τ) ω := by
  intro b hb
  have hb' : emb b ∈ F2.support (bitVec HX τ (restrictTo ω x)) :=
    F2.mem_support.mpr ((mem_faults HX τ).mp hb)
  obtain ⟨l, hl, hbl⟩ := mem_eventFaultPath.mp (support_bitVec_restrictTo_subset HX τ ω x hb')
  exact mem_eventFaultPath.mpr ⟨l, hl, (mem_spreadB HX τ).mpr hbl⟩

omit [Fintype Q] in
theorem card_spreadB_le {c : ℕ} (hcol : ∀ q, hammingNorm (HX.col q) ≤ c)
    (l : ExtLoc Q κ S T) : #(spreadB HX τ l) ≤ c + 1 := by
  refine le_trans ?_ (card_spread_le hcol τ l)
  exact card_le_card_of_injOn emb (fun b hb => (mem_spreadB HX τ).mp hb)
    emb_injective.injOn

theorem card_touchB_le {r : ℕ} (hrow : ∀ j, hammingNorm (HX.row j) ≤ r)
    (b : Fin T × (Q ⊕ κ)) :
    #(univ.filter fun l : ExtLoc Q κ S T => b ∈ spreadB HX τ l) ≤ extK r S := by
  refine le_trans (le_of_eq ?_) (card_touch_le hrow τ (emb b))
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and, mem_spreadB]

/-- **Circuit noise induces local stochastic qubit and syndrome errors.** If the fault path of the
extraction circuit is local stochastic with rate `p` and the faulty locations do anything (the
kernel `ad`), the faults are local stochastic with rate `extRate r c S p`. -/
theorem isLocalStochastic_circuitFaults {r c : ℕ} (hrow : ∀ j, hammingNorm (HX.row j) ≤ r)
    (hcol : ∀ q, hammingNorm (HX.col q) ≤ c) {w : Finset (ExtLoc Q κ S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {ad : Finset (ExtLoc Q κ S T) → (ExtLoc Q κ S T → F2) → ℝ} (had0 : ∀ ω x, 0 ≤ ad ω x)
    (had1 : ∀ ω, ∑ x, ad ω x = 1) (hp0 : 0 ≤ p) (hp1 : (extK r S : ℝ) * p ≤ 1) :
    IsLocalStochastic (inducedWeight w ad fun ω x => faults HX τ (restrictTo ω x))
      fun _ => extRate r c S p :=
  isLocalStochastic_inducedWeight hw had0 had1 (spreadB HX τ)
    (fun ω x => faults_restrictTo_subset HX τ ω x) (Nat.succ_pos c)
    (card_spreadB_le HX τ hcol) (mul_nonneg (Nat.cast_nonneg _) hp0)
    (fun b => by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_touchB_le HX τ hrow b) hp0)
    (extRate_nonneg r c S hp0) (extRate_le_one r c S hp0 hp1) (extRate_pow r c S hp0).ge

/-- A **logical error of the circuit**: its total physical error ends outside `Sb`. -/
def CircLogicalError (Sb : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (x : ExtLoc Q κ S T → F2) : Prop :=
  circFinal HX τ decS x ∉ Sb

noncomputable instance (Sb : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2)) :
    DecidablePred (CircLogicalError (S := S) (T := T) HX τ Sb decS) :=
  Classical.decPred _

/-- **The logical error of the circuit** is the logical error of the single-shot rounds under the
induced law of the faults. -/
theorem prob_circuit_logicalError_eq (Sb : Submodule F2 (Q → F2))
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (w : Finset (ExtLoc Q κ S T) → ℝ)
    (ad : Finset (ExtLoc Q κ S T) → (ExtLoc Q κ S T → F2) → ℝ) :
    ∑ ω, ∑ x, (if CircLogicalError HX τ Sb decS (restrictTo ω x) then w ω * ad ω x else 0) =
      ∑ Φ with LogicalError HX Sb decS Φ,
        inducedWeight w ad (fun ω x => faults HX τ (restrictTo ω x)) Φ := by
  rw [sum_inducedWeight_filter]
  refine sum_congr rfl fun ω _ => sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  unfold CircLogicalError LogicalError
  rw [circFinal_eq]

end SingleShotCirc

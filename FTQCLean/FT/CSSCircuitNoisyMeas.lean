/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotCircuitNoisyMeas

/-!
# Noisy read-out under composite circuit noise for a pair of CSS check matrices

Let `HX : Matrix KX Q F2` and `HZ : Matrix KZ Q F2` be the two check matrices of a CSS code,
`HZ HXᵀ = 0`. The checks `HX` detect bit flips up to the stabilizers spanned by the rows of `HZ`;
the checks `HZ` detect phase flips up to the stabilizers spanned by the rows of `HX`. Each sector
is decoded by the small-set-flip decoder, whose flips are supported on the rows of the other
check matrix.

This file states the threshold theorem for CNOT circuits on blocks of such a code with
transversal measurements with noisy read-out, under composite circuit noise in both sectors with
a joint adversary, for any pair of check matrices whose two sectors have the single-shot key,
the distance and the degree bounds. The hypergraph product `hgp H H` is an instance
(`SingleShotCSS.hgp_css_circuit_blocks_gates_noisy_meas_threshold`), its phase-flip sector
being its bit-flip sector relabelled; the relabelling lemmas here transport the key, the distance
and the stopped decoders along it.

## Main statements

* `SingleShotCSS.key_submatrix`, `SingleShotCSS.mem_stabR_of_dist`,
  `SingleShotCSS.stopped_decR`: the single-shot key, the distance and stopped decoder runs are
  invariant under relabelling the checks, the qubits and the generators.
* `SingleShotCSS.css_circuit_blocks_gates_noisy_meas_threshold`: the threshold theorem for both
  sectors of a pair of CSS check matrices.

Source: D. Gottesman, *Fault-tolerant quantum computation with constant overhead*,
arXiv:1310.2984, Theorem 1 item 4 (l.147), and O. Fawzi, A. Grospellier, A. Leverrier,
arXiv:1808.03821, Theorem 1.
-/

open Finset Matrix Relation SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF

namespace SingleShotCSS

/-! ### Relabelling the single-shot decoder -/

section Reindex

variable {κ Q ι κ' Q' ι' : Type*} [Fintype κ] [Fintype Q] [Fintype κ'] [Fintype Q']
  {HX : Matrix κ Q F2} {G : ι → Finset Q} {G' : ι' → Finset Q'} (eC : κ' ≃ κ) (eQ : Q' ≃ Q)
  (eI : ι' ≃ ι) (hG : ∀ i q, q ∈ G' i ↔ eQ q ∈ G (eI i))

omit [Fintype Q] [Fintype Q'] in
include hG in
/-- A flip is small for the relabelled generators exactly when the flip is small. -/
theorem small_comp_iff (F : Q → F2) :
    SmallSetFlip.Small G' (F ∘ eQ) ↔ SmallSetFlip.Small G F := by
  unfold SmallSetFlip.Small
  refine and_congr ?_ ⟨fun ⟨i, hi⟩ => ⟨eI i, fun q hq => ?_⟩,
    fun ⟨i, hi⟩ => ⟨eI.symm i, fun q hq => ?_⟩⟩
  · rw [Ne, Ne, not_iff_not]
    constructor
    · intro h
      funext q
      simpa using congrFun h (eQ.symm q)
    · rintro rfl
      rfl
  · simpa using (hG i (eQ.symm q)).1 (hi _ (by simpa using hq))
  · rw [hG, Equiv.apply_symm_apply]
    exact hi _ hq

include hG in
/-- A flip is admissible for the relabelled checks and generators exactly when the flip is
admissible. -/
theorem adm_comp_iff {K : ℕ} (s : κ → F2) (F : Q → F2) :
    Adm (HX.submatrix eC eQ) G' K (s ∘ eC) (F ∘ eQ) ↔ Adm HX G K s F := by
  unfold Adm
  rw [small_comp_iff eQ eI hG, submatrix_mulVec_comp, ← Pi.add_comp]
  simp only [hammingNorm_comp_equiv]

include hG in
/-- **The single-shot key is invariant under relabelling** the checks, the qubits and the
generators. -/
theorem key_submatrix {S : Submodule F2 (Q → F2)} {K W : ℕ} (h : Key HX G S K W) :
    Key (HX.submatrix eC eQ) G' (stabR eQ S) K W := by
  intro x' hred hW hx0
  obtain ⟨x, rfl⟩ : ∃ x, x' = x ∘ eQ := ⟨x' ∘ eQ.symm, by funext q; simp⟩
  rw [hammingNorm_comp_equiv] at hW
  rw [submatrix_mulVec_comp] at hx0
  have hred' : Red S x := fun z hz => by
    have hz' : z ∘ eQ ∈ stabR eQ S := by
      rw [mem_stabR]
      convert hz using 1
      funext q
      simp
    have := hred _ hz'
    rwa [← Pi.add_comp, hammingNorm_comp_equiv, hammingNorm_comp_equiv] at this
  obtain ⟨F, hF, hsub, hK, hdrop⟩ := h x hred' hW fun h0 => hx0 (by rw [h0]; rfl)
  refine ⟨F ∘ eQ, (small_comp_iff eQ eI hG F).2 hF, fun q hq => hsub _ hq, ?_, ?_⟩
  · simpa only [submatrix_mulVec_comp, hammingNorm_comp_equiv] using hK
  · simpa only [← Pi.add_comp, submatrix_mulVec_comp, hammingNorm_comp_equiv] using hdrop

include hG in
/-- **Stopped runs are invariant under relabelling**: the relabelled decoder `decR` of a decoder
of stopped runs gives stopped runs of the relabelled checks and generators. -/
theorem stopped_decR {K : ℕ} {decS : (κ → F2) → (κ → F2) × (Q → F2)}
    (h : ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS σ) ∧ Terminal HX G K (decS σ))
    (σ : κ' → F2) :
    ReflTransGen (Step (HX.submatrix eC eQ) G' K) (σ, 0) (decR eC eQ decS σ) ∧
      Terminal (HX.submatrix eC eQ) G' K (decR eC eQ decS σ) := by
  have hstep : ∀ x y, Step HX G K x y → Step (HX.submatrix eC eQ) G' K
      (x.1 ∘ eC, x.2 ∘ eQ) (y.1 ∘ eC, y.2 ∘ eQ) := by
    rintro _ _ ⟨s, C, F, hF⟩
    have := Step.flip (s ∘ eC) (C ∘ eQ) (F ∘ eQ) ((adm_comp_iff eC eQ eI hG s F).2 hF)
    rw [submatrix_mulVec_comp, ← Pi.add_comp, ← Pi.add_comp] at this
    exact this
  obtain ⟨hrun, hterm⟩ := h (σ ∘ eC.symm)
  have h0 : ((σ ∘ eC.symm) ∘ eC, (0 : Q → F2) ∘ eQ) = (σ, 0) := by
    ext k <;> simp
  refine ⟨?_, fun F' hF' => ?_⟩
  · rw [← h0]
    exact hrun.lift (fun x => (x.1 ∘ eC, x.2 ∘ eQ)) hstep
  · obtain ⟨F, rfl⟩ : ∃ F, F' = F ∘ eQ := ⟨F' ∘ eQ.symm, by funext q; simp⟩
    exact hterm F ((adm_comp_iff eC eQ eI hG (decS (σ ∘ eC.symm)).1 F).1 hF')

omit [Fintype κ] [Fintype κ'] in
/-- **The distance is invariant under relabelling**: if every vector of zero syndrome and weight
below `W` is a stabilizer, the same holds for the relabelled checks and stabilizers. -/
theorem mem_stabR_of_dist {S : Submodule F2 (Q → F2)} {W : ℕ}
    (h : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (x' : Q' → F2)
    (hx : HX.submatrix eC eQ *ᵥ x' = 0) (hW : hammingNorm x' < W) : x' ∈ stabR eQ S := by
  obtain ⟨x, rfl⟩ : ∃ x, x' = x ∘ eQ := ⟨x' ∘ eQ.symm, by funext q; simp⟩
  rw [submatrix_mulVec_comp] at hx
  rw [hammingNorm_comp_equiv] at hW
  have hx' : HX *ᵥ x = 0 := by
    funext k
    simpa using congrFun hx (eC.symm k)
  have hc : (x ∘ eQ) ∘ eQ.symm = x := by
    funext q
    simp
  rw [mem_stabR, hc]
  exact h x hx' hW

end Reindex

/-! ### Both sectors of a pair of CSS check matrices -/

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Transversal CNOT circuits with transversal measurements with noisy read-out on blocks of a
CSS code under local stochastic composite circuit noise, both Pauli sectors decoded single-shot.**
Let `HX : Matrix KX Q F2` and `HZ : Matrix KZ Q F2` be check matrices with `HZ HXᵀ = 0`, every
qubit in at most `r ≥ 1` checks of each, every check on at most `2 r` qubits. Bit flips are
detected by `HX` up to the span of the rows of `HZ`, and decoded by small-set-flip runs whose
flips are supported on rows of `HZ`; phase flips symmetrically. Let both sectors satisfy
`SingleShot.Key` with `K = 5` below the width `W`, and let every vector of zero syndrome and
weight below `W` be a stabilizer, in both sectors.

Take:
* blocks `β`, and block-linear gates whose matrices `Ms s` have at most `a ≥ 1` nonzero entries
  per row and `d ≥ 1` per column (`X` errors propagate by `Ms s`, `Z` errors by `(Ms s)ᵀ`);
* transversal measurements of block `m.2` after `m.1` rounds for `m ∈ Meas`;
* extraction schedules `τX`, `τZ` of depth `S`, and stopped decoder states `decX`, `decZ` of the
  blocks and `decX₁`, `decZ₁` of one block, one pair per sector;
* a physical circuit with locations `Λ`, a fault at `λ` acting on the elementary locations
  `effX λ` and `effZ λ`, each of at most `s ≥ 1` elements, every elementary location in at most
  `K' ≥ 1` of them, together with the read-out locations.

If the faulty locations are local stochastic with rate
`p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))` and do anything (a joint kernel
`ad` over both sectors), then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a wrong measured
outcome or a final logical error in either sector has probability at most
`(T + 1) · 2 |V_B^X| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V^X| / (e Δ_G) · (1/2)^t` plus the same
with the checks of `HZ`, where `V_B` and `V` are the qubits and checks of all blocks and of one
block.

This is the shape of Gottesman, arXiv:1310.2984, Theorem 1 item 4 (l.147): local stochastic
noise, noisy syndrome bits, a small probability of logical error.
**Scope restriction:** the decoder property assumed here is single-shot decoding, one decoding
after every round of syndrome measurement, not the source's `T(n)` rounds of measurement followed
by one decoding, and the codes are CSS codes; see `docs/paper-gaps/gottesman_unencoding.tex`.
The decoding argument is that of Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1. -/
theorem css_circuit_blocks_gates_noisy_meas_threshold {Q KX KZ : Type*} [Fintype Q]
    [Fintype KX] [Fintype KZ] [DecidableEq Q] [DecidableEq KX] [DecidableEq KZ]
    {HX : Matrix KX Q F2} {HZ : Matrix KZ Q F2} (hcomm : HZ * HXᵀ = 0) {r W : ℕ} (hr : 1 ≤ r)
    (hcolX : ∀ q, #(univ.filter fun k => HX k q ≠ 0) ≤ r)
    (hrowX : ∀ k, #(univ.filter fun q => HX k q ≠ 0) ≤ 2 * r)
    (hcolZ : ∀ q, #(univ.filter fun k => HZ k q ≠ 0) ≤ r)
    (hrowZ : ∀ k, #(univ.filter fun q => HZ k q ≠ 0) ≤ 2 * r)
    (hdistX : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ LinearCode.ofGenerator HZ)
    (hdistZ : ∀ x, HZ *ᵥ x = 0 → hammingNorm x < W → x ∈ LinearCode.ofGenerator HX)
    (hkeyX : Key HX (fun g => univ.filter (HZ g · ≠ 0)) (LinearCode.ofGenerator HZ) 5 W)
    (hkeyZ : Key HZ (fun g => univ.filter (HX g · ≠ 0)) (LinearCode.ofGenerator HX) 5 W)
    {S t T s K' : ℕ} (ht1 : 1 ≤ t) (ht : (11 + 10 * r) * t ≤ W) (hs1 : 1 ≤ s) (hK1 : 1 ≤ K')
    (β : Type*) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a)
    (hd1 : 1 ≤ d) (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) (Meas : Finset (Fin (T + 1) × β))
    (τX : β × KX → β × Q → Fin S) (τZ : β × KZ → β × Q → Fin S)
    (decX : (β × KX → F2) → (β × KX → F2) × (β × Q → F2))
    (hdecX : ∀ σ,
      ReflTransGen (Step (bdiag HX) (bgen fun g => univ.filter (HZ g · ≠ 0)) 5) (σ, 0) (decX σ) ∧
        Terminal (bdiag HX) (bgen fun g => univ.filter (HZ g · ≠ 0)) 5 (decX σ))
    (decX₁ : (KX → F2) → (KX → F2) × (Q → F2))
    (hdecX₁ : ∀ σ,
      ReflTransGen (Step HX (fun g => univ.filter (HZ g · ≠ 0)) 5) (σ, 0) (decX₁ σ) ∧
        Terminal HX (fun g => univ.filter (HZ g · ≠ 0)) 5 (decX₁ σ))
    (decZ : (β × KZ → F2) → (β × KZ → F2) × (β × Q → F2))
    (hdecZ : ∀ σ,
      ReflTransGen (Step (bdiag HZ) (bgen fun g => univ.filter (HX g · ≠ 0)) 5) (σ, 0) (decZ σ) ∧
        Terminal (bdiag HZ) (bgen fun g => univ.filter (HX g · ≠ 0)) 5 (decZ σ))
    (decZ₁ : (KZ → F2) → (KZ → F2) × (Q → F2))
    (hdecZ₁ : ∀ σ,
      ReflTransGen (Step HZ (fun g => univ.filter (HX g · ≠ 0)) 5) (σ, 0) (decZ₁ σ) ∧
        Terminal HZ (fun g => univ.filter (HX g · ≠ 0)) 5 (decZ₁ σ))
    (Λ : Type*) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (β × Q) (β × KX) S T))
    (effZ : Λ → Finset (ExtLoc (β × Q) (β × KZ) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (w : Finset (Λ ⊕ RLoc β Q T) → ℝ) {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hpX : p ≤ pcompGate r a d S s K') (hpZ : p ≤ pcompGate r d a S s K')
    (ad : Finset (Λ ⊕ RLoc β Q T) →
      ((ExtLoc (β × Q) (β × KX) S T → F2) × (RLoc β Q T → F2)) ×
      ((ExtLoc (β × Q) (β × KZ) S T → F2) × (RLoc β Q T → F2)) → ℝ)
    (had0 : ∀ ω x, 0 ≤ ad ω x) (had1 : ∀ ω, ∑ x, ad ω x = 1) :
    ∑ ω, ∑ x, (if (CircLogicalErrorG (bdiag HX) τX (fun s => blin (Ms s))
            (bstab (LinearCode.ofGenerator HZ)) decX (restrictTo (ω.toLeft.biUnion effX) x.1.1) ∨
          ∃ m ∈ Meas, CircNoisyMeasError HX τX (fun s => blin (Ms s)) (LinearCode.ofGenerator HZ)
            decX decX₁ m (restrictTo (ω.toLeft.biUnion effX) x.1.1) (readFlip ω x.1.2)) ∨
        (CircLogicalErrorG (bdiag HZ) τZ (fun s => blin (Ms s)ᵀ)
            (bstab (LinearCode.ofGenerator HX)) decZ (restrictTo (ω.toLeft.biUnion effZ) x.2.1) ∨
          ∃ m ∈ Meas, CircNoisyMeasError HZ τZ (fun s => blin (Ms s)ᵀ)
            (LinearCode.ofGenerator HX) decZ decZ₁ m (restrictTo (ω.toLeft.biUnion effZ) x.2.1)
            (readFlip ω x.2.2))
        then w ω * ad ω x else 0) ≤
      (((T : ℝ) + 1) * (2 * (Fintype.card ((β × Q) ⊕ (β × KX)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
        #Meas * (2 * (Fintype.card (Q ⊕ KX) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) +
      (((T : ℝ) + 1) * (2 * (Fintype.card ((β × Q) ⊕ (β × KZ)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
        #Meas * (2 * (Fintype.card (Q ⊕ KZ) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  classical
  obtain ⟨hrateX, hKpX⟩ := compRate_le_pthGate (d := d) hr ha1 hs1 hK1 hp0 hpX
  obtain ⟨hrateZ, _⟩ := compRate_le_pthGate (d := a) hr hd1 hs1 hK1 hp0 hpZ
  -- The degree bounds in the form of the sector theorem.
  have hrowX' : ∀ k, #(univ.filter (HX k · ≠ 0)) ≤ r + r := fun k => (hrowX k).trans_eq (two_mul r)
  have hrowZ' : ∀ k, #(univ.filter (HZ k · ≠ 0)) ≤ r + r := fun k => (hrowZ k).trans_eq (two_mul r)
  have hgenX : ∀ q, #(univ.filter (q ∈ (fun g => univ.filter (HZ g · ≠ 0)) ·)) ≤ r := fun q => by
    simpa only [mem_filter, mem_univ, true_and] using hcolZ q
  have hgenZ : ∀ q, #(univ.filter (q ∈ (fun g => univ.filter (HX g · ≠ 0)) ·)) ≤ r := fun q => by
    simpa only [mem_filter, mem_univ, true_and] using hcolX q
  -- The stabilizers of each sector have zero syndrome.
  have hS0X : ∀ z ∈ LinearCode.ofGenerator HZ, HX *ᵥ z = 0 := fun z hz =>
    LinearCode.mem_ofCheck.1 (LinearCode.ofGenerator_le_ofCheck_iff.2
      (by simpa using congrArg transpose hcomm) hz)
  have hS0Z : ∀ z ∈ LinearCode.ofGenerator HX, HZ *ᵥ z = 0 := fun z hz =>
    LinearCode.mem_ofCheck.1 (LinearCode.ofGenerator_le_ofCheck_iff.2 hcomm hz)
  -- The marginal kernels of the two sectors.
  set adX : Finset (Λ ⊕ RLoc β Q T) →
      (ExtLoc (β × Q) (β × KX) S T → F2) × (RLoc β Q T → F2) → ℝ :=
    fun ω x => ∑ y, ad ω (x, y)
  set adZ : Finset (Λ ⊕ RLoc β Q T) →
      (ExtLoc (β × Q) (β × KZ) S T → F2) × (RLoc β Q T → F2) → ℝ :=
    fun ω y => ∑ x, ad ω (x, y)
  have hX0 : ∀ ω x, 0 ≤ adX ω x := fun ω x => sum_nonneg fun y _ => had0 ω (x, y)
  have hZ0 : ∀ ω y, 0 ≤ adZ ω y := fun ω y => sum_nonneg fun x _ => had0 ω (x, y)
  have hX1 : ∀ ω, ∑ x, adX ω x = 1 := fun ω => by
    rw [← had1 ω]
    exact (Fintype.sum_prod_type (ad ω)).symm
  have hZ1 : ∀ ω, ∑ y, adZ ω y = 1 := fun ω => by
    rw [← had1 ω]
    exact (Fintype.sum_prod_type_right (ad ω)).symm
  set PX : (ExtLoc (β × Q) (β × KX) S T → F2) × (RLoc β Q T → F2) →
      Finset (Λ ⊕ RLoc β Q T) → Prop := fun y ω =>
    CircLogicalErrorG (bdiag HX) τX (fun s => blin (Ms s)) (bstab (LinearCode.ofGenerator HZ))
        decX (restrictTo (ω.toLeft.biUnion effX) y.1) ∨
      ∃ m ∈ Meas, CircNoisyMeasError HX τX (fun s => blin (Ms s)) (LinearCode.ofGenerator HZ)
        decX decX₁ m (restrictTo (ω.toLeft.biUnion effX) y.1) (readFlip ω y.2) with hPX
  set PZ : (ExtLoc (β × Q) (β × KZ) S T → F2) × (RLoc β Q T → F2) →
      Finset (Λ ⊕ RLoc β Q T) → Prop := fun y ω =>
    CircLogicalErrorG (bdiag HZ) τZ (fun s => blin (Ms s)ᵀ) (bstab (LinearCode.ofGenerator HX))
        decZ (restrictTo (ω.toLeft.biUnion effZ) y.1) ∨
      ∃ m ∈ Meas, CircNoisyMeasError HZ τZ (fun s => blin (Ms s)ᵀ) (LinearCode.ofGenerator HX)
        decZ decZ₁ m (restrictTo (ω.toLeft.biUnion effZ) y.1) (readFlip ω y.2) with hPZ
  -- The union bound.
  have hsplit : ∀ ω, ∑ x, (if PX x.1 ω ∨ PZ x.2 ω then w ω * ad ω x else 0) ≤
      ∑ x, (if PX x ω then w ω * adX ω x else 0) +
      ∑ y, (if PZ y ω then w ω * adZ ω y else 0) := by
    intro ω
    rw [← sum_ite_fst w ad (fun x => PX x ω) ω, ← sum_ite_snd w ad (fun y => PZ y ω) ω,
      ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    exact ite_or_le _ _ (mul_nonneg (hw.nonneg ω) (had0 ω x))
  refine (sum_le_sum fun ω _ => hsplit ω).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · simp only [hPX]
    rw [prob_noisy_meas_eq HX τX (fun s => blin (Ms s)) effX (fun s => blin_add (Ms s))
      (LinearCode.ofGenerator HZ) decX decX₁ Meas w adX]
    exact blocks_gates_noisy_meas_threshold hr hS0X hdistX hkeyX hcolX hrowX' hgenX hrowZ' ht1 ht
      β Ms ha1 hd1 ha hd Meas decX hdecX decX₁ hdecX₁
      (isLocalStochastic_noisyFaults HX τX effX (fun j => card_row_bdiag_le hrowX' j)
        (fun q => card_nbr_bdiag_le hcolX q) hs1 hK1 hsX hKX hw hX0 hX1 hp0 hKpX)
      fun _ => hrateX
  · simp only [hPZ]
    rw [prob_noisy_meas_eq HZ τZ (fun s => blin (Ms s)ᵀ) effZ (fun s => blin_add (Ms s)ᵀ)
      (LinearCode.ofGenerator HX) decZ decZ₁ Meas w adZ]
    exact blocks_gates_noisy_meas_threshold hr hS0Z hdistZ hkeyZ hcolZ hrowZ' hgenZ hrowX' ht1 ht
      β (fun s => (Ms s)ᵀ) hd1 ha1 (fun s i => hd s i) (fun s j => ha s j) Meas decZ hdecZ decZ₁
      hdecZ₁
      (isLocalStochastic_noisyFaults HZ τZ effZ (fun j => card_row_bdiag_le hrowZ' j)
        (fun q => card_nbr_bdiag_le hcolZ q) hs1 hK1 hsZ hKZ hw hZ0 hZ1 hp0 hKpX)
      fun _ => hrateZ

end SingleShotCSS

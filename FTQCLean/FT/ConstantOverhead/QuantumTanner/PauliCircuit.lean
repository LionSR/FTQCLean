/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.QuantumTanner.SingleShotCircuit
import FTQCLean.FT.ConstantOverhead.Protocol.CSS
import FTQCLean.Stabilizer.Expander.QuantumTanner.SingleShot.MeasuredSyndromeZ

/-!
# A circuit-level Pauli single-shot memory from quantum Tanner codes, with hooks

`T` rounds of the full CSS syndrome-extraction circuit of a quantum Tanner code run under circuit
noise: the `X`-checks and the `Z`-checks are measured on a common clock of `S` steps, followed by a
transversal readout. This is the CSS model of `FTQCLean.FT.ConstantOverhead.Protocol.CSS`. A fault
is an arbitrary two-qubit Pauli error at a location: a data qubit, an ancilla of either type of
check, a two-qubit gate, or the readout. Its bit-flip part is seen by the `Z`-checks through the bit
sector `bitSecVec`. Its phase-flip part is seen by the `X`-checks through the phase sector
`phaseVec`. Each sector includes the **hook errors**: errors on the ancillas of the checks of
the other type that the later gates copy onto the data.

Each sector is a bit-flip model of `ConstantOverheadCircuit` for its own checks. So the
circuit-level memory of `FTQCLean.FT.ConstantOverhead.QuantumTanner.SingleShotCircuit` applies to
the bit flips, and its phase-flip version (`QuantumTanner.singleShot_memory_Z_circuit_of_blocks`) to
the phase flips. Each decoder runs on the measured outcomes of its checks plus the syndrome of its
Pauli frame.

Under local stochastic circuit noise of rate `p`, the spacetime pattern of each sector is local
stochastic at the rate `spRate (secK r c S) (secM r c) p`, with check weight `r = Δ²` and column
weight `c = 2 Δ²` (`ConstantOverheadCSS`). So the probability that some round of either sector
has more than `k` flipped bits is at most `2 (T + 1) · 2^{-(k+1)}` once
`2 e (3 |G| Δ²) spRate ≤ k + 1` (`ConstantOverheadCSS.prob_bad_blocks_of_spread_le`).

## Main results

* `ConstantOverheadCSS.prob_bad_blocks_of_spread_le`: the probability that some round of a spread
  pattern has more than `k` bits.
* `QuantumTanner.singleShot_memory_Z_circuit_of_blocks`: the deterministic phase-flip memory.
* `QuantumTanner.singleShot_pauli_memory_circuit_stochastic`: both sectors under circuit noise.

## Restrictions

* The schedules `τX, τZ` are arbitrary; that the noiseless circuit measures the checks is not
  formalized, as in `ConstantOverheadCSS`.
* A `Y` fault counts in both sectors; the two sectors are bounded separately (union bound).
-/

open Finset Matrix ConstantOverheadCircuit

namespace ConstantOverheadCSS

section Blocks

variable {Loc X Q C : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype X] [Fintype Q] [Fintype C]
  [DecidableEq Q] [DecidableEq C] {S T : ℕ}

/-- **The rounds of a spread pattern.** Let `vec ω x` be the flips of the extraction circuit of
the checks `H` produced by the fault path `ω` of an arbitrary circuit with locations `Loc` when
the faulty locations do `x`, and let the flipped spacetime bits lie in the spreads `sp l` of the
faulty locations, each of at most `m` bits, at most `K` locations spreading onto any one bit.
Under local stochastic noise of rate `p` with adversarial faulty locations, some round of the
spacetime pattern has more than `k` flipped bits with probability at most `(T + 1) · 2^{-(k+1)}`,
provided `2 e M spRate K m p ≤ k + 1` with `M ≥ |Q| + |C|`. -/
theorem prob_bad_blocks_of_spread_le (H : Matrix C Q F2) (τ : C → Q → Fin S)
    {w : Finset Loc → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p) {κ : Finset Loc → X → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1)
    (vec : Finset Loc → X → ExtLoc Q C S T → F2) (sp : Loc → Finset (Bit Q C T))
    (hsp : ∀ ω x, F2.support (bitVec H τ (vec ω x)) ⊆ ω.biUnion sp) {m K : ℕ}
    (hm0 : 0 < m) (hm : ∀ l, #(sp l) ≤ m) (hK : ∀ b, #(univ.filter fun l => b ∈ sp l) ≤ K)
    (hp0 : 0 ≤ p) (hp1 : (K : ℝ) * p ≤ 1) (k : ℕ) {M : ℕ}
    (hM : Fintype.card Q + Fintype.card C ≤ M)
    (hpth : 2 * Real.exp 1 * (M : ℝ) * spRate K m p ≤ k + 1) :
    ∑ ω, ∑ x, (if ∃ t : Fin (T + 1),
        k < #((F2.support (bitVec H τ (vec ω x))).filter (blockOf · = t))
        then w ω * κ ω x else 0) ≤ (T + 1) * (1 / 2) ^ (k + 1) := by
  have hLS : IsLocalStochastic (inducedWeight w κ fun ω x => F2.support (bitVec H τ (vec ω x)))
      fun _ => spRate K m p :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 sp hsp hm0 hm
      (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK b) hp0)
      (spRate_nonneg K m hp0) (spRate_le_one K m hp0 hp1) (spRate_pow K hm0 hp0).ge
  calc _ = ∑ Φ with (∃ t : Fin (T + 1), k < #(Φ.filter (blockOf · = t))),
        inducedWeight w κ (fun ω x => F2.support (bitVec H τ (vec ω x))) Φ :=
        (sum_inducedWeight_filter w κ _ _).symm
    _ ≤ (T + 1) * (M.choose (k + 1) * spRate K m p ^ (k + 1)) :=
        sum_bad_blocks_le hLS (spRate_nonneg K m hp0) k hM
    _ ≤ (T + 1) * (1 / 2) ^ (k + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact choose_mul_pow_le_half_pow _ _ (Nat.succ_pos k) (spRate_nonneg K m hp0)
          (by push_cast; exact hpth)

end Blocks

end ConstantOverheadCSS

namespace QuantumTanner

open ConstantOverheadCSS LinearCode

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ}

/-- With no flipped bits the phase-flip decoder's reading is the noiseless local syndrome. -/
theorem measSynX_hX (e : Sq A B → F2) :
    measSynX CA CB (hX CA CB *ᵥ e) = locSynU CA.dual CB.dual (false, false) e := by
  have h := measSynX_hX_add (CA := CA) (CB := CB) e 0
  rw [add_zero] at h
  rw [h]
  funext v
  simp [noisySynU, locSynU, liftNoiseX, lift]

/-- **A circuit-level phase-flip single-shot memory.** As
`singleShot_memory_circuit_of_blocks`, for the extraction circuit of the `X`-checks with schedule
`τ` and virtual phase flips `x` (for instance the phase sector `phaseVec` of a CSS round, hooks
included). The decoder of the phase flips reads, in round `t`, the measured outcomes of the
`X`-checks plus the syndrome of the frame `F t`. If every round of the spacetime pattern has at
most `k` flipped bits, the readout corrected by the frame and the final decoder output lies in
`C_Z`: no logical error. -/
theorem singleShot_memory_Z_circuit_of_blocks {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ)
    (hpe : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dZ : ℝ} (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ →
      z ∈ (code CA CB).C_Z)
    {S T : ℕ} (τ : XRow CA CB → Sq A B → Fin S) (x : ExtLoc (Sq A B) (XRow CA CB) S T → F2)
    (k : ℕ) {b : ℝ}
    (hblk : ∀ t : Fin (T + 1), #((F2.support (bitVec (hX CA CB) τ x)).filter (blockOf · = t)) ≤ k)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * (Δ ^ 2 * k) ≤ b)
    (hn1 : 8 * ((4 * b + 2 * (Δ ^ 2 * k)) / (ρ * Δ) + (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ * Δ))
      ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * (Δ ^ 2 * k)) / (ρ * Δ) + (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ * Δ))
      ≤ ε * δ * Fintype.card G)
    (hXd : 2 * b + Δ ^ 2 * k + 2 * (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * (Δ ^ 2 * k) < dZ)
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (hb2 : 64 * b ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < dZ)
    (F : ℕ → Sq A B → F2) (Lf : ℕ → Lines CA.dual CB.dual) (hF0 : F 0 = 0)
    (hreach : ∀ t (ht : t < T), Relation.ReflTransGen (Step CA.dual CB.dual
      (mismatchU CA.dual CB.dual (false, false)
      (measSynX CA CB ((fun j => measured (hX CA CB) τ x ⟨t, ht⟩ j) + hX CA CB *ᵥ F t))) ε ρ)
      (Lines.zero CA.dual CB.dual) (Lf t))
    (hfinal : ∀ t (ht : t < T), ∀ L', ¬ Step CA.dual CB.dual
      (mismatchU CA.dual CB.dual (false, false)
      (measSynX CA CB ((fun j => measured (hX CA CB) τ x ⟨t, ht⟩ j) + hX CA CB *ᵥ F t))) ε ρ
      (Lf t) L')
    (hF : ∀ t (ht : t < T), F (t + 1) = F t + outputU CA.dual CB.dual (false, false)
      (measSynX CA CB ((fun j => measured (hX CA CB) τ x ⟨t, ht⟩ j) + hX CA CB *ᵥ F t)) (Lf t))
    (LF : Lines CA.dual CB.dual)
    (hreachF : Relation.ReflTransGen (Step CA.dual CB.dual
      (mismatchU CA.dual CB.dual (false, false) (measSynX CA CB (hX CA CB *ᵥ (readout x + F T))))
      ε ρ) (Lines.zero CA.dual CB.dual) LF)
    (hfinalF : ∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
      (measSynX CA CB (hX CA CB *ᵥ (readout x + F T)))) ε ρ LF L') :
    readout x + F T + outputU CA.dual CB.dual (false, false)
      (measSynX CA CB (hX CA CB *ᵥ (readout x + F T))) LF ∈ (code CA CB).C_Z := by
  classical
  have hΔ1 : (1 : ℝ) ≤ Δ ^ 2 := by
    have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    nlinarith
  -- the effective errors, measurement flips and fresh errors
  set y : ℕ → Sq A B → F2 := fun t => accN x t + F t with hy
  set ζ : ℕ → XRow CA CB → F2 := fun t => if ht : t < T then
    (fun j => bitVec (hX CA CB) τ x (.inr (j, ⟨t, ht⟩))) else 0 with hζ
  set f : ℕ → Sq A B → F2 := fun t => if ht : t < T then
    (fun q => bitVec (hX CA CB) τ x (.inl (q, ⟨t + 1, by omega⟩))) else 0 with hf
  have hin : ∀ t (ht : t < T), (fun j => measured (hX CA CB) τ x ⟨t, ht⟩ j) + hX CA CB *ᵥ F t =
      hX CA CB *ᵥ y t + ζ t := by
    intro t ht
    rw [measured_eq_accN (hX CA CB) τ x t ht]
    simp only [hy, hζ, ht, ↓reduceDIte, mulVec_add]
    abel
  have hyT : readout x + F T = y T := by
    simp only [hy, accN, lt_irrefl, ↓reduceIte]
  have hfinal' := hfinalF
  have hreach' := hreachF
  rw [hyT, measSynX_hX] at hreach' hfinal'
  rw [hyT, measSynX_hX]
  refine singleShot_memory_Z_measured_of_faults hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA
    hlamB hlA hlB hspA hspB hαL hαδ hbig hdist T y ζ f Lf (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => ?_) ?_ (fun t ht => ?_) hbk hn1 hn2 hXd hb1 hb2 hbX LF hreach' hfinal'
  · rw [← hin t ht]; exact hreach t ht
  · rw [← hin t ht]; exact hfinal t ht
  · rw [← hin t ht]
    simp only [hy, hf, ht, ↓reduceDIte]
    rw [accN_succ (hX CA CB) τ x t ht, hF t ht]
    abel
  · -- the initial error is data layer `0`
    have hy0 : y 0 = fun q => bitVec (hX CA CB) τ x (.inl (q, 0)) := by
      simp only [hy, hF0, add_zero]
      exact accN_zero (hX CA CB) τ x
    have h := hammingNorm_le_card ((F2.support (bitVec (hX CA CB) τ x)).filter
      (blockOf · = 0)) (fun q : Sq A B => (.inl (q, 0) : Bit (Sq A B) (XRow CA CB) T))
      (fun a b h => by simpa using h) (fun q => bitVec (hX CA CB) τ x (.inl (q, 0)))
      (fun q hq => Finset.mem_filter.2 ⟨F2.mem_support.2 hq, rfl⟩)
    rw [hy0]
    have h2 : (hammingNorm fun q => bitVec (hX CA CB) τ x (.inl (q, 0))) ≤ k := h.trans (hblk 0)
    have hk : (k : ℝ) ≤ Δ ^ 2 * k := le_mul_of_one_le_left (Nat.cast_nonneg _) hΔ1
    have hb0 : (0 : ℝ) ≤ Δ ^ 2 * k := by positivity
    have hK1 : (1 : ℝ) ≤ 1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ)) := by
      have : 0 ≤ (Δ : ℝ) * (96 / (ε * ρ * α) + 128 / (ε * δ)) := by positivity
      linarith
    have : (Δ : ℝ) ^ 2 * k ≤ b := (le_mul_of_one_le_left hb0 hK1).trans hbk
    have h2' : (hammingNorm (fun q => bitVec (hX CA CB) τ x (.inl (q, 0))) : ℝ) ≤ k := by
      exact_mod_cast h2
    linarith
  · -- round `t` has its fresh error and measurement flips in block `t + 1`
    have h := hammingNorm_add_le_card ((F2.support (bitVec (hX CA CB) τ x)).filter
      (blockOf · = (⟨t, ht⟩ : Fin T).succ))
      (fun q : Sq A B => (.inl (q, ⟨t + 1, by omega⟩) : Bit (Sq A B) (XRow CA CB) T))
      (fun j : XRow CA CB => (.inr (j, ⟨t, ht⟩) : Bit (Sq A B) (XRow CA CB) T))
      (fun a b h => by simpa using h) (fun a b h => by simpa using h) (fun _ _ h => by simp at h)
      (fun q => bitVec (hX CA CB) τ x (.inl (q, ⟨t + 1, by omega⟩)))
      (fun j => bitVec (hX CA CB) τ x (.inr (j, ⟨t, ht⟩)))
      (fun q hq => Finset.mem_filter.2 ⟨F2.mem_support.2 hq, by simp [blockOf]⟩)
      (fun j hj => Finset.mem_filter.2 ⟨F2.mem_support.2 hj, rfl⟩)
    have h' := h.trans (hblk _)
    simp only [hf, hζ, ht, ↓reduceDIte]
    have h'' : (hammingNorm (fun q => bitVec (hX CA CB) τ x (.inl (q, ⟨t + 1, by omega⟩))) : ℝ) +
        hammingNorm (fun j => bitVec (hX CA CB) τ x (.inr (j, ⟨t, ht⟩))) ≤ k := by
      exact_mod_cast h'
    have hf0 : (0 : ℝ) ≤
        hammingNorm (fun q => bitVec (hX CA CB) τ x (.inl (q, ⟨t + 1, by omega⟩))) :=
      Nat.cast_nonneg _
    nlinarith


theorem hammingNorm_row_hX_le (hA : A.card = Δ) (hB : B.card = Δ) (j : XRow CA CB) :
    hammingNorm ((hX CA CB).row j) ≤ Δ * Δ := by
  have := hammingNorm_row_chkMat_le (L00 A B) (L11 A B) (xLoc CA CB) isChart_00 isChart_11 j
  rwa [hA, hB] at this

theorem hammingNorm_col_hX_le (hA : A.card = Δ) (hB : B.card = Δ) (q : Sq A B) :
    hammingNorm ((hX CA CB).col q) ≤ 2 * (Δ * Δ) := by
  refine (hammingNorm_col_chkMat_le (L00 A B) (L11 A B) (xLoc CA CB) q).trans ?_
  refine Nat.mul_le_mul_left 2 ((Submodule.finrank_le _).trans (le_of_eq ?_))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_coe, hA, hB]

omit [Group G] [DecidableEq G] in
/-- The qubits and the measured bits of the `X`-checks number at most `3 |G| Δ²`. -/
theorem card_sq_add_xRow_le (hA : A.card = Δ) (hB : B.card = Δ) :
    Fintype.card (Sq A B) + Fintype.card (XRow CA CB) ≤ 3 * Fintype.card G * Δ ^ 2 := by
  have hP' : Module.finrank F2 (xLoc CA CB) ≤ Δ ^ 2 := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, hA, hB, sq]
  simp only [Sq, XRow, Fintype.card_prod, Fintype.card_coe, hA, hB, Fintype.card_bool,
    Fintype.card_fin]
  nlinarith [Nat.zero_le (Fintype.card G)]

omit [Group G] [DecidableEq G] in
/-- The qubits and the measured bits of the `Z`-checks number at most `3 |G| Δ²`. -/
theorem card_sq_add_zRow_le (hA : A.card = Δ) (hB : B.card = Δ) :
    Fintype.card (Sq A B) + Fintype.card (ZRow CA CB) ≤ 3 * Fintype.card G * Δ ^ 2 := by
  have := card_roundLocM_le (CA := CA) (CB := CB) hA hB
  simpa only [RoundLocM, Fintype.card_sum] using this

set_option synthInstance.maxSize 2048 in
/-- **A circuit-level Pauli single-shot memory under circuit noise, with hooks.** Run `T` rounds
of the CSS extraction circuit of the quantum Tanner code (`X`-checks with schedule `τX`,
`Z`-checks with schedule `τZ`, a common clock of `S` steps) and a transversal readout, under
local stochastic circuit noise of rate `p` (fault path `ω`) with arbitrary two-qubit Pauli
faults `e` drawn with probability `κ ω e`.

* With probability at least `1 - 2 (T + 1) · 2^{-(k+1)}`, every round of both the bit sector
  `bitSecVec` and the phase sector `phaseVec` has at most `k` flipped bits.
* For any bit-sector flips with at most `k` flipped bits per round, whatever the bit-flip decoder
  runs, the corrected readout lies in `C_X`.
* For any phase-sector flips with at most `k` flipped bits per round, whatever the phase-flip
  decoder runs, the corrected readout lies in `C_Z`. -/
theorem singleShot_pauli_memory_circuit_stochastic {ε α δ L lamA lamB : ℝ} {d : ℕ}
    (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ)
    (hpe : IsProductExpanding CA CB ρ) (hpe' : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hdA' : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB' : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dX : ℝ} (hdistX : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX →
      x ∈ (code CA CB).C_X)
    (hdistZ : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dX → z ∈ (code CA CB).C_Z)
    {S T : ℕ} (τX : XRow CA CB → Sq A B → Fin S) (τZ : ZRow CA CB → Sq A B → Fin S)
    {w : Finset (CSSLoc (Sq A B) (XRow CA CB) (ZRow CA CB) S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (CSSLoc (Sq A B) (XRow CA CB) (ZRow CA CB) S T) →
      (CSSLoc (Sq A B) (XRow CA CB) (ZRow CA CB) S T → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : (secK (Δ * Δ) (2 * (Δ * Δ)) S : ℝ) * p ≤ 1) (k : ℕ)
    (hpth : 2 * Real.exp 1 * (3 * Fintype.card G * Δ ^ 2 : ℕ) *
      spRate (secK (Δ * Δ) (2 * (Δ * Δ)) S) (secM (Δ * Δ) (2 * (Δ * Δ))) p ≤ k + 1) {b : ℝ}
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * (Δ ^ 2 * k) ≤ b)
    (hn1 : 8 * ((4 * b + 2 * (Δ ^ 2 * k)) / (ρ * Δ) + (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ * Δ))
      ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * (Δ ^ 2 * k)) / (ρ * Δ) + (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ * Δ))
      ≤ ε * δ * Fintype.card G)
    (hXd : 2 * b + Δ ^ 2 * k + 2 * (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * (Δ ^ 2 * k) < dX)
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (hb2 : 64 * b ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < dX) :
    ∑ ω, ∑ e, (if (∃ t : Fin (T + 1), k < #((F2.support (bitVec (hZ CA CB) τZ
          (bitSecVec (hX CA CB) τX (hZ CA CB) τZ (realize ω e)))).filter (blockOf · = t))) ∨
        (∃ t : Fin (T + 1), k < #((F2.support (bitVec (hX CA CB) τX
          (phaseVec (hX CA CB) τX (hZ CA CB) τZ (realize ω e)))).filter (blockOf · = t)))
        then w ω * κ ω e else 0) ≤ 2 * ((T + 1) * (1 / 2) ^ (k + 1)) ∧
    (∀ x : ExtLoc (Sq A B) (ZRow CA CB) S T → F2,
      (∀ t : Fin (T + 1), #((F2.support (bitVec (hZ CA CB) τZ x)).filter (blockOf · = t)) ≤ k) →
      ∀ (F : ℕ → Sq A B → F2) (Lf : ℕ → Lines CA CB) (LF : Lines CA CB), F 0 = 0 →
      (∀ t (ht : t < T), Relation.ReflTransGen (Step CA CB (mismatch CA CB
        (measSyn CA CB ((fun j => measured (hZ CA CB) τZ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))) ε ρ)
        (Lines.zero CA CB) (Lf t)) →
      (∀ t (ht : t < T), ∀ L', ¬ Step CA CB (mismatch CA CB
        (measSyn CA CB ((fun j => measured (hZ CA CB) τZ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))) ε ρ
        (Lf t) L') →
      (∀ t (ht : t < T), F (t + 1) = F t + output CA CB
        (measSyn CA CB ((fun j => measured (hZ CA CB) τZ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))
        (Lf t)) →
      Relation.ReflTransGen (Step CA CB (mismatch CA CB
        (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T)))) ε ρ) (Lines.zero CA CB) LF →
      (∀ L', ¬ Step CA CB (mismatch CA CB
        (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T)))) ε ρ LF L') →
      readout x + F T + output CA CB (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T))) LF ∈
        (code CA CB).C_X) ∧
    (∀ z : ExtLoc (Sq A B) (XRow CA CB) S T → F2,
      (∀ t : Fin (T + 1), #((F2.support (bitVec (hX CA CB) τX z)).filter (blockOf · = t)) ≤ k) →
      ∀ (F : ℕ → Sq A B → F2) (Lf : ℕ → Lines CA.dual CB.dual) (LF : Lines CA.dual CB.dual),
      F 0 = 0 →
      (∀ t (ht : t < T), Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false)
        (measSynX CA CB ((fun j => measured (hX CA CB) τX z ⟨t, ht⟩ j) + hX CA CB *ᵥ F t))) ε ρ)
        (Lines.zero CA.dual CB.dual) (Lf t)) →
      (∀ t (ht : t < T), ∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
        (measSynX CA CB ((fun j => measured (hX CA CB) τX z ⟨t, ht⟩ j) + hX CA CB *ᵥ F t))) ε ρ
        (Lf t) L') →
      (∀ t (ht : t < T), F (t + 1) = F t + outputU CA.dual CB.dual (false, false)
        (measSynX CA CB ((fun j => measured (hX CA CB) τX z ⟨t, ht⟩ j) + hX CA CB *ᵥ F t))
        (Lf t)) →
      Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
        (measSynX CA CB (hX CA CB *ᵥ (readout z + F T)))) ε ρ) (Lines.zero CA.dual CB.dual) LF →
      (∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
        (measSynX CA CB (hX CA CB *ᵥ (readout z + F T)))) ε ρ LF L') →
      readout z + F T + outputU CA.dual CB.dual (false, false)
        (measSynX CA CB (hX CA CB *ᵥ (readout z + F T))) LF ∈ (code CA CB).C_Z) := by
  refine ⟨?_, fun x hblk F Lf LF hF0 hreach hfinal hF hreachF hfinalF =>
    singleShot_memory_circuit_of_blocks hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA
      hlamB hlA hlB hspA hspB hαL hαδ hbig hdistX τZ x k hblk hbk hn1 hn2 hXd hb1 hb2 hbX F Lf
      hF0 hreach hfinal hF LF hreachF hfinalF,
    fun z hblk F Lf LF hF0 hreach hfinal hF hreachF hfinalF =>
    singleShot_memory_Z_circuit_of_blocks hε hε1 hρ hα hδ hpe' hA hB hΔ hδd hdA' hdB' hL hlamA
      hlamB hlA hlB hspA hspB hαL hαδ hbig hdistZ τX z k hblk hbk hn1 hn2 hXd hb1 hb2 hbX F Lf
      hF0 hreach hfinal hF LF hreachF hfinalF⟩
  have hrowX := hammingNorm_row_hX_le (CA := CA) (CB := CB) hA hB
  have hcolX := hammingNorm_col_hX_le (CA := CA) (CB := CB) hA hB
  have hrowZ := hammingNorm_row_hZ_le (CA := CA) (CB := CB) hA hB
  have hcolZ := hammingNorm_col_hZ_le (CA := CA) (CB := CB) hA hB
  have hpth' : 2 * Real.exp 1 * ((3 * Fintype.card G * Δ ^ 2 : ℕ) : ℝ) *
      spRate (secK (Δ * Δ) (2 * (Δ * Δ)) S) (secM (Δ * Δ) (2 * (Δ * Δ))) p ≤ k + 1 := hpth
  have hbit := prob_bad_blocks_of_spread_le (hZ CA CB) τZ hw hκ0 hκ1
    (fun ω e => bitSecVec (hX CA CB) τX (hZ CA CB) τZ (realize ω e))
    (bitSpread (hX CA CB) τX (hZ CA CB) τZ)
    (fun ω e => (support_bit_subset (hX CA CB) τX (hZ CA CB) τZ _).trans
      (biUnion_subset_biUnion_of_subset_left _ (filter_realize_subset ω e)))
    (secM_pos _ _) (card_bitSpread_le hrowX hcolZ τX τZ)
    (card_filter_bitSpread_le hrowX hcolX hrowZ hcolZ τX τZ) hp0 hp1 k
    (card_sq_add_zRow_le hA hB) hpth'
  have hphase := prob_bad_blocks_of_spread_le (hX CA CB) τX hw hκ0 hκ1
    (fun ω e => phaseVec (hX CA CB) τX (hZ CA CB) τZ (realize ω e))
    (phaseSpread (hX CA CB) τX (hZ CA CB) τZ)
    (fun ω e => (support_phase_subset (hX CA CB) τX (hZ CA CB) τZ _).trans
      (biUnion_subset_biUnion_of_subset_left _ (filter_realize_subset ω e)))
    (secM_pos _ _) (card_phaseSpread_le hcolX hrowZ τX τZ)
    (card_filter_phaseSpread_le hrowX hcolX hrowZ hcolZ τX τZ) hp0 hp1 k
    (card_sq_add_xRow_le hA hB) hpth'
  refine le_trans ?_ ((add_le_add hbit hphase).trans (le_of_eq (two_mul _).symm))
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun e _ => ite_or_le _ _ (mul_nonneg (hw.nonneg ω) (hκ0 ω e))

end QuantumTanner

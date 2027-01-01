/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Circuit
import FTQCLean.Stabilizer.Expander.QuantumTanner.SingleShot.MeasuredSyndrome

/-!
# A circuit-level single-shot memory from quantum Tanner codes

`T` rounds of the syndrome-extraction circuit of the `Z`-checks of a quantum Tanner code run
under circuit noise. This is the model of `FTQCLean.FT.ConstantOverhead.Protocol.Circuit`: a fault
flips a data qubit at some step of some round, the ancilla of a check, or the readout. After each
round, the single-shot decoder reads the measured outcomes. It also adds the syndrome of the Pauli
frame, which holds the corrections applied so far, kept in software. Then it updates the frame.
After the transversal readout, the decoder corrects the syndrome computed from the readout.

By `ConstantOverheadCircuit.measured_eq`, the outcome of check `j` in round `t` is the true
syndrome of the data flips up to and including round `t`, flipped by the bit
`bitVec (inr (j, t))` of the spacetime pattern. Adding the frame, the decoder reads exactly the
noisy measured bits of the effective error: data flips plus frame. So the circuit is the
single-shot memory of `QuantumTanner.singleShot_memory_measured_of_faults`. The fresh error of
round `t` is the data layer `t + 1` of the spacetime pattern, and its measurement flips are the
outcome flips of round `t`.

Group the spacetime bits into rounds (`ConstantOverheadCircuit.blockOf`): data layer `t + 1`
together with the outcome flips of round `t`, and data layer `0` alone. If every round has at
most `k` flipped bits, the memory succeeds whatever the decoder runs. Circuit noise of rate `p`
makes the spacetime pattern local stochastic at the rate `extRate r c S p`
(`ConstantOverheadCircuit.isLocalStochastic_inducedWeight`). So the probability that some round
has more than `k` flipped bits is at most `(T + 1) · 2^{-(k+1)}` once
`2 e (3 |G| Δ²) extRate ≤ k + 1`.

## Main results

* `ConstantOverheadCircuit.blockOf`, `ConstantOverheadCircuit.card_filter_blockOf_le`.
* `ConstantOverheadCircuit.sum_bad_blocks_le`: the probability that some block of a local
  stochastic pattern has more than `k` bits.
* `QuantumTanner.singleShot_memory_circuit_of_blocks`: the deterministic circuit-level memory.
* `QuantumTanner.singleShot_memory_circuit_stochastic`: under circuit noise.

## Restrictions

* Only the bit-flip sector, with the `Z`-check extraction circuit of
  `ConstantOverheadCircuit` (no hook errors of an `X`-check circuit).
* The schedule `τ` is arbitrary; that the noiseless circuit measures the checks is not formalized,
  as in `ConstantOverheadCircuit`.
-/

open Finset Matrix

namespace ConstantOverheadCircuit

/-! ### Rounds of the spacetime pattern -/

section Blocks

variable {Q C : Type*} [Fintype Q] [Fintype C] {T : ℕ}

/-- The round of a spacetime bit: data layer `t` is in round `t`, and the outcome flips of
round `t` are in round `t + 1`, with the data flips that follow them. -/
def blockOf : Bit Q C T → Fin (T + 1)
  | .inl (_, t) => t
  | .inr (_, t) => t.succ

/-- A round has at most `|Q| + |C|` bits. -/
theorem card_filter_blockOf_le (t : Fin (T + 1)) :
    #((univ : Finset (Bit Q C T)).filter (blockOf · = t)) ≤ Fintype.card Q + Fintype.card C := by
  classical
  let π : Bit Q C T → Q ⊕ C := fun b => match b with
    | .inl (q, _) => .inl q
    | .inr (j, _) => .inr j
  have h := Finset.card_le_card_of_injOn π
    (s := (univ : Finset (Bit Q C T)).filter (blockOf · = t)) (t := (univ : Finset (Q ⊕ C)))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa [Fintype.card_sum] using h
  intro b₁ hb₁ b₂ hb₂ hπ
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb₁ hb₂
  rcases b₁ with ⟨q₁, t₁⟩ | ⟨j₁, t₁⟩ <;> rcases b₂ with ⟨q₂, t₂⟩ | ⟨j₂, t₂⟩ <;>
    simp only [π, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hπ
  · simp only [blockOf] at hb₁ hb₂
    rw [hπ, hb₁, hb₂]
  · simp only [blockOf] at hb₁ hb₂
    rw [hπ, Fin.succ_inj.1 (hb₁.trans hb₂.symm)]

variable [DecidableEq Q] [DecidableEq C]

/-- **Blocks of a local stochastic pattern.** The patterns with more than `k` bits in some round
have probability at most `(T + 1) · C(m, k + 1) · p^(k + 1)` when every round has at most `m`
bits. -/
theorem sum_bad_blocks_le {w : Finset (Bit Q C T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (k : ℕ) {m : ℕ}
    (hm : Fintype.card Q + Fintype.card C ≤ m) :
    ∑ Φ with (∃ t : Fin (T + 1), k < #(Φ.filter (blockOf · = t))), w Φ ≤
      (T + 1) * (m.choose (k + 1) * p ^ (k + 1)) := by
  classical
  set R : Fin (T + 1) → Finset (Bit Q C T) := fun t => univ.filter (blockOf · = t)
  have hfilt : (univ.filter fun Φ : Finset (Bit Q C T) =>
      ∃ t : Fin (T + 1), k < #(Φ.filter (blockOf · = t))) ⊆
      univ.biUnion (fun t => univ.filter fun Φ => k < #(Φ ∩ R t)) := by
    intro Φ hΦ
    obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hΦ).2
    refine Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have : Φ ∩ R t = Φ.filter (blockOf · = t) := by
      ext z
      simp [R]
    rw [this]
    exact ht
  calc ∑ Φ with (∃ t : Fin (T + 1), k < #(Φ.filter (blockOf · = t))), w Φ
      ≤ ∑ Φ ∈ univ.biUnion (fun t => univ.filter fun Φ => k < #(Φ ∩ R t)), w Φ :=
        Finset.sum_le_sum_of_subset_of_nonneg hfilt fun _ _ _ => hw.nonneg _
    _ ≤ ∑ t, ∑ Φ with k < #(Φ ∩ R t), w Φ :=
        sum_biUnion_le_sum_of_nonneg _ _ _ hw.nonneg
    _ ≤ ∑ _t : Fin (T + 1), (m.choose (k + 1) * p ^ (k + 1) : ℝ) := by
        refine Finset.sum_le_sum fun t _ =>
          (hw.sum_card_inter_le (R t) k fun _ _ => le_rfl).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 _)
        exact_mod_cast Nat.choose_le_choose (k + 1) ((card_filter_blockOf_le t).trans hm)
    _ = (T + 1) * (m.choose (k + 1) * p ^ (k + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end Blocks

/-! ### The data flips before each round -/

section Acc

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {S T : ℕ}

/-- The data flips up to and including round `t` (for `t < T`), or the readout (for `t ≥ T`). -/
def accN (x : ExtLoc Q C S T → F2) (t : ℕ) : Q → F2 :=
  if t < T then dataBefore x (t + 1) else readout x

omit [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem accN_zero (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2) :
    accN x 0 = fun q => bitVec H τ x (.inl (q, 0)) := by
  funext q
  unfold accN bitVec
  by_cases h : 0 < T
  · simp only [h, ↓reduceIte, Fin.val_zero, ↓reduceDIte]
    rw [show (0 : ℕ) + 1 = (⟨0, h⟩ : Fin T).val + 1 from rfl, dataBefore_succ]
    simp [dataBefore_zero]
  · simp [readout, show T = 0 by omega, dataBefore]

omit [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem accN_succ (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2) (t : ℕ)
    (ht : t < T) :
    accN x (t + 1) = accN x t + fun q => bitVec H τ x (.inl (q, ⟨t + 1, by omega⟩)) := by
  funext q
  simp only [accN, ht, ↓reduceIte, Pi.add_apply, bitVec]
  by_cases h : t + 1 < T
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    exact dataBefore_succ x ⟨t + 1, h⟩ q
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    have hT : t + 1 = T := by omega
    simp only [readout, hT]

omit [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem measured_eq_accN (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2)
    (t : ℕ) (ht : t < T) :
    (fun j => measured H τ x ⟨t, ht⟩ j) =
      H *ᵥ accN x t + fun j => bitVec H τ x (.inr (j, ⟨t, ht⟩)) := by
  funext j
  simp only [Pi.add_apply, accN, ht, ↓reduceIte]
  exact measured_eq H τ x ⟨t, ht⟩ j

end Acc

end ConstantOverheadCircuit

namespace QuantumTanner

open ConstantOverheadCircuit LinearCode

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ}

/-- With no flipped bits the decoder's reading is the noiseless local syndrome. -/
theorem measSyn_hZ (e : Sq A B → F2) : measSyn CA CB (hZ CA CB *ᵥ e) = locSyn CA CB e := by
  have h := measSyn_hZ_add (CA := CA) (CB := CB) e 0
  rw [add_zero] at h
  rw [h]
  funext v
  simp [noisySyn, locSyn, liftNoise, lift]

/-- A binary word supported, through an injection, in a finset has weight at most its size. -/
theorem hammingNorm_le_card {L X : Type*} [Fintype X] (Sb : Finset L) (i : X → L)
    (hi : Function.Injective i) (f : X → F2) (hf : ∀ x, f x ≠ 0 → i x ∈ Sb) :
    hammingNorm f ≤ #Sb := by
  classical
  have hsub : (Finset.univ.filter fun x => f x ≠ 0).map ⟨i, hi⟩ ⊆ Sb := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hz
    exact hf x (Finset.mem_filter.1 hx).2
  have := Finset.card_le_card hsub
  rw [Finset.card_map] at this
  exact this

/-- Two binary words supported on disjoint parts of a finset have total weight at most its size. -/
theorem hammingNorm_add_le_card {L X Y : Type*} [Fintype X] [Fintype Y] (Sb : Finset L)
    (i : X → L) (j : Y → L) (hi : Function.Injective i) (hj : Function.Injective j)
    (hij : ∀ x y, i x ≠ j y) (f : X → F2) (g : Y → F2) (hf : ∀ x, f x ≠ 0 → i x ∈ Sb)
    (hg : ∀ y, g y ≠ 0 → j y ∈ Sb) : hammingNorm f + hammingNorm g ≤ #Sb := by
  classical
  set S1 : Finset X := {x | f x ≠ 0}
  set S2 : Finset Y := {y | g y ≠ 0}
  let e1 : X ↪ L := ⟨i, hi⟩
  let e2 : Y ↪ L := ⟨j, hj⟩
  have hsub : S1.map e1 ∪ S2.map e2 ⊆ Sb := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 h
      exact hf x (Finset.mem_filter.1 hx).2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 h
      exact hg y (Finset.mem_filter.1 hy).2
  have hdisj : Disjoint (S1.map e1) (S2.map e2) := by
    refine Finset.disjoint_left.2 fun z hz1 hz2 => ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hz1
    obtain ⟨y, -, h⟩ := Finset.mem_map.1 hz2
    exact hij x y h.symm
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at this
  exact this

/-- **A circuit-level single-shot memory.** Run `T` rounds of the extraction circuit of the
`Z`-checks with schedule `τ` and flips `x` at the locations, and a transversal readout. The
decoder reads, in round `t`, the measured outcomes plus the syndrome of the frame `F t` and
updates the frame with its output. After the readout it decodes the syndrome of
`readout + F T`. If every round of the spacetime pattern has at most `k` flipped bits, the
readout corrected by the frame and the final decoder output lies in `C_X`: no logical error.
The smallness conditions are those of `singleShot_memory_stochastic` at the weight budget
`Δ² k`. -/
theorem singleShot_memory_circuit_of_blocks {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dX : ℝ} (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX →
      x ∈ (code CA CB).C_X)
    {S T : ℕ} (τ : ZRow CA CB → Sq A B → Fin S) (x : ExtLoc (Sq A B) (ZRow CA CB) S T → F2)
    (k : ℕ) {b : ℝ}
    (hblk : ∀ t : Fin (T + 1), #((F2.support (bitVec (hZ CA CB) τ x)).filter (blockOf · = t)) ≤ k)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * (Δ ^ 2 * k) ≤ b)
    (hn1 : 8 * ((4 * b + 2 * (Δ ^ 2 * k)) / (ρ * Δ) + (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ * Δ))
      ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * (Δ ^ 2 * k)) / (ρ * Δ) + (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ * Δ))
      ≤ ε * δ * Fintype.card G)
    (hX : 2 * b + Δ ^ 2 * k + 2 * (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * (Δ ^ 2 * k) < dX)
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (hb2 : 64 * b ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < dX)
    (F : ℕ → Sq A B → F2) (Lf : ℕ → Lines CA CB) (hF0 : F 0 = 0)
    (hreach : ∀ t (ht : t < T), Relation.ReflTransGen (Step CA CB (mismatch CA CB
      (measSyn CA CB ((fun j => measured (hZ CA CB) τ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))) ε ρ)
      (Lines.zero CA CB) (Lf t))
    (hfinal : ∀ t (ht : t < T), ∀ L', ¬ Step CA CB (mismatch CA CB
      (measSyn CA CB ((fun j => measured (hZ CA CB) τ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))) ε ρ
      (Lf t) L')
    (hF : ∀ t (ht : t < T), F (t + 1) = F t + output CA CB
      (measSyn CA CB ((fun j => measured (hZ CA CB) τ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t)) (Lf t))
    (LF : Lines CA CB)
    (hreachF : Relation.ReflTransGen (Step CA CB (mismatch CA CB
      (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T)))) ε ρ) (Lines.zero CA CB) LF)
    (hfinalF : ∀ L', ¬ Step CA CB (mismatch CA CB
      (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T)))) ε ρ LF L') :
    readout x + F T + output CA CB (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T))) LF ∈
      (code CA CB).C_X := by
  classical
  have hΔ1 : (1 : ℝ) ≤ Δ ^ 2 := by
    have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    nlinarith
  -- the effective errors, measurement flips and fresh errors
  set y : ℕ → Sq A B → F2 := fun t => accN x t + F t with hy
  set ζ : ℕ → ZRow CA CB → F2 := fun t => if ht : t < T then
    (fun j => bitVec (hZ CA CB) τ x (.inr (j, ⟨t, ht⟩))) else 0 with hζ
  set f : ℕ → Sq A B → F2 := fun t => if ht : t < T then
    (fun q => bitVec (hZ CA CB) τ x (.inl (q, ⟨t + 1, by omega⟩))) else 0 with hf
  have hin : ∀ t (ht : t < T), (fun j => measured (hZ CA CB) τ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t =
      hZ CA CB *ᵥ y t + ζ t := by
    intro t ht
    rw [measured_eq_accN (hZ CA CB) τ x t ht]
    simp only [hy, hζ, ht, ↓reduceDIte, mulVec_add]
    abel
  have hyT : readout x + F T = y T := by
    simp only [hy, accN, lt_irrefl, ↓reduceIte]
  have hfinal' := hfinalF
  have hreach' := hreachF
  rw [hyT, measSyn_hZ] at hreach' hfinal'
  rw [hyT, measSyn_hZ]
  refine singleShot_memory_measured_of_faults hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA
    hlamB hlA hlB hspA hspB hαL hαδ hbig hdist T y ζ f Lf (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => ?_) ?_ (fun t ht => ?_) hbk hn1 hn2 hX hb1 hb2 hbX LF hreach' hfinal'
  · rw [← hin t ht]; exact hreach t ht
  · rw [← hin t ht]; exact hfinal t ht
  · rw [← hin t ht]
    simp only [hy, hf, ht, ↓reduceDIte]
    rw [accN_succ (hZ CA CB) τ x t ht, hF t ht]
    abel
  · -- the initial error is data layer `0`
    have hy0 : y 0 = fun q => bitVec (hZ CA CB) τ x (.inl (q, 0)) := by
      simp only [hy, hF0, add_zero]
      exact accN_zero (hZ CA CB) τ x
    have h := hammingNorm_le_card ((F2.support (bitVec (hZ CA CB) τ x)).filter
      (blockOf · = 0)) (fun q : Sq A B => (.inl (q, 0) : Bit (Sq A B) (ZRow CA CB) T))
      (fun a b h => by simpa using h) (fun q => bitVec (hZ CA CB) τ x (.inl (q, 0)))
      (fun q hq => Finset.mem_filter.2 ⟨F2.mem_support.2 hq, rfl⟩)
    rw [hy0]
    have h2 : (hammingNorm fun q => bitVec (hZ CA CB) τ x (.inl (q, 0))) ≤ k := h.trans (hblk 0)
    have hk : (k : ℝ) ≤ Δ ^ 2 * k := le_mul_of_one_le_left (Nat.cast_nonneg _) hΔ1
    have hb0 : (0 : ℝ) ≤ Δ ^ 2 * k := by positivity
    have hK1 : (1 : ℝ) ≤ 1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ)) := by
      have : 0 ≤ (Δ : ℝ) * (96 / (ε * ρ * α) + 128 / (ε * δ)) := by positivity
      linarith
    have : (Δ : ℝ) ^ 2 * k ≤ b := (le_mul_of_one_le_left hb0 hK1).trans hbk
    have h2' : (hammingNorm (fun q => bitVec (hZ CA CB) τ x (.inl (q, 0))) : ℝ) ≤ k := by
      exact_mod_cast h2
    linarith
  · -- round `t` has its fresh error and measurement flips in block `t + 1`
    have h := hammingNorm_add_le_card ((F2.support (bitVec (hZ CA CB) τ x)).filter
      (blockOf · = (⟨t, ht⟩ : Fin T).succ))
      (fun q : Sq A B => (.inl (q, ⟨t + 1, by omega⟩) : Bit (Sq A B) (ZRow CA CB) T))
      (fun j : ZRow CA CB => (.inr (j, ⟨t, ht⟩) : Bit (Sq A B) (ZRow CA CB) T))
      (fun a b h => by simpa using h) (fun a b h => by simpa using h) (fun _ _ h => by simp at h)
      (fun q => bitVec (hZ CA CB) τ x (.inl (q, ⟨t + 1, by omega⟩)))
      (fun j => bitVec (hZ CA CB) τ x (.inr (j, ⟨t, ht⟩)))
      (fun q hq => Finset.mem_filter.2 ⟨F2.mem_support.2 hq, by simp [blockOf]⟩)
      (fun j hj => Finset.mem_filter.2 ⟨F2.mem_support.2 hj, rfl⟩)
    have h' := h.trans (hblk _)
    simp only [hf, hζ, ht, ↓reduceDIte]
    have h'' : (hammingNorm (fun q => bitVec (hZ CA CB) τ x (.inl (q, ⟨t + 1, by omega⟩))) : ℝ) +
        hammingNorm (fun j => bitVec (hZ CA CB) τ x (.inr (j, ⟨t, ht⟩))) ≤ k := by
      exact_mod_cast h'
    have hf0 : (0 : ℝ) ≤
        hammingNorm (fun q => bitVec (hZ CA CB) τ x (.inl (q, ⟨t + 1, by omega⟩))) :=
      Nat.cast_nonneg _
    nlinarith

theorem hammingNorm_row_hZ_le (hA : A.card = Δ) (hB : B.card = Δ) (j : ZRow CA CB) :
    hammingNorm ((hZ CA CB).row j) ≤ Δ * Δ := by
  have := hammingNorm_row_chkMat_le (L10 A B) (L01 A B) (zLoc CA CB) isChart_10 isChart_01 j
  rwa [hA, hB] at this

theorem hammingNorm_col_hZ_le (hA : A.card = Δ) (hB : B.card = Δ) (q : Sq A B) :
    hammingNorm ((hZ CA CB).col q) ≤ 2 * (Δ * Δ) := by
  refine (hammingNorm_col_chkMat_le (L10 A B) (L01 A B) (zLoc CA CB) q).trans ?_
  refine Nat.mul_le_mul_left 2 ((Submodule.finrank_le _).trans (le_of_eq ?_))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_coe, hA, hB]

set_option synthInstance.maxSize 2048 in
/-- **The rounds of the spacetime pattern under circuit noise.** Under circuit noise of rate `p`
on the extraction circuit of the `Z`-checks (local stochastic fault path `ω`, adversarial flips
`x` with probability `κ ω x`), the spacetime pattern has more than `k` flipped bits in some round
with probability at most `(T + 1) · 2^{-(k+1)}`, provided `2 e (3 |G| Δ²) p' ≤ k + 1` at the rate
`p' = extRate Δ² (2 Δ²) S p` of the spacetime pattern. On every other fault path the memory of
`singleShot_memory_circuit_of_blocks` succeeds. -/
theorem prob_bad_rounds_circuit_le (hA : A.card = Δ) (hB : B.card = Δ) {S T : ℕ}
    (τ : ZRow CA CB → Sq A B → Fin S)
    {w : Finset (ExtLoc (Sq A B) (ZRow CA CB) S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (ExtLoc (Sq A B) (ZRow CA CB) S T) →
      (ExtLoc (Sq A B) (ZRow CA CB) S T → F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p)
    (hp1 : (extK (Δ * Δ) S : ℝ) * p ≤ 1) (k : ℕ)
    (hpth : 2 * Real.exp 1 * (3 * Fintype.card G * Δ ^ 2 : ℕ) *
      extRate (Δ * Δ) (2 * (Δ * Δ)) S p ≤ k + 1) :
    ∑ ω, ∑ x, (if ∃ t : Fin (T + 1), k < #((F2.support (bitVec (hZ CA CB) τ
        (restrictTo ω x))).filter (blockOf · = t)) then w ω * κ ω x else 0) ≤
      (T + 1) * (1 / 2) ^ (k + 1) := by
  have hLS : IsLocalStochastic (inducedWeight w κ
      fun ω x => F2.support (bitVec (hZ CA CB) τ (restrictTo ω x)))
      fun _ => extRate (Δ * Δ) (2 * (Δ * Δ)) S p :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 (spread (hZ CA CB) τ)
      (fun ω x => support_bitVec_restrictTo_subset (hZ CA CB) τ ω x) (Nat.succ_pos _)
      (card_spread_le (hammingNorm_col_hZ_le hA hB) τ) (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_touch_le (hammingNorm_row_hZ_le hA hB) τ b) hp0)
      (extRate_nonneg _ _ S hp0) (extRate_le_one _ _ S hp0 hp1) (extRate_pow _ _ S hp0).ge
  have hm : Fintype.card (Sq A B) + Fintype.card (ZRow CA CB) ≤ 3 * Fintype.card G * Δ ^ 2 := by
    have := card_roundLocM_le (CA := CA) (CB := CB) hA hB
    simpa only [RoundLocM, Fintype.card_sum] using this
  calc _ = ∑ Φ with (∃ t : Fin (T + 1), k < #(Φ.filter (blockOf · = t))),
        inducedWeight w κ (fun ω x => F2.support (bitVec (hZ CA CB) τ (restrictTo ω x))) Φ :=
        (sum_inducedWeight_filter w κ _ _).symm
    _ ≤ (T + 1) * ((3 * Fintype.card G * Δ ^ 2).choose (k + 1) *
          extRate (Δ * Δ) (2 * (Δ * Δ)) S p ^ (k + 1)) :=
        sum_bad_blocks_le hLS (extRate_nonneg _ _ S hp0) k hm
    _ ≤ (T + 1) * (1 / 2) ^ (k + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact choose_mul_pow_le_half_pow _ _ (Nat.succ_pos k) (extRate_nonneg _ _ S hp0)
          (by push_cast at hpth ⊢; linarith)


set_option synthInstance.maxSize 2048 in
/-- **A circuit-level single-shot memory under circuit noise.** Circuit noise of rate `p` on the
extraction circuit of the `Z`-checks (local stochastic fault path `ω`, adversarial flips `x`
with probability `κ ω x`). With probability at least `1 - (T + 1) · 2^{-(k+1)}`, every round of
the spacetime pattern has at most `k` flipped bits. On each such fault path, whatever the
decoder runs, the readout corrected by the Pauli frame and the final decoder output lies in
`C_X`. -/
theorem singleShot_memory_circuit_stochastic {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dX : ℝ} (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX →
      x ∈ (code CA CB).C_X)
    {S T : ℕ} (τ : ZRow CA CB → Sq A B → Fin S)
    {w : Finset (ExtLoc (Sq A B) (ZRow CA CB) S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (ExtLoc (Sq A B) (ZRow CA CB) S T) →
      (ExtLoc (Sq A B) (ZRow CA CB) S T → F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p)
    (hp1 : (extK (Δ * Δ) S : ℝ) * p ≤ 1) (k : ℕ)
    (hpth : 2 * Real.exp 1 * (3 * Fintype.card G * Δ ^ 2 : ℕ) *
      extRate (Δ * Δ) (2 * (Δ * Δ)) S p ≤ k + 1) {b : ℝ}
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * (Δ ^ 2 * k) ≤ b)
    (hn1 : 8 * ((4 * b + 2 * (Δ ^ 2 * k)) / (ρ * Δ) + (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ * Δ))
      ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * (Δ ^ 2 * k)) / (ρ * Δ) + (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ * Δ))
      ≤ ε * δ * Fintype.card G)
    (hX : 2 * b + Δ ^ 2 * k + 2 * (2 * b + Δ ^ 2 * k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * (Δ ^ 2 * k) < dX)
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (hb2 : 64 * b ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < dX) :
    ∑ ω, ∑ x, (if ∃ t : Fin (T + 1), k < #((F2.support (bitVec (hZ CA CB) τ
        (restrictTo ω x))).filter (blockOf · = t)) then w ω * κ ω x else 0) ≤
      (T + 1) * (1 / 2) ^ (k + 1) ∧
    ∀ x : ExtLoc (Sq A B) (ZRow CA CB) S T → F2,
      (∀ t : Fin (T + 1), #((F2.support (bitVec (hZ CA CB) τ x)).filter (blockOf · = t)) ≤ k) →
      ∀ (F : ℕ → Sq A B → F2) (Lf : ℕ → Lines CA CB) (LF : Lines CA CB), F 0 = 0 →
      (∀ t (ht : t < T), Relation.ReflTransGen (Step CA CB (mismatch CA CB
        (measSyn CA CB ((fun j => measured (hZ CA CB) τ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))) ε ρ)
        (Lines.zero CA CB) (Lf t)) →
      (∀ t (ht : t < T), ∀ L', ¬ Step CA CB (mismatch CA CB
        (measSyn CA CB ((fun j => measured (hZ CA CB) τ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))) ε ρ
        (Lf t) L') →
      (∀ t (ht : t < T), F (t + 1) = F t + output CA CB
        (measSyn CA CB ((fun j => measured (hZ CA CB) τ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))
        (Lf t)) →
      Relation.ReflTransGen (Step CA CB (mismatch CA CB
        (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T)))) ε ρ) (Lines.zero CA CB) LF →
      (∀ L', ¬ Step CA CB (mismatch CA CB
        (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T)))) ε ρ LF L') →
      readout x + F T + output CA CB (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T))) LF ∈
        (code CA CB).C_X :=
  ⟨prob_bad_rounds_circuit_le hA hB τ hw hκ0 hκ1 hp0 hp1 k hpth,
    fun x hblk F Lf LF hF0 hreach hfinal hF hreachF hfinalF =>
      singleShot_memory_circuit_of_blocks hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA
        hlamB hlA hlB hspA hspB hαL hαδ hbig hdist τ x k hblk hbk hn1 hn2 hX hb1 hb2 hbX F Lf
        hF0 hreach hfinal hF LF hreachF hfinalF⟩

end QuantumTanner

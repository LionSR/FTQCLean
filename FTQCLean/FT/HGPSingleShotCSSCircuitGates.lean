/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotCircuitGates
import FTQCLean.FT.HGPSingleShotCSSCircuit

/-!
# Transversal CNOT circuits on hypergraph-product blocks under circuit noise, both sectors

This file combines three earlier pieces:

* the circuit with gates of `FTQCLean.FT.SingleShotCircuitGates`;
* the composite faults (hook errors) of the CSS extraction circuit of
  `FTQCLean.FT.HGPSingleShotCSSCircuit`;
* the threshold for one sector with block-linear gates, `HGPSSF.blocks_gates_threshold`, and the
  relabelling of the phase-flip sector of `hgp H H` of `FTQCLean.FT.HGPSingleShotSwapTransport`.

The circuit runs on blocks `β` of a CSS code, such as `hgp H H`. In every round it measures both
check types of every block, and between rounds it applies block-linear gates: `X` errors
propagate by `blin (Ms s)` and `Z` errors by `blin (Ms s)ᵀ`. A physical location `λ` acts on
the elementary locations `effX λ` of the bit-flip sector and `effZ λ` of the phase-flip sector.

## Main statements

* `SingleShotCirc.prob_composite_logicalErrorG_eq`: under composite faults, the logical error of
  the circuit with gates is `LogicalErrorG` under the induced law of the faults.
* `SingleShotCSS.css_circuit_blocks_gates_threshold`: both sectors of the circuit with gates on
  blocks of any CSS code whose two sectors have the single-shot key.
* `SingleShotCSS.hgp_css_circuit_blocks_gates_threshold`: its instance on one code `hgp H H` with
  the expansion key at width `W`; the existential below instantiates it on Gallager codes.
* `SingleShotCSS.exists_hgp_css_circuit_blocks_gates_threshold`: below
  `min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))` a logical error in either sector has
  probability at most `2 (T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t`.
-/

open Finset Matrix Relation SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF

namespace SingleShotCirc

variable {κ Q : Type*} [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q] {S T : ℕ}
  (HX : Matrix κ Q F2) (τ : κ → Q → Fin S) (L : ℕ → (Q → F2) → Q → F2)

/-- The logical error of the circuit with gates under composite faults is the logical error of
the rounds with gates under the induced law of the faults. -/
theorem prob_composite_logicalErrorG_eq (hadd : ∀ t u v, L t (u + v) = L t u + L t v)
    {Λ : Type*} [Fintype Λ] (eff : Λ → Finset (ExtLoc Q κ S T)) (Sb : Submodule F2 (Q → F2))
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (w : Finset Λ → ℝ)
    (ad : Finset Λ → (ExtLoc Q κ S T → F2) → ℝ) :
    ∑ ω, ∑ x, (if CircLogicalErrorG HX τ L Sb decS (restrictTo (ω.biUnion eff) x)
        then w ω * ad ω x else 0) =
      ∑ Φ with LogicalErrorG HX Sb decS L Φ,
        inducedWeight w ad (fun ω x => faults HX τ (restrictTo (ω.biUnion eff) x)) Φ := by
  rw [sum_inducedWeight_filter]
  refine sum_congr rfl fun ω _ => sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  unfold CircLogicalErrorG LogicalErrorG
  rw [circFinalG_eq HX τ L hadd]

end SingleShotCirc

namespace HGPSSF

/- Mathlib's `Real.lt` is an unfoldable pattern-matching definition and real powers unfold
through `npowRec`, so checking a strict inequality involving `q ^ 202` can make Lean unfold the
power `202` times. Keep `<` on `ℝ` opaque in this namespace. -/
attribute [local irreducible] Real.instLT

/-- **The composite circuit-level threshold with gates**
`p_comp(r, a, d, S, s, K') = p_th(r, a, d) ^ (s (r + 1)) / (K' extK (2r) S)`. -/
noncomputable def pcompGate (r a d S s K' : ℕ) : ℝ :=
  pthGate r a d ^ (s * (r + 1)) / ((K' * extK (r + r) S : ℕ) : ℝ)

theorem pcompGate_pos {r a d : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (S s : ℕ) {K' : ℕ} (hK' : 1 ≤ K') :
    0 < pcompGate r a d S s K' := by
  have := pthGate_pos (d := d) hr ha
  have hK : 0 < K' * extK (r + r) S := Nat.mul_pos hK' (by unfold extK; positivity)
  unfold pcompGate
  positivity

/-- Below the composite threshold with gates the induced rate is below `p_th(r, a, d)`. -/
theorem compRate_le_pthGate {r a d S s K' : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hs : 1 ≤ s)
    (hK' : 1 ≤ K') {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ pcompGate r a d S s K') :
    compRate K' (r + r) r S s p ≤ pthGate r a d ∧ ((K' * extK (r + r) S : ℕ) : ℝ) * p ≤ 1 := by
  have hpth := pthGate_pos (d := d) hr ha
  have hK : (0 : ℝ) < ((K' * extK (r + r) S : ℕ) : ℝ) := by
    have : 0 < K' * extK (r + r) S := Nat.mul_pos hK' (by unfold extK; positivity)
    exact_mod_cast this
  have hKp : ((K' * extK (r + r) S : ℕ) : ℝ) * p ≤ pthGate r a d ^ (s * (r + 1)) := by
    unfold pcompGate at hp
    rwa [le_div_iff₀ hK, mul_comm] at hp
  refine ⟨?_, hKp.trans (pow_le_one₀ hpth.le (pthGate_le_one hr ha))⟩
  unfold compRate
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  calc (((K' * extK (r + r) S : ℕ) : ℝ) * p) ^ ((1 : ℝ) / (s * (r + 1)))
      ≤ (pthGate r a d ^ (s * (r + 1))) ^ ((1 : ℝ) / (s * (r + 1))) :=
        Real.rpow_le_rpow (mul_nonneg hK.le hp0) hKp (by positivity)
    _ = pthGate r a d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpth.le]
        have : ((s * (r + 1) : ℕ) : ℝ) * ((1 : ℝ) / (s * (r + 1))) = 1 := by
          push_cast
          field_simp
        rw [this, Real.rpow_one]

end HGPSSF

namespace SingleShotCSS

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 2048 in
/-- **Transversal CNOT circuits on blocks of a CSS code under circuit noise, both Pauli sectors
decoded single-shot.** Let `HX : Matrix KX Q F2` and `HZ : Matrix KZ Q F2` be check matrices with
`HZ HXᵀ = 0`, every qubit in at most `r ≥ 1` checks of each, every check on at most `2 r` qubits.
Bit flips are detected by `HX` up to the span of the rows of `HZ`, and decoded by small-set-flip
runs whose flips are supported on rows of `HZ`; phase flips symmetrically. Let both sectors
satisfy `SingleShot.Key` with `K = 5` below the width `W`, and let every vector of zero syndrome
and weight below `W` be a stabilizer, in both sectors. Take blocks `β`, block-linear gates `Ms s`
with at most `a ≥ 1` nonzero entries per row and `d ≥ 1` per column (`X` errors propagate by
`Ms s`, `Z` errors by `(Ms s)ᵀ`), extraction schedules `τX`, `τZ` of depth `S`, stopped decoder
states `decX`, `decZ` of the blocks, one per sector, and a physical circuit with locations `Λ`
whose faults act on `effX λ` and `effZ λ`, each of at most `s ≥ 1` elements, every elementary
location in at most `K' ≥ 1` of them. If the physical faults are local stochastic with rate
`p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))` and do anything (a joint kernel
`ad`), then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a logical error in either sector after
`T` rounds with gates and a final perfect round has probability at most
`(T + 1) · 2 |V_B^X| / (e Δ_G) · (1/2)^t + (T + 1) · 2 |V_B^Z| / (e Δ_G) · (1/2)^t`, where
`V_B^X` and `V_B^Z` are the qubits and the checks of `HX` and of `HZ` of all blocks
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1 with Section 2). -/
theorem css_circuit_blocks_gates_threshold {Q KX KZ : Type*} [Fintype Q]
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
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d)
    (τX : β × KX → β × Q → Fin S) (τZ : β × KZ → β × Q → Fin S)
    (decX : (β × KX → F2) → (β × KX → F2) × (β × Q → F2))
    (hdecX : ∀ σ,
      ReflTransGen (Step (bdiag HX) (bgen fun g => univ.filter (HZ g · ≠ 0)) 5) (σ, 0) (decX σ) ∧
        Terminal (bdiag HX) (bgen fun g => univ.filter (HZ g · ≠ 0)) 5 (decX σ))
    (decZ : (β × KZ → F2) → (β × KZ → F2) × (β × Q → F2))
    (hdecZ : ∀ σ,
      ReflTransGen (Step (bdiag HZ) (bgen fun g => univ.filter (HX g · ≠ 0)) 5) (σ, 0) (decZ σ) ∧
        Terminal (bdiag HZ) (bgen fun g => univ.filter (HX g · ≠ 0)) 5 (decZ σ))
    (Λ : Type*) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (β × Q) (β × KX) S T))
    (effZ : Λ → Finset (ExtLoc (β × Q) (β × KZ) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    {w : Finset Λ → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hpX : p ≤ pcompGate r a d S s K')
    (hpZ : p ≤ pcompGate r d a S s K')
    (ad : Finset Λ → (ExtLoc (β × Q) (β × KX) S T → F2) ×
      (ExtLoc (β × Q) (β × KZ) S T → F2) → ℝ)
    (had0 : ∀ ω x, 0 ≤ ad ω x) (had1 : ∀ ω, ∑ x, ad ω x = 1) :
    ∑ ω, ∑ x, (if CircLogicalErrorG (bdiag HX) τX (fun s => blin (Ms s))
          (bstab (LinearCode.ofGenerator HZ)) decX (restrictTo (ω.biUnion effX) x.1) ∨
        CircLogicalErrorG (bdiag HZ) τZ (fun s => blin (Ms s)ᵀ)
          (bstab (LinearCode.ofGenerator HX)) decZ (restrictTo (ω.biUnion effZ) x.2)
        then w ω * ad ω x else 0) ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Q) ⊕ (β × KX)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
      ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Q) ⊕ (β × KZ)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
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
  set adX : Finset Λ → (ExtLoc (β × Q) (β × KX) S T → F2) → ℝ :=
    fun ω x => ∑ y, ad ω (x, y)
  set adZ : Finset Λ → (ExtLoc (β × Q) (β × KZ) S T → F2) → ℝ :=
    fun ω y => ∑ x, ad ω (x, y)
  have hX0 : ∀ ω x, 0 ≤ adX ω x := fun ω x => sum_nonneg fun y _ => had0 ω (x, y)
  have hZ0 : ∀ ω y, 0 ≤ adZ ω y := fun ω y => sum_nonneg fun x _ => had0 ω (x, y)
  have hX1 : ∀ ω, ∑ x, adX ω x = 1 := fun ω => by
    rw [← had1 ω, Fintype.sum_prod_type]
  have hZ1 : ∀ ω, ∑ y, adZ ω y = 1 := fun ω => by
    rw [← had1 ω, Fintype.sum_prod_type_right]
  set PX : (ExtLoc (β × Q) (β × KX) S T → F2) → Finset Λ → Prop := fun y ω =>
    CircLogicalErrorG (bdiag HX) τX (fun s => blin (Ms s)) (bstab (LinearCode.ofGenerator HZ))
      decX (restrictTo (ω.biUnion effX) y) with hPX
  set PZ : (ExtLoc (β × Q) (β × KZ) S T → F2) → Finset Λ → Prop := fun y ω =>
    CircLogicalErrorG (bdiag HZ) τZ (fun s => blin (Ms s)ᵀ) (bstab (LinearCode.ofGenerator HX))
      decZ (restrictTo (ω.biUnion effZ) y) with hPZ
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
    rw [prob_composite_logicalErrorG_eq _ _ _ (fun s => blin_add (Ms s))]
    exact blocks_gates_threshold hr hS0X hdistX hkeyX hcolX hrowX' hgenX hrowZ' ht1 ht β Ms ha1
      hd1 ha hd decX hdecX
      (isLocalStochastic_compositeFaults (bdiag HX) τX effX
        (fun j => card_row_bdiag_le hrowX' j) (fun q => card_nbr_bdiag_le hcolX q)
        hs1 hsX hKX hw hX0 hX1 hp0 hKpX) fun _ => hrateX
  · simp only [hPZ]
    rw [prob_composite_logicalErrorG_eq _ _ _ (fun s => blin_add (Ms s)ᵀ)]
    exact blocks_gates_threshold hr hS0Z hdistZ hkeyZ hcolZ hrowZ' hgenZ hrowX' ht1 ht β
      (fun s => (Ms s)ᵀ) hd1 ha1 (fun s i => hd s i) (fun s j => ha s j) decZ hdecZ
      (isLocalStochastic_compositeFaults (bdiag HZ) τZ effZ
        (fun j => card_row_bdiag_le hrowZ' j) (fun q => card_nbr_bdiag_le hcolZ q)
        hs1 hsZ hKZ hw hZ0 hZ1 hp0 hKpX) fun _ => hrateZ

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 2048 in
/-- **Transversal CNOT circuits on blocks of the hypergraph product of one code under circuit
noise, both Pauli sectors** (Fawzi–Grospellier–Leverrier, Theorem 1 with Section 2, per code).
Let `H` have column and row weights at most `r`, let the small-set-flip decoder of `hgp H H`
satisfy the expansion key at width `W`, and let `hgp H H` have `Z`-distance at least `W`. Take
blocks `β`, block-linear gates `Ms s` with at most `a ≥ 1` nonzero entries per row and `d ≥ 1` per
column, extraction schedules `τX`, `τZ` of depth `S`, stopped decoder states `decS`, and a
physical circuit with locations `Λ` whose faults act on `effX λ` and `effZ λ`, each of at most
`s ≥ 1` elements, every elementary location in at most `K' ≥ 1` of them. If the physical faults
are local stochastic with rate `p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))`
and do anything (a joint kernel `ad`), then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a logical
error in either sector after `T` rounds with gates and a final perfect round has probability at
most `2 (T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t`. This is `css_circuit_blocks_gates_threshold`
for the checks of `hgp H H`. -/
theorem hgp_css_circuit_blocks_gates_threshold {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {S t T s K' : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (hs1 : 1 ≤ s) (hK1 : 1 ≤ K') (β : Type*) [Fintype β]
    [DecidableEq β] (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d)
    (τX : β × (κ × ι) → β × Qb κ ι → Fin S) (τZ : β × (ι × κ) → β × Qb κ ι → Fin S)
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (Λ : Type*) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    {w : Finset Λ → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hpX : p ≤ pcompGate r a d S s K')
    (hpZ : p ≤ pcompGate r d a S s K')
    (ad : Finset Λ → (ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T → F2) ×
      (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T → F2) → ℝ)
    (had0 : ∀ ω x, 0 ≤ ad ω x) (had1 : ∀ ω, ∑ x, ad ω x = 1) :
    ∑ ω, ∑ x, (if CircLogicalErrorG (bdiag (hgpHX H H)) τX (fun s => blin (Ms s))
          (bstab (stab H)) decS (restrictTo (ω.biUnion effX) x.1) ∨
        CircLogicalErrorG (bdiag (hgpHZ H H)) τZ (fun s => blin (Ms s)ᵀ) (bstab (stabZ H))
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
          (restrictTo (ω.biUnion effZ) x.2)
        then w ω * ad ω x else 0) ≤
      2 * (((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb κ ι) ⊕ (β × (κ × ι))) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  have hdist' := hdist
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist'
  have hcomm : hgpHZ H H * (hgpHX H H)ᵀ = 0 := by
    simpa using congrArg transpose (hgpHX_mul_hgpHZ_transpose H H)
  -- The phase-flip sector is the bit-flip sector relabelled by the swap of the two factors.
  refine (css_circuit_blocks_gates_threshold hcomm hr (card_nbr_hgpHX_le hcn hrn)
    (fun k => (card_row_hgpHX_le hcn hrn k).trans_eq (two_mul r).symm)
    (hammingNorm_col_hgpHZ_le hcn hrn)
    (fun k => (hammingNorm_row_hgpHZ_le hcn hrn k).trans_eq (two_mul r).symm) hdist'
    (hgp_distZ hdist) hkey (hgp_keyZ hkey) ht1 ht hs1 hK1 β Ms ha1 hd1 ha hd τX τZ decS hdecS _
    (hgp_stopped_decR_blocks β hdecS) Λ effX effZ hsX hsZ hKX hKZ hw hp0 hpX hpZ ad had0
    had1).trans_eq ?_
  rw [card_blocks_sum_prodComm]
  ring

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **Transversal CNOT circuits on blocks of hypergraph-product codes under circuit noise, both
Pauli sectors** (Fawzi–Grospellier–Leverrier, Theorem 1 with Section 2). For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` has a hypergraph product with at least
`(n - c b)²` logical qubits and both distances greater than `A`, such that the following holds.

Take:
* blocks `β`, and block-linear gates whose matrices `Ms s` have at most `a ≥ 1` nonzero entries
  per row and `d ≥ 1` per column (`X` errors propagate by `Ms s`, `Z` errors by `(Ms s)ᵀ`);
* extraction schedules `τX`, `τZ` of depth `S` for the two check types of the blocks;
* stopped decoder states `decS` of the blocks, relabelled for the second sector;
* a physical circuit with locations `Λ`, a fault at `λ` acting on the elementary locations
  `effX λ` and `effZ λ` of the two sectors, each of at most `s ≥ 1` elements, every elementary
  location in at most `K' ≥ 1` of them.

If the physical faults are local stochastic with rate
`p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))` and do anything (a joint kernel
`ad`), then for every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, a logical error in either sector
after `T` rounds with gates and a final perfect round has probability at most
`2 (T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t`. -/
theorem exists_hgp_css_circuit_blocks_gates_threshold {b r c A : ℕ} (hc121 : 121 ≤ c)
    (hc : c ≤ r) (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ (S t T s K' : ℕ), 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 → 1 ≤ s → 1 ≤ K' →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) (a d : ℕ), 1 ≤ a →
        1 ≤ d → (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
        (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
      ∀ (τX : BX β c b r → BQ β c b r → Fin S) (τZ : BZ β c b r → BQ β c b r → Fin S)
        (decS : (BX β c b r → F2) → (BX β c b r → F2) × (BQ β c b r → F2)),
        (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
          Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
        (effX : Λ → Finset (ExtLoc (BQ β c b r) (BX β c b r) S T))
        (effZ : Λ → Finset (ExtLoc (BQ β c b r) (BZ β c b r) S T)),
        (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
        (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
        (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
      ∀ (w : Finset Λ → ℝ) (p : ℝ),
        IsLocalStochastic w (fun _ => p) → 0 ≤ p → p ≤ pcompGate r a d S s K' →
        p ≤ pcompGate r d a S s K' →
      ∀ (ad : Finset Λ → (ExtLoc (BQ β c b r) (BX β c b r) S T → F2) ×
          (ExtLoc (BQ β c b r) (BZ β c b r) S T → F2) → ℝ),
        (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
        ∑ ω, ∑ x, (if CircLogicalErrorG (bdiag (hgpHX H H)) τX (fun s => blin (Ms s))
              (bstab (stab H)) decS (restrictTo (ω.biUnion effX) x.1) ∨
            CircLogicalErrorG (bdiag (hgpHZ H H)) τZ (fun s => blin (Ms s)ᵀ) (bstab (stabZ H))
              (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
                (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
              (restrictTo (ω.biUnion effZ) x.2)
            then w ω * ad ω x else 0) ≤
          2 * (((T : ℝ) + 1) * (2 * (Fintype.card (BQ β c b r ⊕ BX β c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun S t T s K' ht1 ht hs1 hK1 β _ _ Ms a d ha1 hd1
    ha hd τX τZ decS hdecS Λ _ _ effX effZ hsX hsZ hKX hKZ w p hw hp0 hpX hpZ ad had0 had1 =>
      hgp_css_circuit_blocks_gates_threshold (by omega) (key40 hUA40 hUB40) hdist
        (fun q => (hcn q).trans_le hc) (fun i => (hrn i).le) ht1 ht hs1 hK1 β Ms ha1 hd1 ha hd
        τX τZ decS hdecS Λ effX effZ hsX hsZ hKX hKZ hw hp0 hpX hpZ ad had0 had1⟩

end SingleShotCSS

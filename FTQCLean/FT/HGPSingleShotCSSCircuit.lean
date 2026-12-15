/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCircuit
import FTQCLean.FT.SingleShotCSS
import FTQCLean.FT.HGPSingleShotSwapTransport

/-!
# A circuit-level CSS memory on hypergraph products

This file combines the two sectors of `FTQCLean.FT.SingleShotCSS` with the composite-fault
circuit model of `FTQCLean.FT.SingleShotCircuit`.

The circuit measures both check types of `hgp H H` in every round.

* The `Z`-checks `hgpHX H H` are measured with ancillas that are the targets of CNOTs from the
  data. Bit flips on the data propagate to their outcomes: this is the circuit model of
  `ConstantOverheadCircuit` with schedule `τX`.
* The `X`-checks `hgpHZ H H` are measured with ancillas in `|+⟩` that control CNOTs onto the
  data. Phase flips on the data propagate to their outcomes in the same way, with schedule `τZ`.

A physical location `λ` of the whole circuit (data qubits, both kinds of ancillas, the CNOTs)
acts on the elementary locations `effX λ` of the bit-flip sector and `effZ λ` of the phase-flip
sector. The hook errors are the cases where `effX λ` contains several data locations: a
fault of an `X`-check ancilla spreads bit flips onto the data qubits it reaches later.
`css_circuit_memory_threshold` states the result for any pair of CSS check matrices whose two
sectors have the single-shot key; `hgp_css_circuit_memory_threshold` is its instance on one code
`hgp H H` with the expansion key at width `W`, and `exists_hgp_css_circuit_memory_threshold`
instantiates it on Gallager codes. If
every `effX λ`, `effZ λ` has at most `s` elements, every elementary location lies in at most `K'`
of them, and the physical faults are local stochastic with rate `p ≤ p_comp(r, S, s, K')`, then
a logical error in either sector has probability at most `2 (T + 1) · 2 |V| / (e Δ_G) · 2^{-t}`.
The adversary chooses what the faulty locations do, jointly in both sectors.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1 and Section 2.
-/

open Finset Matrix Relation SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  HGPSSF

namespace SingleShotCSS

theorem ite_or_le (P Q : Prop) [Decidable P] [Decidable Q] {a : ℝ} (ha : 0 ≤ a) :
    (if P ∨ Q then a else 0) ≤ (if P then a else 0) + (if Q then a else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, ha]

/-- The marginal of a joint kernel on the first component. -/
theorem sum_ite_fst {Ω X Y : Type*} [Fintype X] [Fintype Y] (w : Ω → ℝ)
    (ad : Ω → X × Y → ℝ) (P : X → Prop) [DecidablePred P] (ω : Ω) :
    ∑ x : X × Y, (if P x.1 then w ω * ad ω x else 0) =
      ∑ x : X, (if P x then w ω * ∑ y, ad ω (x, y) else 0) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [mul_sum]

/-- The marginal of a joint kernel on the second component. -/
theorem sum_ite_snd {Ω X Y : Type*} [Fintype X] [Fintype Y] (w : Ω → ℝ)
    (ad : Ω → X × Y → ℝ) (P : Y → Prop) [DecidablePred P] (ω : Ω) :
    ∑ x : X × Y, (if P x.2 then w ω * ad ω x else 0) =
      ∑ y : Y, (if P y then w ω * ∑ x, ad ω (x, y) else 0) := by
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp [mul_sum]

/-- The qubits of `hgp H H` for a Gallager code `H`. -/
abbrev QG (c b r : ℕ) : Type := Qb (Fin c × Fin b) (Fin b × Fin r)

/-- The `Z`-checks `hgpHX H H`. -/
abbrev KX (c b r : ℕ) : Type := (Fin c × Fin b) × (Fin b × Fin r)

/-- The `X`-checks `hgpHZ H H`. -/
abbrev KZ (c b r : ℕ) : Type := (Fin b × Fin r) × (Fin c × Fin b)

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 2048 in
/-- **A circuit-level quantum memory on a CSS code, both Pauli sectors decoded single-shot.** Let
`HX : Matrix KX Q F2` and `HZ : Matrix KZ Q F2` be check matrices with `HZ HXᵀ = 0`, every qubit
in at most `r ≥ 1` checks of each, every check on at most `2 r` qubits. Bit flips are detected by
`HX` up to the span of the rows of `HZ`, and decoded by small-set-flip runs whose flips are
supported on rows of `HZ`; phase flips symmetrically. Let both sectors satisfy `SingleShot.Key`
with `K = 5` below the width `W`, and let every vector of zero syndrome and weight below `W` be a
stabilizer, in both sectors. Take extraction schedules `τX`, `τZ` of depth `S`, stopped decoder
states `decX`, `decZ`, one per sector, and a physical circuit with locations `Λ`, a fault at `λ`
acting on `effX λ` and `effZ λ`, each of at most `s ≥ 1` elements, every elementary location in at
most `K' ≥ 1` of them, with physical faults local stochastic of rate `p ≤ p_comp(r, S, s, K')` and
doing anything (the kernel `ad`). Then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a logical
error in either sector after `T` noisy rounds and a final perfect round has probability at most
`(T + 1) · 2 |V^X| / (e Δ_G) · (1/2)^t + (T + 1) · 2 |V^Z| / (e Δ_G) · (1/2)^t`, where `V^X` and
`V^Z` are the qubits and the checks of `HX` and of `HZ` (Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Theorem 1 with Section 2). -/
theorem css_circuit_memory_threshold {Q KX KZ : Type*} [Fintype Q]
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
    (τX : KX → Q → Fin S) (τZ : KZ → Q → Fin S)
    (decX : (KX → F2) → (KX → F2) × (Q → F2))
    (hdecX : ∀ σ,
      ReflTransGen (Step HX (fun g => univ.filter (HZ g · ≠ 0)) 5) (σ, 0) (decX σ) ∧
        Terminal HX (fun g => univ.filter (HZ g · ≠ 0)) 5 (decX σ))
    (decZ : (KZ → F2) → (KZ → F2) × (Q → F2))
    (hdecZ : ∀ σ,
      ReflTransGen (Step HZ (fun g => univ.filter (HX g · ≠ 0)) 5) (σ, 0) (decZ σ) ∧
        Terminal HZ (fun g => univ.filter (HX g · ≠ 0)) 5 (decZ σ))
    (Λ : Type*) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc Q KX S T)) (effZ : Λ → Finset (ExtLoc Q KZ S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    {w : Finset Λ → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ pcomp r S s K')
    (ad : Finset Λ → (ExtLoc Q KX S T → F2) × (ExtLoc Q KZ S T → F2) → ℝ)
    (had0 : ∀ ω x, 0 ≤ ad ω x) (had1 : ∀ ω, ∑ x, ad ω x = 1) :
    ∑ ω, ∑ x, (if CircLogicalError HX τX (LinearCode.ofGenerator HZ) decX
          (restrictTo (ω.biUnion effX) x.1) ∨
        CircLogicalError HZ τZ (LinearCode.ofGenerator HX) decZ
          (restrictTo (ω.biUnion effZ) x.2)
        then w ω * ad ω x else 0) ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card (Q ⊕ KX) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
      ((T : ℝ) + 1) * (2 * (Fintype.card (Q ⊕ KZ) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  classical
  obtain ⟨hrate', hKp⟩ := compRate_le_pth hr hs1 hK1 hp0 hp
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
  set adX : Finset Λ → (ExtLoc Q KX S T → F2) → ℝ := fun ω x => ∑ y, ad ω (x, y)
  set adZ : Finset Λ → (ExtLoc Q KZ S T → F2) → ℝ := fun ω y => ∑ x, ad ω (x, y)
  have hX0 : ∀ ω x, 0 ≤ adX ω x := fun ω x => sum_nonneg fun y _ => had0 ω (x, y)
  have hZ0 : ∀ ω y, 0 ≤ adZ ω y := fun ω y => sum_nonneg fun x _ => had0 ω (x, y)
  have hX1 : ∀ ω, ∑ x, adX ω x = 1 := fun ω => by
    rw [← had1 ω, Fintype.sum_prod_type]
  have hZ1 : ∀ ω, ∑ y, adZ ω y = 1 := fun ω => by
    rw [← had1 ω, Fintype.sum_prod_type_right]
  -- The union bound.
  have hsplit : ∀ ω, ∑ x, (if CircLogicalError HX τX (LinearCode.ofGenerator HZ) decX
        (restrictTo (ω.biUnion effX) x.1) ∨
      CircLogicalError HZ τZ (LinearCode.ofGenerator HX) decZ
        (restrictTo (ω.biUnion effZ) x.2) then w ω * ad ω x else 0) ≤
      ∑ x, (if CircLogicalError HX τX (LinearCode.ofGenerator HZ) decX
        (restrictTo (ω.biUnion effX) x) then w ω * adX ω x else 0) +
      ∑ y, (if CircLogicalError HZ τZ (LinearCode.ofGenerator HX) decZ
        (restrictTo (ω.biUnion effZ) y) then w ω * adZ ω y else 0) := by
    intro ω
    rw [← sum_ite_fst w ad (fun x => CircLogicalError HX τX (LinearCode.ofGenerator HZ) decX
        (restrictTo (ω.biUnion effX) x)) ω,
      ← sum_ite_snd w ad (fun y => CircLogicalError HZ τZ (LinearCode.ofGenerator HX) decZ
        (restrictTo (ω.biUnion effZ) y)) ω, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    exact ite_or_le _ _ (mul_nonneg (hw.nonneg ω) (had0 ω x))
  refine (sum_le_sum fun ω _ => hsplit ω).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [prob_composite_logicalError_eq]
    exact memory_threshold hr hS0X hdistX hkeyX hcolX hrowX' hgenX hrowZ' ht1 ht decX hdecX
      (isLocalStochastic_compositeFaults HX τX effX hrowX' hcolX hs1 hsX hKX hw hX0 hX1 hp0 hKp)
      fun _ => hrate'
  · rw [prob_composite_logicalError_eq]
    exact memory_threshold hr hS0Z hdistZ hkeyZ hcolZ hrowZ' hgenZ hrowX' ht1 ht decZ hdecZ
      (isLocalStochastic_compositeFaults HZ τZ effZ hrowZ' hcolZ hs1 hsZ hKZ hw hZ0 hZ1 hp0 hKp)
      fun _ => hrate'

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 2048 in
/-- **A circuit-level CSS quantum memory on the hypergraph product of one code**
(Fawzi–Grospellier–Leverrier, Theorem 1 with Section 2, per code). Let `H` have column and row
weights at most `r`, let the small-set-flip decoder of `hgp H H` satisfy the expansion key at
width `W`, and let `hgp H H` have `Z`-distance at least `W`. Take extraction schedules `τX`, `τZ`
of depth `S`, stopped decoder states `decS` (relabelled by `decR` for the second sector), and a
physical circuit with locations `Λ`, a fault at `λ` acting on `effX λ` and `effZ λ`, each of at
most `s ≥ 1` elements, every elementary location in at most `K' ≥ 1` of them, with physical
faults local stochastic of rate `p ≤ p_comp(r, S, s, K')` and doing anything (the kernel `ad`).
Then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a logical error in either sector after `T` noisy
rounds and a final perfect round has probability at most
`2 (T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. This is `css_circuit_memory_threshold` for the checks of
`hgp H H`. -/
theorem hgp_css_circuit_memory_threshold {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {S t T s K' : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (hs1 : 1 ≤ s) (hK1 : 1 ≤ K')
    (τX : κ × ι → Qb κ ι → Fin S) (τZ : ι × κ → Qb κ ι → Fin S)
    (decS : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS σ))
    (Λ : Type*) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Qb κ ι) (κ × ι) S T))
    (effZ : Λ → Finset (ExtLoc (Qb κ ι) (ι × κ) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    {w : Finset Λ → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ pcomp r S s K')
    (ad : Finset Λ → (ExtLoc (Qb κ ι) (κ × ι) S T → F2) ×
      (ExtLoc (Qb κ ι) (ι × κ) S T → F2) → ℝ)
    (had0 : ∀ ω x, 0 ≤ ad ω x) (had1 : ∀ ω, ∑ x, ad ω x = 1) :
    ∑ ω, ∑ x, (if CircLogicalError (hgpHX H H) τX (stab H) decS
          (restrictTo (ω.biUnion effX) x.1) ∨
        CircLogicalError (hgpHZ H H) τZ (stabZ H)
          (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS)
          (restrictTo (ω.biUnion effZ) x.2)
        then w ω * ad ω x else 0) ≤
      2 * (((T : ℝ) + 1) * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  have hdist' := hdist
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist'
  have hcomm : hgpHZ H H * (hgpHX H H)ᵀ = 0 := by
    simpa using congrArg transpose (hgpHX_mul_hgpHZ_transpose H H)
  -- The phase-flip sector is the bit-flip sector relabelled by the swap of the two factors.
  refine (css_circuit_memory_threshold hcomm hr (card_nbr_hgpHX_le hcn hrn)
    (fun k => (card_row_hgpHX_le hcn hrn k).trans_eq (two_mul r).symm)
    (hammingNorm_col_hgpHZ_le hcn hrn)
    (fun k => (hammingNorm_row_hgpHZ_le hcn hrn k).trans_eq (two_mul r).symm) hdist'
    (hgp_distZ hdist) hkey (hgp_keyZ hkey) ht1 ht hs1 hK1 τX τZ decS hdecS _
    (hgp_stopped_decR hdecS) Λ effX effZ hsX hsZ hKX hKZ hw hp0 hp ad had0 had1).trans_eq ?_
  rw [card_sum_prodComm]
  ring

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **A circuit-level CSS quantum memory on hypergraph products of Gallager codes**
(Fawzi–Grospellier–Leverrier, Theorem 1 with Section 2). For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` (bit degree `c`, check degree `r`) has a
hypergraph product with at least `(n - c b)²` logical qubits and both distances greater than `A`,
such that the following holds. Take extraction schedules `τX`, `τZ` of depth `S` for the two check
types, stopped small-set-flip decoder states `decS` (relabelled by `decR` for the second sector),
and a physical circuit with locations `Λ`, a fault at `λ` acting on the elementary locations
`effX λ` and `effZ λ` of the two sectors. Suppose each of these has at most `s ≥ 1` elements, every
elementary location lies in at most `K' ≥ 1` of them, the physical faults are local stochastic
with rate `p ≤ p_comp(r, S, s, K')`, and the faulty locations do anything (the joint kernel `ad`).
Then for every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, a logical error in either sector after `T`
noisy rounds and a final perfect round has probability at most
`2 (T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem exists_hgp_css_circuit_memory_threshold {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ (S t T s K' : ℕ), 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 → 1 ≤ s → 1 ≤ K' →
      ∀ (τX : KX c b r → QG c b r → Fin S) (τZ : KZ c b r → QG c b r → Fin S)
        (decS : (KX c b r → F2) → (KX c b r → F2) × (QG c b r → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS σ)) →
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
        (effX : Λ → Finset (ExtLoc (QG c b r) (KX c b r) S T))
        (effZ : Λ → Finset (ExtLoc (QG c b r) (KZ c b r) S T)),
        (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
        (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
        (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
      ∀ (w : Finset Λ → ℝ) (p : ℝ),
        IsLocalStochastic w (fun _ => p) → 0 ≤ p → p ≤ pcomp r S s K' →
      ∀ (ad : Finset Λ → (ExtLoc (QG c b r) (KX c b r) S T → F2) ×
          (ExtLoc (QG c b r) (KZ c b r) S T → F2) → ℝ),
        (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
        ∑ ω, ∑ x, (if CircLogicalError (hgpHX H H) τX (stab H) decS
              (restrictTo (ω.biUnion effX) x.1) ∨
            CircLogicalError (hgpHZ H H) τZ (stabZ H)
              (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS)
              (restrictTo (ω.biUnion effZ) x.2)
            then w ω * ad ω x else 0) ≤
          2 * (((T : ℝ) + 1) * (2 * (Fintype.card (QG c b r ⊕ KX c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun S t T s K' ht1 ht hs1 hK1 τX τZ decS hdecS
    Λ _ _ effX effZ hsX hsZ hKX hKZ w p hw hp0 hp ad had0 had1 =>
      hgp_css_circuit_memory_threshold (by omega) (key40 hUA40 hUB40) hdist
        (fun q => (hcn q).trans_le hc) (fun i => (hrn i).le) ht1 ht hs1 hK1 τX τZ decS hdecS Λ
        effX effZ hsX hsZ hKX hKZ hw hp0 hp ad had0 had1⟩

end SingleShotCSS

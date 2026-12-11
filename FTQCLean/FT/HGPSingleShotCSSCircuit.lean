/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCircuit
import FTQCLean.FT.SingleShotCSS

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
`hgp_css_circuit_memory_threshold` states the result for one code `H` with the expansion key at
width `W`; `exists_hgp_css_circuit_memory_threshold` instantiates it on Gallager codes. If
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

section Degrees

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

theorem hammingNorm_row_hgpHZ_le {D : ℕ} (hcn : ∀ j, #(cn H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (g : ι × κ) : hammingNorm ((hgpHZ H H).row g) ≤ D + D :=
  card_gen_le hcn hrn g

theorem hammingNorm_col_hgpHZ_le {D : ℕ} (hcn : ∀ j, #(cn H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (q : Qb κ ι) : hammingNorm ((hgpHZ H H).col q) ≤ D := by
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · rw [hammingNorm_col_hgpHZ_inl]
    exact hcn j₂
  · rw [hammingNorm_col_hgpHZ_inr]
    exact hrn i₁

-- The location space is a nested sum of products.
set_option synthInstance.maxSize 1024 in
/-- The logical error of the phase-flip sector of the circuit is the logical error of the first
sector of the single-shot rounds under the relabelled law of its faults. -/
theorem prob_compositeZ_eq {S T : ℕ} (τ : ι × κ → Qb κ ι → Fin S)
    (decS : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) {Λ : Type*} [Fintype Λ]
    (eff : Λ → Finset (ExtLoc (Qb κ ι) (ι × κ) S T)) (w : Finset Λ → ℝ)
    (ad : Finset Λ → (ExtLoc (Qb κ ι) (ι × κ) S T → F2) → ℝ) :
    ∑ ω, ∑ x, (if CircLogicalError (hgpHZ H H) τ (stabZ H)
        (decR (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι) decS) (restrictTo (ω.biUnion eff) x)
        then w ω * ad ω x else 0) =
      ∑ Φ with LogicalError (hgpHX H H) (stab H) decS Φ,
        inducedWeight w ad (fun ω x => faults (hgpHZ H H) τ (restrictTo (ω.biUnion eff) x))
          ((eF (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι)).symm.finsetCongr Φ) := by
  rw [prob_composite_logicalError_eq, sum_logicalErrorZ_eq]

end Degrees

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
`2 (T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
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
  obtain ⟨hrate', hKp⟩ := compRate_le_pth hr hs1 hK1 hp0 hp
  -- The marginal kernels of the two sectors.
  set adX : Finset Λ → (ExtLoc (Qb κ ι) (κ × ι) S T → F2) → ℝ :=
    fun ω x => ∑ y, ad ω (x, y)
  set adZ : Finset Λ → (ExtLoc (Qb κ ι) (ι × κ) S T → F2) → ℝ :=
    fun ω y => ∑ x, ad ω (x, y)
  have hX0 : ∀ ω x, 0 ≤ adX ω x := fun ω x => sum_nonneg fun y _ => had0 ω (x, y)
  have hZ0 : ∀ ω y, 0 ≤ adZ ω y := fun ω y => sum_nonneg fun x _ => had0 ω (x, y)
  have hX1 : ∀ ω, ∑ x, adX ω x = 1 := fun ω => by
    rw [← had1 ω, Fintype.sum_prod_type]
  have hZ1 : ∀ ω, ∑ y, adZ ω y = 1 := fun ω => by
    rw [← had1 ω, Fintype.sum_prod_type_right]
  -- The union bound.
  have hsplit : ∀ ω, ∑ x, (if CircLogicalError (hgpHX H H) τX (stab H) decS
        (restrictTo (ω.biUnion effX) x.1) ∨
      CircLogicalError (hgpHZ H H) τZ (stabZ H)
        (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS)
        (restrictTo (ω.biUnion effZ) x.2) then w ω * ad ω x else 0) ≤
      ∑ x, (if CircLogicalError (hgpHX H H) τX (stab H) decS
        (restrictTo (ω.biUnion effX) x) then w ω * adX ω x else 0) +
      ∑ y, (if CircLogicalError (hgpHZ H H) τZ (stabZ H)
        (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS)
        (restrictTo (ω.biUnion effZ) y) then w ω * adZ ω y else 0) := by
    intro ω
    rw [← sum_ite_fst w ad (fun x => CircLogicalError (hgpHX H H) τX (stab H) decS
        (restrictTo (ω.biUnion effX) x)) ω,
      ← sum_ite_snd w ad (fun y => CircLogicalError (hgpHZ H H) τZ (stabZ H)
        (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS)
        (restrictTo (ω.biUnion effZ) y)) ω, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    exact ite_or_le _ _ (mul_nonneg (hw.nonneg ω) (had0 ω x))
  refine (sum_le_sum fun ω _ => hsplit ω).trans ?_
  rw [sum_add_distrib, two_mul]
  refine add_le_add ?_ ?_
  · rw [prob_composite_logicalError_eq]
    exact hgp_memory_threshold hr hkey hdist hcn hrn ht1 ht decS hdecS
      (isLocalStochastic_compositeFaults (hgpHX H H) τX effX
        (fun j => card_row_hgpHX_le hcn hrn j) (fun q => card_nbr_hgpHX_le hcn hrn q)
        hs1 hsX hKX hw hX0 hX1 hp0 hKp) fun _ => hrate'
  · rw [prob_compositeZ_eq]
    exact hgp_memory_threshold hr hkey hdist hcn hrn ht1 ht decS hdecS
      (isLocalStochastic_equiv (isLocalStochastic_compositeFaults (hgpHZ H H) τZ effZ
        (hammingNorm_row_hgpHZ_le hcn hrn) (hammingNorm_col_hgpHZ_le hcn hrn)
        hs1 hsZ hKZ hw hZ0 hZ1 hp0 hKp) _) fun _ => hrate'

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

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Random
import FTQCLean.Stabilizer.Expander.LiftedExpander.RandomLiftLTZ
import FTQCLean.Stabilizer.Expander.SmallSetFlip.HGPDual

/-!
# Single-shot decoding from the expansion hypotheses of quantum expander codes

The single-shot engine of `FTQCLean/Classical/LDPC/SingleShot.lean` and
`FTQCLean/FT/ConstantOverhead/SingleShot/Memory.lean` consumes the good-flip hypothesis
`SingleShot.Key`, which for `hgp H H` is supplied by `HGPSSF.key40` from `39/40`-unique-neighbour
expansion of the bits and the checks of `H` (`HGPSSF.UniqA40`, `HGPSSF.UniqB40`). This file derives
these from the vertex-expansion hypotheses `SmallSetFlip.IsLTZExpanding` of Leverrier–Tillich–Zémor,
with a smaller expansion defect than LTZ need.

**Unique neighbours from vertex expansion.** Let every bit have degree `Δ > 0` and every set `S`
of at most `m` bits have at least `(1 - δ) Δ |S|` checks. A check of `S` that is not a unique
neighbour sees at least two bits of `S`, so `2 |N(S)| ≤ |U(S)| + Δ |S|` and the unique neighbours
number at least `(1 - 2 δ) Δ |S|`. Some bit of `S` therefore has at least `(1 - 2 δ) Δ` unique
neighbours, which is more than `39 Δ / 40` once `δ < 1/80` (`uniqA40_of_isVertexExpanding`).

**Parameters.** The hypothesis `IsLTZExpanding H H Δ₁ Δ₂ m₁ m₂ δ₁ δ₂` with `δ₁, δ₂ < 1/80`
gives `UniqA40 H W`, `UniqB40 H W` and `SingleShot.Key (hgpHX H H) (gen H) (stab H) 5 W` for
`W = min(m₁, m₂) + 1`, and `Z`-distance at least `W` (`key_of_isLTZExpanding`). The defect
`1/80` is what this route needs: `key40` asks for a unique-neighbour fraction above `39/40`, and
vertex expansion with defect `δ` guarantees only `1 - 2 δ`; at defect `δ = 1/20`, for instance,
the guaranteed fraction is `9/10`.

**The lift family.** The random lifts of `RandomLift.exists_isLTZExpanding` reach any defect
`δ < 1/6` once the base degrees are at least `2/δ`. With `δ < 1/80` they are inputs of the
single-shot memory theorem `HGPSSF.hgp_single_shot_memory` (`exists_lift_hgp_single_shot_memory`).
For the base graph `K_{400,200}` with `δ = 1/100` the hypergraph products have rate at least
`1/5` (`exists_lift_family_key`), the same rate as the lifts of `K_{80,40}` used with `δ = 1/20`.

**Scope restriction (`H₁ = H₂`):** the hypergraph-product layer of the single-shot engine
(`HGPSSF.key40`, `HGPSSF.gen`, `HGPSSF.stab`, the qubits `HGPSSF.Qb κ ι`) is stated for
`hgp H H` only, so this file is too; `IsLTZExpanding` itself allows `hgp H₁ H₂`.

Sources: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Lemma 18 and Theorem 1; A. Leverrier, J.-P. Tillich,
G. Zémor, *Quantum expander codes*, arXiv:1504.00822, §2 (left and right expansion) and
Proposition 3 (distance).

## Main statements

* `HGPSSF.uniqA40_of_isVertexExpanding`: vertex expansion with defect `δ < 1/80` gives
  `39/40`-unique-neighbour expansion.
* `HGPSSF.uniq40_of_isLTZExpanding`, `HGPSSF.key_of_isLTZExpanding`: the hypotheses of the
  single-shot engine for `hgp H H` from `IsLTZExpanding`.
* `HGPSSF.exists_lift_hgp_single_shot_memory`: a single-shot quantum memory on the hypergraph
  product of a random lift.
* `HGPSSF.exists_lift_family_key`: a family of lifts of `K_{400,200}` with rate at least `1/5`,
  distances growing linearly with the lift size, and `SingleShot.Key`.
-/

open Finset Matrix Relation SingleShot SingleShotPerc SmallSetFlip

namespace HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

omit [Fintype ι] in
/-- **Unique-neighbour expansion from vertex expansion** (LTZ, arXiv:1504.00822, §2). If every
bit has degree `Δ > 0` and every set of at most `m` bits has at least `(1 - δ) Δ |S|` checks,
with `δ < 1/80`, then some bit of every nonempty set of at most `m` bits has more than `39/40` of
its checks as unique neighbours. -/
theorem uniqA40_of_isVertexExpanding {Δ m : ℕ} {δ : ℝ} (hdeg : ∀ a, #(FlipDecoder.nbr H a) = Δ)
    (hΔ : 0 < Δ) (hexp : IsVertexExpanding H Δ m δ) (hδ : δ < 1 / 80) : UniqA40 H (m + 1) := by
  intro S hS hW
  by_contra h
  push Not at h
  have hU : 40 * #(FlipDecoder.uniq H S) ≤ 39 * (Δ * #S) := by
    have h1 : #(FlipDecoder.uniq H S) ≤ ∑ a ∈ S, #(uA H S a) :=
      (card_le_card (uniq_subset_biUnion S)).trans card_biUnion_le
    have h2 : ∑ a ∈ S, 40 * #(uA H S a) ≤ ∑ a ∈ S, 39 * Δ := by
      refine sum_le_sum fun a ha => ?_
      have := h a ha
      rwa [hdeg a] at this
    rw [← mul_sum, sum_const, smul_eq_mul] at h2
    nlinarith
  have h2 := FlipDecoder.two_mul_card_nbhd_le (H := H) S
  have hsum : ∑ q ∈ S, #(FlipDecoder.nbr H q) = Δ * #S := by
    rw [sum_congr rfl fun q _ => hdeg q, sum_const, smul_eq_mul, mul_comm]
  rw [hsum] at h2
  have h3 : (1 - δ) * Δ * #S ≤ (#(FlipDecoder.nbhd H S) : ℝ) := hexp S (by omega)
  have hU' : (40 : ℝ) * #(FlipDecoder.uniq H S) ≤ 39 * (Δ * #S) := by exact_mod_cast hU
  have h2' : (2 : ℝ) * #(FlipDecoder.nbhd H S) ≤ #(FlipDecoder.uniq H S) + Δ * #S := by
    exact_mod_cast h2
  have hpos : (0 : ℝ) < Δ * #S := by
    have : 0 < #S := card_pos.2 hS
    positivity
  nlinarith [mul_pos hpos (by linarith : (0 : ℝ) < 1 / 40 - 2 * δ)]

omit [Fintype κ] in
/-- **Unique-neighbour expansion of the checks from vertex expansion of the transpose**: the
statement of `uniqA40_of_isVertexExpanding` for `Hᵀ`. -/
theorem uniqB40_of_isVertexExpanding_transpose {Δ m : ℕ} {δ : ℝ}
    (hdeg : ∀ b, #(rn H b) = Δ) (hΔ : 0 < Δ) (hexp : IsVertexExpanding Hᵀ Δ m δ)
    (hδ : δ < 1 / 80) : UniqB40 H (m + 1) :=
  uniqB40_of_uniqA40_transpose (uniqA40_of_isVertexExpanding (H := Hᵀ) hdeg hΔ hexp hδ)

/-- **The unique-neighbour hypotheses of single-shot decoding from `IsLTZExpanding`**
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Lemma 18, from the expansion of LTZ,
arXiv:1504.00822, §2). If `H` satisfies `IsLTZExpanding H H Δ₁ Δ₂ m₁ m₂ δ₁ δ₂` with
`δ₁, δ₂ < 1/80`, its bits and checks have `39/40`-unique-neighbour expansion below
`min(m₁, m₂) + 1`. -/
theorem uniq40_of_isLTZExpanding {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ}
    (hL : IsLTZExpanding H H Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) (hδ₁ : δ₁ < 1 / 80) (hδ₂ : δ₂ < 1 / 80) :
    UniqA40 H (min m₁ m₂ + 1) ∧ UniqB40 H (min m₁ m₂ + 1) := by
  have hA := uniqA40_of_isVertexExpanding (fun a => hL.col_weight₁ a) hL.pos₁ hL.expand₁ hδ₁
  have hB := uniqB40_of_isVertexExpanding_transpose (fun b => hL.row_weight₂ b) hL.pos₂
    hL.expand₂ hδ₂
  exact ⟨fun S hS hW => hA S hS (by omega), fun T hT hW => hB T hT (by omega)⟩

/-- **The hypothesis `SingleShot.Key` of single-shot decoding from `IsLTZExpanding`**
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Lemma 18; LTZ, arXiv:1504.00822, §2 and
Proposition 3). If `IsLTZExpanding H H Δ₁ Δ₂ m₁ m₂ δ₁ δ₂` holds with `δ₁, δ₂ < 1/80`, then for
`W = min(m₁, m₂) + 1` every reduced vector of weight below `W` with nonzero syndrome contains a
good flip with `K = 5`, and the `Z`-distance of `hgp H H` is at least `W`. These are the
code hypotheses `hkey` and `hdist` of the engine theorems of
`FTQCLean/FT/ConstantOverhead/SingleShot/Memory.lean` and
`FTQCLean/FT/ConstantOverhead/SingleShot/NoisyMeasure.lean`. -/
theorem key_of_isLTZExpanding {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ}
    (hL : IsLTZExpanding H H Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) (hδ₁ : δ₁ < 1 / 80) (hδ₂ : δ₂ < 1 / 80) :
    Key (hgpHX H H) (gen H) (stab H) 5 (min m₁ m₂ + 1) ∧
      (CSSCode.hgp H H).ZDistGE (min m₁ m₂ + 1) := by
  obtain ⟨hA, hB⟩ := uniq40_of_isLTZExpanding hL hδ₁ hδ₂
  exact ⟨key40 hA hB, CSSCode.zDistGE_hgp_of_isLTZExpanding hL⟩

end HGPSSF

namespace HGPSSF

variable {P Q B : Type*} [Fintype P] [Fintype Q] [Fintype B] [DecidableEq P] [DecidableEq Q]
  [DecidableEq B]

-- The noise space `Fin T × (Qb ⊕ checks)` is a nested sum of products, whose decidable
-- equality instance exceeds the default instance size.
set_option synthInstance.maxSize 1024 in
/-- **A single-shot quantum memory on the hypergraph product of a random lift**
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1, with the lifts of
`RandomLift.exists_isLTZExpanding` as codes). Let `|P| = p ≥ |Q| = q`, `|B| = b`,
`2 ≤ d_L < q`, `2 ≤ d_R < p`, `d_L ≤ δ q`, `d_R ≤ δ p`, `δ < 1/80`, `8 p 3^q m ≤ b` and
`8 q 3^p m ≤ b`. Then some lift `H` of `K_{P,Q}` satisfies `IsLTZExpanding H H q p m m δ δ`,
`hgp H H` has at least `(p b - q b)²` logical qubits and both distances greater than `m`, and
the conclusion of `HGPSSF.hgp_single_shot_memory` holds with `W = m + 1` and degree bound
`D = p`: after `T` noisy rounds and a final perfect round a logical error has probability at
most `(T + 1) (|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`, `Δ_G = 4 p² + 3 p`. -/
theorem exists_lift_hgp_single_shot_memory {dL dR m : ℕ} {δ : ℝ} (hL : 2 ≤ dL)
    (hLq : dL < Fintype.card Q) (hR : 2 ≤ dR) (hRp : dR < Fintype.card P)
    (hb₁ : 8 * (Fintype.card P * 3 ^ Fintype.card Q) * m ≤ Fintype.card B)
    (hb₂ : 8 * (Fintype.card Q * 3 ^ Fintype.card P) * m ≤ Fintype.card B)
    (hδL : (dL : ℝ) ≤ δ * Fintype.card Q) (hδR : (dR : ℝ) ≤ δ * Fintype.card P)
    (hδ : δ < 1 / 80) (hQP : Fintype.card Q ≤ Fintype.card P) :
    ∃ H : Matrix (Q × B) (P × B) F2,
      IsLTZExpanding H H (Fintype.card Q) (Fintype.card P) m m δ δ ∧
      (Fintype.card (P × B) - Fintype.card (Q × B)) ^ 2 ≤
        (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (m + 1) ∧ (CSSCode.hgp H H).ZDistGE (m + 1) ∧
      Key (hgpHX H H) (gen H) (stab H) 5 (m + 1) ∧
      ∀ t T : ℕ, 1 ≤ t → (11 + 10 * Fintype.card P) * t ≤ m + 1 →
      ∀ (decS : ((Q × B) × (P × B) → F2) → ((Q × B) × (P × B) → F2) × (Qb (Q × B) (P × B) → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS σ)) →
      ∀ (w : Finset (Fin T × (Qb (Q × B) (P × B) ⊕ ((Q × B) × (P × B)))) → ℝ)
        (p : Fin T × (Qb (Q × B) (P × B) ⊕ ((Q × B) × (P × B))) → ℝ) (pQ pD q₀ q : ℝ),
        IsLocalStochastic w p → 0 ≤ pQ → 0 ≤ pD →
        (∀ s x, p (s, .inl x) ≤ pQ) → (∀ s k, p (s, .inr k) ≤ pD) →
        0 ≤ q₀ → q₀ ≤ 1 →
        2 * Real.exp 1 * ((Fintype.card P * (Fintype.card P + Fintype.card P) +
          Fintype.card P * (Fintype.card P + Fintype.card P) + Fintype.card P +
          (Fintype.card P + Fintype.card P) : ℕ) : ℝ) * q₀ < 1 →
        0 ≤ q → q ≤ 1 →
        2 * Real.exp 1 * ((Fintype.card P * (Fintype.card P + Fintype.card P) +
          Fintype.card P * (Fintype.card P + Fintype.card P) + Fintype.card P +
          (Fintype.card P + Fintype.card P) : ℕ) : ℝ) * q < 1 →
        Real.sqrt (2 * Real.exp 1 * q /
            (1 - 2 * Real.exp 1 * ((Fintype.card P * (Fintype.card P + Fintype.card P) +
              Fintype.card P * (Fintype.card P + Fintype.card P) + Fintype.card P +
              (Fintype.card P + Fintype.card P) : ℕ) : ℝ) * q)) +
          Real.sqrt pQ ≤ q₀ ^ (11 * (1 + Fintype.card P)) →
        Real.sqrt pD ≤ q₀ ^ (11 * (1 + Fintype.card P)) → Real.sqrt pD ≤ q ^ 101 →
        ∑ Φ with LogicalError (hgpHX H H) (stab H) decS Φ, w Φ ≤
          ((T : ℝ) + 1) * ((Fintype.card (Qb (Q × B) (P × B) ⊕ ((Q × B) × (P × B))) : ℝ) /
              (Real.exp 1 * ((Fintype.card P * (Fintype.card P + Fintype.card P) +
                Fintype.card P * (Fintype.card P + Fintype.card P) + Fintype.card P +
                (Fintype.card P + Fintype.card P) : ℕ) : ℝ)) *
            (2 * Real.exp 1 * ((Fintype.card P * (Fintype.card P + Fintype.card P) +
              Fintype.card P * (Fintype.card P + Fintype.card P) + Fintype.card P +
              (Fintype.card P + Fintype.card P) : ℕ) : ℝ) * q₀) ^ t /
            (1 - 2 * Real.exp 1 * ((Fintype.card P * (Fintype.card P + Fintype.card P) +
              Fintype.card P * (Fintype.card P + Fintype.card P) + Fintype.card P +
              (Fintype.card P + Fintype.card P) : ℕ) : ℝ) * q₀)) := by
  obtain ⟨H, hLTZ, hk⟩ := RandomLift.exists_isLTZExpanding hL hLq hR hRp hb₁ hb₂ hδL hδR
    (by linarith)
  obtain ⟨hkey, hdist⟩ := key_of_isLTZExpanding hLTZ hδ hδ
  rw [min_self] at hkey hdist
  have hdistX : (CSSCode.hgp H H).XDistGE (m + 1) := (CSSCode.zDistGE_hgp_iff H H _).1 hdist
  have hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ Fintype.card P := fun j =>
    (hLTZ.col_weight₁ j).le.trans hQP
  have hrn : ∀ i, #(rn H i) ≤ Fintype.card P := fun i => (hLTZ.row_weight₂ i).le
  refine ⟨H, hLTZ, CSSCode.sq_card_sub_le_numLogical_hgp_self H hk, hdistX, hdist, hkey,
    fun t T ht1 ht decS hdecS w p pQ pD q₀ q h hpQ0 hpD0 hpQ hpD hq₀0 hq₀1 hr₀ hq0 hq1 hr hρQ
      hρD hqD => ?_⟩
  have hdist' := hdist
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist'
  have hM : (1 + 2 * 5) * (1 + Fintype.card P) = 11 * (1 + Fintype.card P) := by ring
  have ht' : (1 + 2 * 5 * (Fintype.card P + 1)) * t ≤ m + 1 := by
    have : 1 + 2 * 5 * (Fintype.card P + 1) = 11 + 10 * Fintype.card P := by ring
    rw [this]; exact ht
  have hG1 : 1 ≤ Fintype.card P * (Fintype.card P + Fintype.card P) +
      Fintype.card P * (Fintype.card P + Fintype.card P) +
      Fintype.card P + (Fintype.card P + Fintype.card P) := by omega
  classical
  exact SingleShotPerc.single_shot_memory (K := 5) (Δ := Fintype.card P)
    (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist' hkey (card_nbr_hgpHX_le hcn hrn)
    ht' ht1 (card_neighborFinset_hgp_le hcn hrn) hG1 decS hdecS h hpQ0 hpD0 hpQ hpD hq₀0 hq₀1
    hr₀ hq0 hq1 hr (hM ▸ hρQ) (hM ▸ hρD) hqD

/-- The lift-size multiplier `8 (400 · 3^200 + 200 · 3^400)` of the family of lifts of
`K_{400,200}`: the `i`-th member is a lift of size `K (i + 1)`, large enough for the
first-moment bound of `RandomLift.exists_two_sided` with expansion up to size `i + 1`. -/
def liftK400 : ℕ := 8 * (400 * 3 ^ 200 + 200 * 3 ^ 400)

/-- **A constant-rate family of random lifts satisfying `SingleShot.Key`** (a counting,
first-moment existence proof; Fawzi–Grospellier–Leverrier, arXiv:1808.03821, §2 and Lemma 18).
For every `K ≥ 8 · 400 · 3^200` and `K ≥ 8 · 200 · 3^400` there are lifts `H i` of `K_{400,200}`
of size `b_i = K (i + 1)` (checks `Fin 200 × Fin b_i`, bits `Fin 400 × Fin b_i`) with
`IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1/100) (1/100)`, at least `40000 b_i²`
logical qubits out of `(400 b_i)² + (200 b_i)² = 200000 b_i²` (rate at least `1/5`), both
distances greater than `i + 1`, `39/40`-unique-neighbour expansion of bits and checks below
`i + 2`, and `SingleShot.Key (hgpHX (H i) (H i)) (gen (H i)) (stab (H i)) 5 (i + 2)`. Every
per-code theorem of `FTQCLean/FT/ConstantOverhead/HGP/Random.lean` therefore applies to `H i` with
`W = i + 2` and degree bound `D = 400`. -/
theorem exists_lift_family_key (K : ℕ) (hK₁ : 8 * (400 * 3 ^ 200) ≤ K)
    (hK₂ : 8 * (200 * 3 ^ 400) ≤ K) :
    ∃ H : ∀ i : ℕ, Matrix (Fin 200 × Fin (K * (i + 1))) (Fin 400 × Fin (K * (i + 1))) F2,
      (∀ i, IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1 / 100) (1 / 100)) ∧
      (∀ i, 40000 * (K * (i + 1)) ^ 2 ≤ (CSSCode.hgp (H i) (H i)).toStabCode.numLogical) ∧
      (∀ i, (CSSCode.hgp (H i) (H i)).XDistGE (i + 2) ∧
        (CSSCode.hgp (H i) (H i)).ZDistGE (i + 2)) ∧
      (∀ i, UniqA40 (H i) (i + 2) ∧ UniqB40 (H i) (i + 2)) ∧
      ∀ i, Key (hgpHX (H i) (H i)) (gen (H i)) (stab (H i)) 5 (i + 2) := by
  have h : ∀ i : ℕ, ∃ H : Matrix (Fin 200 × Fin (K * (i + 1))) (Fin 400 × Fin (K * (i + 1))) F2,
      IsLTZExpanding H H 200 400 (i + 1) (i + 1) (1 / 100) (1 / 100) ∧
      Fintype.card (Fin 400 × Fin (K * (i + 1))) ≤
        Module.finrank F2 (LinearCode.ofCheck H) + Fintype.card (Fin 200 × Fin (K * (i + 1))) := by
    intro i
    have hb₁ : 8 * (Fintype.card (Fin 400) * 3 ^ Fintype.card (Fin 200)) * (i + 1) ≤
        Fintype.card (Fin (K * (i + 1))) := by
      rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hK₁
    have hb₂ : 8 * (Fintype.card (Fin 200) * 3 ^ Fintype.card (Fin 400)) * (i + 1) ≤
        Fintype.card (Fin (K * (i + 1))) := by
      rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hK₂
    have hδL : ((2 : ℕ) : ℝ) ≤ 1 / 100 * Fintype.card (Fin 200) := by
      rw [Fintype.card_fin]
      norm_num
    have hδR : ((4 : ℕ) : ℝ) ≤ 1 / 100 * Fintype.card (Fin 400) := by
      rw [Fintype.card_fin]
      norm_num
    obtain ⟨H, hH, hk⟩ := RandomLift.exists_isLTZExpanding (P := Fin 400) (Q := Fin 200)
      (B := Fin (K * (i + 1))) (le_refl 2) (by rw [Fintype.card_fin]; norm_num)
      (by norm_num : 2 ≤ 4) (by rw [Fintype.card_fin]; norm_num) hb₁ hb₂ hδL hδR
      (by norm_num)
    rw [Fintype.card_fin, Fintype.card_fin] at hH
    exact ⟨H, hH, hk⟩
  choose H hH hk using h
  have hδ : (1 / 100 : ℝ) < 1 / 80 := by norm_num
  refine ⟨H, hH, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have h := CSSCode.sq_card_sub_le_numLogical_hgp_self (H i) (hk i)
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have h400 : 400 * (K * (i + 1)) - 200 * (K * (i + 1)) = 200 * (K * (i + 1)) := by omega
    rw [h400] at h
    calc 40000 * (K * (i + 1)) ^ 2 = (200 * (K * (i + 1))) ^ 2 := by ring
      _ ≤ _ := h
  · have hZ := (key_of_isLTZExpanding (hH i) hδ hδ).2
    rw [min_self] at hZ
    exact ⟨(CSSCode.zDistGE_hgp_iff (H i) (H i) _).1 hZ, hZ⟩
  · have hu := uniq40_of_isLTZExpanding (hH i) hδ hδ
    rwa [min_self] at hu
  · have hkey := (key_of_isLTZExpanding (hH i) hδ hδ).1
    rwa [min_self] at hkey

end HGPSSF

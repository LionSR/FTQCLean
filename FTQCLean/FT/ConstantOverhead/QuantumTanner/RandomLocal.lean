/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.QuantumTanner.Overhead
import FTQCLean.Classical.TensorCodes.RandomLocalCodesPE

/-!
# Quantum Tanner families from expanders alone

`QuantumTannerFamily` records two kinds of hypotheses: expansion of the Cayley graphs, and
properties of the local codes (four distances, robustness of both dual tensor codes and of their
puncturings, and local rates). The second kind is now a theorem
(`LinearCode.exists_good_localCodes`): if `64 ≤ D` and `32768 D³ ≤ s` (the family's own
condition), good local codes exist for every block. This file packages the remaining hypotheses as
`QuantumTannerExpanders` and builds a `QuantumTannerFamily` from them
(`QuantumTannerExpanders.toFamily`), choosing for each block a pair of local codes that a random
choice produces with probability at least `7 / 16`. The chosen codes are also
`1 / (2 s²)`-product-expanding, together with their duals (`LinearCode.exists_good_localCodes_pe`);
the single-shot decoders use this property.

So the constant-overhead theorem for quantum Tanner codes
(`QuantumTannerFamily.quantumTanner_constant_overhead`) now rests only on the existence of
left-right Cayley complexes: groups `G_m` of growing order, with jump ratio bounded by `γ`, and
symmetric generator sets `A_m`, `B_m` of a fixed size `Δ` with `s⁸ ≤ Δ ≤ 2 s⁸`, whose Cayley
graphs have all nontrivial eigenvalues in `[-λ, λ]` with `λ² ≤ 4 Δ`.

**The remaining hypothesis is exactly that of the paper.** Leverrier–Zémor (§3.2, recalling
Dinur–Evra–Livne–Lubotzky–Mozes, arXiv:2111.04808) take, for each odd prime power `q`, an
infinite family of left-right Cayley complexes over `G = PSL₂(q^i)` whose two Cayley graphs are
Ramanujan of degree `Δ = q + 1`. Ramanujan means `λ ≤ 2 √(Δ - 1)`, so `λ² ≤ 4 Δ`. The group
`PSL₂(q^i)` is simple, so the graphs are not bipartite and `-Δ` is not an eigenvalue. The orders
`|PSL₂(q^i)|` grow by a factor of about `q³` from one `i` to the next. The window `[s⁸, 2 s⁸]`
contains a degree `p + 1` with `p` an odd prime for every `s ≥ 2`
(`Nat.exists_odd_prime_succ_mem_pow_eight`), while `s⁸` itself is never such a degree
(`Nat.pow_eight_ne_succ_of_isPrimePow`); this is why the degree is not fixed to `s⁸`.

The existence of these complexes is not formalized. Their spectral bound is the Ramanujan
conjecture for the corresponding automorphic forms, proved by Deligne (and by Drinfeld over
function fields), which Mathlib does not have. The routes are discussed in
`docs/paper-gaps/lz22_expander_hypothesis.tex`.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, §4.3.
-/

open Finset LinearCode RobustComplex QuantumTanner

/-- **Expander data for quantum Tanner codes**: groups `G m` of growing order with generator sets
of size `Δ`, `s⁸ ≤ Δ ≤ 2 s⁸`, such that `‖L_A v‖ ≤ λ ‖v‖` and `‖R_B v‖ ≤ λ ‖v‖` on functions of
mean zero with `λ² ≤ 4 Δ` (Ramanujan Cayley graphs satisfy this), group orders growing by at
most a factor `γ`, and parameters with `64 ≤ D` and `32768 D³ ≤ s`. No hypothesis on local
codes. Leverrier–Zémor, §3.2, take the complexes of Dinur–Evra–Livne–Lubotzky–Mozes; their
existence is not formalized. -/
structure QuantumTannerExpanders where
  /-- The groups. -/
  G : ℕ → Type
  [instGroup : ∀ m, Group (G m)]
  [instFintype : ∀ m, Fintype (G m)]
  [instDecEq : ∀ m, DecidableEq (G m)]
  /-- The left generator sets. -/
  A : ∀ m, Finset (G m)
  /-- The right generator sets. -/
  B : ∀ m, Finset (G m)
  /-- The size parameter: `s⁸ ≤ Δ ≤ 2 s⁸`. -/
  s : ℕ
  /-- The degree `Δ = |A| = |B|`. -/
  Δ : ℕ
  /-- The inverse relative local distance. -/
  D : ℕ
  /-- The expansion constant. -/
  lam : ℝ
  hD64 : 64 ≤ D
  hs : 32768 * D ^ 3 ≤ s
  hΔ : s ^ 8 ≤ Δ
  hΔ' : Δ ≤ 2 * s ^ 8
  cardA : ∀ m, (A m).card = Δ
  cardB : ∀ m, (B m).card = Δ
  hlam : 0 ≤ lam
  hlamS : lam ^ 2 ≤ 4 * Δ
  spectralA : ∀ m (v : G m → ℝ), ∑ g, v g = 0 →
    ∑ g, leftOp (A m) v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2
  spectralB : ∀ m (v : G m → ℝ), ∑ g, v g = 0 →
    ∑ g, rightOp (B m) v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2
  card_tendsto : Filter.Tendsto (fun m => Fintype.card (G m)) Filter.atTop Filter.atTop
  /-- The jump ratio of the group orders. -/
  γ : ℝ
  hγ_ge : 1 ≤ γ
  jump_le : ∀ m, (Fintype.card (G (m + 1)) : ℝ) ≤ γ * Fintype.card (G m)

attribute [instance] QuantumTannerExpanders.instGroup QuantumTannerExpanders.instFintype
  QuantumTannerExpanders.instDecEq

namespace QuantumTannerExpanders

variable (E : QuantumTannerExpanders)

theorem hregime : QtRegime E.s E.D := qtRegime_of_le E.hD64 E.hs

theorem exists_local (m : ℕ) :
    ∃ (CA : LinearCode F2 (E.A m)) (CB : LinearCode F2 (E.B m)),
      GoodLocalCodesPE E.s E.D E.Δ CA CB :=
  exists_good_localCodes_pe E.hregime E.hΔ E.hΔ' (by rw [Fintype.card_coe, E.cardA])
    (by rw [Fintype.card_coe, E.cardB])

/-- The left local code of block `m`, chosen among the good ones. -/
noncomputable def CA (m : ℕ) : LinearCode F2 (E.A m) := (E.exists_local m).choose

/-- The right local code of block `m`, chosen among the good ones. -/
noncomputable def CB (m : ℕ) : LinearCode F2 (E.B m) := (E.exists_local m).choose_spec.choose

theorem spec (m : ℕ) : GoodLocalCodesPE E.s E.D E.Δ (E.CA m) (E.CB m) :=
  (E.exists_local m).choose_spec.choose_spec

/-- **Quantum Tanner families from expanders alone.** Expander data in the regime, with local
codes chosen among the good ones, form a `QuantumTannerFamily` with local distance
`dloc = Δ / D + 1`. The local dimensions differ by at least `Δ / 2`. -/
noncomputable def toFamily : QuantumTannerFamily where
  G := E.G
  A := E.A
  B := E.B
  CA := E.CA
  CB := E.CB
  s := E.s
  Δ := E.Δ
  D := E.D
  dloc := qtDloc E.Δ E.D
  lam := E.lam
  hD := by have := E.hregime.1; omega
  hs := E.hs
  hΔ := E.hΔ
  hΔ' := E.hΔ'
  hd := le_mul_qtDloc _ _ E.hregime.D_pos
  cardA := E.cardA
  cardB := E.cardB
  hlam := E.hlam
  hlamS := E.hlamS
  spectralA := E.spectralA
  spectralB := E.spectralB
  hdA m := (E.spec m).distA
  hdB m := (E.spec m).distB
  hdA' m := (E.spec m).distA'
  hdB' m := (E.spec m).distB'
  hrob m := (E.spec m).rob
  hrob' m := (E.spec m).rob'
  hpunct m := (E.spec m).punct
  hpunct' m := (E.spec m).punct'
  hrank m := (E.spec m).rank
  gap := (E.Δ + 1) / 2
  hgap_pos := by
    have : 0 < E.s ^ 8 := pow_pos (by have := E.hregime.s_ge; omega) 8
    have := E.hΔ
    omega
  hgap m := by have := (E.spec m).rank_gap; omega
  card_tendsto := E.card_tendsto
  γ := E.γ
  hγ_ge := E.hγ_ge
  jump_le := E.jump_le

@[simp] theorem toFamily_s : E.toFamily.s = E.s := rfl

@[simp] theorem toFamily_Δ : E.toFamily.Δ = E.Δ := rfl

@[simp] theorem toFamily_D : E.toFamily.D = E.D := rfl

/-- **The rate of the family is at least `1 / 4`**: `|G| Δ² ≤ 4 k`. -/
theorem blockLen_le_four_mul_numLogical (m : ℕ) :
    Fintype.card (E.G m) * E.Δ ^ 2 ≤ 4 * (E.toFamily.qcode m).toStabCode.numLogical := by
  have hgap : E.Δ ≤ 2 * E.toFamily.gap := by change E.Δ ≤ 2 * ((E.Δ + 1) / 2); omega
  calc Fintype.card (E.G m) * E.Δ ^ 2
      ≤ Fintype.card (E.G m) * (2 * E.toFamily.gap) ^ 2 := by gcongr
    _ = 4 * (Fintype.card (E.G m) * E.toFamily.gap ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 (E.toFamily.card_mul_gap_sq_le_numLogical m)

@[simp] theorem toFamily_G : E.toFamily.G = E.G := rfl

/-- **Constant-overhead fault tolerance from expanders alone.** Below a positive threshold,
quantum Tanner codes built from expander data, with random local codes, run polynomial-depth
circuits at spatial overhead `8 κ` under circuit noise with hook errors. -/
theorem constant_overhead (T S : ℕ) {κ : ℕ} {p A β ε : ℝ} (hp0 : 0 ≤ p)
    (hp : p < E.toFamily.toCSSLDPCFamily.cssThreshold S) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧ ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, (E.toFamily.qcode m).toStabCode.numLogical ≤ W ∧
        ((E.toFamily.toCSSLDPCFamily.spacetimeFamily T).physQubits κ m W : ℝ) ≤
          (8 * (κ : ℝ)) * (W : ℝ) ∧
        (E.toFamily.toCSSLDPCFamily.spacetimeFamily T).totalFail m W D
          (ConstantOverheadCSS.spRate (ConstantOverheadCSS.secK (E.Δ ^ 2) (2 * E.Δ ^ 2) S)
            (2 * ConstantOverheadCSS.secM (E.Δ ^ 2) (2 * E.Δ ^ 2)) p) ≤ ε := by
  obtain ⟨W₀, hW₀, h⟩ := E.toFamily.quantumTanner_constant_overhead T S (κ := κ) hp0 hp hA hβ hε
  refine ⟨W₀, hW₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hphys, hfail⟩ := h W D hW hD
  refine ⟨m, hk, hphys.trans ?_, hfail⟩
  have hg : (0 : ℝ) < E.toFamily.gap := by exact_mod_cast E.toFamily.hgap_pos
  have hgap : (E.Δ : ℝ) ≤ 2 * E.toFamily.gap := by
    have : E.Δ ≤ 2 * E.toFamily.gap := by change E.Δ ≤ 2 * ((E.Δ + 1) / 2); omega
    exact_mod_cast this
  have h2 : ((E.toFamily.Δ : ℝ) / E.toFamily.gap) ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hg).2 hgap) 2
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg W)
  linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * κ)]

end QuantumTannerExpanders

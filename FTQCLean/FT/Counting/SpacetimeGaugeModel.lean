/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricTimeBoundaryThreshold
import FTQCLean.Codes.Quantum.ToricHamiltonian

/-!
# The posterior of a class of spacetime chains is a random-plaquette gauge partition function

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §4.4 ("Derivation of the model"): with
independent qubit errors (rate `p`) and measurement errors (rate `q`), the probability of the
class of error chains `E'` that differ from `E` by the boundary of a set of plaquettes of the
spacetime lattice is, up to an `E`-independent factor, the partition function of the
three-dimensional random-plaquette `ℤ₂` gauge model on the Nishimori line: gauge variables
`U_P = (-1)^{σ_P}` on the plaquettes, one term per link `ℓ` with the random coupling
`J_ℓ = (-1)^{E_ℓ}` times the product of the `U_P` over the plaquettes containing `ℓ`, and
`e^{-2 β_ℓ} = p_ℓ / (1 - p_ℓ)`.

* `sum_chainProb_eq_gaugePartition`: **the generic identity.** For any finite set of links
  with independent rates `0 < r_ℓ < 1` and any family of plaquettes (incidence vectors), the sum
  over the plaquette configurations `σ` of the probability of `E + ∂σ` is
  `∏_ℓ √(r_ℓ (1 - r_ℓ))` times the gauge partition function `gaugePartition`.
* `neg_one_pow_plaqBoundary`: the term of a link is `J_ℓ ∏_{P ∋ ℓ} U_P`.
* `cosetProb_eq_gaugePartition`: the probability of the class `E + im ∂` is that sum divided by
  the number of plaquette configurations with no boundary.
* `Toric.TimeBoundary.plaq`, `Toric.TimeBoundary.sum_plaq_edgeMark`: the instance. The
  plaquettes of the spacetime lattice of the toric code (`Toric.TimeBoundary`): a face of the
  lattice in one round, and an edge of the lattice between two consecutive rounds (two data
  links and two readout flips). Every plaquette is closed in the decoding graph: adding its
  boundary changes no detector and no time boundary.
-/

open Finset

namespace SpacetimeGauge

variable {ι P : Type*} [Fintype P] [DecidableEq P]

/-- The boundary of a configuration `σ` of plaquettes with incidence vectors `plaq`. -/
def plaqBoundary (plaq : P → ι → F2) (σ : P → F2) : ι → F2 := ∑ P, σ P • plaq P

omit [DecidableEq P] in
theorem plaqBoundary_add (plaq : P → ι → F2) (σ τ : P → F2) :
    plaqBoundary plaq (σ + τ) = plaqBoundary plaq σ + plaqBoundary plaq τ := by
  simp [plaqBoundary, add_smul, sum_add_distrib]

/-- The plaquette boundary as an additive map. -/
def plaqBoundaryHom (plaq : P → ι → F2) : (P → F2) →+ (ι → F2) where
  toFun := plaqBoundary plaq
  map_zero' := by simp [plaqBoundary]
  map_add' := plaqBoundary_add plaq

/-- The probability of the chain `e` when each link fails independently with rate `r`. -/
noncomputable def chainProb [Fintype ι] (r : ι → ℝ) (e : ι → F2) : ℝ :=
  ∏ i, if e i = 1 then r i else 1 - r i

/-- **The random-plaquette gauge model.** Gauge variables `(-1)^{σ_P}` on the plaquettes; the
link `ℓ` contributes `β_ℓ (-1)^{e_ℓ + (∂σ)_ℓ} = β_ℓ J_ℓ ∏_{P ∋ ℓ} U_P` to the exponent. -/
noncomputable def gaugePartition [Fintype ι] (plaq : P → ι → F2) (β : ι → ℝ) (e : ι → F2) : ℝ :=
  ∑ σ : P → F2, Real.exp (∑ i, β i * (-1 : ℝ) ^ (e i + plaqBoundary plaq σ i).val)

omit [Fintype P] [DecidableEq P] in
private theorem neg_one_pow_add_val (a b : F2) :
    (-1 : ℝ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 by decide, show (1 : F2).val = 1 from rfl]

omit [DecidableEq P] in
/-- The term of a link is the coupling `J_ℓ = (-1)^{e_ℓ}` times the product of the gauge
variables of the plaquettes containing it (DKLP §4.4). -/
theorem neg_one_pow_plaqBoundary (plaq : P → ι → F2) (σ : P → F2) (e : ι → F2) (i : ι) :
    (-1 : ℝ) ^ (e i + plaqBoundary plaq σ i).val =
      (-1) ^ (e i).val * ∏ P, (-1 : ℝ) ^ (σ P * plaq P i).val := by
  classical
  rw [neg_one_pow_add_val]
  congr 1
  simp only [plaqBoundary, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  induction (univ : Finset P) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [sum_insert hx, prod_insert hx, neg_one_pow_add_val, ih]

omit [Fintype P] [DecidableEq P] in
/-- The weight of one link is `√(r (1-r)) e^{β J}` on the Nishimori line. -/
private theorem link_weight {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (x : F2) :
    (if x = 1 then r else 1 - r) =
      Real.sqrt (r * (1 - r)) * Real.exp (Toric.nishimoriBeta r * (-1 : ℝ) ^ x.val) := by
  have hq : 0 < 1 - r := by linarith
  have hs : Real.sqrt (r * (1 - r)) ^ 2 = r * (1 - r) := Real.sq_sqrt (by positivity)
  have he : Real.exp (Toric.nishimoriBeta r) ^ 2 = (1 - r) / r := by
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * Toric.nishimoriBeta r =
      Real.log ((1 - r) / r) by rw [Toric.nishimoriBeta]; push_cast; ring,
      Real.exp_log (div_pos hq hr0)]
  have hpos : 0 < Real.exp (Toric.nishimoriBeta r) := Real.exp_pos _
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · simp only [show (0 : F2) ≠ 1 from by decide, ite_false, ZMod.val_zero, pow_zero, mul_one]
    refine (pow_left_inj₀ hq.le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, hs, he]
    field_simp
  · simp only [ite_true, show (1 : F2).val = 1 from rfl, pow_one, mul_neg, mul_one,
      Real.exp_neg]
    refine (pow_left_inj₀ hr0.le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, inv_pow, hs, he]
    field_simp

omit [Fintype P] [DecidableEq P] in
theorem chainProb_eq [Fintype ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (c : ι → F2) :
    chainProb r c = (∏ i, Real.sqrt (r i * (1 - r i))) *
      Real.exp (∑ i, Toric.nishimoriBeta (r i) * (-1 : ℝ) ^ (c i).val) := by
  rw [chainProb, Finset.prod_congr rfl fun i _ => link_weight (hr0 i) (hr1 i) (c i),
    Finset.prod_mul_distrib, Real.exp_sum]

/-- **The posterior of a class of spacetime chains is a gauge partition function** (DKLP §4.4).
Summing the probability of `e + ∂σ` over all plaquette configurations `σ` gives
`∏_ℓ √(r_ℓ (1 - r_ℓ))` times the random-plaquette gauge partition function with couplings
`(-1)^{e_ℓ}` on the Nishimori line `e^{-2 β_ℓ} = r_ℓ / (1 - r_ℓ)`. -/
theorem sum_chainProb_eq_gaugePartition [Fintype ι] (plaq : P → ι → F2) {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (e : ι → F2) :
    ∑ σ : P → F2, chainProb r (e + plaqBoundary plaq σ) =
      (∏ i, Real.sqrt (r i * (1 - r i))) *
        gaugePartition plaq (fun i => Toric.nishimoriBeta (r i)) e := by
  rw [gaugePartition, Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [chainProb_eq hr0 hr1]
  rfl

omit [Fintype P] [DecidableEq P] in
/-- Summing a function over the image of an additive map counts each value `|ker|` times. -/
theorem sum_comp_addMonoidHom {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A]
    [Fintype B] [DecidableEq B] (f : A →+ B) (g : B → ℝ) :
    ∑ a, g (f a) = (univ.filter fun a => f a = 0).card * ∑ b with ∃ a, f a = b, g b := by
  classical
  have fiber (b : B) (hb : ∃ a, f a = b) :
      (univ.filter fun a => f a = b).card = (univ.filter fun a => f a = 0).card := by
    obtain ⟨a₀, rfl⟩ := hb
    refine card_bij (fun a _ => a - a₀) (fun a ha => ?_) (fun a _ a' _ h => sub_left_inj.mp h)
      fun a ha => ⟨a + a₀, ?_, by simp⟩
    · simp only [mem_filter, mem_univ, true_and] at ha ⊢
      rw [map_sub, ha, sub_self]
    · simp only [mem_filter, mem_univ, true_and] at ha ⊢
      rw [map_add, ha, zero_add]
  calc ∑ a, g (f a) = ∑ b, ∑ a with f a = b, g b := by
        rw [← sum_fiberwise univ f (fun a => g (f a))]
        refine sum_congr rfl fun b _ => sum_congr rfl fun a ha => ?_
        rw [(mem_filter.mp ha).2]
    _ = ∑ b, if ∃ a, f a = b then ((univ.filter fun a => f a = 0).card : ℝ) * g b else 0 := by
        refine sum_congr rfl fun b _ => ?_
        rw [sum_const, nsmul_eq_mul]
        split_ifs with hb
        · rw [fiber b hb]
        · have : univ.filter (fun a => f a = b) = ∅ :=
            filter_eq_empty_iff.mpr fun a _ h => hb ⟨a, h⟩
          rw [this]
          simp
    _ = _ := by rw [← sum_filter, mul_sum]

/-- **The probability of a class of chains** (DKLP §4.4). The probability that the chain lies in
`e + im ∂` is `∏_ℓ √(r_ℓ (1 - r_ℓ))` times the gauge partition function, divided by the number
of plaquette configurations with no boundary. -/
theorem cosetProb_eq_gaugePartition [Fintype ι] [DecidableEq ι] (plaq : P → ι → F2) {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (e : ι → F2) :
    ∑ c with (∃ σ, plaqBoundary plaq σ = c), chainProb r (e + c) =
      (∏ i, Real.sqrt (r i * (1 - r i))) *
        gaugePartition plaq (fun i => Toric.nishimoriBeta (r i)) e /
        (univ.filter fun σ : P → F2 => plaqBoundary plaq σ = 0).card := by
  classical
  have key := sum_comp_addMonoidHom (plaqBoundaryHom plaq) (fun c => chainProb r (e + c))
  have hk : (0 : ℝ) < (univ.filter fun σ : P → F2 => plaqBoundary plaq σ = 0).card := by
    exact_mod_cast card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by simp [plaqBoundary]⟩⟩
  rw [← sum_chainProb_eq_gaugePartition plaq hr0 hr1 e, eq_div_iff hk.ne']
  rw [mul_comm]
  exact key.symm

end SpacetimeGauge

namespace Toric.TimeBoundary

open LabelledCycles SpacetimeGauge

variable {L T : ℕ}

/-- The plaquettes of the spacetime lattice (DKLP §4.4): a face of the lattice in round `t`, or
an edge of the lattice between the rounds `t` and `t + 1`. -/
abbrev Plaq (L T : ℕ) := (Fin (T + 1) × Site L) ⊕ (Fin T × Edge L)

/-- The links of a plaquette. A face in round `t` has the four data links around it; an edge
`q` between the rounds `t` and `t + 1` has the data links `q` in both rounds and the readout
flips at the two ends of `q` in round `t`. -/
def plaq : Plaq L T → Loc L T → F2
  | .inl (t, f) => fun i => match i with
    | .inl (s, q) => if s = t then faceBoundary (Pi.single f 1) q else 0
    | .inr _ => 0
  | .inr (t, q) => Pi.single (.inl (t.castSucc, q)) 1 + Pi.single (.inl (t.succ, q)) 1 +
      Pi.single (.inr (.inl (t.castSucc, (spEnds q).1))) 1 +
      Pi.single (.inr (.inl (t.castSucc, (spEnds q).2))) 1

private theorem sum_single_smul {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    [Module F2 M] (j : α) (g : α → M) : ∑ i, (Pi.single j (1 : F2) : α → F2) i • g i = g j := by
  rw [sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

private theorem edgeMark_data (s : Fin (T + 1)) (q : Edge L) (k : Fin (T + 3)) (v : Site L) :
    edgeMark ends (.inl (s, q) : Loc L T) (k, v) =
      if k = lay s then EndpointPairing.mark (spEnds q).1 (spEnds q).2 v else 0 := by
  by_cases hk : k = lay s
  · subst hk
    simp [edgeMark, ends, EndpointPairing.mark, Pi.single_apply]
  · simp [edgeMark, ends, EndpointPairing.mark, hk]

/-- **Every plaquette is closed** in the decoding graph of `Toric.TimeBoundary`: its links meet
every vertex, detectors and time boundaries alike, an even number of times. Adding the
boundary of a plaquette configuration therefore changes no detector (DKLP §4.4: chains that
differ by the boundary of a set of plaquettes are equivalent). -/
theorem sum_plaq_edgeMark (hL : 2 ≤ L) (P : Plaq L T) :
    ∑ i, plaq P i • edgeMark ends i = 0 := by
  rcases P with ⟨t, f⟩ | ⟨t, q⟩
  · funext x
    obtain ⟨k, v⟩ := x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [plaq, zero_mul, sum_const_zero, add_zero, ite_mul, edgeMark_data]
    rw [Finset.sum_eq_single t (fun x _ hx => by simp [hx]) (by simp)]
    simp only [↓reduceIte]
    by_cases hk : k = lay t
    · simp only [hk, ↓reduceIte]
      have hb := congrFun (boundary_faceBoundary hL (Pi.single f 1)) v
      rw [Pi.zero_apply] at hb
      have lin : ∀ x : Edge L → F2, boundary x v = ∑ q, x q * boundary (Pi.single q 1) v := by
        intro x
        conv_lhs => rw [← Finset.univ_sum_single x]
        rw [map_sum, Finset.sum_apply]
        refine sum_congr rfl fun q _ => ?_
        have hs : Pi.single q (x q) = x q • (Pi.single q (1 : F2) : Edge L → F2) := by
          ext j
          by_cases hj : j = q
          · subst hj
            simp
          · simp [hj]
        rw [hs, map_smul, Pi.smul_apply, smul_eq_mul]
      rw [← hb, lin]
      refine sum_congr rfl fun q _ => ?_
      rw [boundary_single]
    · simp [hk]
  · have hlay : (⟨(t.castSucc : ℕ) + 2, by omega⟩ : Fin (T + 3)) = lay t.succ :=
      Fin.ext (by simp [lay])
    have hP : plaq (.inr (t, q)) = Pi.single (.inl (t.castSucc, q)) 1 +
        Pi.single (.inl (t.succ, q)) 1 + Pi.single (.inr (.inl (t.castSucc, (spEnds q).1))) 1 +
        Pi.single (.inr (.inl (t.castSucc, (spEnds q).2))) (1 : F2) := rfl
    rw [hP]
    simp only [Pi.add_apply, add_smul, sum_add_distrib, sum_single_smul]
    simp only [edgeMark, ends, EndpointPairing.mark]
    rw [hlay]
    funext x
    simp only [Pi.add_apply, Pi.single_apply, Pi.zero_apply]
    split_ifs <;> rfl

/-- **The 3D gauge model of the toric memory** (DKLP §4.4). With independent errors of rate
`r_ℓ` on the links of the spacetime lattice of `Toric.TimeBoundary` (data errors, readout flips,
errors of the reference record), the sum over the plaquette configurations `σ` of the
probability of `e + ∂σ` is `∏_ℓ √(r_ℓ (1 - r_ℓ))` times the random-plaquette gauge partition
function with couplings `(-1)^{e_ℓ}` on the Nishimori line. Divided by the number of plaquette
configurations with no boundary, this is the probability of the class of `e`
(`SpacetimeGauge.cosetProb_eq_gaugePartition`). -/
theorem sum_chainProb_eq_gaugePartition_toric {r : Loc L T → ℝ} (hr0 : ∀ i, 0 < r i)
    (hr1 : ∀ i, r i < 1) (e : Loc L T → F2) :
    ∑ σ : Plaq L T → F2, chainProb r (e + plaqBoundary plaq σ) =
      (∏ i, Real.sqrt (r i * (1 - r i))) *
        gaugePartition plaq (fun i => Toric.nishimoriBeta (r i)) e :=
  sum_chainProb_eq_gaugePartition plaq hr0 hr1 e

end Toric.TimeBoundary

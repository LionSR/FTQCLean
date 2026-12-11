/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SuppressionBounds
import FTQCLean.FT.Noise.LocalStochastic
import FTQCLean.Stabilizer.BaconShorExtraction

/-!
# Robust suppression: Eulerian decoupling, mitigation costs, Bacon–Shor gauge rounds

Complements to Gottesman's Sections 18.3, 18.5 and 18.6 (Chapter 18 of the 2026 draft).

**Eulerian dynamical decoupling** (Viola–Knill 2003). Real pulses have finite width and errors.
A pulse sequence is modelled with imperfect pulses `p_λ e^{-iw F_λ}`, the error `F_λ` an
arbitrary system–bath operator depending only on the generator `λ`
(`EulerianDecoupling.pulsedEvolution`). In the toggling frame the evolution is
`u_K e^{∑_k u_k⋆ (-iw F_{λ_k} - iτ H) u_k}` to first order
(`EulerianDecoupling.norm_pulsedEvolution_sub_le`). When the pulse labels trace an Eulerian cycle
of the Cayley graph of a decoupling group (`EulerianDecoupling.IsEulerianCycle`), every
(frame, generator) pair occurs once, so the first-order exponent is the twirl of `H` plus the
twirls of all the pulse errors (`EulerianDecoupling.sum_frameList_eulerian`,
`EulerianDecoupling.eulerian_decoupling`): **pulse errors are decoupled together with the bath
coupling**. For one qubit, the sequence `X Z X Z Z X Z X` on the Cayley graph of the Pauli group
modulo phases decouples an arbitrary bath and arbitrary pulse errors to first order
(`EulerianDecoupling.eulerXZ_decouples`).

**The depth cost of probabilistic error cancellation.** The inverse of `L` layers of
depolarizing noise is the inverse depolarizing map of parameter `p_L` with `1 - 4p_L/3 =
(1 - 4p/3)^L` (`ErrorMitigation.depolInverseMap_pow_eq`); its diamond norm is
`(3 - λ^L)/(2λ^L)`, `λ = 1 - 4p/3` (`ErrorMitigation.diamondNorm_depolInverseMap_pow`); so every
quasi-probability decomposition costs `γ ≥ λ^{-L}` and the sample count grows like `λ^{-2L}`
(`ErrorMitigation.pec_depth_lower_bound`): exponential in the depth for every `p > 0`.

**Virtual distillation** (Huggins et al.; Koczor). For a state `ρ ≥ 0` with a unique largest
eigenvalue, `tr(ρ^M O)/tr(ρ^M)` converges, exponentially in `M`, to the expectation of `O` in
the dominant eigenvector (`ErrorMitigation.norm_virtualDistillation_sub_le`,
`ErrorMitigation.tendsto_virtualDistillation`); the two-copy estimator is measured by the swap
trick (`ErrorMitigation.virtualDistillation_two_copies`).

**Bacon–Shor gauge measurement** (Aliferis–Cross 2007). Under local stochastic noise of rate `p`
on the `4K` locations of a round of `K` weight-2 gauge checks, the round leaves an error outside
the set corrected by the Bacon–Shor code with probability at most `(4K choose 2) p²`
(`BaconShorExtraction.roundFails_prob_le`), below `p` when `(4K choose 2) p < 1`
(`BaconShorExtraction.roundFails_prob_lt`); for the `3 × 3` code, `1128 p²`
(`BaconShorExtraction.bs3_roundFails_prob_le`).

## What is not proved

Uhrig decoupling and its optimality; dynamical decoupling combined with error correction; the
exRec analysis (ECRP/ECCP) of Bacon–Shor and a concatenated threshold (only one round of
syndrome extraction with fault-free decoding is treated, and only the data error is tracked, not
the reliability of the reported syndrome); error mitigation beyond PEC lower bounds and virtual
distillation (general strategies).

## References

* L. Viola, E. Knill, *Robust dynamical decoupling of quantum systems with bounded controls*,
  Phys. Rev. Lett. 90, 037901 (2003).
* K. Temme, S. Bravyi, J. M. Gambetta, *Error mitigation for short-depth quantum circuits*, Phys.
  Rev. Lett. 119, 180509 (2017); R. Takagi, S. Endo, S. Minagawa, M. Gu, *Fundamental limits of
  quantum error mitigation*, npj Quantum Inf. 8, 114 (2022).
* W. J. Huggins et al., *Virtual distillation for quantum error mitigation*, Phys. Rev. X 11,
  041036 (2021); B. Koczor, *Exponential error suppression for near-term quantum devices*, Phys.
  Rev. X 11, 031057 (2021).
* P. Aliferis, A. W. Cross, *Subsystem fault tolerance with the Bacon–Shor code*, Phys. Rev.
  Lett. 98, 220502 (2007).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 18.3, 18.5,
  18.6 (draft of 2026).
-/

open Matrix
open NormedSpace (exp)

namespace EulerianDecoupling

open DynamicalDecoupling

/-! ### Imperfect pulses and the toggling frame -/

section Abstract

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
  [StarRing 𝔸] [CStarRing 𝔸]
variable {Λ : Type*}

/-- The evolution of a pulse sequence with imperfect pulses. The list `l = [λ_1, …, λ_K]` is
the sequence of pulse labels in time order; each step is a free evolution `e^{-iτH}` for the
time `τ` followed by the real pulse `λ`, whose propagator is the ideal pulse `p_λ` times an
error `e^{-iw F_λ}` (`w` the pulse width, `F_λ` an arbitrary system–bath operator depending
only on the label: finite width, control errors, the free Hamiltonian acting during the
pulse). The first pulse of the list acts first, so it is the rightmost factor. -/
noncomputable def pulsedEvolution (p : Λ → unitary 𝔸) (F : Λ → 𝔸) (H : 𝔸) (τ w : ℝ) :
    List Λ → 𝔸
  | [] => 1
  | a :: l => pulsedEvolution p F H τ w l *
      ((p a : 𝔸) * freeEvolution (F a) w * freeEvolution H τ)

/-- The frame after the ideal pulses of `l`, starting from the frame `u`. -/
def frameAfter (p : Λ → unitary 𝔸) : List Λ → unitary 𝔸 → unitary 𝔸
  | [], u => u
  | a :: l, u => frameAfter p l (p a * u)

/-- The toggling frames: the pairs `(u_k, λ_k)` of the frame before the step `k` and the label
of its pulse. -/
def frameList (p : Λ → unitary 𝔸) : List Λ → unitary 𝔸 → List (unitary 𝔸 × Λ)
  | [], _ => []
  | a :: l, u => (u, a) :: frameList p l (p a * u)

/-- The exponents of the toggling-frame evolution, in product order. -/
noncomputable def expList (p : Λ → unitary 𝔸) (F : Λ → 𝔸) (H : 𝔸) (τ w : ℝ) :
    List Λ → unitary 𝔸 → List 𝔸
  | [], _ => []
  | a :: l, u => expList p F H τ w l (p a * u) ++
      [star (u : 𝔸) * ((-(Complex.I * w)) • F a) * u,
        star (u : 𝔸) * ((-(Complex.I * τ)) • H) * u]

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] [NormedAlgebra ℂ 𝔸] in
theorem unitary_mul_star_self (u : unitary 𝔸) : (u : 𝔸) * star (u : 𝔸) = 1 :=
  Unitary.mul_star_self_of_mem u.property

omit [NormOneClass 𝔸] [CStarRing 𝔸] in
/-- **The toggling frame of an imperfect pulse sequence**: `E_l u = u_K ∏ e^{x}` over the
exponents `x` of `expList`, where `u_K` is the frame after all ideal pulses. -/
theorem pulsedEvolution_mul_eq (p : Λ → unitary 𝔸) (F : Λ → 𝔸) (H : 𝔸) (τ w : ℝ) :
    ∀ (l : List Λ) (u : unitary 𝔸), pulsedEvolution p F H τ w l * u =
      (frameAfter p l u : 𝔸) * ((expList p F H τ w l u).map exp).prod
  | [], u => by simp [pulsedEvolution, frameAfter, expList]
  | a :: l, u => by
    have ih := pulsedEvolution_mul_eq p F H τ w l (p a * u)
    simp only [pulsedEvolution, frameAfter, expList, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← star_mul_exp_mul, ← star_mul_exp_mul,
      ← mul_assoc ((frameAfter p l (p a * u) : unitary 𝔸) : 𝔸), ← ih]
    have hU := unitary_mul_star_self u
    simp only [Submonoid.coe_mul, freeEvolution]
    set U := (u : 𝔸)
    set P := (p a : 𝔸)
    calc pulsedEvolution p F H τ w l * (P * exp ((-(Complex.I * w)) • F a) *
          exp ((-(Complex.I * τ)) • H)) * U =
        pulsedEvolution p F H τ w l * (P * (U * star U) * exp ((-(Complex.I * w)) • F a) *
          (U * star U) * exp ((-(Complex.I * τ)) • H) * U) := by
          rw [hU, mul_one, mul_one]
          simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
theorem sum_expList (p : Λ → unitary 𝔸) (F : Λ → 𝔸) (H : 𝔸) (τ w : ℝ) :
    ∀ (l : List Λ) (u : unitary 𝔸), (expList p F H τ w l u).sum =
      ((frameList p l u).map fun q ↦ star (q.1 : 𝔸) *
        ((-(Complex.I * w)) • F q.2 + (-(Complex.I * τ)) • H) * q.1).sum
  | [], _ => rfl
  | a :: l, u => by
    simp only [expList, frameList, List.sum_append, List.map_cons, List.sum_cons, List.sum_nil,
      add_zero, sum_expList p F H τ w l (p a * u), mul_add, add_mul]
    abel

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] in
theorem sum_norm_expList (p : Λ → unitary 𝔸) (F : Λ → 𝔸) (H : 𝔸) (τ w : ℝ) :
    ∀ (l : List Λ) (u : unitary 𝔸), ((expList p F H τ w l u).map norm).sum =
      (l.map fun a ↦ |w| * ‖F a‖ + |τ| * ‖H‖).sum
  | [], _ => rfl
  | a :: l, u => by
    simp only [expList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, sum_norm_expList p F H τ w l (p a * u),
      norm_star_mul_mul, norm_smul, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_mul]
    ring

/-- **Imperfect pulses to first order.** The evolution of a sequence of `K` imperfect pulses is
`u_K e^{∑_k u_k⋆ (-iw F_{λ_k} - iτ H) u_k}` up to `2 (e^S - 1 - S)` with
`S = ∑_k (|w| ‖F_{λ_k}‖ + |τ| ‖H‖)`, where `u_k` is the frame before the step `k` and `u_K` the
final frame. -/
theorem norm_pulsedEvolution_sub_le (p : Λ → unitary 𝔸) (F : Λ → 𝔸) (H : 𝔸) (τ w : ℝ)
    (l : List Λ) :
    ‖pulsedEvolution p F H τ w l - (frameAfter p l 1 : 𝔸) *
        exp ((frameList p l 1).map fun q ↦ star (q.1 : 𝔸) *
          ((-(Complex.I * w)) • F q.2 + (-(Complex.I * τ)) • H) * q.1).sum‖ ≤
      2 * (Real.exp (l.map fun a ↦ |w| * ‖F a‖ + |τ| * ‖H‖).sum - 1 -
        (l.map fun a ↦ |w| * ‖F a‖ + |τ| * ‖H‖).sum) := by
  have h := pulsedEvolution_mul_eq p F H τ w l 1
  rw [OneMemClass.coe_one, mul_one] at h
  rw [h, ← mul_sub, CStarRing.norm_mem_unitary_mul _ (frameAfter p l 1).property, ← sum_expList,
    ← sum_norm_expList p F H τ w l 1]
  exact norm_prod_exp_sub_exp_sum_le _

/-! ### Eulerian cycles on a Cayley graph -/

variable {G : Type*} [Fintype G] [Fintype Λ]

/-- The edges `(g_k, λ_k)` used by a walk on the Cayley graph with the steps `next`. -/
def walkPairs (next : Λ → G → G) : List Λ → G → List (G × Λ)
  | [], _ => []
  | a :: l, g => (g, a) :: walkPairs next l (next a g)

/-- The end of a walk on the Cayley graph. -/
def walkEnd (next : Λ → G → G) : List Λ → G → G
  | [], g => g
  | a :: l, g => walkEnd next l (next a g)

omit [Fintype G] [Fintype Λ] in
theorem map_snd_walkPairs (next : Λ → G → G) :
    ∀ (l : List Λ) (g : G), (walkPairs next l g).map Prod.snd = l
  | [], _ => rfl
  | a :: l, g => by simp [walkPairs, map_snd_walkPairs next l]

/-- **An Eulerian cycle** of the Cayley graph of a decoupling group `G` with generators `Λ`
(the edge `g → next λ g` for every vertex `g` and label `λ`): starting from `g₀`, the walk `l`
uses every edge exactly once and returns to `g₀`. -/
def IsEulerianCycle (next : Λ → G → G) (g₀ : G) (l : List Λ) : Prop :=
  (walkPairs next l g₀).Nodup ∧ l.length = Fintype.card G * Fintype.card Λ ∧
    walkEnd next l g₀ = g₀

/-- The frames `ρ g` (the decoupling group acting on system ⊗ bath, up to phases) are compatible
with the ideal pulses: after the pulse `λ`, the frame `ρ g` becomes `ρ (next λ g)`, as far as
conjugation is concerned. -/
def IsCayleyFrame (p : Λ → unitary 𝔸) (ρ : G → unitary 𝔸) (next : Λ → G → G) : Prop :=
  ∀ (a : Λ) (g : G) (x : 𝔸), star ((p a : 𝔸) * ρ g) * x * ((p a : 𝔸) * ρ g) =
    star (ρ (next a g) : 𝔸) * x * ρ (next a g)

/-- The twirl `∑_g (ρ g)⋆ x (ρ g)` over the decoupling group. -/
def twirl (ρ : G → unitary 𝔸) (x : 𝔸) : 𝔸 :=
  ∑ g, star (ρ g : 𝔸) * x * ρ g

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] [NormedAlgebra ℂ 𝔸] [Fintype G]
  [Fintype Λ] in
theorem conj_frame_step {p : Λ → unitary 𝔸} {ρ : G → unitary 𝔸} {next : Λ → G → G}
    (hρ : IsCayleyFrame p ρ next) {u : unitary 𝔸} {g : G}
    (hu : ∀ x : 𝔸, star (u : 𝔸) * x * u = star (ρ g : 𝔸) * x * ρ g) (a : Λ) (x : 𝔸) :
    star ((p a * u : unitary 𝔸) : 𝔸) * x * (p a * u : unitary 𝔸) =
      star (ρ (next a g) : 𝔸) * x * ρ (next a g) := by
  rw [← hρ a g x, Submonoid.coe_mul, star_mul, star_mul]
  have h1 := hu (star (p a : 𝔸) * x * p a)
  have h2 : star (u : 𝔸) * star (p a : 𝔸) * x * ((p a : 𝔸) * u) =
      star (u : 𝔸) * (star (p a : 𝔸) * x * p a) * u := by simp only [mul_assoc]
  have h3 : star (ρ g : 𝔸) * star (p a : 𝔸) * x * ((p a : 𝔸) * ρ g) =
      star (ρ g : 𝔸) * (star (p a : 𝔸) * x * p a) * ρ g := by simp only [mul_assoc]
  rw [h2, h3, h1]

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] [NormedAlgebra ℂ 𝔸] [Fintype G]
  [Fintype Λ] in
/-- Along a walk, the toggling frames conjugate as the group frames `ρ g_k`. -/
theorem map_frameList_eq {p : Λ → unitary 𝔸} {ρ : G → unitary 𝔸} {next : Λ → G → G}
    (hρ : IsCayleyFrame p ρ next) (X : Λ → 𝔸) :
    ∀ (l : List Λ) (u : unitary 𝔸) (g : G),
      (∀ x : 𝔸, star (u : 𝔸) * x * u = star (ρ g : 𝔸) * x * ρ g) →
      (frameList p l u).map (fun q ↦ star (q.1 : 𝔸) * X q.2 * q.1) =
        (walkPairs next l g).map (fun q ↦ star (ρ q.1 : 𝔸) * X q.2 * ρ q.1)
  | [], _, _, _ => rfl
  | a :: l, u, g, hu => by
    simp only [frameList, walkPairs, List.map_cons, hu (X a)]
    rw [map_frameList_eq hρ X l (p a * u) (next a g) (conj_frame_step hρ hu a)]

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] [NormedAlgebra ℂ 𝔸] [Fintype G]
  [Fintype Λ] in
/-- The final frame conjugates as the group frame of the end of the walk. -/
theorem conj_frameAfter {p : Λ → unitary 𝔸} {ρ : G → unitary 𝔸} {next : Λ → G → G}
    (hρ : IsCayleyFrame p ρ next) :
    ∀ (l : List Λ) (u : unitary 𝔸) (g : G),
      (∀ x : 𝔸, star (u : 𝔸) * x * u = star (ρ g : 𝔸) * x * ρ g) → ∀ x : 𝔸,
      star (frameAfter p l u : 𝔸) * x * frameAfter p l u =
        star (ρ (walkEnd next l g) : 𝔸) * x * ρ (walkEnd next l g)
  | [], _, _, hu => hu
  | a :: l, u, g, hu => conj_frameAfter hρ l (p a * u) (next a g) (conj_frame_step hρ hu a)

omit [Fintype G] [Fintype Λ] in
theorem length_walkPairs (next : Λ → G → G) (l : List Λ) (g : G) :
    (walkPairs next l g).length = l.length := by
  rw [← List.length_map Prod.snd, map_snd_walkPairs]

/-- A list without repetitions of length `|α|` runs once through `α`. -/
theorem sum_map_eq_sum_univ {α M : Type*} [Fintype α] [AddCommMonoid M] {l : List α}
    (hnd : l.Nodup) (hlen : l.length = Fintype.card α) (f : α → M) :
    (l.map f).sum = ∑ a, f a := by
  classical
  rw [← List.sum_toFinset f hnd]
  congr 1
  refine Finset.eq_univ_of_card _ ?_
  rw [List.toFinset_card_of_nodup hnd, hlen]

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
/-- **Eulerian averaging**: along an Eulerian cycle every pair (frame, pulse) occurs once, so
the first-order exponent is a twirl of the free Hamiltonian, `|Λ|` times, plus the twirl of
the error of each pulse: `∑_k u_k⋆ (-iw F_{λ_k} - iτ H) u_k = -iτ |Λ| Π(H) - iw ∑_λ Π(F_λ)`. -/
theorem sum_frameList_eulerian {p : Λ → unitary 𝔸} {ρ : G → unitary 𝔸} {next : Λ → G → G}
    (hρ : IsCayleyFrame p ρ next) {g₀ : G} (hg₀ : (ρ g₀ : 𝔸) = 1) {l : List Λ}
    (hl : IsEulerianCycle next g₀ l) (F : Λ → 𝔸) (H : 𝔸) (τ w : ℝ) :
    ((frameList p l 1).map fun q ↦ star (q.1 : 𝔸) *
        ((-(Complex.I * w)) • F q.2 + (-(Complex.I * τ)) • H) * q.1).sum =
      (-(Complex.I * τ)) • ((Fintype.card Λ : ℂ) • twirl ρ H) +
        (-(Complex.I * w)) • ∑ a, twirl ρ (F a) := by
  have h1 : ∀ x : 𝔸, star ((1 : unitary 𝔸) : 𝔸) * x * (1 : unitary 𝔸) =
      star (ρ g₀ : 𝔸) * x * ρ g₀ := fun x ↦ by simp [hg₀]
  rw [map_frameList_eq hρ (fun a ↦ (-(Complex.I * w)) • F a + (-(Complex.I * τ)) • H) l 1 g₀ h1,
    sum_map_eq_sum_univ hl.1 (by rw [length_walkPairs, hl.2.1, Fintype.card_prod])]
  simp only [twirl, Fintype.sum_prod_type, mul_add, add_mul, Finset.sum_add_distrib,
    mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  rw [Finset.sum_comm (f := fun g a ↦ star (ρ g : 𝔸) * F a * ρ g), add_comm]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.smul_sum,
    smul_comm _ (Fintype.card Λ : ℂ)]

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] [NormedAlgebra ℂ 𝔸] in
theorem sum_map_eulerian {next : Λ → G → G} {g₀ : G} {l : List Λ}
    (hl : IsEulerianCycle next g₀ l) (f : Λ → ℝ) :
    (l.map f).sum = Fintype.card G * ∑ a, f a := by
  conv_lhs => rw [← map_snd_walkPairs next l g₀, List.map_map]
  rw [sum_map_eq_sum_univ hl.1 (by rw [length_walkPairs, hl.2.1, Fintype.card_prod]),
    Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ]

/-- **Eulerian dynamical decoupling with imperfect pulses** (Viola–Knill 2003). Let a decoupling
group `G` act by the frames `ρ`, with ideal pulses `p_λ` for a set `Λ` of generators, and let
`l` be an Eulerian cycle of the Cayley graph. Running `l` with finite-width or otherwise
imperfect pulses `p_λ e^{-iw F_λ}` (the errors `F_λ` arbitrary system–bath operators, depending
on the generator only) and free evolutions `e^{-iτH}`, the evolution is
`u_K e^{-iτ |Λ| Π(H) - iw ∑_λ Π(F_λ)}` up to `2 (e^S - 1 - S)`, with
`S = |G| (|Λ| |τ| ‖H‖ + |w| ∑_λ ‖F_λ‖)`: **the pulse errors are twirled as well as the free
Hamiltonian**, so whenever the twirl `Π` decouples (removes every system operator), the
system is decoupled to first order despite the bounded pulse errors. The final frame `u_K` acts
trivially by conjugation: it commutes with every operator. -/
theorem eulerian_decoupling {p : Λ → unitary 𝔸} {ρ : G → unitary 𝔸} {next : Λ → G → G}
    (hρ : IsCayleyFrame p ρ next) {g₀ : G} (hg₀ : (ρ g₀ : 𝔸) = 1) {l : List Λ}
    (hl : IsEulerianCycle next g₀ l) (F : Λ → 𝔸) (H : 𝔸) (τ w : ℝ) :
    ‖pulsedEvolution p F H τ w l - (frameAfter p l 1 : 𝔸) *
        exp ((-(Complex.I * τ)) • ((Fintype.card Λ : ℂ) • twirl ρ H) +
          (-(Complex.I * w)) • ∑ a, twirl ρ (F a))‖ ≤
      2 * (Real.exp (Fintype.card G * (Fintype.card Λ * (|τ| * ‖H‖) + |w| * ∑ a, ‖F a‖)) - 1 -
        Fintype.card G * (Fintype.card Λ * (|τ| * ‖H‖) + |w| * ∑ a, ‖F a‖)) ∧
      ∀ x : 𝔸, star (frameAfter p l 1 : 𝔸) * x * frameAfter p l 1 = x := by
  have h1 : ∀ x : 𝔸, star ((1 : unitary 𝔸) : 𝔸) * x * (1 : unitary 𝔸) =
      star (ρ g₀ : 𝔸) * x * ρ g₀ := fun x ↦ by simp [hg₀]
  refine ⟨?_, fun x ↦ ?_⟩
  · have h := norm_pulsedEvolution_sub_le p F H τ w l
    rw [sum_frameList_eulerian hρ hg₀ hl, sum_map_eulerian hl] at h
    have hS : ∑ a, (|w| * ‖F a‖ + |τ| * ‖H‖) =
        Fintype.card Λ * (|τ| * ‖H‖) + |w| * ∑ a, ‖F a‖ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring
    rwa [hS] at h
  · rw [conj_frameAfter hρ l 1 g₀ h1 x, hl.2.2, hg₀, star_one, one_mul, mul_one]

end Abstract

/-! ### One qubit: the Eulerian cycle `X Z X Z Z X Z X` -/

section Qubit

open scoped Kronecker Matrix.Norms.L2Operator

variable {b : Type} [Fintype b] [DecidableEq b]

theorem sum_zmod_two' {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ i, f i = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The frame operators `X^a Z^c` of the Pauli group modulo phases, `G = ℤ₂ × ℤ₂`. -/
noncomputable def xzOp (g : ZMod 2 × ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (if g.1 = 0 then 1 else pauliX) * (if g.2 = 0 then 1 else pauliZ)

theorem xzOp_mem_unitaryGroup (g : ZMod 2 × ZMod 2) : xzOp g ∈ unitaryGroup (ZMod 2) ℂ := by
  have hX : pauliX ∈ unitaryGroup (ZMod 2) ℂ := qubitPauli_mem_unitaryGroup 1
  have hZ : pauliZ ∈ unitaryGroup (ZMod 2) ℂ := qubitPauli_mem_unitaryGroup 3
  refine mul_mem ?_ ?_ <;> split_ifs <;> first | exact one_mem _ | assumption

/-- The frames `X^a Z^c ⊗ 1` on qubit ⊗ bath. -/
noncomputable def xzFrame (g : ZMod 2 × ZMod 2) : unitary (Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) :=
  sysUnitary (xzOp g) (xzOp_mem_unitaryGroup g)

/-- The two ideal pulses: `X ⊗ 1` (label `false`) and `Z ⊗ 1` (label `true`). -/
noncomputable def xzPulse (a : Bool) : unitary (Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) :=
  if a then sysUnitary pauliZ (qubitPauli_mem_unitaryGroup 3)
  else sysUnitary pauliX (qubitPauli_mem_unitaryGroup 1)

/-- The edges of the Cayley graph of `ℤ₂ × ℤ₂` for the generators `X` and `Z`. -/
def xzNext (a : Bool) (g : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if a then (g.1, g.2 + 1) else (g.1 + 1, g.2)

/-- The Eulerian decoupling sequence `X Z X Z Z X Z X` (Viola–Knill): the walk
`00 → 10 → 11 → 01 → 00 → 01 → 11 → 10 → 00` uses each of the eight edges once. -/
def eulerXZ : List Bool := [false, true, false, true, true, false, true, false]

theorem isEulerianCycle_eulerXZ : IsEulerianCycle xzNext (0, 0) eulerXZ := by
  refine ⟨by decide, ?_, by decide⟩
  rw [Fintype.card_prod, ZMod.card, Fintype.card_bool]
  rfl

theorem pauliX_mul_xzOp (g : ZMod 2 × ZMod 2) : pauliX * xzOp g = xzOp (xzNext false g) := by
  obtain ⟨a, c⟩ := g
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    simp [xzOp, xzNext, ← mul_assoc, pauliX_mul_self, show (1 : ZMod 2) + 1 = 0 from rfl]

theorem pauliZ_mul_xzOp (g : ZMod 2 × ZMod 2) :
    pauliZ * xzOp g = (if g.1 = 0 then 1 else -1 : ℂ) • xzOp (xzNext true g) := by
  obtain ⟨a, c⟩ := g
  have hZX : pauliZ * pauliX = -(pauliX * pauliZ) := by rw [pauliX_mul_pauliZ, neg_neg]
  have h3 : pauliZ * (pauliX * pauliZ) = -pauliX := by
    rw [← mul_assoc, hZX, neg_mul, mul_assoc, pauliZ_mul_self, mul_one]
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases c with rfl | rfl <;>
    simp [xzOp, xzNext, hZX, h3, pauliZ_mul_self, show (1 : ZMod 2) + 1 = 0 from rfl]

omit [DecidableEq b] in
theorem star_smul_mul_mul_smul (s : ℂ) (hs : s = 1 ∨ s = -1) (M x : Matrix (ZMod 2 × b)
    (ZMod 2 × b) ℂ) : star (s • M) * x * (s • M) = star M * x * M := by
  rcases hs with rfl | rfl <;> simp

theorem coe_xzPulse (a : Bool) : (xzPulse (b := b) a : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) =
    sysOp (if a then pauliZ else pauliX) := by
  cases a <;> rfl

theorem coe_xzFrame (g : ZMod 2 × ZMod 2) :
    (xzFrame (b := b) g : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) = sysOp (xzOp g) :=
  rfl

theorem isCayleyFrame_xz :
    IsCayleyFrame (xzPulse (b := b)) xzFrame xzNext := by
  intro a g x
  have h : (xzPulse (b := b) a : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) *
      (xzFrame (b := b) g : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) =
      (if a = true ∧ g.1 ≠ 0 then -1 else 1 : ℂ) • (xzFrame (b := b) (xzNext a g) :
        Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) := by
    rw [coe_xzPulse, coe_xzFrame, coe_xzFrame, sysOp_mul]
    cases a
    · simp [pauliX_mul_xzOp]
    · simp only [↓reduceIte, pauliZ_mul_xzOp, sysOp_smul, true_and]
      split_ifs <;> simp_all
  rw [h, star_smul_mul_mul_smul]
  split_ifs <;> simp

/-- The normalized partial trace over the qubit: the bath operator `B` of `1 ⊗ B`. -/
noncomputable def bathPart (x : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) : Matrix b b ℂ :=
  Matrix.of fun k l ↦ (2 : ℂ)⁻¹ * ∑ i, x (i, k) (i, l)

/-- **The `X`–`Z` frames decouple a qubit**: `Π(x) = ∑_g (g ⊗ 1)⋆ x (g ⊗ 1) = 4 (1 ⊗ B)` with
`B` the normalized partial trace of `x` over the qubit. -/
theorem twirl_xzFrame (x : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) :
    twirl xzFrame x = (4 : ℂ) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ bathPart x) := by
  have h := sum_conj_eq_card_smul_partialTrace (b := b) qubitBasis (v₀ := 0) rfl x
  simp only [Fintype.card_fin, ZMod.card, qubitBasis_op, Fin.sum_univ_four] at h
  have hc : ((4 : ℕ) : ℂ) = 4 := by norm_num
  have hc2 : ((2 : ℕ) : ℂ) = 2 := by norm_num
  rw [hc, hc2] at h
  rw [twirl, Fintype.sum_prod_type, sum_zmod_two', sum_zmod_two', sum_zmod_two', bathPart, ← h]
  have hXZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
    rw [pauliX_mul_pauliZ, pauliZ_mul_pauliX, neg_smul]
  have hZX : pauliZ * pauliX = Complex.I • pauliY := pauliZ_mul_pauliX
  have hY : sysOp (b := b) (pauliX * pauliZ)ᴴ * x * sysOp (pauliX * pauliZ) =
      sysOp pauliY * x * sysOp pauliY := by
    rw [conjTranspose_mul, pauliX_conjTranspose, pauliZ_conjTranspose, hZX, hXZ,
      sysOp_smul, sysOp_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, Complex.I_mul_I,
      neg_neg, one_smul]
  simp only [coe_xzFrame, xzOp, star_sysOp, ↓reduceIte, one_ne_zero, Matrix.one_mul,
    Matrix.mul_one, sysOp_one, pauliX_conjTranspose, pauliZ_conjTranspose, qubitPauli,
    Fin.isValue, Matrix.cons_val, star_one]
  rw [hY]
  abel

/-- The final frame of the Eulerian cycle is the identity: `X Z X Z Z X Z X = 1`. -/
theorem frameAfter_eulerXZ :
    (frameAfter (xzPulse (b := b)) eulerXZ 1 : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) = 1 := by
  have hZX : pauliZ * pauliX = -(pauliX * pauliZ) := by rw [pauliX_mul_pauliZ, neg_neg]
  have h : pauliX * (pauliZ * (pauliX * (pauliZ * (pauliZ * (pauliX * (pauliZ * pauliX)))))) =
      (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
    rw [← mul_assoc pauliZ pauliZ, pauliZ_mul_self, Matrix.one_mul, ← mul_assoc pauliX pauliX,
      pauliX_mul_self, Matrix.one_mul, ← mul_assoc pauliZ pauliZ, pauliZ_mul_self,
      Matrix.one_mul, pauliX_mul_self]
  simp only [frameAfter, eulerXZ, Submonoid.coe_mul, coe_xzPulse, Bool.false_eq_true,
    ↓reduceIte, OneMemClass.coe_one, Matrix.mul_one, sysOp_mul, h, sysOp_one]

/-- **Robust (Eulerian) decoupling of a qubit** (Viola–Knill 2003). The eight-pulse sequence
`X Z X Z Z X Z X`, run with imperfect pulses `X e^{-iw F_X}`, `Z e^{-iw F_Z}` (arbitrary
system–bath errors of the two pulse types: finite width, rotation errors, the bath coupling
during the pulse) and free evolutions `e^{-iτH}` for an arbitrary system–bath Hamiltonian `H`,
is the bath-only evolution `e^{-i (8τ (1 ⊗ B_H) + 4w (1 ⊗ (B_{F_X} + B_{F_Z})))}` up to
`2 (e^S - 1 - S)`, `S = 4 (2 |τ| ‖H‖ + |w| (‖F_X‖ + ‖F_Z‖))` (operator norm), where `B_x` is
the normalized partial trace of `x` over the qubit: **both the free Hamiltonian and the pulse
errors are decoupled to first order**. -/
theorem eulerXZ_decouples [Nonempty b] (H FX FZ : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ)
    (τ w : ℝ) :
    ‖pulsedEvolution xzPulse (fun a ↦ if a then FZ else FX) H τ w eulerXZ -
        exp ((-(Complex.I * τ)) • ((8 : ℂ) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ bathPart H)) +
          (-(Complex.I * w)) • ((4 : ℂ) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ
            (bathPart FX + bathPart FZ))))‖ ≤
      2 * (Real.exp (4 * (2 * (|τ| * ‖H‖) + |w| * (‖FX‖ + ‖FZ‖))) - 1 -
        4 * (2 * (|τ| * ‖H‖) + |w| * (‖FX‖ + ‖FZ‖))) := by
  have h := (eulerian_decoupling isCayleyFrame_xz (g₀ := (0, 0))
    (by simp [xzFrame, xzOp]) isEulerianCycle_eulerXZ (fun a ↦ if a then FZ else FX) H τ w).1
  rw [frameAfter_eulerXZ, Matrix.one_mul] at h
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true, twirl_xzFrame] at h
  have hS : ((2 * 2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * (|τ| * ‖H‖) + |w| * (‖FZ‖ + ‖FX‖)) =
      4 * (2 * (|τ| * ‖H‖) + |w| * (‖FX‖ + ‖FZ‖)) := by
    push_cast
    ring
  rw [hS] at h
  convert h using 4
  rw [kronecker_add]
  push_cast
  module

end Qubit

end EulerianDecoupling

/-! ### The exponential sampling cost of probabilistic error cancellation in depth -/

namespace ErrorMitigation

open IndependentNoise

section Depth

/-- The trace of the inverse depolarizing map: `tr D_p⁻¹(σ) = tr σ`. -/
theorem trace_depolInverseMap {p : ℝ} (hlam : depolLam p ≠ 0) (σ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolInverseMap p σ).trace = σ.trace := by
  have hlam' : (depolLam p : ℂ) ≠ 0 := by exact_mod_cast hlam
  rw [depolInverseMap_apply, depolInverse_eq hlam, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one]
  simp only [ZMod.card, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **`L` layers of inverse depolarizing noise**:
`(D_p⁻¹)^L (σ) = λ^{-L} σ + ((1 - λ^{-L})/2) tr σ I` with `λ = 1 - 4p/3`. -/
theorem depolInverseMap_pow_apply {p : ℝ} (hlam : depolLam p ≠ 0) (L : ℕ)
    (σ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolInverseMap p ^ L) σ = ((depolLam p : ℂ)⁻¹ ^ L) • σ +
      (((1 - (depolLam p : ℂ)⁻¹ ^ L) / 2) * σ.trace) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
  induction L generalizing σ with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, trace_depolInverseMap hlam, depolInverseMap_apply,
      depolInverse_eq hlam]
    push_cast
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- The depolarizing parameter of `L` layers: `p_L = 3 (1 - λ^L)/4`, so that `λ(p_L) = λ^L`. -/
noncomputable def depolPow (p : ℝ) (L : ℕ) : ℝ :=
  3 * (1 - depolLam p ^ L) / 4

theorem depolLam_depolPow (p : ℝ) (L : ℕ) : depolLam (depolPow p L) = depolLam p ^ L := by
  rw [depolLam, depolPow]
  ring

/-- **The inverse of `L` depolarizing layers is the inverse depolarizing map of `p_L`.** -/
theorem depolInverseMap_pow_eq {p : ℝ} (hlam : depolLam p ≠ 0) (L : ℕ) :
    depolInverseMap p ^ L = depolInverseMap (depolPow p L) := by
  have hL : depolLam (depolPow p L) ≠ 0 := by
    rw [depolLam_depolPow]
    exact pow_ne_zero L hlam
  refine LinearMap.ext fun σ ↦ ?_
  rw [depolInverseMap_pow_apply hlam, depolInverseMap_apply, depolInverse_eq hL,
    depolLam_depolPow]
  push_cast
  rw [inv_pow]

/-- **The diamond norm of the inverse of `L` depolarizing layers** is
`(3 - λ^L)/(2 λ^L)`, `λ = 1 - 4p/3`, for `0 ≤ p < 3/4`. -/
theorem diamondNorm_depolInverseMap_pow {p : ℝ} (hp : 0 ≤ p) (hp34 : p < 3 / 4) (L : ℕ) :
    diamondNorm (depolInverseMap p ^ L) = (3 - depolLam p ^ L) / (2 * depolLam p ^ L) := by
  have hlam : 0 < depolLam p := by rw [depolLam]; linarith
  have hlam1 : depolLam p ≤ 1 := by rw [depolLam]; linarith
  have hL : 0 < depolLam p ^ L := pow_pos hlam L
  have hL1 : depolLam p ^ L ≤ 1 := pow_le_one₀ hlam.le hlam1
  rw [depolInverseMap_pow_eq hlam.ne', diamondNorm_depolInverseMap
    (by rw [depolPow]; linarith) (by rw [depolPow]; linarith), depolPow]
  field_simp
  ring

/-- `(3 - λ^L)/(2 λ^L) ≥ λ^{-L}`: the cost of `L` layers is at least `(1 - 4p/3)^{-L}`. -/
theorem inv_pow_le_diamondNorm_depolInverseMap_pow {p : ℝ} (hp : 0 ≤ p) (hp34 : p < 3 / 4)
    (L : ℕ) : (1 - 4 * p / 3)⁻¹ ^ L ≤ diamondNorm (depolInverseMap p ^ L) := by
  have hlam : 0 < depolLam p := by rw [depolLam]; linarith
  have hlam1 : depolLam p ≤ 1 := by rw [depolLam]; linarith
  have hL : 0 < depolLam p ^ L := pow_pos hlam L
  have hL1 : depolLam p ^ L ≤ 1 := pow_le_one₀ hlam.le hlam1
  rw [diamondNorm_depolInverseMap_pow hp hp34, ← depolLam, inv_pow, le_div_iff₀ (by positivity),
    inv_mul_eq_div, div_le_iff₀ hL]
  nlinarith

/-- **Exponential sampling overhead of PEC in the depth** (Temme–Bravyi–Gambetta;
Takagi–Endo–Minagawa–Gu). Every quasi-probability representation by channels of the inverse
`(D_p⁻¹)^L` of `L` layers of depolarizing noise costs `γ ≥ (1 - 4p/3)^{-L}`, which grows
exponentially in `L` for every `p > 0`; and with outcomes `±1` the mean of `N` samples has
variance at least `((1 - 4p/3)^{-2L} - t²)/N`, so an accuracy `ε` needs
`N ≥ ((1 - 4p/3)^{-2L} - t²)/ε²` samples. -/
theorem pec_depth_lower_bound {p : ℝ} (hp : 0 ≤ p) (hp34 : p < 3 / 4) (L : ℕ) {κ Ω : Type}
    [Fintype κ] [Fintype Ω] {N : κ → KrausFamily (ZMod 2) (ZMod 2)} {c : κ → ℝ}
    (h : IsQuasiProbRep (depolInverseMap p ^ L) N c) (hN : ∀ i, (N i).IsTP) (hγ : 0 < gamma c)
    {q : κ → Ω → ℝ} (hq1 : ∀ i, ∑ ω, q i ω = 1) {f : Ω → ℝ} (hf : ∀ ω, f ω ^ 2 = 1) {Ns : ℕ}
    (hNs : 0 < Ns) :
    (1 - 4 * p / 3)⁻¹ ^ L ≤ gamma c ∧
      ((1 - 4 * p / 3)⁻¹ ^ (2 * L) - (∑ i, c i * mean (q i) f) ^ 2) / Ns ≤
        variance (prodWeight (pecWeight c q) Ns) (sampleMean (pecEstimator c f) Ns) := by
  have h1 := inv_pow_le_diamondNorm_depolInverseMap_pow hp hp34 L
  have h0 : 0 ≤ (1 - 4 * p / 3)⁻¹ ^ L := by
    have : 0 < 1 - 4 * p / 3 := by linarith
    positivity
  refine ⟨h1.trans (diamondNorm_le_gamma h hN), ?_⟩
  refine le_trans ?_ (variance_sampleMean_pec_ge h hN hγ hq1 hf hNs)
  have hNs' : (0 : ℝ) < Ns := by exact_mod_cast hNs
  refine div_le_div_of_nonneg_right ?_ hNs'.le
  have h2 : (1 - 4 * p / 3)⁻¹ ^ (2 * L) ≤ diamondNorm (depolInverseMap p ^ L) ^ 2 := by
    rw [pow_mul']
    exact pow_le_pow_left₀ h0 h1 2
  linarith

end Depth

/-! ### Virtual distillation -/

section VirtualDistillation

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **The `M`-copy virtual-distillation expectation in the eigenbasis**: for a Hermitian `ρ`
with eigenvalues `λ_i` and eigenvector matrix `U`,
`tr(ρ^M O) = ∑_i λ_i^M (U⋆ O U)_{ii}` and `tr(ρ^M) = ∑_i λ_i^M`. -/
theorem trace_pow_mul_eq_sum {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (M : ℕ)
    (O : Matrix n n ℂ) :
    (ρ ^ M * O).trace = ∑ i, ((hρ.eigenvalues i : ℂ)) ^ M *
      (star (hρ.eigenvectorUnitary : Matrix n n ℂ) * O * hρ.eigenvectorUnitary) i i := by
  set U := (hρ.eigenvectorUnitary : Matrix n n ℂ)
  set lam : n → ℂ := fun i ↦ (hρ.eigenvalues i : ℂ)
  have hspec : ρ = U * diagonal lam * star U := by
    have := hρ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hpow : ∀ m : ℕ, ρ ^ m = U * diagonal (fun i ↦ lam i ^ m) * star U := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, diagonal_one, Matrix.mul_one]
      exact (Unitary.coe_mul_star_self _).symm
    | succ m ih =>
      rw [pow_succ, ih]
      conv_lhs => rw [hspec]
      calc U * diagonal (fun i ↦ lam i ^ m) * star U * (U * diagonal lam * star U) =
          U * (diagonal (fun i ↦ lam i ^ m) * (star U * U) * diagonal lam) * star U := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hUU, Matrix.mul_one, diagonal_mul_diagonal]
            simp only [pow_succ]
  rw [hpow, show U * diagonal (fun i ↦ lam i ^ M) * star U * O =
      U * (diagonal (fun i ↦ lam i ^ M) * (star U * O)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm U, Matrix.mul_assoc]
  simp only [Matrix.trace, diag_apply, diagonal_mul, lam]

/-- The diagonal entries of `O` in the eigenbasis are the expectation values
`⟨v_i, O v_i⟩` in the eigenvectors. -/
theorem conj_eigenvectorUnitary_apply {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (O : Matrix n n ℂ) (i : n) :
    (star (hρ.eigenvectorUnitary : Matrix n n ℂ) * O * hρ.eigenvectorUnitary) i i =
      star ⇑(hρ.eigenvectorBasis i) ⬝ᵥ (O *ᵥ ⇑(hρ.eigenvectorBasis i)) := by
  simp only [Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, star_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.star_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Virtual distillation, quantitatively** (Huggins et al.; Koczor): with eigenvalues
`λ_i ≥ 0` of `ρ`, a dominant eigenvalue `λ_{i₀} > 0` and `o_i = ⟨v_i, O v_i⟩`,
`|tr(ρ^M O)/tr(ρ^M) - o_{i₀}| ≤ ∑_i (λ_i/λ_{i₀})^M |o_i - o_{i₀}|`. -/
theorem norm_virtualDistillation_sub_le {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (hpos : ∀ i, 0 ≤ hρ.eigenvalues i) {i₀ : n} (hlam0 : 0 < hρ.eigenvalues i₀)
    (O : Matrix n n ℂ) (M : ℕ) :
    ‖(ρ ^ M * O).trace / (ρ ^ M).trace -
        (star (hρ.eigenvectorUnitary : Matrix n n ℂ) * O * hρ.eigenvectorUnitary) i₀ i₀‖ ≤
      ∑ i, (hρ.eigenvalues i / hρ.eigenvalues i₀) ^ M *
        ‖(star (hρ.eigenvectorUnitary : Matrix n n ℂ) * O * hρ.eigenvectorUnitary) i i -
          (star (hρ.eigenvectorUnitary : Matrix n n ℂ) * O * hρ.eigenvectorUnitary) i₀ i₀‖ := by
  set U := (hρ.eigenvectorUnitary : Matrix n n ℂ)
  set o : n → ℂ := fun i ↦ (star U * O * U) i i
  set lam := hρ.eigenvalues
  have hT := trace_pow_mul_eq_sum hρ M 1
  rw [Matrix.mul_one, Matrix.mul_one, Unitary.coe_star_mul_self] at hT
  simp only [one_apply_eq, mul_one] at hT
  have hS := trace_pow_mul_eq_sum hρ M O
  set T : ℝ := ∑ i, lam i ^ M
  have hTc : (ρ ^ M).trace = (T : ℂ) := by
    rw [hT]
    simp only [T, Complex.ofReal_sum, Complex.ofReal_pow, lam]
  have hT0 : lam i₀ ^ M ≤ T :=
    Finset.single_le_sum (f := fun i ↦ lam i ^ M) (fun i _ ↦ pow_nonneg (hpos i) M)
      (Finset.mem_univ i₀)
  have hTpos : 0 < T := lt_of_lt_of_le (pow_pos hlam0 M) hT0
  have hdiff : (ρ ^ M * O).trace / (ρ ^ M).trace - o i₀ =
      (T : ℂ)⁻¹ * ∑ i, ((lam i : ℂ) ^ M) * (o i - o i₀) := by
    rw [hTc, hS]
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have : ∑ i, ((lam i : ℂ) ^ M) = (T : ℂ) := by
      simp only [T, Complex.ofReal_sum, Complex.ofReal_pow]
    rw [this]
    field_simp
    rfl
  rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTpos]
  calc T⁻¹ * ‖∑ i, ((lam i : ℂ) ^ M) * (o i - o i₀)‖ ≤
      T⁻¹ * ∑ i, lam i ^ M * ‖o i - o i₀‖ := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos i)]
    _ = ∑ i, (lam i ^ M / T) * ‖o i - o i₀‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i, (lam i / lam i₀) ^ M * ‖o i - o i₀‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_pow]
        exact div_le_div_of_nonneg_left (pow_nonneg (hpos i) M) (pow_pos hlam0 M) hT0

open Filter Topology in
/-- **Virtual distillation converges to the dominant eigenvector** (Huggins–McArdle–O'Brien–Lee–
Rubin–Boixo–Whaley–Babbush–McClean 2021; Koczor 2021): if `ρ ≥ 0` has a unique largest
eigenvalue `λ_{i₀} > λ_i` with eigenvector `v`, the `M`-copy estimator
`tr(ρ^M O)/tr(ρ^M)` converges, exponentially fast in `M`, to `⟨v, O v⟩` as `M → ∞`. -/
theorem tendsto_virtualDistillation {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (hpos : ∀ i, 0 ≤ hρ.eigenvalues i) {i₀ : n} (hlam0 : 0 < hρ.eigenvalues i₀)
    (hdom : ∀ i, i ≠ i₀ → hρ.eigenvalues i < hρ.eigenvalues i₀) (O : Matrix n n ℂ) :
    Tendsto (fun M : ℕ ↦ (ρ ^ M * O).trace / (ρ ^ M).trace) atTop
      (𝓝 (star ⇑(hρ.eigenvectorBasis i₀) ⬝ᵥ (O *ᵥ ⇑(hρ.eigenvectorBasis i₀)))) := by
  rw [← conj_eigenvectorUnitary_apply, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun M ↦ norm_nonneg _)
    (fun M ↦ norm_virtualDistillation_sub_le hρ hpos hlam0 O M) ?_
  rw [show (0 : ℝ) = ∑ _i : n, 0 by simp]
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    simp
  · rw [show (0 : ℝ) = 0 * ‖(star (hρ.eigenvectorUnitary : Matrix n n ℂ) * O *
        hρ.eigenvectorUnitary) i i - (star (hρ.eigenvectorUnitary : Matrix n n ℂ) * O *
          hρ.eigenvectorUnitary) i₀ i₀‖ by ring]
    refine Tendsto.mul_const _ (tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_)
    · exact div_nonneg (hpos i) hlam0.le
    · rw [div_lt_one hlam0]
      exact hdom i hi

/-- The `SWAP` of two copies of the system. -/
def copySwap : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun p q ↦ if q = p.swap then 1 else 0

open scoped Kronecker in
/-- **The swap trick**: `tr(SWAP (A ⊗ B)) = tr(A B)`. -/
theorem trace_copySwap_mul_kronecker (A B : Matrix n n ℂ) :
    (copySwap * (A ⊗ₖ B)).trace = (A * B).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, copySwap, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type,
    Prod.swap_prod_mk, kroneckerMap_apply]
  rw [Finset.sum_comm]

open scoped Kronecker in
/-- **The two-copy virtual-distillation estimator is measurable on two copies**: measuring
`SWAP (O ⊗ 1)` and `SWAP` on `ρ ⊗ ρ` gives `tr(ρ² O)/tr(ρ²)`. -/
theorem virtualDistillation_two_copies (ρ O : Matrix n n ℂ) :
    (copySwap * ((O * ρ) ⊗ₖ ρ)).trace / (copySwap * (ρ ⊗ₖ ρ)).trace =
      (ρ ^ 2 * O).trace / (ρ ^ 2).trace := by
  rw [trace_copySwap_mul_kronecker, trace_copySwap_mul_kronecker, sq, Matrix.mul_assoc,
    Matrix.trace_mul_comm]

end VirtualDistillation

end ErrorMitigation

/-! ### The fault-tolerance benefit of the Bacon–Shor subsystem code -/

namespace BaconShorExtraction

open Finset

/-- The location `j` (`0`: preparation, `1`, `2`: the two `CNOT`s, `3`: measurement) of a check
gadget is faulty. -/
def CheckFault.IsFaulty (f : CheckFault) (j : Fin 4) : Prop :=
  (![decide (f.prep ≠ 0), decide (f.gate₁ ≠ 0), decide (f.gate₂ ≠ 0), decide (f.meas ≠ 0)] :
    Fin 4 → Bool) j = true

instance (f : CheckFault) (j : Fin 4) : Decidable (f.IsFaulty j) := by
  unfold CheckFault.IsFaulty
  infer_instance

theorem CheckFault.count_eq_sum (f : CheckFault) :
    f.count = ∑ j : Fin 4, if f.IsFaulty j then 1 else 0 := by
  simp only [CheckFault.count, Fin.sum_univ_four, CheckFault.IsFaulty]
  simp only [Fin.isValue, Matrix.cons_val_zero, decide_eq_true_eq, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  split_ifs <;> simp_all

variable {m n K : ℕ}

/-- A fault assignment to a round of `K` gauge checks confined to the fault path `Φ` of
locations `(k, j)`: only the locations of `Φ` may be faulty. -/
def IsConfined (f : Fin K → CheckFault) (Φ : Finset (Fin K × Fin 4)) : Prop :=
  ∀ k j, (f k).IsFaulty j → (k, j) ∈ Φ

/-- The round measuring the checks `cs k` in order, with the faults `f k`. -/
def roundOf (cs : Fin K → GaugeCheck m n) (f : Fin K → CheckFault) :
    List (GaugeCheck m n × CheckFault) :=
  List.ofFn fun k ↦ (cs k, f k)

theorem faultCount_roundOf_le (cs : Fin K → GaugeCheck m n) {f : Fin K → CheckFault}
    {Φ : Finset (Fin K × Fin 4)} (hf : IsConfined f Φ) : faultCount (roundOf cs f) ≤ #Φ := by
  have h1 : faultCount (roundOf cs f) = ∑ k, (f k).count := by
    simp [faultCount, roundOf, List.sum_ofFn]
  have h2 : #Φ = ∑ k : Fin K, ∑ j : Fin 4, if (k, j) ∈ Φ then 1 else 0 := by
    rw [← Fintype.sum_prod_type', Finset.sum_boole, Finset.filter_mem_eq_inter, univ_inter]
    simp
  rw [h1, h2]
  refine sum_le_sum fun k _ ↦ ?_
  rw [CheckFault.count_eq_sum]
  refine sum_le_sum fun j _ ↦ ?_
  by_cases h : (f k).IsFaulty j
  · simp [h, hf k j h]
  · simp [h]

/-- The round fails if the data error it leaves (on an error-free block) is not row/column
bounded, i.e. not in the set `rowColErrors` which the `m × n` Bacon–Shor code corrects for
`m, n ≥ 3` (`baconShor_correctsPaulis_rowColErrors`). -/
def RoundFails (l : List (GaugeCheck m n × CheckFault)) : Prop :=
  ¬ ∃ E ∈ rowColErrors m n, (runRound l 0).1 = (E.x, E.z)

/-- **One-level fault tolerance of Bacon–Shor gauge measurement** (Aliferis–Cross 2007;
Gottesman, Section 18.3). Measure the stabilizers of the `m × n` Bacon–Shor code through a
round of `K` weight-2 gauge checks, under local stochastic noise of rate `p` on its `4K`
locations (an adversary choosing, for every fault path `Φ`, arbitrary Pauli faults at the
locations of `Φ`). The probability that the round leaves an error the code does not correct is at
most `(4K choose 2) p²`: a single fault never does, since no gadget spreads it beyond one row
and one column. -/
theorem roundFails_prob_le {cs : Fin K → GaugeCheck m n}
    (hv : ∀ k, (cs k).Valid) {w : Finset (Fin K × Fin 4) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ ↦ p) (adv : Finset (Fin K × Fin 4) → Fin K → CheckFault)
    (hadv : ∀ Φ, IsConfined (adv Φ) Φ) [DecidablePred fun Φ ↦ RoundFails (roundOf cs (adv Φ))] :
    ∑ Φ with RoundFails (roundOf cs (adv Φ)), w Φ ≤ (4 * K).choose 2 * p ^ 2 := by
  have h := hw.sum_card_inter_le univ 1 (q := p) fun _ _ ↦ le_rfl
  simp only [inter_univ, card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm K 4] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ ↦ ?_)
    fun Φ _ _ ↦ hw.nonneg Φ) h
  rw [mem_filter] at hΦ ⊢
  refine ⟨mem_univ _, ?_⟩
  by_contra hlt
  have hle := Nat.le_of_not_lt hlt
  apply hΦ.2
  have hv' : ∀ q ∈ roundOf cs (adv Φ), q.1.Valid := by
    intro q hq
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hq
    exact hv k
  exact runRound_single_fault_correctable hv'
    ((faultCount_roundOf_le cs (hadv Φ)).trans hle)

/-- **The one-level pseudo-threshold**: if `(4K choose 2) p < 1`, a round fails with probability
smaller than `p`, the rate of a single unencoded location. -/
theorem roundFails_prob_lt {cs : Fin K → GaugeCheck m n}
    (hv : ∀ k, (cs k).Valid) {w : Finset (Fin K × Fin 4) → ℝ} {p : ℝ} (hp : 0 < p)
    (hw : IsLocalStochastic w fun _ ↦ p) (adv : Finset (Fin K × Fin 4) → Fin K → CheckFault)
    (hadv : ∀ Φ, IsConfined (adv Φ) Φ) [DecidablePred fun Φ ↦ RoundFails (roundOf cs (adv Φ))]
    (hth : (4 * K).choose 2 * p < 1) :
    ∑ Φ with RoundFails (roundOf cs (adv Φ)), w Φ < p := by
  refine (roundFails_prob_le hv hw adv hadv).trans_lt ?_
  calc ((4 * K).choose 2 : ℝ) * p ^ 2 = ((4 * K).choose 2 * p) * p := by ring
    _ < 1 * p := mul_lt_mul_of_pos_right hth hp
    _ = p := one_mul p

/-- The standard round for the `3 × 3` Bacon–Shor code: the six horizontal `X`-checks
`X_{(i, j)} X_{(i, j+1)}` and the six vertical `Z`-checks `Z_{(i, j)} Z_{(i+1, j)}`. -/
def bs3Round : Fin 12 → GaugeCheck 3 3 := ![
  .x 0 0 1, .x 0 1 2, .x 1 0 1, .x 1 1 2, .x 2 0 1, .x 2 1 2,
  .z 0 1 0, .z 1 2 0, .z 0 1 1, .z 1 2 1, .z 0 1 2, .z 1 2 2]

theorem bs3Round_valid : ∀ k, (bs3Round k).Valid := by
  intro k
  fin_cases k <;> simp [bs3Round, GaugeCheck.Valid]

/-- **The `3 × 3` Bacon–Shor code**: a round of its twelve weight-2 gauge checks (`48`
locations) fails with probability at most `1128 p²`, below `p` for `p < 1/1128`. -/
theorem bs3_roundFails_prob_le {w : Finset (Fin 12 × Fin 4) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ ↦ p) (adv : Finset (Fin 12 × Fin 4) → Fin 12 → CheckFault)
    (hadv : ∀ Φ, IsConfined (adv Φ) Φ)
    [DecidablePred fun Φ ↦ RoundFails (roundOf bs3Round (adv Φ))] :
    (SubsystemCode.baconShor 3 3 (by norm_num) (by norm_num)).CorrectsPaulis (rowColErrors 3 3) ∧
      ∑ Φ with RoundFails (roundOf bs3Round (adv Φ)), w Φ ≤ 1128 * p ^ 2 := by
  have h := roundFails_prob_le bs3Round_valid hw adv hadv
  have hc : (4 * 12).choose 2 = 1128 := by decide
  rw [hc] at h
  exact ⟨baconShor_correctsPaulis_rowColErrors le_rfl le_rfl, by exact_mod_cast h⟩

end BaconShorExtraction

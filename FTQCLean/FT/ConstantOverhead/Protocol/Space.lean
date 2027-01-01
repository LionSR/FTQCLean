/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.TeleportNoise

/-!
# Constant-overhead fault tolerance: the space of the ancilla factories

Gottesman's constant-overhead scheme (`arXiv:1310.2984v3`, Sections 6–7) does its logical gates
by teleportation (`FTQCLean.FT.ConstantOverhead.Protocol.Teleport`,
`FTQCLean.FT.ConstantOverhead.Protocol.TeleportNoise`) through ancillas `(I ⊗ Ū)|Φ̄⟩` of one or two
code blocks, prepared by a **factory**: a fault-tolerant simulation, with a concatenated code, of a
non-fault-tolerant circuit `D` preparing the ancilla, decoded at the end (Figure 3 of the paper).
The factory has polylogarithmic overhead, `O(n polylog(n / ε₀))` qubits for an ancilla of `n`
qubits and failure probability `ε₀`. Gottesman keeps the total overhead constant by doing **one
logical gate at a time** (a sequential circuit) on **small blocks**: with blocks of
`n ≈ k ^ α` qubits for a circuit of `k` logical qubits (`α < 1`), the factory is `o(k)` while
the memory is `k / R`. This file proves this space accounting.

## Results

* `concat_factory_le` (**a concatenated factory has polylogarithmic overhead**, from
  `ConcatThreshold.polylog_overhead`): below the concatenation threshold, a circuit of `N`
  locations and width `w` is simulated with failure at most `ε₀` with `L` levels, and the
  qubits `w S ^ L` (each level multiplies the width by `S`) are at most
  `w (2 log (N / (C ε₀)) / log (1 / (C p))) ^ log₂ S`.
* `gottesman_factory_le` (**Gottesman's eq. (34)**): if the factory uses at most
  `C n (log (n / ε₀)) ^ a` qubits and the block size is in Gottesman's window
  `n ≤ (k / R) (log (k / (R ε₀))) ^ (-(a + 1))`, then the factory uses at most
  `C k / (R log (k / (R ε₀)))` qubits: a vanishing fraction of the `k / R` qubits of the memory.
* `eventually_rpow_mul_log_rpow_le`: `x ^ α (c log x) ^ a ≤ η x` eventually, for `α < 1`.
* `teleported_constant_overhead` (**Gottesman's constant-overhead theorem with teleported gates
  and factories**, the space and failure accounting of Section 7): for every `GoodLDPCFamily`
  `F`, every `0 < α < 1`, every factory size `C_f n ^ b (log (n / ε₀)) ^ a` with
  `α b < 1`, physical error rate below the Peierls threshold, polynomial depth `D ≤ A W ^ β`,
  target `ε ∈ (0, 1]` and `η > 0`,
  all sufficiently wide sequential circuits of width `W` have a block size `m` with
  `W ^ α < n_m ≤ γ W ^ α` (Gottesman's choice, the smallest block above `W ^ α`) such that
  - the memory (`κ ⌈W / k_m⌉ n_m` qubits) and two factories (for the two ancillas of a gate, each
    of failure `ε₀ = ε / (4 (D + 1))`) use at most `(κ / R + η) W` qubits;
  - the union bound `(⌈W / k_m⌉ + 2) D · blockFail_m + 2 D ε₀` over the block-rounds of the
    memory, the teleportation records of the gates and the ancillas is at most `ε`.

## What the accounting assumes

* `blockFail m p` (the Peierls bound of one block-round of `F`) bounds the logical failure of
  every block-round of the memory (`FTQCLean.FT.ConstantOverhead.Protocol.CSS`, with circuit noise)
  and of the record decoding of every teleportation (`ConstantOverheadTeleport.prob_badRun_le`, at
  the rate `pM + pF + pK + 2 ε`, for codes whose phase and bit problems have degree `≤ Δ` and
  distance `≥ d_m` on at most `C_v n_m` bits); the rate `p` here is the one below the threshold.
* The factory size `C_f n ^ b (log (n / ε₀)) ^ a` is for `b = 1` the model of
  `concat_factory_le` with `w ≤ 2 n` (Gottesman: the ancillas have encoding circuits of size
  polynomial in `n` and width
  less than `2 n`); the factory itself is not built here from the tower of
  `FTQCLean.FT.Tower`, whose theorems concern output distributions of measured circuits, not
  quantum states handed to another code.
* Sequential circuits: one gate (at most two teleportations, two ancillas) per time step. Gottesman
  notes that `W ^ γ` gates in parallel are allowed when `γ + α < 1`; not formalized.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*, Quantum Inf. Comput.
  14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1, Sections 6–8, eqs. (32)–(40);
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 10.4
  (overhead), Section 14.7.5, Chapter 16 (titled only).
-/

open Finset Filter Real ConstantOverhead

namespace ConstantOverheadTeleport

/-! ## The factory -/

section Factory

/-- **A concatenated factory has polylogarithmic overhead** (Gottesman `1310.2984v3`, Section 6,
from `ConcatThreshold.polylog_overhead`). Below the threshold `p < C⁻¹`, the simulation of a
circuit of `N` locations with `L` levels of concatenation fails with probability at most `ε₀`,
and if each level multiplies the width `w` by `S`, the factory has at most
`w (2 log (N / (C ε₀)) / log (1 / (C p))) ^ log₂ S` qubits. -/
theorem concat_factory_le {N S : ℕ} {ε₀ C p w : ℝ} (hN : 1 ≤ N) (hε₀ : 0 < ε₀) (hC : 0 < C)
    (hS : 2 ≤ S) (hp0 : 0 < p) (hp : p < C⁻¹) (hw : 0 ≤ w)
    (hregime : 1 / (C * p) ≤ (N : ℝ) / (C * ε₀)) :
    ∃ L : ℕ, (N : ℝ) * ConcatThreshold.levelErr C 2 p L ≤ ε₀ ∧
      w * (S : ℝ) ^ L ≤
        w * (2 * Real.log ((N : ℝ) / (C * ε₀)) / Real.log (1 / (C * p))) ^
          (Real.log (S : ℝ) / Real.log 2) := by
  obtain ⟨-, herr, -, hov⟩ := ConcatThreshold.polylog_overhead hN hε₀ hC hS hp0 hp hregime
  refine ⟨_, herr, mul_le_mul_of_nonneg_left ?_ hw⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  exact le_of_mul_le_mul_left hov hN0

/-- **Gottesman's eq. (34)**: with a factory of at most `C n (log (n / ε₀)) ^ a` qubits and the
block size in Gottesman's window `n ≤ (k / R) (log (k / (R ε₀))) ^ (-(a + 1))`, the factory uses
at most `C k / (R log (k / (R ε₀)))` qubits (in the regime `log (k / (R ε₀)) ≥ 1`). -/
theorem gottesman_factory_le {C a R n k ε₀ : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hR : 0 < R)
    (hk : 0 < k) (hε₀ : 0 < ε₀) (hn1 : ε₀ ≤ n) (hlog : 1 ≤ Real.log (k / (R * ε₀)))
    (hwin : n ≤ (k / R) * Real.log (k / (R * ε₀)) ^ (-(a + 1))) :
    C * n * Real.log (n / ε₀) ^ a ≤ C * k / (R * Real.log (k / (R * ε₀))) := by
  set K := k / (R * ε₀) with hKdef
  have hlK : 0 < Real.log K := lt_of_lt_of_le one_pos hlog
  have hn0 : 0 < n := lt_of_lt_of_le hε₀ hn1
  have hpow1 : Real.log K ^ (-(a + 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlog (by linarith)
  have hnk : n ≤ k / R := hwin.trans (mul_le_of_le_one_right (by positivity) hpow1)
  have hnK : n / ε₀ ≤ K := by
    rw [hKdef, div_le_div_iff₀ hε₀ (by positivity)]
    have := (le_div_iff₀ hR).1 hnk
    nlinarith
  have hl0 : 0 ≤ Real.log (n / ε₀) :=
    Real.log_nonneg ((one_le_div hε₀).2 hn1)
  have hlle : Real.log (n / ε₀) ≤ Real.log K :=
    Real.log_le_log (div_pos hn0 hε₀) hnK
  have hpa : Real.log (n / ε₀) ^ a ≤ Real.log K ^ a := Real.rpow_le_rpow hl0 hlle ha
  have hcomb : Real.log K ^ (-(a + 1)) * Real.log K ^ a = (Real.log K)⁻¹ := by
    rw [← Real.rpow_add hlK, show -(a + 1) + a = -1 by ring, Real.rpow_neg_one]
  calc C * n * Real.log (n / ε₀) ^ a
      ≤ C * ((k / R) * Real.log K ^ (-(a + 1))) * Real.log K ^ a := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hwin hC) hpa
          (Real.rpow_nonneg hl0 a) (mul_nonneg hC (by positivity))
    _ = C * (k / R) * (Real.log K)⁻¹ := by rw [mul_assoc C, mul_assoc C, ← hcomb]; ring
    _ = C * k / (R * Real.log K) := by field_simp

end Factory

/-! ## Asymptotics -/

section Asymptotics

/-- `x ^ α (c log x) ^ a ≤ η x` for all large `x`, when `α < 1`: the factories on blocks of
`x ^ α` qubits, with polylogarithmic overhead, are a vanishing fraction of `x`. -/
theorem eventually_rpow_mul_log_rpow_le {α a c η : ℝ} (hα : α < 1) (hc : 0 ≤ c)
    (hη : 0 < η) : ∀ᶠ x : ℝ in atTop, x ^ α * (c * Real.log x) ^ a ≤ η * x := by
  have hs : 0 < 1 - α := by linarith
  have hca : 0 ≤ c ^ a := Real.rpow_nonneg hc a
  have hc' : 0 < η / (c ^ a + 1) := by positivity
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).def hc',
    eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl0 a),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  have hxs : x ^ α * x ^ (1 - α) = x := by
    rw [← Real.rpow_add hx0, show α + (1 - α) = 1 by ring, Real.rpow_one]
  have hk : c ^ a * (η / (c ^ a + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc x ^ α * (c * Real.log x) ^ a = x ^ α * (c ^ a * Real.log x ^ a) := by
        rw [Real.mul_rpow hc hl0]
    _ ≤ x ^ α * (c ^ a * (η / (c ^ a + 1) * x ^ (1 - α))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hca)
          (Real.rpow_nonneg hx0.le _)
    _ = (c ^ a * (η / (c ^ a + 1))) * (x ^ α * x ^ (1 - α)) := by ring
    _ ≤ η * (x ^ α * x ^ (1 - α)) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
    _ = η * x := by rw [hxs]

/-- The same along the natural numbers. -/
theorem eventually_nat_rpow_mul_log_rpow_le {α a c η : ℝ} (hα : α < 1) (hc : 0 ≤ c)
    (hη : 0 < η) :
    ∀ᶠ W : ℕ in atTop, (W : ℝ) ^ α * (c * Real.log W) ^ a ≤ η * W :=
  tendsto_natCast_atTop_atTop.eventually (eventually_rpow_mul_log_rpow_le hα hc hη)

end Asymptotics

/-! ## The space and failure accounting -/

section Accounting

/-- The qubits of a factory delivering an ancilla of `n` qubits with failure probability `ε₀`,
`C_f n ^ b (log (n / ε₀)) ^ a`. For `b = 1` this is the model of `concat_factory_le`; an encoding
circuit whose locations act one after another on fresh qubits has a larger power `b`. -/
noncomputable def facQubits (Cf b a : ℝ) (n : ℕ) (ε₀ : ℝ) : ℝ :=
  Cf * (n : ℝ) ^ b * Real.log (n / ε₀) ^ a

/-- The failure target of each ancilla of a computation of depth `D`: `ε / (4 (D + 1))`, so that
the `2 D` ancillas fail with total probability at most `ε / 2`. -/
noncomputable def ancTarget (ε : ℝ) (D : ℕ) : ℝ := ε / (4 * ((D : ℝ) + 1))

/-- The Peierls bound of the record decoding of a teleportation on a block of at most `C_v n_m`
qubits (`ConstantOverheadTeleport.prob_badRun_le`, with the degree and distance of the family) is
at most the block-round failure `blockFail` of the family. -/
theorem peierlsBlockFail_le_blockFail (F : GoodLDPCFamily) (m : ℕ) {V r : ℝ}
    (hV : V ≤ F.C_v * F.n m) (hr0 : 0 ≤ r) (hr : r < peierlsThreshold F.Δ) :
    peierlsBlockFail V F.Δ (F.d m) r ≤ F.blockFail m r :=
  peierlsBlockFail_mono_vol hV F.hΔ_pos hr0 hr

/-- The space bound of `teleported_constant_overhead` for one width `W` and block `m`. -/
theorem space_le (F : GoodLDPCFamily) (κ m W D : ℕ) {α β A Cf b a ε η : ℝ} (hβ : 0 ≤ β)
    (hCf : 0 ≤ Cf) (hb : 0 ≤ b) (ha : 0 ≤ a) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (hW1 : 1 ≤ W) (hD : (D : ℝ) ≤ A * (W : ℝ) ^ β)
    (hnγ : (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α)
    (h3 : (W : ℝ) ^ α ≤ η / (2 * ((κ : ℝ) * F.γ + 1)) * W)
    (h4 : (W : ℝ) ^ (α * b) * ((α + β + 1) * Real.log W) ^ a ≤
      η / (4 * (Cf * (F.γ : ℝ) ^ b + 1)) * W)
    (h5 : 4 * F.γ * (A + 1) / ε ≤ (W : ℝ)) :
    (F.physQubits κ m W : ℝ) + 2 * facQubits Cf b a (F.n m) (ancTarget ε D) ≤
      ((κ : ℝ) / F.R + η) * W := by
  have hγ0 : (0 : ℝ) < F.γ := lt_of_lt_of_le one_pos F.hγ_ge
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
  have hW1' : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  have hn1 : (1 : ℝ) ≤ F.n m := by
    exact_mod_cast lt_of_lt_of_le (F.hk_pos m) (F.hk_le_n m)
  have hk1 : (1 : ℝ) ≤ F.k m := by exact_mod_cast F.hk_pos m
  have hB := F.numBlocks_le_add_one m W
  have hrate := F.div_k_le_inv_rate m
  have hk0 : (0 : ℝ) < F.k m := by linarith
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hmem : (F.physQubits κ m W : ℝ) ≤ (κ : ℝ) / F.R * W + κ * F.γ * (W : ℝ) ^ α := by
    unfold GoodLDPCFamily.physQubits
    push_cast
    calc (κ : ℝ) * F.numBlocks m W * F.n m ≤ κ * ((W : ℝ) / F.k m + 1) * F.n m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hκ0) (by linarith)
      _ = κ * W * (F.n m / F.k m) + κ * F.n m := by field_simp
      _ ≤ κ * W * (1 / F.R) + κ * (F.γ * (W : ℝ) ^ α) := by gcongr
      _ = (κ : ℝ) / F.R * W + κ * F.γ * (W : ℝ) ^ α := by ring
  have hmem' : (κ : ℝ) * F.γ * (W : ℝ) ^ α ≤ η / 2 * W := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ κ * F.γ)
    calc (κ : ℝ) * F.γ * (W : ℝ) ^ α
        ≤ κ * F.γ * (η / (2 * ((κ : ℝ) * F.γ + 1)) * W) := this
      _ = (κ * F.γ * η / (2 * ((κ : ℝ) * F.γ + 1))) * W := by ring
      _ ≤ η / 2 * W := by
          refine mul_le_mul_of_nonneg_right ?_ hW0.le
          rw [div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [hη, show (0 : ℝ) ≤ κ * F.γ by positivity]
  -- the factory
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hε₀ : 0 < ancTarget ε D := by unfold ancTarget; positivity
  have hε₀1 : ancTarget ε D ≤ 1 := by
    unfold ancTarget
    rw [div_le_one (by positivity)]
    nlinarith
  have hWβ : (1 : ℝ) ≤ (W : ℝ) ^ β := Real.one_le_rpow hW1' hβ
  have hnε : (F.n m : ℝ) / ancTarget ε D ≤ (W : ℝ) ^ (α + β + 1) := by
    have e1 : (F.n m : ℝ) / ancTarget ε D = F.n m * (4 * ((D : ℝ) + 1)) / ε := by
      unfold ancTarget
      field_simp
    rw [e1, div_le_iff₀ hε0]
    have hD1 : (D : ℝ) + 1 ≤ (A + 1) * (W : ℝ) ^ β := by
      rw [add_mul, one_mul]
      linarith
    have hWsplit : (W : ℝ) ^ (α + β + 1) = (W : ℝ) ^ α * (W : ℝ) ^ β * W := by
      rw [Real.rpow_add hW0, Real.rpow_add hW0, Real.rpow_one]
    rw [hWsplit]
    have h5' : 4 * F.γ * (A + 1) ≤ W * ε := (div_le_iff₀ hε0).1 h5
    calc (F.n m : ℝ) * (4 * ((D : ℝ) + 1))
        ≤ (F.γ * (W : ℝ) ^ α) * (4 * ((A + 1) * (W : ℝ) ^ β)) :=
          mul_le_mul hnγ (by linarith) (by positivity) (by positivity)
      _ = (4 * F.γ * (A + 1)) * ((W : ℝ) ^ α * (W : ℝ) ^ β) := by ring
      _ ≤ (W * ε) * ((W : ℝ) ^ α * (W : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_right h5' (by positivity)
      _ = (W : ℝ) ^ α * (W : ℝ) ^ β * W * ε := by ring
  have hlog0 : 0 ≤ Real.log ((F.n m : ℝ) / ancTarget ε D) :=
    Real.log_nonneg ((one_le_div hε₀).2 (hε₀1.trans hn1))
  have hlogle : Real.log ((F.n m : ℝ) / ancTarget ε D) ≤ (α + β + 1) * Real.log W := by
    calc Real.log ((F.n m : ℝ) / ancTarget ε D) ≤ Real.log ((W : ℝ) ^ (α + β + 1)) :=
          Real.log_le_log (div_pos (by linarith) hε₀) hnε
      _ = (α + β + 1) * Real.log W := Real.log_rpow hW0 _
  have hγb : (0 : ℝ) ≤ (F.γ : ℝ) ^ b := Real.rpow_nonneg hγ0.le b
  have hnb : (F.n m : ℝ) ^ b ≤ (F.γ : ℝ) ^ b * (W : ℝ) ^ (α * b) := by
    rw [Real.rpow_mul hW0.le, ← Real.mul_rpow hγ0.le (Real.rpow_nonneg hW0.le _)]
    exact Real.rpow_le_rpow (by linarith) hnγ hb
  have hfac : facQubits Cf b a (F.n m) (ancTarget ε D) ≤
      Cf * (F.γ : ℝ) ^ b * ((W : ℝ) ^ (α * b) * ((α + β + 1) * Real.log W) ^ a) := by
    unfold facQubits
    calc Cf * (F.n m : ℝ) ^ b * Real.log ((F.n m : ℝ) / ancTarget ε D) ^ a
        ≤ Cf * ((F.γ : ℝ) ^ b * (W : ℝ) ^ (α * b)) * ((α + β + 1) * Real.log W) ^ a :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnb hCf)
            (Real.rpow_le_rpow hlog0 hlogle ha) (Real.rpow_nonneg hlog0 a) (by positivity)
      _ = Cf * (F.γ : ℝ) ^ b * ((W : ℝ) ^ (α * b) * ((α + β + 1) * Real.log W) ^ a) := by ring
  have hfac' : 2 * facQubits Cf b a (F.n m) (ancTarget ε D) ≤ η / 2 * W := by
    have h4' := mul_le_mul_of_nonneg_left h4 (mul_nonneg hCf hγb)
    calc 2 * facQubits Cf b a (F.n m) (ancTarget ε D)
        ≤ 2 * (Cf * (F.γ : ℝ) ^ b * (η / (4 * (Cf * (F.γ : ℝ) ^ b + 1)) * W)) :=
          mul_le_mul_of_nonneg_left (hfac.trans h4') two_pos.le
      _ = (2 * (Cf * (F.γ : ℝ) ^ b) * η / (4 * (Cf * (F.γ : ℝ) ^ b + 1))) * W := by ring
      _ ≤ η / 2 * W := by
          refine mul_le_mul_of_nonneg_right ?_ hW0.le
          rw [div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [hη, mul_nonneg hCf hγb]
  calc (F.physQubits κ m W : ℝ) + 2 * facQubits Cf b a (F.n m) (ancTarget ε D)
      ≤ ((κ : ℝ) / F.R * W + κ * F.γ * (W : ℝ) ^ α) + η / 2 * W := add_le_add hmem hfac'
    _ ≤ ((κ : ℝ) / F.R * W + η / 2 * W) + η / 2 * W :=
        add_le_add_left (add_le_add_right hmem' _) _
    _ = ((κ : ℝ) / F.R + η) * W := by ring

/-- The failure bound of `teleported_constant_overhead` for one width `W` and block `m`. -/
theorem fail_le (F : GoodLDPCFamily) (m W D : ℕ) {α β A ε p : ℝ} (hα0 : 0 < α) (hβ : 0 ≤ β)
    (hA : 0 ≤ A) (hε0 : 0 < ε) (hW1 : 1 ≤ W) (hD : (D : ℝ) ≤ A * (W : ℝ) ^ β)
    (hm : (W : ℝ) ^ α < F.n m) (hbf0 : 0 ≤ F.blockFail m p)
    (hbm : 4 * A * (F.n m : ℝ) ^ ((1 + β) / α) * F.blockFail m p ≤ ε / 2) :
    ((F.numBlocks m W : ℝ) + 2) * D * F.blockFail m p + 2 * D * ancTarget ε D ≤ ε := by
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
  have hk1 : (1 : ℝ) ≤ F.k m := by exact_mod_cast F.hk_pos m
  have hB := F.numBlocks_le_add_one m W
  have hB4 : (F.numBlocks m W : ℝ) + 2 ≤ 4 * W := by
    have : (W : ℝ) / F.k m ≤ W := div_le_self hW0.le hk1
    have hW1' : (1 : ℝ) ≤ W := by exact_mod_cast hW1
    linarith
  have hWpow : (W : ℝ) ^ (1 + β) ≤ (F.n m : ℝ) ^ ((1 + β) / α) := by
    have e : (W : ℝ) ^ (1 + β) = ((W : ℝ) ^ α) ^ ((1 + β) / α) := by
      rw [← Real.rpow_mul hW0.le, mul_div_cancel₀ _ hα0.ne']
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hW0.le _) hm.le (by positivity)
  have hWD : ((F.numBlocks m W : ℝ) + 2) * D ≤ 4 * A * (F.n m : ℝ) ^ ((1 + β) / α) := by
    calc ((F.numBlocks m W : ℝ) + 2) * D ≤ (4 * W) * (A * (W : ℝ) ^ β) :=
          mul_le_mul hB4 hD hD0 (by positivity)
      _ = 4 * A * (W : ℝ) ^ (1 + β) := by
          rw [Real.rpow_add hW0, Real.rpow_one]
          ring
      _ ≤ 4 * A * (F.n m : ℝ) ^ ((1 + β) / α) :=
          mul_le_mul_of_nonneg_left hWpow (by positivity)
  have hfail : ((F.numBlocks m W : ℝ) + 2) * D * F.blockFail m p ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right hWD hbf0).trans hbm
  have hanc : 2 * D * ancTarget ε D ≤ ε / 2 := by
    unfold ancTarget
    rw [show 2 * (D : ℝ) * (ε / (4 * ((D : ℝ) + 1))) = ε / 2 * ((D : ℝ) / ((D : ℝ) + 1)) by
      field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  linarith

/-- **Gottesman's constant-overhead theorem with teleported gates and ancilla factories**
(`arXiv:1310.2984v3`, Theorem 1 and its proof in Section 7: the space and failure accounting).
Let `F` be a constant-rate LDPC family of super-logarithmic distance, `0 < α < 1`, let the
factories use `C_f n ^ b (log (n / ε₀)) ^ a` qubits for an ancilla of `n` qubits and failure `ε₀`
with `α b < 1`, and let `p` be below the Peierls threshold. For every polynomial depth
`D ≤ A W ^ β`, accuracy `ε ∈ (0, 1]` and `η > 0`, every sufficiently wide sequential circuit of
width `W` has a block
size `m` with `W ^ α < n_m ≤ γ W ^ α` such that the memory and two factories use at most
`(κ / R + η) W` qubits, and the union bound over the block-rounds of the memory, the
teleportation records of the `D` gates and their `2 D` ancillas is at most `ε`. -/
theorem teleported_constant_overhead (F : GoodLDPCFamily) (κ : ℕ) {α β A Cf b a ε η p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hCf : 0 ≤ Cf) (hb : 0 ≤ b)
    (hαb : α * b < 1) (ha : 0 ≤ a)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ) :
    ∃ W₀ : ℕ, ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, F.k m ≤ W ∧ (W : ℝ) ^ α < F.n m ∧ (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α ∧
        (F.physQubits κ m W : ℝ) + 2 * facQubits Cf b a (F.n m) (ancTarget ε D) ≤
          ((κ : ℝ) / F.R + η) * W ∧
        ((F.numBlocks m W : ℝ) + 2) * D * F.blockFail m p + 2 * D * ancTarget ε D ≤ ε := by
  -- the Peierls ratio and the per-block failure
  set r := peierlsRatio F.Δ p with hrdef
  have hr0 : 0 ≤ r := peierlsRatio_nonneg _ _
  have hr1 : r < 1 := (peierlsRatio_lt_one_iff F.hΔ_pos hp0).2 hp
  have hγ0 : (0 : ℝ) < F.γ := lt_of_lt_of_le one_pos F.hγ_ge
  set K₁ := F.C_v / (Real.exp 1 * F.Δ) / (1 - r) with hK₁def
  have hK₁ : 0 ≤ K₁ := by
    have := F.hCv_pos
    have : 0 < 1 - r := by linarith
    positivity
  have hbf : ∀ m, F.blockFail m p = K₁ * F.n m * r ^ F.d m := by
    intro m
    simp only [GoodLDPCFamily.blockFail, peierlsBlockFail, hK₁def, hrdef]
    field_simp
  have hn_pos : ∀ m, 0 < F.n m := fun m => lt_of_lt_of_le (F.hk_pos m) (F.hk_le_n m)
  -- the blocks large enough for the failure bound
  have htend := tendsto_rpow_mul_pow_zero_of_superlog hn_pos F.d_growth
    (C := 4 * A * K₁) (β := (1 + β) / α + 1) (by positivity) hr0 hr1
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 (ε / 2) (by positivity))
  set Bd : ℕ := (range (M + 1)).sup F.n
  -- the eventual conditions on the width
  have hc : (0 : ℝ) ≤ α + β + 1 := by linarith
  have hE1 : ∀ᶠ W : ℕ in atTop, (Bd : ℝ) < (W : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  have hE2 := eventually_nat_rpow_mul_log_rpow_le (a := 0) hα1 hc
    (show (0 : ℝ) < 1 / F.γ by positivity)
  have hE3 := eventually_nat_rpow_mul_log_rpow_le (a := 0) hα1 hc
    (show (0 : ℝ) < η / (2 * ((κ : ℝ) * F.γ + 1)) by positivity)
  have hE4 := eventually_nat_rpow_mul_log_rpow_le (a := a) hαb hc
    (show (0 : ℝ) < η / (4 * (Cf * (F.γ : ℝ) ^ b + 1)) by positivity)
  have hE5 : ∀ᶠ W : ℕ in atTop, 4 * F.γ * (A + 1) / ε ≤ (W : ℝ) ∧ 1 ≤ W :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and (eventually_ge_atTop 1)
  obtain ⟨W₀, hW₀⟩ := eventually_atTop.1 ((((hE1.and hE2).and hE3).and hE4).and hE5)
  refine ⟨W₀, fun W D hW hD => ?_⟩
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, hW1⟩ := hW₀ W hW
  simp only [Real.rpow_zero, mul_one] at h2 h3
  -- the block size: the smallest block above `W ^ α`
  have hex : ∃ m, (W : ℝ) ^ α < F.n m := by
    obtain ⟨m, hm⟩ := (F.k_tendsto.eventually_gt_atTop ⌈(W : ℝ) ^ α⌉₊).exists
    refine ⟨m, lt_of_le_of_lt (Nat.le_ceil _) ?_⟩
    exact_mod_cast lt_of_lt_of_le hm (F.hk_le_n m)
  classical
  obtain ⟨m, hm, hmin⟩ : ∃ m, (W : ℝ) ^ α < F.n m ∧ ∀ m' < m, ¬ (W : ℝ) ^ α < F.n m' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  have hMm : M < m := by
    by_contra hle
    push Not at hle
    have hnm : F.n m ≤ Bd := le_sup (f := F.n) (mem_range.2 (Nat.lt_succ_of_le hle))
    have : (F.n m : ℝ) ≤ Bd := by exact_mod_cast hnm
    linarith
  have hprev : (F.n (m - 1) : ℝ) ≤ (W : ℝ) ^ α := not_lt.1 (hmin (m - 1) (by omega))
  have hnγ : (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α := by
    have hj := F.jump_le (m - 1)
    rw [show m - 1 + 1 = m by omega] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left hprev hγ0.le)
  have hγW : F.γ * (W : ℝ) ^ α ≤ W := by
    have := mul_le_mul_of_nonneg_left h2 hγ0.le
    rwa [← mul_assoc, mul_one_div_cancel hγ0.ne', one_mul] at this
  have hkW : F.k m ≤ W := by
    have : (F.k m : ℝ) ≤ W := le_trans (by exact_mod_cast F.hk_le_n m) (hnγ.trans hγW)
    exact_mod_cast this
  refine ⟨m, hkW, hm, hnγ, space_le F κ m W D hβ hCf hb ha hε0 hε1 hη hW1 hD hnγ h3 h4 h5,
    fail_le F m W D hα0 hβ hA hε0 hW1 hD hm (by rw [hbf]; positivity) ?_⟩
  have hn0 : (0 : ℝ) < F.n m := by exact_mod_cast hn_pos m
  have hpow : (F.n m : ℝ) ^ ((1 + β) / α) * F.n m = (F.n m : ℝ) ^ ((1 + β) / α + 1) := by
    rw [Real.rpow_add hn0, Real.rpow_one]
  calc 4 * A * (F.n m : ℝ) ^ ((1 + β) / α) * F.blockFail m p
      = 4 * A * K₁ * (F.n m : ℝ) ^ ((1 + β) / α + 1) * r ^ F.d m := by rw [hbf, ← hpow]; ring
    _ ≤ ε / 2 := (hM m hMm.le).le

end Accounting

end ConstantOverheadTeleport

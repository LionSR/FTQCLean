/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import FTQCLean.FT.LocalDecoder.Hierarchical.MessageCost

/-!
# Quantum memories corrected by sites with polylogarithmic memory and few gates

Machines with nearest-neighbour signals on `(ℤ/L)^D` as in `GateMemory.lean`, now for the decoder
that relays one message for every direction (`MessageDecoder.lean`).

* `MsgDecoder.rule`: the machine of a `MsgDecoder`, with its bits and gates.
* `polylog_memory`: for every `a ≥ 1` there is a constant `C` such that for arbitrarily large `L`
  and `T` there is a machine with at most `C (log₂ L)²` bits on every site and at most `C log₂ L`
  gates for every site and round, such that the memory fails with probability at most
  `2 (T+1) L^D exp(-A L^(1-1/a) / 20)` for all local stochastic noise of rate `exp(-A)`,
  `A ≥ 2040 (D+1)`, on data and measurements.

All local parameters are the same number `R = (17 K)^a`, `K = 40 (D+1) 3^(D+1)`, so that the number
of levels is of order `log L`. The exponent of `L` can be any number below `1`, but the constant `C`
grows with `a`, and `1` itself is not reached with polylogarithmic memory. E. Lake,
arXiv:2510.08056, and Selub, Bhardwaj and Lake, arXiv:2609.11457, have an unspecified exponent
`β > 0` for simpler machines, in the second case with less memory. Here the circuits depend on the
site and the round, the sites have a common clock, the gates have no errors, and the latency is of
order `L`.
-/

open Finset Peeling UnionFind Pipeline

namespace LocalDecoder.Memory

open Torus

variable {D L T : ℕ} [NeZero L] {dec : StDecoder D L T} {ℓ β μ g go : ℕ}

namespace MsgDecoder

/-- **The machine of a decoder.** A site stores its state and the last outcome. -/
def machine (G : MsgDecoder dec ℓ β μ g go) : StreamMachine (Site D L) F2 (G.W × F2) SiteAdj where
  init x := (G.state 0 0 x, 0)
  next t x a s := (G.step t x (if t ≤ T then a + (s x).2 else 0) (s x).1
    fun d => G.send d (s (nbSite x d)).1, a)
  next_congr t x a s s' h0 h := by
    rw [h0]
    congr 2
    funext d
    rw [h _ (siteAdj_nbSite x d)]

omit [NeZero L] in
theorem machine_run (G : MsgDecoder dec ℓ β μ g go) (m : ℕ → Site D L → F2) (t : ℕ)
    (x : Site D L) : G.machine.run m t x =
      (G.state (stSyn T (change m)) t x, if t = 0 then 0 else m (t - 1) x) := by
  induction t generalizing x with
  | zero => exact Prod.ext (G.state_zero _ _ x) rfl
  | succ t ih =>
    refine Prod.ext ?_ rfl
    rw [G.state_step]
    change G.step t x _ _ _ = _
    simp only [ih]
    rfl

/-- The corrections on the edges at a site, from its state. -/
def read (G : MsgDecoder dec ℓ β μ g go) (t : ℕ) (x : Site D L) (s : G.W × F2) (i : Fin D) : F2 :=
  G.out t x s.1 i

omit [NeZero L] in
/-- The bits and gates of the machine. -/
def rule (G : MsgDecoder dec ℓ β μ g go) :
    SiteRule G.machine G.read (β + 1) (1 + (g + D * go)) where
  κ := G.κ ⊕ Unit
  fin := @instFintypeSum _ _ G.finκ _
  card_κ := by
    let := G.finκ
    rw [Fintype.card_sum, G.card_κ, Fintype.card_unit]
  bits := Sum.elim (fun j s => G.bits j s.1) fun _ s => s.2
  bits_inj s s' h := Prod.ext (G.bits_inj _ _ fun j => h (.inl j)) (h (.inr ()))
  cost t x := by
    classical
    let Arg := F2 × (Site D L → G.W × F2)
    let bits : G.κ ⊕ Unit → G.W × F2 → F2 := Sum.elim (fun j s => G.bits j s.1) fun _ s => s.2
    set I : Set (BitFn Arg) := ruleInputs bits x with hI
    let inp : BitFn Arg := fun a => if t ≤ T then a.1 + (a.2 x).2 else 0
    let φ : Arg → F2 × G.W × (Fin D × Bool → G.U) := fun a =>
      (inp a, (a.2 x).1, fun d => G.send d (a.2 (nbSite x d)).1)
    let new : Arg → G.W := fun a => G.step t x (φ a).1 (φ a).2.1 (φ a).2.2
    have h1 : Cost I {inp} 1 := by
      by_cases ht : t ≤ T
      · have h2 : inp = fun a => a.1 + (a.2 x).2 := funext fun a => ite_eq_left ht
        rw [h2]
        exact (Cost.of_mem (n := 0) (Or.inl rfl)).op₂ (· + ·) (Cost.of_mem (n := 0)
          (f := fun a : Arg => (a.2 x).2) (Or.inr ⟨x, .inr (), Or.inl rfl, rfl⟩))
      · have h2 : inp = fun _ => 0 := funext fun a => ite_eq_right ht
        rw [h2]
        exact Cost.zero
    have h2 : Cost (I ∪ {inp}) (Set.range fun j a => G.bits j (new a)) g := by
      refine (((G.step_cost t x).pull φ).mono_left ?_).mono le_rfl ?_
      · rintro _ ⟨f, hf | ⟨j, rfl⟩ | ⟨⟨d, j⟩, rfl⟩, rfl⟩
        · rw [Set.mem_singleton_iff.1 hf]; exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨x, .inl j, Or.inl rfl, rfl⟩)
        · obtain ⟨j', hj'⟩ := G.send_bits d j
          refine Or.inl (Or.inr ⟨nbSite x d, .inl j', Or.inr (siteAdj_nbSite x d), ?_⟩)
          funext a
          exact hj' _
      · rintro _ ⟨j, rfl⟩
        exact ⟨_, ⟨j, rfl⟩, rfl⟩
    have h3 : Cost (I ∪ {inp} ∪ Set.range fun j a => G.bits j (new a))
        ((fun (i : Fin D) (a : Arg) => G.out t x (new a) i) ''
          ((univ : Finset (Fin D)) : Set (Fin D))) (#(univ : Finset (Fin D)) * go) := by
      refine Cost.family univ fun i _ => ?_
      refine (((G.out_cost t x i).pull new).mono_left ?_).mono le_rfl ?_
      · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact Or.inr ⟨j, rfl⟩
      · rintro _ rfl
        exact ⟨_, rfl, rfl⟩
    refine (h1.comp ((h2.trans h3).trans (Cost.of_subset (n := 0)
      (F := {fun a : Arg => a.1}) ?_))).mono (by simp) ?_
    · rintro _ rfl
      exact Or.inl (Or.inl (Or.inl rfl))
    · rintro _ (⟨j | j, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl (Or.inl ⟨j, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨i, mem_coe.2 (mem_univ i), rfl⟩)

/-- If the decoder corrects the error, the memory does not fail. -/
theorem not_fails (G : MsgDecoder dec ℓ β μ g go) {z : Fault D L T → F2} (hz : Corrects dec z) :
    ¬ MachineFails G.machine G.read T ℓ z := by
  have hσ : stSyn T (change (outcome z)) = bd stEnds z := by rw [stSyn_change, relBd_st_eq]
  have htotal : (fun e : Site D L × Fin D => accum z T e + ∑ t ∈ range (T + 1 + ℓ),
      G.read t e.1 (G.machine.run (outcome z) (t + 1) e.1) e.2) =
        proj D L T (z + dec (bd stEnds z)) := by
    funext ⟨x, i⟩
    rw [accum_last, map_add, Pi.add_apply]
    congr 1
    simp only [read, machine_run, hσ]
    exact G.computes _ x i
  unfold MachineFails
  simp only [htotal, not_not]
  refine ⟨?_, hz.2⟩
  funext x
  rw [relBd_proj, relBd_st_eq, hz.1]
  simp

end MsgDecoder

/-! ### All levels -/

/-- The bits of the smallest machine. -/
def baseBits (D L₀ : ℕ) : ℕ := (2 * (6 * L₀) + 1) ^ D * (localDelay D L₀ + 6 * L₀)

/-- A bound for the bits of a level. -/
def unitBits (D R : ℕ) : ℕ := levelBits D (14 * R + 3) + baseBits D R

/-- A bound for the gates of a level. -/
def unitGates (D R : ℕ) : ℕ :=
  parCost D R (14 * R + 3) + D * (msgOutCost D R (14 * R + 3) + locCost D R)

/-- **The hierarchical decoder with `m` levels and equal parameters**: the bits grow quadratically
and the gates linearly with `m`. -/
theorem exists_msg_hier {D : ℕ} (hD : 0 < D) {R : ℕ} (T₀ : ℕ) [NeZero R] (hR : 3 ≤ R) (m : ℕ) :
    ∃ β μ g go, Nonempty (MsgDecoder (hier D R T₀ (List.replicate m R))
      (siteLat D R (List.replicate m R)) β μ g go) ∧ μ ≤ (m + 1) * unitBits D R ∧
        β ≤ (2 * D + 1) * (m + 1) ^ 2 * unitBits D R ∧ g ≤ 2 * m * unitGates D R ∧
          D * go ≤ unitGates D R := by
  induction m with
  | zero =>
    refine ⟨_, _, _, _, ⟨msgLocal hD R T₀ R⟩, ?_, ?_, Nat.zero_le _, ?_⟩
    · rw [zero_add, one_mul]
      exact Nat.le_add_left _ _
    · calc baseBits D R ≤ unitBits D R := Nat.le_add_left _ _
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    · exact (Nat.mul_le_mul_left D (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)
  | succ m ih =>
    obtain ⟨β, μ, g, go, ⟨G⟩, h1, h2, h3, h4⟩ := ih
    have hS : 3 ≤ side R (List.replicate m R) := by
      rw [side_replicate]
      exact hR.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have h5 : levelBits D (14 * R + 3) ≤ unitBits D R := Nat.le_add_right _ _
    refine ⟨_, _, _, _, ⟨msgCompose hD (rounds_cons T₀ R (List.replicate m R)) (Nat.succ_pos _)
      rfl R (by omega) (by omega) hS G⟩, ?_, ?_, ?_, ?_⟩
    · calc _ ≤ unitBits D R + (m + 1) * unitBits D R := Nat.add_le_add h5 h1
        _ = _ := by ring
    · calc _ ≤ unitBits D R + (2 * D + 1) * (m + 1) ^ 2 * unitBits D R +
            D * 2 * ((m + 1) * unitBits D R) :=
            Nat.add_le_add (Nat.add_le_add h5 h2) (Nat.mul_le_mul_left _ h1)
        _ = (1 + (2 * D + 1) * (m + 1) ^ 2 + D * 2 * (m + 1)) * unitBits D R := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le (D * m)])
    · calc _ ≤ unitGates D R + (2 * m * unitGates D R + unitGates D R) :=
            Nat.add_le_add (Nat.le_add_right _ _) (Nat.add_le_add h3 h4)
        _ = _ := by ring
    · exact (Nat.mul_le_mul_left D (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)

/-! ### The theorem -/

open Classical in
/-- **A memory with polylogarithmic sites and an almost linear exponent.** For every `D` and `a ≥ 1`
there is `C` such that for arbitrarily large `L` and `T` there is a machine with nearest-neighbour
signals, at most `C (log₂ L)²` bits on every site, at most `C log₂ L` gates for every site and
round, and latency less than `(14D+11) L`, such that the memory fails within the `T + 1` rounds
with probability at most `2 (T+1) L^D exp(-A L^(1-1/a) / 20)` for all local stochastic noise of
rate `exp(-A)`, `A ≥ 2040 (D+1)`, on data and measurements. -/
theorem polylog_memory {D : ℕ} (hD : 0 < D) {a : ℕ} (ha : 1 ≤ a) : ∃ C : ℕ, ∀ X : ℕ,
    ∃ (L T : ℕ) (_ : NeZero L), X ≤ L ∧ X ≤ T ∧
      ∃ (B : Type) (M : StreamMachine (Site D L) F2 B SiteAdj)
        (read : ℕ → Site D L → B → Fin D → F2) (β g ℓ : ℕ), Nonempty (SiteRule M read β g) ∧
        β ≤ C * Nat.log 2 L ^ 2 ∧ g ≤ C * Nat.log 2 L ∧ ℓ < (14 * D + 11) * L ∧
        ∀ A : ℝ, 2040 * ((D : ℝ) + 1) ≤ A → ∀ w : Finset (Fault D L T) → ℝ,
          IsLocalStochastic w (fun _ => Real.exp (-A)) →
            ∑ Φ with MachineFails M read T ℓ (F2.indicator Φ), w Φ ≤ 2 * (T + 1) * (L : ℝ) ^ D *
              Real.exp (-(A * (L : ℝ) ^ (1 - 1 / (a : ℝ)) / 20)) := by
  have hK : 40 ≤ lossK D := by
    have : 1 ≤ (D + 1) * 3 ^ (D + 1) := Nat.mul_pos (Nat.succ_pos _) (by positivity)
    unfold lossK; omega
  set q := 17 * lossK D with hq
  set R := q ^ a with hRdef
  have hqR : q ≤ R := Nat.le_self_pow (by omega) q
  have hR : lossK D ≤ R := by omega
  have : NeZero R := ⟨by omega⟩
  refine ⟨(2 * D + 1) * unitBits D R + 1 + 2 * (unitGates D R + 1), fun X => ?_⟩
  set m := X
  set Rs := List.replicate m R with hRs
  obtain ⟨β, μ, g, go, ⟨G⟩, -, h2, h3, h4⟩ := exists_msg_hier hD X (by omega : 3 ≤ R) m
  have hT : ∀ Rs : List ℕ, X + 1 ≤ rounds X Rs + 1 := fun Rs => by
    induction Rs with
    | nil => exact le_rfl
    | cons R Rs ih =>
      rw [rounds_cons]
      exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hside := side_replicate R m
  have hpow := pow_le_of_eq hside
  have hS : R ≤ side R Rs := by
    rw [hRs, hside]; exact Nat.le_mul_of_pos_left _ (by positivity)
  -- the number of levels is at most `log₂ L`
  have hlog : m + 1 ≤ Nat.log 2 (side R Rs) := by
    refine Nat.le_log_of_pow_le (by norm_num) (le_trans ?_ hpow)
    exact Nat.pow_le_pow_left (by omega) _
  set l := Nat.log 2 (side R Rs)
  have hl : 1 ≤ l := by omega
  refine ⟨side R Rs, rounds X Rs, inferInstance, ?_, Nat.le_of_succ_le_succ (hT Rs), G.W × F2,
    G.machine, G.read, _, _, siteLat D R Rs, ⟨G.rule⟩, ?_, ?_, ?_, fun A hA w hw => ?_⟩
  · calc X ≤ m + 1 := Nat.le_succ _
      _ ≤ l := hlog
      _ ≤ side R Rs := Nat.log_le_self _ _
  · have h5 : (m + 1) ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left hlog 2
    have h6 : 1 ≤ l ^ 2 := Nat.one_le_pow _ _ hl
    calc β + 1 ≤ (2 * D + 1) * l ^ 2 * unitBits D R + l ^ 2 :=
          Nat.add_le_add (h2.trans (by gcongr)) h6
      _ = ((2 * D + 1) * unitBits D R + 1) * l ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · calc 1 + (g + D * go) ≤ 1 + (2 * m * unitGates D R + unitGates D R) :=
          Nat.add_le_add_left (Nat.add_le_add h3 h4) _
      _ ≤ 2 * (m + 1) * (unitGates D R + 1) := by nlinarith [Nat.zero_le (unitGates D R)]
      _ ≤ 2 * l * (unitGates D R + 1) := by gcongr
      _ = 2 * (unitGates D R + 1) * l := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · have := siteLat_le (D := D) (by omega : 1 ≤ R) Rs
    omega
  · have h1 := suppresses_hier (T₀ := X) hD (by omega : 2 ≤ R) Rs
      (fun R' h => (List.eq_of_mem_replicate h).symm ▸ hR) hA w hw
    have hlen : Rs.length = m := List.length_replicate
    rw [hlen] at h1
    have h5 : ((X : ℝ) + 1) ≤ rounds X Rs + 1 := by exact_mod_cast hT Rs
    have h6 : (R : ℝ) ≤ side R Rs := by exact_mod_cast hS
    have hA0 : 0 ≤ A := by
      have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      nlinarith
    -- the loss is at most `L^(1/a)`
    have hL0 : (0 : ℝ) < side R Rs := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (side R Rs))
    have hloss : (17 * (lossK D : ℝ)) ^ m ≤ (side R Rs : ℝ) ^ (1 / (a : ℝ)) := by
      have h7 : (q ^ m) ^ a ≤ side R Rs := by
        calc (q ^ m) ^ a = R ^ m := by rw [hRdef, ← pow_mul, ← pow_mul, mul_comm]
          _ ≤ R ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
          _ ≤ _ := hpow
      have h8 : ((17 * (lossK D : ℝ)) ^ m) ^ a ≤ (side R Rs : ℝ) := by
        have : (((q ^ m) ^ a : ℕ) : ℝ) ≤ side R Rs := by exact_mod_cast h7
        rw [hq] at this
        push_cast at this
        exact this
      have h9 : (0 : ℝ) ≤ (17 * (lossK D : ℝ)) ^ m := by positivity
      have ha0 : a ≠ 0 := by omega
      calc (17 * (lossK D : ℝ)) ^ m
          = (((17 * (lossK D : ℝ)) ^ m) ^ a) ^ (1 / (a : ℝ)) := by
            rw [one_div, Real.pow_rpow_inv_natCast h9 ha0]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h8 (by positivity)
    have hexp : A * (side R Rs : ℝ) ^ (1 - 1 / (a : ℝ)) / 20 ≤
        A * side R Rs / (20 * (17 * lossK D) ^ m) := by
      have hpos : (0 : ℝ) < (17 * (lossK D : ℝ)) ^ m := by
        have : (0 : ℝ) < lossK D := by exact_mod_cast (by omega : 0 < lossK D)
        positivity
      rw [Real.rpow_sub hL0, Real.rpow_one, div_le_div_iff₀ (by norm_num) (by positivity)]
      have h10 : (side R Rs : ℝ) / (side R Rs : ℝ) ^ (1 / (a : ℝ)) *
          (17 * (lossK D : ℝ)) ^ m ≤ side R Rs := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)]
        exact mul_le_mul_of_nonneg_left hloss hL0.le
      calc _ = A * 20 * ((side R Rs : ℝ) / (side R Rs : ℝ) ^ (1 / (a : ℝ)) *
            (17 * (lossK D : ℝ)) ^ m) := by ring
        _ ≤ A * 20 * side R Rs := mul_le_mul_of_nonneg_left h10 (by positivity)
        _ = _ := by ring
    refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ).trans
      (h1.trans (by gcongr))
    simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
    refine ⟨F2.indicator Φ, fun e he => ?_, fun hc => G.not_fails hc hΦ⟩
    by_contra h
    exact he (by simp only [F2.indicator, ite_eq_right h])

end LocalDecoder.Memory

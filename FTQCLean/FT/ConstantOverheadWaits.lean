/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadUniversal
import FTQCLean.FT.Tower.WordWaits

/-!
# Constant overhead for all Clifford + `T` circuits, with all waits in the factories

`FTQCLean.FT.ConstantOverheadUniversal` has Gottesman's theorem for all circuits of Hadamard, `T`,
`T†` and controlled-NOT gates, but the qubits of its factories wait without faults. Here every qubit
of a factory has a location in every time step from its first to its last location, and all of them
can be faulty.

## Main statements

* `ConstantOverheadProtocol.constant_overhead_waits_output`,
  `ConstantOverheadProtocol.constant_overhead_waits_law`: `constant_overhead_word_output` and
  `constant_overhead_word_law` with these factories.
* `ConstantOverheadProtocol.constant_overhead_universal_waits_law` (**Gottesman's Main Theorem, with
  faults at all waits of the factories**).

The numbers differ from those without waits. The noise rate has to be below other constants, and the
blocks have `n ≤ γ W ^ α` qubits with `α < 1/4` instead of `α < 1/2`, because the factories are
larger. Every `α > 0` is enough for the main theorem. The restrictions are listed at
`constant_overhead_universal_waits_law`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Main Theorem and Sections 3–7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadTeleport
  ConstantOverheadCircuit ConstantOverheadCSS ConstantOverheadMemory ExtractionSchedule STower
  MagicRealize CDist DistillTower

namespace ConstantOverheadProtocol

/-- The constant in the size of the factories of a step with all their waits, for circuits of at
most `N n ^ 2` gates and qubits, summed over the possible gates of the step. -/
noncomputable def waitConst (N : ℕ) : ℝ :=
  24192 * N ^ 2 * (4 * (2 * (Real.log N / Real.log 2) + 4) / Real.log 2) ^ (27 : ℝ)

theorem waitConst_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ waitConst N := by
  have h1 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold waitConst
  positivity

/-- The size of the factories of a step in the form of `facQubits`. -/
theorem wait_size_le {a K n : ℕ} (ha : 1 ≤ a) (hK : 1 ≤ K) (hn : 1 ≤ n) {ε₀ : ℝ} (h0 : 0 < ε₀)
    (h1 : ε₀ ≤ 1 / 2) :
    a * (2 * (12096 * ((K * n ^ 2 : ℕ) : ℝ) ^ 2 *
      (4 * Real.logb 2 (((K * n ^ 2 : ℕ) : ℝ) ^ 2 / (ε₀ / a))) ^ 27)) ≤
        facQubits (waitConst (a * K)) 4 27 n ε₀ := by
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (1 : ℝ) ≤ a * K := one_le_mul_of_one_le_of_one_le har hKr
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy : Real.log 2 ≤ Real.log (n / ε₀) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ h0).2 (by linarith))
  have hla : 0 ≤ Real.log a := Real.log_nonneg har
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hKr
  have hln : 0 ≤ Real.log n := Real.log_nonneg hnr
  have hle : 0 ≤ -Real.log ε₀ := neg_nonneg.2 (Real.log_nonpos h0.le (by linarith))
  have e1 : Real.log (n / ε₀) = Real.log n - Real.log ε₀ := Real.log_div (by positivity) h0.ne'
  have e2 : Real.log (((K * n ^ 2 : ℕ) : ℝ) ^ 2 / (ε₀ / a)) =
      Real.log a + 2 * Real.log K + 4 * Real.log n - Real.log ε₀ := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_div h0.ne' (by positivity)]
    push_cast
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have e3 : Real.log ((a * K : ℕ) : ℝ) = Real.log a + Real.log K := by
    push_cast
    exact Real.log_mul (by positivity) (by positivity)
  have h2 : Real.log (((K * n ^ 2 : ℕ) : ℝ) ^ 2 / (ε₀ / a)) ≤
      (2 * (Real.log (a * K : ℕ) / Real.log 2) + 4) * Real.log (n / ε₀) := by
    have h3 : Real.log (a * K : ℕ) ≤ Real.log (a * K : ℕ) / Real.log 2 * Real.log (n / ε₀) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ l2]
      exact mul_le_mul_of_nonneg_left hy (by rw [e3]; positivity)
    rw [e2, add_mul, mul_assoc]
    linarith
  have h4 : 0 ≤ Real.log (((K * n ^ 2 : ℕ) : ℝ) ^ 2 / (ε₀ / a)) := by rw [e2]; linarith
  have h5 : 4 * Real.logb 2 (((K * n ^ 2 : ℕ) : ℝ) ^ 2 / (ε₀ / a)) ≤
      4 * (2 * (Real.log (a * K : ℕ) / Real.log 2) + 4) / Real.log 2 * Real.log (n / ε₀) := by
    rw [Real.logb, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right l2]
    linarith
  have h6 : 0 ≤ 4 * Real.logb 2 (((K * n ^ 2 : ℕ) : ℝ) ^ 2 / (ε₀ / a)) := by
    rw [Real.logb]
    positivity
  have h7 := pow_le_pow_left₀ h6 h5 27
  rw [mul_pow _ (Real.log (n / ε₀))] at h7
  have h8 : (a : ℝ) ≤ a ^ 2 := le_self_pow₀ har (by norm_num)
  unfold facQubits waitConst
  rw [show ((n : ℝ) ^ (4 : ℝ)) = (n : ℝ) ^ 4 by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
    show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  calc _ = a * (24192 * (K : ℝ) ^ 2 * (n : ℝ) ^ 4) *
        (4 * Real.logb 2 (((K * n ^ 2 : ℕ) : ℝ) ^ 2 / (ε₀ / a))) ^ 27 := by push_cast; ring
    _ ≤ a ^ 2 * (24192 * (K : ℝ) ^ 2 * (n : ℝ) ^ 4) *
        ((4 * (2 * (Real.log (a * K : ℕ) / Real.log 2) + 4) / Real.log 2) ^ 27 *
          Real.log (n / ε₀) ^ 27) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h8 (by positivity)) h7 (pow_nonneg h6 _)
        (by positivity)
    _ = _ := by push_cast; ring

section Word

variable (F : CSSLDPCFamily)

open scoped Classical in
/-- **Gottesman's constant-overhead theorem for Clifford + `T` circuits, with faults at all waits of
the factories** (Gottesman `1310.2984v3`, Main Theorem, Sections 3–7). The setting is that of
`constant_overhead_word_output`. The factories are the towers `CDist.wordTower`, which have a
location for every step in which a qubit waits (`CDist.tight_wordTower`), and the law `μ` covers
these locations. The errors of the factories sit at the places `DistillTower.Consumer.errPlacesW`
by `CDist.wordTower_out`.

The restrictions are those of `constant_overhead_universal_waits_law`. Also, the active blocks of a
step do not depend on the outcomes, and the theorem does not sum over the branches. -/
theorem constant_overhead_waits_output {C : ∀ m, CSSCode (F.Q m)}
    (hC : ∀ m, IsCodeOf (C m) (F.Pp m) (F.Pb m)) (S κ c a K : ℕ) (ha : 1 ≤ a)
    {α β A ε η p : ℝ} (hα0 : 0 < α) (hα : α * 4 < 1) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hp0 : 0 ≤ p) (hp1 : p ≤ TInj.waitThreshold / 2)
    (hp : (c + a * 1777164) * p < histThreshold F S) :
    ∃ W₀ : ℕ, ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m k : ℕ, F.k m ≤ W ∧ (W : ℝ) ^ α < F.n m ∧ (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α ∧
        ((F.spacetimeFamily 0).physQubits κ m W : ℝ) +
            2 * facQubits (waitConst (a * (K + 956))) 4 27 (F.n m)
              (ancTarget ε (2 * (D + 1) ^ 2)) ≤ (κ / F.R + η) * W ∧
        ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S)
          (decP : ∀ T, Decoder (spacetime (F.Pp m) T))
          (decB : ∀ T, Decoder (spacetime (F.Pb m) T)),
          IsMeasuringCSS (F.Pp m).H (F.Pb m).H τp τb →
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop,
          (∀ t, #(univ.filter (act t)) ≤ 2) → 0 < D → (∀ b, ¬ act (D - 1) b) →
        ∀ (Sg : ∀ t : Fin D, StabCode (ActReg act (F.Q m) t))
          (G : ∀ x : Fin D × Fin a, List (RGate (ActReg act (F.Q m) x.1))),
          (∀ x, (G x).length ≤ K * F.n m ^ 2) →
        ∀ pt : Fin ((F.spacetimeFamily 0).numBlocks m W) → Fin D, Function.Injective pt →
        ∀ P : List (RGate (F.Q m)), P.length ≤ K * F.n m ^ 2 →
        ∃ V : ∀ x : Fin D × Fin a, List (RGate (Fin 2 × ActReg act (F.Q m) x.1)),
          (∀ x, ∃ z : ℂ, z ≠ 0 ∧ wordState (V x).get =
            z • vecState (wordMat (G x) * (Sg x.1).projector)) ∧
          (∀ t, ∑ i, (#(wordTower (V (t, i)).get k k).X.C.used : ℝ)
            ≤ facQubits (waitConst (a * (K + 956))) 4 27 (F.n m)
              (ancTarget ε (2 * (D + 1) ^ 2))) ∧
          (#(wordTower P.get k k).X.C.used : ℝ) ≤
            facQubits (waitConst (a * (K + 956))) 4 27 (F.n m) (ancTarget ε (2 * (D + 1) ^ 2)) ∧
          ∀ {X : Type} [Fintype X] [DecidableEq X]
            (d : X → RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
              (F.Cb m) S D), (∀ r, #{x | d x = r} ≤ c) →
          ∀ {μ : Finset (X ⊕ Σ x, (wordTower (facWord V P x).get k k).X.C.L) → ℝ},
            IsLocalStochastic μ (fun _ => p) →
          ∀ {adv : Finset (X ⊕ Σ x, (wordTower (facWord V P x).get k k).X.C.L) →
              (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
                (F.Cb m) S D → Pauli2) → ℝ},
            (∀ Φ e, 0 ≤ adv Φ e) → (∀ Φ, ∑ e, adv Φ e = 1) →
            ∑ Φ, ∑ e, (if ¬ CircuitExactOutput (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
              (regRealize (Consumer.errPlacesW (fun x => wordEnd (facWord V P x).get)
                (fun _ => Fac.depth k) k d (facPlace act pt) Φ) e)
              then μ Φ * adv Φ e else 0) ≤ ε := by
  set N : ℕ := a * (K + 956) with hNd
  have hN : 1 ≤ N := Nat.mul_pos ha (by omega)
  obtain ⟨W₀, hW₀⟩ := constant_overhead_circuit_output F hC S κ
    (Cf := waitConst N) (b := 4) (a := 27) hα0 (by linarith) hβ hA (waitConst_nonneg hN)
    (by norm_num) hα (by norm_num) hε0 hε1 hη (by positivity) hp
  refine ⟨W₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hn1, hn2, hspace, h⟩ := hW₀ W D hW hD
  have hn : 1 ≤ F.n m := (F.hk_pos m).trans_le (F.hk_le_n m)
  set ε₀ := ancTarget ε (2 * (D + 1) ^ 2) with hε₀
  have hD0 : (0 : ℝ) ≤ (2 * (D + 1) ^ 2 : ℕ) := Nat.cast_nonneg _
  have hε₀0 : 0 < ε₀ := by rw [hε₀, ancTarget]; positivity
  have hε₀1 : ε₀ ≤ 1 / 2 := by
    rw [hε₀, ancTarget, div_le_iff₀ (by positivity)]
    linarith
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := one_pos.trans_le har
  have hM1 : 1 ≤ (K + 956) * F.n m ^ 2 := Nat.mul_pos (by omega) (pow_pos hn 2)
  obtain ⟨k, hk'⟩ := exists_level_waits hM1 (div_pos hε₀0 ha0)
    ((div_le_self hε₀0.le har).trans hε₀1)
  have hx0 : 0 ≤ Real.logb 2 ((((K + 956) * F.n m ^ 2 : ℕ) : ℝ) ^ 2 / (ε₀ / a)) := by
    have h3 : (1 : ℝ) ≤ (((K + 956) * F.n m ^ 2 : ℕ) : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast hM1)
    exact Real.logb_nonneg (by norm_num) ((one_le_div (div_pos hε₀0 ha0)).2
      (((div_le_self hε₀0.le har).trans (hε₀1.trans (by norm_num))).trans h3))
  have hsize := wait_size_le (K := K + 956) (n := F.n m) ha (by omega) hn hε₀0 hε₀1
  refine ⟨m, k, hk, hn1, hn2, hspace,
    fun τp τb decP decB hτ hdP hdB act hact hDpos hlast Sg G hG pt hpt P hP => ?_⟩
  have hcard : ∀ t, Fintype.card (ActReg act (F.Q m) t) ≤ 2 * F.n m := fun t => by
    rw [Fintype.card_prod, Fintype.card_subtype]
    exact Nat.mul_le_mul (hact t) (F.card_Q m)
  choose V z hz hl hV using fun x => exists_word_ancilla (Sg x.1) (G x)
  have hL : ∀ x, (V x).length + Fintype.card (Fin 2 × ActReg act (F.Q m) x.1) ≤
      (K + 956) * F.n m ^ 2 := fun x => by
    have h1 := hcard x.1
    have h2 := Nat.pow_le_pow_left h1 2
    have h3 : F.n m ≤ F.n m ^ 2 := Nat.le_self_pow (by norm_num) _
    have h4 := hl x
    have h5 := hG x
    rw [Fintype.card_prod, Fintype.card_fin]
    rw [mul_pow] at h2
    nlinarith
  have hLP : P.length + Fintype.card (F.Q m) ≤ (K + 956) * F.n m ^ 2 := by
    have h1 := F.card_Q m
    have h3 : F.n m ≤ F.n m ^ 2 := Nat.le_self_pow (by norm_num) _
    nlinarith
  refine ⟨V, fun x => ⟨z x, hz x, (foldl_finRange_get (V x) _).trans (hV x)⟩, fun t => ?_, ?_, ?_⟩
  · refine (sum_le_card_nsmul _ _ (2 * (12096 * (((K + 956) * F.n m ^ 2 : ℕ) : ℝ) ^ 2 *
      (4 * Real.logb 2 ((((K + 956) * F.n m ^ 2 : ℕ) : ℝ) ^ 2 / (ε₀ / a))) ^ 27))
        fun i _ => ?_).trans ?_
    · have h1 : (#(wordTower (V (t, i)).get k k).X.C.used : ℝ) ≤
          2 * Fintype.card (wordTower (V (t, i)).get k k).X.C.L := by
        exact_mod_cast Circuit.card_used_le _
      exact h1.trans (mul_le_mul_of_nonneg_left (hk' (V (t, i)).get (hL (t, i))).2 (by norm_num))
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact hsize
  · have h1 : (#(wordTower P.get k k).X.C.used : ℝ) ≤
        2 * Fintype.card (wordTower P.get k k).X.C.L := by
      exact_mod_cast Circuit.card_used_le _
    refine (h1.trans (mul_le_mul_of_nonneg_left (hk' P.get hLP).2 (by norm_num))).trans
      (le_trans ?_ hsize)
    exact le_mul_of_one_le_left (by positivity) har
  · intro X _ _ d hd μ hw adv ha0' ha1
    obtain ⟨adv', h0, h1, h2⟩ := exists_adversary
      (Consumer.errPlacesW (fun x => wordEnd (facWord V P x).get) (fun _ => Fac.depth k) k d
        (facPlace act pt)) hw.nonneg ha0' ha1
    rw [h2 fun ω e => ¬ CircuitExactOutput (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
      (regRealize ω e)]
    have hNear := Consumer.isNearLS_errPlacesW (fun x => wordEnd (facWord V P x).get)
      (fun _ => Fac.depth k) k hw hp0 hp1 d hd (card_facPlace_le ha act pt)
    refine h τp τb decP decB hτ hdP hdB act hact hDpos hlast hNear ?_ h0 h1
    have hfac : ∀ x, (wordEnd (facWord V P x).get).failWeight (Fac.depth k) k p ≤ ε₀ / a
      | .inl x => (hk' (V x).get (hL x)).1 p hp0 hp1
      | .inr _ => (hk' P.get hLP).1 p hp0 hp1
    refine (sum_le_card_nsmul _ _ (ε₀ / a) fun x _ => hfac x).trans ?_
    have hcD : (Fintype.card (Fin ((F.spacetimeFamily 0).numBlocks m W)) : ℝ) ≤ D := by
      exact_mod_cast (Fintype.card_le_of_injective pt hpt).trans (Fintype.card_fin D).le
    have h5 : ε₀ / a ≤ ε₀ := div_le_self hε₀0.le har
    have h6 : 0 ≤ ε₀ / a := (div_pos hε₀0 ha0).le
    rw [card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [add_mul, mul_assoc, mul_div_cancel₀ _ ha0.ne', two_mul, add_mul]
    exact add_le_add le_rfl (mul_le_mul hcD h5 h6 (Nat.cast_nonneg D))

open scoped Classical in
/-- **The outcome law of adaptive Clifford + `T` circuits, with faults at all waits of the
factories** (Gottesman `1310.2984v3`, Main Theorem, Sections 3–7): `constant_overhead_word_law` with
the factories of `constant_overhead_waits_output`. If the ideal computation has the outcome law `l`
on every record that the noise can cause (`AdaptiveRun.HasIdealLaw`), then the outcome law of the
noisy computation differs from `l` by at most `ε` in total variation distance. -/
theorem constant_overhead_waits_law {C : ∀ m, CSSCode (F.Q m)}
    (hC : ∀ m, IsCodeOf (C m) (F.Pp m) (F.Pb m)) (S κ c a K : ℕ) (ha : 1 ≤ a)
    {α β A ε η p : ℝ} (hα0 : 0 < α) (hα : α * 4 < 1) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hp0 : 0 ≤ p) (hp1 : p ≤ TInj.waitThreshold / 2)
    (hp : (c + a * 1777164) * p < histThreshold F S) :
    ∃ W₀ : ℕ, ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m k : ℕ, F.k m ≤ W ∧ (W : ℝ) ^ α < F.n m ∧ (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α ∧
        ((F.spacetimeFamily 0).physQubits κ m W : ℝ) +
            2 * facQubits (waitConst (a * (K + 956))) 4 27 (F.n m)
              (ancTarget ε (2 * (D + 1) ^ 2)) ≤ (κ / F.R + η) * W ∧
        ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S)
          (decP : ∀ T, Decoder (spacetime (F.Pp m) T))
          (decB : ∀ T, Decoder (spacetime (F.Pb m) T)),
          IsMeasuringCSS (F.Pp m).H (F.Pb m).H τp τb →
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop,
          (∀ t, #(univ.filter (act t)) ≤ 2) → 0 < D → (∀ b, ¬ act (D - 1) b) →
        ∀ (G : ∀ x : Fin D × Fin a, List (RGate (ActReg act (F.Q m) x.1))),
          (∀ x, (G x).length ≤ K * F.n m ^ 2) →
        ∀ pt : Fin ((F.spacetimeFamily 0).numBlocks m W) → Fin D, Function.Injective pt →
        ∀ P : List (RGate (F.Q m)), P.length ≤ K * F.n m ^ 2 →
        ∃ V : ∀ x : Fin D × Fin a, List (RGate (Fin 2 × ActReg act (F.Q m) x.1)),
          (∀ x, ∃ z : ℂ, z ≠ 0 ∧ wordState (V x).get =
            z • vecState (wordMat (G x) *
              (blockCSS {b // act x.1 b} (C m)).toStabCode.projector)) ∧
          (∀ t, ∑ i, (#(wordTower (V (t, i)).get k k).X.C.used : ℝ)
            ≤ facQubits (waitConst (a * (K + 956))) 4 27 (F.n m)
              (ancTarget ε (2 * (D + 1) ^ 2))) ∧
          (#(wordTower P.get k k).X.C.used : ℝ) ≤
            facQubits (waitConst (a * (K + 956))) 4 27 (F.n m) (ancTarget ε (2 * (D + 1) ^ 2)) ∧
          ∀ {X : Type} [Fintype X] [DecidableEq X]
            (d : X → RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
              (F.Cb m) S D), (∀ r, #{x | d x = r} ≤ c) →
          ∀ {μ : Finset (X ⊕ Σ x, (wordTower (facWord V P x).get k k).X.C.L) → ℝ},
            IsLocalStochastic μ (fun _ => p) →
          ∀ {adv : Finset (X ⊕ Σ x, (wordTower (facWord V P x).get k k).X.C.L) →
              (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
                (F.Cb m) S D → Pauli2) → ℝ},
            (∀ Φ e, 0 ≤ adv Φ e) → (∀ Φ, ∑ e, adv Φ e = 1) →
          ∀ {O : Type} [Fintype O] [DecidableEq O]
            (run : ∀ Φ e, AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
              (regRealize (Consumer.errPlacesW (fun x => wordEnd (facWord V P x).get)
                (fun _ => Fac.depth k) k d (facPlace act pt) Φ) e) O),
            (∀ Φ e r (t : Fin D), ∃ i, ((run Φ e).steps r t).U = wordMat (G (t, i))) →
          ∀ Ψ₀ ∈ (blockCSS (Fin ((F.spacetimeFamily 0).numBlocks m W)) (C m)).toStabCode.codeSpace,
            sqNorm Ψ₀ = 1 →
          ∀ l : O → ℝ, (∀ v, 0 ≤ l v) → ∑ v, l v = 1 →
            (∀ Φ e, (run Φ e).HasIdealLaw Ψ₀ l) →
            ∑ v, |∑ Φ, ∑ e, μ Φ * adv Φ e * (run Φ e).law Ψ₀ v - l v| ≤ 2 * ε := by
  obtain ⟨W₀, hW₀⟩ := constant_overhead_waits_output F hC S κ c a K ha hα0 hα hβ hA hε0 hε1 hη hp0
    hp1 hp
  refine ⟨W₀, fun W D hW hD => ?_⟩
  obtain ⟨m, k, hk, hn1, hn2, hspace, h⟩ := hW₀ W D hW hD
  refine ⟨m, k, hk, hn1, hn2, hspace,
    fun τp τb decP decB hτ hdP hdB act hact hDpos hlast G hG pt hpt P hP => ?_⟩
  obtain ⟨V, hV, hs, hsP, h⟩ := h τp τb decP decB hτ hdP hdB act hact hDpos hlast
    (fun t => (blockCSS {b // act t b} (C m)).toStabCode) G hG pt hpt P hP
  refine ⟨V, hV, hs, hsP, fun {X} _ _ d hd μ hw adv ha0 ha1 O _ _ run hrun Ψ₀ hΨ₀ h1 l hl hl1
    hid => ?_⟩
  have h := h d hd hw ha0 ha1
  exact AdaptiveRun.sum_abs_mean_law_le hτ hw.nonneg hw.sum_eq_one ha0 ha1 run (fun Φ e r t => by
    obtain ⟨i, hi⟩ := hrun Φ e r t
    rw [hi]
    exact wordMat_mem _) hΨ₀ h1 hl hl1 hid h

open scoped Classical in
/-- **Gottesman's constant-overhead theorem for all Clifford + `T` circuits, with faults at all
waits of the factories** (Gottesman `1310.2984v3`, Main Theorem, Sections 3–7). The statement is
that of `constant_overhead_universal_law`, where all symbols are explained. The difference is in the
factories: they are the towers `CDist.wordTower`.

* From its first to its last location, every qubit of a factory has a location in every time step
  (`STower.TInj.Tight`). The law `μ` covers all of them, so a qubit that waits can have a fault in
  every step.
* A gate of a factory with `k` levels that depends on outcomes acts more than `270 ^ k` steps after
  them (`STower.TInj.Lag`). The classical computer has this time to decode, and the qubits wait
  meanwhile, with faults.

The bounds on the noise are smaller, and `α < 1/4`.

Restrictions:

* The faults of a factory are Pauli faults that do not depend on its measurement outcomes.
* The classical computation has no faults. Its size is not bounded, so it is not proved that
  `270 ^ k` steps are enough for it. In the main computation it takes no time.
* The time that a factory needs is not compared with the length of a step of the main computation.
  The bound on the space is for the factories of two steps. If a factory runs for longer than one
  step, the gates need a larger distance, with steps without gates between them.
* The outputs of a factory can wait before their use. These waits are not listed in the factory.
  They can be put in `X`. -/
theorem constant_overhead_universal_waits_law {C : ∀ m, CSSCode (F.Q m)}
    (hC : ∀ m, IsCodeOf (C m) (F.Pp m) (F.Pb m))
    (hCk : ∀ m, F.k m ≤ (C m).toStabCode.numLogical) (S κ c : ℕ)
    {α β A ε η p : ℝ} (hα0 : 0 < α) (hα : α * 4 < 1) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hp0 : 0 ≤ p) (hp1 : p ≤ TInj.waitThreshold / 2)
    (hp : (c + 3554328) * p < histThreshold F S) :
    ∃ W₀ : ℕ, ∀ W N : ℕ, W₀ ≤ W → (N + 1 : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m k : ℕ, F.k m ≤ W ∧ (W : ℝ) ^ α < F.n m ∧ (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α ∧
        ((F.spacetimeFamily 0).physQubits κ m W : ℝ) +
            2 * facQubits (waitConst (2 * (314 + 956))) 4 27 (F.n m)
              (ancTarget ε (2 * (2 * (W + N + 1) + 1) ^ 2)) ≤ (κ / F.R + η) * W ∧
        ∃ (pt : Fin ((F.spacetimeFamily 0).numBlocks m W) → Fin (2 * (W + N + 1)))
          (E : Encoding (Fin ((F.spacetimeFamily 0).numBlocks m W)) (C m) W),
          Function.Injective pt ∧ (∀ b, (pt b).val < W) ∧
        ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S)
          (decP : ∀ T, Decoder (spacetime (F.Pp m) T))
          (decB : ∀ T, Decoder (spacetime (F.Pb m) T)),
          IsMeasuringCSS (F.Pp m).H (F.Pb m).H τp τb →
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ L : List (RGate (Fin W)), L.length ≤ N →
        ∃ (act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop)
          (G : ∀ x : Fin (2 * (W + N + 1)) × Fin 2, List (RGate (ActReg act (F.Q m) x.1)))
          (V : ∀ x : Fin (2 * (W + N + 1)) × Fin 2, List (RGate (Fin 2 × ActReg act (F.Q m) x.1))),
          (∀ t, #(univ.filter (act t)) ≤ 2) ∧ (∀ t < 2 * W, ∀ b, ¬ act t b) ∧
          (∀ x, (G x).length ≤ 314 * F.n m ^ 2) ∧
          (∀ x, liftMat (actE (F.Q m) (act x.1)) (wordMat (G x)) * wordMat E.word =
            wordMat E.word * wordMat ((core (layers L) x.1 x.2).map (RGate.map E.place))) ∧
          (∀ x, ∃ z : ℂ, z ≠ 0 ∧ wordState (V x).get =
            z • vecState (wordMat (G x) *
              (blockCSS {b // act x.1 b} (C m)).toStabCode.projector)) ∧
          (∀ t, ∑ i, (#(wordTower (V (t, i)).get k k).X.C.used : ℝ)
            ≤ facQubits (waitConst (2 * (314 + 956))) 4 27 (F.n m)
              (ancTarget ε (2 * (2 * (W + N + 1) + 1) ^ 2))) ∧
          (#(wordTower E.blockWord.get k k).X.C.used : ℝ) ≤
            facQubits (waitConst (2 * (314 + 956))) 4 27 (F.n m)
              (ancTarget ε (2 * (2 * (W + N + 1) + 1) ^ 2)) ∧
          (∀ x, (wordTower (facWord V E.blockWord x).get k k).Tight ∧
            (wordTower (facWord V E.blockWord x).get k k).Lag (270 ^ k + 3)) ∧
        ∃ (ctrl : Record (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m) (F.Cb m) act
              (2 * (W + N + 1)) → ℕ → Fin 2)
          (frame : Record (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m) (F.Cb m) act
              (2 * (W + N + 1)) → Symp (Fin ((F.spacetimeFamily 0).numBlocks m W) × F.Q m) F2),
          (∀ (t : ℕ) r r', (∀ i : Fin (2 * (W + N + 1)), i.val < t → r i = r' i) →
            ctrl r t = ctrl r' t) ∧
          (∀ e, (∃ run : AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act e (Fin W → F2),
            (∀ r (t : Fin (2 * (W + N + 1))), (run.steps r t).U = wordMat (G (t, ctrl r t))) ∧
              run.read = fun r y => E.out (y + Symp.x (frame r))) ∧
            ∀ run : AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act e (Fin W → F2),
              (∀ r (t : Fin (2 * (W + N + 1))), (run.steps r t).U = wordMat (G (t, ctrl r t))) →
              run.HasIdealState (E.state []) frame (E.state L)) ∧
          ∀ {X : Type} [Fintype X] [DecidableEq X]
            (d : X → RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
              (F.Cb m) S (2 * (W + N + 1))), (∀ r, #{x | d x = r} ≤ c) →
          ∀ {μ : Finset (X ⊕ Σ x, (wordTower (facWord V E.blockWord x).get k k).X.C.L) → ℝ},
            IsLocalStochastic μ (fun _ => p) →
          ∀ {adv : Finset (X ⊕ Σ x, (wordTower (facWord V E.blockWord x).get k k).X.C.L) →
              (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
                (F.Cb m) S (2 * (W + N + 1)) → Pauli2) → ℝ},
            (∀ Φ e, 0 ≤ adv Φ e) → (∀ Φ, ∑ e, adv Φ e = 1) →
          ∀ run : ∀ Φ e, AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
              (regRealize (Consumer.errPlacesW (fun x => wordEnd (facWord V E.blockWord x).get)
                (fun _ => Fac.depth k) k d (facPlace act pt) Φ) e) (Fin W → F2),
            (∀ Φ e r (t : Fin (2 * (W + N + 1))),
              ((run Φ e).steps r t).U = wordMat (G (t, ctrl r t))) →
            (∀ Φ e, (run Φ e).read = fun r y => E.out (y + Symp.x (frame r))) →
            ∑ v, |∑ Φ, ∑ e, μ Φ * adv Φ e * (run Φ e).law (E.state []) v -
              ‖(wordMat L *ᵥ Pi.single 0 1) v‖ ^ 2| ≤ 2 * ε := by
  obtain ⟨W₀, hW₀⟩ := constant_overhead_waits_law F hC S κ c 2 314 one_le_two hα0 hα
    (β := max β 1) (A := 2 * (A + 1)) (hβ.trans (le_max_left _ _)) (by positivity) hε0 hε1 hη hp0
    hp1 (by push_cast; linarith)
  refine ⟨max W₀ 1, fun W N hW hN => ?_⟩
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast (le_max_right W₀ 1).trans hW
  have hD : ((2 * (W + N + 1) : ℕ) : ℝ) ≤ 2 * (A + 1) * (W : ℝ) ^ max β 1 := by
    have h1 : (W : ℝ) ^ β ≤ (W : ℝ) ^ max β 1 :=
      Real.rpow_le_rpow_of_exponent_le hW1 (le_max_left _ _)
    have h2 : (W : ℝ) ≤ (W : ℝ) ^ max β 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hW1 (le_max_right β 1)
    have h3 := mul_le_mul_of_nonneg_left h1 hA
    push_cast
    linarith
  obtain ⟨m, k, hk, hn1, hn2, hspace, h⟩ := hW₀ W (2 * (W + N + 1)) ((le_max_left _ _).trans hW) hD
  have hb : (F.spacetimeFamily 0).numBlocks m W ≤ W :=
    Nat.ceil_le.2 (div_le_self (Nat.cast_nonneg W) (by exact_mod_cast F.hk_pos m))
  let pt : Fin ((F.spacetimeFamily 0).numBlocks m W) → Fin (2 * (W + N + 1)) := fun b =>
    ⟨b.val, by omega⟩
  have hpt : Function.Injective pt := fun b b' h =>
    Fin.ext (show (pt b).val = (pt b').val from congrArg Fin.val h)
  obtain ⟨s⟩ := exists_place F m W
  obtain ⟨E, hc⟩ := exists_controller (C m) (hCk m) s (W + N)
  refine ⟨m, k, hk, hn1, hn2, hspace, pt, E, hpt, fun b => b.isLt.trans_le hb,
    fun τp τb decP decB hτ hdP hdB L hL => ?_⟩
  have hL' : (layers L).length ≤ W + N := by rw [length_layers]; omega
  obtain ⟨G, hG1, hG3, hrun⟩ := hc (layers L) hL'
  rw [reduceOption_layers] at hrun
  have hn : 1 ≤ F.n m := (F.hk_pos m).trans_le (F.hk_le_n m)
  have hlen : ∀ t i, (G t i).length ≤ 314 * F.n m ^ 2 := fun t i =>
    length_le_of (hG1 t i) (F.card_Q m) hn
  have hact : ∀ t, #(univ.filter (actOf s (layers L) t)) ≤ 2 := fun t => card_actOf_le s _ t
  have hP : E.blockWord.length ≤ 314 * F.n m ^ 2 := E.length_blockWord.trans
    (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (F.card_Q m) 2))
  obtain ⟨V, hV, hs, hsP, h⟩ := h τp τb decP decB hτ hdP hdB (actOf s (layers L)) hact (by omega)
    (fun b => not_actOf s _ (by omega) b) (fun x => G x.1 x.2) (fun x => hlen _ _) pt hpt
    E.blockWord hP
  obtain ⟨ctrl, frame, hc1, hc2⟩ := hrun (Pp := F.Pp m) (τp := τp) (Pb := F.Pb m) (τb := τb)
    decP decB
  exact ⟨actOf s (layers L), fun x => G x.1 x.2, V, hact, fun t ht b => not_actOf_layers s L ht b,
    fun x => hlen _ _, fun x => hG3 _ _, hV, hs, hsP,
    fun _ => ⟨tight_wordTower _ _ _, lag_wordTower _ _ _⟩, ctrl, frame, hc1, hc2,
    fun {X} _ _ d hd μ hw adv ha0 ha1 run hr1 hr2 =>
      h d hd hw ha0 ha1 run (fun Φ e r t => ⟨_, hr1 Φ e r t⟩) (E.state []) (E.mem [])
        (E.sqNorm_state []) _ (fun v => sq_nonneg _) (sum_ket0 L) fun Φ e =>
          cast (congrArg _ (funext (E.law_state L)))
            (((hc2 _).2 _ (hr1 Φ e)).hasIdealLaw (hr2 Φ e))⟩

end Word

end ConstantOverheadProtocol

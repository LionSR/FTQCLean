/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.UnivThreshold
import FTQCLean.FT.Universal.Adaptive.Family
import FTQCLean.FT.Universal.Adaptive.InstrumentReuse

/-!
# Circuits of instruments on the square grid and on two lines at the rates of Section 15.2.3

The computations of Definition 10.1 are circuits whose locations are preparations, gates, general
quantum channels and measurements in any basis, chosen by the outcomes of the earlier steps. This
file carries the rates that `AGP.Grid.univFamily` tolerates over to them. A circuit of instruments
is replaced by its dilation with reused ancillas (`CRec.dilR`), this by an adaptive word of `H`,
`S`, `T`, `CNOT` with intermediate measurements (`CRec.cword`), and the word by the routed circuit
with magic slots (`BS5Fac.adaptF`), which is simulated with the `[[7, 1, 3]]` code. The words are
fixed before the rates and depend only on the instruments and on a number `n`; the ideal law is
approximated, so this is a theorem on accuracies `ε` and not a `ProtocolFamily`.

## Main definitions

* `AGP.Grid.instrF`: the circuit with magic slots of a circuit of instruments.

## Main statements

* `AGP.Grid.threshold_instrument`: **the four rates of `AGP.Grid.univFamily` are tolerated by all
  circuits of instruments**, with polynomial overhead.
* `AGP.Grid.placed_instrF`: every level of the simulation is placed on the grid or on two lines.

**Scope restriction (Pauli noise):** as for `AGP.Grid.univFamily`, a fault path carries arbitrary
Pauli faults; see `docs/paper-gaps/local_threshold_values.tex`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Theorem 10.4, Sections 15.1.1, 15.2.2 and 15.2.3.
-/

open Finset

/-- **A readout computed from another readout**: its law is the image of the law. -/
theorem CRec.brLaw_comp {ι R Out Out' : Type} [Fintype ι] [DecidableEq ι] [Fintype R]
    [DecidableEq R] [Fintype Out] [DecidableEq Out] [DecidableEq Out']
    (rd : (ι → F2) → (R → F2) → Out) (f : Out → Out') (l : List (CRec.BStep ι R)) (y : Out') :
    CRec.brLaw (fun x ρ => f (rd x ρ)) l y = ∑ t with f t = y, CRec.brLaw rd l t := by
  unfold CRec.brLaw
  refine Eq.trans (sum_congr rfl fun ρ _ => Eq.trans (sum_congr rfl fun x _ => ?_) sum_comm)
    sum_comm
  rw [sum_ite_eq]
  simp

namespace AGP

namespace Grid

open BS5Fac (roundsU FCirc adaptF wf_adaptF tol_adaptF)
open CRec (ALetter ILoc IsICircuit RK RA RV dilR dRdR cword cRd aLaw awLaw iLaw)
open MagicRealize (RGate)
open HilbertMB.MemTower.FProg (polyBound polyBound_comp_pow sizeT
  exists_half_pow_le_log)

/-! ### The circuit with magic slots of a circuit of instruments -/

section Circuit

variable {K : Type} [Fintype K] [DecidableEq K] {κ O A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, Nonempty (κ k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)] [∀ k, Fintype (A k)]
  [∀ k, DecidableEq (A k)] {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

/-- **The circuit with magic slots of a circuit of instruments** `c` (Gottesman, Definition 10.1 and
Section 15.1.1): that of the adaptive word compiled from the dilation of `c` with the words `ws` of
the controlled unitaries of its kinds. Its readout keeps the final measurements of the qubits of `c`
and the records of `c`. -/
noncomputable def instrF (m : K → ℕ) (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c)
    (ws : ∀ k, List (RGate (RK κ O m k ⊕ RA A k))) : FCirc (ι ⊕ R → F2) :=
  adaptF (cword (dilR m c hc) ws) fun x ρ => dRdR (cRd x ρ)

variable (m : K → ℕ) (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c)
  (ws : ∀ k, List (RGate (RK κ O m k ⊕ RA A k)))

omit [Fintype K] [Fintype ι] [Fintype R] in
theorem nodup_slot_cword_dilR :
    ((cword (dilR m c hc) ws).filterMap ALetter.slot).Nodup := by
  rw [CRec.filterMap_slot_cword]
  exact (dilR m c hc).nodup

theorem wf_instrF : (instrF m c hc ws).WF := wf_adaptF (nodup_slot_cword_dilR m c hc ws) _

theorem plainF_instrF : PlainF (instrF m c hc ws) :=
  plainF_adaptF _ (nodup_slot_cword_dilR m c hc ws)

/-- **The law of the compiled circuit** is close to that of the circuit of instruments if that of
the compiled word is close to that of the dilation. -/
theorem statDist_instr_le [∀ k, DecidableEq (κ k)] {m : K → ℕ}
    {J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2)}
    {out : ∀ k a, (J k a).Index → O k → F2}
    {V : ∀ k, A k → Matrix.unitaryGroup (κ k ⊕ (O k ⊕ Fin (m k)) → F2) ℂ}
    (hV : CRec.IsDilation J out V) (ws : ∀ k, List (RGate (RK κ O m k ⊕ RA A k))) :
    statDist (awLaw (cword (dilR m c hc) ws).get fun x ρ => dRdR (cRd x ρ))
        (iLaw J out c.flatten) ≤
      statDist (awLaw (cword (dilR m c hc) ws).get cRd) (aLaw (RV V) (dilR m c hc)) := by
  have h1 : iLaw J out c.flatten = fun y => ∑ t with dRdR t = y, aLaw (RV V) (dilR m c hc) t :=
    funext fun y => CRec.iLaw_eq_sum_dilR hV c hc y
  have h2 : (awLaw (cword (dilR m c hc) ws).get fun x ρ => dRdR (cRd x ρ)) =
      fun y => ∑ t with dRdR t = y, awLaw (cword (dilR m c hc) ws).get cRd t :=
    funext fun y => CRec.brLaw_comp cRd dRdR _ y
  rw [h1, h2]
  exact statDist_map_le dRdR _ _

theorem size_instrF_le : (instrF m c hc ws).size ≤ 5 * Fintype.card (instrF m c hc ws).Q :=
  size_adaptF_le _

/-- **Every level of the simulation is a circuit on the square grid or on two lines.** -/
theorem placed_instrF (tw : Bool) (l : ℕ) :
    PlacedA tw (lev tw (routeX (roundsU (wf_instrF m c hc ws) l)) l).1
      (lev tw (routeX (roundsU (wf_instrF m c hc ws) l)) l).2 :=
  (placed_routeC (plain_roundsU _ (plainF_instrF m c hc ws) l) tw).lev l

/-- The size of the routed circuit with bare magic states in its number of qubits. -/
theorem card_routeX_instrF_le :
    Fintype.card (routeX (roundsU (wf_instrF m c hc ws) 0)).1.L ≤
      750 * Fintype.card (instrF m c hc ws).Q ^ 3 := by
  have h := card_routeX_roundsU_le_pow (wf_instrF m c hc ws) (size_instrF_le m c hc ws) 0
  rwa [pow_zero, mul_one] at h

/-- **The number of qubits of the circuit with magic slots** is at most a constant times the size
of the circuit and its number of records if the words have at most `E` times as many letters as the
dilation has locations. -/
theorem card_Q_instrF_le [Nonempty ι] {E : ℝ} (hE : 0 ≤ E)
    (hw : ((cword (dilR m c hc) ws).length : ℝ) ≤ E * (dilR m c hc).size) {A₀ : ℕ}
    (hA : ∀ k, Fintype.card (κ k) ≤ A₀) :
    (Fintype.card (instrF m c hc ws).Q : ℝ) ≤
      ((1 + Fintype.card (Σ k, O k ⊕ Fin (m k))) * (1 + Fintype.card (Σ k, RA A k)) +
        (1 + Fintype.card (Σ k, Fin (m k))) +
        36 * (1 + Fintype.card (Σ k, O k ⊕ Fin (m k))) * (1 + A₀) * E) *
          (sizeT ILoc.foot c + Fintype.card R : ℕ) := by
  have h1 : (Fintype.card (instrF m c hc ws).Q : ℝ) ≤ _ := Nat.cast_le.mpr (card_Q_adaptF_le
    (l := cword (dilR m c hc) ws) fun x ρ => (dRdR (cRd x ρ) : ι ⊕ R → F2))
  have h2 : ((dilR m c hc).size : ℝ) ≤ _ := Nat.cast_le.mpr (CRec.size_dilR_le (m := m) c hc hA)
  have h3 : c.flatten.length + 1 ≤ sizeT ILoc.foot c := by
    have := Fintype.card_pos (α := ι)
    unfold sizeT
    omega
  have h4 : Fintype.card ι ≤ sizeT ILoc.foot c := by
    unfold sizeT
    omega
  refine h1.trans ?_
  rw [Fintype.card_sum (α := CRec.AQ O m ι ι), Fintype.card_prod (CRec.AQ O m ι ι),
    Fintype.card_sum (α := ι), Fintype.card_prod ι, Fintype.card_sum (α := R), Fintype.card_prod,
    Fintype.card_fin]
  set T := sizeT ILoc.foot c
  set M := Fintype.card (Σ k, O k ⊕ Fin (m k))
  set α := Fintype.card (Σ k, RA A k)
  set M' := Fintype.card (Σ k, Fin (m k))
  set ρ := Fintype.card R
  have h3' : ((c.flatten.length + 1 : ℕ) : ℝ) ≤ T := Nat.cast_le.mpr h3
  have h4' : (Fintype.card ι : ℝ) ≤ T := Nat.cast_le.mpr h4
  have h5 := hw.trans (mul_le_mul_of_nonneg_left h2 hE)
  push_cast at h3' h5 ⊢
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  calc (_ : ℝ) ≤ (T + T * M + (T + T * M) * α) + (ρ + T * M') +
        12 * (E * (3 * (1 + M) * (1 + A₀) * T)) := by gcongr
    _ = (1 + M) * (1 + α) * T + (ρ + T * M') + 36 * (1 + M) * (1 + A₀) * E * T := by ring
    _ ≤ (1 + M) * (1 + α) * (T + ρ) + (1 + M') * (T + ρ) +
        36 * (1 + M) * (1 + A₀) * E * (T + ρ) := by
      have h6 : (0 : ℝ) ≤ M' * ρ := by positivity
      have h7 : (T : ℝ) ≤ T + ρ := le_add_of_nonneg_right hρ
      have h8 : (ρ + T * M' : ℝ) ≤ (1 + M') * (T + ρ) := by nlinarith
      gcongr
    _ = _ := by ring

end Circuit

/-! ### The thresholds -/

/-- A polylogarithmic overhead with a real exponent as a bound
`HilbertMB.MemTower.FProg.polyBound`. -/
theorem mul_max_rpow_mul_le_polyBound {B d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d) (N : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    B * max 1 (Real.log (N / ε)) ^ d * N ≤ polyBound (B * 2 ^ ⌈d⌉₊) ⌈d⌉₊ N ε := by
  have h0 : (0 : ℝ) ≤ N / ε := by positivity
  have h1 : 1 / 2 ≤ Real.log (2 + N / ε) := by
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 + N / ε by linarith)
    linarith [Real.log_two_gt_d9]
  have h2 : Real.log (N / ε) ≤ Real.log (2 + N / ε) := by
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log h (by linarith)
  have h3 : max 1 (Real.log (N / ε)) ≤ 2 * Real.log (2 + N / ε) :=
    max_le (by linarith) (by linarith)
  have h4 : max 1 (Real.log (N / ε)) ^ d ≤ (2 * Real.log (2 + N / ε)) ^ ⌈d⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) h3 hd).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil d))
  calc _ ≤ B * (2 * Real.log (2 + N / ε)) ^ ⌈d⌉₊ * N := by gcongr
    _ = _ := by
      unfold polyBound
      rw [mul_pow]
      ring

/-- **The size of the routed circuit with bare magic states** is at most a constant times
`(n + 1)¹² (T + |R|)³` for a circuit of instruments with `T` locations and the records `R` if the
compiled words have at most `E (n + 1)⁴` letters for every location of the dilation. -/
theorem exists_card_routeX_instrF_le {K : Type} [Fintype K] [DecidableEq K] {κ O A : K → Type}
    [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] {m : K → ℕ}
    (ws : ℕ → ∀ k, List (RGate (RK κ O m k ⊕ RA A k))) {E : ℝ} (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R]
      [DecidableEq R] (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) (n : ℕ),
      ((cword (dilR m c hc) (ws n)).length : ℝ) ≤ E * ((n : ℝ) + 1) ^ 4 * (dilR m c hc).size →
      (Fintype.card (routeX (roundsU (wf_instrF m c hc (ws n)) 0)).1.L : ℝ) ≤
        C * ((n : ℝ) + 1) ^ 12 * ((sizeT ILoc.foot c + Fintype.card R) ^ 3 : ℕ) := by
  set M := Fintype.card (Σ k, O k ⊕ Fin (m k))
  set A₀ : ℕ := ∑ k, Fintype.card (κ k)
  have hA : ∀ k, Fintype.card (κ k) ≤ A₀ := fun k =>
    Finset.single_le_sum (f := fun k => Fintype.card (κ k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  set C₁ : ℝ := (1 + M) * (1 + Fintype.card (Σ k, RA A k)) + (1 + Fintype.card (Σ k, Fin (m k))) +
    36 * (1 + M) * (1 + A₀) * E with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨750 * C₁ ^ 3, by positivity, fun {ι R} _ _ _ _ _ c hc n h3 => ?_⟩
  have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have h4 := card_Q_instrF_le m c hc (ws n) (by positivity) h3 hA
  have h5 : (Fintype.card (instrF m c hc (ws n)).Q : ℝ) ≤
      C₁ * ((n : ℝ) + 1) ^ 4 * (sizeT ILoc.foot c + Fintype.card R : ℕ) := by
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h6 : 0 ≤ (1 + (M : ℝ)) * (1 + Fintype.card (Σ k, RA A k)) +
        (1 + Fintype.card (Σ k, Fin (m k))) := by positivity
    rw [hC₁, add_mul _ (36 * (1 + (M : ℝ)) * (1 + A₀) * E), mul_assoc _ E]
    exact add_le_add_left (le_mul_of_one_le_right h6 hn) _
  have h6 : ((Fintype.card (routeX (roundsU (wf_instrF m c hc (ws n)) 0)).1.L : ℕ) : ℝ) ≤ _ :=
    Nat.cast_le.mpr (card_routeX_instrF_le m c hc (ws n))
  push_cast at h6
  calc _ ≤ 750 * (Fintype.card (instrF m c hc (ws n)).Q : ℝ) ^ 3 := h6
    _ ≤ 750 * (C₁ * ((n : ℝ) + 1) ^ 4 * (sizeT ILoc.foot c + Fintype.card R : ℕ)) ^ 3 := by gcongr
    _ = _ := by
      rw [Nat.cast_pow]
      generalize (n : ℝ) + 1 = z
      generalize ((sizeT ILoc.foot c + Fintype.card R : ℕ) : ℝ) = X
      ring

/-- **Circuits of instruments at the rates of a list checked by the kernel** (Gottesman, Theorem
10.4 in the basic model of Definition 10.1): see `AGP.Grid.threshold_instrument`. -/
theorem threshold_instrument_of_chain {tw : Bool} {a : ℕ × ℕ × ℕ} {c₀ : List (ℕ × ℕ × ℕ)}
    (h : chain tw a c₀ = true) {p q : ℝ} (hp0 : 0 ≤ p) (hq : q ≤ prof a 0) (h1 : p ≤ prof a 1)
    (h2 : p ≤ prof a 2) (hω1 : p + injN a c₀ / den + 55 * small tw ≤ 1 / 250)
    {K : Type} [Fintype K] [DecidableEq K] {κ O A : K → Type} [∀ k, Fintype (κ k)]
    [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    (J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2)) (hJ : ∀ k a, (J k a).IsTP)
    (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (ws : ℕ → ∀ k, List (RGate (RK κ O m k ⊕ RA A k))) (B : ℝ) (b : ℕ), 0 ≤ B ∧
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) {ε : ℝ}, 0 < ε → ∃ n l : ℕ,
        (Fintype.card (lev tw (routeX (roundsU (wf_instrF m c hc (ws n)) l)) l).1.L : ℝ) ≤
          polyBound B b ((sizeT ILoc.foot c + Fintype.card R) ^ 3) ε ∧
        ∀ (I : Type) [Fintype I] (ν : AdvNoise (roundsN (wf_instrF m c hc (ws n))
          (plainF_instrF m c hc (ws n)) l tw l) I),
          (∀ s, kindA tw (routeX (roundsU (wf_instrF m c hc (ws n)) l)) l s = 0 →
            ν.rate s ≤ q) → (∀ s, ν.rate s ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε := by
  obtain ⟨m, V, hV⟩ := CRec.exists_isDilation J hJ out
  obtain ⟨E, ws, hE, hws⟩ := CRec.exists_cword_family (RV V)
  obtain ⟨Kc, d, hKc, hd, hlev⟩ := exists_level_of_chain h hp0 hq h1 h2 hω1
  set A₀ : ℕ := ∑ k, Fintype.card (κ k)
  have hA : ∀ k, Fintype.card (κ k) ≤ A₀ := fun k =>
    Finset.single_le_sum (f := fun k => Fintype.card (κ k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  have hE0 : 0 ≤ E := by linarith
  obtain ⟨C, hC, hsize⟩ := exists_card_routeX_instrF_le ws hE0
  have hlen : ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
      (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) (n : ℕ),
      ((cword (dilR m c hc) (ws n)).length : ℝ) ≤ E * ((n : ℝ) + 1) ^ 4 * (dilR m c hc).size :=
    fun c hc n => le_trans (by exact_mod_cast CRec.length_le_awsize _ _) (hws (dilR m c hc) n).1
  obtain ⟨D, hD, hnD⟩ := exists_half_pow_le_log
    (B := ((3 * (1 + Fintype.card (Σ k, O k ⊕ Fin (m k))) * (1 + A₀) : ℕ) : ℝ))
    (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (by positivity)))
  obtain ⟨B, hB, hcomp⟩ := polyBound_comp_pow ⌈d⌉₊ 12 (show 0 ≤ Kc * 2 ^ ⌈d⌉₊ by positivity)
    (show 0 ≤ C * D ^ 12 by positivity)
  refine ⟨m, ws, B + C * 2 ^ (⌈d⌉₊ + 12), ⌈d⌉₊ + 12, by positivity,
    fun {ι R} _ _ _ _ _ c hc ε hε => ?_⟩
  have hT : 0 < sizeT ILoc.foot c := by
    have := Fintype.card_pos (α := ι)
    unfold sizeT
    omega
  set X : ℕ := (sizeT ILoc.foot c + Fintype.card R) ^ 3 with hX
  have hlog : ∀ {M : ℝ}, 0 ≤ M → 1 / 2 ≤ Real.log (2 + M) := fun {M} hM => by
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 + M by linarith)
    linarith [Real.log_two_gt_d9]
  have hL := hlog (show 0 ≤ (X : ℝ) / ε by positivity)
  rcases le_or_gt ε 1 with hε1 | hε1
  swap
  · -- for `ε > 1` the level `0` with the first words will do
    refine ⟨0, 0, ?_, fun I _ ν _ _ =>
      (statDist_le_one ν.isProbDist_out (CRec.isProbDist_iLaw hJ out c hc)).trans hε1.le⟩
    refine (hsize c hc 0 (hlen c hc 0)).trans ?_
    have h3 : (1 : ℝ) ≤ 2 ^ (⌈d⌉₊ + 12) * Real.log (2 + X / ε) ^ (⌈d⌉₊ + 12) := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    unfold polyBound
    rw [Nat.cast_zero, zero_add, one_pow, mul_one]
    calc C * X ≤ C * X * (2 ^ (⌈d⌉₊ + 12) * Real.log (2 + X / ε) ^ (⌈d⌉₊ + 12)) :=
          le_mul_of_one_le_right (by positivity) h3
      _ = C * 2 ^ (⌈d⌉₊ + 12) * X * Real.log (2 + X / ε) ^ (⌈d⌉₊ + 12) := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left hB
  · obtain ⟨n, hn1, hn2⟩ := hnD (sizeT ILoc.foot c) hT hε hε1
    obtain ⟨l, hl1, hl2⟩ := hlev (wf_instrF m c hc (ws n)) (plainF_instrF m c hc (ws n))
      (tol_adaptF (nodup_slot_cword_dilR m c hc (ws n)) _) (starts_adaptF _) (size_adaptF_le _)
      (half_pos hε)
    refine ⟨n, l, ?_, fun I _ ν hν hp => ?_⟩
    · refine hl1.trans ((mul_max_rpow_mul_le_polyBound hKc hd _ (half_pos hε)).trans
        ((hcomp X _ hε ?_).trans ?_))
      · refine (hsize c hc n (hlen c hc n)).trans ?_
        have h3 : (sizeT ILoc.foot c : ℝ) ≤ X := by
          rw [hX]
          exact_mod_cast (Nat.le_add_right _ (Fintype.card R)).trans
            (Nat.le_self_pow three_ne_zero _)
        have h4 : (n : ℝ) + 1 ≤ D * Real.log (2 + X / (ε / 2)) := by
          refine hn2.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hD)
          gcongr
        unfold polyBound
        calc C * ((n : ℝ) + 1) ^ 12 * X ≤ C * (D * Real.log (2 + X / (ε / 2))) ^ 12 * X := by
              gcongr
          _ = _ := by
              rw [mul_pow]
              ring
      · unfold polyBound
        gcongr
        exact le_add_of_nonneg_right (by positivity)
    · have h3 := (statDist_instr_le c hc hV (ws n)).trans (hws (dilR m c hc) n).2
      have h4 : ((dilR m c hc).size : ℝ) * (1 / 2) ^ n ≤ ε / 2 := by
        refine le_trans ?_ hn1
        have h5 := CRec.size_dilR_le (m := m) c hc hA
        gcongr
        exact_mod_cast h5
      have h5 := (statDist_triangle ν.out _ (iLaw J out c.flatten)).trans
        (add_le_add (hl2 I ν hν hp) (h3.trans h4))
      linarith

/-- **Circuits of instruments at the rates of Section 15.2.3** (Gottesman, Theorem 10.4 in the basic
model of Definition 10.1), on the square grid (`tw = false`) and on two lines (`tw = true`). The
rates `p` for all locations, the arriving magic states among them, and `q` for the rests are
`q = p = 1.22 × 10⁻⁵` or `10 q = p = 1.87 × 10⁻⁵` on the grid, and `q = p = 1.5 × 10⁻⁶` or
`10 q = p = 5.7 × 10⁻⁶` on two lines.

Given is a finite set of kinds of locations, the kind `k` a finite family of instruments `J k a` on
`κ k` qubits with outcomes of `O k` bits: gates, preparations, general quantum channels and
measurements in any basis. There are numbers of ancillas `m`, Clifford + `T` words `ws n`, a
constant `B` and an exponent `b` such that

* every level of the simulation of every circuit of instruments (`AGP.Grid.instrF`) is placed on the
  grid or on two lines (`AGP.Grid.PlacedA`);
* for every circuit `c` in time steps of such locations on a nonempty register `ι` with the record
  bits `R`, started on `|0…0⟩` and ended by the `Z` measurement of every qubit, in which the
  operation of every location is an arbitrary function of the outcomes of the earlier steps, and
  every `ε > 0`, some word `ws n` and some level `l` have an outcome distribution, final
  measurements and records, within `ε` of the law of `c` for every adversarial local stochastic
  noise with these rates;
* this level has at most `B W log (2 + W / ε) ^ b` locations, `W = (T + |R|)³`, `T` the number of
  locations of `c`, wait locations included. -/
theorem threshold_instrument {tw : Bool} {q p : ℝ}
    (hr : (tw = false ∧ q = 1.22e-5 ∧ p = 1.22e-5) ∨ (tw = false ∧ q = 1.87e-6 ∧ p = 1.87e-5) ∨
      (tw = true ∧ q = 1.5e-6 ∧ p = 1.5e-6) ∨ (tw = true ∧ q = 5.7e-7 ∧ p = 5.7e-6))
    {K : Type} [Fintype K] [DecidableEq K] {κ O A : K → Type} [∀ k, Fintype (κ k)]
    [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    (J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2)) (hJ : ∀ k a, (J k a).IsTP)
    (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (ws : ℕ → ∀ k, List (RGate (RK κ O m k ⊕ RA A k))) (B : ℝ) (b : ℕ), 0 ≤ B ∧
      (∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
        (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) (n l : ℕ),
        PlacedA tw (lev tw (routeX (roundsU (wf_instrF m c hc (ws n)) l)) l).1
          (lev tw (routeX (roundsU (wf_instrF m c hc (ws n)) l)) l).2) ∧
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) {ε : ℝ}, 0 < ε → ∃ n l : ℕ,
        (Fintype.card (lev tw (routeX (roundsU (wf_instrF m c hc (ws n)) l)) l).1.L : ℝ) ≤
          polyBound B b ((sizeT ILoc.foot c + Fintype.card R) ^ 3) ε ∧
        ∀ (I : Type) [Fintype I] (ν : AdvNoise (roundsN (wf_instrF m c hc (ws n))
          (plainF_instrF m c hc (ws n)) l tw l) I),
          (∀ s, kindA tw (routeX (roundsU (wf_instrF m c hc (ws n)) l)) l s = 0 →
            ν.rate s ≤ q) → (∀ s, ν.rate s ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε := by
  have key : ∃ (a : ℕ × ℕ × ℕ) (c₀ : List (ℕ × ℕ × ℕ)), chain tw a c₀ = true ∧ 0 ≤ p ∧
      q ≤ prof a 0 ∧ p ≤ prof a 1 ∧ p ≤ prof a 2 ∧
        p + injN a c₀ / den + 55 * small tw ≤ 1 / 250 := by
    rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, _, chain_grid, by norm_num, by norm_num [prof, den], by norm_num [prof, den],
        by norm_num [prof, den], arrive_le chain_grid (by norm_num) (by decide +kernel)⟩
    · exact ⟨_, _, chain_grid_storage, by norm_num, by norm_num [prof, den],
        by norm_num [prof, den], by norm_num [prof, den],
        arrive_le chain_grid_storage le_rfl (by decide +kernel)⟩
    · exact ⟨_, _, chain_lines, by norm_num, by norm_num [prof, den], by norm_num [prof, den],
        by norm_num [prof, den], arrive_le chain_lines (by norm_num) (by decide +kernel)⟩
    · exact ⟨_, _, chain_lines_storage, by norm_num, by norm_num [prof, den],
        by norm_num [prof, den], by norm_num [prof, den],
        arrive_le chain_lines_storage (by norm_num) (by decide +kernel)⟩
  obtain ⟨a, c₀, h, hp0, hq, h1, h2, h3⟩ := key
  obtain ⟨m, ws, B, b, hB, H⟩ := threshold_instrument_of_chain h hp0 hq h1 h2 h3 J hJ out
  exact ⟨m, ws, B, b, hB, fun c hc n l => placed_instrF m c hc (ws n) tw l, H⟩

end Grid

end AGP

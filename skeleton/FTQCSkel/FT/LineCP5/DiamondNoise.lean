/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LineCP5.Threshold
import FTQCLean.FT.Tower.CoherentChannelNoise

/-!
# Independent noise in Kraus form with outcome-dependent environment amplitudes

Gottesman's independent error model (Section 15.8.2) purifies every noisy location with its
own environment (eq. (15.33)). `QCoh.ChanNoise` states the closeness of a location to the ideal
one with one environment amplitude per Kraus label. A location that prepares or measures is an
instrument, and the purification of the ideal instrument obtained from a diamond-norm bound
(eq. (15.31)) has an environment state for each recorded bit. This file states the Kraus form
with amplitudes depending on the recorded bit (`QCoh.KNoise`), purifies it to coherent noise
with a shared bath, and proves the threshold of the `[[25, 1, 5]]` tower on a single line for
it.

## Main definitions

* `QCoh.KNoise`: independent noise in Kraus form; `QCoh.ChanNoise.toKNoise`.
* `QCoh.KNoise.kraus`, `QCoh.KNoise.lawOn`, `QCoh.KNoise.law`: the Born rule over Kraus labels
  and records, on an input vector and on `|0…0⟩`.
* `QCoh.KNoise.toQNoise`: the purification.

## Main statements

* `QCoh.KNoise.norm_sq_toQNoise_evolution_apply`, `QCoh.KNoise.outDistQ_toQNoise`: tracing out
  the bath gives back the outcome law.
* `BS5Line.exists_level_wrongProb_knoise_line`, `BS5Line.exists_level_statDist_knoise_line_det`
  (**the single line under independent noise in Kraus form**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 15.8.2 (eqs. (15.31)-(15.38)), Theorem 15.5.
-/

open Matrix Finset
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace QCoh

open CSSTower HTower STower CoherentTower

section SlotSub

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {J : Type} [Fintype J]

-- SKEL unit=g15.lu5_knoise size=S route=as QCoh.slotSum_sub_slotOp, componentwise
/-- **The faulty part of a labelled location, with outcome-dependent amplitudes**: subtracting
the ideal location with the bath operators `∑_j c_{j b} S_j` leaves the labelled location of the
Kraus operators `X_{j b} - c_{j b} K_b`. -/
theorem slotSum_sub_slotOp_dep (l : L) (X : J → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (Kb : Bool → Matrix (Q → F2) (Q → F2) ℂ) (c : J → Bool → ℂ) (S : J → H →ₗᵢ[ℂ] H) :
    slotSum l X S - slotOp l Kb (fun b => ∑ j, c j b • (S j).toContinuousLinearMap) =
      slotSum l (fun j b => X j b - c j b • Kb b) S := by
  sorry

end SlotSub

section Model

variable {Out : Type}

/-- **Independent noise on a Clifford circuit, in Kraus form with outcome-dependent
amplitudes** (Gottesman §15.8.2, eq. (15.33)): every location `l` performs an instrument with
the Kraus operators `M l k b` on its qubits (`k` a Kraus label, `b` the recorded bit), trace
preserving, and there are amplitudes `c l k b` with `∑_k |c l k b|² = 1` for every `b` such that
`∑_{k, b} (M l k b - c l k b K_b)ᴴ (M l k b - c l k b K_b) ≤ q²`: the purification
`∑_{k, b} M_{k b} ⊗ |k⟩` of the location is within `q` of the purification
`∑_b K_b ⊗ |c_b⟩` of the ideal instrument, whose environment state may depend on the recorded
bit. `QCoh.ChanNoise` is the case of amplitudes independent of `b`. -/
structure KNoise (D : STower.Circuit Out) (K : Type) [Fintype K] (q : ℝ) where
  /-- The Kraus operators of every location, with their label and recorded bit. -/
  M : D.L → K → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ
  /-- The amplitudes of the purification of the ideal location, for every recorded bit. -/
  c : D.L → K → Bool → ℂ
  /-- Every location acts on its own qubits only. -/
  isLocal : ∀ x ∈ D.prog, ∀ k b, IsLocalMat (opSupp x.2) (M x.1 k b)
  /-- Every location is trace preserving. -/
  sum_conj : ∀ l, ∑ k, ∑ b, (M l k b)ᴴ * M l k b = 1
  /-- The environment states of the ideal location are normalized. -/
  norm_c : ∀ l b, ∑ k, ‖c l k b‖ ^ 2 = 1
  /-- Every location is within `q` of the ideal one (eq. (15.33) in Kraus form). -/
  close : ∀ x ∈ D.prog, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (D.Q → F2) (D.Q → F2) ℂ) -
    ∑ k, ∑ b, (M x.1 k b - c x.1 k b • idealK D x b)ᴴ *
      (M x.1 k b - c x.1 k b • idealK D x b)).PosSemidef

/-- Independent noise with amplitudes independent of the recorded bit. -/
def ChanNoise.toKNoise {D : STower.Circuit Out} {K : Type} [Fintype K] {q : ℝ}
    (N : ChanNoise D K q) : KNoise D K q where
  M := N.M
  c l k _ := N.c l k
  isLocal := N.isLocal
  sum_conj := N.sum_conj
  norm_c l _ := N.norm_c l
  close := N.close

namespace KNoise

variable {D : STower.Circuit Out} {K : Type} [Fintype K] {q : ℝ}

/-- The Kraus operator of a run with the Kraus labels `κ` and the records `s`: the time-ordered
product of the Kraus operators of the locations. -/
noncomputable def kraus (N : KNoise D K q) (κ : D.L → K) (s : D.L → Bool) :
    Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  (D.prog.map fun x => N.M x.1 (κ x.1) (s x.1)).reverse.prod

/-- **The outcome distribution of the circuit with independent noise on the input `φ`**, read
out through `f` (the Born rule): the total weight `‖K_{κ, s} φ‖²` of the runs whose register
`s` is read out as `o`, summed over the Kraus labels `κ`. -/
noncomputable def lawOn [DecidableEq Out] (N : KNoise D K q) (φ : (D.Q → F2) → ℂ)
    (f : (D.L → Bool) → Out) (o : Out) : ℝ :=
  ∑ κ : D.L → K, ∑ s with f s = o, ∑ y, Complex.normSq ((N.kraus κ s *ᵥ φ) y)

/-- **The outcome distribution of the circuit with independent noise**, from `|0…0⟩`. -/
noncomputable def law [DecidableEq Out] (N : KNoise D K q) (o : Out) : ℝ :=
  N.lawOn (fun u => if u = 0 then 1 else 0) (fun s => D.readout (regRec D.prog s)) o

theorem law_toKNoise [DecidableEq Out] (N : ChanNoise D K q) : N.toKNoise.law = N.law := rfl

variable [DecidableEq K]

/-- **The purification of independent noise** (eq. (15.33)): the location `l` acts on register,
qubits and the bath `Bath K` by `V_l = ∑_k slotOp l (M l k) (S k)`, writing its Kraus label into
the bath; its ideal part is the ideal location with the bath operators `∑_k c l k b S k`. This
is coherent noise of amplitude `q`. -/
noncomputable def toQNoise (N : KNoise D K q) (hq : 0 ≤ q) : QNoise D (Bath K) q where
  V l := slotSum l (N.M l) bathS
  G l := slotOp l (idealK D (l, opOf D l))
    fun b => ∑ k, N.c l k b • (bathS k).toContinuousLinearMap
  norm_V_le l := by
    have h := norm_slotSum_le l ChanNoise.bathS_orth (c := 1) zero_le_one (by
      rw [N.sum_conj l, Complex.ofReal_one, one_smul, sub_self]
      exact PosSemidef.zero)
    rwa [Real.sqrt_one] at h
  ideal x hx := ⟨_, by rw [opOf_eq D hx]⟩
  local_fault x hx := by
    let e := (Fintype.equivFin K).symm
    refine ⟨Fintype.card K, fun i b => N.M x.1 (e i) b - N.c x.1 (e i) b • idealK D x b,
      fun i _ => (bathS (e i)).toContinuousLinearMap, fun i b =>
        (N.isLocal x hx (e i) b).sub ((isLocalMat_skraus _ _ _ _ _ _).smul _), ?_⟩
    change slotSum x.1 (N.M x.1) bathS - slotOp x.1 (idealK D (x.1, opOf D x.1)) _ = _
    rw [slotSum_sub_slotOp_dep, opOf_eq D hx, slotSum]
    exact (e.sum_comp fun k => slotOp x.1 _ fun _ => (bathS k).toContinuousLinearMap).symm
  norm_sub_le l := by
    obtain ⟨x, hx, rfl⟩ := ChanNoise.exists_mem_prog D l
    rw [slotSum_sub_slotOp_dep, opOf_eq D hx]
    have h := norm_slotSum_le x.1 ChanNoise.bathS_orth (sq_nonneg q) (N.close x hx)
    rwa [Real.sqrt_sq hq] at h

/-- **The purified noise is isometric**: every location preserves the norm of the states whose
cell is clear. -/
theorem toQNoise_isIsometric (N : KNoise D K q) (hq : 0 ≤ q) : (N.toQNoise hq).IsIsometric :=
  fun l _ hΨ => norm_slotSum_eq l ChanNoise.bathS_orth (N.sum_conj l) hΨ

-- SKEL unit=g15.lu5_knoise size=M route=as ChanNoise.toQNoise_evolution_apply from vec 0 φ h₀
/-- **The final state of the purified noise on an input**: the squared norm of its component at
the configuration `p` is the total weight of the runs with the register of `p`, at the qubit
configuration of `p`. -/
theorem norm_sq_toQNoise_evolution_apply (N : KNoise D K q) (hq : 0 ≤ q)
    (φ : (D.Q → F2) → ℂ) {h₀ : Bath K} (hn : ‖h₀‖ = 1) (p : Cfg D.L D.Q) :
    ‖(N.toQNoise hq).evolution (vec 0 φ h₀) p‖ ^ 2 =
      ∑ κ : D.L → K, Complex.normSq ((N.kraus κ p.1 *ᵥ φ) p.2) := by
  sorry

-- SKEL unit=g15.lu5_knoise size=S route=norm_sq_toQNoise_evolution_apply, sum over the fibres of f
/-- **The outcome distribution of the purified noise is the outcome law of the independent
noise**, on every input and for every readout of the register. -/
theorem outDistQ_toQNoise_vec [DecidableEq Out] (N : KNoise D K q) (hq : 0 ≤ q)
    (φ : (D.Q → F2) → ℂ) {h₀ : Bath K} (hn : ‖h₀‖ = 1) (f : (D.L → Bool) → Out) :
    outDistQ (fun p : Cfg D.L D.Q => f p.1) ((N.toQNoise hq).evolution (vec 0 φ h₀)) =
      N.lawOn φ f := by
  sorry

/-- **The outcome distribution of the purified noise from `|0…0⟩`** is the outcome law of the
independent noise. -/
theorem outDistQ_toQNoise [DecidableEq Out] (N : KNoise D K q) (hq : 0 ≤ q) {h₀ : Bath K}
    (hn : ‖h₀‖ = 1) :
    outDistQ (readQ D) ((N.toQNoise hq).evolution (initVec _ _ h₀)) = N.law :=
  N.outDistQ_toQNoise_vec hq _ hn fun s => D.readout (regRec D.prog s)

end KNoise

end Model

end QCoh

namespace BS5Line

open QCoh CSSLine BS5Inj
open CSSTower (Circuit)

section Channel

variable {Out : Type} [Fintype Out] [DecidableEq Out] {K : Type} [Fintype K]

-- SKEL unit=g15.lu5_knoise size=M route=exists_level_wrongProbQ_line on toQNoise, outDistQ_toQNoise
/-- **The single line under independent completely positive noise in Kraus form** (Gottesman,
Section 15.2.2 with Section 15.8.2): for every amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0`, from
some level on, every independent noise whose locations are within `q` of the ideal ones
(eq. (15.33) in Kraus form, the environment of the ideal location depending on the recorded
bit) gives an outcome that the ideal logical circuit never produces with probability at most
`ε`. -/
theorem exists_level_wrongProb_knoise_line (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : KNoise (toS (lineTower X m).C) K q,
      ∑ o with X.C.bornLaw 0 o = 0, N.law o ≤ ε := by
  sorry

-- SKEL unit=g15.lu5_knoise size=S route=exists_level_statDist_line_det, toQNoise_isIsometric
/-- **The single line under independent noise in Kraus form, deterministic outcome**: the
outcome distribution of every high level is within statistical distance `ε` of the ideal
one. -/
theorem exists_level_statDist_knoise_line_det (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {o : Out}
    (hdet : ∀ o', o' ≠ o → X.C.bornLaw 0 o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : KNoise (toS (lineTower X m).C) K q,
      statDist N.law (X.C.bornLaw 0) ≤ ε := by
  sorry

end Channel

end BS5Line

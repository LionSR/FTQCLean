/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneResidentSchedule

/-!
# Fixed-record transport through intervening Steane gates

A real leading-EC branch can cross a sequence of spectator operators, even
with two initially entangled memory registers. The formula contracts the two
memory indices at amplitude level. For the finite resident schedule, coherent
contractions precede the norm square and the sum over classical raw records.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.HadamardRect (Sector)
open Steane713.Syndrome.Layout.ThreeRound (Address)

namespace Steane713.Syndrome.CNOT

/-- Latest operator first, on the bank opposite the moving boundary row. -/
def spectator (b : Bool) (ops : List EndBlock) : EndPair := (ops.map (bankMap (!b))).prod

theorem spectator_commutes (b : Bool) (ops : List EndBlock) (L : EndBlock) :
    Commute (spectator b ops) (bankMap b L) := by
  induction ops with
  | nil => exact Commute.one_left _
  | cons A ops ih =>
    exact (show Commute (bankMap (!b) A) (bankMap b L) from separate_banks b L A).mul_left ih

/-- A fixed-transcript decoded CNOT successor with a real faulty leading EC,
arbitrarily many intervening spectator factors, and separate active memories.
The incoming ket may entangle both memories, both logical banks and their syndromes.
Each list describes one operator-product term of the spectator memory block. -/
theorem Suffix.cross_spectator {I J O T V : Type*} [Fintype I] [Fintype J]
    [AddCommGroup V] [Module ℂ V] (s : Suffix) (b : Bool) :
    ∃ coeff : OutputSector → Coeff, ∀ (r : Boundary) (a : Address) (F : O → I → a.2.2.Error)
      (ops : T → J → List EndBlock) (d : I → J → State)
      (next : (T → O → Sector × Sector → State) →ₗ[ℂ] V),
      next (fun t o z => decodePair z (∑ i, s.branch r (s.leadingPath b a (F o i))
        (∑ j, spectator b (ops t j) (d i j)))) =
      next (fun t o z => U *ᵥ (∑ u : OutputSector, syndromeCoeff (coeff u) z • r.partner b
        (∑ j, spectator b (ops t j)
          (∑ i, r.absorbed b (.fault a.1 a.2.1 a.2.2 (F o i)) u (d i j))))) := by
  obtain ⟨coeff,move⟩ := s.decoded_successor (I := I) (O := O)
    (V := O → Sector × Sector → State) b
  refine ⟨coeff, fun r a F ops d next => ?_⟩
  congr 1
  funext t o z
  have h := congrFun (congrFun (move r a F (fun i => ∑ j, spectator b (ops t j) (d i j))
    LinearMap.id) o) z
  rw [LinearMap.id_apply, LinearMap.id_apply] at h
  rw [h]
  congr 1
  apply sum_congr rfl
  intro u _
  congr 2
  simp only [map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  exact LinearMap.congr_fun
    (spectator_commutes b (ops t j) (logicalRow (r.log b) _ u.val)).eq.symm (d i j)

/-- Reverse ordering of the two producers: the earlier parent supplies the ideal
spectator EC, and the later parent acts on the faulty input bank. The spectator
row crosses even a bath-changing intervening operator. The shared indices in
`F o i` and `ops i j` retain their physical order. -/
theorem Suffix.cross_partner {I J O V : Type*} [Fintype I] [Fintype J]
    [AddCommGroup V] [Module ℂ V] (s : Suffix) (b : Bool) :
    ∃ coeff : OutputSector → Coeff, ∀ (r : Boundary) (a : Address) (F : O → I → a.2.2.Error)
      (ops : I → J → List EndBlock) (d : J → State)
      (next : (O → Sector × Sector → State) →ₗ[ℂ] V),
      next (fun o z => decodePair z (∑ i, s.branch r (s.leadingPath b a (F o i))
        (∑ j, spectator (!b) (ops i j) (d j)))) =
      next (fun o z => U *ᵥ (∑ u : OutputSector, syndromeCoeff (coeff u) z •
        ∑ i, r.absorbed b (.fault a.1 a.2.1 a.2.2 (F o i)) u
          (∑ j, spectator (!b) (ops i j) (r.partner b (d j))))) := by
  obtain ⟨coeff,move⟩ := s.decoded_successor (I := I) (O := O)
    (V := O → Sector × Sector → State) b
  refine ⟨coeff, fun r a F ops d next => ?_⟩
  congr 1
  funext o z
  have h := congrFun (congrFun (move r a F (fun i => ∑ j, spectator (!b) (ops i j) (d j))
    LinearMap.id) o) z
  rw [LinearMap.id_apply, LinearMap.id_apply] at h
  rw [h]
  congr 1
  apply sum_congr rfl
  intro u _
  congr 1
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [show r.partner b (r.absorbed b _ u _) = r.absorbed b _ u (r.partner b _) from
    LinearMap.congr_fun (separate_banks b _ _) _]
  congr 1
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  exact LinearMap.congr_fun (spectator_commutes (!b) (ops i j)
    ((r.log (!b)).branch .ideal)).eq.symm (d j)

end Steane713.Syndrome.CNOT

namespace Steane713.Syndrome.Wiring

open CNOT (EndPair EndBlock bankMap)
open Intervals (runPrefix)

variable {E : Type*} [DecidableEq E] {n : ℕ} {s : Schedule E n}

/-- A family of fixed-record row products. `I` labels coherent terms and
`R` distinguishes classical records. The observation contracts the coherent
terms and may mix all output syndrome and reference coordinates. -/
structure RecordedProgram (E : Type*) (n : ℕ) (R I Out Env : Type*) where
  edges : Finset E
  row : R → I → E → EndBlock
  single : R → I → Fin n → EndBlock
  pair : R → I → Fin n → EndPair
  input : I → State
  observe : R → (I → State) →ₗ[ℂ] (Out → Env → ℂ)

variable {R I Out Env : Type*} [Fintype R] [Fintype Env]

/-- Sum the classical record and final environment masses after all coherent
contractions. The two placements use identical input and readout data. -/
noncomputable def RecordedProgram.mass (p : RecordedProgram E n R I Out Env) (l : Resident s)
    (Φ : Finset (Site E n)) (atProducer : Bool) (o : Out) : ℝ :=
  ∑ r : R, ∑ t : Env, Complex.normSq (p.observe r (fun i =>
    let G := l.gate Φ (p.single r i) (p.pair r i)
    let h := l.compatible Φ p.edges (p.row r i) (p.single r i) (p.pair r i)
    runPrefix (if atProducer then fun k => h.give k.val * G k else fun k => G k * h.take k.val)
      n (p.input i)) o t)

theorem Resident.recorded_mass (l : Resident s) (Φ : Finset (Site E n))
    (p : RecordedProgram E n R I Out Env) (o : Out) : p.mass l Φ true o = p.mass l Φ false o := by
  simp only [RecordedProgram.mass, ite_true, Bool.false_eq_true, ite_false]
  simp_rw [Intervals.Compatible.schedule_eq]

/-- The joint mass of any exact flag set and readout is invariant, with the
same adversarial hidden variable and weights. The stochastic bound on that flag
law comes from the original physical pair witnesses. The row family is supplied
for each realization; identifying it with a hardware channel is a separate step. -/
theorem Resident.flagged_mass [Fintype E] {Ω : Type*} [Fintype Ω] [Fintype Out]
    {N : NoisyCircuit (Site E n) Out} (l : Resident s) (ν : AdvNoise N Ω) {q : ℝ}
    (rate : ∀ a, ν.rate a ≤ q) (program : ∀ {Φ}, N.Real Φ → RecordedProgram E n R I Out Env) :
    (∀ B o, (∑ i with ExRecWiring.bad s.wire (ν.path i) = B,
      ν.w i * (program (ν.real i)).mass l (ν.path i) true o) =
      ∑ i with ExRecWiring.bad s.wire (ν.path i) = B,
        ν.w i * (program (ν.real i)).mass l (ν.path i) false o) ∧
    IsLocalStochastic (ExRecCounting.pushWeight (ExRecWiring.bad s.wire) ν.pathWeight)
      (fun i => ((s.ports i).pairs : ℝ) * q ^ 2) := by
  refine ⟨fun B o => ?_, s.gate_rates (ν.isLocalStochastic_pathWeight.mono rate)⟩
  exact sum_congr rfl fun i _ => congrArg (ν.w i * ·) (l.recorded_mass _ _ o)

end Steane713.Syndrome.Wiring

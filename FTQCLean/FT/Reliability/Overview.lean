/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Channels.CloneFrame
import FTQCLean.FT.Reliability.Channels.CoverSplit
import FTQCLean.FT.Reliability.Channels.FilterInterval
import FTQCLean.FT.Reliability.Channels.ListProjection
import FTQCLean.FT.Reliability.Channels.OutcomeSplit
import FTQCLean.FT.Reliability.Channels.ReplicaOrder
import FTQCLean.FT.Reliability.Channels.SignalRatio
import FTQCLean.FT.Reliability.Channels.SymmetricGram
import FTQCLean.FT.Reliability.Circuits.ConePrediction
import FTQCLean.FT.Reliability.Circuits.CyclicAccess
import FTQCLean.FT.Reliability.Circuits.Insertions
import FTQCLean.FT.Reliability.Circuits.Interaction
import FTQCLean.FT.Reliability.Circuits.LetterGrowth
import FTQCLean.FT.Reliability.Circuits.PhaseDistance
import FTQCLean.FT.Reliability.Circuits.SpaceDistance
import FTQCLean.FT.Reliability.Circuits.SpaceLabels
import FTQCLean.FT.Reliability.Circuits.SpaceTransport
import FTQCLean.FT.Reliability.Circuits.TwoBases
import FTQCLean.FT.Reliability.Circuits.WeightVisits
import FTQCLean.FT.Reliability.Codes.CSSTests
import FTQCLean.FT.Reliability.Codes.Cubature
import FTQCLean.FT.Reliability.Codes.CubatureExample
import FTQCLean.FT.Reliability.Codes.DilatedRows
import FTQCLean.FT.Reliability.Codes.LabelCosts
import FTQCLean.FT.Reliability.Codes.MarkedError
import FTQCLean.FT.Reliability.Codes.Masked
import FTQCLean.FT.Reliability.Codes.Multiple
import FTQCLean.FT.Reliability.Codes.PowerLift
import FTQCLean.FT.Reliability.Codes.RingDigits
import FTQCLean.FT.Reliability.Cuts.CausalCut
import FTQCLean.FT.Reliability.Cuts.Cut
import FTQCLean.FT.Reliability.Cuts.Exposure
import FTQCLean.FT.Reliability.Cuts.Finner
import FTQCLean.FT.Reliability.Cuts.Interior
import FTQCLean.FT.Reliability.Cuts.Interpolation
import FTQCLean.FT.Reliability.Cuts.PhaseCut
import FTQCLean.FT.Reliability.Cuts.PhaseWords
import FTQCLean.FT.Reliability.Cuts.ProductWeights
import FTQCLean.FT.Reliability.Cuts.Reset
import FTQCLean.FT.Reliability.Cuts.Spectrum
import FTQCLean.FT.Reliability.Cuts.Suffix
import FTQCLean.FT.Reliability.Cuts.Survival
import FTQCLean.FT.Reliability.Cuts.TwoSigns
import FTQCLean.FT.Reliability.Discrimination.BathMemory
import FTQCLean.FT.Reliability.Discrimination.BathQubit
import FTQCLean.FT.Reliability.Discrimination.BathScale
import FTQCLean.FT.Reliability.Discrimination.DampingMemory
import FTQCLean.FT.Reliability.Discrimination.DoubleSwap
import FTQCLean.FT.Reliability.Discrimination.Environment
import FTQCLean.FT.Reliability.Discrimination.EnvironmentTensor
import FTQCLean.FT.Reliability.Discrimination.EnvironmentTest
import FTQCLean.FT.Reliability.Discrimination.FidelityDamping
import FTQCLean.FT.Reliability.Discrimination.FidelityFactor
import FTQCLean.FT.Reliability.Discrimination.FidelityMeasure
import FTQCLean.FT.Reliability.Discrimination.FidelityNorm
import FTQCLean.FT.Reliability.Discrimination.FidelityPlane
import FTQCLean.FT.Reliability.Discrimination.FidelityProduct
import FTQCLean.FT.Reliability.Discrimination.FidelitySharp
import FTQCLean.FT.Reliability.Discrimination.FidelitySlice
import FTQCLean.FT.Reliability.Discrimination.QubitGram
import FTQCLean.FT.Reliability.Discrimination.Regenerate
import FTQCLean.FT.Reliability.Entropy.BellBudget
import FTQCLean.FT.Reliability.Entropy.BinaryPinch
import FTQCLean.FT.Reliability.Entropy.DephasingBudget
import FTQCLean.FT.Reliability.Entropy.EntropyBudget
import FTQCLean.FT.Reliability.Entropy.EntropyExport
import FTQCLean.FT.Reliability.Entropy.EntropyResolvent
import FTQCLean.FT.Reliability.Entropy.EntropyTensor
import FTQCLean.FT.Reliability.Entropy.Gain
import FTQCLean.FT.Reliability.Entropy.Ledger
import FTQCLean.FT.Reliability.Entropy.Omission
import FTQCLean.FT.Reliability.Entropy.PauliMixing
import FTQCLean.FT.Reliability.Entropy.PauliPulse
import FTQCLean.FT.Reliability.Entropy.PhaseEntropy
import FTQCLean.FT.Reliability.Entropy.Pinsker
import FTQCLean.FT.Reliability.Entropy.Pulse
import FTQCLean.FT.Reliability.Entropy.Retention
import FTQCLean.FT.Reliability.Entropy.SymmetricEntropy
import FTQCLean.FT.Reliability.Entropy.Thinning
import FTQCLean.FT.Reliability.Entropy.Tracial
import FTQCLean.FT.Reliability.Inverse.InverseBlocks
import FTQCLean.FT.Reliability.Inverse.InverseChannel
import FTQCLean.FT.Reliability.Inverse.InverseProduct
import FTQCLean.FT.Reliability.Inverse.InverseSteering
import FTQCLean.FT.Reliability.Inverse.InverseTest
import FTQCLean.FT.Reliability.Inverse.InverseTrace
import FTQCLean.FT.Reliability.Inverse.ReplacementTest
import FTQCLean.FT.Reliability.Measurement.CellSection
import FTQCLean.FT.Reliability.Measurement.CommonMultiplier
import FTQCLean.FT.Reliability.Measurement.Evidence
import FTQCLean.FT.Reliability.Measurement.GuardParity
import FTQCLean.FT.Reliability.Measurement.Incidences
import FTQCLean.FT.Reliability.Measurement.LetterCount
import FTQCLean.FT.Reliability.Measurement.LetterScalar
import FTQCLean.FT.Reliability.Measurement.LoanChoice
import FTQCLean.FT.Reliability.Measurement.Matchings
import FTQCLean.FT.Reliability.Measurement.ObservationCount
import FTQCLean.FT.Reliability.Measurement.PairedRows
import FTQCLean.FT.Reliability.Measurement.ParityDepth
import FTQCLean.FT.Reliability.Measurement.ParitySplit
import FTQCLean.FT.Reliability.Profiles.PottsScalar
import FTQCLean.FT.Reliability.Profiles.PottsTail
import FTQCLean.FT.Reliability.Profiles.Price
import FTQCLean.FT.Reliability.Profiles.TangentArc
import FTQCLean.FT.Reliability.Profiles.WeightedDeficit
import FTQCLean.FT.Reliability.Profiles.WeightedError
import FTQCLean.FT.Reliability.Profiles.WeightedIntegral
import FTQCLean.FT.Reliability.Profiles.WeightedSlope
import FTQCLean.FT.Reliability.Storage.BallDeficit
import FTQCLean.FT.Reliability.Storage.BallMass
import FTQCLean.FT.Reliability.Storage.BurstDuration
import FTQCLean.FT.Reliability.Storage.BurstProfile
import FTQCLean.FT.Reliability.Storage.BurstSpacing
import FTQCLean.FT.Reliability.Storage.CleanBlocks
import FTQCLean.FT.Reliability.Storage.ClockLifetime
import FTQCLean.FT.Reliability.Storage.ClockPrice
import FTQCLean.FT.Reliability.Storage.ClockRigidity
import FTQCLean.FT.Reliability.Storage.ClockSupply
import FTQCLean.FT.Reliability.Storage.ControlThreshold
import FTQCLean.FT.Reliability.Storage.ControlledHistories
import FTQCLean.FT.Reliability.Storage.CyclePrice
import FTQCLean.FT.Reliability.Storage.ExactControl
import FTQCLean.FT.Reliability.Storage.FaultHistories
import FTQCLean.FT.Reliability.Storage.FiveBurst
import FTQCLean.FT.Reliability.Storage.FreshQubits
import FTQCLean.FT.Reliability.Storage.GaugeProfile
import FTQCLean.FT.Reliability.Storage.IdleRegister
import FTQCLean.FT.Reliability.Storage.Interventions
import FTQCLean.FT.Reliability.Storage.LastSupply
import FTQCLean.FT.Reliability.Storage.LeastGauge
import FTQCLean.FT.Reliability.Storage.LocalFaults
import FTQCLean.FT.Reliability.Storage.MeanSupply
import FTQCLean.FT.Reliability.Storage.MeasuredClock
import FTQCLean.FT.Reliability.Storage.Memory
import FTQCLean.FT.Reliability.Storage.MemoryRisk
import FTQCLean.FT.Reliability.Storage.MemoryWeights
import FTQCLean.FT.Reliability.Storage.NoiseIncrement
import FTQCLean.FT.Reliability.Storage.PassiveStorage
import FTQCLean.FT.Reliability.Storage.PeriodicControl
import FTQCLean.FT.Reliability.Storage.PeriodicHistories
import FTQCLean.FT.Reliability.Storage.PhysicalMemory
import FTQCLean.FT.Reliability.Storage.Rank
import FTQCLean.FT.Reliability.Storage.RateDual
import FTQCLean.FT.Reliability.Storage.RateOptimum
import FTQCLean.FT.Reliability.Storage.Reset.Bound
import FTQCLean.FT.Reliability.Storage.Reset.Burst
import FTQCLean.FT.Reliability.Storage.Reset.Construction
import FTQCLean.FT.Reliability.Storage.Reset.Gain
import FTQCLean.FT.Reliability.Storage.Reset.Interval
import FTQCLean.FT.Reliability.Storage.Reset.Limit
import FTQCLean.FT.Reliability.Storage.Reset.Price
import FTQCLean.FT.Reliability.Storage.Reset.Schedule
import FTQCLean.FT.Reliability.Storage.Reset.Volume
import FTQCLean.FT.Reliability.Storage.Signs
import FTQCLean.FT.Reliability.Storage.Reset.SmallSupply
import FTQCLean.FT.Reliability.Storage.Reset.SmallEntropy
import FTQCLean.FT.Reliability.Storage.Reset.SmallLimit
import FTQCLean.FT.Reliability.Storage.Reset.SmallScale
import FTQCLean.FT.Reliability.Storage.UnitaryLifetime
import FTQCLean.FT.Reliability.Storage.UnitaryRecycling
import FTQCLean.FT.Reliability.Storage.UnitaryWidth
import FTQCLean.FT.Reliability.Storage.UniversalClock
import FTQCLean.Quantum.Code.Subsystem.BallRadius
import FTQCLean.Quantum.Code.Subsystem.BallVolume
import FTQCLean.Quantum.Code.Subsystem.ChebyshevWindow
import FTQCLean.Quantum.Code.Subsystem.CleanDistance
import FTQCLean.Quantum.Code.Subsystem.CleanQubit
import FTQCLean.Quantum.Code.Subsystem.DecodeUnitary
import FTQCLean.Quantum.Code.Subsystem.GaugeBall
import FTQCLean.Quantum.Code.Subsystem.GaugeChannel
import FTQCLean.Quantum.Code.Subsystem.GaugeExpansion
import FTQCLean.Quantum.Code.Subsystem.GaugeRank
import FTQCLean.Quantum.Code.Subsystem.GaugeSupport
import FTQCLean.Quantum.Code.Subsystem.HarperProfile
import FTQCLean.Quantum.Code.Subsystem.InvariantGauge
import FTQCLean.Quantum.Code.Subsystem.LogicalCoherence
import FTQCLean.Quantum.Code.Subsystem.MajorityCode
import FTQCLean.Quantum.Code.Subsystem.MajorityCompression
import FTQCLean.Quantum.Code.Subsystem.MajorityCoordinates
import FTQCLean.Quantum.Code.Subsystem.MajoritySize
import FTQCLean.Quantum.Code.Subsystem.PauliPair
import FTQCLean.Quantum.Code.Subsystem.PureEnvironment
import FTQCLean.Quantum.Code.Subsystem.RecoveryCost
import FTQCLean.Quantum.Code.Subsystem.SubspaceSections
import FTQCLean.Quantum.Code.Subsystem.SubsystemFraction
import FTQCLean.Quantum.Code.Subsystem.SubsystemMoments
import FTQCLean.Quantum.Code.Subsystem.SubsystemRecovery
import FTQCLean.Quantum.Code.Subsystem.UnitaryCriterion
import FTQCLean.Quantum.Code.Subsystem.UnitaryRecovery
import FTQCLean.Quantum.Code.Subsystem.WeylMoments
import FTQCLean.Quantum.Code.Subsystem.WindowScale

/-!
# Reliability of noisy quantum circuits

Except where indicated, names are relative to `Reliability`. For a particular
theorem one can import just its file.

## How many auxiliary qubits must start in a prescribed state?

* `Majority.arbitrary_distance` encodes one qubit on a square of 256 d⁴ sites.
  Only one auxiliary qubit starts in zero. The adjoint corrects the span of
  errors of weight at most ⌊(d−1)/2⌋. See `Quantum/Code/Subsystem/CleanQubit`.
* `SubsystemDistance.space` excludes zero initialized qubits for a nontrivial
  subsystem of distance at least two. The gauge state may be arbitrary.
* `SubsystemDistance.fraction` bounds the fraction of Hilbert space the code
  can occupy at distance d. If it occupies at least half the space,
  `SubsystemDistance.one_clean_bound` requires at least d(d−1)² qubits.
  See `Quantum/Code/Subsystem/CleanDistance`.

## How much information must the controller discard?

* In `OperatorQEC`, `canRestore_iff` characterizes recovery into a prescribed
  subsystem with a bound on the number of Kraus operators. The theorem
  `Correctable.continuation` identifies the full subsystem that a later
  channel must preserve. See `Quantum/Code/Subsystem`.
* `ExactMemory.stores_iff_evolve` and `ExactMemory.advance_eq` reduce a sequence
  of exact storage problems to one integer per cut. The channel profile
  involves an optimization over codes. See `Storage/LeastGauge` and
  `Storage/GaugeProfile`.
* `ExactMemory.defends_iff` gives the same criterion for coherent histories
  when controls have bounded Kraus count. `ExactMemory.Returns.common_decoder`
  gives a single decoder for the algebra generated by a period of histories.
  See `Storage/ControlledHistories` and `Storage/PeriodicHistories`.
* `ExactMemory.protects_finite_test` decides indefinite storage for a periodic
  schedule from one finite horizon. `ExactMemory.MeasuredClock.lifetime`
  attains the horizon, and `ExactMemory.MeasuredClock.supply_iff` gives the
  exact gain from a finite supply of pure qubits in this example.
  `ExactMemory.Protects.supply_bound` proves the same upper bound for
  changing noise when no single channel admits a unitary return.
* `ExactMemory.optimal_period` gives a minimum mean supply of fresh qubits
  and a potential certifying the converse. `ExactMemory.rate_finite_test`
  reduces a proposed rational rate to a single finite horizon. Equality
  at the minimum positive rate forces the profile in
  `ExactMemory.minimum_positive_iff`. See `Storage/RateOptimum`,
  `Storage/MeanSupply` and `Storage/ClockRigidity`.

## How long can a register preserve information?

* In `ExactMemory.LocalFaults`, `Reliable` asks for a common decoder for
  coherent histories of errors on unknown sites. No fresh qubits are supplied.
  For one faulty site per round and one logical qubit, `optimum_limit` gives
  the sharp lifetime (1/2 + o(1))n on n sites with perfect unitary control.
  `width_saving` compares the minimum width to every code with no intermediate
  control. See `Storage/UnitaryLifetime` and `Storage/UnitaryWidth`.
* In the same namespace, `DecodesHistories.duration` bounds the lifetime in
  terms of the number of intervening nonidentity unitaries. The proof uses
  both subspace expansion and `Carries.polynomial`, a relative growth
  inequality for one burst. See `Storage/Interventions`.
* `ExactMemory.LocalFaults.Five.defends` gives the exact supply after
  every round for one unknown faulty site among five. For larger registers
  `ExactMemory.LocalFaults.clean_supply_iff` and `repeated_width` in
  `FT/Reliability/Storage/Reset/Burst` bound the width needed with one fresh qubit per burst.
* In `ExactMemory.LocalFaults.Supply`, `duration` and `duration_sqrt`
  bound the gain in lifetime from any allocation of fresh qubits.
  For periodic storage, `gain_limit` and `spacing_limit` give the same
  entropy law for arbitrary schedules and equal intervals. At mean
  supply k with k/n tending to zero and k²/n tending to infinity,
  `gain_small_limit` and `spacing_small_limit` give the sharper gain
  √(nk log(2)/2) per reset. See `FT/Reliability/Storage/Reset/Schedule`,
  `FT/Reliability/Storage/Reset/Limit` and `FT/Reliability/Storage/Reset/SmallLimit`.
* `Bath.nonunital_memory` and `Bath.qubit_memory` bound binary discrimination
  and Bell fidelity under independent copies of a nonunital qubit channel.
  The controls may use the whole register. For amplitude damping of probability p,
  `Bath.damping_lifetime` gives matching orders p⁻ⁿ for a classical bit at fixed
  error in (0, 1/2). See `Discrimination/DampingMemory`.
* `Inverse.optimal` computes the maximum trace of the inverse output for
  independent depolarizing qubits, allowing entangled inputs. See `Inverse/InverseTest`.
* `Budget.bell_supply` bounds the supply of pure qubits needed under dephasing.
  `Budget.bell_ledger` treats different channels at different times given entropy
  inequalities for the individual channels. See `Entropy/BellBudget` and `Entropy/Ledger`.
* `Storage.Frame.stored` bounds the probability of failure for reversible
  permutations of a sign basis under phase errors. See `Storage/PhysicalMemory`.

## What information crosses a cut?

* `Measurement.dimension_deficit` gives a bound conditional on local reset,
  perturbation and measurement estimates. See `Cuts/Suffix` for the precise hypotheses.
* `Parity.one_more` identifies an unknown member of a list of size at most 2^h
  by at most h + 1 adaptive parity queries. See `Measurement/ParityDepth`.
* `Cubature.Sixteen.address` and `Cubature.Sixteen.detect` give independent
  transversal phase gates and detection on any two sites of a sixteen-qubit
  code. See `Codes/CubatureExample`.

The other files concern matrix comparisons for channels, scalar entropy
inequalities, and the propagation of errors in circuits. Applying a finite
comparison to a physical device requires verifying its hypotheses for that device.
-/

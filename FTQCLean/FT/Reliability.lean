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
import FTQCLean.FT.Reliability.Storage.Memory
import FTQCLean.FT.Reliability.Storage.MemoryRisk
import FTQCLean.FT.Reliability.Storage.MemoryWeights
import FTQCLean.FT.Reliability.Storage.NoiseIncrement
import FTQCLean.FT.Reliability.Storage.PhysicalMemory
import FTQCLean.FT.Reliability.Storage.Rank
import FTQCLean.FT.Reliability.Storage.Signs
import FTQCLean.Quantum.Code.Subsystem.CleanQubit
import FTQCLean.Quantum.Code.Subsystem.DecodeUnitary
import FTQCLean.Quantum.Code.Subsystem.MajorityCode
import FTQCLean.Quantum.Code.Subsystem.MajorityCompression
import FTQCLean.Quantum.Code.Subsystem.MajorityCoordinates
import FTQCLean.Quantum.Code.Subsystem.MajoritySize
import FTQCLean.Quantum.Code.Subsystem.SubsystemRecovery
import FTQCLean.Quantum.Code.Subsystem.UnitaryRecovery

/-!
# Reliability of noisy quantum circuits

The names below are in the namespace `Reliability`. For a particular theorem,
one can import just its file.

## How many auxiliary qubits must start in a prescribed state?

* `Majority.arbitrary_distance` encodes one qubit on a square of 256 d⁴ sites.
  Only one auxiliary qubit starts in zero. The adjoint corrects the span of
  errors of weight at most ⌊(d−1)/2⌋. See `Quantum/Code/Subsystem/CleanQubit`.
* `SubsystemDistance.space` excludes zero initialized qubits for a nontrivial
  subsystem of distance at least two. The gauge state may be arbitrary.

## How long can a register preserve information?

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

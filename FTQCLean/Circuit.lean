/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedFaultBudget
import FTQCLean.Circuit.AddressedFaultHistory
import FTQCLean.Circuit.AddressedFaultSupport
import FTQCLean.Circuit.AddressedIdle
import FTQCLean.Circuit.AddressedLaneClock
import FTQCLean.Circuit.AddressedOnsiteClock
import FTQCLean.Circuit.BankAllocationClock
import FTQCLean.Circuit.BlankAllocation
import FTQCLean.Circuit.BornMarginal
import FTQCLean.Circuit.CoherentRecordedTail
import FTQCLean.Circuit.DecodedTraceReadout
import FTQCLean.Circuit.Dem
import FTQCLean.Circuit.FixedQuantumOutput
import FTQCLean.Circuit.GateSupport
import FTQCLean.Circuit.HeldRegister
import FTQCLean.Circuit.KrausMarginals
import FTQCLean.Circuit.LabelPath
import FTQCLean.Circuit.LayerLocations
import FTQCLean.Circuit.LocalPull
import FTQCLean.Circuit.Loss
import FTQCLean.Circuit.MaskFlip
import FTQCLean.Circuit.MatrixIsometry
import FTQCLean.Circuit.PauliPath
import FTQCLean.Circuit.PauliPull
import FTQCLean.Circuit.PauliSpace
import FTQCLean.Circuit.PreparedColumn
import FTQCLean.Circuit.ProjectiveRecord
import FTQCLean.Circuit.QuantumRecordInstrument
import FTQCLean.Circuit.RecordEffect
import FTQCLean.Circuit.RecordParity
import FTQCLean.Circuit.RecordPull
import FTQCLean.Circuit.RecordedContinuation
import FTQCLean.Circuit.RecordedGram
import FTQCLean.Circuit.RecordedKraus
import FTQCLean.Circuit.ReversibleArithmetic
import FTQCLean.Circuit.Timed
import FTQCLean.Circuit.TimedCore
import FTQCLean.Circuit.TimedParity
import FTQCLean.Circuit.TransversalCNOTDem
import FTQCLean.Circuit.TransversalCNOTDemIrreducible
import FTQCLean.Circuit.ZBack

/-!
# Umbrella module for `FTQCLean.Circuit`

Flat stabilizer circuits, Detector Error Models, loss propagation, and packed circuits.
-/

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.CCZPropagation
import FTQCLean.Clifford.CNOTSynthesis
import FTQCLean.Clifford.CSSEncoding
import FTQCLean.Clifford.Circuit
import FTQCLean.Clifford.CliffordEncodedCodes
import FTQCLean.Clifford.Counting
import FTQCLean.Clifford.DenseBlock
import FTQCLean.Clifford.DenseDiagonal
import FTQCLean.Clifford.DenseLocal
import FTQCLean.Clifford.DenseQuadratic
import FTQCLean.Clifford.DenseSU
import FTQCLean.Clifford.Encoding
import FTQCLean.Clifford.EncodingLowerBound
import FTQCLean.Clifford.Frame
import FTQCLean.Clifford.Gate
import FTQCLean.Clifford.GateProduct
import FTQCLean.Clifford.Generation
import FTQCLean.Clifford.Hierarchy
import FTQCLean.Clifford.HierarchyCount
import FTQCLean.Clifford.HierarchyLevels
import FTQCLean.Clifford.HierarchyNotGroup
import FTQCLean.Clifford.LayeredSynthesis
import FTQCLean.Clifford.LogicalEncoder
import FTQCLean.Clifford.Matrix.BasisMap
import FTQCLean.Clifford.Matrix.Encoder
import FTQCLean.Clifford.Matrix.Gates
import FTQCLean.Clifford.Matrix.Generation
import FTQCLean.Clifford.Matrix.Group
import FTQCLean.Clifford.Matrix.LogicalMeasurement
import FTQCLean.Clifford.Matrix.Maximal
import FTQCLean.Clifford.Matrix.Quotient
import FTQCLean.Clifford.Matrix.Stabilizer
import FTQCLean.Clifford.Matrix.UnitaryGeneration
import FTQCLean.Clifford.Matrix.Universality
import FTQCLean.Clifford.Maximal
import FTQCLean.Clifford.MaximalReduction
import FTQCLean.Clifford.NoisyGates.AdversarialZRotation
import FTQCLean.Clifford.NoisyGates.BiEntanglingCNOT
import FTQCLean.Clifford.NoisyGates.BiEntanglingClifford
import FTQCLean.Clifford.NoisyGates.DepolarizingThreshold
import FTQCLean.Clifford.NoisyGates.WorstCaseNoise
import FTQCLean.Clifford.NoisyGates.WorstCaseNoiseUpper
import FTQCLean.Clifford.OctahedronSimulation
import FTQCLean.Clifford.PauliAut
import FTQCLean.Clifford.QuditClifford
import FTQCLean.Clifford.QuditGeneration
import FTQCLean.Clifford.QuditGenerationAll
import FTQCLean.Clifford.SemiClifford.Conj
import FTQCLean.Clifford.SemiClifford.Diagonal
import FTQCLean.Clifford.SemiClifford.GottesmanMochon
import FTQCLean.Clifford.SemiClifford.Refutation
import FTQCLean.Clifford.SemiClifford.SignedPerm
import FTQCLean.Clifford.StandardEncoder
import FTQCLean.Clifford.Synthesis
import FTQCLean.Clifford.TCount.CCZBlocks
import FTQCLean.Clifford.TCount.ChainConstruction
import FTQCLean.Clifford.TCount.ChainExact
import FTQCLean.Clifford.TCount.Construction
import FTQCLean.Clifford.TCount.CycleExact
import FTQCLean.Clifford.TCount.CycleObstruction
import FTQCLean.Clifford.TCount.DegreeTwo
import FTQCLean.Clifford.TCount.Floor
import FTQCLean.Clifford.TCount.ForestConstruction
import FTQCLean.Clifford.TCount.GirthObstruction
import FTQCLean.Clifford.TCount.HadamardFree
import FTQCLean.Clifford.TCount.IsotropyFloor
import FTQCLean.Clifford.TCount.MatrixSemantics
import FTQCLean.Clifford.TCount.Nullity
import FTQCLean.Clifford.TCount.PhasePolynomial
import FTQCLean.Clifford.TCount.QuarticLift
import FTQCLean.Clifford.TCount.ShortestCycle
import FTQCLean.Clifford.TCount.SliceBound
import FTQCLean.Clifford.TCount.Steiner
import FTQCLean.Clifford.TCount.SteinerThirtyOne
import FTQCLean.Clifford.TCount.TwoPencils
import FTQCLean.Clifford.Tableau
import FTQCLean.Clifford.TableauSim

/-!
# Umbrella module for `FTQCLean.Clifford`

Clifford groups, symplectic automorphisms, tableaus, and Clifford encoders.
-/

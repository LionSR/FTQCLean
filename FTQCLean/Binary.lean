/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Boltzmann.BitEntropy
import FTQCLean.Binary.Boltzmann.Extremes
import FTQCLean.Binary.Boltzmann.Odds
import FTQCLean.Binary.Boltzmann.Repetition
import FTQCLean.Binary.Boltzmann.SyndromeEntropy
import FTQCLean.Binary.Boltzmann.Tilt
import FTQCLean.Binary.Boltzmann.Weights
import FTQCLean.Binary.BoolBridges
import FTQCLean.Binary.ExtendZero
import FTQCLean.Binary.F2
import FTQCLean.Binary.GateCost
import FTQCLean.Binary.LabelledCycleWalks
import FTQCLean.Binary.LabelledCycles
import FTQCLean.Binary.Matching.Bipartite
import FTQCLean.Binary.Matching.BipartiteVertexCover
import FTQCLean.Binary.Matching.Blossom.Algorithm
import FTQCLean.Binary.Matching.Blossom.Duality
import FTQCLean.Binary.Matching.Blossom.EdmondsMatching
import FTQCLean.Binary.Matching.Blossom.PlantedTreeShape
import FTQCLean.Binary.Matching.Blossom.Potential
import FTQCLean.Binary.Matching.Blossom.Run
import FTQCLean.Binary.Matching.Blossom.RunLength
import FTQCLean.Binary.Matching.Blossom.Structure
import FTQCLean.Binary.Matching.Blossom.Termination
import FTQCLean.Binary.Matching.BlossomImpl.Adjust
import FTQCLean.Binary.Matching.BlossomImpl.Augment
import FTQCLean.Binary.Matching.BlossomImpl.Chain
import FTQCLean.Binary.Matching.BlossomImpl.Expand
import FTQCLean.Binary.Matching.BlossomImpl.Grow
import FTQCLean.Binary.Matching.BlossomImpl.Outer
import FTQCLean.Binary.Matching.BlossomImpl.Reroot
import FTQCLean.Binary.Matching.BlossomImpl.Shrink
import FTQCLean.Binary.Matching.BlossomImpl.State
import FTQCLean.Binary.Matching.BoundaryRun
import FTQCLean.Binary.Matching.Certificate
import FTQCLean.Binary.Matching.Decoder
import FTQCLean.Binary.Matching.DecoderReduction
import FTQCLean.Binary.Matching.Dual
import FTQCLean.Binary.Matching.EndpointPairing
import FTQCLean.Binary.Matching.Greedy
import FTQCLean.Binary.Matching.GreedyCantor
import FTQCLean.Binary.Matching.Union
import FTQCLean.Binary.NormOneSidon
import FTQCLean.Binary.SplitHash
import FTQCLean.Binary.Tricolor.AlternatingTriples
import FTQCLean.Binary.Tricolor.Behrend
import FTQCLean.Binary.Tricolor.Capacity
import FTQCLean.Binary.Tricolor.DiagonalTriples
import FTQCLean.Binary.Tricolor.Entropy
import FTQCLean.Binary.Tricolor.Layers
import FTQCLean.Binary.Tricolor.LineMatching
import FTQCLean.Binary.Tricolor.LongSelection
import FTQCLean.Binary.Tricolor.PowerSelection
import FTQCLean.Binary.Tricolor.Products
import FTQCLean.Binary.Tricolor.Selection
import FTQCLean.Binary.Tricolor.Sizing
import FTQCLean.Binary.Tricolor.SumFreeBound
import FTQCLean.Binary.Tricolor.Tables
import FTQCLean.Binary.Tricolor.TriangleCounting
import FTQCLean.Binary.Tricolor.TriangleDensity
import FTQCLean.Binary.Tricolor.TriangleIsolation
import FTQCLean.Binary.Tricolor.TriangleProducts
import FTQCLean.Binary.Tricolor.TriangleRemoval
import FTQCLean.Binary.UnionFind.Automaton
import FTQCLean.Binary.UnionFind.AutomatonRule
import FTQCLean.Binary.UnionFind.ClusterAutomaton
import FTQCLean.Binary.UnionFind.ClusterParity
import FTQCLean.Binary.UnionFind.ClusterRadius
import FTQCLean.Binary.UnionFind.CoarseGraph
import FTQCLean.Binary.UnionFind.CycleGeneration
import FTQCLean.Binary.UnionFind.Decoder
import FTQCLean.Binary.UnionFind.Distance
import FTQCLean.Binary.UnionFind.DoublingGrowth
import FTQCLean.Binary.UnionFind.Equivariant
import FTQCLean.Binary.UnionFind.ErasureML
import FTQCLean.Binary.UnionFind.ForestMoat
import FTQCLean.Binary.UnionFind.Gates
import FTQCLean.Binary.UnionFind.Growth
import FTQCLean.Binary.UnionFind.Peeling
import FTQCLean.Binary.UnionFind.PeelingML
import FTQCLean.Binary.UnionFind.PeelingRun
import FTQCLean.Binary.UnionFind.Radius
import FTQCLean.Binary.UnionFind.Rounds
import FTQCLean.Binary.UnionFind.Run
import FTQCLean.Binary.UnionFind.SpanningForest
import FTQCLean.Binary.UnionFind.Witness
import FTQCLean.Binary.UnionFind.WitnessMulti
import FTQCLean.Binary.WeightFloor
import FTQCLean.Binary.WeightFloor.GramGap
import FTQCLean.Binary.WeightFloor.SavingBounds
import FTQCLean.Binary.WeightFloor.ShellCost
import FTQCLean.Binary.WeightFloor.ThirdLayer

/-!
# Umbrella module for `FTQCLean.Binary`

Binary vectors, `F2` linear algebra, and combinatorial matching primitives.
-/

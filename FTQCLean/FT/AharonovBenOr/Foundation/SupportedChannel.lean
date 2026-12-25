/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Channel.KrausMap.KrausFamilyComp
import QICLean.Channel.KrausMap.KrausFamilyMixture
import QICLean.ManyBody.Sites.Product.ProductFamily
import QICLean.Channel.POVM.Helstrom
import QICLean.Channel.KrausMap.KrausFamilyProd

/-!
# Channels supported on a relation

Kraus circuits whose operators respect a relation between inputs and outputs, and their measured
outputs.
-/

open Matrix Finset

/-!
## Relational support of finite Kraus circuits

The support of a product is contained in the relational composition.
Interference may remove histories, so the converse is intentionally absent.
We attach the proof to the channel during compilation, before applying
a sparsity argument or selecting a stochastic law.
-/

namespace FTQCLean.AharonovBenOr

noncomputable section

/-- A trace-preserving circuit with support of each individual Kraus
matrix contained in the indicated relation on its two bases. -/
structure SupportedChannel {X Y : Type} [DecidableEq X] [Fintype Y] (R : X → Y → Prop) where
  channel : KrausFamily X Y
  tp : channel.IsTP
  support : ∀ (a : channel.Index) (x : X) (y : Y), channel.op a y x ≠ 0 → R x y

namespace SupportedChannel

variable {X Y Z : Type} [DecidableEq X] [Fintype Y] {R : X → Y → Prop}

/-- Only enlarge the support relation, leaving every operator intact. -/
def weaken {P : X → Y → Prop} (K : SupportedChannel R) (h : ∀ x y, R x y → P x y) :
    SupportedChannel P :=
  ⟨K.channel, K.tp, fun a x y ha => h x y (K.support a x y ha)⟩

/-- Use a general noisy instrument at one marked physical location. -/
def arbitrary (K : KrausFamily X Y) (h : K.IsTP) :
    SupportedChannel (fun (_ : X) (_ : Y) => True) :=
  ⟨K, h, fun _ _ _ _ => trivial⟩

/-- Serial composition with an actual intermediate basis and a pair
of environment records. -/
def thenDo [DecidableEq Y] [Fintype Z] {S : Y → Z → Prop}
    (K : SupportedChannel R) (L : SupportedChannel S) :
    SupportedChannel (fun x z => ∃ y, R x y ∧ S y z) where
  channel := L.channel.comp K.channel
  tp := L.tp.comp K.tp
  support a x z ha := by
    change (L.channel.op a.1 * K.channel.op a.2) z x ≠ 0 at ha
    rw [Matrix.mul_apply] at ha
    obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero ha
    exact ⟨y, K.support a.2 x y (right_ne_zero_of_mul hy),
      L.support a.1 y z (left_ne_zero_of_mul hy)⟩

/-- Input and output wires are physically permuted without dropping,
reusing or postselecting any port. -/
def rewire {U V : Type} [DecidableEq U] [Fintype V] (K : SupportedChannel R)
    (a : U ≃ X) (b : V ≃ Y) : SupportedChannel (fun x y => R (a x) (b y)) :=
  ⟨K.channel.reindex a b, K.tp.reindex a b, fun j x y h => K.support j (a x) (b y) h⟩

/-- Disjoint parallel composition. Local replacements may depend on the
same external draw. This product concerns their quantum ports at a fixed
draw, and puts no product hypothesis on the law of the draw. -/
def parallel {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → X → Y → Prop}
    (K : ∀ i, SupportedChannel (S i)) :
    SupportedChannel (fun (x : ι → X) (y : ι → Y) => ∀ i, S i (x i) (y i)) where
  channel := ManyBody.prodFamily (fun i => (K i).channel)
  tp := KrausFamily.IsTP.prodFamily fun i => (K i).tp
  support a x y ha i := by
    change (∏ j, (K j).channel.op (a j) (y j) (x j)) ≠ 0 at ha
    exact (K i).support (a i) (x i) (y i) (prod_ne_zero_iff.mp ha i (mem_univ i))

/-- Read the input into an environment and return the indicated value.
This supplies an explicit clean primitive even for a noninjective function.
Clean injective primitives can also keep their coherence. -/
def compute [Fintype X] [DecidableEq Y] (g : X → Y) :
    SupportedChannel (fun x y => y = g x) where
  channel := ⟨X, fun a => Matrix.single (g a) a 1⟩
  tp := by
    rw [KrausFamily.isTP_iff_effect_eq_one]
    change ∑ a, (Matrix.single (g a) a (1 : ℂ))ᴴ * Matrix.single (g a) a 1 = 1
    ext x y
    simp [Matrix.sum_apply, Matrix.conjTranspose_single, Matrix.single_mul_single_same,
      Matrix.single_apply, Matrix.one_apply, ite_and]
  support a x y h := by
    change Matrix.single (g a) a (1 : ℂ) y x ≠ 0 at h
    simp only [Matrix.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h
    exact h.1.symm.trans (congrArg g h.2)

/-- A coherent basis isometry, in particular the clean fanout. -/
def embed [DecidableEq Y] (g : X ↪ Y) :
    SupportedChannel (fun x y => y = g x) where
  channel := KrausFamily.single (Matrix.of fun y x => if y = g x then (1 : ℂ) else 0)
  tp := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    ext x y
    simp [Matrix.mul_apply, Matrix.one_apply, g.injective.eq_iff, eq_comm]
  support _ x y h := by
    change (if y = g x then (1 : ℂ) else 0) ≠ 0 at h
    simpa using h

end SupportedChannel

end

end FTQCLean.AharonovBenOr

/-!
## Measured outputs of a supported circuit, including an untouched reference

A support calculation on individual basis entries lifts to equality of
the *entire* classical/quantum output for any input operator. This uses
Kraus completeness, including cancellation of off-diagonal terms. Squared
amplitudes of intermediate computational paths are never used as weights.
-/

section

open scoped Kronecker ComplexOrder

namespace FTQCLean.AharonovBenOr.SupportedChannel

noncomputable section

variable {X Y O E : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq O] [Fintype E] [DecidableEq E] {R : X → Y → Prop}

/-- Unnormalized mass of one coarse-grained measurement result. -/
def mass (read : X → O) (ρ : Matrix X X ℂ) (o : O) : ℂ :=
  ∑ x with read x = o, ρ x x

def born (read : X → O) (ρ : Matrix X X ℂ) (o : O) : ℝ := (mass read ρ o).re

omit [DecidableEq X] in
theorem born_dist [Fintype O] (read : X → O) {ρ : Matrix X X ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace.re = 1) : IsProbDist (born read ρ) := by
  constructor
  · intro o
    rw [born, mass, Complex.re_sum]
    exact sum_nonneg fun x _ => hρ.diag_nonneg.1
  · unfold born mass
    rw [← Complex.re_sum, sum_fiberwise_of_maps_to (g := read) (fun _ _ => mem_univ _)]
    exact ht

theorem output_dist [Fintype O] (K : SupportedChannel R) (read : Y → O)
    {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace.re = 1) :
    IsProbDist (born read (K.channel.map ρ)) :=
  born_dist _ (K.channel.map_posSemidef hρ) (by rw [KrausFamily.trace_map K.tp, ht])

def test (read : X → O) (o : O) : Matrix X X ℂ :=
  Matrix.diagonal fun x => if read x = o then 1 else 0

theorem trace_test (read : X → O) (ρ : Matrix X X ℂ) (o : O) :
    (test read o * ρ).trace = mass read ρ o := by
  simp [test, trace, Matrix.diag, mass, sum_filter]

/-- Pull a decoded event through each individual Kraus operator. -/
theorem intertwines [DecidableEq Y] (K : SupportedChannel R) (f : X → O) (g : Y → O)
    (h : ∀ x y, R x y → g y = f x) (a : K.channel.Index) (o : O) :
    test g o * K.channel.op a = K.channel.op a * test f o := by
  ext y x
  rw [test, test, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hz : K.channel.op a y x = 0
  · simp [hz]
  · rw [h x y (K.support a x y hz), mul_comm]

/-- Completeness, not an independence or a classical path assumption,
transfers the decoded outcome law from computational basis inputs. -/
theorem mass_map (K : SupportedChannel R) (f : X → O) (g : Y → O)
    (h : ∀ x y, R x y → g y = f x) (ρ : Matrix X X ℂ) :
    mass g (K.channel.map ρ) = mass f ρ := by
  classical
  funext o
  have he : test g o * K.channel.map ρ = K.channel.map (test f o * ρ) := by
    rw [KrausFamily.map_apply, KrausFamily.map_apply, Matrix.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, K.intertwines f g h]
    simp only [Matrix.mul_assoc]
  rw [← trace_test, he, KrausFamily.trace_map K.tp, trace_test]

theorem born_map (K : SupportedChannel R) (f : X → O) (g : Y → O)
    (h : ∀ x y, R x y → g y = f x) (ρ : Matrix X X ℂ) :
    born g (K.channel.map ρ) = born f ρ := by
  funext o
  rw [born, K.mass_map f g h, born]

/-- An arbitrary block, including off-diagonal reference coordinates. -/
def block (ρ : Matrix (X × E) (X × E) ℂ) (i j : E) : Matrix X X ℂ :=
  ρ.submatrix (·, i) (·, j)

omit [Fintype Y] [DecidableEq X] in
theorem tensor_block (K : KrausFamily X Y) (ρ : Matrix (X × E) (X × E) ℂ) (i j : E) :
    block ((K.tensorRight E).map ρ) i j = K.map (block ρ i j) := by
  ext y z
  simp only [block, KrausFamily.map_apply, Matrix.submatrix_apply, Matrix.sum_apply]
  refine Fintype.sum_equiv
    (⟨Prod.fst, fun a => (a, ()), fun _ => rfl, fun _ => rfl⟩ : K.Index × Unit ≃ K.Index)
    _ _ fun a => ?_
  simp [KrausFamily.tensorRight, KrausFamily.prod, KrausFamily.single,
    apply_ite (starRingEnd ℂ), Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- The subnormalized residual reference in each classical outcome. -/
def cq (read : X → O) (ρ : Matrix (X × E) (X × E) ℂ) (o : O) : Matrix E E ℂ :=
  Matrix.of fun i j => mass read (block ρ i j) o

/-- Equality of the physical and ideal classical/quantum instruments.
The input can be entangled with the reference. -/
theorem cq_map (K : SupportedChannel R) (f : X → O) (g : Y → O)
    (h : ∀ x y, R x y → g y = f x) (ρ : Matrix (X × E) (X × E) ℂ) :
    cq g ((K.channel.tensorRight E).map ρ) = cq f ρ := by
  funext o
  ext i j
  simp only [cq, Matrix.of_apply, tensor_block, K.mass_map f g h]

end

end FTQCLean.AharonovBenOr.SupportedChannel

end

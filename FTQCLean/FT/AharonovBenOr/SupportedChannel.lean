/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Operations

/-!
# Relational support of finite Kraus circuits

The support of a product is contained in the relational composition.
Interference may remove histories, so the converse is intentionally absent.
We attach the proof to the channel during compilation, before applying
a sparsity argument or selecting a stochastic law.
-/

open Matrix Finset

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
  channel := KrausFamily.pi (fun i => (K i).channel)
  tp := KrausFamily.isTP_pi fun i => (K i).tp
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

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.QECC
import FTQCLean.FT.AharonovBenOr.Computation.Code.Spread
import FTQCLean.FT.AharonovBenOr.Computation.Code.Facilities

/-!
# The computation-code data of Section 7.1

The procedures are circuits over the same alphabet with the explicit
wait convention. Unit spread concerns individual procedures. For
larger spread, the test is on the procedure preceded by parallel
correction. The proof of existence below uses only a projection of
these data and does not infer the induction of Lemma 9.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace ComputationCode

open Target

def rectangle (R : Script G S S) (u : Script G (grid A S) (grid A S)) (h : Nontrivial A) :
    Script G (grid A S) (grid A S) :=
  let : Nonempty A := @Nontrivial.to_nonempty A h
  (parallelRecovery R A).thenDo u

def oneBlock (S : Ports) : S → Unit := fun _ => ()

def blocksOf (A S : Ports) : grid A S → A := Prod.fst

/-- Definitions 9, 13 and 20 together with the larger-spread
paragraph on page 1263. The parameter q counts correctable sites.
The separate numerical restriction for Lemma 9 is not needed for
the existence proof via universal compilation. -/
structure Definition20 (G : Alphabet Q) (W : SetUp Q) (S : Ports) (q ℓ : ℕ) where
  code : Code Q S
  positive : 0 < ℓ
  universal : W.Valid
  uses : Letters G W
  recovery : Script G.clocked S S
  repairTime : recovery.Timed
  corrects : Corrects code q recovery
  range : RecoveryRange code recovery
  prepare : Script G.clocked start S
  zero : Performs prepare (1 : Act Q start start)
    (code.embed * loadWord (A := one) (Q := Q) (fun _ => W.blank))
  prepareSpread : Spread q ℓ (oneBlock start) (oneBlock S) (1 : Act Q start start) prepare
  decode : Script G.clocked S S
  copies : Performs decode code.embed (Code.repeat Q S)
  readSpread : Spread q ℓ (oneBlock S) (oneBlock S) code.embed decode
  procedure : W.letters → Script G.clocked (grid W.arity S) (grid W.arity S)
  timed : ∀ g, (procedure g).Timed
  realizes : ∀ g, Performs (procedure g) (code.columns W.arity)
    (code.columns W.arity * g.val.val)
  repairSpread : ℓ = 1 → Spread q 1 (oneBlock S) (oneBlock S) code.embed recovery
  gateSpread : ℓ = 1 → ∀ g, Spread q 1 (blocksOf W.arity S) (blocksOf W.arity S)
    (code.columns W.arity) (procedure g)
  rectangleSpread : 1 < ℓ → ∀ g, Spread q ℓ (blocksOf W.arity S) (blocksOf W.arity S)
    (code.columns W.arity) (rectangle recovery (procedure g) universal.fan_in)

variable {W : SetUp Q} {u ℓ : ℕ}

def Definition20.clean (c : Definition20 G W S u ℓ) : RangeWitness G.clocked :=
  witness c.code c.recovery c.range

theorem Definition20.hardware (c : Definition20 G W S u ℓ) (h : Basic W G) :
    G.clocked.UniversalFamily :=
  c.clean.available h c.universal c.uses

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction

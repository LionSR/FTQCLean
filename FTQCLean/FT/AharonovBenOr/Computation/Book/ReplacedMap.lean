/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.RepeatedLink
import FTQCLean.FT.AharonovBenOr.Network.Channel.Outputs

/-!
# Simulation on arbitrary encoded inputs for sparse local replacements
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {u : Net G J A B} {a : J → Labels m r}

def decodedRun (c : Code Q S) (v : Script H S S) (P : Book G S m) (u : Net G J A B)
    (a : J → Labels m r) (d : Hardware G (sites m r J)) : Device Q A B :=
  (repeatedRead c v r B).comp ((P.execute r u a d).comp (repeatedEncode c r A))

theorem Corrects.simple_run [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : ρ ≤ q) (hp : P.LocalRule (cut c ρ) k) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) (d : Hardware G (sites m r J)) :
    (decodedRun c v P u a d).map = u.ideal.map := by
  obtain ⟨T, ht⟩ := u.simple_thin hu
  have hd : (decodedRun c v P u a d).IsTP :=
    (hr.repeatedRead_tp _ _).comp ((P.execute_tp _ _ _ _).comp (repeatedEncode_tp _ _ _))
  refine line_agreement (fun _ => Classical.arbitrary Q) hd u.ideal_tp T ?_
    (fun i => ht _ (u.ideal_mem i))
  intro i
  apply ht
  have he := hc.recursive hk hp (Classical.arbitrary Q) r u a _
    ((P.compile r u).run_mem _ d i.2.1) i.1 i.2.2
  rw [Matrix.mul_assoc, show (fun j => Labels.bad k (a j)) = (fun _ => false) from
    funext ha] at he
  exact he

theorem RecoveryRange.run_link [Nonempty Q] (hr : RecoveryRange c v)
    {o : B → F} {w : Net G J A F} (he : Extension id o u w) (hi : Function.Injective o)
    (P : Book G S m) (a : J → Labels m r) (d : Hardware G (sites m r J)) :
    Link id o (decodedRun c v P u a d) (decodedRun c v P w a d) := by
  have hm := (he.compile P r).run (flatten m r a) d
  rw [regionMap_id] at hm
  exact ((Link.refl (repeatedEncode c r A)).thenDo hm).thenDo (hr.repeated_link r hi)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Timing

/-!
# A physical prefix implements the logical channel up to diamond error
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {c : Code Q S} {v : Script H S S} {P : Book G S m}
    {u : Net G J A B} {η ε : ℝ}

abbrev EncodedMap [DecidableEq I] (x : Rows G I (region S r A) (region S r B))
    (c : Code Q S) (v : Script H S S) (u : Net K J A B) (μ ε : ℝ) :=
  Channel (repeatedEncode c r A) (repeatedRead c v r B) x u μ ε

variable [DecidableEq J] [Fintype J] [Nonempty Q]
    {t : Chain m w r (univ : Finset J)} [DecidableEq (sites m r J)]

theorem Logical.prefix (h : Logical c v P u t) (hr : RecoveryRange c v)
    (T : Terminal G (sites m r J) (region S r B))
    (ht : (T.finish (P.compile r u)).Timed)
    (ho : (T.finish (P.compile r u)).events.Nodup)
    (he : 2 * amount m w r (Fintype.card J) ≤ ε) :
    ∃ x, Initial x (T.timeline (P.compile r u) ht) ∧ EncodedMap x c v u (strength m w) ε := by
  let b := P.compile r u
  obtain ⟨hb, hp⟩ := first_periods T b ht
  have hn := ho.sublist (part T b)
  have ha : Agrees (repeatedEncode c r A) (repeatedRead c v r B) u b t :=
    fun _ hf _ hk hh => h.exact_map hf hk hh
  have hh := ha.channel (repeatedEncode_tp _ _ _) (hr.repeatedRead_tp _ _) hb hn
  exact ⟨b.timeline hb, hp, hh.move (Diamond.refl _) (by rwa [add_zero])⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

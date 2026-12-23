/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Deployment

/-!
# Exact translation of the original request up to the canonical labels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam Press

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    {L : Synthesis W (a.gates V) w d} {z : Seam.Panel Y A B}
    {h : Definition20 (Target.alphabet W) W S q ℓ} {u : Net V J A B} {j : ℕ}

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty E]

theorem Issued.matches [Fintype J] (hi : Issued D a L k j u z)
    (hd : Vacant D.compiler) (ho : z.rows.net.events.Nodup) :
    Matches D a (height w d (k * Fintype.card X) j u.events.length)
      (pins Z X E w d k (query u j)) z (emit D a L k (query u j)) := by
  let b := k * Fintype.card X
  have hm := deployed (D := D) (u := u) (r := height w d b j (a.expand u).events.length)
    (implementation_period L b j (a.expand u).events.length) hd ho hi
  unfold implementation at hm
  rw [pad_script, a.events] at hm
  have he : size (G := V) b (query u j) = Launch.volume b u.events.length :=
    congrArg (Launch.volume b) (count_encode u)
  unfold emit pins printed repetitions paper
  rw [he]
  exact hm

theorem Installed.matches (hi : Installed D a L k j u z)
    (hd : Vacant D.compiler) (ho : z.rows.net.events.Nodup) :
    Matches D a (height w d (k * Fintype.card X) j u.events.length)
      (pins Z X E w d k (query u j)) z (emit D a L k (query u j)) := by
  have hm := Issued.matches hi hd ho
  have he : query (Entrance.canonical u) j = query u j := by
    rw [query, ← encode_forget, Entrance.canonical_forget, encode_forget, query]
  rwa [he, Entrance.canonical_length] at hm

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

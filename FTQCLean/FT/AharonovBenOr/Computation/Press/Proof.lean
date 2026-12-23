/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Graph
import FTQCLean.FT.AharonovBenOr.Printer.File.Translation

/-!
# One polynomial machine describes every admissible scheduling of its file
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam

variable [Nonempty S] [Nonempty A] [Nonempty B]
    {h : Definition20 (Target.alphabet W) W S q ℓ} {Z : Installation W S H}
    {D : Synthesis W G w d} {z : Seam.Panel H A B} {u : Net G J A B} {j : ℕ}

def emit (Z : Installation W S H) (D : Synthesis W G w d) (k : ℕ)
    (u : Request G.Symbol) :=
  printed W.blank D Z.code.book Z.code.reader Z.device.compiler k Z.code.period
    (factor w d) u

def pins (Z : Installation W S H) (w d k : ℕ) (u : Request G.Symbol) :=
  repetitions (G := G) S w d k Z.code.period (factor w d) u

theorem implementation_period (D : Synthesis W G w d) (k j n : ℕ) :
    (implementation D k j n).Fits (clock w d (bits w d k j n)) w :=
  pad_clock _ (D.fits _) le_rfl


theorem deployed {L : Implementation (Launch.symbols G W.blank)
      (Target.alphabet W).clocked s}
    (ht : L.Fits t w)
    (hi : Launch.LaidOut Z r (L.expand (Launch.first G J W.blank A))
      (L.expand (Launch.rest W.blank u)) z) :
    let a := t * Z.code.period ^ r
    Matches Z r (copiesPer S r a) z
      (expandFile Z.device.compiler (body Z.code.book Z.code.reader W.blank r a
        (Fintype.card A) (Fintype.card B)
        (expandFile L (inputFile G W.blank (Fintype.card A)))
        (expandFile L (useFile G W.blank (Fintype.card A) (normalize (encode u)))))) := by
  have hf := expand_file L (input_script W.blank G J (natural_order A))
  have hr := expand_file L (use_script W.blank (ordered_file u))
  have hm := laid_out hf hr hi
  dsimp only at hm
  rwa [ht.ticks_expand, Launch.first_tick, Nat.one_mul] at hm

theorem Issued.matches [Fintype J] (hi : Issued Z D k j u z) :
    Matches Z (height w d k j u.events.length) (pins Z w d k (query u j)) z
      (emit Z D k (query u j)) := by
  have hm := deployed (Z := Z) (u := u) (r := height w d k j u.events.length)
    (implementation_period D k j u.events.length) hi
  unfold implementation at hm
  rw [pad_script] at hm
  have he : size (G := G) k (query u j) = Launch.volume k u.events.length :=
    congrArg (Launch.volume k) (count_encode u)
  unfold emit pins printed repetitions paper
  rw [he]
  exact hm

theorem Installed.matches (hi : Installed Z D k j u z) :
    Matches Z (height w d k j u.events.length) (pins Z w d k (query u j)) z
      (emit Z D k (query u j)) := by
  have hm := Issued.matches hi
  have he : query (Entrance.canonical u) j = query u j := by
    rw [query, ← encode_forget, Entrance.canonical_forget, encode_forget, query]
  rwa [he, Entrance.canonical_length] at hm

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

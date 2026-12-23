/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Machine
import FTQCLean.FT.AharonovBenOr.Printer.File.Checked
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Schedule

/-!
# The raw file certifies the physical schedule after occurrence renumbering
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open InputMap Entrance

variable {W : Alphabet T} {U' : Alphabet T} [Nonempty X] [Nonempty S]
    (a : Adapter T (words X Q)) (g : Adapter Q (words Y T))
    (D : Bank (a.gates U') G w d) (P : Book G S m) (L R : Reader G S m)
    (Z : Implementation (alphabet (g.gates G)) W t)

variable [Nonempty A] [Nonempty B]

theorem raw_scheduled (c : ℕ) {s q : ℕ} (ht : Z.Fits s q)
    (u : Net U' J A B) (k : ℕ)
    (z : Z.Schedule ((g.expand (protectedNet a D P L R c u k)).primeInputs
      (selection S (rounds c k u.events.length) A a g)) true)
    (hn : z.rows.net.events.Nodup) :
    ∃ p : Wiring W, p.Parses (rawFile a g D P L R Z c (query u k)) ∧
      Indexed z.rows.net
        (hardwareOrder X S Y (rounds c k u.events.length) A)
        (hardwareOrder X S Y (rounds c k u.events.length) B) p := by
  let r := rounds c k u.events.length - 1
  have he := raw_protected g Z a L P R ht (enter_file a D c u k) r
  have hd : r + 1 = rounds c k u.events.length := rfl
  rw [hd] at he
  obtain ⟨p, hp, hu⟩ := he
  refine ⟨p, ?_, ?_⟩
  · have hb : rawBody a g D P L R c (query u k) =
        rawProtected g a L P R r (Fintype.card A) (Fintype.card B)
          (enter a D c (query u k)) := by
      change rawProtected g a L P R (rounds c k (CircuitCode.count (encode u)) - 1)
        (Fintype.card A) (Fintype.card B) (enter a D c (query u k)) = _
      rw [count_encode]
    rw [rawFile, hb]
    exact hp
  exact (hu.indexed (z.orders.events.nodup_iff.mpr hn)).reorder z.orders

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

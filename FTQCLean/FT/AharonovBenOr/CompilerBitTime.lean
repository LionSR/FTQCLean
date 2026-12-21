/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitPacket
import FTQCLean.FT.AharonovBenOr.CompilerBitOutput

/-!
# A Turing step bound polynomial in the number of requested bits

The bound includes the encoded descriptions and the final halt.
No input-dependent data are installed in the finite control.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

def packetBound (q : Data (Fin m) d) (k : ℕ) : ℕ :=
  let j := q.cutoff k
  2 * k + 1 + (2 * recordBound (j + 1) (recordBound m (gridBound d j)) + 1 +
    recordBound (j + 1) (gridBound d j))

variable {q : Data (Fin m) d} {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ}
    {U : Matrix.specialUnitaryGroup (Fin d) ℂ} {p : Tape m d}

theorem packet_size (hp : Valid q g U p) : (tape m d p).length ≤ packetBound q p.1 := by
  simp only [tape, both, pair_length, unary_length]
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ (gate_length hp))) (target_length hp)) _

theorem cutoff_poly (q : Data (Fin m) d) : Bound id q.cutoff := by
  have h := Bound.same (id : ℕ → ℕ)
  exact (h.add (Bound.const _ (3 * q.b))).add ((Bound.const _ 2).mul (h.succ.mul (h.limit q)))

theorem packet_poly (q : Data (Fin m) d) : Bound id (packetBound q) := by
  have h := cutoff_poly q
  have hf := h.grid d
  have hg := h.succ.record ((Bound.const _ m).record hf)
  exact (Bound.affine _ 2 1).add (((Bound.const _ 2).mul hg).succ.add (h.succ.record hf))

theorem Fast.budget {f : α → β} (hf : Fast a b f) {r : α → ℕ}
    (h : Bound r (length a)) :
    ∃ (P : Block) (p : ℕ[X]), ∀ x, Nonempty (TM2OutputsInTime P.bundle
      (a x) (Option.some (b (f x))) (p.eval (r x))) := by
  obtain ⟨_, P, t, ht, hp⟩ := hf
  obtain ⟨q, hq⟩ := h.trans ht
  refine ⟨P, q + 1, fun x => ?_⟩
  rw [eval_add, eval_one]
  exact ((hp x []).mono (hq x)).finish

theorem run_budget (hb : 1 ≤ q.b) (on : Fin m → Bool) :
    ∃ (P : Block) (p : ℕ[X]), ∀ t : Tape m d, (tape m d t).length ≤ packetBound q t.1 →
      Nonempty (TM2OutputsInTime P.bundle (tape m d t)
        (some (word m (emit q on t))) (p.eval t.1)) := by
  obtain ⟨_, P, r, ⟨q₁, h₁⟩, he⟩ := emit_fast hb on
  obtain ⟨q₂, h₂⟩ := packet_poly q
  refine ⟨P, q₁.comp q₂ + 1, fun t ht => ?_⟩
  rw [eval_add, eval_one, eval_comp]
  exact ((he t []).mono ((h₁ t).trans (monotone_eval q₁ (ht.trans (h₂ _))))).finish

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

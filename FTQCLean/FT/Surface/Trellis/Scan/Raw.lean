/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Select

/-!
# A causal raw-report port

A call takes the current spatial check word. It retains that word
until the next call, with the cost book. The initial stencil may
discard a subset of the checks. The terminal call uses the same
update. No search over earlier reports occurs at the end.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

abbrev Register (Q L : Type) (k : ℕ) := Word Q × Book Q L k

variable {Q L : Type} {N k : ℕ}

def sample (r : Fin N → Word Q) (i : ℕ) : Word Q :=
  if h : i < N then r ⟨i, h⟩ else 0

def input (first : Word Q → Word Q) (i : ℕ) (last now : Word Q) : Word Q :=
  if i = 0 then first now else now + last

def Reports (first : Word Q → Word Q) (r : Fin N → Word Q) (y : Word (Fin N × Q)) : Prop :=
  ∀ i < N, atTime y i = input first i (sample r (i - 1)) (sample r i)

theorem size [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] :
    Fintype.card (Register Q L k) =
      2 ^ Fintype.card Q * (k + 2) ^ (2 ^ Fintype.card Q * 2 ^ Fintype.card L) := by
  simp only [Register, Book, Key, Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card F2 = 2 from rfl]

variable {O V : Type} [Fintype Q] [Fintype O] [Fintype V]
    {D : DistProblem (Fin N × Q) O V} (B : Port D L)
    (first : Word Q → Word Q) (r : Fin N → Word Q)

noncomputable def Port.push (i : ℕ) (s : Register Q L k) (w : Word Q) : Register Q L k :=
  (w, B.update i s.2 (input first i s.1 w))

noncomputable def Port.stream (k : ℕ) : ℕ → Register Q L k
  | 0 => (0, emptyBook Q L k)
  | i + 1 => B.push first i (Port.stream k i) (sample r i)

theorem Port.no_future {t : Fin N → Word Q} (i : ℕ) (h : ∀ j : Fin N, j.val < i → r j = t j) :
    B.stream first r k i = B.stream first t k i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : sample r i = sample t i := by
      simp only [sample]
      split
      · exact h _ (Nat.lt_succ_self _)
      rfl
    rw [Port.stream, Port.stream, e, ih (fun j hj => h j (by omega))]

theorem Port.runs {y : Word (Fin N × Q)} (good : Reports first r y) (i : ℕ) (hi : i ≤ N) :
    (B.stream first r k i).2 = B.scan k y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Port.stream, Port.push, Port.scan, good i hi]
    dsimp only
    rw [ih (by omega)]
    cases i with
    | zero => simp [input]
    | succ i => rw [Port.stream]; rfl

noncomputable def Port.emit :=
  close (B.stream first r (Fintype.card V) N).2

theorem Port.raw {y : Word (Fin N × Q)} (good : Reports first r y) :
    B.emit first r = B.signal (B.decoder.decode y) := by
  rw [Port.projection, Port.emit, B.runs first r good _ le_rfl]
  rfl

end SurfaceComputation.Frontier

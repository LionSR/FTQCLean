/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2

/-!
# Binary words as sequences

A binary word of length `n` read as a sequence of bits indexed by `ℕ`, zero after the last letter.
The records of circuits of different lengths are compared in this form.

Source: Gottesman, Section 3.4.3 (binary vectors).

## Main definitions

* `F2.ext0`: the extension of a binary word by zeros.
-/

namespace F2

/-- A binary word of length `n` extended by zeros to all of `ℕ`. -/
def ext0 {n : ℕ} (f : Fin n → F2) (i : ℕ) : F2 := if h : i < n then f ⟨i, h⟩ else 0

@[simp] theorem ext0_val {n : ℕ} (f : Fin n → F2) (i : Fin n) : ext0 f i.val = f i := by
  simp [ext0]

end F2

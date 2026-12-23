/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Sparse

/-!
# Recursive majority on hierarchically corrupted repetition strings

Aharonov–Ben-Or §7.2 and Lemma 9 (arXiv:quant-ph/9906129).
This is the classical decision statement. The physical decoding channel
and its action on a quantum state with a reference are separate.
-/

namespace FTQCLean.AharonovBenOr
namespace Labels

/-- At each internal node, take a strict majority of the recursively decoded
child bits. A tie is decoded as zero; the theorem uses a strict radius. -/
def majority {m : Nat} : {r : Nat} → Labels m r → Bool
  | 0, x => x
  | _r + 1, x => decide (m < 2 * tally (fun i => majority (x i)))

/-- The measured string disagrees from a repetition of `b` only on a
hierarchically sparse support. -/
def SparseDisagreement {m r : Nat} (k : Nat) (x : Labels m r) (b : Bool) : Prop :=
  Sparse k (zip Bool.xor x (constant b r))

/-- If every good child votes for `b` and there are at most `k` bad children,
the parent votes for `b`, as long as `2 * k < m`. -/
theorem majority_of_sparseDisagreement {m r k : Nat} (hradius : 2 * k < m)
    {x : Labels m r} {b : Bool} (h : SparseDisagreement k x b) :
    majority x = b := by
  induction r with
  | zero =>
      cases b <;> cases x <;> simp_all [SparseDisagreement, Sparse, bad, zip,
        constant, majority, Bool.xor]
  | succ r ih =>
      let badChild : Fin m → Bool :=
        fun i => bad k (zip Bool.xor (x i) (constant b r))
      have hc : tally badChild ≤ k := by
        unfold SparseDisagreement at h
        rw [sparse_succ] at h
        exact h
      have hv : ∀ i, majority (x i) ≠ b → badChild i = true := by
        intro i hi
        cases hh : badChild i
        · exact False.elim (hi (ih hh))
        · rfl
      change decide (m < 2 * tally (fun i => majority (x i))) = b
      cases hb : b
      · have hv' : tally (fun i => majority (x i)) ≤ tally badChild :=
          tally_mono (fun i hi => hv i (by simp [hi, hb]))
        simp only [decide_eq_false_iff_not]
        omega
      · have hv' : tally (fun i => !majority (x i)) ≤ tally badChild :=
          tally_mono (fun i hi => hv i (by simpa [hb] using hi))
        have hsum := tally_complement (fun i => majority (x i))
        simp only [decide_eq_true_eq]
        omega

/-- The classical postprocessing for several disjoint output blocks is
coordinatewise and requires no independence assumptions between them. -/
theorem majority_array {ι : Type} {m r k : Nat} (hradius : 2 * k < m)
    (x : ι → Labels m r) (b : ι → Bool)
    (hx : ∀ i, SparseDisagreement k (x i) (b i)) :
    (fun i => majority (x i)) = b :=
  funext (fun i => majority_of_sparseDisagreement hradius (hx i))

end Labels
end FTQCLean.AharonovBenOr

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Misroute

/-!
# The same transient reports without the initial string

Without the entry errors every visible window contains at
most one deep check with an arbitrary pattern of flips. The
minimum emits no data change. This argument includes windows
straddling stages, the quiet suffix and the final cut.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

variable {m b n : ℕ}

theorem block {i b d n : ℕ} (hi : i < tick b d n) :
    ∃ k < n, tick b d k ≤ i ∧ i < tick b d (k + 1) := by
  induction n with
  | zero => simp [tick] at hi
  | succ n ih =>
    by_cases h : i < tick b d n
    · obtain ⟨k,hk,e⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk,e⟩
    exact ⟨n, Nat.lt_succ_self _, le_of_not_gt h,hi⟩

noncomputable def plain (b n : ℕ) (f : Hit m) := pulse b (m + 1) n (target m b) f

theorem one_target (size : n + 2 * (b + 2) = m + 1) (f : Hit m)
    (i : Fin (rounds m + 2)) :
    ∃ u, Deep (square m).x.H b u ∧ hammingNorm u = 1 ∧
      ∀ j ∈ visible (rounds m) i.val b, plain b n f j = 0 ∨ plain b n f j = u := by
  have check (l : ℕ) (hl : l ≤ n) :
      Deep (square m).x.H b ((square m).x.H *ᵥ path m b l) ∧
        hammingNorm ((square m).x.H *ᵥ path m b l) = 1 := by
    refine ⟨far (m := m) (a := b + 2 + l) (by omega) (by omega),?_⟩
    change hammingNorm (HZ m m *ᵥ left m (b + 2 + l)) = 1
    rw [singleton (by omega) (by omega), hammingNorm_single _ one_ne_zero]
  by_cases h : i.val < tick b (m + 1) n
  · obtain ⟨k,hk,lo,hi⟩ := block h
    exact ⟨_,(check (k + 1) hk).1,(check (k + 1) hk).2,fun _ hj =>
      signal _ _ _ _ f (i := i) hk ⟨_,target_eq k (by omega)⟩ lo hi hj⟩
  refine ⟨_, (check n le_rfl).1, (check n le_rfl).2, fun j hj => Or.inl ?_⟩
  exact off b (m + 1) n (target m b) f j ((le_of_not_gt h).trans (mem_filter.mp hj).2.1)

theorem stationary (size : n + 2 * (b + 2) = m + 1) (f : Hit m) :
    (square m).x.buffered true b (plain b n f) = 0 := by
  let A := (square m).x
  let r := plain b n f
  have run (t : ℕ) (ht : t ≤ rounds m + 2) : site A r b 0 t = 0 := by
    induction t with
    | zero => simp [site, prior_zero]
    | succ t ih =>
      let i : Fin (rounds m + 2) := ⟨t,ht⟩
      have eq : site A r b 0 i.val = 0 := ih (by omega)
      have here : At A r b 0 0 i.val := congrArg (A.state true) eq
      obtain ⟨u,d,w,v⟩ := one_target size f i
      have e : jump A.H r b i = 0 := by
        apply still _ _ _ _ _ d w
        intro j hj
        rw [adjusted_eq _ _ _ _ _ here, Matrix.mulVec_zero, add_zero, add_zero]
        exact (v j hj).symm
      rw [show t + 1 = i.val + 1 from rfl, next_site, eq, e, zero_add]
  have h := run _ le_rfl
  rw [site, prior_last, zero_add] at h
  rw [Checks.buffered_eq]
  simp only [Checks.gauge, ↓reduceIte, add_zero]
  exact h

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.MovingWall

/-!
# An individual data-enable mask can have macroscopic weight

On the clean all-ones term the last NOT on the left control fails in
the middle lane of the odd wall edge. Early lanes accept, later lanes
reject. This tests the *deduction* from enabled support to a constant
effective mask. It makes no claim about a complete recovery procedure.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

open SplitX

variable {n m : ℕ}

def puncture (k : Fin n) (i : Site n) := decide (i ≠ k.castSucc)

theorem after_flips (j : Fin m) (k : Fin n) (s : Bank n m)
    (h : s.cat = fun _ => true) :
    (sample (flip j k .leftAfter) s (j, k)).cat = puncture k ∧
      (sample (flip j k .leftAfter) s (j, k)).tape (j, k) = true := by
  suffices (fun i => decide (i ≠ k.castSucc)) = puncture k by
    simpa [sample, h, gates, flip, packet, zero, NativeX.eval, translate, positive, invertLeft,
      invertRight, toffoliTarget] using this
  funext i
  by_cases hi : i = k.castSucc <;> simp [hi, puncture]

theorem puncture_edge (k e : Fin n) (hk : k.val % 2 ≠ 0) (he : e.val % 2 ≠ 0) :
    compareTarget (puncture k e.castSucc) (puncture k e.succ) false = true ↔ e ≠ k := by
  have hn : e.succ ≠ k.castSucc := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at hh
    omega
  simp [compareTarget_eq, puncture, hn]

theorem split_flags (j : Fin m) (k : Fin n) (hk : k.val % 2 ≠ 0) :
    let d := flip j k .leftAfter
    let x : Site n → Bool := fun _ => true
    (scan d x).cat = puncture k ∧ ∀ i, flag d x i = true ↔ i ≤ j := by
  obtain ⟨s⟩ := split_exists j k hk
  let d := flip j k .leftAfter
  let x : Site n → Bool := fun _ => true
  have ho := s.observe x (puncture k) d (flip_elsewhere _ _ _) (after_flips _ _)
  refine ⟨ho.1, fun i => ?_⟩
  rw [flip_check _ _ _ (by decide) (by decide)]
  constructor
  · intro ht
    by_contra! hji
    have hp : (i, k) ∈ s.post := by
      have hm := mem_order (i, k)
      rw [s.eqn, List.mem_append, List.mem_cons] at hm
      rcases hm with he | he | he
      · exact False.elim (lt_asymm hji (s.before _ he))
      · exact False.elim (hji.ne (congrArg Prod.fst he).symm)
      · exact he
    have hm := ht k
    rw [ho.2, ite_eq_left hp] at hm
    exact (puncture_edge _ _ hk hk).mp hm rfl
  · intro hij e
    rw [ho.2]
    split
    · rename_i hp
      refine (puncture_edge k e hk (s.odd _ hp)).mpr ?_
      rintro rfl
      exact (not_lt.mpr hij) (s.after _ hp)
    · split <;> rfl

/-- Single physical occurrence after the second Toffoli. -/
def failedNOT (k : Fin n) : Gate n (n + 1) :=
  .inr (.inl (.inr ((k.castSucc, k), .leftAfter)))

def faulty (k : Fin n) : Device n (n + 1) :=
  packet {failedNOT k} (fun _ => ⟨true, false, false⟩)

theorem faulty_tests (k : Fin n) : tests (faulty k) = flip k.castSucc k .leftAfter := by
  funext a
  simp [tests, faulty, flip, packet, failedNOT]

theorem faulty_prep (k : Fin n) : prepare (faulty k) true = fun _ => true := by
  refine prepare_quiet _ (fun a => ?_)
  simp [faulty, packet, failedNOT]

theorem raw_diverges (k : Fin n) (hk : k.val % 2 ≠ 0) :
    cat (faulty k) true = puncture k ∧
      ∀ i, raw (faulty k) true i = true ↔ i ≤ k.castSucc := by
  unfold cat raw
  rw [faulty_tests, faulty_prep]
  exact split_flags k.castSucc k hk

/-- This unreconciled circuit uses the site's own check on each control.
Unlike a *constant* enable, it can leave an arbitrarily large partial mask. -/
def unreconciled (d : Device n (n + 1)) (b : Bool) (i : Site n) :=
  cat d b i && raw d b i

theorem private_flags_insufficient (k : Fin n) (hk : k.val % 2 ≠ 0) (hs : 2 * k.val + 1 ≤ n)
    (D : Finset (Site n)) (z : Bool) (h : ∀ i ∉ D, unreconciled (faulty k) true i = z) :
    k.val ≤ D.card := by
  obtain ⟨hx, hf⟩ := raw_diverges k hk
  refine distance_lower_bound k hs _ true ?_ ?_ D z h
  · intro i hi
    have hne : i ≠ k.castSucc := fun hh => hi.ne (congrArg Fin.val hh)
    have hle : i ≤ k.castSucc := hi.le
    simp [unreconciled, hx, puncture, hne, (hf i).mpr hle]
  · intro i hi
    have hne : raw (faulty k) true i ≠ true := mt (hf i).mp (not_le.mpr hi)
    simp [unreconciled, Bool.eq_false_iff.mpr hne]

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

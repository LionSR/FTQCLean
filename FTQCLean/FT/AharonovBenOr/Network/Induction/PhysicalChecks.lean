/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Realization
import FTQCLean.FT.AharonovBenOr.Network.Induction.Procedures

/-!
# Checking one-level procedures using only physical channels

The checks quantify over complete devices on the marked gates.
Linearity extends conclusions about their realized hidden histories
to arbitrary virtual operators created by level reduction.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports} {G : Alphabet Q} {m : ℕ} {c : Coding Q S}

namespace Stage

def passes (u : Stage G m S A B) (h : Fin m → Bool) (W : Space (words S Q) B A) :=
  ∀ d : Hardware G (Fin m), ∀ i, blocks ((u.run h d).op i) ∈ W

theorem passes_iff {u : Stage G m S A B} (hd : u.events.Nodup) (h : Fin m → Bool)
    (W : Space (words S Q) B A) : passes u h W ↔ grouping (u.path h) ≤ W := by
  constructor
  · intro hp
    rw [u.path_eq_span_histories h hd]
    rintro _ ⟨M, hm, rfl⟩
    refine Submodule.span_induction (p := fun m _ => blocks m ∈ W) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨d, i, rfl⟩
      exact hp d i
    · exact W.zero_mem
    · intro a b _ _ ha hb
      exact W.add_mem ha hb
    · intro a b _ hb
      exact W.smul_mem a hb
  exact fun hp d i => hp (blocks_mem (u.run_mem h d i))

def spread (c : Coding Q S) (u : Stage G m S A B)
    (h : Fin m → Bool) (U : Space Q B A) :=
  ∀ d : Hardware G (Fin m), ∀ i,
    blocks ((u.run h d).op i) * bank (fun _ : A => c.encode) ∈ c.cut.sent U

theorem spread_iff {u : Stage G m S A B} (hd : u.events.Nodup) (h : Fin m → Bool)
    (U : Space Q B A) :
    spread c u h U ↔ c.cut.onCode c.encode U (grouping (u.path h)) := by
  constructor
  · intro hp
    rw [u.path_eq_span_histories h hd]
    rintro _ ⟨M, hm, rfl⟩
    let L := bank (fun _ : A => c.encode)
    refine Submodule.span_induction (p := fun m _ => blocks m * L ∈ c.cut.sent U)
      ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨d, i, rfl⟩
      exact hp d i
    · change 0 * L ∈ c.cut.sent U
      simp
    · intro a b _ _ ha hb
      change (blocks a + blocks b) * L ∈ c.cut.sent U
      rw [Matrix.add_mul]
      exact (c.cut.sent U).add_mem ha hb
    · intro a b _ hb
      change (a • blocks b) * L ∈ c.cut.sent U
      rw [Matrix.smul_mul]
      exact (c.cut.sent U).smul_mem a hb
  exact fun hp d i => hp _ (blocks_mem (u.run_mem h d i))

theorem check_one {u : Stage G m S one one} (hd : u.events.Nodup) {h : Fin m → Bool}
    {P : Mat (words S Q) (words S Q) → Prop}
    (hp : ∀ d : Hardware G (Fin m), ∀ i, P (stripOne (blocks ((u.run h d).op i)))) :
    grouping (u.path h) ≤ onBlocks P one :=
  (passes_iff hd h _).mp fun d i =>
    Submodule.subset_span ⟨_, fun _ => hp d i, strip_one _⟩

end Stage

theorem Repair.of_channels {u : Stage G m S one one} (hd : u.events.Nodup)
    (quiet : ∀ d : Hardware G (Fin m), ∀ i,
      Reset c.cut c.encode (stripOne (blocks ((u.run (fun _ => false) d).op i))))
    (noisy : ∀ h : Fin m → Bool, tally h ≤ 1 → ∀ d : Hardware G (Fin m), ∀ i,
      ContainsErrors c.cut (stripOne (blocks ((u.run h d).op i)))) : Repair c u :=
  ⟨Stage.check_one hd quiet, fun h hh => Stage.check_one hd (noisy h hh)⟩

theorem Procedure.of_fresh {u : Stage G m S A B} {U : Space Q B A}
    (hd : u.events.Nodup) (he : IsEmpty A)
    (hp : ∀ h : Fin m → Bool, tally h ≤ 1 → Stage.spread c u h U) :
    Procedure c U u :=
  .fresh u he fun h ht => (Stage.spread_iff hd h _).mp (hp h ht)

theorem Procedure.of_repaired {x y : Stage G m S A A} {u : Stage G m S A B}
    {U : Space Q B A} (hx : Repair c x) (hy : Repair c y)
    (hd : (y.events ++ u.events).Nodup) (hi : Stage.spread c u (fun _ => false) U)
    (hp : ∀ h : Fin m → Bool, tally h ≤ 1 → Stage.spread c (y.thenDo u) h U) :
    Procedure c U (x.thenDo (y.thenDo u)) :=
  .repaired x y u hx hy ((Stage.spread_iff (List.nodup_append.mp hd).2.1 _ _).mp hi)
    fun h ht => (Stage.spread_iff (u := y.thenDo u) hd h _).mp (hp h ht)

end

end FTQCLean.AharonovBenOr.LevelReduction

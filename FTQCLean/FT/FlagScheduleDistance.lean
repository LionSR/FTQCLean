/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagScheduleCheck
import FTQCLean.FT.FlagWeightFour
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Flag error correction up to half the distance from a bound on pairs of flagged errors

Flag distinguishability (`FlagDistinguishable V H t`) asks that two errors compatible with the
same flag events and with the same syndrome differ by a stabilizer. Both errors carry one
flagged error per event; for every event the two flagged errors come from the same gadget with
the same flag value. Suppose the flagged errors of one gadget pair well: two flagged errors of
`v` and `v'` faults with the same flags add up, up to a stabilizer, to an operator of weight at
most `v + v'`. Then the two errors differ, up to a stabilizer, by an operator of weight at most
`2 t`, so distance `2 t + 1` gives distinguishability, for every code
(`flagDistinguishable_of_pairBound`).

A flag schedule on `w` gates whose finite core holds for `w - 1` faults (`FlagSchedule.Core`)
pairs well: the two fault configurations add up to one with trivial flags, whose data error is
bounded by the core, or covers all `w` gates and has weight at most `w`
(`FlagCircuit.schedErrors_add`). Such a schedule is a `t`-flag gadget for every `t`, so the
block-restart protocol of `FTQCLean.FT.FlagShorEC` corrects `t` faults on every code of distance
at least `2 t + 1` whose generators are measured with it (`sched_flagShorEC_isFTEC`). The
schedule `threeFlagSix` with three flags on six gates satisfies the core for five faults.

## Main statements

* `PauliFrame.flagDistinguishable_of_pairBound`: distinguishability from the pair bound and
  distance `2 t + 1`.
* `PauliFrame.FlagSchedule.Core.of_pred`: the core for `w - 1` faults gives the core for any
  number of faults.
* `PauliFrame.FlagCircuit.schedErrors_add_of_bound`: the pair bound from any bound on the
  configurations with trivial flags.
* `PauliFrame.FlagCircuit.schedErrors_add`: the pair bound for a schedule with the core for
  `w - 1` faults.
* `PauliFrame.threeFlagSix_core_five`: three flags on six gates satisfy the core for five faults.
* `PauliFrame.sched_flagShorEC_isFTEC`: flag fault-tolerant error correction for `t` faults on
  every code of distance at least `2 t + 1`.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246, whose condition on the code is here
replaced by distance `2 t + 1` for such schedules.
-/

open Finset

namespace PauliFrame

/-! ### Distinguishability from a bound on pairs -/

section Pairs

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {Λ : Type*}
  {H : ℕ → Λ → ℕ → Set (Symp ι F2)}

/-- Two errors compatible with the same flag events, with budgets `b` and `b'`, differ by a
stabilizer times an operator of weight at most `b + b'`, if flagged errors with the same flags
do. -/
theorem exists_weight_le_of_flagErr
    (hP : ∀ j c v v' h h', h ∈ H j c v → h' ∈ H j c v' →
      ∃ s ∈ V, Symp.weight (h + h' + s) ≤ v + v') :
    ∀ (L : List (ℕ × Λ)) (b b' : ℕ) (x y : Symp ι F2), x ∈ FlagErr H L b →
      y ∈ FlagErr H L b' → ∃ s ∈ V, Symp.weight (x + y + s) ≤ b + b'
  | [], b, b', x, y, hx, hy => by
    refine ⟨0, V.zero_mem, ?_⟩
    rw [add_zero]
    have hx' : Symp.weight x ≤ b := hx
    have hy' : Symp.weight y ≤ b' := hy
    exact (Symp.weight_add_le x y).trans (by omega)
  | p :: L, b, b', x, y, hx, hy => by
    obtain ⟨v, h, x', -, hvb, hh, hx', rfl⟩ := hx
    obtain ⟨v', h', y', -, hvb', hh', hy', rfl⟩ := hy
    obtain ⟨s, hs, hw⟩ := hP _ _ _ _ _ _ hh hh'
    obtain ⟨s', hs', hw'⟩ := exists_weight_le_of_flagErr hP L (b - v) (b' - v') x' y' hx' hy'
    refine ⟨s + s', V.add_mem hs hs', ?_⟩
    rw [show h + x' + (h' + y') + (s + s') = h + h' + s + (x' + y' + s') by abel]
    exact (Symp.weight_add_le _ _).trans (by omega)

/-- **Flag distinguishability from a bound on pairs of flagged errors.** If two flagged errors
of `v` and `v'` faults with the same flags add up, up to a stabilizer, to an operator of weight
at most `v + v'`, then distance `2 t + 1` gives flag distinguishability for `t` faults. -/
theorem flagDistinguishable_of_pairBound (hV : V ≤ Symp.dual V) {t : ℕ}
    (hd : DistGE V (2 * t + 1))
    (hP : ∀ j c v v' h h', h ∈ H j c v → h' ∈ H j c v' →
      ∃ s ∈ V, Symp.weight (h + h' + s) ≤ v + v') :
    FlagDistinguishable V H t := by
  intro L x y hx hy hxy
  obtain ⟨s, hs, hw⟩ := exists_weight_le_of_flagErr hP L t t x y hx hy
  have h := V.sub_mem (hd (x + y + s) (Submodule.add_mem _ hxy (hV hs)) (by omega)) hs
  rwa [add_sub_cancel_right] at h

end Pairs

/-! ### Schedules -/

namespace FlagSchedule

variable {w nf nc : ℕ} (σ : FlagSchedule w nf nc)

theorem hookPatOf_add (kx kx' : Fin w → F2) (cA cA' : Fin nc → F2) :
    σ.hookPatOf (kx + kx') (cA + cA') = σ.hookPatOf kx cA + σ.hookPatOf kx' cA' := by
  simp only [hookPatOf, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

theorem flagOf_add (kx kx' : Fin w → F2) (cA cA' cF cF' : Fin nc → F2)
    (pF pF' fF fF' : Fin nf → F2) :
    σ.flagOf (kx + kx') (cA + cA') (cF + cF') (pF + pF') (fF + fF') =
      σ.flagOf kx cA cF pF fF + σ.flagOf kx' cA' cF' pF' fF' := by
  have hi : ∀ (p : Prop) [Decidable p] (a b : F2),
      (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
    intro p _ a b
    split_ifs <;> simp
  funext j
  simp only [flagOf, Pi.add_apply, hi, Finset.sum_add_distrib]
  abel

theorem nzc_add_le (cA cF cA' cF' : Fin nc → F2) :
    nzc (cA + cA') (cF + cF') ≤ nzc cA cF + nzc cA' cF' := by
  unfold nzc
  refine (Finset.card_le_card fun c hc => ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hc ⊢
  by_cases h1 : cA c ≠ 0 ∨ cF c ≠ 0
  · exact Or.inl h1
  · right
    simp only [not_or, not_not] at h1
    rwa [h1.1, h1.2, zero_add, zero_add] at hc

/-- **The core for `w - 1` faults gives the core for any number of faults**: with `w` or more
faults the bound holds because the hook pattern lies on the `w` gates. -/
theorem Core.of_pred {σ : FlagSchedule w nf nc} (hσ : σ.Core (w - 1)) (t : ℕ) : σ.Core t := by
  intro S hS T hT R hR P Q hPQ A hA B hB hAB hfl
  by_cases h : S.card + R.card + P.card + Q.card ≤ w - 1
  · exact hσ S (by omega) T hT R (by omega) P Q h A hA B hB hAB hfl
  · refine ⟨0, ?_⟩
    have h1 : ((univ.filter fun k => σ.hookPatOf (ind T) (ind A) k + 0 ≠ 0) \ S).card ≤
        (univ \ S).card := Finset.card_le_card (Finset.sdiff_subset_sdiff (subset_univ _) le_rfl)
    rw [Finset.card_sdiff_of_subset (subset_univ S), Finset.card_univ, Fintype.card_fin] at h1
    omega

end FlagSchedule

namespace FlagCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w nf nc : ℕ} (C : FlagCircuit ι w)
  (σ : FlagSchedule w nf nc)

/-- **Two flagged errors with the same flags** add up, up to the measured Pauli, to an operator of
weight at most `B` of the number of faults, if every configuration of `n ≤ N` faulty locations
with trivial flags has, up to the measured Pauli, its hook pattern and its faulty gates on at most
`B n` gates. -/
theorem schedErrors_add_of_bound {N : ℕ} {B : ℕ → ℕ} (hB : Monotone B)
    (hcore : ∀ (S : Finset (Fin w)) (kx : Fin w → F2), (∀ k, kx k ≠ 0 → k ∈ S) →
      ∀ (cA cF : Fin nc → F2) (pF fF : Fin nf → F2),
      S.card + FlagSchedule.nzc cA cF + hammingNorm pF + hammingNorm fF ≤ N →
      σ.flagOf kx cA cF pF fF = 0 →
      ∃ a : F2, ((univ.filter fun k => σ.hookPatOf kx cA k + a ≠ 0) ∪ S).card ≤
        B (S.card + FlagSchedule.nzc cA cF + hammingNorm pF + hammingNorm fF))
    {c : Fin nf → F2} {v v' : ℕ} {h h' : Symp ι F2}
    (hh : h ∈ C.schedErrors σ c v) (hh' : h' ∈ C.schedErrors σ c v') (hv : v + v' ≤ N) :
    ∃ a : F2, Symp.weight (h + h' + a • C.pauli) ≤ B (v + v') := by
  obtain ⟨φ, rfl, hfl, rfl⟩ := hh
  obtain ⟨φ', rfl, hfl', rfl⟩ := hh'
  set S₁ := Symp.support φ.gateA ∪ Symp.support φ.gateData with hS₁
  set S₂ := Symp.support φ'.gateA ∪ Symp.support φ'.gateData with hS₂
  set kx := Symp.x φ.gateA + Symp.x φ'.gateA with hkx
  set cA := Symp.x φ.cnotA + Symp.x φ'.cnotA with hcA
  set cF := Symp.x φ.cnotF + Symp.x φ'.cnotF with hcF
  have hkS : ∀ k, kx k ≠ 0 → k ∈ S₁ ∪ S₂ := by
    intro k hk
    by_cases h1 : Symp.x φ.gateA k = 0
    · have h2 : Symp.x φ'.gateA k ≠ 0 := by simpa [hkx, h1] using hk
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Symp.mem_support.2 (Or.inl h2)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Symp.mem_support.2 (Or.inl h1)))
  have hS := Finset.card_union_le S₁ S₂
  have hn : FlagSchedule.nzc cA cF ≤ FlagSchedule.nzc (Symp.x φ.cnotA) (Symp.x φ.cnotF) +
      FlagSchedule.nzc (Symp.x φ'.cnotA) (Symp.x φ'.cnotF) :=
    FlagSchedule.nzc_add_le _ _ _ _
  have hn₁ := SchedFaults.nzc_le φ
  have hn₂ := SchedFaults.nzc_le φ'
  have hp := hammingNorm_add_le φ.prepF φ'.prepF
  have hf := hammingNorm_add_le φ.flipF φ'.flipF
  have hc₁ : φ.count = hammingNorm ![φ.prepA, φ.flipA] + hammingNorm φ.prepF +
      hammingNorm φ.flipF + S₁.card + (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := rfl
  have hc₂ : φ'.count = hammingNorm ![φ'.prepA, φ'.flipA] + hammingNorm φ'.prepF +
      hammingNorm φ'.flipF + S₂.card + (Symp.support φ'.cnotA ∪ Symp.support φ'.cnotF).card :=
    rfl
  have hflag : σ.flagOf kx cA cF (φ.prepF + φ'.prepF) (φ.flipF + φ'.flipF) = 0 := by
    rw [FlagSchedule.flagOf_add]
    change schedFlag σ φ + schedFlag σ φ' = 0
    rw [hfl, hfl']
    funext i
    exact CharTwo.add_self_eq_zero (c i)
  obtain ⟨a, ha⟩ := hcore (S₁ ∪ S₂) kx hkS cA cF (φ.prepF + φ'.prepF) (φ.flipF + φ'.flipF)
    (by omega) hflag
  refine ⟨a, ?_⟩
  have heq : push C.pos (mask (schedHook σ φ) C.ctrl + φ.gateData) +
      push C.pos (mask (schedHook σ φ') C.ctrl + φ'.gateData) + a • C.pauli =
      push C.pos (mask (σ.hookPatOf kx cA + fun _ => a) C.ctrl +
        (φ.gateData + φ'.gateData)) := by
    rw [mask_add_left, mask_const, FlagSchedule.hookPatOf_add, mask_add_left, pauli]
    simp only [schedHook, map_add, map_smul]
    abel
  rw [heq]
  refine (weight_push_le _ _).trans ?_
  have hsub := support_mask_add_subset (σ.hookPatOf kx cA + fun _ => a) C.ctrl
    (φ.gateData + φ'.gateData)
  have hgD : Symp.support (φ.gateData + φ'.gateData) ⊆ S₁ ∪ S₂ :=
    (Symp.support_add_subset _ _).trans
      (Finset.union_subset_union Finset.subset_union_right Finset.subset_union_right)
  have hsub' : Symp.support (mask (σ.hookPatOf kx cA + fun _ => a) C.ctrl +
      (φ.gateData + φ'.gateData)) ⊆
      (univ.filter fun k => σ.hookPatOf kx cA k + a ≠ 0) ∪ (S₁ ∪ S₂) :=
    hsub.trans (Finset.union_subset_union (fun k hk => by simpa using hk) hgD)
  exact (Finset.card_le_card hsub').trans (ha.trans (hB (by omega)))

/-- **Two flagged errors with the same flags** of a schedule with the core for `w - 1` faults add
up, up to the measured Pauli, to an operator of weight at most the number of faults. -/
theorem schedErrors_add (hσ : σ.Core (w - 1)) {c : Fin nf → F2} {v v' : ℕ} {h h' : Symp ι F2}
    (hh : h ∈ C.schedErrors σ c v) (hh' : h' ∈ C.schedErrors σ c v') :
    ∃ a : F2, Symp.weight (h + h' + a • C.pauli) ≤ v + v' := by
  refine C.schedErrors_add_of_bound σ (B := id) monotone_id
    (fun S kx hkx cA cF pF fF hn hfl => ?_) hh hh' le_rfl
  obtain ⟨a, ha⟩ := FlagSchedule.Core.apply σ (FlagSchedule.Core.of_pred hσ (v + v')) S (by omega)
    kx hkx cA cF (by omega) pF fF hn hfl
  refine ⟨a, ?_⟩
  rw [← Finset.sdiff_union_self_eq_union]
  refine (Finset.card_union_le _ _).trans ?_
  change _ ≤ S.card + FlagSchedule.nzc cA cF + hammingNorm pF + hammingNorm fF
  omega

end FlagCircuit

/-! ### Fault tolerance -/

section FTEC

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule F2 (Symp ι F2)} {w nf nc : ℕ}

/-- **Flag fault-tolerant error correction for `t` faults on every code of distance at least
`2 t + 1`**, when every generator is measured with a flag schedule satisfying the core for
`w - 1` faults: blocks of `(t + 1)²` rounds and at most `t + 1` blocks satisfy ECRP and ECCP for
`t` faults. -/
theorem sched_flagShorEC_isFTEC (hV : V ≤ Symp.dual V) {m t : ℕ} (C : ℕ → FlagCircuit ι w)
    (σ : FlagSchedule w nf nc) (hσ : σ.Core (w - 1)) (hM : ∀ j, (C j).pauli ∈ V)
    (hspan : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = V)
    (hd : DistGE V (2 * t + 1)) :
    (flagShorEC (fun j => (C j).schedGadget σ) m (fun j => (C j).pauli)
      (fun j => (C j).schedErrors σ) t ((t + 1) * (t + 1)) (t + 1)).IsFTEC V t :=
  flagShorEC_isFTEC hV hspan (fun j _ => (C j).schedGadget_isTFlag σ (hσ.of_pred t))
    (flagDistinguishable_of_pairBound hV hd fun j _ _ _ _ _ hh hh' =>
      let ⟨a, ha⟩ := (C j).schedErrors_add σ hσ hh hh'
      ⟨a • (C j).pauli, V.smul_mem a (hM j), ha⟩) le_rfl le_rfl

end FTEC

/-! ### Three flags on six gates -/

set_option maxHeartbeats 0 in
-- The kernel runs the check on all fault configurations of at most five locations.
theorem threeFlagSix_coreN_five : threeFlagSix.coreN 5 = true := by
  decide +kernel

/-- **Three flags on six gates satisfy the core for five faults**, so the schedule is a `t`-flag
gadget for every `t` whose flagged errors pair well. -/
theorem threeFlagSix_core_five : threeFlagSix.Core 5 :=
  FlagSchedule.core_of_coreN threeFlagSix_coreN_five

end PauliFrame

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Schedules.ScheduleCheck
import FTQCLean.FT.Flag.Schedules.WeightFour
import FTQCLean.FT.Flag.Codes.CSS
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
block-restart protocol of `FTQCLean.FT.Flag.Correction.ShorEC` corrects `t` faults on every code of
distance at least `2 t + 1` whose generators are measured with it (`sched_flagShorEC_isFTEC`). The
schedule `threeFlagSix` with three flags on six gates satisfies the core for five faults.

## Main statements

* `PauliFrame.flagDistinguishable_of_pairBound`: distinguishability from the pair bound and
  distance `2 t + 1`.
* `PauliFrame.FlagSchedule.Core.of_pred`: the core for `w - 1` faults gives the core for any
  number of faults.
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

/-- Let `N` be subadditive and at most the weight, for example the weight itself or the number of
qubits with an `X` component. Two errors compatible with the same flag events, with budgets `b` and
`b'`, differ by a stabilizer times an operator with `N ≤ b + b'`, if flagged errors with the same
flags do. -/
theorem exists_le_of_flagErr {N : Symp ι F2 → ℕ} (hN : ∀ u v, N (u + v) ≤ N u + N v)
    (hNw : ∀ u, N u ≤ Symp.weight u)
    (hP : ∀ j c v v' h h', h ∈ H j c v → h' ∈ H j c v' → ∃ s ∈ V, N (h + h' + s) ≤ v + v')
    (L : List (ℕ × Λ)) (b b' : ℕ) (x y : Symp ι F2) (hx : x ∈ FlagErr H L b)
    (hy : y ∈ FlagErr H L b') : ∃ s ∈ V, N (x + y + s) ≤ b + b' :=
  flagErr_add_induction (B := b + b') (P := fun b u => ∃ s ∈ V, N (u + s) ≤ b)
    (fun b u _ hu => ⟨0, V.zero_mem, by rw [add_zero]; exact (hNw u).trans hu⟩)
    (fun j c v v' h h' _ => hP j c v v' h h')
    (fun a b u v _ ⟨s, hs, h⟩ ⟨s', hs', h'⟩ => ⟨s + s', V.add_mem hs hs', by
      rw [add_add_add_comm]
      exact (hN _ _).trans (Nat.add_le_add h h')⟩) L b b' x y le_rfl hx hy

/-- **Flag distinguishability from a bound on pairs of flagged errors.** If two flagged errors
of `v` and `v'` faults with the same flags add up, up to a stabilizer, to an operator of weight
at most `v + v'`, then distance `2 t + 1` gives flag distinguishability for `t` faults. -/
theorem flagDistinguishable_of_pairBound (hV : V ≤ Symp.dual V) {t : ℕ}
    (hd : DistGE V (2 * t + 1))
    (hP : ∀ j c v v' h h', h ∈ H j c v → h' ∈ H j c v' →
      ∃ s ∈ V, Symp.weight (h + h' + s) ≤ v + v') :
    FlagDistinguishable V H t := by
  intro L x y hx hy hxy
  obtain ⟨s, hs, hw⟩ := exists_le_of_flagErr Symp.weight_add_le (fun _ => le_rfl) hP
    L t t x y hx hy
  have h := V.sub_mem (hd (x + y + s) (Submodule.add_mem _ hxy (hV hs)) (by omega)) hs
  rwa [add_sub_cancel_right] at h

/-- **Flag distinguishability for CSS codes from bounds on the two parts.** On a CSS code the pairs
of flagged errors are bounded separately in the `X` part and in the `Z` part, each up to its own
stabilizer. -/
theorem flagDistinguishable_of_partBound (C : CSSCode ι) {t : ℕ} (hx : C.XDistGE (2 * t + 1))
    (hz : C.ZDistGE (2 * t + 1))
    (hX : ∀ j c v v' h h', h ∈ H j c v → h' ∈ H j c v' →
      ∃ s ∈ C.toStabCode.hat, hammingNorm (Symp.x (h + h' + s)) ≤ v + v')
    (hZ : ∀ j c v v' h h', h ∈ H j c v → h' ∈ H j c v' →
      ∃ s ∈ C.toStabCode.hat, hammingNorm (Symp.z (h + h' + s)) ≤ v + v') :
    FlagDistinguishable C.toStabCode.hat H t := by
  intro L x y hL hL' hxy
  obtain ⟨s, hs, h1⟩ := exists_le_of_flagErr (N := fun u => hammingNorm (Symp.x u))
    (fun u v => by rw [map_add]; exact hammingNorm_add_le _ _) Symp.hammingNorm_x_le_weight hX
    L t t x y hL hL'
  obtain ⟨s', hs', h2⟩ := exists_le_of_flagErr (N := fun u => hammingNorm (Symp.z u))
    (fun u v => by rw [map_add]; exact hammingNorm_add_le _ _) Symp.hammingNorm_z_le_weight hZ
    L t t x y hL hL'
  rw [CSSCode.mem_dual_hat_toStabCode] at hxy
  rw [CSSCode.mem_hat_toStabCode] at hs hs' ⊢
  rw [map_add] at h1 h2
  refine ⟨?_, ?_⟩
  · have h := C.C_X.sub_mem (hx _ (add_mem hxy.1 (C.orth hs.1)) (by omega)) hs.1
    rwa [add_sub_cancel_right] at h
  · have h := C.C_Z.sub_mem (hz _ (add_mem hxy.2 (C.C_Z_le_C_X_dual hs'.2)) (by omega)) hs'.2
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

/-- **The core for `w - 1` faults gives the core for any number of faults**: with `w` or more
faults the bound holds because the hook pattern lies on the `w` gates. -/
theorem Core.of_pred {σ : FlagSchedule w nf nc} (hσ : σ.Core (w - 1)) (t : ℕ) : σ.Core t := by
  intro S hS T hT R hR P Q hPQ A hA B hB hAB hfl
  by_cases h : S.card + R.card + P.card + Q.card ≤ w - 1
  · exact hσ S (by omega) T hT R (by omega) P Q h A hA B hB hAB hfl
  · refine ⟨0, ?_⟩
    have h1 : ((univ.filter fun k => σ.hookPatOf (F2.indicator T) (F2.indicator A) k + 0 ≠ 0) \
        S).card ≤
        (univ \ S).card := Finset.card_le_card (Finset.sdiff_subset_sdiff (subset_univ _) le_rfl)
    rw [Finset.card_sdiff_of_subset (subset_univ S), Finset.card_univ, Fintype.card_fin] at h1
    omega

theorem Core.mono {σ : FlagSchedule w nf nc} {t s : ℕ} (hσ : σ.Core t) (h : s ≤ t) : σ.Core s :=
  fun S hS T hT R hR P Q hPQ =>
    hσ S (hS.trans h) T hT R (hR.trans h) P Q (hPQ.trans h)

end FlagSchedule

namespace SchedFaults

variable {w nf nc : ℕ}

/-- The sum of two fault configurations. -/
def add (φ φ' : SchedFaults w nf nc) : SchedFaults w nf nc where
  prepA := φ.prepA + φ'.prepA
  prepF := φ.prepF + φ'.prepF
  gateA := φ.gateA + φ'.gateA
  gateData := φ.gateData + φ'.gateData
  cnotA := φ.cnotA + φ'.cnotA
  cnotF := φ.cnotF + φ'.cnotF
  flipA := φ.flipA + φ'.flipA
  flipF := φ.flipF + φ'.flipF

theorem count_add_le (φ φ' : SchedFaults w nf nc) : (φ.add φ').count ≤ φ.count + φ'.count := by
  have h2 : ∀ {n : ℕ} (a b a' b' : Symp (Fin n) F2),
      #(Symp.support (a + a') ∪ Symp.support (b + b')) ≤
        #(Symp.support a ∪ Symp.support b) + #(Symp.support a' ∪ Symp.support b') :=
    fun a b a' b' => (card_le_card ((union_subset_union (Symp.support_add_subset _ _)
      (Symp.support_add_subset _ _)).trans_eq (union_union_union_comm _ _ _ _))).trans
        (card_union_le _ _)
  have h1 : hammingNorm ![φ.prepA + φ'.prepA, φ.flipA + φ'.flipA] ≤
      hammingNorm ![φ.prepA, φ.flipA] + hammingNorm ![φ'.prepA, φ'.flipA] := by
    rw [show ![φ.prepA + φ'.prepA, φ.flipA + φ'.flipA] =
      ![φ.prepA, φ.flipA] + ![φ'.prepA, φ'.flipA] by simp]
    exact hammingNorm_add_le _ _
  have h3 := hammingNorm_add_le φ.prepF φ'.prepF
  have h4 := hammingNorm_add_le φ.flipF φ'.flipF
  have h5 := h2 φ.gateA φ.gateData φ'.gateA φ'.gateData
  have h6 := h2 φ.cnotA φ.cnotF φ'.cnotA φ'.cnotF
  simp only [count, add]
  omega

end SchedFaults

namespace FlagCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w nf nc : ℕ} (C : FlagCircuit ι w)
  (σ : FlagSchedule w nf nc)

/-- **Two flagged errors with the same flags** add up to the data error of a fault configuration
with trivial flags. -/
theorem exists_faults_of_schedErrors_add {c : Fin nf → F2} {v v' : ℕ} {h h' : Symp ι F2}
    (hh : h ∈ C.schedErrors σ c v) (hh' : h' ∈ C.schedErrors σ c v') :
    ∃ φ : SchedFaults w nf nc, φ.count ≤ v + v' ∧ schedFlag σ φ = 0 ∧
      h + h' = push C.pos (mask (schedHook σ φ) C.ctrl + φ.gateData) := by
  obtain ⟨φ, rfl, hfl, rfl⟩ := hh
  obtain ⟨φ', rfl, hfl', rfl⟩ := hh'
  refine ⟨φ.add φ', φ.count_add_le φ', ?_, ?_⟩
  · simp only [schedFlag, SchedFaults.add, map_add, FlagSchedule.flagOf_add]
    change schedFlag σ φ + schedFlag σ φ' = 0
    rw [hfl, hfl']
    exact funext fun i => CharTwo.add_self_eq_zero (c i)
  · simp only [schedHook, SchedFaults.add, map_add, FlagSchedule.hookPatOf_add, mask_add_left]
    abel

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
  obtain ⟨φ, hφ, hfl, he⟩ := C.exists_faults_of_schedErrors_add σ hh hh'
  have hn := SchedFaults.nzc_le φ
  have hc : φ.count = hammingNorm ![φ.prepA, φ.flipA] + hammingNorm φ.prepF +
      hammingNorm φ.flipF + (Symp.support φ.gateA ∪ Symp.support φ.gateData).card +
      (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := rfl
  obtain ⟨a, ha⟩ := hcore (Symp.support φ.gateA ∪ Symp.support φ.gateData) (Symp.x φ.gateA)
    (fun k hk => mem_union_left _ (Symp.mem_support.2 (Or.inl hk))) (Symp.x φ.cnotA)
    (Symp.x φ.cnotF) φ.prepF φ.flipF (by omega) hfl
  refine ⟨a, ?_⟩
  have heq : h + h' + a • C.pauli =
      push C.pos (mask (schedHook σ φ + fun _ => a) C.ctrl + φ.gateData) := by
    rw [he, mask_add_left, mask_const, pauli, map_add, map_add, map_add, map_smul]
    abel
  rw [heq]
  refine (weight_push_le _ _).trans ((card_le_card ?_).trans (ha.trans (hB (by omega))))
  exact (support_mask_add_subset _ _ _).trans
    (union_subset_union (fun k hk => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2⟩)
      subset_union_right)

/-- With the core for `v + v'` faults, two flagged errors of `v` and `v'` faults with the same flags
add up, up to the measured Pauli, to an operator of weight at most `v + v'`. -/
theorem schedErrors_add {c : Fin nf → F2} {v v' : ℕ} (hσ : σ.Core (v + v')) {h h' : Symp ι F2}
    (hh : h ∈ C.schedErrors σ c v) (hh' : h' ∈ C.schedErrors σ c v') :
    ∃ a : F2, Symp.weight (h + h' + a • C.pauli) ≤ v + v' := by
  obtain ⟨φ, hφ, hfl, he⟩ := C.exists_faults_of_schedErrors_add σ hh hh'
  obtain ⟨a, g, hg, ho⟩ := (C.schedGadget_isTFlag σ hσ).unflagged 0 φ hφ hfl
  refine ⟨a, le_trans (le_of_eq ?_) (hg.trans hφ)⟩
  change 0 + push C.pos (mask (schedHook σ φ) C.ctrl + φ.gateData) = _ at ho
  rw [he]
  rw [zero_add, zero_add] at ho
  rw [ho]
  congr 1
  f2_abel

/-- The weights of a vector and of its complement add up to the length. -/
theorem hammingNorm_add_hammingNorm_add_one (q : Fin w → F2) :
    hammingNorm q + hammingNorm (q + fun _ => 1) = w := by
  conv_rhs => rw [← Fintype.card_fin w, ← card_univ,
    ← card_filter_add_card_filter_not fun k : Fin w => q k ≠ 0]
  simp only [hammingNorm, Pi.add_apply]
  congr 2
  ext k
  obtain h | h := F2.eq_zero_or_eq_one (q k) <;>
    simp [h, show (1 : F2) + 1 = 0 by decide]

/-- A vector or its complement has at most half the weight. -/
theorem exists_hammingNorm_add_const_le (q : Fin w → F2) :
    ∃ a : F2, 2 * hammingNorm (q + fun _ => a) ≤ w := by
  have h := hammingNorm_add_hammingNorm_add_one q
  rcases Nat.lt_or_ge w (2 * hammingNorm q) with h0 | h0
  · exact ⟨1, by omega⟩
  · exact ⟨0, by simpa [← Pi.zero_def] using h0⟩

theorem hammingNorm_x_push_le {κ : Type*} [Fintype κ] (pos : κ → ι) (u : Symp κ F2) :
    hammingNorm (Symp.x (push pos u)) ≤ hammingNorm (Symp.x u) := by
  rw [← Symp.weight_mk_zero_right, x_push_mk]
  simpa using weight_push_mk_le pos (Symp.x u) 0

theorem hammingNorm_z_push_le {κ : Type*} [Fintype κ] (pos : κ → ι) (u : Symp κ F2) :
    hammingNorm (Symp.z (push pos u)) ≤ hammingNorm (Symp.z u) := by
  rw [← Symp.weight_mk_zero_left, z_push_mk]
  simpa using weight_push_mk_le pos 0 (Symp.z u)

theorem x_mask_X (q : Fin w → F2) (d : Symp (Fin w) F2) :
    Symp.x (mask q (Symp.mk 1 0) + d) = q + Symp.x d := by
  funext i
  simp [mask]

theorem z_mask_X (q : Fin w → F2) (d : Symp (Fin w) F2) :
    Symp.z (mask q (Symp.mk 1 0) + d) = Symp.z d := by
  funext i
  simp [mask]

theorem x_mask_Z (q : Fin w → F2) (d : Symp (Fin w) F2) :
    Symp.x (mask q (Symp.mk 0 1) + d) = Symp.x d := by
  funext i
  simp [mask]

theorem z_mask_Z (q : Fin w → F2) (d : Symp (Fin w) F2) :
    Symp.z (mask q (Symp.mk 0 1) + d) = q + Symp.z d := by
  funext i
  simp [mask]

/-- The two parts of the data faults have weight at most the number of faults. -/
theorem hammingNorm_gateData_le (φ : SchedFaults w nf nc) :
    hammingNorm (Symp.x φ.gateData) ≤ φ.count ∧ hammingNorm (Symp.z φ.gateData) ≤ φ.count := by
  have hd : Symp.weight φ.gateData ≤ φ.count :=
    (card_le_card (subset_union_right (s₁ := Symp.support φ.gateA))).trans (by
      unfold SchedFaults.count
      omega)
  exact ⟨(Symp.hammingNorm_x_le_weight _).trans hd, (Symp.hammingNorm_z_le_weight _).trans hd⟩

/-- **The two parts of a pair of flagged errors** of an `X`-type or `Z`-type check of weight `w`,
with the core for `k` faults: each part has weight at most the number of faults, up to the measured
Pauli, if there are at most `k` faults or at least `(w - 1) / 2`. In the second case this holds
because one of the parts lies on the check, where it can be taken of weight at most `w / 2`, and the
other part comes from the data faults alone. -/
theorem schedErrors_add_part (hC : C.ctrl = Symp.mk 1 0 ∨ C.ctrl = Symp.mk 0 1) {k : ℕ}
    (hσ : σ.Core k) {c : Fin nf → F2} {v v' : ℕ} (hw : v + v' ≤ k ∨ w ≤ 2 * (v + v') + 1)
    {h h' : Symp ι F2}
    (hh : h ∈ C.schedErrors σ c v) (hh' : h' ∈ C.schedErrors σ c v') :
    (∃ a : F2, hammingNorm (Symp.x (h + h' + a • C.pauli)) ≤ v + v') ∧
      ∃ a : F2, hammingNorm (Symp.z (h + h' + a • C.pauli)) ≤ v + v' := by
  by_cases hk : v + v' ≤ k
  · obtain ⟨a, ha⟩ := C.schedErrors_add σ (hσ.mono hk) hh hh'
    exact ⟨⟨a, (Symp.hammingNorm_x_le_weight _).trans ha⟩,
      ⟨a, (Symp.hammingNorm_z_le_weight _).trans ha⟩⟩
  obtain ⟨φ, hφ, -, he⟩ := C.exists_faults_of_schedErrors_add σ hh hh'
  obtain ⟨hdx, hdz⟩ := hammingNorm_gateData_le φ
  have hp : ∀ a : F2, h + h' + a • C.pauli =
      push C.pos (mask (schedHook σ φ + fun _ => a) C.ctrl + φ.gateData) := fun a => by
    rw [he, mask_add_left, mask_const, pauli, map_add, map_add, map_add, map_smul]
    abel
  simp only [hp]
  rcases hC with hC | hC
  · obtain ⟨a, ha⟩ := exists_hammingNorm_add_const_le (schedHook σ φ + Symp.x φ.gateData)
    refine ⟨⟨a, (hammingNorm_x_push_le _ _).trans ?_⟩, ⟨0, (hammingNorm_z_push_le _ _).trans ?_⟩⟩
    · rw [hC, x_mask_X, add_right_comm]
      omega
    · rw [hC, z_mask_X]
      omega
  · obtain ⟨a, ha⟩ := exists_hammingNorm_add_const_le (schedHook σ φ + Symp.z φ.gateData)
    refine ⟨⟨0, (hammingNorm_x_push_le _ _).trans ?_⟩, ⟨a, (hammingNorm_z_push_le _ _).trans ?_⟩⟩
    · rw [hC, x_mask_Z]
      omega
    · rw [hC, z_mask_Z, add_right_comm]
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
      let ⟨a, ha⟩ := (C j).schedErrors_add σ (hσ.of_pred _) hh hh'
      ⟨a • (C j).pauli, V.smul_mem a (hM j), ha⟩) le_rfl le_rfl

end FTEC

end PauliFrame

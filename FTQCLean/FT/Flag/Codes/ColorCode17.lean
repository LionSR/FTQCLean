/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Codes.CSSSched
import FTQCLean.FT.Flag.Schedules.WeightFive
import FTQCLean.Stabilizer.CodeFamilies.BaconShorExtraction
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode

/-!
# Flag error correction of the `[[17, 1, 5]]` color code for two faults with three flags

The `4.8.8` triangular color code `ColorCode2D.tri17` has one octagon and seven squares; each face
carries an `X`-type and a `Z`-type check. The octagon is measured with three flags
(`PauliFrame.threeFlagEight`) and the squares with one flag. With the block-restart protocol of
`FTQCLean.FT.Flag.Correction.ShorEC` this gives fault-tolerant error correction for two faults
(`Tri17Flag.flagShorEC_isFTEC`).

The octagon has weight `8 > 2 t + 3`, so the general theorem for CSS codes
(`PauliFrame.css_flagShorEC_isFTEC`) does not apply, and some gate orders of the octagon fail. The
only pairs of flagged errors that are not bounded by the number of faults are those of one and of
two faults on the octagon: three faults with trivial flags can leave a pattern of weight four. For
the gate order `0, 1, …, 7` there are ten such patterns (`Tri17Flag.patterns`), closed under
complement, and none has the syndrome of an error on at most one qubit
(`Tri17Flag.syndrome_patterns`).

## Main statements

* `PauliFrame.Tri17Flag.flagDistinguishable`: flag distinguishability for two faults.
* `PauliFrame.Tri17Flag.flagShorEC_isFTEC`: flag fault-tolerant error correction for two faults.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

namespace Tri17Flag

open ColorCode2D CSSFlag FlagSchedule Matrix

/-! ### Three faults on the octagon -/

/-- The patterns of weight four on the octagon left by three faults with trivial flags, and their
complements, as bit masks. -/
def patterns : List ℕ := [228, 216, 204, 198, 156, 27, 39, 51, 57, 99]

/-- A pattern on the octagon as a vector on the qubits. -/
def oct (q : Fin 8 → F2) : Fin 17 → F2 := fun i => if h : i.val < 8 then q ⟨i, h⟩ else 0

theorem check_three : BitCheck.allR
    (sums 11 (threeFlagEight.gateVecs ++ threeFlagEight.offVecs) 3) (fun x => Nat.ble (2 ^ 8) x ||
      Nat.ble (BitCheck.popR x 8) 3 || Nat.ble 5 (BitCheck.popR x 8) || patterns.contains x) =
    true := by
  decide +kernel

/-- **Three faults with trivial flags on the octagon**: the hook pattern with the data faults, or
its complement, has weight at most three, or it is one of the `patterns`. -/
theorem three_faults (φ : SchedFaults 8 3 6) (hφ : φ.count ≤ 3)
    (hfl : FlagCircuit.schedFlag threeFlagEight φ = 0) (d : Fin 8 → F2)
    (hd : ∀ k, d k ≠ 0 → k ∈ Symp.support φ.gateData) :
    (∃ a : F2, hammingNorm (FlagCircuit.schedHook threeFlagEight φ + d + fun _ => a) ≤ 3) ∨
      ∃ m ∈ patterns, FlagCircuit.schedHook threeFlagEight φ + d = fun k : Fin 8 => F2.ofNatBit m k
        := by
  have hG : ∀ g ∈ threeFlagEight.gateVecs ++ threeFlagEight.offVecs, g < 2 ^ (8 + 3) :=
    fun g hg => (List.mem_append.1 hg).elim lt_of_mem_gateVecs lt_of_mem_offVecs
  obtain ⟨x, hx, hk, hj⟩ := exists_mem_sums (σ := threeFlagEight) hG
    (fun g => List.mem_append_right _) (Symp.support φ.gateA ∪ Symp.support φ.gateData)
    (fun k _ => by
      refine ⟨?_, ?_, ?_⟩ <;> refine List.mem_append_left _
        (List.mem_flatMap.2 ⟨k, List.mem_finRange k, ?_⟩) <;> simp)
    (Symp.x φ.gateA) d
    (fun k h => by_contra fun h0 => h (mem_union_left _ (Symp.mem_support.2 (Or.inl h0))))
    (fun k h => by_contra fun h0 => h (mem_union_right _ (hd k h0)))
    (Symp.support φ.cnotA ∪ Symp.support φ.cnotF) (Symp.x φ.cnotA) (Symp.x φ.cnotF)
    (fun k h => by_contra fun h0 => h (mem_union_left _ (Symp.mem_support.2 (Or.inl h0))))
    (fun k h => by_contra fun h0 => h (mem_union_right _ (Symp.mem_support.2 (Or.inl h0))))
    (univ.filter fun j => φ.prepF j ≠ 0) (univ.filter fun j => φ.flipF j ≠ 0) φ.prepF φ.flipF
    (by simp) (by simp)
  have hx3 := sums_mono (s := 3) (by
    unfold SchedFaults.count hammingNorm at hφ
    omega) hx
  have hxlt : x < 2 ^ 8 := lt_of_flags_eq_zero (nf := 3) (lt_of_mem_sums hx) fun j =>
    (hj j).trans (congrFun hfl j)
  have hq : FlagCircuit.schedHook threeFlagEight φ + d = fun k : Fin 8 => F2.ofNatBit x k :=
    funext fun k => (hk k).symm
  have hpop : BitCheck.popR x 8 = hammingNorm (fun k : Fin 8 => F2.ofNatBit x k) := by
    rw [popR_eq]
    congr 1
    ext k
    simp [F2.ofNatBit]
  have hcompl : hammingNorm (fun k : Fin 8 => F2.ofNatBit x k) +
      hammingNorm ((fun k : Fin 8 => F2.ofNatBit x k) + fun _ => 1) = 8 := by
    simpa using FlagCircuit.hammingNorm_add_hammingNorm_add_one fun k : Fin 8 => F2.ofNatBit x k
  have h := BitCheck.of_allR check_three x hx3
  simp only [Bool.or_eq_true, Nat.ble_eq, List.contains_iff_mem, hpop] at h
  rw [hq]
  rcases h with ((h | h) | h) | h
  · omega
  · exact Or.inl ⟨0, by simpa [← Pi.zero_def] using h⟩
  · exact Or.inl ⟨1, by omega⟩
  · exact Or.inr ⟨x, h, rfl⟩

/-- **No pattern has the syndrome of an error on at most one qubit.** -/
theorem syndrome_patterns : ∀ m ∈ patterns,
    tri17.checkMatrix *ᵥ oct (fun k => F2.ofNatBit m k) ≠ 0 ∧
      ∀ i, tri17.checkMatrix *ᵥ (oct (fun k => F2.ofNatBit m k) + Pi.single i 1) ≠ 0 := by
  decide +kernel

/-! ### Pairs of flagged errors -/

theorem oct_mem (a : F2) : oct (fun _ => a) ∈ tri17.toCSSCode.C_X := by
  have h : oct (fun _ => a) = a • tri17.checkMatrix.row 0 := by
    revert a
    decide +kernel
  rw [h]
  exact Submodule.smul_mem _ a (LinearCode.row_mem_ofGenerator _ _)

theorem oct_add (q r : Fin 8 → F2) : oct (q + r) = oct q + oct r := by
  funext i
  unfold oct
  by_cases h : i.val < 8 <;> simp [h]

theorem hammingNorm_oct_le (q : Fin 8 → F2) : hammingNorm (oct q) ≤ hammingNorm q :=
  hammingNorm_le_card_of_injOn (fun i : Fin 17 => Fin.ofNat 8 i)
    (fun i hi => by
      have h : i.val < 8 := by_contra fun h => hi (dite_eq_right h)
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simpa [oct, h, Fin.ofNat, Nat.mod_eq_of_lt h] using hi)
    fun i j hi hj h => by
      have hi' : i.val < 8 := by_contra fun h => hi (dite_eq_right h)
      have hj' : j.val < 8 := by_contra fun h => hj (dite_eq_right h)
      have := congrArg Fin.val h
      simp only [Fin.ofNat] at this
      omega

theorem parts_push {pos : Fin 8 → Fin 17} (hpos : ∀ k, (pos k).val = k.val) (u : Symp (Fin 8) F2) :
    Symp.x (push pos u) = oct (Symp.x u) ∧ Symp.z (push pos u) = oct (Symp.z u) := by
  have hinj : Function.Injective pos := fun a b h => Fin.ext (by rw [← hpos a, ← hpos b, h])
  constructor <;> funext i <;> unfold oct <;> split_ifs with h
  · rw [← x_push_of_injective hinj u ⟨i, h⟩, show pos ⟨i, h⟩ = i from Fin.ext (hpos _)]
  · rw [x_push, sum_eq_zero fun k hk => absurd (hpos k) (by rw [(mem_filter.1 hk).2]; omega)]
  · rw [← z_push_of_injective hinj u ⟨i, h⟩, show pos ⟨i, h⟩ = i from Fin.ext (hpos _)]
  · rw [z_push, sum_eq_zero fun k hk => absurd (hpos k) (by rw [(mem_filter.1 hk).2]; omega)]

/-- The bound for `b` faults on one part `u` of an error, up to the checks: weight at most `b`, or
one of the `patterns` for three faults and weight at most `b - 3` for the others. -/
def Bound (b : ℕ) (u : Fin 17 → F2) : Prop :=
  ∃ s ∈ tri17.toCSSCode.C_X, hammingNorm (u + s) ≤ b ∨
    ∃ m ∈ patterns, ∃ r, 3 + hammingNorm r ≤ b ∧ u + s = oct (fun k => F2.ofNatBit m k) + r

theorem Bound.of_le {b : ℕ} {u : Fin 17 → F2} (h : hammingNorm u ≤ b) : Bound b u :=
  ⟨0, zero_mem _, Or.inl (by rwa [add_zero])⟩

theorem Bound.add {a b : ℕ} {u v : Fin 17 → F2} (hab : a + b ≤ 4) (hu : Bound a u)
    (hv : Bound b v) : Bound (a + b) (u + v) := by
  obtain ⟨s, hs, h⟩ := hu
  obtain ⟨s', hs', h'⟩ := hv
  refine ⟨s + s', add_mem hs hs', ?_⟩
  rw [add_add_add_comm]
  rcases h with h | ⟨m, hm, r, hr, h⟩ <;> rcases h' with h' | ⟨m', hm', r', hr', h'⟩
  · exact Or.inl ((hammingNorm_add_le _ _).trans (by omega))
  · have := hammingNorm_add_le (u + s) r'
    exact Or.inr ⟨m', hm', u + s + r', by omega, by rw [h']; abel⟩
  · have := hammingNorm_add_le r (v + s')
    exact Or.inr ⟨m, hm, r + (v + s'), by omega, by rw [h, add_assoc]⟩
  · omega

/-- **A bounded part of an undetected error is a stabilizer.** -/
theorem Bound.mem {u : Fin 17 → F2} (h : Bound 4 u) (hu : u ∈ tri17.toCSSCode.C_X.dual) :
    u ∈ tri17.toCSSCode.C_X := by
  obtain ⟨s, hs, h⟩ := h
  have hus : u + s ∈ tri17.toCSSCode.C_X.dual := add_mem hu (tri17.toCSSCode.C_Z_le_C_X_dual hs)
  rcases h with h | ⟨m, hm, r, hr, h⟩
  · have hd : tri17.toCSSCode.XDistGE 5 := CSSCode.le_xDistance_iff.1 tri17_xDistance.ge
    have := sub_mem (hd _ hus (by omega)) hs
    rwa [add_sub_cancel_right] at this
  · exfalso
    rw [h, ColorComplex2D.toCSSCode_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hus
    obtain ⟨h0, h1⟩ := syndrome_patterns m hm
    obtain ⟨i, hi⟩ :=
      BaconShorExtraction.hammingNorm_le_one_iff_exists_single.1 (by omega : hammingNorm r ≤ 1)
    rw [hi] at hus
    obtain h2 | h2 := F2.eq_zero_or_eq_one (r i) <;> rw [h2] at hus
    · exact h0 (by simpa using hus)
    · exact h1 i hus

/-- Three faults on the octagon give a bounded part. -/
theorem bound_oct (φ : SchedFaults 8 3 6) (hφ : φ.count ≤ 3)
    (hfl : FlagCircuit.schedFlag threeFlagEight φ = 0) (d : Fin 8 → F2)
    (hd : ∀ k, d k ≠ 0 → k ∈ Symp.support φ.gateData) :
    Bound 3 (oct (FlagCircuit.schedHook threeFlagEight φ + d)) := by
  rcases three_faults φ hφ hfl d hd with ⟨a, h⟩ | ⟨m, hm, h⟩
  · exact ⟨_, oct_mem a, Or.inl (by rw [← oct_add]; exact (hammingNorm_oct_le _).trans h)⟩
  · exact ⟨0, zero_mem _, Or.inr ⟨m, hm, 0, by simp, by rw [h]⟩⟩

/-- The schedules: three flags on the octagon and one flag on the squares. -/
abbrev family : SchedFamily := Function.update sched 8 ⟨3, 6, threeFlagEight⟩

/-- **Pairs of flagged errors.** For an `X`- or `Z`-type check of weight at most seven, or for the
octagon with the gate order `0, 1, …, 7`, both parts of a pair of flagged errors with the same flags
and at most four faults are bounded. -/
theorem bound_pair {w : ℕ} (C : FlagCircuit (Fin 17) w)
    (hC : C.ctrl = Symp.mk 1 0 ∨ C.ctrl = Symp.mk 0 1) (hM : C.pauli ∈ tri17.toStabCode.hat)
    (hw : w ≤ 7 ∨ w = 8) (hpos : w = 8 → ∀ k, (C.pos k).val = k.val) {c : Fin (family w).1 → F2}
    {v v' : ℕ} {h h' : Symp (Fin 17) F2} (hv : v + v' ≤ 4)
    (hh : h ∈ C.schedErrors (family w).2.2 c v) (hh' : h' ∈ C.schedErrors (family w).2.2 c v') :
    Bound (v + v') (Symp.x (h + h')) ∧ Bound (v + v') (Symp.z (h + h')) := by
  obtain ⟨hMx, hMz⟩ := CSSCode.mem_hat_toStabCode.1 hM
  have fin : ∀ k, (family w).2.2.Core k → v + v' ≤ k ∨ w ≤ 2 * (v + v') + 1 →
      Bound (v + v') (Symp.x (h + h')) ∧ Bound (v + v') (Symp.z (h + h')) := fun k hk hkw => by
    obtain ⟨⟨a, ha⟩, b, hb⟩ := C.schedErrors_add_part _ hC hk hkw hh hh'
    exact ⟨⟨_, Submodule.smul_mem _ a hMx, Or.inl (by simpa using ha)⟩,
      ⟨_, Submodule.smul_mem _ b hMz, Or.inl (by simpa using hb)⟩⟩
  by_cases h8 : w = 8
  · subst h8
    by_cases h3 : v + v' = 3
    · obtain ⟨φ, hφ, hfl, he⟩ := C.exists_faults_of_schedErrors_add _ hh hh'
      rw [h3] at hφ ⊢
      obtain ⟨hdx, hdz⟩ := FlagCircuit.hammingNorm_gateData_le φ
      rw [he, (parts_push (hpos rfl) _).1, (parts_push (hpos rfl) _).2]
      rcases hC with hC | hC <;> rw [hC]
      · rw [FlagCircuit.x_mask_X, FlagCircuit.z_mask_X]
        exact ⟨bound_oct φ hφ hfl _ fun k hk => Symp.mem_support.2 (Or.inl hk),
          .of_le ((hammingNorm_oct_le _).trans (hdz.trans hφ))⟩
      · rw [FlagCircuit.x_mask_Z, FlagCircuit.z_mask_Z]
        exact ⟨.of_le ((hammingNorm_oct_le _).trans (hdx.trans hφ)),
          bound_oct φ hφ hfl _ fun k hk => Symp.mem_support.2 (Or.inr hk)⟩
    · exact fin 2 threeFlagEight_core (by omega)
  · refine fin 4 ?_ (Or.inl hv)
    rw [family, Function.update_of_ne h8]
    exact (sched_core (hw.resolve_right h8)).of_pred _

/-! ### Flag error correction -/

theorem w_le (j : ℕ) : w tri17.checkMatrix tri17.checkMatrix j ≤ 7 ∨
    w tri17.checkMatrix tri17.checkMatrix j = 8 := by
  have h : ∀ r, hammingNorm (tri17.checkMatrix.row r) ≤ 7 ∨
      hammingNorm (tri17.checkMatrix.row r) = 8 := by decide
  unfold w CSSFlag.row
  split_ifs
  exacts [h _, h _]

variable (e : Order tri17.checkMatrix tri17.checkMatrix)

/-- **Flag distinguishability for two faults**, when the gates of the octagon are in the order
`0, 1, …, 7`. The order of the gates on the squares is arbitrary. -/
theorem flagDistinguishable (he : ∀ j, w tri17.checkMatrix tri17.checkMatrix j = 8 →
    ∀ k, (pos (e j) k).val = k.val) :
    FlagDistinguishable tri17.toStabCode.hat (errors family e) 2 := by
  intro L x y hx hy hxy
  obtain ⟨h1, h2⟩ := flagErr_add_induction (B := 4)
    (P := fun b u => Bound b (Symp.x u) ∧ Bound b (Symp.z u))
    (fun b u _ hu => ⟨.of_le ((Symp.hammingNorm_x_le_weight u).trans hu),
      .of_le ((Symp.hammingNorm_z_le_weight u).trans hu)⟩)
    (fun j c v v' h h' hv h₁ h₂ => by
      obtain ⟨c₁, hc₁, hh⟩ := h₁
      obtain ⟨c₂, hc₂, hh'⟩ := h₂
      obtain rfl := extFlag_injective (hc₁.trans hc₂.symm)
      exact bound_pair (circ e j) (by unfold circ; split_ifs <;> simp)
        (circ_pauli_mem e tri17.checkMatrix_mul_transpose_eq_zero j) (w_le j) (he j) hv hh hh')
    (fun a b u v hab hu hv => by
      simp only [map_add]
      exact ⟨hu.1.add hab hv.1, hu.2.add hab hv.2⟩) L 2 2 x y le_rfl hx hy
  obtain ⟨h3, h4⟩ := CSSCode.mem_dual_hat_toStabCode.1 hxy
  exact CSSCode.mem_hat_toStabCode.2 ⟨h1.mem h3, h2.mem h4⟩

/-- **Flag fault-tolerant error correction of the `[[17, 1, 5]]` color code for two faults.** The
octagon is measured with three flags, its gates in the order `0, 1, …, 7`, and the squares with one
flag. The block-restart protocol with blocks of nine rounds and at most three blocks satisfies ECRP
and ECCP for two faults. -/
theorem flagShorEC_isFTEC (he : ∀ j, w tri17.checkMatrix tri17.checkMatrix j = 8 →
    ∀ k, (pos (e j) k).val = k.val) :
    (flagShorEC (gadget family e) 16 (fun j => (circ e j).pauli) (errors family e) 2 9 3).IsFTEC
      tri17.toStabCode.hat 2 := by
  refine PauliFrame.flagShorEC_isFTEC tri17.toStabCode.hat_le_dual
    (span_pauli e tri17.checkMatrix_mul_transpose_eq_zero) (fun j _ => ?_)
    (flagDistinguishable e he) le_rfl le_rfl
  refine ((circ e j).schedGadget_isTFlag _ ?_).mapFlag extFlag_eq_zero
  have hw := w_le j
  generalize w tri17.checkMatrix tri17.checkMatrix j = u at hw
  rcases hw with hw | rfl
  · rw [family, Function.update_of_ne (by omega)]
    exact (sched_core hw).of_pred _
  · exact threeFlagEight_core

/-- Such gate orders exist. -/
theorem exists_order : ∃ e : Order tri17.checkMatrix tri17.checkMatrix,
    ∀ j, w tri17.checkMatrix tri17.checkMatrix j = 8 → ∀ k, (pos (e j) k).val = k.val := by
  have h : ∀ r, #(F2.support (tri17.checkMatrix.row r)) = 8 →
      F2.support (tri17.checkMatrix.row r) = univ.map (Fin.castLEEmb (by norm_num : 8 ≤ 17)) := by
    decide +kernel
  have key : ∀ (s : Finset (Fin 17)) (n : ℕ) (hn : #s = n), n = 8 →
      s = univ.map (Fin.castLEEmb (by norm_num : 8 ≤ 17)) →
      ∀ k, (s.orderEmbOfFin hn k).val = k.val := by
    rintro s _ hn rfl hs k
    rw [← orderEmbOfFin_unique hn (f := Fin.castLE (by norm_num)) (fun x => by simp [hs])
      (Fin.strictMono_castLE _)]
    rfl
  refine ⟨fun j => ((F2.support _).orderIsoOfFin rfl).toEquiv, fun j hj => key _ _ rfl hj ?_⟩
  unfold w CSSFlag.row at *
  split_ifs at *
  exacts [h _ hj, h _ hj]

end Tri17Flag

end PauliFrame

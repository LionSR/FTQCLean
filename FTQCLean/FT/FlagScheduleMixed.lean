/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagScheduleDistance
import FTQCLean.FT.FlagColorCode

/-!
# Flag error correction up to half the distance with checks of several weights

`FTQCLean.FT.FlagScheduleDistance` measures every generator with the same flag schedule. Here
generator `j` has its own weight `w j` and its own schedule `σ j`, with `nf j` flags; the flag
values of all generators are extended by zeros to `ℕ → F2` (`extFlag`). If every schedule
satisfies the core for `w j - 1` faults, the block-restart protocol corrects `t` faults on every
code of distance at least `2 t + 1` (`mixed_flagShorEC_isFTEC`). Schedules with this core exist
for every weight up to seven: no flag on two gates, one flag on three and four gates, two flags on
five gates (`noFlagTwo`, `oneFlagThree`, `oneFlagFour`, `twoFlagFive`), three flags on six gates
(`threeFlagSix`) and four flags on seven gates (`fourFlagSeven`; the kernel checks its core in
32 blocks to bound memory).

## Main statements

* `PauliFrame.mixed_flagShorEC_isFTEC`: flag fault-tolerant error correction for `t` faults on
  every code of distance at least `2 t + 1`, with a schedule per generator.
* `PauliFrame.noFlagTwo_core`, `PauliFrame.oneFlagThree_core`, `PauliFrame.oneFlagFour_core`,
  `PauliFrame.twoFlagFive_core`, `PauliFrame.fourFlagSeven_core`: the cores of the schedules.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

/-- Flag values of `nf` flags, extended by zeros. -/
def extFlag {nf : ℕ} (c : Fin nf → F2) : ℕ → F2 := fun i => if h : i < nf then c ⟨i, h⟩ else 0

theorem extFlag_injective {nf : ℕ} : Function.Injective (extFlag (nf := nf)) := by
  intro c c' h
  funext i
  have := congrFun h i
  simpa [extFlag, i.isLt] using this

theorem extFlag_eq_zero {nf : ℕ} (c : Fin nf → F2) : extFlag c = 0 ↔ c = 0 := by
  have h0 : extFlag (0 : Fin nf → F2) = 0 := by
    funext i
    simp [extFlag]
  rw [← h0, extFlag_injective.eq_iff]

section Mixed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule F2 (Symp ι F2)}

/-- **Flag fault-tolerant error correction for `t` faults on every code of distance at least
`2 t + 1`, with a flag schedule per generator.** Generator `j` of weight `w j` is measured with a
schedule satisfying the core for `w j - 1` faults; blocks of `(t + 1)²` rounds and at most
`t + 1` blocks satisfy ECRP and ECCP for `t` faults. -/
theorem mixed_flagShorEC_isFTEC (hV : V ≤ Symp.dual V) {m t : ℕ} {w nf nc : ℕ → ℕ}
    (C : (j : ℕ) → FlagCircuit ι (w j)) (σ : (j : ℕ) → FlagSchedule (w j) (nf j) (nc j))
    (hσ : ∀ j, (σ j).Core (w j - 1)) (hM : ∀ j, (C j).pauli ∈ V)
    (hspan : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = V)
    (hd : DistGE V (2 * t + 1)) :
    (flagShorEC (fun j => ((C j).schedGadget (σ j)).mapFlag extFlag) m (fun j => (C j).pauli)
      (fun j c v => {h | ∃ c', extFlag c' = c ∧ h ∈ (C j).schedErrors (σ j) c' v}) t
      ((t + 1) * (t + 1)) (t + 1)).IsFTEC V t :=
  flagShorEC_isFTEC hV hspan
    (fun j _ => ((C j).schedGadget_isTFlag (σ j) ((hσ j).of_pred t)).mapFlag extFlag_eq_zero)
    (flagDistinguishable_of_pairBound hV hd fun j _ _ _ _ _ hh hh' => by
      obtain ⟨c₁, hc₁, hh₁⟩ := hh
      obtain ⟨c₂, hc₂, hh₂⟩ := hh'
      obtain rfl := extFlag_injective (hc₁.trans hc₂.symm)
      obtain ⟨a, ha⟩ := (C j).schedErrors_add (σ j) (hσ j) hh₁ hh₂
      exact ⟨a • (C j).pauli, V.smul_mem a (hM j), ha⟩) le_rfl le_rfl

end Mixed

/-! ### Checking the core in blocks -/

namespace FlagSchedule

variable {w nf nc : ℕ} (σ : FlagSchedule w nf nc)

/-- `coreN` restricted to the gate-fault masks in `L`. -/
def coreNOn (L : List ℕ) (t : ℕ) : Bool :=
  L.all fun tt =>
  (small nc t).all fun a => if popc w tt + popc nc a ≤ t then
    (let h := σ.hookN tt a
    let c := min (countN w tt h) (countN w tt (h ^^^ (2 ^ w - 1)))
    (subs nc a).all fun b =>
      (let m := popc nc a + popc nf (σ.flagN tt a b)
      decide (popc w tt + m ≤ t → c ≤ m)))
  else true

theorem coreN_eq (t : ℕ) : σ.coreN t = σ.coreNOn (small w t) t := rfl

/-- The check passes if it passes on every block of `k` consecutive gate-fault masks. -/
theorem coreN_of_blocks {t k n : ℕ} (hk : 2 ^ w ≤ k * n)
    (h : ∀ i < n, σ.coreNOn (List.range' (k * i) k) t = true) : σ.coreN t = true := by
  rw [coreN_eq]
  unfold coreNOn at h ⊢
  rw [List.all_eq_true]
  intro x hx
  have hx' : x < 2 ^ w := List.mem_range.1 (List.mem_filter.1 hx).1
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk
  have hdm := Nat.div_add_mod x k
  have hmod := Nat.mod_lt x hk0
  have hi : x / k < n := (Nat.div_lt_iff_lt_mul hk0).2 (by rw [mul_comm]; omega)
  exact List.all_eq_true.1 (h (x / k) hi) x (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end FlagSchedule

/-! ### Small schedules -/

/-- Two gates without flags. -/
def noFlagTwo : FlagSchedule 2 0 0 where
  slot := ![]
  fl := ![]
  openS := ![]
  closeS := ![]
  openC := ![]
  closeC := ![]

theorem noFlagTwo_core : noFlagTwo.Core 1 :=
  FlagSchedule.core_of_coreN (by decide +kernel)

/-- One flag on three gates, opened after gate `0` and closed after gate `1`. -/
def oneFlagThree : FlagSchedule 3 1 2 where
  slot := ![0, 1]
  fl := ![0, 0]
  openS := ![0]
  closeS := ![1]
  openC := ![0]
  closeC := ![1]

theorem oneFlagThree_core : oneFlagThree.Core 2 :=
  FlagSchedule.core_of_coreN (by decide +kernel)

/-- One flag on four gates, opened after gate `0` and closed after gate `2`. -/
def oneFlagFour : FlagSchedule 4 1 2 where
  slot := ![0, 2]
  fl := ![0, 0]
  openS := ![0]
  closeS := ![2]
  openC := ![0]
  closeC := ![1]

theorem oneFlagFour_core : oneFlagFour.Core 3 :=
  FlagSchedule.core_of_coreN (by decide +kernel)

/-- Two flags on five gates, both opened after gate `0`, closed after gates `2` and `3`. -/
def twoFlagFive : FlagSchedule 5 2 4 where
  slot := ![0, 0, 2, 3]
  fl := ![0, 1, 0, 1]
  openS := ![0, 0]
  closeS := ![2, 3]
  openC := ![0, 1]
  closeC := ![2, 3]

theorem twoFlagFive_core : twoFlagFive.Core 4 :=
  FlagSchedule.core_of_coreN (by decide +kernel)

/-- Four flags on seven gates: three opened after gate `0` and closed after gates `2`, `3` and
`5`, the fourth opened after gate `2` and closed after gate `5`. -/
def fourFlagSeven : FlagSchedule 7 4 8 where
  slot := ![0, 0, 0, 2, 2, 3, 5, 5]
  fl := ![0, 1, 2, 0, 3, 1, 3, 2]
  openS := ![0, 0, 0, 2]
  closeS := ![2, 3, 5, 5]
  openC := ![0, 1, 2, 4]
  closeC := ![3, 5, 7, 6]

/-! The blocks are checked by `fastChkMin`: the check `coreNOn` with the kernel's operations on
natural numbers in place of `Finset` counts, the tables of `fourFlagSeven` as bytes of a natural
number, the values used more than once evaluated once (`fastForce`), and the loop over the flag
faults on the flag gates replaced by the least number of flags they can leave raised
(`fastChk_of_fastChkMin`). -/

/-- Bit `k` of `m`, by the kernel's operations on natural numbers. -/
private def fastBit (m k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1

private theorem fast_land_one (x : ℕ) : Nat.land x 1 = if x.testBit 0 then 1 else 0 := by
  have h : Nat.land x 1 = x % 2 := Nat.and_one_is_mod x
  rw [h, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h2 | h2 <;> simp [h2]

private theorem fastBit_eq (m k : ℕ) : fastBit m k = m.testBit k := by
  have h := fast_land_one (m >>> k)
  rw [Nat.testBit_shiftRight, Nat.add_zero] at h
  unfold fastBit
  change Nat.beq (Nat.land (m >>> k) 1) 1 = _
  rw [h]
  cases m.testBit k <;> rfl

/-- `popc` by the recursor on the number of bits. -/
private def fastPopc (n m : ℕ) : ℕ :=
  Nat.rec 0 (fun k r => Nat.add r (Nat.land (Nat.shiftRight m k) 1)) n

private theorem popc_eq_fastPopc (n m : ℕ) : FlagSchedule.popc n m = fastPopc n m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := fast_land_one (m >>> n)
    rw [Nat.testBit_shiftRight, Nat.add_zero] at h
    change _ = Nat.add (fastPopc n m) (Nat.land (m >>> n) 1)
    rw [h, ← ih, FlagSchedule.popc, FlagSchedule.popc, Finset.range_add_one,
      Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl

private theorem countN_eq_fastPopc (w tt h : ℕ) : FlagSchedule.countN w tt h =
    fastPopc w (Nat.land h (Nat.xor tt (Nat.sub (Nat.pow 2 w) 1))) := by
  rw [← popc_eq_fastPopc, FlagSchedule.countN, FlagSchedule.popc]
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  rw [Finset.mem_range] at hi
  change _ ↔ (h &&& (tt ^^^ (2 ^ w - 1))).testBit i = true
  simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi]

private theorem small_eq_fast (n k : ℕ) :
    FlagSchedule.small n k = (List.range (2 ^ n)).filter fun x => fastPopc n x ≤ k := by
  simp only [FlagSchedule.small, popc_eq_fastPopc]

/-- `xorOver` by the recursor on the number of bits. -/
private def fastXorOver (m : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k r => Nat.xor r (cond (fastBit m k) (f k) 0)) n

private theorem xorOver_eq_fast (m : ℕ) {f g : ℕ → ℕ} (n : ℕ) (hfg : ∀ k < n, f k = g k) :
    FlagSchedule.xorOver m f n = fastXorOver m g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ = Nat.xor (fastXorOver m g n) (cond (fastBit m n) (g n) 0)
    rw [FlagSchedule.xorOver, ih fun k hk => hfg k (by omega), hfg n (by omega), fastBit_eq]
    cases m.testBit n <;> rfl

/-- Byte `k` of `T`. -/
private def fastByte (T k : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 8 k)) 255

/-- Pass `n` on evaluated: the kernel substitutes arguments unevaluated. -/
private def fastForce (n : ℕ) (k : ℕ → Bool) : Bool := Nat.casesOn n (k 0) fun n' => k (n' + 1)

private theorem fastForce_eq (n : ℕ) (k : ℕ → Bool) : fastForce n k = k n := by
  cases n <;> rfl

private theorem fourFlagSeven_hookN_eq (tt a : ℕ) : fourFlagSeven.hookN tt a =
    Nat.xor (fastXorOver tt (fastByte 70782947982462) 7)
      (fastXorOver a (fastByte 4629824079656812158) 8) := by
  rw [FlagSchedule.hookN, xorOver_eq_fast _ _ (g := fastByte 70782947982462) (by decide),
    xorOver_eq_fast _ _ (g := fastByte 4629824079656812158) (by decide)]
  rfl

private theorem fourFlagSeven_flagN_eq (tt a b : ℕ) : fourFlagSeven.flagN tt a b =
    Nat.xor (Nat.xor (fastXorOver tt (fastByte 13245914482432) 7)
      (fastXorOver a (fastByte 1139154277040897) 8))
      (fastXorOver b (fastByte 290484409365430785) 8) := by
  rw [FlagSchedule.flagN, xorOver_eq_fast _ _ (g := fastByte 13245914482432) (by decide),
    xorOver_eq_fast _ _ (g := fastByte 1139154277040897) (by decide),
    xorOver_eq_fast _ _ (g := fastByte 290484409365430785) (by decide)]
  rfl

/-- `fourFlagSeven.coreNOn L 6` with the operations on natural numbers. -/
private def fastChk (L : List ℕ) : Bool :=
  L.all fun tt =>
  ((List.range (2 ^ 8)).filter fun x => fastPopc 8 x ≤ 6).all fun a =>
  if fastPopc 7 tt + fastPopc 8 a ≤ 6 then
    (FlagSchedule.subs 8 a).all fun b =>
      decide (fastPopc 7 tt + (fastPopc 8 a + fastPopc 4
          (Nat.xor (Nat.xor (fastXorOver tt (fastByte 13245914482432) 7)
            (fastXorOver a (fastByte 1139154277040897) 8))
            (fastXorOver b (fastByte 290484409365430785) 8))) ≤ 6 →
        min (fastPopc 7 (Nat.land (Nat.xor (fastXorOver tt (fastByte 70782947982462) 7)
            (fastXorOver a (fastByte 4629824079656812158) 8))
            (Nat.xor tt (Nat.sub (Nat.pow 2 7) 1))))
          (fastPopc 7 (Nat.land (Nat.xor (fastXorOver tt (fastByte 70782947982462) 7)
            (fastXorOver a (fastByte 4629824079656812158) 8) ^^^ (2 ^ 7 - 1))
            (Nat.xor tt (Nat.sub (Nat.pow 2 7) 1)))) ≤
        fastPopc 8 a + fastPopc 4
          (Nat.xor (Nat.xor (fastXorOver tt (fastByte 13245914482432) 7)
            (fastXorOver a (fastByte 1139154277040897) 8))
            (fastXorOver b (fastByte 290484409365430785) 8)))
  else true

private theorem fourFlagSeven_coreNOn_eq (L : List ℕ) :
    fourFlagSeven.coreNOn L 6 = fastChk L := by
  simp only [FlagSchedule.coreNOn, fastChk, popc_eq_fastPopc, countN_eq_fastPopc,
    small_eq_fast, fourFlagSeven_hookN_eq, fourFlagSeven_flagN_eq]

/-- The bits of `m` set by an `or` over the set bits `k < n` of `m`. -/
private def fastOrOver (m : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k r => Nat.lor r (cond (fastBit m k) (f k) 0)) n

private theorem testBit_of_mem_subs {a : ℕ} : ∀ {n b : ℕ}, b ∈ FlagSchedule.subs n a →
    ∀ i, b.testBit i = true → a.testBit i = true
  | 0, b, hb, i, hi => by
    simp only [FlagSchedule.subs, List.mem_singleton] at hb
    subst hb
    simp at hi
  | n + 1, b, hb, i, hi => by
    rw [FlagSchedule.subs] at hb
    split_ifs at hb with han
    · rcases List.mem_append.1 hb with hb | hb
      · exact testBit_of_mem_subs hb i hi
      · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
        rw [Nat.testBit_xor, Nat.testBit_two_pow] at hi
        by_cases hni : n = i
        · subst hni
          exact han
        · simp only [hni, decide_false, Bool.xor_false] at hi
          exact testBit_of_mem_subs hb' i hi
    · exact testBit_of_mem_subs hb i hi

private theorem testBit_fastXorOver {m : ℕ} {f : ℕ → ℕ} {i : ℕ} : ∀ {n : ℕ},
    (fastXorOver m f n).testBit i = true → ∃ k < n, m.testBit k = true ∧ (f k).testBit i = true
  | 0, h => by simp [fastXorOver] at h
  | n + 1, h => by
    change (fastXorOver m f n ^^^ cond (fastBit m n) (f n) 0).testBit i = true at h
    rw [Nat.testBit_xor] at h
    by_cases h1 : (fastXorOver m f n).testBit i = true
    · obtain ⟨k, hk, hk'⟩ := testBit_fastXorOver h1
      exact ⟨k, by omega, hk'⟩
    · rw [Bool.not_eq_true] at h1
      rw [h1, Bool.false_xor] at h
      rw [fastBit_eq] at h
      cases hm : m.testBit n
      · rw [hm] at h
        simp at h
      · rw [hm] at h
        exact ⟨n, by omega, hm, h⟩

private theorem testBit_fastOrOver {m : ℕ} {f : ℕ → ℕ} {i : ℕ} : ∀ {n : ℕ},
    (∃ k < n, m.testBit k = true ∧ (f k).testBit i = true) → (fastOrOver m f n).testBit i = true
  | 0, ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)
  | n + 1, ⟨k, hk, hmk, hfk⟩ => by
    change (fastOrOver m f n ||| cond (fastBit m n) (f n) 0).testBit i = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact Or.inl (testBit_fastOrOver ⟨k, hk, hmk, hfk⟩)
    · rw [fastBit_eq, hmk]
      exact Or.inr hfk

/-- Clearing the bits of `F` from `x` leaves at most as many set bits as flipping some of them. -/
private theorem fastPopc_land_le (x z F : ℕ) (hz : ∀ i, z.testBit i = true → F.testBit i = true) :
    fastPopc 4 (Nat.land x (Nat.xor F (2 ^ 4 - 1))) ≤ fastPopc 4 (Nat.xor x z) := by
  rw [← popc_eq_fastPopc, ← popc_eq_fastPopc, FlagSchedule.popc, FlagSchedule.popc]
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have h := hi.2
  change (x &&& (F ^^^ (2 ^ 4 - 1))).testBit i = true at h
  change (x ^^^ z).testBit i = true
  rw [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Bool.and_eq_true] at h
  rw [Nat.testBit_xor, h.1]
  cases hzi : z.testBit i
  · rfl
  · have := hz i hzi
    simp [this, hi.1] at h

/-- `fastChk` with the flag faults `b` replaced by the bound they cannot beat: the flags they
can flip are those of `fastOrOver`. -/
private def fastChkMin (L : List ℕ) : Bool :=
  L.all fun tt => fastForce (fastPopc 7 tt) fun ptt =>
  fastForce (fastXorOver tt (fastByte 13245914482432) 7) fun X =>
  fastForce (fastXorOver tt (fastByte 70782947982462) 7) fun HX =>
  ((List.range (2 ^ 8)).filter fun x => fastPopc 8 x ≤ 6).all fun a =>
  fastForce (fastPopc 8 a) fun pa => if ptt + pa ≤ 6 then
    fastForce (Nat.xor HX (fastXorOver a (fastByte 4629824079656812158) 8)) fun h =>
    fastForce (min (fastPopc 7 (Nat.land h (Nat.xor tt (Nat.sub (Nat.pow 2 7) 1))))
      (fastPopc 7 (Nat.land (h ^^^ (2 ^ 7 - 1)) (Nat.xor tt (Nat.sub (Nat.pow 2 7) 1)))))
      fun c =>
    fastForce (pa + fastPopc 4 (Nat.land (Nat.xor X (fastXorOver a (fastByte 1139154277040897) 8))
      (Nat.xor (fastOrOver a (fastByte 290484409365430785) 8) (2 ^ 4 - 1)))) fun m =>
    decide (ptt + m ≤ 6 → c ≤ m)
  else true

private theorem fastChk_of_fastChkMin (L : List ℕ) (h : fastChkMin L = true) :
    fastChk L = true := by
  simp only [fastChk, fastChkMin, fastForce_eq, List.all_eq_true] at h ⊢
  intro tt htt a ha
  have h1 := h tt htt a ha
  split_ifs at h1 ⊢
  · refine List.all_eq_true.2 fun b hb => ?_
    have hle := fastPopc_land_le
      (Nat.xor (fastXorOver tt (fastByte 13245914482432) 7)
        (fastXorOver a (fastByte 1139154277040897) 8))
      (fastXorOver b (fastByte 290484409365430785) 8)
      (fastOrOver a (fastByte 290484409365430785) 8) fun i hi => by
        obtain ⟨k, hk, hbk, hfk⟩ := testBit_fastXorOver hi
        exact testBit_fastOrOver ⟨k, hk, testBit_of_mem_subs hb k hbk, hfk⟩
    simp only [decide_eq_true_eq] at h1 ⊢
    omega
  · rfl

theorem fourFlagSeven_coreNOn_0 :
    fourFlagSeven.coreNOn (List.range' (4 * 0) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_1 :
    fourFlagSeven.coreNOn (List.range' (4 * 1) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_2 :
    fourFlagSeven.coreNOn (List.range' (4 * 2) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_3 :
    fourFlagSeven.coreNOn (List.range' (4 * 3) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_4 :
    fourFlagSeven.coreNOn (List.range' (4 * 4) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_5 :
    fourFlagSeven.coreNOn (List.range' (4 * 5) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_6 :
    fourFlagSeven.coreNOn (List.range' (4 * 6) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_7 :
    fourFlagSeven.coreNOn (List.range' (4 * 7) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_8 :
    fourFlagSeven.coreNOn (List.range' (4 * 8) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_9 :
    fourFlagSeven.coreNOn (List.range' (4 * 9) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_10 :
    fourFlagSeven.coreNOn (List.range' (4 * 10) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_11 :
    fourFlagSeven.coreNOn (List.range' (4 * 11) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_12 :
    fourFlagSeven.coreNOn (List.range' (4 * 12) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_13 :
    fourFlagSeven.coreNOn (List.range' (4 * 13) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_14 :
    fourFlagSeven.coreNOn (List.range' (4 * 14) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_15 :
    fourFlagSeven.coreNOn (List.range' (4 * 15) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_16 :
    fourFlagSeven.coreNOn (List.range' (4 * 16) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_17 :
    fourFlagSeven.coreNOn (List.range' (4 * 17) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_18 :
    fourFlagSeven.coreNOn (List.range' (4 * 18) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_19 :
    fourFlagSeven.coreNOn (List.range' (4 * 19) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_20 :
    fourFlagSeven.coreNOn (List.range' (4 * 20) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_21 :
    fourFlagSeven.coreNOn (List.range' (4 * 21) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_22 :
    fourFlagSeven.coreNOn (List.range' (4 * 22) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_23 :
    fourFlagSeven.coreNOn (List.range' (4 * 23) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_24 :
    fourFlagSeven.coreNOn (List.range' (4 * 24) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_25 :
    fourFlagSeven.coreNOn (List.range' (4 * 25) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_26 :
    fourFlagSeven.coreNOn (List.range' (4 * 26) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_27 :
    fourFlagSeven.coreNOn (List.range' (4 * 27) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_28 :
    fourFlagSeven.coreNOn (List.range' (4 * 28) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_29 :
    fourFlagSeven.coreNOn (List.range' (4 * 29) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_30 :
    fourFlagSeven.coreNOn (List.range' (4 * 30) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_coreNOn_31 :
    fourFlagSeven.coreNOn (List.range' (4 * 31) 4) 6 = true :=
  (fourFlagSeven_coreNOn_eq _).trans (fastChk_of_fastChkMin _ (by decide +kernel))

theorem fourFlagSeven_core : fourFlagSeven.Core 6 :=
  FlagSchedule.core_of_coreN (FlagSchedule.coreN_of_blocks _ (k := 4) (n := 32) (by norm_num)
    fun i hi => by
    interval_cases i
    exacts [fourFlagSeven_coreNOn_0, fourFlagSeven_coreNOn_1, fourFlagSeven_coreNOn_2,
      fourFlagSeven_coreNOn_3, fourFlagSeven_coreNOn_4, fourFlagSeven_coreNOn_5,
      fourFlagSeven_coreNOn_6, fourFlagSeven_coreNOn_7, fourFlagSeven_coreNOn_8,
      fourFlagSeven_coreNOn_9, fourFlagSeven_coreNOn_10, fourFlagSeven_coreNOn_11,
      fourFlagSeven_coreNOn_12, fourFlagSeven_coreNOn_13, fourFlagSeven_coreNOn_14,
      fourFlagSeven_coreNOn_15, fourFlagSeven_coreNOn_16, fourFlagSeven_coreNOn_17,
      fourFlagSeven_coreNOn_18, fourFlagSeven_coreNOn_19, fourFlagSeven_coreNOn_20,
      fourFlagSeven_coreNOn_21, fourFlagSeven_coreNOn_22, fourFlagSeven_coreNOn_23,
      fourFlagSeven_coreNOn_24, fourFlagSeven_coreNOn_25, fourFlagSeven_coreNOn_26,
      fourFlagSeven_coreNOn_27, fourFlagSeven_coreNOn_28, fourFlagSeven_coreNOn_29,
      fourFlagSeven_coreNOn_30, fourFlagSeven_coreNOn_31])

end PauliFrame

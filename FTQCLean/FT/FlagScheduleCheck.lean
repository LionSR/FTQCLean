/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.BitCheck
import FTQCLean.FT.FlagSchedule

/-!
# A fast check of the finite core of a flag schedule

`FlagSchedule.Core` quantifies over finite sets of fault locations. This file gives a Boolean
check `FlagSchedule.check` on natural numbers read as sets of bits and proves it sound.

The hook pattern on the `w` gates and the `nf` flags of a fault configuration are together a
vector of length `w + nf`, additive in the faults, so a configuration with `r` faulty locations
gives a sum of at most `r` vectors out of a short list, the vectors of a single faulty location.
The sums of at most `r` faults off the controlled gates are computed as one set
(`FlagSchedule.sums`). Faults on further gates only shrink the set of gates whose hook error is
counted, so the faulty gates may be taken to be exactly the gates `T` with an ancilla fault. For
every `T`, no pattern with more than `r` gates outside `T`, also after multiplication by the
measured Pauli, may then come with trivial flags. For `|T| + 2 r ≥ w` there is no such pattern.

## Main statements

* `PauliFrame.FlagSchedule.exists_mem_sums`: the pattern and the flags of a fault configuration
  form a sum of single faults.
* `PauliFrame.FlagSchedule.core_of_check`: a schedule passing the check satisfies `Core t`.
* `PauliFrame.threeFlagEight_core`: three flags on eight gates satisfy the core for two faults.
* `PauliFrame.twoFlagSix_core`, `PauliFrame.threeFlagSix_core_five`: two flags on six gates, for two
  faults, and three flags on six gates, for five faults.
* `PauliFrame.fourFlagEight_core`: four flags on eight gates, for three faults.
* `PauliFrame.fiveFlagEight_core`: five flags on eight gates, for four faults.
-/

open Finset
open BitCheck

namespace PauliFrame

namespace FlagSchedule

/-! ### Bits -/

theorem bit_xor (x y i : ℕ) : F2.ofNatBit (x ^^^ y) i = F2.ofNatBit x i + F2.ofNatBit y i := by
  simp only [F2.ofNatBit, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem bit_zero (i : ℕ) : F2.ofNatBit 0 i = 0 := by simp [F2.ofNatBit]

theorem bit_two_pow (n i : ℕ) : F2.ofNatBit (2 ^ n) i = if n = i then 1 else 0 := by
  simp [F2.ofNatBit, Nat.testBit_two_pow]

/-- The mask of the `i < n` with `P i`. -/
def maskOf (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => maskOf P n ||| if P n then 2 ^ n else 0

theorem testBit_maskOf (P : ℕ → Bool) (n i : ℕ) :
    (maskOf P n).testBit i = (decide (i < n) && P i) := by
  induction n with
  | zero => simp [maskOf]
  | succ n ih =>
    rw [maskOf, Nat.testBit_lor, ih]
    rcases lt_trichotomy i n with h | rfl | h
    · cases hP : P n <;> simp [h, h.trans n.lt_succ_self, h.ne']
    · cases hP : P i <;> simp
    · cases hP : P n <;> simp [h.not_gt, h.ne, show ¬ i < n + 1 by omega]

theorem maskOf_lt (P : ℕ → Bool) (n : ℕ) : maskOf P n < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by simp [testBit_maskOf, hi.not_gt]

theorem popR_eq (x w : ℕ) : popR x w = #(univ.filter fun k : Fin w => x.testBit k = true) := by
  rw [card_filter]
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]
    change popR x w + (1 &&& x >>> w) = _
    simp only [Nat.one_and_eq_mod_two, Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ w) with h | h <;> simp [h]

/-! ### Sums of few vectors out of a list -/

/-- The sums of at most `r` numbers below `2 ^ N` out of `G`, in the sense of exclusive or. -/
def sums (N : ℕ) (G : List ℕ) : ℕ → List ℕ
  | 0 => [0]
  | r + 1 =>
    (List.range (2 ^ N)).filter fun y => !(bitOff (bitsOf ((sums N G r).flatMap fun x =>
      x :: G.map (Nat.xor x))) y)

theorem mem_sums_succ {N : ℕ} {G : List ℕ} {r y : ℕ} : y ∈ sums N G (r + 1) ↔
    y < 2 ^ N ∧ (y ∈ sums N G r ∨ ∃ x ∈ sums N G r, ∃ g ∈ G, x ^^^ g = y) := by
  rw [sums, List.mem_filter, List.mem_range, bitOff_eq, Bool.not_not, testBit_bitsOf,
    List.mem_flatMap]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, hx, h⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hx
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
      exact Or.inr ⟨x, hx, g, hg, rfl⟩
  · rintro (h | ⟨x, hx, g, hg, rfl⟩)
    · exact ⟨y, h, List.mem_cons_self⟩
    · exact ⟨x, hx, List.mem_cons_of_mem _ (List.mem_map.2 ⟨g, hg, rfl⟩)⟩

theorem lt_of_mem_sums {N : ℕ} {G : List ℕ} : ∀ {r y : ℕ}, y ∈ sums N G r → y < 2 ^ N
  | 0, y, h => by
    rw [List.mem_singleton.1 h]
    positivity
  | _ + 1, _, h => (mem_sums_succ.1 h).1

theorem sums_mono {N : ℕ} {G : List ℕ} {r s : ℕ} (h : r ≤ s) {y : ℕ} (hy : y ∈ sums N G r) :
    y ∈ sums N G s := by
  induction h with
  | refl => exact hy
  | step _ ih => exact mem_sums_succ.2 ⟨lt_of_mem_sums hy, Or.inl ih⟩

/-- A sum of a family over `s`, every term zero or in `G`, is a sum of at most `|s|` elements. -/
theorem exists_mem_sums_card {N : ℕ} {G : List ℕ} (hG : ∀ g ∈ G, g < 2 ^ N) {α : Type*}
    (s : Finset α) (f : α → ℕ) (hf : ∀ a ∈ s, f a = 0 ∨ f a ∈ G) :
    ∃ x ∈ sums N G #s, ∀ i, F2.ofNatBit x i = ∑ a ∈ s, F2.ofNatBit (f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, List.mem_singleton_self 0, fun i => by simp [bit_zero]⟩
  | insert a s ha ih =>
    obtain ⟨x, hx, hs⟩ := ih fun b hb => hf b (mem_insert_of_mem hb)
    refine ⟨x ^^^ f a, ?_, fun i => by rw [bit_xor, hs, sum_insert ha, add_comm]⟩
    rw [card_insert_of_notMem ha, mem_sums_succ]
    rcases hf a (mem_insert_self a s) with h | h
    · rw [h, Nat.xor_zero]
      exact ⟨lt_of_mem_sums hx, Or.inl hx⟩
    · exact ⟨Nat.xor_lt_two_pow (lt_of_mem_sums hx) (hG _ h), Or.inr ⟨x, hx, _, h, rfl⟩⟩

/-! ### The vectors of single faults -/

/-- A function on `Fin n` extended by zero. -/
def gt {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : ℕ := if h : k < n then f ⟨k, h⟩ else 0

theorem gt_fin {n : ℕ} (f : Fin n → ℕ) (k : Fin n) : gt f k = f k := by
  simp [gt, k.isLt]

variable {w nf nc : ℕ} (σ : FlagSchedule w nf nc)

/-- The hook pattern (bits below `w`) and the flags (the next `nf` bits) of an ancilla `X` fault
after gate `k`. -/
def gateVec (k : ℕ) : ℕ :=
  maskOf (fun i => if i < w then decide (k < i) else
    decide (gt σ.openS (i - w) < k ∧ k ≤ gt σ.closeS (i - w))) (w + nf)

/-- The hook pattern and the flags of an ancilla `X` fault after flag gate `c`. -/
def ancVec (c : ℕ) : ℕ :=
  maskOf (fun i => if i < w then decide (gt σ.slot c < i) else
    decide (gt σ.openC (i - w) ≤ c ∧ c < gt σ.closeC (i - w))) (w + nf)

/-- The vectors of the single faults off the controlled gates. -/
def offVecs : List ℕ :=
  ((List.finRange nc).flatMap fun c : Fin nc =>
    [σ.ancVec c, 2 ^ (w + σ.fl c), σ.ancVec c ^^^ 2 ^ (w + σ.fl c)]) ++
  (List.finRange nf).map fun j : Fin nf => 2 ^ (w + j)

/-- The vectors of the single faults on controlled gates: an ancilla `X` fault, a data fault, or
both. -/
def gateVecs : List ℕ :=
  (List.finRange w).flatMap fun k : Fin w => [σ.gateVec k, 2 ^ k.val, σ.gateVec k ^^^ 2 ^ k.val]

theorem bit_gateVec_hook (k : ℕ) (i : Fin w) : F2.ofNatBit (σ.gateVec k) i = tailPat w k i := by
  simp [F2.ofNatBit, gateVec, testBit_maskOf, tailPat, i.isLt, show (i : ℕ) < w + nf by omega]

theorem bit_gateVec_flag (k : ℕ) (j : Fin nf) : F2.ofNatBit (σ.gateVec k) (w + j) =
    if σ.openS j < k ∧ k ≤ σ.closeS j then 1 else 0 := by
  simp [F2.ofNatBit, gateVec, testBit_maskOf, gt_fin]

theorem bit_ancVec_hook (c : Fin nc) (i : Fin w) :
    F2.ofNatBit (σ.ancVec c) i = tailPat w (σ.slot c) i := by
  simp [F2.ofNatBit, ancVec, testBit_maskOf, tailPat, i.isLt, gt_fin, show (i : ℕ) < w + nf by
    omega]

theorem bit_ancVec_flag (c : Fin nc) (j : Fin nf) : F2.ofNatBit (σ.ancVec c) (w + j) =
    if σ.openC j ≤ c.val ∧ c.val < σ.closeC j then 1 else 0 := by
  simp [F2.ofNatBit, ancVec, testBit_maskOf, gt_fin]

variable {σ}

/-- A vector without flags is a pattern on the gates. -/
theorem lt_of_flags_eq_zero {x : ℕ} (hx : x < 2 ^ (w + nf))
    (h : ∀ j : Fin nf, F2.ofNatBit x (w + j) = 0) : x < 2 ^ w := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  by_cases hi' : i < w + nf
  · simpa [F2.ofNatBit, show w + (i - w) = i by omega] using h ⟨i - w, by omega⟩
  · exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem lt_of_mem_offVecs {g : ℕ} (hg : g ∈ σ.offVecs) : g < 2 ^ (w + nf) := by
  have h2 : ∀ j : Fin nf, 2 ^ (w + j) < 2 ^ (w + nf) := fun j =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  simp only [offVecs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with ⟨c, -, rfl | rfl | rfl⟩ | ⟨j, -, rfl⟩
  exacts [maskOf_lt _ _, h2 _, Nat.xor_lt_two_pow (maskOf_lt _ _) (h2 _), h2 _]

theorem lt_of_mem_gateVecs {g : ℕ} (hg : g ∈ σ.gateVecs) : g < 2 ^ (w + nf) := by
  have h2 : ∀ k : Fin w, 2 ^ k.val < 2 ^ (w + nf) := fun k =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  simp only [gateVecs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨k, -, rfl | rfl | rfl⟩ := hg
  exacts [maskOf_lt _ _, h2 _, Nat.xor_lt_two_pow (maskOf_lt _ _) (h2 _)]

/-- `a` times the vector `x`. -/
private def scale (a : F2) (x : ℕ) : ℕ := if a = 0 then 0 else x

private theorem bit_scale (a : F2) (x i : ℕ) : F2.ofNatBit (scale a x) i = a * F2.ofNatBit x i := by
  obtain rfl | rfl := F2.eq_zero_or_eq_one a <;> simp [scale, bit_zero]

private theorem scale_mem (a b : F2) {x y : ℕ} {G : List ℕ} (hx : x ∈ G) (hy : y ∈ G)
    (hxy : x ^^^ y ∈ G) : scale a x ^^^ scale b y = 0 ∨ scale a x ^^^ scale b y ∈ G := by
  obtain rfl | rfl := F2.eq_zero_or_eq_one a <;> obtain rfl | rfl := F2.eq_zero_or_eq_one b <;>
    simp [scale, hx, hy, hxy]

/-- **The hook pattern with the data faults, and the flags, of a fault configuration** with
faulty gates `S` and faulty flag gates `R` form a sum of as many single faults as there are faulty
locations. -/
theorem exists_mem_sums {G : List ℕ} (hG : ∀ g ∈ G, g < 2 ^ (w + nf))
    (hoff : ∀ g ∈ σ.offVecs, g ∈ G) (S : Finset (Fin w))
    (hgate : ∀ k ∈ S, σ.gateVec k ∈ G ∧ 2 ^ k.val ∈ G ∧ σ.gateVec k ^^^ 2 ^ k.val ∈ G)
    (kx d : Fin w → F2) (hkx : ∀ k ∉ S, kx k = 0) (hd : ∀ k ∉ S, d k = 0)
    (R : Finset (Fin nc)) (cA cF : Fin nc → F2) (hcA : ∀ c ∉ R, cA c = 0)
    (hcF : ∀ c ∉ R, cF c = 0) (P Q : Finset (Fin nf)) (pF fF : Fin nf → F2)
    (hpF : ∀ j ∉ P, pF j = 0) (hfF : ∀ j ∉ Q, fF j = 0) :
    ∃ x ∈ sums (w + nf) G (#S + (#R + (#P + #Q))),
      (∀ k : Fin w, F2.ofNatBit x k = σ.hookPatOf kx cA k + d k) ∧
      ∀ j : Fin nf, F2.ofNatBit x (w + j) = σ.flagOf kx cA cF pF fF j := by
  have hc : ∀ c : Fin nc, σ.ancVec c ∈ G ∧ 2 ^ (w + σ.fl c) ∈ G ∧
      σ.ancVec c ^^^ 2 ^ (w + σ.fl c) ∈ G := fun c => by
      refine ⟨?_, ?_, ?_⟩ <;> refine hoff _ (List.mem_append_left _
        (List.mem_flatMap.2 ⟨c, List.mem_finRange c, ?_⟩)) <;> simp
  have hj : ∀ j : Fin nf, 2 ^ (w + j) ∈ G := fun j => hoff _ (List.mem_append_right _
    (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩))
  have h1 : ∀ (a : F2) {x : ℕ}, x ∈ G → scale a x = 0 ∨ scale a x ∈ G := fun a x hx => by
    obtain rfl | rfl := F2.eq_zero_or_eq_one a <;> simp [scale, hx]
  obtain ⟨x, hx, hbit⟩ := exists_mem_sums_card hG (S.disjSum (R.disjSum (P.disjSum Q)))
    (Sum.elim (fun k => scale (kx k) (σ.gateVec k) ^^^ scale (d k) (2 ^ k.val))
      (Sum.elim (fun c => scale (cA c) (σ.ancVec c) ^^^ scale (cF c) (2 ^ (w + σ.fl c)))
        (Sum.elim (fun j => scale (pF j) (2 ^ (w + j))) fun j => scale (fF j) (2 ^ (w + j)))))
    (by
      rintro (k | c | j | j) h
      · rw [inl_mem_disjSum] at h
        exact scale_mem _ _ (hgate k h).1 (hgate k h).2.1 (hgate k h).2.2
      · exact scale_mem _ _ (hc c).1 (hc c).2.1 (hc c).2.2
      · exact h1 _ (hj j)
      · exact h1 _ (hj j))
  rw [card_disjSum, card_disjSum, card_disjSum] at hx
  have key : ∀ i, F2.ofNatBit x i = ∑ k, (kx k * F2.ofNatBit (σ.gateVec k) i + d k * F2.ofNatBit (2
    ^ k.val) i) +
      (∑ c, (cA c * F2.ofNatBit (σ.ancVec c) i + cF c * F2.ofNatBit (2 ^ (w + σ.fl c)) i) +
        (∑ j : Fin nf, pF j * F2.ofNatBit (2 ^ (w + j)) i + ∑ j : Fin nf, fF j * F2.ofNatBit (2 ^
          (w + j)) i)) := by
    intro i
    simp only [hbit, sum_disjSum, Sum.elim_inl, Sum.elim_inr, bit_xor, bit_scale]
    congr 1
    · exact sum_subset (subset_univ _) fun k _ h => by simp [hkx k h, hd k h]
    congr 1
    · exact sum_subset (subset_univ _) fun c _ h => by simp [hcA c h, hcF c h]
    congr 1
    · exact sum_subset (subset_univ _) fun j _ h => by simp [hpF j h]
    · exact sum_subset (subset_univ _) fun j _ h => by simp [hfF j h]
  refine ⟨x, hx, fun k => ?_, fun j => ?_⟩
  · rw [key]
    have h0 : ∀ j : Fin nf, w + (j : ℕ) ≠ k := fun j => by omega
    simp only [bit_gateVec_hook, bit_ancVec_hook, bit_two_pow, h0, ite_false, mul_zero,
      sum_const_zero, add_zero, Fin.val_inj, mul_ite, mul_one, sum_add_distrib, sum_ite_eq',
      mem_univ, ite_true, hookPatOf, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    abel
  · rw [key]
    have h0 : ∀ k : Fin w, (k : ℕ) ≠ w + j := fun k => by omega
    simp only [bit_gateVec_flag, bit_ancVec_flag, bit_two_pow, h0, ite_false, mul_zero, add_zero,
      Nat.add_left_cancel_iff, Fin.val_inj, mul_ite, mul_one, sum_add_distrib, sum_ite_eq',
      mem_univ, ite_true, flagOf]
    abel

/-! ### The check -/

/-- The sum of the vectors of ancilla faults after the gates in `T`. -/
def gatesVec (σ : FlagSchedule w nf nc) (T : ℕ) : ℕ :=
  (List.finRange w).foldr
    (fun (k : Fin w) r => if T.testBit k then Nat.xor (σ.gateVec k) r else r) 0

theorem bit_gatesVec (T i : ℕ) :
    F2.ofNatBit (σ.gatesVec T) i = ∑ k : Fin w, if T.testBit k then F2.ofNatBit (σ.gateVec k) i
      else 0 := by
  rw [← List.sum_ofFn, List.ofFn_eq_map, gatesVec]
  induction List.finRange w with
  | nil => exact bit_zero i
  | cons k l ih =>
    rw [List.foldr_cons, List.map_cons, List.sum_cons, ← ih]
    split_ifs with h
    · exact bit_xor _ _ i
    · rw [zero_add]

/-- The part of the check for the ancilla faults `T` and `r` faults off the gates, whose vectors
are the bits of `M`: no pattern `y` with trivial flags has more than `r` gates outside `T`, nor
its complement. -/
def checkAt (w M r T g p : ℕ) : Bool :=
  allR (List.range (2 ^ w)) fun y =>
    Nat.ble (popR (Nat.lor y T) w) (r + p) || Nat.ble w (r + popR (Nat.lor y T) w) ||
      bitOff M (Nat.xor y g)

/-- **The check** of the core for `t` faults. -/
def check (σ : FlagSchedule w nf nc) (t : ℕ) : Bool :=
  allR (List.range (t + 1)) fun r => allR (List.range (2 ^ w)) fun T =>
    !(Nat.ble (r + popR T w) t) || Nat.ble w (2 * r + popR T w) ||
      checkAt w (bitsOf (sums (w + nf) σ.offVecs r)) r T (σ.gatesVec T) (popR T w)

/-- **Soundness of the check.** -/
theorem core_of_check {t : ℕ} (h : σ.check t = true) : σ.Core t := by
  intro S hS T hT R hR P Q hPQ A hA B hB _ hfl
  rw [mem_powerset] at hT hA hB
  obtain ⟨x, hx, hhook, hflag⟩ := exists_mem_sums (σ := σ) (fun _ => lt_of_mem_offVecs)
    (fun _ => id) ∅ (by simp) 0 0 (by simp) (by simp) R (ind A) (ind B)
    (fun c hc => by simp [ind, mt (@hA c) hc]) (fun c hc => by simp [ind, mt (@hB c) hc]) P Q
    (ind P) (ind Q) (fun j hj => by simp [ind, hj]) (fun j hj => by simp [ind, hj])
  rw [card_empty, zero_add] at hx
  set r := #R + (#P + #Q)
  set m := maskOf (fun i => decide (∃ h : i < w, (⟨i, h⟩ : Fin w) ∈ T)) w with hm
  have hmT : ∀ k : Fin w, m.testBit k = true ↔ k ∈ T := fun k => by
    simp [hm, testBit_maskOf, k.isLt]
  have hp : popR m w = #T := by
    rw [popR_eq]
    congr 1
    ext k
    simp [hmT]
  set y := x ^^^ σ.gatesVec m with hy
  have hyk : ∀ k : Fin w, F2.ofNatBit y k = σ.hookPatOf (ind T) (ind A) k := fun k => by
    rw [hy, bit_xor, hhook, bit_gatesVec]
    simp only [hmT, bit_gateVec_hook, hookPatOf, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, zero_mul, sum_const_zero, zero_add, add_zero, ind, ite_mul,
      one_mul]
    exact add_comm _ _
  have hyj : ∀ j : Fin nf, F2.ofNatBit y (w + j) = 0 := fun j => by
    refine Eq.trans ?_ (congrFun hfl j)
    rw [hy, bit_xor, hflag, bit_gatesVec]
    simp only [hmT, bit_gateVec_flag, flagOf, ind, Pi.zero_apply, ite_self, sum_const_zero,
      add_zero]
    have hcomm : ∀ (p q : Prop) [Decidable p] [Decidable q],
        (if p then (if q then (1 : F2) else 0) else 0) = if q then if p then 1 else 0 else 0 := by
      intro p q _ _
      split_ifs <;> rfl
    simp only [hcomm (_ < _ ∧ _ ≤ _)]
    abel
  have hgl : σ.gatesVec m < 2 ^ (w + nf) := by
    rw [gatesVec]
    induction List.finRange w with
    | nil => simp
    | cons k l ih =>
      rw [List.foldr_cons]
      split_ifs
      · exact Nat.xor_lt_two_pow (maskOf_lt _ _) ih
      · exact ih
  have hylt : y < 2 ^ w :=
    lt_of_flags_eq_zero (Nat.xor_lt_two_pow (lt_of_mem_sums hx) hgl) hyj
  have hTS := card_le_card hT
  have hle : ∀ a : F2, #((univ.filter fun k => σ.hookPatOf (ind T) (ind A) k + a ≠ 0) \ S) ≤
      #(univ.filter fun k : Fin w => F2.ofNatBit y k + a ≠ 0 ∧ k ∉ T) := fun a => by
    refine card_le_card fun k hk => ?_
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, hyk] at hk ⊢
    exact ⟨hk.1, fun h => hk.2 (hT h)⟩
  have hU : popR (y ||| m) w = #T + #(univ.filter fun k : Fin w => F2.ofNatBit y k + 0 ≠ 0 ∧ k ∉ T)
    := by
    rw [popR_eq, ← card_union_of_disjoint
      (disjoint_left.2 fun k h1 h2 => (mem_filter.1 h2).2.2 h1)]
    congr 1
    ext k
    by_cases hk : k ∈ T <;> simp [F2.ofNatBit, hmT, hk]
  have hC : popR (y ||| m) w + #(univ.filter fun k : Fin w => F2.ofNatBit y k + 1 ≠ 0 ∧ k ∉ T) = w
    := by
    rw [popR_eq]
    conv_rhs => rw [← Fintype.card_fin w, ← card_univ,
      ← card_filter_add_card_filter_not fun k : Fin w => (y ||| m).testBit k = true]
    congr 2
    ext k
    have h10 : (1 : F2) + 1 = 0 := by decide
    rw [mem_filter, mem_filter]
    by_cases hk : k ∈ T <;> by_cases hb : y.testBit k = true <;> simp [F2.ofNatBit, hmT, hk, hb,
      h10]
  have h0 := hle 0
  have h1 := hle 1
  have hc := of_allR (of_allR h r (List.mem_range.2 (by omega))) m
    (List.mem_range.2 (maskOf_lt _ _))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, hp] at hc
  rcases hc with (hc | hc) | hc
  · rw [Nat.ble_eq_true_of_le (by omega)] at hc
    exact absurd hc (by decide)
  · rcases Nat.lt_or_ge r (#(univ.filter fun k : Fin w => F2.ofNatBit y k + 0 ≠ 0 ∧ k ∉ T)) with h2
      | h2
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  · have hc := of_allR hc y (List.mem_range.2 hylt)
    simp only [Bool.or_eq_true, Nat.ble_eq] at hc
    change (popR (y ||| m) w ≤ _ ∨ w ≤ r + popR (y ||| m) w) ∨ bitOff _ (y ^^^ _) = true at hc
    rcases hc with (hc | hc) | hc
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
    · rw [bitOff_eq, hy, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
        (testBit_bitsOf _ x).2 hx] at hc
      exact absurd hc (by decide)

end FlagSchedule

/-! ### Concrete schedules -/

/-- Three flags on eight gates: flag `j` is opened after gate `j` and closed after gate
`j + 4`. -/
def threeFlagEight : FlagSchedule 8 3 6 where
  slot := ![0, 1, 2, 4, 5, 6]
  fl := ![0, 1, 2, 0, 1, 2]
  openS := ![0, 1, 2]
  closeS := ![4, 5, 6]
  openC := ![0, 1, 2]
  closeC := ![3, 4, 5]

/-- **Three flags make eight gates a `2`-flag gadget.** -/
theorem threeFlagEight_core : threeFlagEight.Core 2 :=
  FlagSchedule.core_of_check (by decide +kernel)

/-- Two interleaved flags on six gates: flag `0` is opened after gate `0` and closed after gate
`3`, flag `1` is opened after gate `1` and closed after gate `4`. -/
def twoFlagSix : FlagSchedule 6 2 4 where
  slot := ![0, 1, 3, 4]
  fl := ![0, 1, 0, 1]
  openS := ![0, 1]
  closeS := ![3, 4]
  openC := ![0, 1]
  closeC := ![2, 3]

/-- **Two interleaved flags make six gates a `2`-flag gadget.** -/
theorem twoFlagSix_core : twoFlagSix.Core 2 :=
  FlagSchedule.core_of_check (by decide +kernel)

/-- Three flags on six gates: flag `0` is opened and flag `1` is opened after gate `0`, flag `2`
is opened and flag `0` closed after gate `1`, flag `1` is closed after gate `3` and flag `2`
after gate `4`. -/
def threeFlagSix : FlagSchedule 6 3 6 where
  slot := ![0, 0, 1, 1, 3, 4]
  fl := ![0, 1, 2, 0, 1, 2]
  openS := ![0, 0, 1]
  closeS := ![1, 3, 4]
  openC := ![0, 1, 2]
  closeC := ![3, 4, 5]

/-- **Three flags on six gates satisfy the core for five faults**, so the schedule is a `t`-flag
gadget for every `t` whose flagged errors pair well. -/
theorem threeFlagSix_core_five : threeFlagSix.Core 5 :=
  FlagSchedule.core_of_check (by decide +kernel)

/-- Four flags on eight gates: flags `0` and `1` are opened after gate `0`, flag `2` after gate
`1` and flag `3` after gate `2`; flag `0` is closed after gate `2`, flag `2` after gate `4`,
flag `1` after gate `5` and flag `3` after gate `6`. -/
def fourFlagEight : FlagSchedule 8 4 8 where
  slot := ![0, 0, 1, 2, 2, 4, 5, 6]
  fl := ![0, 1, 2, 3, 0, 2, 1, 3]
  openS := ![0, 0, 1, 2]
  closeS := ![2, 5, 4, 6]
  openC := ![0, 1, 2, 3]
  closeC := ![4, 6, 5, 7]

/-- **Four flags make eight gates a `3`-flag gadget.** -/
theorem fourFlagEight_core : fourFlagEight.Core 3 :=
  FlagSchedule.core_of_check (by decide +kernel)

/-- Five flags on eight gates: the flags of `fourFlagEight` and a fifth flag, opened after gate
`4` (after flag `2` is closed) and closed after gate `6` (after flag `3` is closed). -/
def fiveFlagEight : FlagSchedule 8 5 10 where
  slot := ![0, 0, 1, 2, 2, 4, 4, 5, 6, 6]
  fl := ![0, 1, 2, 3, 0, 2, 4, 1, 3, 4]
  openS := ![0, 0, 1, 2, 4]
  closeS := ![2, 5, 4, 6, 6]
  openC := ![0, 1, 2, 3, 6]
  closeC := ![4, 7, 5, 8, 9]

/-- **Five flags make eight gates a `4`-flag gadget.** -/
theorem fiveFlagEight_core : fiveFlagEight.Core 4 :=
  FlagSchedule.core_of_check (by decide +kernel)

end PauliFrame

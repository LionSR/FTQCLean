/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewClass
import FTQCLean.FT.Generic.Kit.Protocol
import FTQCLean.FT.Threshold.TwoTypeFixedPoint
import FTQCLean.FT.Gadget.GenericThreshold
import FTQCLean.FT.Generic.Kit.UnivFrag
/-!
# The tower of a kit with fragile shapes: the two rates along the levels

A kit whose alphabet contains a shape that cannot be made fault tolerant (the injection of a
magic state) is fault tolerant with fragile shapes. Its tower of compiled circuits carries two
rates: that of the ordinary locations, which falls doubly exponentially below the threshold of
eq. (14.61), and that of the fragile locations, which stays bounded by a multiple of the
physical rate.

## Main definitions

* `Kit.KSpec.noisy`, `Kit.KSpec.noisyShared`, `Kit.KSpec.kind`: a circuit over the alphabet under
  block-local CP noise, under noise with one environment shared by all locations, and the kind
  (ordinary or fragile) of its locations.
* `Kit.towerF`: the tower of compiled circuits of a kit.
* `Kit.FragLocal`: the gadgets of the kit use fragile shapes only in the gadgets of fragile
  shapes, at most once.
* `Kit.exC`, `Kit.fragThreshold`, `Kit.fragRatio`, `Kit.injRate`: the number of sets of `t + 1`
  locations of an exRec, the threshold of eq. (14.61) for these sets, the contraction ratio
  and the bound on the rate of the fragile locations.

## Main statements

* `Kit.profileReduces_towerF`: one level of the tower maps the two rates by `twoStep`.
* `Kit.exists_advNoise_zero_towerF`: **Theorem 14.7 for a kit with fragile shapes, the level
  reductions**.
* `Kit.card_towerF_le`: the number of locations of the levels.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, Section 13.5, Theorems 14.6, 14.7, eq. (14.61),
Section 14.7.6.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile MalignantEnumerator

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type}

/-- **A circuit over the alphabet under block-local CP noise**: the faults of a location act on
its blocks and their environments, and see the gate chosen by the classical controller. -/
noncomputable def KSpec.noisy [Fintype Out] [DecidableEq Out] (s : KSpec A Out) :
    NoisyCircuit.{0, 0, 1} (Fin (s.n + 2)) Out :=
  s.circ.cm.noisyViewAny s.circ.layout.blk

/-- **A circuit over the alphabet under noise with one environment shared by all locations**
(Gottesman, Definition 14.1): the faults of a location act on its blocks and on one persistent
environment, and see the gate chosen by the classical controller. -/
noncomputable def KSpec.noisyShared [Fintype Out] [DecidableEq Out] (s : KSpec A Out) :
    NoisyCircuit.{0, 0, 1} (Fin (s.n + 2)) Out :=
  s.circ.cm.noisySharedAny s.circ.layout.blk

/-- **Block-local noise is noise with one shared environment.** -/
theorem KSpec.noisy_realizedIn_noisyShared [Fintype Out] [DecidableEq Out] (s : KSpec A Out) :
    s.noisy.RealizedIn s.noisyShared :=
  CMCircuit.noisyViewAny_realizedIn_noisySharedAny _ _

/-- **The kind of a location** of a circuit over the alphabet: `true` when its shape is
fragile. -/
def KSpec.kind (fr : A.Sh → Bool) (s : KSpec A Out) (L : Fin (s.n + 2)) : Bool :=
  fr (s.circ.prog.sh L)

section Table

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)

/-- **The gadgets of the kit use the fragile shapes `fr` only in the gadgets of the fragile
shapes `fr'`, at most once** (Gottesman, Section 13.5: a magic state is injected by one location
that is not fault tolerant, inside an injection gadget). -/
structure FragLocal (fr' : A'.Sh → Bool) (fr : A.Sh → Bool) : Prop where
  ec : ∀ i, fr (K.ec.sh i) = false
  gad : ∀ σ, fr' σ = false → ∀ i, fr (K.gsh σ i) = false
  one : ∀ σ, #{i | fr (K.gsh σ i) = true} ≤ 1

/-- A kit uses no fragile shape when no shape is fragile. -/
theorem fragLocal_false : K.FragLocal (fun _ => false) fun _ => false :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => by simp⟩

/-- **The number of sets of `t + 1` locations of an exRec of the kit**, an exRec having at most
`2 * amax * (ne + 2) + glen` locations. -/
noncomputable def exC (t : ℕ) : ℝ :=
  ((2 * K.amax * (K.ne + 2) + K.glen).choose (t + 1) : ℝ)

theorem exC_nonneg (t : ℕ) : 0 ≤ K.exC t :=
  Nat.cast_nonneg _

/-- **The threshold of eq. (14.61) of the kit**, all sets of `t + 1` locations of an exRec
counted as malignant: the supremum of the rates `p < 1` with `C p ^ (t + 1) < p`. -/
noncomputable def fragThreshold (t : ℕ) : ℝ :=
  fixedThreshold (fun _ => K.exC t) t (t + 1)

/-- **The contraction ratio of the ordinary rate**: `C p ^ (t + 1) / p`. -/
noncomputable def fragRatio (t : ℕ) (p : ℝ) : ℝ :=
  ratio (fun _ => K.exC t) t (t + 1) p

/-- **The bound on the rate of the fragile locations along the tower**:
`p (1 + (glen + 1) / (1 - θ))`, `θ` the contraction ratio. -/
noncomputable def injRate (t : ℕ) (p : ℝ) : ℝ :=
  injLimit (fun _ => K.exC t) t (t + 1) K.glen p

/-- The polynomial of eq. (14.61) for sets of `t + 1` locations only. -/
theorem poly_const_succ (C : ℝ) (t : ℕ) (q : ℝ) :
    poly (fun _ => C) t (t + 1) q = C * q ^ (t + 1) := by
  simp [poly]

/-- The map `fragStep` of the two rates is the two-type flow of the sets of `t + 1`
locations. -/
theorem fragStep_eq_twoStep (C N : ℝ) (t : ℕ) :
    fragStep C N t = twoStep (fun _ => C) t (t + 1) N := by
  funext r b
  cases b <;> simp [fragStep, twoStep, poly_const_succ]

/-- The contraction ratio is `C p ^ t`. -/
theorem fragRatio_eq {t : ℕ} (ht : 1 ≤ t) (p : ℝ) : K.fragRatio t p = K.exC t * p ^ t := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [fragRatio, ratio, zero_pow (by omega : t ≠ 0)]
  · rw [fragRatio, ratio, poly_const_succ, pow_succ, ← mul_assoc, mul_div_assoc, div_self hp,
      mul_one]

/-- The bound on the rate of the fragile locations is `p (1 + (glen + 1) / (1 - C p ^ t))`. -/
theorem injRate_eq {t : ℕ} (ht : 1 ≤ t) (p : ℝ) :
    K.injRate t p = p * (1 + (K.glen + 1) / (1 - K.exC t * p ^ t)) := by
  rw [← K.fragRatio_eq ht]
  rfl

/-- The contraction ratio is nonnegative at a nonnegative rate. -/
theorem fragRatio_nonneg (t : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ K.fragRatio t p :=
  ratio_nonneg (fun _ => K.exC_nonneg t) hp

/-- Below the threshold the contraction ratio is less than `1`. -/
theorem fragRatio_lt_one {t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < K.fragThreshold t) : K.fragRatio t p < 1 :=
  ratio_lt_one (fun _ => K.exC_nonneg t) ht hp0 hp

/-- **A rate `p < 1` with `C p ^ t < 1` is below the threshold of the kit.** -/
theorem lt_fragThreshold {t : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp : K.exC t * p ^ t < 1) : p < K.fragThreshold t := by
  refine lt_fixedThreshold_of_mem ⟨hp0, hp1, ?_⟩
  rw [poly_const_succ, pow_succ, ← mul_assoc]
  exact mul_lt_of_lt_one_left hp0 hp

/-- **The threshold of the kit is `C ^ (-1 / t)`** (Gottesman, eq. (14.50)), when an exRec has
at least `t + 1` locations. -/
theorem fragThreshold_eq {t : ℕ} (ht : 1 ≤ t) (hC : 1 ≤ K.exC t) :
    K.fragThreshold t = thresholdRate (K.exC t) t := by
  have hC0 : 0 < K.exC t := one_pos.trans_le hC
  have ht0 : t ≠ 0 := by omega
  have hM : ∀ _ : ℕ, 0 ≤ K.exC t := fun _ => K.exC_nonneg t
  have hT1 : thresholdRate (K.exC t) t ≤ 1 := by
    refine not_lt.mp fun h => ?_
    have h1 := (lt_thresholdRate_iff hC0 ht0 zero_le_one).mp h
    rw [one_pow, mul_one] at h1
    exact h1.not_ge hC
  refine le_antisymm (not_lt.mp fun h => ?_) ?_
  · have h1 := poly_lt_of_lt_fixedThreshold hM ht (thresholdRate_pos hC0) h
    rw [poly_const_succ, pow_succ, ← mul_assoc, thresholdRate_pow hC0 ht0,
      mul_inv_cancel₀ hC0.ne', one_mul] at h1
    exact lt_irrefl _ h1
  · have h1 := min_one_thresholdRate_le_fixedThreshold (A := t + 1) hM ht hC0
      fun p _ _ => (poly_const_succ _ _ _).le
    rwa [min_eq_right hT1] at h1

/-- The threshold of the kit is positive for a code correcting at least one error. -/
theorem fragThreshold_pos {t : ℕ} (ht : 1 ≤ t) : 0 < K.fragThreshold t :=
  fixedThreshold_pos (fun _ => K.exC_nonneg t) ht

/-- **One level multiplies the number of locations by at most `glen + amax (ne + 2)`**: a
gadget per location and an EC gadget per link. -/
theorem card_ftSpec_le [Nonempty W] [Fintype Sc] [DecidableEq Sc] (s : KSpec A' Out) :
    (K.ftSpec s).n + 2 ≤ (s.n + 2) * (K.glen + K.amax * (K.ne + 2)) := by
  change K.nc s.circ + 2 ≤ _
  rw [nc, Nat.sub_add_cancel (K.two_le_card_cLoc s.circ), Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod]
  simp only [Fintype.card_fin]
  have hg : ∑ j, (K.ng (s.circ.prog.sh j) + 2) ≤ (s.n + 2) * K.glen := by
    calc ∑ j, (K.ng (s.circ.prog.sh j) + 2) ≤ ∑ _j : Fin (s.n + 2), K.glen :=
          sum_le_sum fun j _ => K.ng_le _
      _ = (s.n + 2) * K.glen := by simp
  have hl : Fintype.card (Layout.ULink s.circ.blk) ≤ (s.n + 2) * K.amax := by
    refine (Layout.card_ulink_le s.circ.blk).trans ?_
    calc ∑ j, #(s.circ.blk j) ≤ ∑ _j : Fin (s.n + 2), K.amax := sum_le_sum fun j _ => by
          change #(univ.map (s.circ.prog.pos j)) ≤ _
          rw [card_map, card_univ, Fintype.card_fin]
          exact K.ar_le _
      _ = (s.n + 2) * K.amax := by simp
  calc _ ≤ (s.n + 2) * K.glen + (s.n + 2) * K.amax * (K.ne + 2) :=
        add_le_add hg (Nat.mul_le_mul_right _ hl)
    _ = _ := by ring

end Table

variable {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]
  [Inhabited Lb] [Nonempty W] [Fintype Sc] [DecidableEq Sc] (K : Kit A A W Sc Rb)

/-- **The tower of compiled circuits of a kit** (Gottesman, Definition 10.6 iterated): the
level `k + 1` is the circuit compiled from the level `k`. -/
noncomputable def towerF (s : KSpec A Out) : ℕ → KSpec A Out
  | 0 => s
  | k + 1 => K.ftSpec (towerF s k)

omit [Inhabited Lb] in
@[simp] theorem towerF_zero (s : KSpec A Out) : K.towerF s 0 = s := rfl

omit [Inhabited Lb] in
theorem towerF_succ (s : KSpec A Out) (k : ℕ) : K.towerF s (k + 1) = K.ftSpec (K.towerF s k) :=
  rfl

/-- The tower of a fault-tolerant kit is the tower of its protocol. -/
theorem level_protocol_eq_towerF [Fintype Out] [DecidableEq Out] {t : ℕ} (hK : K.IsFT t)
    (s : KSpec A Out) (k : ℕ) :
    (K.protocol hK).toConcatProtocol.level s k = K.towerF s k := by
  change K.ftSpec^[k] s = K.towerF s k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, towerF_succ]

variable [Fintype Out] [DecidableEq Out]

/-- **One level of the tower of a kit with fragile shapes maps the two rates by `twoStep`**
(Gottesman, Theorem 14.6 with two kinds of locations, Section 14.7.6): the ordinary rate `q`
to `C q ^ (t + 1)`, the fragile rate `x` to `x + glen q + C q ^ (t + 1)`. -/
theorem profileReduces_towerF {t : ℕ} {fr : A.Sh → Bool} (hK : K.IsFTF t fr)
    (hF : K.FragLocal fr fr) (s : KSpec A Out) (I : Type*) [Fintype I] (k : ℕ) {r : Bool → ℝ}
    (hr : 0 ≤ r) :
    ProfileReduces I (K.towerF s (k + 1)).noisy (K.towerF s k).noisy
      (KSpec.kind fr (K.towerF s (k + 1))) (KSpec.kind fr (K.towerF s k)) r
      (twoStep (fun _ => K.exC t) t (t + 1) K.glen r) := by
  rw [← fragStep_eq_twoStep]
  exact K.profileReducesF (K.towerF s k).circ hK hF.ec hF.gad hF.one I hr

/-- **Theorem 14.7 for a kit with fragile shapes, the level reductions** (Gottesman,
Theorem 14.7 with Section 13.5): block-local CP noise of rate at most `p` below the threshold
of the kit on the level `l` of the tower is noise on the level `0` with the rate
`p θ ^ (∑_{j < l} (t + 1) ^ j)` at the ordinary locations, `θ = C p ^ t`, and the rate
`p (1 + (glen + 1) / (1 - θ))` at the fragile locations. -/
theorem exists_advNoise_zero_towerF {t : ℕ} {fr : A.Sh → Bool} (hK : K.IsFTF t fr)
    (hF : K.FragLocal fr fr) (ht : 1 ≤ t) (s : KSpec A Out) {I : Type*} [Fintype I] {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) (l : ℕ) (ν : AdvNoise (K.towerF s l).noisy I)
    (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise s.noisy I, ν₀.out = ν.out ∧ ∀ L, ν₀.rate L ≤
      if fr (s.circ.prog.sh L) = true then K.injRate t p
      else p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j :=
  exists_advNoise_zero_twoStep (Nc := fun k => (K.towerF s k).noisy)
    (kind := fun k => KSpec.kind fr (K.towerF s k)) (fun _ => K.exC_nonneg t) ht
    (Nat.cast_nonneg _) (fun k _ hr => K.profileReduces_towerF hK hF s I k hr) hp0 hp l ν hν

omit [Fintype Out] [DecidableEq Out] [Inhabited Lb] in
/-- **The number of locations of the level `l` of the tower** is at most
`(glen + amax (ne + 2)) ^ l` per location of the circuit. -/
theorem card_towerF_le (s : KSpec A Out) (l : ℕ) :
    (K.towerF s l).n + 2 ≤ (s.n + 2) * (K.glen + K.amax * (K.ne + 2)) ^ l := by
  induction l with
  | zero => simp [towerF]
  | succ l ih =>
    rw [towerF_succ, pow_succ, ← mul_assoc]
    exact (K.card_ftSpec_le _).trans (Nat.mul_le_mul_right _ ih)

end Kit

end HilbertMB

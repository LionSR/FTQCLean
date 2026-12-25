/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLiftLines
import FTQCLean.FT.Tower.InputSteane

/-!
# The concatenated Steane code, innermost level first: decoding by duality

This file sets up the level-`k` concatenated Steane code (Hamming `[7, 4, 3]` words with the
simplex code as stabilizer, concatenated `k` times) on words `w : (Fin k → Fin 7) → Bool`, in the
form used by `FTQCLean.FT.Tower.CoherentReadout` (Theorem 15.5 for the readout of encoded
non-stabilizer states under coherent noise). The positions of a level-`(k + 1)` block are
`Fin.snoc p i`: `p` the position in the level-`k` block, `i` the position inside the innermost
Hamming block. Everything is recursive on the innermost level, which is also the order of the
level reduction of the faults.

## Definitions

* `QRead.IsCw k w`, `QRead.lg k w`: `w` is a codeword (every innermost block is a Hamming
  codeword and the word of their parities is a level-`(k - 1)` codeword); its logical value.
* `QRead.decW k w`: the recursive decoder (Hamming decoding of every innermost block, then the
  decoder of the level below).
* `QRead.badStep`, `QRead.badTop`: the level map of the faults (a block is bad when at least two
  of its seven sub-blocks are) and the top-level bad set; a block is *good* when its top-level bad
  set is empty (Procedure 14.1 for one block, `t = 1`).

## Main statements

* `QRead.lg_add`, `QRead.isCw_add`, `QRead.decW_add_of_isCw` (**the decoder is equivariant along
  codewords**): `decW (u + v) = lg u + decW v` for every codeword `u`.
* `QRead.dot_eq_lg` (**pairing of codewords**): `x · y = lg x ∧ lg y` for codewords.
* `QRead.exists_rep` (**logical representatives avoiding two good fault sets**): for two fault
  sets whose block is good there is a codeword of logical value `1` vanishing on both. At every
  level a Fano line avoids the at most two bad sub-blocks (`QCoh.exists_line_avoid_two`).
* `QRead.decW_of_dual` (**decoding by duality**): if a word `s` pairs with every codeword `w`
  avoiding the faults `Φ` as `σ ∧ lg w`, and the block is good for `Φ`, then `decW s = σ`. This
  is the form in which Lemma 14.5 for the readout is used: the pairings are phases of spacetime
  Pauli frames, so no description of the support of the fault runs is needed.
* `QRead.card_lg_eq`: the codewords of the two logical values are equally many.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 11.3 (the 7-qubit code), 12.3 (decoding), 14.4 (concatenation, Procedure 14.1).
-/

open Finset

namespace QRead

open CSSTower QCoh

/-! ### Words of the concatenated code -/

/-- The positions of a level-`k` block. -/
abbrev Pos (k : ℕ) : Type := Fin k → Fin 7

/-- The words on a level-`k` block. -/
abbrev Wd (k : ℕ) : Type := Pos k → Bool

/-- The unique position of a level-`0` block. -/
def root : Pos 0 := Fin.elim0

theorem pos_zero_eq (p : Pos 0) : p = root := funext fun i => i.elim0

/-- The innermost Hamming block at the position `p`. -/
def inner {k : ℕ} (w : Wd (k + 1)) (p : Pos k) : W7 := fun i => w (Fin.snoc p i)

/-- The word of the parities of the innermost blocks. -/
def outer {k : ℕ} (w : Wd (k + 1)) : Wd k := fun p => par (inner w p)

/-- One step of decoding: Hamming decoding of every innermost block. -/
def dstep {k : ℕ} (w : Wd (k + 1)) : Wd k := fun p => dec (inner w p)

/-- **The codewords of the level-`k` code.** -/
def IsCw : (k : ℕ) → Wd k → Prop
  | 0, _ => True
  | k + 1, w => (∀ p, syn (inner w p) = 0) ∧ IsCw k (outer w)

/-- Decidability of `IsCw`. -/
@[instance_reducible]
def decIsCw : (k : ℕ) → DecidablePred (IsCw k)
  | 0 => fun _ => isTrue trivial
  | k + 1 => fun w =>
    haveI := decIsCw k
    inferInstanceAs (Decidable ((∀ p, syn (inner w p) = 0) ∧ IsCw k (outer w)))

instance (k : ℕ) : DecidablePred (IsCw k) := decIsCw k

/-- **The logical value** of a word (meaningful on codewords). -/
def lg : (k : ℕ) → Wd k → Bool
  | 0, w => w root
  | k + 1, w => lg k (outer w)

/-- **The recursive decoder.** -/
def decW : (k : ℕ) → Wd k → Bool
  | 0, w => w root
  | k + 1, w => decW k (dstep w)

section Linear

variable {k : ℕ}

@[simp] theorem inner_add (u v : Wd (k + 1)) (p : Pos k) :
    inner (u + v) p = inner u p + inner v p := rfl

@[simp] theorem inner_zero (p : Pos k) : inner (0 : Wd (k + 1)) p = 0 := rfl

theorem outer_add (u v : Wd (k + 1)) : outer (u + v) = outer u + outer v := by
  funext p
  simp [outer]

theorem outer_zero : outer (0 : Wd (k + 1)) = 0 := by
  funext p
  simp [outer]

end Linear

theorem lg_add : ∀ (k : ℕ) (u v : Wd k), lg k (u + v) = lg k u + lg k v
  | 0, _, _ => rfl
  | k + 1, u, v => by
    simp only [lg]
    rw [outer_add]
    exact lg_add k _ _

theorem lg_zero : ∀ k : ℕ, lg k (0 : Wd k) = false
  | 0 => rfl
  | k + 1 => by
    simp only [lg]
    rw [outer_zero]
    exact lg_zero k

theorem isCw_zero : ∀ k : ℕ, IsCw k (0 : Wd k)
  | 0 => trivial
  | k + 1 => ⟨fun p => by simp, by rw [outer_zero]; exact isCw_zero k⟩

theorem isCw_add : ∀ (k : ℕ) {u v : Wd k}, IsCw k u → IsCw k v → IsCw k (u + v)
  | 0, _, _, _, _ => trivial
  | k + 1, _, _, hu, hv =>
    ⟨fun p => by rw [inner_add, syn_add, hu.1 p, hv.1 p, add_zero], by
      rw [outer_add]; exact isCw_add k hu.2 hv.2⟩

theorem dstep_zero {k : ℕ} : dstep (0 : Wd (k + 1)) = 0 := by
  funext p
  simp only [dstep, inner_zero, Pi.zero_apply]
  rfl

/-- **The decoder is equivariant along codewords.** -/
theorem decW_add_of_isCw : ∀ (k : ℕ) {u : Wd k}, IsCw k u → ∀ v : Wd k,
    decW k (u + v) = lg k u + decW k v
  | 0, _, _, _ => rfl
  | k + 1, u, hu, v => by
    simp only [decW, lg]
    have e : dstep (u + v) = outer u + dstep v := by
      funext p
      simp only [dstep, outer, inner_add, Pi.add_apply]
      exact dec_add_of_syn (hu.1 p) _
    rw [e]
    exact decW_add_of_isCw k hu.2 _

/-! ### Sums over a level-`(k + 1)` block -/

theorem sum_pos_succ {M : Type*} [AddCommMonoid M] {k : ℕ} (f : Pos (k + 1) → M) :
    ∑ q, f q = ∑ p : Pos k, ∑ i : Fin 7, f (Fin.snoc p i) := by
  rw [← (Fin.snocEquiv fun _ => Fin 7).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem dot_succ {k : ℕ} (x y : Wd (k + 1)) :
    x ⬝ᵥ y = ∑ p : Pos k, inner x p ⬝ᵥ inner y p := by
  rw [dotProduct, sum_pos_succ]
  rfl

theorem init_snoc' {k : ℕ} (p : Pos k) (i : Fin 7) : Fin.init (Fin.snoc p i : Pos (k + 1)) = p :=
  Fin.init_snoc (α := fun _ => Fin 7) i p

theorem snoc_last' {k : ℕ} (p : Pos k) (i : Fin 7) :
    (Fin.snoc p i : Pos (k + 1)) (Fin.last k) = i :=
  Fin.snoc_last (α := fun _ => Fin 7) i p

theorem snoc_init_last {k : ℕ} (q : Pos (k + 1)) : Fin.snoc (Fin.init q) (q (Fin.last k)) = q :=
  Fin.snoc_init_self q

/-- **The pairing of two codewords is the product of their logical values.** -/
theorem dot_eq_lg : ∀ (k : ℕ) {x y : Wd k}, IsCw k x → IsCw k y → x ⬝ᵥ y = (lg k x && lg k y)
  | 0, x, y, _, _ => by
    rw [dotProduct, Finset.sum_eq_single root (fun b _ hb => absurd (pos_zero_eq b) hb)
      (fun h => absurd (mem_univ root) h)]
    simp only [lg]
    cases x root <;> cases y root <;> rfl
  | k + 1, x, y, hx, hy => by
    rw [dot_succ]
    have e : ∀ p, inner x p ⬝ᵥ inner y p = outer x p * outer y p := fun p => by
      rw [MTower.dot_eq_of_syn (hx.1 p) (hy.1 p)]
      rfl
    simp only [e]
    exact dot_eq_lg k hx.2 hy.2

/-! ### The faults and their level map -/

/-- The faulty positions inside the innermost block `p`. -/
def faults {k : ℕ} (Φ : Finset (Pos (k + 1))) (p : Pos k) : Finset (Fin 7) :=
  univ.filter fun i => Fin.snoc p i ∈ Φ

theorem mem_faults {k : ℕ} {Φ : Finset (Pos (k + 1))} {p : Pos k} {i : Fin 7} :
    i ∈ faults Φ p ↔ Fin.snoc p i ∈ Φ := by
  simp [faults]

/-- **The level map of the faults**: a block is bad if at least two of its sub-blocks are. -/
def badStep {k : ℕ} (Φ : Finset (Pos (k + 1))) : Finset (Pos k) :=
  univ.filter fun p => 2 ≤ (faults Φ p).card

/-- **The top-level bad set** of a fault set of a level-`k` block. -/
def badTop : (k : ℕ) → Finset (Pos k) → Finset (Pos 0)
  | 0, Φ => Φ
  | k + 1, Φ => badTop k (badStep Φ)

theorem badStep_empty {k : ℕ} : badStep (∅ : Finset (Pos (k + 1))) = ∅ := by
  ext p
  simp [badStep, faults]

theorem badTop_empty : ∀ k : ℕ, badTop k (∅ : Finset (Pos k)) = ∅
  | 0 => rfl
  | k + 1 => by
    simp only [badTop]
    rw [badStep_empty]
    exact badTop_empty k

theorem card_faults_le {k : ℕ} {Φ : Finset (Pos (k + 1))} {p : Pos k} (hp : p ∉ badStep Φ) :
    (faults Φ p).card ≤ 1 := by
  simp only [badStep, mem_filter, mem_univ, true_and, not_le] at hp
  omega

/-! ### Lifting a word by Fano lines -/

/-- **The lift of a level-`k` word**: the Fano line `c p` in the innermost block `p` if `w p`. -/
def lift {k : ℕ} (w : Wd k) (c : Pos k → Fin 7) : Wd (k + 1) :=
  fun q => w (Fin.init q) && line (c (Fin.init q)) (q (Fin.last k))

theorem lift_snoc {k : ℕ} (w : Wd k) (c : Pos k → Fin 7) (p : Pos k) (i : Fin 7) :
    lift w c (Fin.snoc p i) = (w p && line (c p) i) := by
  simp only [lift, init_snoc', snoc_last']

theorem inner_lift {k : ℕ} (w : Wd k) (c : Pos k → Fin 7) (p : Pos k) :
    inner (lift w c) p = fun i => w p && line (c p) i := by
  funext i
  exact lift_snoc w c p i

theorem syn_and_line (b : Bool) (c : Fin 7) : syn (fun i => b && line c i) = 0 := by
  cases b
  · exact syn_zero
  · exact (line_exact c).1

theorem par_and_line (b : Bool) (c : Fin 7) : par (fun i => b && line c i) = b := by
  cases b
  · exact par_zero
  · exact (line_exact c).2

theorem outer_lift {k : ℕ} (w : Wd k) (c : Pos k → Fin 7) : outer (lift w c) = w := by
  funext p
  rw [outer, inner_lift, par_and_line]

theorem isCw_lift {k : ℕ} {w : Wd k} (hw : IsCw k w) (c : Pos k → Fin 7) :
    IsCw (k + 1) (lift w c) :=
  ⟨fun p => by rw [inner_lift]; exact syn_and_line _ _, by rw [outer_lift]; exact hw⟩

theorem lg_lift {k : ℕ} (w : Wd k) (c : Pos k → Fin 7) : lg (k + 1) (lift w c) = lg k w := by
  simp only [lg]
  rw [outer_lift]

/-- A lift by lines avoiding the faults of the good innermost blocks avoids the faults. -/
theorem lift_avoid {k : ℕ} {w : Wd k} {c : Pos k → Fin 7} {Φ : Finset (Pos (k + 1))}
    (hc : ∀ p, w p = true → ∀ i ∈ faults Φ p, line (c p) i = false) (q : Pos (k + 1))
    (hq : lift w c q = true) : q ∉ Φ := by
  rw [← snoc_init_last q] at hq ⊢
  rw [lift_snoc] at hq
  simp only [Bool.and_eq_true] at hq
  intro hΦ
  have := hc _ hq.1 (q (Fin.last k)) (mem_faults.mpr hΦ)
  rw [this] at hq
  exact Bool.false_ne_true hq.2

/-! ### Logical representatives avoiding two good fault sets -/

theorem exists_line_avoid_faults {k : ℕ} {Φ Φ' : Finset (Pos (k + 1))} {p : Pos k}
    (hp : p ∉ badStep Φ) (hp' : p ∉ badStep Φ') :
    ∃ c : Fin 7, ∀ i ∈ faults Φ p ∪ faults Φ' p, line c i = false :=
  exists_line_avoid_two _ ((card_union_le _ _).trans (by
    have := card_faults_le hp
    have := card_faults_le hp'
    omega))

/-- **A logical representative avoiding two good fault sets.** -/
theorem exists_rep : ∀ (k : ℕ) (Φ Φ' : Finset (Pos k)), badTop k Φ = ∅ → badTop k Φ' = ∅ →
    ∃ u : Wd k, IsCw k u ∧ lg k u = true ∧ ∀ p, u p = true → p ∉ Φ ∧ p ∉ Φ'
  | 0, Φ, Φ', h, h' => by
    simp only [badTop] at h h'
    subst h h'
    exact ⟨fun _ => true, trivial, rfl, fun p _ => ⟨Finset.notMem_empty p, Finset.notMem_empty p⟩⟩
  | k + 1, Φ, Φ', h, h' => by
    obtain ⟨u, hu, hlg, hav⟩ := exists_rep k (badStep Φ) (badStep Φ') h h'
    classical
    let c : Pos k → Fin 7 := fun p =>
      if hp : p ∉ badStep Φ ∧ p ∉ badStep Φ' then
        Classical.choose (exists_line_avoid_faults hp.1 hp.2) else 0
    have hc : ∀ p, u p = true → ∀ i ∈ faults Φ p ∪ faults Φ' p, line (c p) i = false := by
      intro p hp i hi
      have hp' := hav p hp
      simp only [c, hp'.1, hp'.2, not_false_eq_true, and_self, ↓reduceDIte]
      exact Classical.choose_spec (exists_line_avoid_faults hp'.1 hp'.2) i hi
    refine ⟨lift u c, isCw_lift hu c, by rw [lg_lift, hlg], fun q hq => ⟨?_, ?_⟩⟩
    · exact lift_avoid (fun p hp i hi => hc p hp i (mem_union_left _ hi)) q hq
    · exact lift_avoid (fun p hp i hi => hc p hp i (mem_union_right _ hi)) q hq

/-! ### Decoding by duality -/

/-- **One Hamming block decoded by duality**: if `v` pairs equally with all Fano lines avoiding
the position `i`, its decoded value is that pairing. -/
theorem dec_eq_dot_line : ∀ (v : W7) (i c : Fin 7), line c i = false →
    (∀ k, line k i = false → v ⬝ᵥ line k = v ⬝ᵥ line c) → dec v = v ⬝ᵥ line c := by
  decide +kernel

/-- **The dual constraints**: `s` pairs with every codeword avoiding `Φ` as `σ ∧ lg w`. -/
def Dual (k : ℕ) (Φ : Finset (Pos k)) (s : Wd k) (σ : Bool) : Prop :=
  ∀ w : Wd k, IsCw k w → (∀ p, w p = true → p ∉ Φ) → s ⬝ᵥ w = (σ && lg k w)

/-- The word supported on the innermost block `p`, with the Hamming word `h` there. -/
def single {k : ℕ} (p : Pos k) (h : W7) : Wd (k + 1) :=
  fun q => if Fin.init q = p then h (q (Fin.last k)) else false

theorem inner_single {k : ℕ} (p p' : Pos k) (h : W7) :
    inner (single p h) p' = if p' = p then h else 0 := by
  funext i
  simp only [inner, single, init_snoc', snoc_last']
  split_ifs <;> rfl

theorem outer_single_of_par {k : ℕ} (p : Pos k) {h : W7} (hh : par h = false) :
    outer (single p h) = 0 := by
  funext p'
  simp only [outer, inner_single]
  split_ifs
  · exact hh
  · rfl

theorem dot_single {k : ℕ} (s : Wd (k + 1)) (p : Pos k) (h : W7) :
    s ⬝ᵥ single p h = inner s p ⬝ᵥ h := by
  rw [dot_succ, Finset.sum_eq_single p]
  · rw [inner_single]
    simp
  · intro p' _ hp'
    rw [inner_single]
    simp [hp']
  · simp

/-- The pairings of a good innermost block with the lines avoiding its faults agree. -/
theorem dot_line_eq {k : ℕ} {Φ : Finset (Pos (k + 1))} {s : Wd (k + 1)} {σ : Bool}
    (hD : Dual (k + 1) Φ s σ) (p : Pos k) {a b : Fin 7}
    (ha : ∀ i ∈ faults Φ p, line a i = false) (hb : ∀ i ∈ faults Φ p, line b i = false) :
    inner s p ⬝ᵥ line a = inner s p ⬝ᵥ line b := by
  have hpar : par (line a + line b) = false := by
    rw [par_add, (line_exact a).2, (line_exact b).2]
    rfl
  have hcw : IsCw (k + 1) (single p (line a + line b)) :=
    ⟨fun p' => by
      rw [inner_single]
      split_ifs
      · rw [syn_add, (line_exact a).1, (line_exact b).1, add_zero]
      · exact syn_zero,
     by rw [outer_single_of_par p hpar]; exact isCw_zero k⟩
  have hav : ∀ q, single p (line a + line b) q = true → q ∉ Φ := by
    intro q hq hΦ
    rw [← snoc_init_last q] at hq hΦ
    simp only [single, init_snoc', snoc_last'] at hq
    split_ifs at hq with hp
    · subst hp
      have hi : q (Fin.last k) ∈ faults Φ (Fin.init q) := mem_faults.mpr hΦ
      rw [Pi.add_apply, ha _ hi, hb _ hi] at hq
      exact Bool.false_ne_true hq
  have h := hD _ hcw hav
  rw [dot_single, dotProduct_add] at h
  simp only [lg] at h
  rw [outer_single_of_par p hpar, lg_zero, Bool.and_false] at h
  revert h
  cases inner s p ⬝ᵥ line a <;> cases inner s p ⬝ᵥ line b <;> decide

/-- **A good innermost block decodes to its pairing with a line avoiding its faults.** -/
theorem exists_line_dec {k : ℕ} {Φ : Finset (Pos (k + 1))} {s : Wd (k + 1)} {σ : Bool}
    (hD : Dual (k + 1) Φ s σ) {p : Pos k} (hp : p ∉ badStep Φ) :
    ∃ c : Fin 7, (∀ i ∈ faults Φ p, line c i = false) ∧ dec (inner s p) = inner s p ⬝ᵥ line c := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, faults Φ p ⊆ {i₀} := by
    rcases (card_le_one_iff_subset_singleton).mp (card_faults_le hp) with ⟨i₀, h⟩
    exact ⟨i₀, h⟩
  obtain ⟨c, hc⟩ := exists_line_avoid_two {i₀} (by simp)
  have hc' : line c i₀ = false := hc i₀ (mem_singleton_self _)
  refine ⟨c, fun i hi => by rw [mem_singleton.mp (hi₀ hi)]; exact hc', ?_⟩
  refine dec_eq_dot_line _ i₀ c hc' fun k hk => ?_
  exact dot_line_eq hD p (fun i hi => by rw [mem_singleton.mp (hi₀ hi)]; exact hk)
    (fun i hi => by rw [mem_singleton.mp (hi₀ hi)]; exact hc')

/-- **Decoding by duality** (Lemma 14.5 for the readout of one block, in dual form). -/
theorem decW_of_dual : ∀ (k : ℕ) {Φ : Finset (Pos k)} {s : Wd k} {σ : Bool},
    badTop k Φ = ∅ → Dual k Φ s σ → decW k s = σ
  | 0, Φ, s, σ, h, hD => by
    simp only [badTop] at h
    subst h
    have := hD (fun _ => true) trivial (fun p _ => Finset.notMem_empty p)
    rw [dotProduct, Finset.sum_eq_single root (fun b _ hb => absurd (pos_zero_eq b) hb)
      (fun h => absurd (mem_univ root) h)] at this
    simp only [lg, Bool.and_true] at this
    simp only [decW]
    rw [← this]
    cases s root <;> rfl
  | k + 1, Φ, s, σ, h, hD => by
    simp only [decW]
    refine decW_of_dual k h fun w hw hav => ?_
    classical
    let c : Pos k → Fin 7 := fun p =>
      if hp : p ∉ badStep Φ then Classical.choose (exists_line_dec hD hp) else 0
    have hc : ∀ p, w p = true → (∀ i ∈ faults Φ p, line (c p) i = false) ∧
        dec (inner s p) = inner s p ⬝ᵥ line (c p) := by
      intro p hp
      have hp' := hav p hp
      simp only [c, hp', not_false_eq_true, ↓reduceDIte]
      exact Classical.choose_spec (exists_line_dec hD hp')
    have hl := hD (lift w c) (isCw_lift hw c) (lift_avoid fun p hp => (hc p hp).1)
    rw [lg_lift] at hl
    rw [← hl, dot_succ, dotProduct]
    refine sum_congr rfl fun p _ => ?_
    rw [inner_lift]
    simp only [dstep]
    cases hwp : w p
    · simp [dotProduct]
    · rw [(hc p hwp).2]
      simp [dotProduct]

/-! ### The number of codewords -/

/-- The level-`k` codewords of logical value `b`. -/
def cws (k : ℕ) (b : Bool) : Finset (Wd k) := univ.filter fun x => IsCw k x ∧ lg k x = b

/-- **The codewords of the two logical values are equally many**, and there is at least one. -/
theorem card_lg_eq (k : ℕ) (b : Bool) : (cws k b).card = (cws k false).card := by
  cases b
  · rfl
  obtain ⟨u, hu, hlg, -⟩ := exists_rep k ∅ ∅ (badTop_empty k) (badTop_empty k)
  refine card_bij (fun x _ => x + u) (fun x hx => ?_) (fun x _ y _ h => add_right_cancel h)
    (fun y hy => ⟨y + u, ?_, ?_⟩)
  · simp only [cws, mem_filter, mem_univ, true_and] at hx ⊢
    refine ⟨isCw_add k hx.1 hu, ?_⟩
    rw [lg_add, hx.2, hlg]
    rfl
  · simp only [cws, mem_filter, mem_univ, true_and] at hy ⊢
    refine ⟨isCw_add k hy.1 hu, ?_⟩
    rw [lg_add, hy.2, hlg]
    rfl
  · rw [add_assoc, ← two_nsmul, two_nsmul]
    funext p
    simp only [Pi.add_apply]
    cases y p <;> cases u p <;> rfl

theorem card_cws_pos (k : ℕ) : 0 < (cws k false).card :=
  card_pos.mpr ⟨0, by simp [cws, isCw_zero, lg_zero]⟩

end QRead

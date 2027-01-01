/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Batteries.Data.Nat.Lemmas
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryDetect
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryRetry
import FTQCLean.FT.NearestNeighbor.LineMagic.SlotCover

/-!
# Repeated attempts to distill a magic state under local stochastic noise

An attempt at distillation that detects bad inputs is repeated until it accepts, at most `M` times
(`BS5Fac.FCirc.tries`). Under local stochastic noise with the rates `y` and `a` of bad states `|Y⟩`
and `|A⟩`, a bad output needs an undetected odd word on the bad positions of the first accepted
attempt and a bad position in each attempt before it, so the noise of the accepted attempt is not
conditioned on its acceptance. An undetected odd word contains one of `7` words of weight three for
the seven inputs of an attempt at `|Y⟩`, and one of `35` words of weight three and `168` words of
weight five for the fifteen positions of an attempt at `|A⟩`.

## Main definitions

* `BS5Fac.FCirc.tries T q M`: at most `M` attempts.
* `BS5Fac.FCirc.Supplies p k G o v`: the circuit `G` makes a magic state of the kind `k` which is
  bad with the weight `v`.

## Main statements

* `BS5Fac.setCov_undetected_three`, `BS5Fac.setCov_undetected_four`: the weights of the undetected
  odd words.
* `BS5Fac.FCirc.supplies_tries_y`, `BS5Fac.FCirc.supplies_tries_a`: the rates after the attempts.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.4; P. Aliferis and J. Preskill, *Fault-tolerant quantum computation
against biased noise*, arXiv:0710.1301, Section V.
-/

open Finset
open scoped ENNReal
open WeightedCover

namespace BS5Fac

/-! ### The undetected odd words -/

/-- The positions of the binary digits `1` of `w`. -/
def digits (n w : ℕ) : Finset (Fin n) := univ.filter fun i => w.testBit i

/-- The words of weight three and zero syndrome, for `n` positions. -/
def words3 (n : ℕ) : List ℕ :=
  (List.range (n + 1)).flatMap fun a => (List.range a).flatMap fun b =>
    if b ≠ 0 ∧ a ^^^ b < b then [2 ^ (a - 1) + 2 ^ (b - 1) + 2 ^ ((a ^^^ b) - 1)] else []

/-- The words of weight five and zero syndrome, for `n` positions. -/
def words5 (n : ℕ) : List ℕ :=
  (List.range (n + 1)).flatMap fun a => (List.range a).flatMap fun b =>
    (List.range b).flatMap fun c => (List.range c).flatMap fun d =>
      if d ≠ 0 ∧ a ^^^ b ^^^ c ^^^ d ≠ 0 ∧ a ^^^ b ^^^ c ^^^ d < d then
        [2 ^ (a - 1) + 2 ^ (b - 1) + 2 ^ (c - 1) + 2 ^ (d - 1) + 2 ^ ((a ^^^ b ^^^ c ^^^ d) - 1)]
      else []

/-- **An undetected odd word of length seven contains one of weight three.** -/
theorem exists_word3_of_syn : ∀ p : Fin 7 → Bool, syn 3 p = false → par p = true →
    ∃ w ∈ words3 7, ∀ i : Fin 7, w.testBit i = true → p i = true := by
  decide +kernel

/-- The parity of the sixteen lowest binary digits. -/
def parity16 (m : ℕ) : Bool :=
  let a := m ^^^ (m >>> 8)
  let b := a ^^^ (a >>> 4)
  let c := b ^^^ (b >>> 2)
  (c ^^^ (c >>> 1)).testBit 0

/-- All numbers with `k` binary digits satisfy `P`. -/
def allDigits : ℕ → (ℕ → Bool) → Bool
  | 0, P => P 0
  | k + 1, P => allDigits k (fun m => P (2 * m)) && allDigits k fun m => P (2 * m + 1)

theorem of_allDigits : ∀ (k : ℕ) (P : ℕ → Bool), allDigits k P = true → ∀ m < 2 ^ k, P m = true
  | 0, P, h, m, hm => by
    obtain rfl : m = 0 := by simpa using hm
    exact h
  | k + 1, P, h, m, hm => by
    rw [allDigits, Bool.and_eq_true] at h
    have h1 : m / 2 < 2 ^ k := by rw [pow_succ] at hm; omega
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h0
    · have := of_allDigits k _ h.1 _ h1
      rwa [show 2 * (m / 2) = m by omega] at this
    · have := of_allDigits k _ h.2 _ h1
      rwa [show 2 * (m / 2) + 1 = m by omega] at this

/-- A word of fifteen positions whose parity is odd and whose four syndrome bits vanish contains
one of the words of weight three or five. -/
def checkWord (m : ℕ) : Bool :=
  !parity16 m || parity16 (m &&& 21845) || parity16 (m &&& 26214) || parity16 (m &&& 30840) ||
    parity16 (m &&& 32640) || (words3 15 ++ words5 15).any fun w => w &&& m == w

theorem checkWord_all : allDigits 15 checkWord = true := by decide +kernel

theorem parity16_ofBits (p : Fin 15 → Bool) : parity16 (Nat.ofBits p) = par p := by
  apply F2.ofBool_injective
  rw [YRound.bf_par]
  simp only [parity16, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_ofBits,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, F2.ofBool_xor, F2.ofBool_false, add_zero,
    Nat.lt_irrefl, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.succ]
  ring!

/-- The digits selected by a mask. -/
theorem ofBits_and_ofBits {n : ℕ} (p g : Fin n → Bool) :
    Nat.ofBits p &&& Nat.ofBits g = Nat.ofBits fun i => g i && p i := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases h : i < n
  · simp [Nat.testBit_ofBits_lt, h, Bool.and_comm]
  · simp [Nat.testBit_ofBits_ge, not_lt.mp h]

/-- **An undetected odd word of length fifteen contains one of weight three or five.** -/
theorem exists_word35_of_syn (p : Fin 15 → Bool) (hs : syn 4 p = false) (hp : par p = true) :
    ∃ w ∈ words3 15 ++ words5 15, ∀ i : Fin 15, w.testBit i = true → p i = true := by
  have hm := of_allDigits 15 checkWord checkWord_all _ (Nat.ofBits_lt_two_pow p)
  have hg : ∀ j : Fin 4, parity16 (Nat.ofBits p &&& Nat.ofBits (gen (n := 15) j)) = false :=
    fun j => by
      rw [ofBits_and_ofBits, parity16_ofBits]
      simp only [syn, decide_eq_false_iff_not, not_exists, Bool.not_eq_true] at hs
      exact hs j
  have h0 : parity16 (Nat.ofBits p &&& 21845) = false := hg 0
  have h1 : parity16 (Nat.ofBits p &&& 26214) = false := hg 1
  have h2 : parity16 (Nat.ofBits p &&& 30840) = false := hg 2
  have h3 : parity16 (Nat.ofBits p &&& 32640) = false := hg 3
  rw [checkWord, parity16_ofBits, hp, h0, h1, h2, h3] at hm
  simp only [Bool.not_true, Bool.or_false, Bool.false_or, List.any_eq_true, beq_iff_eq] at hm
  obtain ⟨w, hw, h⟩ := hm
  refine ⟨w, hw, fun i hi => ?_⟩
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hi
  simpa [Nat.testBit_ofBits_lt] using hi.2

/-- The total weight of a list of words of the same weight. -/
theorem sum_map_prod_digits {n c : ℕ} (l : List ℕ) (h : ∀ w ∈ l, #(digits n w) = c) (q : ℝ≥0∞) :
    (l.map fun w => ∏ _a ∈ digits n w, q).sum = l.length * q ^ c := by
  rw [List.map_congr_left (g := fun _ => q ^ c) fun w hw => by rw [prod_const, h w hw],
    List.map_const', List.sum_replicate, nsmul_eq_mul]

/-- **The weight of the undetected odd words of length seven.** -/
theorem setCov_undetected_three (q : ℝ≥0∞) :
    SetCov (fun _ : Fin 7 => q) (Undetected 3) (7 * q ^ 3) := by
  have h := SetCov.of_list (p := fun _ : Fin 7 => q) (E := Undetected 3) (words3 7) (digits 7)
    fun B ⟨p, hs, hp, hB⟩ => by
      obtain ⟨w, hw, h⟩ := exists_word3_of_syn p hs hp
      exact ⟨w, hw, fun i hi => hB i (h i (mem_filter.mp hi).2)⟩
  rw [sum_map_prod_digits (c := 3) _ (by decide +kernel)] at h
  exact h

/-- **The weight of the undetected odd words of length fifteen.** -/
theorem setCov_undetected_four (q : ℝ≥0∞) :
    SetCov (fun _ : Fin 15 => q) (Undetected 4) (35 * q ^ 3 + 168 * q ^ 5) := by
  have h := SetCov.of_list (p := fun _ : Fin 15 => q) (E := Undetected 4)
    (words3 15 ++ words5 15) (digits 15) fun B ⟨p, hs, hp, hB⟩ => by
      obtain ⟨w, hw, h⟩ := exists_word35_of_syn p hs hp
      exact ⟨w, hw, fun i hi => hB i (h i (mem_filter.mp hi).2)⟩
  have h3 : (words3 15).length = 35 := by decide +kernel
  have h5 : (words5 15).length = 168 := by decide +kernel
  rw [List.map_append, List.sum_append, sum_map_prod_digits (c := 3) _ (by decide +kernel),
    sum_map_prod_digits (c := 5) _ (by decide +kernel), h3, h5] at h
  exact_mod_cast h

/-! ### The bad positions of an attempt -/

/-- The rates of a position of an attempt at `|A⟩`: one of its two inputs is bad. -/
theorem setCov_subset_aBad (p : Fin 15 ⊕ Fin 15 → ℝ≥0∞) {q : ℝ≥0∞}
    (hq : ∀ i, p (.inl i) + p (.inr i) ≤ q) (W : Finset (Fin 15)) :
    SetCov p (fun B => W ⊆ FCirc.aBad B) (∏ _i ∈ W, q) := by
  have h := SetCov.forall_mem (p := p) (β := fun _ : Fin 15 => Bool)
    (fun i b => if b then .inr i else .inl i) (fun i a b => by cases a <;> cases b <;> simp)
    (fun i j a b => by cases a <;> cases b <;> simp) (E := fun _ B => B.Nonempty)
    (v := fun i => p (.inl i) + p (.inr i)) (fun i => SetCov.nonempty.mono (fun _ h => h)
      (by simp [add_comm])) W
  refine h.mono (fun B hB i hi => ?_) (prod_le_prod₀ (fun _ _ => bot_le) fun i _ => hq i)
  rcases FCirc.mem_aBad.mp (hB hi) with h | h
  · exact ⟨false, mem_pull.mpr h⟩
  · exact ⟨true, mem_pull.mpr h⟩

namespace FCirc

variable {T : FCirc (Bool × Bool)} {q : T.Q}

/-! ### At most `M` attempts -/

/-- **At most `M` attempts**: the attempt `T` is repeated until it accepts. -/
def tries (T : FCirc (Bool × Bool)) (q : T.Q) : ℕ → Σ G : FCirc (Bool × Bool), G.Q
  | 0 => ⟨empty, ()⟩
  | M + 1 => ⟨orElse (tries T q M).1 T (tries T q M).2 q, .inl (tries T q M).2⟩

/-- The rates of the slots of a circuit, from the rates of the two kinds. -/
abbrev slotRates (p : Bool → ℝ≥0∞) {Out : Type} (F : FCirc Out) : F.S → ℝ≥0∞ := p ∘ F.kind

section Two

variable {G : FCirc (Bool × Bool)} {o : G.Q} {p : Bool → ℝ≥0∞} {v v' : ℝ≥0∞}

/-- An event of the bad slots of the first of two attempts. -/
theorem setCov_restG {E : Finset G.S → Prop} (h : SetCov (slotRates p G) E v) :
    SetCov (slotRates p (orElse G T o q)) (fun B => E (restG B)) v := by
  have e : slotRates p (orElse G T o q) ∘ slotG G T = slotRates p G :=
    funext fun s => by rcases s with s | s <;> rfl
  exact SetCov.comp_pull (g := slotG G T) (Sum.map_injective.mpr ⟨Sum.inl_injective,
    Sum.inl_injective⟩) (e ▸ h)

/-- Events of the bad slots of two attempts have the product of the weights. -/
theorem setCov_restG_restT {E : Finset G.S → Prop} {E' : Finset T.S → Prop}
    (h : SetCov (slotRates p G) E v) (h' : SetCov (slotRates p T) E' v') :
    SetCov (slotRates p (orElse G T o q)) (fun B => E (restG B) ∧ E' (restT B)) (v * v') := by
  have e : slotRates p (orElse G T o q) ∘ slotG G T = slotRates p G :=
    funext fun s => by rcases s with s | s <;> rfl
  have e' : slotRates p (orElse G T o q) ∘ slotT G T = slotRates p T :=
    funext fun s => by rcases s with s | s <;> rfl
  exact SetCov.and (g₁ := slotG G T) (g₂ := slotT G T)
    (Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩)
    (Sum.map_injective.mpr ⟨Sum.inr_injective, Sum.inr_injective⟩)
    (fun a b => by rcases a with a | a <;> rcases b with b | b <;> simp [slotG, slotT])
    (e ▸ h) (e' ▸ h')

end Two

/-- **Repeated attempts under local stochastic noise.** If an attempt accepts a bad output with the
weight `β` and rejects with the weight `ρ`, then `M` attempts accept a bad output with the weight
`∑ i < M, ρ ^ i * β` and reject with the weight `ρ ^ M`. -/
theorem exists_tries {k : Bool} {z : Prop} {bad rej : Finset T.S → Prop} (hW : T.WF)
    (hR : T.Ready q) (hM : T.Makes q k z bad rej) {p : Bool → ℝ≥0∞} {β ρ : ℝ≥0∞}
    (hb : SetCov (slotRates p T) bad β) (hr : SetCov (slotRates p T) rej ρ) : ∀ M : ℕ,
    (tries T q M).1.WF ∧ (tries T q M).1.Ready (tries T q M).2 ∧
      ∃ bad' rej' : Finset (tries T q M).1.S → Prop,
        (tries T q M).1.Makes (tries T q M).2 k True bad' rej' ∧
        SetCov (slotRates p (tries T q M).1) bad' (∑ i ∈ range M, ρ ^ i * β) ∧
        SetCov (slotRates p (tries T q M).1) rej' (ρ ^ M)
  | 0 => ⟨wf_empty, ready_empty, fun _ => False, fun _ => True, makes_empty k _,
      SetCov.false, by simpa using SetCov.one⟩
  | M + 1 => by
    obtain ⟨h1, h2, bad', rej', h3, h4, h5⟩ := exists_tries hW hR hM hb hr M
    refine ⟨h1.orElse hW h2 hR, ready_orElse _ _ _ _, _, _, h3.orElse hM, ?_, ?_⟩
    · exact ((setCov_restG h4).or (setCov_restG_restT h5 hb)).mono (fun _ h => h)
        (by rw [sum_range_succ])
    · exact (setCov_restG_restT h5 hr).mono (fun _ h => h) (by rw [pow_succ])

/-! ### Circuits that supply magic states -/

/-- **The circuit `G` supplies a magic state of the kind `k`** on the qubit `o`, which is bad or
missing with the weight `v` when the states `|Y⟩` and `|A⟩` on its slots are bad with the rates
`p false` and `p true`. -/
def Supplies (p : Bool → ℝ≥0∞) (k : Bool) (G : FCirc (Bool × Bool)) (o : G.Q) (v : ℝ≥0∞) : Prop :=
  G.WF ∧ G.Ready o ∧ ∃ (z : Prop) (bad rej : Finset G.S → Prop), G.Makes o k z bad rej ∧
    SetCov (slotRates p G) (fun B => bad B ∨ rej B) v

theorem Supplies.mono {p : Bool → ℝ≥0∞} {k : Bool} {G : FCirc (Bool × Bool)} {o : G.Q}
    {v v' : ℝ≥0∞} (h : Supplies p k G o v) (hv : v ≤ v') : Supplies p k G o v' := by
  obtain ⟨h1, h2, z, bad, rej, h3, h4⟩ := h
  exact ⟨h1, h2, z, bad, rej, h3, h4.mono (fun _ h => h) hv⟩

/-- **At most `M` attempts at `|Y⟩`**, from states `|Y⟩` of the rate `p false`. -/
theorem supplies_tries_y (p : Bool → ℝ≥0∞) (M : ℕ) :
    Supplies p false (tries yAttempt none M).1 (tries yAttempt none M).2
      (∑ i ∈ range M, (7 * p false) ^ i * (7 * p false ^ 3) + (7 * p false) ^ M) := by
  have e : slotRates p yAttempt ∘ Sum.inl = fun _ : Fin 7 => p false := rfl
  have hb : SetCov (slotRates p yAttempt) (fun B => Undetected 3 (yBad B)) (7 * p false ^ 3) :=
    SetCov.comp_pull (g := (Sum.inl : Fin 7 → Fin 7 ⊕ Empty)) Sum.inl_injective
      (e ▸ setCov_undetected_three (p false))
  have hr : SetCov (slotRates p yAttempt) (fun B => (yBad B).Nonempty) (7 * p false) :=
    SetCov.comp_pull (g := (Sum.inl : Fin 7 → Fin 7 ⊕ Empty)) Sum.inl_injective
      (e ▸ SetCov.nonempty.mono (fun _ h => h) (by simp))
  obtain ⟨h1, h2, bad, rej, h3, h4, h5⟩ :=
    exists_tries wf_yAttempt ready_yAttempt makes_yAttempt hb hr M
  exact ⟨h1, h2, True, bad, rej, h3, h4.or h5⟩

/-- **At most `M` attempts at `|A⟩`**, from states `|Y⟩` and `|A⟩` of the rates `p false` and
`p true` with the sum `η`. -/
theorem supplies_tries_a (p : Bool → ℝ≥0∞) {η : ℝ≥0∞} (hη : p false + p true ≤ η) (M : ℕ) :
    Supplies p true (tries aAttempt none M).1 (tries aAttempt none M).2
      (∑ i ∈ range M, (15 * η) ^ i * (35 * η ^ 3 + 168 * η ^ 5) + (15 * η) ^ M) := by
  have hc := setCov_subset_aBad (slotRates p aAttempt) (q := η) fun _ => hη
  have hb : SetCov (slotRates p aAttempt) (fun B => Undetected 4 (aBad B))
      (35 * η ^ 3 + 168 * η ^ 5) := SetCov.comap aBad hc (setCov_undetected_four η)
  have hr : SetCov (slotRates p aAttempt) (fun B => (aBad B).Nonempty) (15 * η) :=
    SetCov.comap aBad hc (SetCov.nonempty.mono (fun _ h => h) (by simp))
  obtain ⟨h1, h2, bad, rej, h3, h4, h5⟩ :=
    exists_tries wf_aAttempt ready_aAttempt makes_aAttempt hb hr M
  exact ⟨h1, h2, True, bad, rej, h3, h4.or h5⟩

/-! ### The slot itself -/

/-- **The circuit with one slot and no location**, whose output is the slot. -/
def pass (k : Bool) : FCirc (Bool × Bool) where
  Q := Unit
  L := Empty
  Y := {_u : Unit // k = false}
  A := {_u : Unit // k = true}
  prog := []
  nodup := List.nodup_nil
  complete l := l.elim
  sq _ := ()
  sq_inj := by
    rintro (⟨⟨⟩, h⟩ | ⟨⟨⟩, h⟩) (⟨⟨⟩, h'⟩ | ⟨⟨⟩, h'⟩) _
    · rfl
    · exact (Bool.false_ne_true (h.symm.trans h')).elim
    · exact (Bool.false_ne_true (h'.symm.trans h)).elim
    · rfl
  bas _ _ l := l.elim
  rk _ := 0
  ro f _ := (if h : k = false then f (.inl ⟨(), h⟩) else
    f (.inr ⟨(), by simpa using h⟩), true)

/-- The circuit without a location supplies the state of its slot. -/
theorem supplies_pass (p : Bool → ℝ≥0∞) (k : Bool) : Supplies p k (pass k) () (p k) := by
  obtain ⟨s, hs⟩ : ∃ s : (pass k).S, ∀ s', s' = s := by
    cases k
    · exact ⟨.inl ⟨(), rfl⟩, by
        rintro (⟨⟨⟩, h⟩ | ⟨⟨⟩, h⟩)
        · rfl
        · exact (Bool.false_ne_true h).elim⟩
    · exact ⟨.inr ⟨(), rfl⟩, by
        rintro (⟨⟨⟩, h⟩ | ⟨⟨⟩, h⟩)
        · exact (Bool.false_ne_true h.symm).elim
        · rfl⟩
  have hk : (pass k).kind s = k := by
    rcases s with ⟨⟨⟩, h⟩ | ⟨⟨⟩, h⟩
    · exact h.symm
    · exact h.symm
  have hro : ∀ f r, (pass k).ro f r = (f s, true) := fun f r => by
    cases k
    · exact Prod.ext (congrArg f (hs _)) rfl
    · exact Prod.ext (congrArg f (hs _)) rfl
  refine ⟨⟨List.Pairwise.nil, fun _ _ _ l => l.elim, fun q hq => absurd ⟨s, rfl⟩ hq⟩,
    .inl ⟨s, rfl⟩, False, fun B => s ∈ B, fun _ => False, fun f w m => ?_, ?_⟩
  · refine ⟨w s, fun _ => 1, fun _ _ => rfl, funext fun σ => ?_, fun h => h.elim,
      fun B hB => ⟨fun _ hb => ⟨1, ?_⟩, fun h => absurd h (by rw [hro]; simp)⟩⟩
    · have h1 : (pass k).branch f w m = (pass k).inVec w := Matrix.one_mulVec _
      rw [h1, inVec_of_zero _ _ _ fun q hq => absurd ⟨s, rfl⟩ hq,
        Fintype.prod_eq_single s fun s' h => absurd (hs s') h, mul_one]
      rfl
    · rw [hro, hB s hb, hk, one_smul]
  · refine (SetCov.mem s).mono (fun B hB => by simpa using hB) ?_
    exact le_of_eq (congrArg p hk)

end FCirc

end BS5Fac

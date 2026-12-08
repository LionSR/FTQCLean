/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BitThreshold
import FTQCLean.FT.Tower.QuantumThreshold

/-!
# Delayed measurements: no feedback in the Steane tower, and level-by-level encoding

# Delayed measurements: no feedback in the Steane tower, and level-by-level encoding

Gottesman's Section 15.3.2 handles slow measurements in two steps. First, Clifford circuits
simulated with the Steane code never need a gate conditioned on a measurement outcome, since
the corrections are tracked in the Pauli frame: "We perform the usual measurements as part of
each FT EC gadget, but continue on with the circuit without waiting for the result" (p. 289).
Second, magic states for injection are made at the top level directly, by non-fault-tolerant
level-by-level encoding with error correction after each level, whose accumulated error converges
(p. 291).

**No feedback** (`run_v_congr`, `tower_run_v_congr`). In the CSS circuit class of
`FTQCLean.FT.Tower.PauliCircuit` no location reads the record: the qubits of every run, at every
level of the Steane tower, are the same whatever the record holds, so the outcomes may arrive
with any delay and are combined with the Pauli frame only by the final readout; the
unconditional threshold `CSSTower.tower_statDist_le` (`p_th = 1 / 327645`) is therefore a
threshold theorem with arbitrarily slow measurements. Feedback does need the outcomes in time:
the bit circuit `BitTower.demo` computes `(1, 0, 1)`, but `(1, 1, 0)` if its classically
controlled gate cannot yet see the measurement (`demo_stale`).

**Level-by-level encoding** (`sum_decK_ne_le`, `increment_le`, `accumulated_le`). Words of the
`j`-level concatenated Steane code (`CW`, one picture of the Pauli frame) are decoded recursively
(`decK`). Encoding every qubit of a level-`j` word `b` by its own non-fault-tolerant encoder
gives a level-`j + 1` word in which a block with a fault-free encoder is an exact codeword of the
value of its qubit (`EncRel`). If `b` is an exact codeword of value `v` (the state after error
correction, in its frame) and the bad blocks form a good set (`Good`: at most one non-good
sub-block at every level, the formal form of "a single fault will only affect one level 1 block,
and will be fixed by the level 2 error correction"), the new word decodes to `v`
(`decK_of_encRel`). A set that is not good contains a minimal bad tree (`Wit`, `exists_wit`) of
`2 ^ j` blocks, and the weighted number of bad trees is at most `(21 q) ^ (2 ^ j) / 21`
(`sum_wit_le`, `21 = C(7, 2)`). With encoders of at most `A` locations under local stochastic
noise of rate `p₀`, a set `W` of blocks is all bad with probability at most `(A p₀) ^ |W|`
(`sum_badOf_superset_le`), so **the level `j + 1` adds a logical error of probability at most
`(21 A p₀) ^ (2 ^ j) / 21 ≤ c β ^ (j + 1)`**, `c = 1 / 21`, `β = 21 A p₀`; summed over all levels
the added error is at most `A p₀ / (1 - 21 A p₀)` for `21 A p₀ < 1`, independently of the
number of levels.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.2, pp. 289–291; Section 12.5.2 (Pauli frame), eq. (14.49).

## Main definitions

* `DelayedMeas.CW`, `DelayedMeas.decK`, `DelayedMeas.ExactK`, `DelayedMeas.Leaf`,
  `DelayedMeas.Good`, `DelayedMeas.EncRel`, `DelayedMeas.Wit`, `DelayedMeas.badOf`.
* `DelayedMeas.runStale`.

## Main statements

* `DelayedMeas.decK_of_encRel`, `DelayedMeas.exists_wit`, `DelayedMeas.sum_wit_le`,
  `DelayedMeas.sum_badOf_superset_le`, `DelayedMeas.sum_decK_ne_le`, `DelayedMeas.increment_le`,
  `DelayedMeas.sum_increment_le`, `DelayedMeas.accumulated_le`.
* `DelayedMeas.run_v_congr`, `DelayedMeas.tower_run_v_congr`, `DelayedMeas.demo_stale`.

## Restrictions (explicit)

* **The encoder and the error correction are modelled, not built.** That a fault-free encoder
  maps the error of its input qubit to the logical error of its block is the relation `EncRel`
  (true of any Clifford encoder in the Pauli frame, which is valid for non-stabilizer states such
  as magic states); the error correction after each level is taken to be ideal, so that the input
  of the next level is an exact codeword in its frame. Its failure probability (from the tower
  theorem, doubly exponentially small in the level) is a separate term, not included in
  `accumulated_le`.
* **One picture**: the words are the `X` (or the `Z`) part of the Pauli frame.
* **Magic state distillation and the injection gadget with a delayed conditional correction**
  are not formalized here (the circuit class of the Steane tower is CSS, without non-Clifford
  gates or classically controlled corrections).
-/

open Finset CSSTower

namespace DelayedMeas

/-! ### Concatenated words and recursive decoding -/

section Words

/-- The words of the `j`-level concatenated Steane code in one picture: a bit for `j = 0`, and
seven `j`-level words for `j + 1` (`7 ^ j` bits). -/
def CW : ℕ → Type
  | 0 => Bool
  | j + 1 => Fin 7 → CW j

/-- The `i`-th sub-block of a word of the level `j + 1`. -/
def sub {j : ℕ} (w : CW (j + 1)) (i : Fin 7) : CW j := (w : Fin 7 → CW j) i

/-- **Recursive decoding** of the concatenated code: decode the seven sub-blocks, then decode the
Steane word of their values (`CSSTower.dec`). -/
def decK : ∀ j, CW j → Bool
  | 0, b => (b : Bool)
  | j + 1, w => dec fun i => decK j (sub w i)

/-- A word of the level `j` is an exact codeword of logical value `v`: a Steane codeword of
value `v` whose positions are exact codewords of the sub-levels. -/
def ExactK : ∀ j, CW j → Bool → Prop
  | 0, b, v => (b : Bool) = v
  | j + 1, w, v => ∃ u : W7, Exact u v ∧ ∀ i, ExactK j (sub w i) (u i)

theorem decK_of_exactK : ∀ (j : ℕ) (w : CW j) (v : Bool), ExactK j w v → decK j w = v
  | 0, _, _, h => h
  | j + 1, w, v, ⟨u, hu, hw⟩ => by
    have : (fun i => decK j (sub w i)) = u := funext fun i => decK_of_exactK j _ _ (hw i)
    simp only [decK, this]
    exact hu.near

/-- The level-`1` blocks of a level-`j + 1` word (the qubits of the level-`j` word they encode):
`7 ^ j` of them. -/
def Leaf : ℕ → Type
  | 0 => Unit
  | j + 1 => Fin 7 × Leaf j

instance instFintypeLeaf : ∀ j, Fintype (Leaf j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j + 1 => letI := instFintypeLeaf j; inferInstanceAs (Fintype (Fin 7 × Leaf j))

instance instDecEqLeaf : ∀ j, DecidableEq (Leaf j)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | j + 1 => letI := instDecEqLeaf j; inferInstanceAs (DecidableEq (Fin 7 × Leaf j))

/-- The only leaf of the level `0`. -/
def leaf0 : Leaf 0 := ()

/-- The leaf `x` of the sub-block `i`. -/
def lpair {j : ℕ} (i : Fin 7) (x : Leaf j) : Leaf (j + 1) := ((i, x) : Fin 7 × Leaf j)

theorem lpair_injective {j : ℕ} (i : Fin 7) : Function.Injective (lpair (j := j) i) :=
  fun _ _ h => (Prod.mk.inj h).2

theorem lpair_ne {j : ℕ} {i i' : Fin 7} (h : i ≠ i') (x x' : Leaf j) : lpair i x ≠ lpair i' x' :=
  fun he => h (Prod.mk.inj he).1

/-- The bad leaves of the sub-block `i`. -/
def child {j : ℕ} (i : Fin 7) (B : Finset (Leaf (j + 1))) : Finset (Leaf j) :=
  univ.filter fun x => lpair i x ∈ B

/-- **The good sets of bad blocks** (the counting of Gottesman, Section 15.3.2, p. 291: "a single
fault will only affect one level 1 block, and will be fixed by the level 2 error correction"): a
single block is good when it is not bad; a block of the level `j + 1` is good when at most one
of its seven sub-blocks is not good. -/
def Good : ∀ j, Finset (Leaf j) → Prop
  | 0, B => leaf0 ∉ B
  | j + 1, B => ∀ i i', i ≠ i' → Good j (child i B) ∨ Good j (child i' B)

/-- **One more level of non-fault-tolerant encoding**: the level-`j` word `b` (the errors of the
qubits of the level-`j` state) becomes the level-`j + 1` word `w` by encoding every qubit `x`
into a Steane block; a block whose encoder is not bad (`x ∉ B`) carries an exact codeword of the
value of its qubit (a Clifford encoder without faults maps the error of its input to the logical
error of its output), a bad block anything. -/
def EncRel : ∀ j, Finset (Leaf j) → CW j → CW (j + 1) → Prop
  | 0, B, b, w => leaf0 ∉ B → Exact (w : W7) (b : Bool)
  | j + 1, B, b, w => ∀ i, EncRel j (child i B) (sub b i) (sub w i)

theorem sing_add_eq {d u : W7} {i₀ : Fin 7} (h : ∀ i, i ≠ i₀ → d i = u i) :
    d = u + sing i₀ (d i₀ + u i₀) := by
  funext i
  simp only [Pi.add_apply, sing]
  by_cases hi : i = i₀
  · subst hi; simp only [ite_true]
    cases d i <;> cases u i <;> rfl
  · simp only [hi, ite_false, h i hi]
    cases u i <;> rfl

/-- **The decoding lemma of level-by-level encoding**: if the level-`j` word is an exact codeword
of value `v` (the state after error correction, in its Pauli frame) and the bad blocks of the new
level form a good set, the new level-`j + 1` word decodes to `v`. -/
theorem decK_of_encRel : ∀ (j : ℕ) (B : Finset (Leaf j)) (b : CW j) (w : CW (j + 1)) (v : Bool),
    EncRel j B b w → Good j B → ExactK j b v → decK (j + 1) w = v
  | 0, B, b, w, v, hrel, hgood, hb => by
    have h := hrel hgood
    simp only [decK, sub]
    rw [show (fun i => (w : Fin 7 → Bool) i) = (w : W7) from rfl]
    exact (hb ▸ h).near
  | j + 1, B, b, w, v, hrel, hgood, ⟨u, hu, hb⟩ => by
    set d : W7 := fun i => decK (j + 1) (sub w i)
    have hgoodi : ∀ i, Good j (child i B) → d i = u i := fun i hg =>
      decK_of_encRel j _ _ _ _ (hrel i) hg (hb i)
    change dec d = v
    by_cases hall : ∀ i, Good j (child i B)
    · have : d = u := funext fun i => hgoodi i (hall i)
      rw [this]
      exact hu.near
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hother : ∀ i, i ≠ i₀ → d i = u i := fun i hi => by
        rcases hgood i i₀ hi with h | h
        · exact hgoodi i h
        · exact absurd h hi₀
      rw [sing_add_eq hother]
      exact hu.near_add_sing _ _

end Words

/-! ### Counting bad trees -/

section Counting

/-- The pairs `i < i'` of positions of a Steane block: `C(7, 2) = 21` of them. -/
def pairs : Finset (Fin 7 × Fin 7) := univ.filter fun p => p.1 < p.2

theorem card_pairs : pairs.card = 21 := by decide

/-- **The minimal bad trees**: for the level `0` the bad block itself; for the level `j + 1`, a
bad tree in each of two distinct sub-blocks. A set of bad blocks that is not good contains one
(`exists_wit`); a bad tree of the level `j` has `2 ^ j` blocks. -/
def Wit : ∀ j, Finset (Finset (Leaf j))
  | 0 => {{leaf0}}
  | j + 1 => pairs.biUnion fun p => (Wit j ×ˢ Wit j).image fun WW =>
      WW.1.map ⟨lpair p.1, lpair_injective _⟩ ∪ WW.2.map ⟨lpair p.2, lpair_injective _⟩

theorem exists_wit : ∀ (j : ℕ) (B : Finset (Leaf j)), ¬Good j B → ∃ W ∈ Wit j, W ⊆ B
  | 0, B, h => ⟨{leaf0}, mem_singleton_self _, by
      simpa [Good] using h⟩
  | j + 1, B, h => by
    simp only [Good, not_forall, not_or] at h
    obtain ⟨i, i', hii', hi, hi'⟩ := h
    have key : ∀ a b : Fin 7, a < b → ¬Good j (child a B) → ¬Good j (child b B) →
        ∃ W ∈ Wit (j + 1), W ⊆ B := by
      intro a b hab ha hb
      obtain ⟨W, hW, hWB⟩ := exists_wit j _ ha
      obtain ⟨W', hW', hW'B⟩ := exists_wit j _ hb
      refine ⟨W.map ⟨lpair a, lpair_injective _⟩ ∪ W'.map ⟨lpair b, lpair_injective _⟩, ?_, ?_⟩
      · simp only [Wit, mem_biUnion, mem_image, mem_product]
        exact ⟨(a, b), by simp [pairs, hab], (W, W'), ⟨hW, hW'⟩, rfl⟩
      · intro x hx
        simp only [mem_union, mem_map, Function.Embedding.coeFn_mk] at hx
        rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · have := hWB hy
          simpa [child] using this
        · have := hW'B hy
          simpa [child] using this
    rcases lt_or_gt_of_ne hii' with hlt | hlt
    · exact key i i' hlt hi hi'
    · exact key i' i hlt hi' hi

/-- **The number of bad trees, weighted**: `∑_{W} q ^ |W| ≤ (21 q) ^ (2 ^ j) / 21`, the doubly
exponential decrease of concatenated coding (Gottesman, eq. (14.49) with `A = 7` blocks and
`t = 1`). -/
theorem sum_wit_le {q : ℝ} (hq : 0 ≤ q) :
    ∀ j, ∑ W ∈ Wit j, q ^ W.card ≤ (21 * q) ^ (2 ^ j) / 21
  | 0 => by simp [Wit]
  | j + 1 => by
    have ih := sum_wit_le hq j
    have hS0 : 0 ≤ ∑ W ∈ Wit j, q ^ W.card := sum_nonneg fun W _ => pow_nonneg hq _
    calc ∑ W ∈ Wit (j + 1), q ^ W.card
        ≤ ∑ p ∈ pairs, ∑ W ∈ (Wit j ×ˢ Wit j).image (fun WW =>
            WW.1.map ⟨lpair p.1, lpair_injective _⟩ ∪ WW.2.map ⟨lpair p.2, lpair_injective _⟩),
            q ^ W.card :=
          sum_biUnion_le_sum_of_nonneg _ _ _ fun W => pow_nonneg hq _
      _ ≤ ∑ p ∈ pairs, ∑ WW ∈ Wit j ×ˢ Wit j, q ^ WW.1.card * q ^ WW.2.card := by
          refine sum_le_sum fun p hp => (sum_image_le_sum_of_nonneg _ _ _
            fun W => pow_nonneg hq _).trans (le_of_eq (sum_congr rfl fun WW _ => ?_))
          have hne : p.1 ≠ p.2 := ne_of_lt (by simpa [pairs] using hp)
          rw [card_union_of_disjoint, card_map, card_map, pow_add]
          rw [disjoint_left]
          intro x hx hx'
          simp only [mem_map, Function.Embedding.coeFn_mk] at hx hx'
          obtain ⟨y, -, rfl⟩ := hx
          obtain ⟨y', -, hy'⟩ := hx'
          exact lpair_ne hne y y' hy'.symm
      _ = 21 * (∑ W ∈ Wit j, q ^ W.card) ^ 2 := by
          rw [sum_const, card_pairs, sum_product, nsmul_eq_mul]
          simp only [← sum_mul_sum]
          push_cast
          ring
      _ ≤ 21 * ((21 * q) ^ (2 ^ j) / 21) ^ 2 := by gcongr
      _ = (21 * q) ^ (2 ^ (j + 1)) / 21 := by
          rw [show 2 ^ (j + 1) = 2 ^ j * 2 by ring, pow_mul]
          ring

end Counting

/-! ### The logical error added by one level of encoding -/

section Increment

variable {Loc : Type} [Fintype Loc] [DecidableEq Loc]

/-- The blocks whose encoder contains a faulty location. -/
def badOf {j : ℕ} (E : Leaf j → Finset Loc) (Φ : Finset Loc) : Finset (Leaf j) :=
  univ.filter fun x => (E x ∩ Φ).Nonempty

/-- Under local stochastic noise of rate at most `p₀`, every given set `W` of blocks, with
pairwise disjoint encoders of at most `A` locations each, is entirely bad with probability at
most `(A p₀) ^ |W|`. -/
theorem sum_badOf_superset_le {j : ℕ} {w : Finset Loc → ℝ} {p : Loc → ℝ}
    (hw : IsLocalStochastic w p) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hp : ∀ l, p l ≤ p₀)
    (E : Leaf j → Finset Loc)
    (hE : ∀ x x', x ≠ x' → Disjoint (E x) (E x')) {A : ℕ} (hA : ∀ x, (E x).card ≤ A)
    (W : Finset (Leaf j)) :
    ∑ Φ with W ⊆ badOf E Φ, w Φ ≤ (A * p₀) ^ W.card := by
  classical
  have h := hw.sum_le_prod_of_disjoint_witness W (fun x => (E x).image fun l => {l})
    (fun Φ => W ⊆ badOf E Φ) (fun Φ hΦ => by
      have hne : ∀ x ∈ W, (E x ∩ Φ).Nonempty := fun x hx => by
        have := hΦ hx
        simpa [badOf] using this
      refine ⟨fun x => if hx : x ∈ W then {(hne x hx).choose} else ∅, fun x hx => ?_,
        fun x hx x' hx' hxx' => ?_⟩
      · have hc := (hne x hx).choose_spec
        rw [mem_inter] at hc
        simp only [hx, dite_true, mem_image, singleton_subset_iff]
        exact ⟨⟨_, hc.1, rfl⟩, hc.2⟩
      · have hc := (hne x hx).choose_spec
        have hc' := (hne x' hx').choose_spec
        rw [mem_inter] at hc hc'
        simp only [hx, hx', dite_true, disjoint_singleton]
        intro he
        exact disjoint_left.mp (hE x x' hxx') hc.1 (he ▸ hc'.1))
  refine h.trans ?_
  have hp0 : ∀ l, 0 ≤ p l := hw.rate_nonneg
  calc ∏ x ∈ W, ∑ S ∈ (E x).image (fun l => {l}), ∏ l ∈ S, p l
      ≤ ∏ x ∈ W, (A * p₀) := by
        refine prod_le_prod₀ (fun x _ => sum_nonneg fun S _ => prod_nonneg fun l _ => hp0 l)
          fun x _ => ?_
        refine (sum_image_le_sum_of_nonneg _ _ _
          fun S => prod_nonneg fun l _ => hp0 l).trans ?_
        simp only [prod_singleton]
        calc ∑ l ∈ E x, p l ≤ ∑ _l ∈ E x, p₀ := sum_le_sum fun l _ => hp l
          _ = (E x).card * p₀ := by rw [sum_const, nsmul_eq_mul]
          _ ≤ A * p₀ := by
            have := hA x
            gcongr
      _ = (A * p₀) ^ W.card := prod_const _

open Classical in
/-- **The logical error added by one level of non-fault-tolerant encoding** (Gottesman,
Section 15.3.2, p. 291: "Then take the level 1 magic state and encode each of its physical
qubits with another level of the code, again using non-fault-tolerant circuits. Stop and do
error correction for this level 2 magic state. The second level of encoding could introduce
errors, but a single fault will only affect one level 1 block, and will be fixed by the level 2
error correction"). The level-`j` state, after error correction, has the error word `b`, an exact
codeword of logical value `v` in its Pauli frame. Every one of its qubits is encoded by its own
encoder (pairwise disjoint sets of at most `A` locations), under local stochastic noise of rate
at most `p₀`; for every fault path `Φ` the new word `out Φ` is related to `b` by `EncRel` with
the blocks whose encoder is faulty as the bad blocks. Then the new level-`j + 1` word decodes to
a wrong logical value with probability at most `(21 A p₀) ^ (2 ^ j) / 21`. -/
theorem sum_decK_ne_le {j : ℕ} {w : Finset Loc → ℝ} {p : Loc → ℝ} (hw : IsLocalStochastic w p)
    {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hp : ∀ l, p l ≤ p₀) (E : Leaf j → Finset Loc)
    (hE : ∀ x x', x ≠ x' → Disjoint (E x) (E x')) {A : ℕ} (hA : ∀ x, (E x).card ≤ A)
    {b : CW j} {v : Bool} (hb : ExactK j b v) (out : Finset Loc → CW (j + 1))
    (hout : ∀ Φ, EncRel j (badOf E Φ) b (out Φ)) :
    ∑ Φ with decK (j + 1) (out Φ) ≠ v, w Φ ≤ (21 * (A * p₀)) ^ (2 ^ j) / 21 := by
  calc ∑ Φ with decK (j + 1) (out Φ) ≠ v, w Φ
      ≤ ∑ Φ with ∃ W ∈ Wit j, W ⊆ badOf E Φ, w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ
        simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
        exact exists_wit j _ fun hg => hΦ (decK_of_encRel j _ b _ v (hout Φ) hg hb)
    _ ≤ ∑ W ∈ Wit j, ∑ Φ with W ⊆ badOf E Φ, w Φ :=
        sum_filter_exists_le _ _ _ hw.nonneg
    _ ≤ ∑ W ∈ Wit j, (A * p₀) ^ W.card :=
        sum_le_sum fun W _ => sum_badOf_superset_le hw hp₀ hp E hE hA W
    _ ≤ (21 * (A * p₀)) ^ (2 ^ j) / 21 := sum_wit_le (by positivity) j

/-- **The per-level increment is `c β ^ k`** (Gottesman, Section 15.3.2, p. 291: "At each level,
the additional logical error rate decreases, and the accumulated error through the whole
encoding converges"): with `β = 21 A p₀ ≤ 1`, the increment of the level `j + 1` is at most
`β ^ (j + 1) / 21` (it is in fact doubly exponentially small, `β ^ (2 ^ j) / 21`). -/
theorem increment_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (j : ℕ) :
    β ^ (2 ^ j) / 21 ≤ β ^ (j + 1) / 21 := by
  exact div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one hβ0 hβ1 (Nat.succ_le_of_lt Nat.lt_two_pow_self)) (by norm_num)

/-- **The accumulated error converges**: below `β = 21 A p₀ < 1`, the increments of all levels
sum to at most `β / (21 (1 - β)) = A p₀ / (1 - 21 A p₀)`, whatever the number of levels. -/
theorem sum_increment_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) (L : ℕ) :
    ∑ j ∈ range L, β ^ (2 ^ j) / 21 ≤ β / (21 * (1 - β)) := by
  have h1 : 0 < 1 - β := by linarith
  calc ∑ j ∈ range L, β ^ (2 ^ j) / 21 ≤ ∑ j ∈ range L, β ^ (j + 1) / 21 :=
        sum_le_sum fun j _ => increment_le hβ0 hβ.le j
    _ = β / 21 * ∑ j ∈ range L, β ^ j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring
    _ ≤ β / 21 * (1 / (1 - β)) := by
        gcongr
        rw [le_div_iff₀ h1]
        have := geom_sum_mul_neg β L
        nlinarith [pow_nonneg hβ0 L]
    _ = β / (21 * (1 - β)) := by
        field_simp

/-- **A level-`L` magic state with a constant error** (Gottesman, Section 15.3.2, p. 291: "we end
up with a level `l` magic state with a constant total logical error rate"). If the unencoded magic
state has error `ε₀` and the level `j + 1` adds a logical error of probability at most the bound
of `sum_decK_ne_le`, `(21 A p₀) ^ (2 ^ j) / 21`, then by the union bound over the levels the
level-`L` magic state has error at most `ε₀ + A p₀ / (1 - 21 A p₀)` for every `L`, provided
`21 A p₀ < 1`. -/
theorem accumulated_le {A : ℕ} {p₀ ε₀ : ℝ} (hp₀ : 0 ≤ p₀) (hsmall : 21 * (A * p₀) < 1)
    (δ : ℕ → ℝ) (hδ : ∀ j, δ j ≤ (21 * (A * p₀)) ^ (2 ^ j) / 21) (L : ℕ) :
    ε₀ + ∑ j ∈ range L, δ j ≤ ε₀ + A * p₀ / (1 - 21 * (A * p₀)) := by
  have h := sum_increment_le (by positivity) hsmall L
  have h2 : (21 * (A * p₀)) / (21 * (1 - 21 * (A * p₀))) = A * p₀ / (1 - 21 * (A * p₀)) := by
    have : (1 - 21 * (A * p₀)) ≠ 0 := by linarith
    field_simp
  rw [h2] at h
  linarith [sum_le_sum fun j (_ : j ∈ range L) => hδ j]

end Increment

/-! ### No feedback in the Steane tower; feedback in the repetition tower -/

section Feedback

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- A location of a CSS circuit never reads the record: the bits it outputs depend only on the
bits of the qubits before it. -/
theorem step_v_congr (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) {s s' : PSt Q L}
    (h : s.v = s'.v) : (step b l op f w s).v = (step b l op f w s').v := by
  cases op <;> cases b <;> simp [step, h]

/-- **The quantum evolution of a CSS circuit never depends on a measurement outcome** (Gottesman,
Section 15.3.2, p. 289: "if we use a code which, like the 7-qubit code, allows the full Clifford
group to be implemented transversally, and wish to simulate an ideal circuit containing only
Clifford group gates, we can do the whole computation without ever needing to do a quantum gate
conditioned on a classical measurement outcome"). The qubits of a run are the same whatever the
record holds, so measurement outcomes may arrive with any delay: they are only combined with the
Pauli frame by the final readout. This holds for every level of the Steane tower
(`CSSTower.tower`), whose error correction tracks the frame instead of correcting, so that
`CSSTower.tower_statDist_le` is a threshold theorem with arbitrarily slow measurements. -/
theorem run_v_congr (β : L → Bool) (P : List (L × Op Q)) (F : L → PF) (ω : L → Bool)
    {s s' : PSt Q L} (h : s.v = s'.v) : (run β P F ω s).v = (run β P F ω s').v := by
  induction P generalizing s s' with
  | nil => exact h
  | cons x P ih =>
    simp only [run_cons]
    exact ih (step_v_congr _ _ _ _ _ h)

/-- The tower case: the qubits of every level of the Steane tower evolve without feedback. -/
theorem tower_run_v_congr {Out : Type} (C : Circuit Out)
    (l : ℕ) (β : (CSSTower.tower C l).L → Bool) (F : (CSSTower.tower C l).L → PF)
    (ω : (CSSTower.tower C l).L → Bool) {s s' : PSt (CSSTower.tower C l).Q (CSSTower.tower C l).L}
    (h : s.v = s'.v) : (run β (CSSTower.tower C l).prog F ω s).v =
      (run β (CSSTower.tower C l).prog F ω s').v :=
  run_v_congr β _ F ω h

open BitTower in
/-- A run of a bit circuit in which the classically controlled gates do not see any measurement
outcome yet (every control reads the initial, cleared register): the measurements are too slow
for the feedback. -/
def runStale {Q K L : Type} [DecidableEq Q] [DecidableEq K] (P : List (L × Instr Q K))
    (F : L → Option BitTower.Fault) (s : St Q K) : St Q K :=
  P.foldl (fun s x => x.2.applyC (F x.1) (fun _ => false) s) s

/-- **Feedback cannot wait for slow measurements**: the bit circuit `BitTower.demo`, whose
classically controlled `X` uses a measurement outcome immediately, computes `(1, 0, 1)`, but
`(1, 1, 0)` when its control cannot see the outcome. The error correction of the repetition
tower (`BitTower.tower`) applies its corrections by such feedback, which is why the threshold for
slow measurements is stated for the Steane tower, whose corrections are only tracked. -/
theorem demo_stale :
    BitTower.demo.outcome (fun _ => none) = (true, false, true) ∧
      BitTower.demo.readout (runStale BitTower.demo.prog (fun _ => none) BitTower.St.init).r =
        (true, true, false) := by
  decide

end Feedback

end DelayedMeas

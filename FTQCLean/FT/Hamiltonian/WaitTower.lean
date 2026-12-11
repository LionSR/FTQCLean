/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordTower
import FTQCLean.FT.Hamiltonian.WaitFill

/-!
# The tower of Clifford simulations with their waiting steps

The tower of Theorem 15.5 for the Hamiltonian model of Definition 15.2: at every level the
fault-tolerant simulation `STower.sft` of the level below is scheduled in windows of `450` time
steps, one for every time step of the level below (`QHam.sftTime`), and its waiting steps are
made locations (`QHam.wfill`). A wait of one level is therefore simulated, at the next level, by
a wait gadget followed by error correction, and no qubit waits for more than `900` steps without
a location: at most `QHam.fillBound = 1800` locations of the filled circuit are attributed to
one location of the simulation.

The level reduction composes the attribution with the bad extended rectangles of the library:
`QHam.cbadW`. A weight on fault paths that is locally bounded with rate `q` at the level `m`
gives a weight on the fault paths of `C` that is locally bounded with rate
`p_th (q / p_th) ^ (2 ^ m)`, `p_th = 1 / c`, `c = QHam.cohW = 4 · 1800² · 10484640`.

## Main definitions

* `QHam.sftTime`: the schedule of `FT(E)` from a schedule of `E`.
* `QHam.towerW`, `QHam.timeW`: the tower and its schedules.
* `QHam.cbadW`, `QHam.pushW`: the level-`0` fault path of a fault path, and the weight pushed
  to the level `0`.

## Main statements

* `QHam.isLocallyBounded_image`: a locally bounded weight pushed along a map with fibres of at
  most `n` elements is locally bounded with rate `(1 + q) ^ n - 1`.
* `QHam.card_wattr_fibre_le`: the bound `1800` on the attribution.
* `QHam.isLocallyBounded_pushW`, `QHam.norm_sum_cbadW_ne_le`: Lemma 15.7 for the amplitudes,
  concatenated, and the bound on the bad part.
* `QHam.card_towerW_le`: the level `k` has at most `810000 ^ k` times the locations of `C`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

/-- The subsets of `X` that are not nonempty: the empty set. -/
theorem filter_not_nonempty_powerset {α : Type*} (X : Finset α) :
    X.powerset.filter (fun T : Finset α => ¬ T.Nonempty) = {∅} := by
  ext T
  simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨empty_subset _, rfl⟩

/-- **Inclusion-exclusion for one nonempty intersection**: the alternating sum over the nonempty
subsets of `X` is `1` if `X` is nonempty and `0` otherwise. -/
theorem sum_powerset_nonempty_neg_one_pow {α : Type*} (X : Finset α) :
    ∑ T ∈ X.powerset with T.Nonempty, (-1 : ℝ) ^ (#T + 1) = if X.Nonempty then 1 else 0 := by
  by_cases hX : X.Nonempty
  · have h := sum_filter_add_sum_filter_not X.powerset (fun T : Finset α => T.Nonempty)
      fun T => (-1 : ℝ) ^ (#T + 1)
    rw [filter_not_nonempty_powerset, sum_singleton] at h
    have h2 : ∑ T ∈ X.powerset, (-1 : ℝ) ^ (#T + 1) = 0 := by
      have h0 := sum_powerset_neg_one_pow_card_of_nonempty hX
      have h0' : ∑ T ∈ X.powerset, (-1 : ℝ) ^ #T = 0 := by exact_mod_cast h0
      simp_rw [pow_succ, ← sum_mul, h0', zero_mul]
    rw [h2, card_empty, zero_add, pow_one] at h
    rw [ite_eq_left_iff.mpr fun h' => absurd hX h']
    linarith
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' hX, not_nonempty_iff_eq_empty.mp hX]
    simp [filter_singleton]

/-- The sum of `q ^ #T` over the nonempty subsets `T` of `X` is `(1 + q) ^ #X - 1`. -/
theorem sum_powerset_nonempty_pow {α : Type*} (X : Finset α) (q : ℝ) :
    ∑ T ∈ X.powerset with T.Nonempty, q ^ #T = (1 + q) ^ #X - 1 := by
  have h := sum_filter_add_sum_filter_not X.powerset (fun T : Finset α => T.Nonempty)
    fun T => q ^ #T
  rw [filter_not_nonempty_powerset, sum_singleton] at h
  have h2 := sum_pow_mul_eq_add_pow q 1 X
  simp only [one_pow, mul_one] at h2
  rw [h2, card_empty, pow_zero] at h
  rw [add_comm 1 q]
  linarith

section Image

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype B] in
/-- The induction behind `QHam.isLocallyBounded_image`: the fault paths containing `S₀` whose
image contains `S`, for `S₀` outside the fibres of `S`. -/
theorem norm_sum_subset_image_le (f : A → B) {W : Finset A → E} {q : ℝ} (hq : 0 ≤ q)
    (hW : IsLocallyBounded W fun _ => q) {n : ℕ} (hn : ∀ b, #{a | f a = b} ≤ n) :
    ∀ (S : Finset B) (S₀ : Finset A), (∀ a ∈ S₀, f a ∉ S) →
      ‖∑ Φ with S₀ ⊆ Φ ∧ S ⊆ Φ.image f, W Φ‖ ≤ q ^ #S₀ * ((1 + q) ^ n - 1) ^ #S := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro S₀ _
    have := hW S₀
    rw [prod_const] at this
    simpa using this
  | @insert b S hb ih =>
    intro S₀ hS₀
    set F : Finset A := {a | f a = b} with hF
    have hid : ∑ Φ with S₀ ⊆ Φ ∧ insert b S ⊆ Φ.image f, W Φ =
        ∑ T ∈ F.powerset with T.Nonempty,
          (-1 : ℝ) ^ (#T + 1) • ∑ Φ with S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f, W Φ := by
      have hR : ∑ T ∈ F.powerset with T.Nonempty,
          (-1 : ℝ) ^ (#T + 1) • ∑ Φ with S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f, W Φ =
          ∑ Φ, ∑ T ∈ F.powerset with T.Nonempty, ((-1 : ℝ) ^ (#T + 1) •
            if S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f then W Φ else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [sum_filter, smul_sum]
      rw [hR, sum_filter]
      refine sum_congr rfl fun Φ _ => ?_
      have hb' : b ∈ Φ.image f ↔ (F ∩ Φ).Nonempty := by
        simp only [mem_image, hF]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, by simp [ha]⟩
        · rintro ⟨a, ha⟩
          simp only [mem_inter, mem_filter, mem_univ, true_and] at ha
          exact ⟨a, ha.2, ha.1⟩
      by_cases h12 : S₀ ⊆ Φ ∧ S ⊆ Φ.image f
      · have hc : ∀ T : Finset A, ((-1 : ℝ) ^ (#T + 1) •
            if S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f then W Φ else 0) =
            (if T ⊆ Φ then (-1 : ℝ) ^ (#T + 1) else 0) • W Φ := by
          intro T
          by_cases h3 : T ⊆ Φ <;> simp [union_subset_iff, h12, h3]
        simp_rw [hc]
        rw [← sum_smul, ← sum_filter, filter_filter]
        have hfil : (F.powerset.filter fun T => T.Nonempty ∧ T ⊆ Φ) =
            (F ∩ Φ).powerset.filter fun T => T.Nonempty := by
          ext T
          simp only [mem_filter, mem_powerset, subset_inter_iff]
          tauto
        rw [hfil, sum_powerset_nonempty_neg_one_pow]
        by_cases hn : (F ∩ Φ).Nonempty
        · simp [hn, h12, insert_subset_iff, hb'.mpr hn]
        · simp [hn, insert_subset_iff, hb', h12]
      · have hc : ∀ T : Finset A, ((-1 : ℝ) ^ (#T + 1) •
            if S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f then W Φ else 0) = 0 := by
          intro T
          simp only [smul_eq_zero]
          right
          exact ite_eq_right_iff.mpr fun h => absurd ⟨(union_subset_iff.mp h.1).1, h.2⟩ h12
        simp_rw [hc, sum_const_zero]
        exact ite_eq_right_iff.mpr fun h => absurd ⟨h.1, (insert_subset_iff.mp h.2).2⟩ h12
    rw [hid]
    have hT : ∀ T ∈ F.powerset.filter (fun T : Finset A => T.Nonempty),
        ‖(-1 : ℝ) ^ (#T + 1) • ∑ Φ with S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f, W Φ‖ ≤
          q ^ #S₀ * ((1 + q) ^ n - 1) ^ #S * q ^ #T := by
      intro T hT
      have hTF : T ⊆ F := mem_powerset.mp (mem_filter.mp hT).1
      have hfT : ∀ a ∈ T, f a = b := fun a ha => by simpa [hF] using hTF ha
      have hdisj : Disjoint S₀ T := by
        rw [disjoint_left]
        intro a ha haT
        exact hS₀ a ha (by rw [hfT a haT]; exact mem_insert_self b S)
      have h := ih (S₀ ∪ T) fun a ha => by
        rcases mem_union.mp ha with ha | ha
        · exact fun h => hS₀ a ha (mem_insert_of_mem h)
        · rw [hfT a ha]; exact hb
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine h.trans (le_of_eq ?_)
      rw [card_union_of_disjoint hdisj, pow_add]
      ring
    have hr : 0 ≤ (1 + q) ^ n - 1 := by
      have : 1 ≤ (1 + q) ^ n := one_le_pow₀ (by linarith)
      linarith
    refine (norm_sum_le _ _).trans ((sum_le_sum hT).trans ?_)
    rw [← mul_sum, sum_powerset_nonempty_pow, card_insert_of_notMem hb, pow_succ, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (1 + q) ^ #F ≤ (1 + q) ^ n := pow_le_pow_right₀ (by linarith) (hn b)
    linarith

/-- **Local boundedness along a map of the locations**: if `W` is locally bounded with rate `q`
and every fibre of `f` has at most `n` elements, the weight of the images of the fault paths is
locally bounded with rate `(1 + q) ^ n - 1`. -/
theorem isLocallyBounded_image (f : A → B) {W : Finset A → E} {q : ℝ} (hq : 0 ≤ q)
    (hW : IsLocallyBounded W fun _ => q) {n : ℕ} (hn : ∀ b, #{a | f a = b} ≤ n) :
    IsLocallyBounded
      (NonMarkovianLevel.levelWeight (fun Φ : Finset A => Φ.image f) (AddMonoidHom.id E) W)
      fun _ => (1 + q) ^ n - 1 :=
  NonMarkovianLevel.isLocallyBounded_levelWeight _ (fun _ => le_rfl) fun S => by
    have h := norm_sum_subset_image_le f hq hW hn S ∅ (by simp)
    simpa [prod_const] using h

end Image

section Sched

variable {L Q : Type} [DecidableEq Q] [DecidableEq L]

/-- The position of a location of `FT(C)` among the locations replacing the same location of
`C`. -/
def blockIdx (P : List (L × CSSTower.Op Q)) (s : Site P) : ℕ :=
  (((ftProg P).map Prod.fst).takeWhile fun s' => s' ≠ s).countP
    fun s' => owner P s' = owner P s

end Sched

section Supp

variable {L Q : Type} [DecidableEq Q]

/-- Turning waits into preparations keeps the label and the qubits of every location. -/
theorem map_fixP_opSupp (T : Finset Q) (P : List (L × CSSTower.Op Q)) :
    (fixP T P).map (fun x => (x.1, opSupp x.2)) = P.map fun x => (x.1, opSupp x.2) := by
  induction P generalizing T with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => simp [fixP, ih]
    | cnot a b h => simp [fixP, ih]
    | meas q => simp [fixP, ih]
    | wait q =>
      simp only [fixP]
      split_ifs
      · simp only [List.map_cons, ih]
      · simp only [List.map_cons, ih]
        rfl

/-- A schedule only depends on the labels and the qubits of the locations. -/
theorem isSched_iff_map (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) :
    IsSched P τ ↔ (P.map fun x => (x.1, opSupp x.2)).Pairwise
      fun x y => ¬ Disjoint x.2 y.2 → τ x.1 < τ y.1 := by
  rw [List.pairwise_map]
  rfl

/-- A property of the label and the qubits of some location, read on the mapped program. -/
theorem exists_mem_iff_map (P : List (L × CSSTower.Op Q)) (p : L × Finset Q → Prop) :
    (∃ x ∈ P, p (x.1, opSupp x.2)) ↔ ∃ y ∈ P.map (fun x => (x.1, opSupp x.2)), p y := by
  simp

end Supp

section ListAux
variable {α : Type*} [DecidableEq α]

/-- The elements before `s` in a list containing `s` do not see what follows the list. -/
theorem takeWhile_ne_append_of_mem {l₁ : List α} (l₂ : List α) {s : α} (h : s ∈ l₁) :
    (l₁ ++ l₂).takeWhile (fun a => a ≠ s) = l₁.takeWhile fun a => a ≠ s := by
  induction l₁ with
  | nil => simp at h
  | cons c l ih =>
    by_cases hc : c = s
    · subst hc
      simp
    · have hs : s ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hc
        · exact h
      rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using hc),
        List.takeWhile_cons_of_pos (by simpa using hc), ih hs]

/-- The position of an element of a list is smaller than its length. -/
theorem length_takeWhile_ne_lt {l : List α} {s : α} (h : s ∈ l) :
    (l.takeWhile fun a => a ≠ s).length < l.length := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    by_cases hc : c = s
    · subst hc
      simp
    · have hs : s ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hc
        · exact h
      rw [List.takeWhile_cons_of_pos (by simpa using hc)]
      simpa using ih hs

/-- The positions in a list without repetition increase along the list. -/
theorem pairwise_length_takeWhile_ne (l : List α) (hl : l.Nodup) :
    l.Pairwise fun a b =>
      (l.takeWhile fun x => x ≠ a).length < (l.takeWhile fun x => x ≠ b).length := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons c l ih =>
    have hc := (List.nodup_cons.mp hl).1
    have hne : ∀ a ∈ l, a ≠ c := fun a ha he => hc (he ▸ ha)
    refine List.pairwise_cons.mpr ⟨fun a ha => ?_, ?_⟩
    · rw [List.takeWhile_cons_of_neg (by simp), List.takeWhile_cons_of_pos (by simpa using
        (hne a ha).symm)]
      simp
    · refine (ih (List.nodup_cons.mp hl).2).imp_of_mem fun {a b} ha hb h => ?_
      rw [List.takeWhile_cons_of_pos (by simpa using (hne a ha).symm),
        List.takeWhile_cons_of_pos (by simpa using (hne b hb).symm)]
      simpa using h

end ListAux

section Qubits

variable {B : Type} [DecidableEq B]

/-- The qubits of the preparation gadget lie in its copies. -/
theorem mem_opSupp_pOp {blk : Fin 3 → B} {hblk : Function.Injective blk} (p : PLoc)
    {x : B × Fin 7} (hx : x ∈ opSupp (pOp blk hblk p)) : ∃ c, x.1 = blk c := by
  rcases p with ⟨c, i | j⟩ | ⟨j, b, i⟩
  · simp only [pOp, opSupp, mem_singleton] at hx
    exact ⟨c, by rw [hx]⟩
  · simp only [pOp, opSupp, mem_insert, mem_singleton] at hx
    rcases hx with hx | hx <;> exact ⟨c, by rw [hx]⟩
  · cases b
    · simp only [pOp, opSupp, mem_insert, mem_singleton] at hx
      rcases hx with hx | hx
      · exact ⟨0, by rw [hx]⟩
      · exact ⟨j.succ, by rw [hx]⟩
    · simp only [pOp, opSupp, mem_singleton] at hx
      exact ⟨j.succ, by rw [hx]⟩

/-- The qubits of a coupling gadget lie in its data block or in its ancilla copies. -/
theorem mem_opSupp_hOp {d : B} {blk : Fin 3 → B} {hblk : Function.Injective blk}
    {hd : ∀ c, d ≠ blk c} (g : HLoc) {x : B × Fin 7} (hx : x ∈ opSupp (hOp d blk hblk hd g)) :
    x.1 = d ∨ ∃ c, x.1 = blk c := by
  rcases g with p | ⟨b, i⟩
  · exact Or.inr (mem_opSupp_pOp (hblk := hblk) p hx)
  · cases b
    · simp only [hOp, opSupp, mem_insert, mem_singleton] at hx
      rcases hx with hx | hx
      · exact Or.inl (by rw [hx])
      · exact Or.inr ⟨0, by rw [hx]⟩
    · simp only [hOp, opSupp, mem_singleton] at hx
      exact Or.inr ⟨0, by rw [hx]⟩

end Qubits

/-- The qubits of a location, as a finite set and as a list. -/
theorem mem_opSupp_iff_mem_supp {X : Type} [DecidableEq X] (op : Op X) (q : X) :
    q ∈ opSupp op ↔ q ∈ op.supp := by
  cases op <;> simp [opSupp, Op.supp]

section Block

variable {L Q : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

/-- **The blocks of the qubits of the part of `FT(C)` replacing `x`**: the data blocks of the
qubits of `x`, the ancilla copies of its gadget and those of the EC gadgets of its links. -/
def BlkQ (P : List (L × CSSTower.Op Q)) (x : L × CSSTower.Op Q) (b : BN Q L (Lnk P)) : Prop :=
  (∃ a ∈ x.2.supp, b = Sum.inl a) ∨ (∃ c, b = gb x.1 c) ∨
    ∃ (k : Lnk P) (h : Bool) (c : Fin 3), k.val.1 = x.1 ∧ b = eb k h c

/-- Every qubit of the part of `FT(C)` replacing `x` is in a block of `x`. -/
theorem blkQ_of_mem_blockProg {x : L × CSSTower.Op Q} {z : Site P × CSSTower.Op (FQ P)}
    (hz : z ∈ blockProg P x) {qb : FQ P} (hq : qb ∈ opSupp z.2) : BlkQ P x qb.1 := by
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hz
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q =>
      rcases g with p | g
      · obtain ⟨c, hc⟩ := mem_opSupp_pOp (hblk := prepBlk_injective q l) p hq
        rw [hc]
        fin_cases c
        · exact Or.inl ⟨q, by simp [Op.supp], rfl⟩
        · exact Or.inr (Or.inl ⟨1, rfl⟩)
        · exact Or.inr (Or.inl ⟨2, rfl⟩)
      · simp only [gadOp, opSupp, mem_singleton] at hq
        exact Or.inr (Or.inl ⟨0, by rw [hq]; rfl⟩)
    | cnot a c h =>
      rcases g with p | ⟨b, i⟩
      · simp only [gadOp, opSupp, mem_singleton] at hq
        exact Or.inr (Or.inl ⟨0, by rw [hq]; rfl⟩)
      · cases b
        · simp only [gadOp, opSupp, mem_insert, mem_singleton] at hq
          rcases hq with hq | hq
          · exact Or.inl ⟨a, by simp [Op.supp], by rw [hq]⟩
          · exact Or.inl ⟨c, by simp [Op.supp], by rw [hq]⟩
        · simp only [gadOp, opSupp, mem_singleton] at hq
          exact Or.inr (Or.inl ⟨0, by rw [hq]; rfl⟩)
    | meas q =>
      rcases mem_opSupp_hOp (hd := fun c h => by simp [gb] at h) g hq with h | ⟨c, h⟩
      · exact Or.inl ⟨q, by simp [Op.supp], h⟩
      · exact Or.inr (Or.inl ⟨c, h⟩)
    | wait q =>
      rcases g with p | ⟨b, i⟩
      · simp only [gadOp, opSupp, mem_singleton] at hq
        exact Or.inr (Or.inl ⟨0, by rw [hq]; rfl⟩)
      · cases b
        · simp only [gadOp, opSupp, mem_singleton] at hq
          exact Or.inl ⟨q, by simp [Op.supp], by rw [hq]⟩
        · simp only [gadOp, opSupp, mem_singleton] at hq
          exact Or.inr (Or.inl ⟨0, by rw [hq]; rfl⟩)
  · obtain ⟨q, hq', hz⟩ := List.mem_flatMap.mp hz
    by_cases hl : BitTower.IsLink (skel P) (x.1, q)
    · rw [dite_eq_left hl] at hz
      rcases List.mem_append.mp hz with hz | hz <;>
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hz
        rcases mem_opSupp_hOp (hd := fun c he => by simp [eb] at he) g hq with h | ⟨c, h⟩
        · exact Or.inl ⟨q, hq', h⟩
        · exact Or.inr (Or.inr ⟨_, _, c, rfl, h⟩)
    · rw [dite_eq_right hl] at hz
      simp at hz

/-- Two blocks of distinct locations share only data blocks of common qubits. -/
theorem BlkQ.eq_inl {x y : L × CSSTower.Op Q} (hxy : x.1 ≠ y.1) {b : BN Q L (Lnk P)}
    (hx : BlkQ P x b) (hy : BlkQ P y b) : ∃ a ∈ x.2.supp, a ∈ y.2.supp ∧ b = Sum.inl a := by
  rcases hx with ⟨a, ha, rfl⟩ | ⟨c, rfl⟩ | ⟨k, h, c, hk, rfl⟩
  · rcases hy with ⟨a', ha', he⟩ | ⟨c', he⟩ | ⟨k', h', c', hk', he⟩
    · obtain rfl := Sum.inl_injective he
      exact ⟨a, ha, ha', rfl⟩
    · simp [gb] at he
    · simp [eb] at he
  · rcases hy with ⟨a', ha', he⟩ | ⟨c', he⟩ | ⟨k', h', c', hk', he⟩
    · simp [gb] at he
    · simp only [gb, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at he
      exact absurd he.1 hxy
    · simp [gb, eb] at he
  · rcases hy with ⟨a', ha', he⟩ | ⟨c', he⟩ | ⟨k', h', c', hk', he⟩
    · simp [eb] at he
    · simp [gb, eb] at he
    · simp only [eb, Sum.inr.injEq, Prod.mk.injEq] at he
      exact absurd (hk.symm.trans ((congrArg (fun k : Lnk P => k.val.1) he.1).trans hk')) hxy

/-- The EC gadgets of the links of a location on the qubits `qs` have at most `180` locations
for each qubit. -/
theorem length_ecsOf_le (l : L) (qs : List Q) : (ecsOf P l qs).length ≤ 180 * qs.length := by
  induction qs with
  | nil => simp [ecsOf]
  | cons q qs ih =>
    rw [ecsOf, List.flatMap_cons, List.length_append, List.length_cons]
    have h1 : (if h : BitTower.IsLink (skel P) (l, q) then ecProg P ⟨(l, q), h⟩ else []).length
        ≤ 180 := by
      split_ifs
      · simp [ecProg, gProg, hLabels, pLabels, encLabels, cmpLabels]
      · simp
    have := ih
    rw [ecsOf] at this
    nlinarith

/-- The part of `FT(C)` replacing a location has at most `450` locations. -/
theorem length_blockProg_le (x : L × CSSTower.Op Q) : (blockProg P x).length ≤ 450 := by
  rw [blockProg, List.length_append]
  have h1 : (gProg (gs P x.1) (gadOp (Lk := Lnk P) x.1 x.2)).length = 90 := by
    simp [gProg, hLabels, pLabels, encLabels, cmpLabels]
  have h2 := length_ecsOf_le (P := P) x.1 x.2.supp
  have h3 : x.2.supp.length ≤ 2 := by cases x.2 <;> simp [Op.supp]
  omega

/-- The position of a location of `FT(C)` in the part replacing its location of `C`. -/
theorem blockIdx_eq {M : List (L × CSSTower.Op Q)} (hM : (M.map Prod.fst).Nodup)
    {x : L × CSSTower.Op Q} (hx : x ∈ M) {s : Site P} (hs : s ∈ (blockProg P x).map Prod.fst) :
    (((M.flatMap (blockProg P)).map Prod.fst).takeWhile fun s' => s' ≠ s).countP
      (fun s' => owner P s' = owner P s) =
      (((blockProg P x).map Prod.fst).takeWhile fun s' => s' ≠ s).length := by
  obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hx
  have hown := owner_of_mem_block hs
  have hpre : ∀ a ∈ (M₁.flatMap (blockProg P)).map Prod.fst, owner P a ≠ x.1 := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp hz
    rw [owner_of_mem_block (List.mem_map_of_mem (f := Prod.fst) hz)]
    rw [List.map_append, List.nodup_append] at hM
    exact hM.2.2 _ (List.mem_map_of_mem hy) _ (by simp)
  rw [List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append,
    List.takeWhile_append_of_pos (fun a ha => by
      have := hpre a ha
      simp only [decide_eq_true_eq]
      rintro rfl
      exact this hown),
    takeWhile_ne_append_of_mem _ hs, List.countP_append]
  rw [List.countP_eq_zero.mpr (fun a ha => by simpa [hown] using hpre a ha), zero_add,
    List.countP_eq_length.mpr]
  intro a ha
  have := owner_of_mem_block ((List.takeWhile_sublist _).subset ha)
  simp [this, hown]

end Block

variable {Out : Type}

/-- **The schedule of `FT(E)`** from a schedule `τ` of `E`: the locations replacing a location
of the step `j` are performed one after the other in the window of the steps `450 j`, …,
`450 j + 449`. -/
def sftTime (E : STower.Circuit Out) (τ : E.L → ℕ) : (sft E).L → ℕ :=
  fun s => τ (owner E.prog s) * 450 + blockIdx E.prog s

/-- Turning waits into preparations keeps a schedule. -/
theorem isSched_fixC {E : STower.Circuit Out} {τ : E.L → ℕ} (h : IsSched E.prog τ) :
    IsSched E.fixC.prog τ := by
  change IsSched (fixP ∅ E.prog) τ
  rw [isSched_iff_map] at h ⊢
  rw [map_fixP_opSupp]
  exact h

/-- Turning waits into preparations keeps the property that no alive qubit waits. -/
theorem isFull_fixC {E : STower.Circuit Out} {τ : E.L → ℕ} (h : IsFull E.prog τ) :
    IsFull E.fixC.prog τ := by
  intro j q ha
  change Alive (fixP ∅ E.prog) τ j q at ha
  change Busy (fixP ∅ E.prog) τ j q
  have key : ∀ p : E.L × Finset E.Q → Prop,
      (∃ x ∈ fixP ∅ E.prog, p (x.1, opSupp x.2)) ↔ ∃ x ∈ E.prog, p (x.1, opSupp x.2) := by
    intro p
    rw [exists_mem_iff_map, exists_mem_iff_map, map_fixP_opSupp]
  obtain ⟨⟨x, hx, h1, h2⟩, ⟨y, hy, h3, h4⟩⟩ := ha
  obtain ⟨x', hx', h1', h2'⟩ := (key fun z => q ∈ z.2 ∧ τ z.1 ≤ j).mp ⟨x, hx, h1, h2⟩
  obtain ⟨y', hy', h3', h4'⟩ := (key fun z => q ∈ z.2 ∧ j ≤ τ z.1).mp ⟨y, hy, h3, h4⟩
  obtain ⟨z, hz, h5, h6⟩ := h j q ⟨⟨x', hx', h1', h2'⟩, ⟨y', hy', h3', h4'⟩⟩
  exact (key fun z => τ z.1 = j ∧ q ∈ z.2).mpr ⟨z, hz, h5, h6⟩

/-- **The windows are a schedule of `FT(E)`.** -/
theorem isSched_sftTime (E : STower.Circuit Out) (τ : E.L → ℕ) (hτ : IsSched E.prog τ) :
    IsSched (sft E).prog (sftTime E τ) := by
  have hidx : ∀ x ∈ E.prog, ∀ s ∈ (blockProg E.prog x).map Prod.fst, blockIdx E.prog s =
      (((blockProg E.prog x).map Prod.fst).takeWhile fun s' => s' ≠ s).length :=
    fun x hx s hs => blockIdx_eq E.nodup hx hs
  have hlt : ∀ x ∈ E.prog, ∀ s ∈ (blockProg E.prog x).map Prod.fst, blockIdx E.prog s < 450 := by
    intro x hx s hs
    rw [hidx x hx s hs]
    have h1 := length_takeWhile_ne_lt hs
    rw [List.length_map] at h1
    exact lt_of_lt_of_le h1 (length_blockProg_le x)
  change (E.prog.flatMap (blockProg E.prog)).Pairwise fun z z' =>
    ¬ Disjoint (opSupp z.2) (opSupp z'.2) → sftTime E τ z.1 < sftTime E τ z'.1
  rw [List.pairwise_flatMap]
  refine ⟨fun x hx => ?_, ?_⟩
  · have h := pairwise_length_takeWhile_ne _ (nodup_blockProg (P := E.prog) x)
    rw [List.pairwise_map] at h
    refine h.imp_of_mem fun {z z'} hz hz' hl _ => ?_
    have hs := List.mem_map_of_mem (f := Prod.fst) hz
    have hs' := List.mem_map_of_mem (f := Prod.fst) hz'
    simp only [sftTime]
    rw [owner_of_mem_block hs, owner_of_mem_block hs', hidx x hx _ hs, hidx x hx _ hs']
    omega
  · have hpw : E.prog.Pairwise fun x y => x.1 ≠ y.1 := List.pairwise_map.mp E.nodup
    have hτ' : E.prog.Pairwise fun x y =>
        ¬ Disjoint (opSupp x.2) (opSupp y.2) → τ x.1 < τ y.1 := hτ
    refine (hτ'.and hpw).imp_of_mem fun {x y} hx hy hxy z hz z' hz' hd => ?_
    obtain ⟨qb, hq, hq'⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨a, ha, ha', -⟩ :=
      (blkQ_of_mem_blockProg hz hq).eq_inl hxy.2 (blkQ_of_mem_blockProg hz' hq')
    have h1 := hxy.1 (Finset.not_disjoint_iff.mpr
      ⟨a, (mem_opSupp_iff_mem_supp _ _).mpr ha, (mem_opSupp_iff_mem_supp _ _).mpr ha'⟩)
    have hs := List.mem_map_of_mem (f := Prod.fst) hz
    have hs' := List.mem_map_of_mem (f := Prod.fst) hz'
    have h2 := hlt x hx _ hs
    simp only [sftTime]
    rw [owner_of_mem_block hs, owner_of_mem_block hs']
    omega


/-- Every qubit of every data block of a location is acted on by its gadget. -/
theorem exists_gadOp_inl {L Q Lk : Type} [DecidableEq Q] [DecidableEq L] [DecidableEq Lk]
    (l : L) {op : CSSTower.Op Q} {a : Q} (ha : a ∈ op.supp) (i : Fin 7) :
    ∃ g, ((Sum.inl a : BN Q L Lk), i) ∈ opSupp (gadOp l op g) := by
  cases op with
  | prep q =>
    obtain rfl : a = q := by simpa [Op.supp] using ha
    exact ⟨Sum.inl (Sum.inl (0, Sum.inl i)), by simp [gadOp, pOp, opSupp, prepBlk]⟩
  | cnot b c h =>
    refine ⟨Sum.inr (false, i), ?_⟩
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [gadOp, opSupp]
  | meas q =>
    obtain rfl : a = q := by simpa [Op.supp] using ha
    exact ⟨Sum.inr (false, i), by simp [gadOp, hOp, opSupp]⟩
  | wait q =>
    obtain rfl : a = q := by simpa [Op.supp] using ha
    exact ⟨Sum.inr (false, i), by simp [gadOp, opSupp]⟩

/-- The locations replacing `x` are performed in the window of the step of `x`. -/
theorem sftTime_window (E : STower.Circuit Out) (τ : E.L → ℕ) {x : E.L × CSSTower.Op E.Q}
    (hx : x ∈ E.prog) {z : Site E.prog × CSSTower.Op (FQ E.prog)} (hz : z ∈ blockProg E.prog x) :
    τ x.1 * 450 ≤ sftTime E τ z.1 ∧ sftTime E τ z.1 < τ x.1 * 450 + 450 := by
  have hs := List.mem_map_of_mem (f := Prod.fst) hz
  have h1 : blockIdx E.prog z.1 < 450 := by
    have h := blockIdx_eq E.nodup hx hs
    have h2 := length_takeWhile_ne_lt hs
    rw [List.length_map] at h2
    change (((E.prog.flatMap (blockProg E.prog)).map Prod.fst).takeWhile _).countP _ < 450
    rw [h]
    exact lt_of_lt_of_le h2 (length_blockProg_le x)
  simp only [sftTime]
  rw [owner_of_mem_block hs]
  omega

/-- **No qubit of `FT(E)` waits for `900` steps**: if a qubit of a location `z` of `FT(E)` is
acted on after `z`, it is acted on fewer than `900` steps after `z`. -/
theorem exists_next_lt (E : STower.Circuit Out) (τ : E.L → ℕ) (hτ : IsSched E.prog τ)
    (hfull : IsFull E.prog τ) {z y₁ : (sft E).L × CSSTower.Op (sft E).Q} (hz : z ∈ (sft E).prog)
    (hy₁ : y₁ ∈ (sft E).prog) {qb : (sft E).Q} (hq : qb ∈ opSupp z.2) (hq₁ : qb ∈ opSupp y₁.2)
    (hlt : sftTime E τ z.1 < sftTime E τ y₁.1) :
    ∃ y ∈ (sft E).prog, qb ∈ opSupp y.2 ∧ sftTime E τ z.1 < sftTime E τ y.1 ∧
      sftTime E τ y.1 < sftTime E τ z.1 + 900 := by
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
  obtain ⟨x', hx', hyx⟩ := List.mem_flatMap.mp hy₁
  have hw := sftTime_window E τ hx hzx
  have hw' := sftTime_window E τ hx' hyx
  by_cases hxx : x.1 = x'.1
  · refine ⟨y₁, hy₁, hq₁, hlt, ?_⟩
    rw [hxx] at hw
    omega
  obtain ⟨a, ha, ha', hqa⟩ :=
    (blkQ_of_mem_blockProg hzx hq).eq_inl hxx (blkQ_of_mem_blockProg hyx hq₁)
  have hne : τ x.1 ≠ τ x'.1 := by
    have : Std.Symm fun x y : E.L × CSSTower.Op E.Q =>
        ¬ Disjoint (opSupp x.2) (opSupp y.2) → τ x.1 ≠ τ y.1 :=
      ⟨fun _ _ h hd => (h (by rwa [disjoint_comm])).symm⟩
    have hsym : E.prog.Pairwise fun x y : E.L × CSSTower.Op E.Q =>
        ¬ Disjoint (opSupp x.2) (opSupp y.2) → τ x.1 ≠ τ y.1 :=
      List.Pairwise.imp (fun h hd => (h hd).ne) hτ
    refine hsym.forall hx hx' (fun he => hxx (he ▸ rfl)) ?_
    exact Finset.not_disjoint_iff.mpr ⟨a, (mem_opSupp_iff_mem_supp _ _).mpr ha,
      (mem_opSupp_iff_mem_supp _ _).mpr ha'⟩
  have hlt' : τ x.1 < τ x'.1 := by
    by_contra h
    have : τ x'.1 < τ x.1 := by omega
    have : τ x'.1 * 450 + 450 ≤ τ x.1 * 450 := by nlinarith
    omega
  obtain ⟨w, hw₁, hwt, hwa⟩ := hfull (τ x.1 + 1) a
    ⟨⟨x, hx, (mem_opSupp_iff_mem_supp _ _).mpr ha, by omega⟩,
      ⟨x', hx', (mem_opSupp_iff_mem_supp _ _).mpr ha', by omega⟩⟩
  obtain ⟨g, hg⟩ := exists_gadOp_inl (Lk := Lnk E.prog) w.1
    ((mem_opSupp_iff_mem_supp _ _).mp hwa) qb.2
  have hyw : (gs E.prog w.1 g, gadOp w.1 w.2 g) ∈ blockProg E.prog w :=
    List.mem_append_left _ (List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩)
  have hw'' := sftTime_window E τ hw₁ hyw
  refine ⟨_, List.mem_flatMap.mpr ⟨w, hw₁, hyw⟩, ?_, ?_, ?_⟩
  · have : qb = (Sum.inl a, qb.2) := Prod.ext hqa rfl
    rw [this]
    exact hg
  · rw [hwt] at hw''
    simp only at hw'' ⊢
    nlinarith
  · rw [hwt] at hw''
    simp only at hw'' ⊢
    nlinarith

/-- The number of locations of the filled simulation attributed to one location. -/
def fillBound : ℕ := 1800

/-- **No qubit of the simulation waits long**: for a scheduled circuit `E` in which no alive
qubit waits, at most `1800` locations of the filled simulation are attributed to one location
of `FT(E)` (the location and fewer than `900` waits on each of its at most two qubits). -/
theorem card_wattr_fibre_le (E : STower.Circuit Out) (τ : E.L → ℕ) (hτ : IsSched E.prog τ)
    (hfull : IsFull E.prog τ) (s : (sft E).L) :
    #{x : (sft E).L ⊕ WCell (sft E).prog (sftTime E τ) |
      wattr (sft E).prog (sftTime E τ) x = s} ≤ fillBound := by
  obtain ⟨z, hz, hzs⟩ := List.mem_map.mp ((sft E).complete s)
  set τ' := sftTime E τ with hτ'
  have hB : ∀ c : WCell (sft E).prog τ', wattr (sft E).prog τ' (Sum.inr c) = s →
      ((c.val.1 : ℕ), c.val.2) ∈ Ioo (τ' s) (τ' s + 900) ×ˢ opSupp z.2 := by
    intro c hc
    obtain ⟨x, hx, hx1, hq, hlt, hmax⟩ := isPrev_wattr (sft E).prog τ' c
    rw [hc] at hx1 hlt hmax
    have hxz : x = z := List.inj_on_of_nodup_map (sft E).nodup hx hz (hx1.trans hzs.symm)
    rw [hxz] at hq
    obtain ⟨y, hy, hqy, hjy⟩ := c.property.1.2
    have hzy : τ' z.1 < τ' y.1 := by
      rw [hzs]
      exact lt_of_lt_of_le hlt hjy
    obtain ⟨y', hy', hqy', h1, h2⟩ := exists_next_lt E τ hτ hfull hz hy hq hqy hzy
    rw [← hτ', hzs] at h1 h2
    have h3 : (c.val.1 : ℕ) < τ' y'.1 := by
      by_contra h
      rcases lt_or_eq_of_le (not_lt.mp h) with h | h
      · have := hmax y' hy' hqy' h
        omega
      · exact c.property.2 ⟨y', hy', h, hqy'⟩
    simp only [mem_product, mem_Ioo]
    exact ⟨⟨hlt, by omega⟩, hq⟩
  let g : (sft E).L ⊕ WCell (sft E).prog τ' → Option (ℕ × (sft E).Q) :=
    Sum.elim (fun _ => none) fun c => some ((c.val.1 : ℕ), c.val.2)
  have hcard := card_le_card_of_injOn g
    (s := univ.filter fun x => wattr (sft E).prog τ' x = s)
    (t := insert none ((Ioo (τ' s) (τ' s + 900) ×ˢ opSupp z.2).map Function.Embedding.some))
    (fun x hx => by
      rcases x with l | c
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_map_of_mem _ (hB c (mem_filter.mp hx).2)))
    (fun x hx x' hx' he => by
      have hx := (mem_filter.mp hx).2
      have hx' := (mem_filter.mp hx').2
      rcases x with l | c <;> rcases x' with l' | c'
      · simp only [wattr_inl] at hx hx'
        rw [hx, hx']
      · simp [g] at he
      · simp [g] at he
      · simp only [g, Sum.elim_inr, Option.some.injEq, Prod.mk.injEq] at he
        exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext he.1) he.2)))
  refine hcard.trans ((card_insert_le _ _).trans ?_)
  rw [card_map, card_product, Nat.card_Ioo]
  have h2 : #(opSupp z.2) ≤ 2 := by
    rcases z with ⟨l, op⟩
    cases op with
    | cnot a b h => exact card_le_two
    | _ => simp [opSupp]
  rw [fillBound, Nat.add_sub_cancel_left]
  omega


/-- A circuit with a time step for every location. -/
structure Timed (Out : Type) where
  /-- The circuit. -/
  circ : STower.Circuit Out
  /-- The time step of every location. -/
  time : circ.L → ℕ

/-- The tower with its schedules. -/
noncomputable def towerWT (C : STower.Circuit Out) (τ : C.L → ℕ) : ℕ → Timed Out
  | 0 => ⟨C, τ⟩
  | k + 1 =>
    ⟨wfill (sft (towerWT C τ k).circ.fixC)
        (sftTime (towerWT C τ k).circ.fixC (towerWT C τ k).time),
      wtime (sft (towerWT C τ k).circ.fixC).prog
        (sftTime (towerWT C τ k).circ.fixC (towerWT C τ k).time)⟩

/-- **The tower of simulations with their waiting steps**: `C` at the level `0`; at the level
`k + 1`, the fault-tolerant simulation of the level `k`, scheduled in windows, with its waiting
steps as locations. -/
noncomputable def towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (k : ℕ) : STower.Circuit Out :=
  (towerWT C τ k).circ

/-- The schedule of the level `k`. -/
noncomputable def timeW (C : STower.Circuit Out) (τ : C.L → ℕ) (k : ℕ) :
    (towerW C τ k).L → ℕ :=
  (towerWT C τ k).time

@[simp]
theorem towerW_zero (C : STower.Circuit Out) (τ : C.L → ℕ) : towerW C τ 0 = C := rfl

theorem towerW_succ (C : STower.Circuit Out) (τ : C.L → ℕ) (k : ℕ) :
    towerW C τ (k + 1) =
      wfill (sft (towerW C τ k).fixC) (sftTime (towerW C τ k).fixC (timeW C τ k)) := rfl

theorem timeW_succ (C : STower.Circuit Out) (τ : C.L → ℕ) (k : ℕ) :
    timeW C τ (k + 1) =
      wtime (sft (towerW C τ k).fixC).prog (sftTime (towerW C τ k).fixC (timeW C τ k)) := rfl

/-- **The level-`0` fault path of a fault path of the level `m`**: at every level, the bad
extended rectangles of the locations to which the fault path is attributed. -/
noncomputable def cbadW (C : STower.Circuit Out) (τ : C.L → ℕ) :
    (m : ℕ) → Finset (towerW C τ m).L → Finset C.L
  | 0, Φ => Φ
  | m + 1, Φ => cbadW C τ m (badX (towerW C τ m).fixC.nodup
      (Φ.image (wattr (sft (towerW C τ m).fixC).prog
        (sftTime (towerW C τ m).fixC (timeW C τ m)))))

/-- `(1 + q) ^ n - 1 ≤ 2 n q` when `n q ≤ 1 / 2`. -/
theorem one_add_pow_sub_one_le {q : ℝ} (n : ℕ) (hq : 0 ≤ q) (h : n * q ≤ 1 / 2) :
    (1 + q) ^ n - 1 ≤ 2 * n * q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hq1 : q ≤ 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h1 : (1 + q) ^ n * (1 - q) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : 1 - n * q ≤ (1 - q) ^ n := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q by linarith) n
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  have h3 : (1 + q) ^ n * (1 - n * q) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  have h4 : 0 ≤ (1 + q) ^ n - 1 := by
    have : 1 ≤ (1 + q) ^ n := one_le_pow₀ (by linarith)
    linarith
  nlinarith

section Weights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weight on the fault paths of `C` pushed from the level `m`. -/
noncomputable def pushW (C : STower.Circuit Out) (τ : C.L → ℕ) (m : ℕ)
    (Wt : Finset (towerW C τ m).L → E) (Ω : Finset C.L) : E :=
  ∑ Φ with cbadW C τ m Φ = Ω, Wt Φ

/-- The constant of the level map of the tower with its waiting steps:
`c = 4 · 1800² · 10484640`. -/
noncomputable def cohW : ℝ := 4 * (fillBound : ℝ) ^ 2 * cohS

theorem cohW_eq : cohW = 135880934400000 := by
  rw [cohW, cohS_eq]
  norm_num [fillBound]

theorem cohW_pos : 0 < cohW := by
  rw [cohW_eq]
  norm_num

theorem thresholdRate_cohW : thresholdRate cohW 1 = 1 / cohW := by
  rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]

/-- Every level of the tower is scheduled. -/
theorem isSched_towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ) (k : ℕ) :
    IsSched (towerW C τ k).prog (timeW C τ k) := by
  induction k with
  | zero => exact hτ
  | succ k ih =>
    rw [timeW_succ]
    exact isSched_wprog (isSched_sftTime _ _ (isSched_fixC ih))

/-- At every level of the tower no alive qubit waits. -/
theorem isFull_towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (hfull : IsFull C.prog τ) (k : ℕ) :
    IsFull (towerW C τ k).prog (timeW C τ k) := by
  cases k with
  | zero => exact hfull
  | succ k =>
    rw [timeW_succ]
    exact isFull_wprog _ _

/-- The locations of every level of the tower act on prepared qubits. -/
theorem prepFirstH_towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hC : PrepFirstH C.gates ∅ C.prog) (k : ℕ) :
    PrepFirstH (towerW C τ k).gates ∅ (towerW C τ k).prog := by
  induction k with
  | zero => exact hC
  | succ k ih =>
    rw [towerW_succ]
    exact prepFirstH_wfill _ _ (isSched_sftTime _ _ (isSched_fixC (isSched_towerW C τ hτ k)))
      (prepFirstH_sft_fixC _ ih)

omit [NormedSpace ℝ E] in
/-- The weight pushed from the level `m + 1` is the weight pushed from the level `m` of the
bad locations of the attributed locations. -/
theorem pushW_succ (C : STower.Circuit Out) (τ : C.L → ℕ) (m : ℕ)
    (Wt : Finset (towerW C τ (m + 1)).L → E) :
    pushW C τ (m + 1) Wt = pushW C τ m
      (NonMarkovianLevel.levelWeight (badX (towerW C τ m).fixC.nodup) (AddMonoidHom.id E)
        (NonMarkovianLevel.levelWeight
          (fun Φ : Finset (towerW C τ (m + 1)).L => Φ.image (wattr (sft (towerW C τ m).fixC).prog
            (sftTime (towerW C τ m).fixC (timeW C τ m)))) (AddMonoidHom.id E) Wt)) := by
  funext Ω
  simp only [pushW, NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
  refine (sum_filter_comp_eq (fun Φ : Finset (towerW C τ (m + 1)).L =>
    badX (towerW C τ m).fixC.nodup (Φ.image (wattr (sft (towerW C τ m).fixC).prog
      (sftTime (towerW C τ m).fixC (timeW C τ m))))) (cbadW C τ m) Wt Ω).trans ?_
  refine sum_congr rfl fun Ψ _ => ?_
  exact sum_filter_comp_eq _ (badX (towerW C τ m).fixC.nodup) Wt Ψ

/-- **Lemma 15.7 for the amplitudes at every level of the tower with its waiting steps,
concatenated**: if the fault-path operators of the level `m` are locally bounded with the uniform
rate `q ≤ q₀ ≤ p_th = 1 / c`, `c = QHam.cohW`, the operators pushed to the level `0` are locally
bounded with the rate `p_th (q / p_th) ^ (2 ^ m)`. -/
theorem isLocallyBounded_pushW (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) {q₀ : ℝ} (hth : q₀ ≤ 1 / cohW) :
    ∀ (m : ℕ) (Wt : Finset (towerW C τ m).L → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (pushW C τ m Wt) fun _ => NonMarkovianLevel.towerRate cohW 1 q m := by
  have hc := cohW_pos
  have hcS := cohS_pos
  have hcW : cohW = 3600 ^ 2 * cohS := by rw [cohW, fillBound]; norm_num
  intro m
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    have h : pushW C τ 0 Wt = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, NonMarkovianLevel.towerRate_zero hc]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hqc : q ≤ 1 / cohW := hle.trans hth
    have hcq : cohW * q ≤ 1 := by
      rw [le_div_iff₀ hc] at hqc
      linarith
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 + q) ^ fillBound - 1 := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by
      have : 1 ≤ (1 + q) ^ fillBound := one_le_pow₀ (by linarith)
      linarith
    have hcq' := hcq
    rw [cohW_eq] at hcq'
    have hfb : (fillBound : ℝ) = 1800 := by norm_num [fillBound]
    have hr1 : r ≤ 3600 * q := by
      have h := one_add_pow_sub_one_le fillBound hq (by rw [hfb]; linarith)
      rw [hfb] at h
      linarith
    have hsmall : (1 + 4 * r) ^ 810 ≤ 2 := by
      refine small_cohS hr0 ?_
      linarith
    have hF := isSched_fixC (isSched_towerW C τ hτ m)
    have hFf := isFull_fixC (isFull_towerW C τ hfull m)
    have himg := isLocallyBounded_image (E := E)
      (wattr (sft (towerW C τ m).fixC).prog (sftTime (towerW C τ m).fixC (timeW C τ m)))
      hq hW (n := fillBound) (card_wattr_fibre_le _ _ hF hFf)
    rw [← hr] at himg
    have hstep := DagExRec.Wiring.isLocallyBounded_bad
      (W := wir (towerW C τ m).fixC.nodup) (Le := Bool × HLoc) (Lg := fun _ => HLoc) (t := 1) hr0
      himg (fun j => card_exRec_le (towerW C τ m).fixC.toHCircuit.toCircuit j _) hsmall
    have hle2 : CoherentTower.truncRate 810 1 r ≤ cohW * q ^ (1 + 1) := by
      refine (CoherentTower.truncRate_le (t := 1) hr0 hsmall).trans ?_
      change cohS * r ^ (1 + 1) ≤ _
      have : r ^ (1 + 1) ≤ (3600 * q) ^ (1 + 1) := pow_le_pow_left₀ hr0 hr1 _
      calc cohS * r ^ (1 + 1) ≤ cohS * (3600 * q) ^ (1 + 1) :=
            mul_le_mul_of_nonneg_left this hcS.le
        _ = cohW * q ^ (1 + 1) := by rw [hcW]; ring
    have hstep' := NonMarkovianLevel.IsLocallyBounded.mono_const hstep
      (CoherentTower.truncRate_nonneg _ _ hr0) hle2
    have hq' : 0 ≤ cohW * q ^ (1 + 1) := by positivity
    have hle' : cohW * q ^ (1 + 1) ≤ q₀ := by
      refine (CoherentTower.mul_pow_le_self hc (r := 1 + 1) (by omega) hq ?_).trans hle
      rw [Nat.add_sub_cancel, thresholdRate_cohW]
      exact hqc
    have h := ih _ (cohW * q ^ (1 + 1)) hq' hle' hstep'
    rw [pushW_succ]
    refine fun S => (h S).trans (le_of_eq ?_)
    congr 1
    rw [BitTower.towerRate_eq_iterate' 1 hc le_rfl,
      BitTower.towerRate_eq_iterate' 1 hc le_rfl, Function.iterate_succ_apply]

/-- **The bad part of the tower with its waiting steps**: the sum of the fault-path operators
over the fault paths with a nonempty level-`0` fault path has norm at most `(1 + p_m) ^ T - 1`,
`T` the number of locations of `C`. -/
theorem norm_sum_cbadW_ne_le (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hth : q₀ ≤ 1 / cohW) (m : ℕ)
    (Wt : Finset (towerW C τ m).L → E) (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbadW C τ m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate cohW 1 q₀ m) ^ Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_pushW C τ hτ hfull hth m Wt q₀ hq₀ le_rfl hW)
  rw [prod_const, card_univ] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  unfold pushW
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (cbadW C τ m)
    (fun Φ => if cbadW C τ m Φ ≠ ∅ then Wt Φ else 0)]
  refine sum_congr rfl fun Ω _ => ?_
  by_cases h : Ω.Nonempty
  · rw [ite_eq_left h]
    refine sum_congr rfl fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_left (ne_empty_iff_nonempty.mpr h)]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_right fun h' => h (ne_empty_iff_nonempty.mp h')]

end Weights

/-- **The overhead of the tower with its waiting steps**: the level `k` has at most
`810000 ^ k` times the locations of `C`. -/
theorem card_towerW_le (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) (k : ℕ) :
    Fintype.card (towerW C τ k).L ≤ 810000 ^ k * Fintype.card C.L := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_rfl
  | succ k ih =>
    set F := (towerW C τ k).fixC
    set τ' := sftTime F (timeW C τ k)
    have hF := isSched_fixC (isSched_towerW C τ hτ k)
    have hFf := isFull_fixC (isFull_towerW C τ hfull k)
    have h1 : Fintype.card ((sft F).L ⊕ WCell (sft F).prog τ') ≤
        fillBound * Fintype.card (sft F).L := by
      have h := card_eq_sum_card_fiberwise (s := univ) (t := univ)
        (f := wattr (sft F).prog τ') fun _ _ => mem_univ _
      rw [card_univ] at h
      rw [h]
      calc ∑ b, #{a | wattr (sft F).prog τ' a = b} ≤ ∑ _b : (sft F).L, fillBound :=
            sum_le_sum fun s _ => card_wattr_fibre_le F (timeW C τ k) hF hFf s
        _ = fillBound * Fintype.card (sft F).L := by
          rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    have h2 : Fintype.card (sft F).L ≤ 450 * Fintype.card (towerW C τ k).L := card_sft_le F
    change Fintype.card ((sft F).L ⊕ WCell (sft F).prog τ') ≤ _
    calc _ ≤ fillBound * (450 * (810000 ^ k * Fintype.card C.L)) :=
          h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ ih)))
      _ = 810000 ^ (k + 1) * Fintype.card C.L := by rw [fillBound, pow_succ]; ring

end QHam

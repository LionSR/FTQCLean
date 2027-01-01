/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Automata.AsyncNoise
import FTQCLean.FT.LocalDecoder.SweepRule.Unitary.Reduction

/-!
# A threshold for the measurement-free circuit, for Pauli frames

`frame_threshold`: with local stochastic Pauli noise on all locations of the circuit of `Frame.lean`
the encoded state of the 4D toric code survives. The proof reduces each sector to the threshold
theorem for Toom's rule, `SweepRule.Dim.threshold`.

**Constants.** One faulty location causes at most `7` new errors and measurement errors of one
sector (`card_effects_le`). The two sectors are treated one after the other, so faults that act on
both are not counted twice. Each new error has at most `causes = 1368576` possible locations; this
number is very crude. So noise of the rate `p` gives noise of the rate `causes * p ^ (1 / 7)`.
-/

open Finset

namespace SweepRule.Unitary

variable {L T : ℕ}

/-- The locations of `T` rounds: the half round, the step, and the cell of the gate. In a step with
gates a data qubit has a location of its own as well, so more faults are allowed than necessary. -/
abbrev CLoc (T L : ℕ) := (Fin (2 * T) × Fin 11) × Cell 4 L

/-- The location can cause the fault `z` of the sector `s`. -/
def Causes (s : ℕ) (l : CLoc T L) (z : Loc (T + 1) 4 L) : Prop :=
  ∃ q ∈ supp (stepAt l.1.2) l.2, Rel s l.1.1 l.1.2 q z.1 z.2

/-! ### At most seven effects -/

theorem step_cases (m : Fin 11) : (∀ b s, stepAt m = .cx b s → (m : ℕ) ≤ 6) ∧
    ∀ k, stepAt m = .ccz k → 8 ≤ (m : ℕ) := by
  fin_cases m <;> simp [stepAt]

/-- A sum over the qubits of a location. Data qubits count at most `a`, ancillas at most `b`. -/
theorem sum_supp_le (m : Fin 11) (c : Cell 4 L) (g : Cell 4 L → ℕ) {a b : ℕ}
    (h : ∀ q, g q ≤ if #q.2 = 2 then a else if #q.2 = 1 then b else 0)
    (hs : (m : ℕ) ≤ 6 → a + b ≤ 7) (hl : 7 ≤ (m : ℕ) → a + 2 * b ≤ 7) :
    ∑ q ∈ supp (stepAt m) c, g q ≤ 7 := by
  have hab : a + b ≤ 7 := by
    by_cases h : (m : ℕ) ≤ 6
    · exact hs h
    · have := hl (by omega)
      omega
  have h1 : ∀ v i, g (v, {i}) ≤ b := fun v i => (h _).trans (by simp)
  have h2 : ∀ q : Cell 4 L, #q.2 = 2 → g q ≤ a := fun q hq => (h q).trans (by rw [ite_eq_left hq])
  have hc : ∑ q ∈ {c}, g q ≤ 7 := by
    rw [sum_singleton]
    exact (h c).trans (by split_ifs <;> omega)
  have hins : ∀ (S : Finset (Cell 4 L)), ∑ q ∈ insert c S, g q ≤ g c + ∑ q ∈ S, g q := fun S => by
    by_cases hS : c ∈ S
    · rw [insert_eq_of_mem hS]
      omega
    · rw [sum_insert hS]
  cases hσ : stepAt m with
  | prep => exact hc
  | had => exact hc
  | cx b' s =>
    unfold supp
    split_ifs with h3
    · obtain ⟨v, S⟩ := c
      obtain ⟨i, rfl⟩ := card_eq_one.1 h3
      have h4 := h1 v i
      have h5 := h2 (v - sh s (par i b'), insert (par i b') {i}) (card_pair (par_ne i b'))
      refine (hins _).trans ?_
      rw [image_singleton, sum_singleton]
      dsimp only
      omega
    · exact hc
  | ccz k =>
    have hm := hl (by have := (step_cases m).2 k hσ; omega)
    unfold supp
    split_ifs with h3
    · have h4 := h2 c h3.1
      have h5 : ∑ q ∈ c.2.image fun i => ((c.1, {i}) : Cell 4 L), g q ≤ 2 * b := by
        refine (sum_le_card_nsmul _ _ b fun q hq => ?_).trans
          (Nat.mul_le_mul_right b (card_image_le.trans h3.1.le))
        obtain ⟨i, -, rfl⟩ := mem_image.1 hq
        exact h1 _ i
      exact (hins _).trans ((add_le_add h4 h5).trans hm)
    · exact hc

theorem card_of_nearM {m : ℕ} {q d : Cell 4 L} (h : d ∈ nearM m q) : #d.2 = 1 := by
  unfold nearM at h
  split_ifs at h with h1 h2
  · obtain ⟨i, -, h⟩ := mem_biUnion.1 h
    obtain ⟨j, -, h⟩ := mem_biUnion.1 h
    obtain ⟨s, -, rfl⟩ := mem_image.1 h
    exact card_singleton i
  · rw [mem_singleton.1 h, h2.1]
  · simp at h

theorem card_of_nearW {m : ℕ} {q d : Cell 4 L} (h : d ∈ nearW m q) : #d.2 = 2 := by
  unfold nearW at h
  split_ifs at h with h1 h2
  · rw [mem_singleton.1 h, h1]
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
    rw [card_insert_of_notMem (mem_compl.1 hj), h2.1]
  · simp at h

open Classical in
/-- **One location causes at most seven faults of one sector.** -/
theorem card_effects_le [NeZero L] (s : ℕ) (l : CLoc T L) :
    #(univ.filter fun z : Loc (T + 1) 4 L => Causes s l z) ≤ 7 := by
  obtain ⟨⟨h, m⟩, c⟩ := l
  let F : Cell 4 L → Finset (Cell 4 L) := fun q => if (h : ℕ) % 2 = s % 2 then
    nearM m q ∪ nearW m q else (nearU m q).image dualCell
  have hF : ∀ q, #(F q) ≤ if #q.2 = 2 then
      if (h : ℕ) % 2 = s % 2 then if (m : ℕ) ≤ 6 then 5 else 1 else 1 else if #q.2 = 1 then
      if (h : ℕ) % 2 = s % 2 then if (m : ℕ) ≤ 7 then 1 else 3 else if (m : ℕ) ≤ 6 then 6 else 0
      else 0 := fun q => by
    by_cases hp : (h : ℕ) % 2 = s % 2 <;> simp only [F, hp, ite_true, ite_false]
    · exact (card_near m q).1
    · exact card_image_le.trans (card_near m q).2
  refine (card_le_card_of_injOn (t := (supp (stepAt m) c).biUnion F) (fun z => z.2) (fun z hz => ?_)
    fun z hz z' hz' hzz => ?_).trans (card_biUnion_le.trans (sum_supp_le m c _ hF (fun hm => ?_)
      fun hm => ?_))
  · obtain ⟨q, hq, h1⟩ := (mem_filter.1 hz).2
    refine mem_biUnion.2 ⟨q, hq, ?_⟩
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1
    · simpa only [F, ite_eq_left (by omega : (h : ℕ) % 2 = s % 2)] using mem_union_left _ h2
    · simpa only [F, ite_eq_left (by omega : (h : ℕ) % 2 = s % 2)] using mem_union_right _ h2
    · simp only [F, ite_eq_right (by omega : ¬ (h : ℕ) % 2 = s % 2)]
      exact mem_image.2 ⟨_, h2, Dim.dualCell_dualCell _⟩
  · obtain ⟨q, -, h1⟩ := (mem_filter.1 hz).2
    obtain ⟨q', -, h2⟩ := (mem_filter.1 hz').2
    have hzz : z.2 = z'.2 := hzz
    refine Prod.ext (Fin.ext ?_) hzz
    rw [← hzz] at h2
    rcases h1 with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ <;>
      rcases h2 with ⟨h2, h4⟩ | ⟨h2, h4⟩ | ⟨h2, h4⟩ <;> dsimp only at h1 h2 <;>
      first
        | omega
        | (have := card_of_nearM h3; have := card_of_nearW h4; omega)
        | (have := card_of_nearW h3; have := card_of_nearM h4; omega)
  · split_ifs <;> omega
  · split_ifs <;> omega

/-! ### The number of causes -/

/-- All cells whose corner is at distance at most 1 in one direction. -/
def ball (d : Cell 4 L) : Finset (Cell 4 L) :=
  univ.image fun x : Option (Fin 4 × Bool) × Finset (Fin 4) =>
    (d.1 + x.1.elim 0 fun y => if y.2 then e y.1 else -e y.1, x.2)

theorem card_ball (d : Cell 4 L) : #(ball d) ≤ 144 :=
  card_image_le.trans (by simp)

theorem mem_ball {c d : Cell 4 L} (h : c.1 = d.1 ∨ ∃ s j, c.1 = d.1 + sh s j ∨ c.1 = d.1 - sh s j) :
    c ∈ ball d := by
  have h0 : c.1 = d.1 → c ∈ ball d := fun h =>
    mem_image.2 ⟨(none, c.2), mem_univ _, Prod.ext (by simp [h]) rfl⟩
  rcases h with h | ⟨s, j, h⟩
  · exact h0 h
  · cases s with
    | false => exact h0 (by simpa [sh] using h)
    | true =>
      rcases h with h | h
      · exact mem_image.2 ⟨(some (j, true), c.2), mem_univ _, Prod.ext (by simp [h, sh]) rfl⟩
      · exact mem_image.2 ⟨(some (j, false), c.2), mem_univ _,
          Prod.ext (by simp [h, sh, sub_eq_add_neg]) rfl⟩

theorem mem_ball_supp {σ : Step} {c q : Cell 4 L} (h : q ∈ supp σ c) : c ∈ ball q := by
  have h0 : ∀ q ∈ ({c} : Finset (Cell 4 L)), c ∈ ball q := fun q hq =>
    mem_ball (.inl (congrArg Prod.fst (mem_singleton.1 hq)).symm)
  cases σ with
  | prep => exact h0 q h
  | had => exact h0 q h
  | cx b s =>
    unfold supp at h
    split_ifs at h
    · rcases mem_insert.1 h with h | h
      · exact h0 q (mem_singleton.2 h)
      · obtain ⟨i, -, rfl⟩ := mem_image.1 h
        exact mem_ball (.inr ⟨s, par i b, .inl (sub_add_cancel c.1 _).symm⟩)
    · exact h0 q h
  | ccz m =>
    unfold supp at h
    split_ifs at h
    · rcases mem_insert.1 h with h | h
      · exact h0 q (mem_singleton.2 h)
      · obtain ⟨i, -, rfl⟩ := mem_image.1 h
        exact mem_ball (.inl rfl)
    · exact h0 q h

theorem mem_ball_near {m : ℕ} {q d : Cell 4 L} (h : d ∈ nearM m q ∪ nearW m q ∪ nearU m q) :
    q ∈ ball d := by
  have h1 : d ∈ edg q ∨ d ∈ fwd q ∨ d ∈ cof q ∨ d = q := by
    simp only [nearM, nearW, nearU, mem_union] at h
    split_ifs at h <;> simp_all <;> tauto
  rcases h1 with h | h | h | rfl
  · obtain ⟨i, -, h⟩ := mem_biUnion.1 h
    obtain ⟨j, -, h⟩ := mem_biUnion.1 h
    obtain ⟨s, -, rfl⟩ := mem_image.1 h
    exact mem_ball (.inr ⟨s, j, .inr (add_sub_cancel_right _ _).symm⟩)
  · obtain ⟨j, -, rfl⟩ := mem_image.1 h
    exact mem_ball (.inl rfl)
  · obtain ⟨j, -, h⟩ := mem_biUnion.1 h
    obtain ⟨s, -, rfl⟩ := mem_image.1 h
    exact mem_ball (.inr ⟨s, j, .inl (sub_add_cancel _ _).symm⟩)
  · exact mem_ball (.inl rfl)

/-- The bound for the number of causes: 3 half rounds, 11 steps, and `288 * 144` cells. -/
def causes : ℕ := 3 * 11 * (288 * 144)

open Classical in
theorem card_causes_le [NeZero L] (s : ℕ) (z : Loc (T + 1) 4 L) :
    #(univ.filter fun l : CLoc T L => Causes s l z) ≤ causes := by
  let H : Finset (Fin (2 * T)) := univ.filter fun h => (h : ℕ) ∈ Icc (2 * z.1 + s - 2) (2 * z.1 + s)
  have hH : #H ≤ 3 := (card_le_card_of_injOn (t := Icc (2 * (z.1 : ℕ) + s - 2) (2 * z.1 + s))
    Fin.val (fun h hh => (mem_filter.1 hh).2) fun _ _ _ _ h => Fin.ext h).trans (by
      rw [Nat.card_Icc]; omega)
  have hsub : (univ.filter fun l : CLoc T L => Causes s l z) ⊆
      (H ×ˢ univ) ×ˢ (ball z.2 ∪ ball (dualCell z.2)).biUnion ball := by
    rintro ⟨⟨h, m⟩, c⟩ hl
    obtain ⟨q, hq, hr⟩ := (mem_filter.1 hl).2
    have h1 : (h : ℕ) ∈ Icc (2 * (z.1 : ℕ) + s - 2) (2 * z.1 + s) := mem_Icc.2 (by
      rcases hr with hr | hr | hr <;> dsimp only at hr <;> omega)
    have h2 : c ∈ ball q := mem_ball_supp hq
    have h3 : q ∈ ball z.2 ∪ ball (dualCell z.2) := mem_union.2 (by
      rcases hr with hr | hr | hr
      · exact .inl (mem_ball_near (mem_union_left _ (mem_union_left _ hr.2)))
      · exact .inl (mem_ball_near (mem_union_left _ (mem_union_right _ hr.2)))
      · exact .inr (mem_ball_near (mem_union_right _ hr.2)))
    have h4 : h ∈ H := mem_filter.2 ⟨mem_univ _, h1⟩
    simp only [mem_product, mem_univ, h4, true_and]
    rw [mem_biUnion]
    exact ⟨q, h3, h2⟩
  refine (card_le_card hsub).trans ?_
  rw [card_product, card_product, card_univ, Fintype.card_fin, causes]
  have h1 := card_ball z.2
  have h2 := card_ball (dualCell z.2)
  have h3 := card_union_le (ball z.2) (ball (dualCell z.2))
  have h4 := card_biUnion_le_card_mul (ball z.2 ∪ ball (dualCell z.2)) ball 144
    fun q _ => card_ball q
  generalize #((ball z.2 ∪ ball (dualCell z.2)).biUnion ball) = x at *
  have h5 : x ≤ 288 * 144 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_right 11 hH) h5

/-! ### The theorem -/

/-- The Pauli errors `P` act only on qubits of the faulty locations `Φ`. After the step `m` of the
half round `h` the error is `P h m`, arbitrary and correlated. -/
def Compat (P : ℕ → ℕ → Frame L) (Φ : Finset (CLoc T L)) : Prop :=
  ∀ h, ∀ m < 11, ∀ k q, P h m k q ≠ 0 →
    ∃ l ∈ Φ, (l.1.1 : ℕ) = h ∧ (l.1.2 : ℕ) = m ∧ q ∈ supp (stepAt m) l.2

/-- **The encoded state is restored** after `n` rounds: the `Z` errors of the data are a boundary of
3-cells and the `X` errors a coboundary of edges, so both are products of checks. -/
def Restored (P : ℕ → ℕ → Frame L) (n : ℕ) : Prop :=
  (∃ C, IsChain 3 C ∧ boundary C = fun c => if #c.2 = 2 then st P (2 * n) false c else 0) ∧
    ∃ C, IsChain 1 C ∧ Dim.coboundary C = fun c => if #c.2 = 2 then st P (2 * n) true c else 0

variable [NeZero L] {P : ℕ → ℕ → Frame L} {Φ : Finset (CLoc T L)}

open Classical in
/-- The faults of the sector `s` for Toom's rule. -/
noncomputable def faultSet (P : ℕ → ℕ → Frame L) (T s : ℕ) : Finset (Loc (T + 1) 4 L) :=
  univ.filter fun z => newE P s z.1 z.2 ≠ 0 ∨ measE P s z.1 z.2 ≠ 0

omit [NeZero L] in
theorem exists_mem_of_ne (hP : Compat P Φ) {s : ℕ} (hs : s ≤ 1) {t : ℕ} {d : Cell 4 L}
    (h : newE P s t d ≠ 0 ∨ measE P s t d ≠ 0) :
    ∃ ht : t < T + 1, ∃ l ∈ Φ, Causes s l (⟨t, ht⟩, d) := by
  obtain ⟨h, m, hm, k, q, h1, h2⟩ := h.elim (exists_cause_newE hs) exists_cause_measE
  obtain ⟨⟨⟨h', m'⟩, c⟩, hl, rfl, rfl, hq⟩ := hP h m hm k q h1
  refine ⟨?_, _, hl, q, hq, h2⟩
  have := h'.isLt
  rcases h2 with h2 | h2 | h2 <;> dsimp only at h2 <;> omega

/-- The process of a sector is the noisy process of Toom's rule for the set `faultSet`. -/
theorem errors_faultSet (hP : Compat P Φ) {s : ℕ} (hs : s ≤ 1) :
    Dim.newErrors (faultSet P T s) = newE P s ∧
      Dim.measurementErrors (faultSet P T s) = measE P s := by
  have h1 : ∀ a : F2, a ≠ 0 → 1 = a := by decide
  have hN : ∀ t d, #d.2 ≠ 2 → newE P s t d = 0 := fun t d hd => by
    cases t <;> simp [newE, obs, correction, hd]
  have hM : ∀ t d, #d.2 ≠ 1 → measE P s t d = 0 := fun t d hd => ite_eq_right hd
  refine ⟨?_, ?_⟩ <;> funext t d
  · unfold Dim.newErrors
    split_ifs with h
    · obtain ⟨hd, ht, h⟩ := h
      exact h1 _ ((mem_filter.1 h).2.resolve_right fun h => h (hM t d (by omega)))
    · by_contra h2
      obtain ⟨ht, -⟩ := exists_mem_of_ne hP hs (.inl (Ne.symm h2))
      exact h ⟨by_contra fun h3 => h2 (hN t d h3).symm, ht,
        mem_filter.2 ⟨mem_univ _, .inl (Ne.symm h2)⟩⟩
  · unfold Dim.measurementErrors
    split_ifs with h
    · obtain ⟨hd, ht, h⟩ := h
      exact h1 _ ((mem_filter.1 h).2.resolve_left fun h => h (hN t d (by omega)))
    · by_contra h2
      obtain ⟨ht, -⟩ := exists_mem_of_ne hP hs (.inr (Ne.symm h2))
      exact h ⟨by_contra fun h3 => h2 (hM t d h3).symm, ht,
        mem_filter.2 ⟨mem_univ _, .inr (Ne.symm h2)⟩⟩

/-- The condition of the threshold theorem for one sector. -/
def Good (L T : ℕ) (Ψ : Finset (Loc (T + 1) 4 L)) : Prop := ∃ C, IsChain 3 C ∧
  boundary C =
    Dim.errors (fun _ => toomRule) (Dim.newErrors Ψ) (Dim.measurementErrors Ψ) (T + 1 + L)

theorem restored_of_good (hP : Compat P Φ) (h0 : Good L T (faultSet P T 0))
    (h1 : Good L T (faultSet P T 1)) : Restored P (T + 1 + L) := by
  have hL := NeZero.pos L
  have key : ∀ s ≤ 1, Good L T (faultSet P T s) →
      ∃ C, IsChain 3 C ∧ boundary C = obs P (2 * (T + 1 + L) + s) := by
    rintro s hs ⟨C, hC, h⟩
    have h2 : newE P s (T + 1 + L) = 0 := funext fun d => by
      by_contra h3
      obtain ⟨ht, -⟩ := exists_mem_of_ne hP hs (.inl h3)
      omega
    rw [(errors_faultSet hP hs).1, (errors_faultSet hP hs).2] at h
    exact ⟨C, hC, by rw [h, ← errors_add_newE, h2, add_zero]⟩
  refine ⟨key 0 (by omega) h0, ?_⟩
  obtain ⟨C, hC, h⟩ := key 1 le_rfl h1
  refine ⟨Dim.dual C, fun c hc => (Dim.card_dualCell c (k := 3) rfl).1 (hC _ hc), ?_⟩
  rw [← Dim.dual_boundary, h]
  funext c
  have hc : #(dualCell c).2 = 2 ↔ #c.2 = 2 := Dim.card_dualCell c rfl
  by_cases h2 : #c.2 = 2
  swap
  · exact (ite_eq_right (hc.not.2 h2)).trans (ite_eq_right h2).symm
  refine (ite_eq_left (hc.2 h2)).trans (Eq.trans ?_ (ite_eq_left h2).symm)
  -- the last half round has no faults
  have h0 : ∀ m < 11, ∀ k q, P (2 * (T + 1 + L)) m k q = 0 := fun m hm k q => by
    by_contra h2
    obtain ⟨l, -, h3, -⟩ := hP _ m hm k q h2
    have := l.1.1.isLt
    omega
  rw [st_succ, Bool.not_false, Dim.dualCell_dualCell]
  exact run_spread h2 (fun m hm => h0 m hm _ _) fun _ _ _ _ _ m hm => h0 m (by omega) _ _

open Classical in
/-- **Toom's rule on the 4D toric code without measurement has a threshold**, for Pauli frames.

The circuit is the one of `Frame.lean`: ancillas prepared anew, CNOT, Hadamard and `CCZ` gates, no
measurement. Let the set of faulty locations in `T` rounds (preparations, gates, waiting qubits) be
local stochastic with the rate `p ≤ r ^ 7`. Then `L + 1` rounds without faults follow. Except with
the probability on the right, the encoded state is restored **for all Pauli errors** on the qubits
of the faulty locations. The bound is `2 (T + 1) L^4 ε^(c L)`, `ε = causes * r / thresholdRate 4`.
So there is a threshold for `p`, the number `(thresholdRate 4 / causes) ^ 7`, which is tiny.

*Limits.* Pauli errors only. The action of the gates on frames is a definition, see `Frame.lean`;
`circuit_threshold` in `Circuit.lean` is the theorem for state vectors.
The state is perfect at the beginning, and the last `L + 1` rounds have no faults. -/
theorem frame_threshold (hL : 8 ≤ L) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r ≤ 1)
    (hpr : p ≤ r ^ 7) (hθ : causes * r ≤ Dim.thresholdRate 4) {w : Finset (CLoc T L) → ℝ}
    (hw : IsLocalStochastic w fun _ => p) :
    ∑ Φ with ¬ ∀ P, Compat P Φ → Restored P (T + 1 + L), w Φ ≤
      2 * ((T + 1 : ℕ) * L ^ 4 * (causes * r / Dim.thresholdRate 4) ^
        (((L / 4 : ℕ) : ℝ) / (2 * Dim.rate 4 * Dim.placeCount 4))) := by
  have key : ∀ s ≤ 1, ∑ Φ with ∃ P, Compat P Φ ∧ ¬ Good L T (faultSet P T s), w Φ ≤
      (T + 1 : ℕ) * L ^ 4 * (causes * r / Dim.thresholdRate 4) ^
        (((L / 4 : ℕ) : ℝ) / (2 * Dim.rate 4 * Dim.placeCount 4)) := by
    intro s hs
    -- the worst Pauli errors for each set of faults
    let g : Finset (CLoc T L) → Finset (Loc (T + 1) 4 L) := fun Φ =>
      if h : ∃ P, Compat P Φ ∧ ¬ Good L T (faultSet P T s) then faultSet h.choose T s else ∅
    have h1 := hw.of_causes hp hr.le hr1 hpr g (fun z => univ.filter fun l => Causes s l z)
      (card_causes_le s) (fun l => by simpa using card_effects_le s l) fun Φ z hz => by
        by_cases h : ∃ P, Compat P Φ ∧ ¬ Good L T (faultSet P T s)
        · simp only [g, dite_eq_left h] at hz
          obtain ⟨_, l, hl, h2⟩ := exists_mem_of_ne h.choose_spec.1 hs (mem_filter.1 hz).2
          exact ⟨l, mem_filter.2 ⟨mem_univ _, h2⟩, hl⟩
        · simp [g, dite_eq_right h] at hz
    have h2 := Dim.threshold (φ := fun _ => toomRule) (by norm_num) hL
      (fun _ => Dim.isEroding_toomRule) h1 (mul_pos (by norm_num [causes]) hr) hθ
    rw [sum_pathPushWeight] at h2
    refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ).trans h2
    have h := (mem_filter.1 hΦ).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    simp only [g, dite_eq_left h]
    exact h.choose_spec.2
  refine le_trans ?_ ((sum_union_inter.le.trans (add_le_add (key 0 (by omega))
    (key 1 le_rfl))).trans (two_mul _).ge)
  refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ).trans
    (le_add_of_nonneg_right (sum_nonneg fun Φ _ => hw.nonneg Φ))
  have h := (mem_filter.1 hΦ).2
  push Not at h
  obtain ⟨P, hP, h⟩ := h
  by_cases h0 : Good L T (faultSet P T 0)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, P, hP, fun h1 =>
      h (restored_of_good hP h0 h1)⟩)
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, P, hP, h0⟩)

end SweepRule.Unitary

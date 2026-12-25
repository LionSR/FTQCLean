/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.QuarticLift
import FTQCLean.Clifford.TCount.Construction

/-!
# Cycles of `CCZ` blocks do not attain the sharing floor

For a product of `CCZ` gates on the blocks of a linear 3-uniform hypergraph covering the data
qubits, the isotropy floor is `2n + 1` (`TCount.Circuit.sharing_floor`). Mazumder
(arXiv:2610.01024v3, Conjecture 40, "dichotomy for the sharing floor") conjectures that it is
attained exactly when every connected component of the block-overlap graph satisfies
`η_C = m_C - 1`, i.e. when the incidence graph of blocks and qubits is a forest.

This file proves that a chordless cycle of blocks obstructs the floor: the quartic lifting
system has no solution, so every Hadamard-free circuit needs at least `2n + 2` `T` gates.

* `TCount.not_liftable_of_cycle`: a cycle `C_0, …, C_r` (`r ≥ 4`, so at least five blocks)
  with `C_0 = {u_r, u_0, p}`, `C_i = {u_{i-1}, u_i, w_i}`, where `p` is adjacent to none of
  `u_1, …, u_{r-1}`, `w_1` is not adjacent to `w_r`, and `u_1` is not adjacent to `u_{r-1}`.
  These hold for a shortest cycle of the hypergraph of length at least five.
* `TCount.Circuit.cycle_tCount_ge`: the corresponding `T`-count bound `2n + 2`.

The certificate: with `s_i = α^{u_i p}_{u_i}`, the blocks `C_2, …, C_{r-1}` give
`s_1 = ⋯ = s_{r-1}`; the blocks `C_1` and `C_r` give
`α^{u_0 p}_{u_0} = s_1 + α^{u_1 w_1}_{u_r}` and `α^{u_r p}_{u_r} = s_{r-1} + α^{u_{r-1} w_r}_{u_0}`;
the quadruple `(u_1, w_1, u_{r-1}, w_r)` gives `α^{u_1 w_1}_{u_r} = α^{u_{r-1} w_r}_{u_0}`; and
the block `C_0` gives `α^{p u_0}_{u_0} + α^{p u_r}_{u_r} = 1`. The sum is `0 = 1`.

This direction of the conjecture was not proved in arXiv:2610.01024v3.
-/

namespace TCount

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Two qubits are adjacent when some block contains both. -/
def Adjacent (blocks : Finset (Finset D)) (x y : D) : Prop := ∃ B ∈ blocks, x ∈ B ∧ y ∈ B

section Sums

variable {blocks : Finset (Finset D)}

omit [Fintype D] in
lemma cubicForm_blockForm_symm (a b c : D) :
    cubicForm (blockForm blocks) a b c = cubicForm (blockForm blocks) b a c ∧
    cubicForm (blockForm blocks) a b c = cubicForm (blockForm blocks) a c b := by
  constructor
  · simp only [cubicForm, blockForm]
    have : ({a, b, c} : Finset D) = {b, a, c} := by ext; simp; tauto
    rw [this]
    exact if_congr (by constructor <;> intro h <;> exact ⟨Ne.symm h.1, h.2.2, h.2.1⟩) rfl rfl
  · simp only [cubicForm, blockForm]
    have : ({a, b, c} : Finset D) = {a, c, b} := by ext; simp; tauto
    rw [this]
    exact if_congr (by constructor <;> intro h <;> exact ⟨h.2.1, h.1, Ne.symm h.2.2⟩) rfl rfl

/-- Summing against the cubic form of the blocks in the last two slots picks the third vertex of
the block through the two qubits. -/
lemma sum_cubicForm_of_mem
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    {e0 c g : D} (he : ({e0, c, g} : Finset D) ∈ blocks) (h1 : e0 ≠ c) (h2 : e0 ≠ g)
    (h3 : c ≠ g) (x : D → ZMod 2) :
    ∑ e, x e * cubicForm (blockForm blocks) e c g = x e0 := by
  rw [sum_eq_single e0]
  · simp [cubicForm, blockForm, h1, h2, h3, he]
  · intro e _ hne
    simp only [cubicForm, blockForm]
    split_ifs with hd hm
    · exfalso
      have hne' : ({e, c, g} : Finset D) ≠ {e0, c, g} := by
        intro h
        have : e ∈ ({e0, c, g} : Finset D) := h ▸ mem_insert_self e _
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h
        · exact hne h
        · exact hd.1 h
        · exact hd.2.1 h
      have := hlin _ hm _ he hne'
      have hsub : ({c, g} : Finset D) ⊆ {e, c, g} ∩ {e0, c, g} := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp
      have := card_le_card hsub
      rw [card_pair h3] at this
      omega
    · simp
    · simp
  · simp

omit [Fintype D] in
lemma cubicForm_eq_zero_of_not_adjacent {c g : D} (h : ¬ Adjacent blocks c g) (e : D) :
    cubicForm (blockForm blocks) e c g = 0 := by
  simp only [cubicForm, blockForm]
  split_ifs with hd hm
  · exact absurd ⟨_, hm, by simp, by simp⟩ h
  · rfl
  · rfl

omit [Fintype D] in
lemma cubicForm_blockForm_rot (a b c : D) :
    cubicForm (blockForm blocks) a b c = cubicForm (blockForm blocks) c a b := by
  rw [(cubicForm_blockForm_symm a b c).2, (cubicForm_blockForm_symm a c b).1,
    (cubicForm_blockForm_symm c a b).2]

lemma sum_cubicForm_left_of_mem
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    {f0 a b : D} (he : ({f0, a, b} : Finset D) ∈ blocks) (h1 : f0 ≠ a) (h2 : f0 ≠ b)
    (h3 : a ≠ b) (y : D → ZMod 2) :
    ∑ f, cubicForm (blockForm blocks) a b f * y f = y f0 := by
  rw [← sum_cubicForm_of_mem hlin he h1 h2 h3 y]
  exact sum_congr rfl fun f _ => by rw [cubicForm_blockForm_rot, mul_comm]

lemma sum_cubicForm_left_of_not_adjacent {a b : D} (h : ¬ Adjacent blocks a b)
    (y : D → ZMod 2) : ∑ f, cubicForm (blockForm blocks) a b f * y f = 0 := by
  refine sum_eq_zero fun f _ => ?_
  rw [cubicForm_blockForm_rot, cubicForm_eq_zero_of_not_adjacent h, zero_mul]

lemma sum_cubicForm_of_not_adjacent {c g : D} (h : ¬ Adjacent blocks c g)
    (x : D → ZMod 2) : ∑ e, x e * cubicForm (blockForm blocks) e c g = 0 := by
  refine sum_eq_zero fun e _ => ?_
  rw [cubicForm_eq_zero_of_not_adjacent h, mul_zero]

/-- Pair symmetries of the lifting form for the cubic form of the blocks. -/
lemma liftForm_swap (α : D → D → D → ZMod 2) (hα : ∀ a b, α a b = α b a) (a b c g : D) :
    liftForm (cubicForm (blockForm blocks)) α a b c g =
      liftForm (cubicForm (blockForm blocks)) α b a c g := by
  simp only [liftForm, hα a b, (cubicForm_blockForm_symm a b _).1]

lemma liftForm_comm (α : D → D → D → ZMod 2) (a b c g : D) :
    liftForm (cubicForm (blockForm blocks)) α a b c g =
      liftForm (cubicForm (blockForm blocks)) α c g a b := by
  simp only [liftForm]
  rw [add_comm]
  congr 1
  · exact sum_congr rfl fun f _ => by rw [cubicForm_blockForm_rot, mul_comm]
  · exact sum_congr rfl fun e _ => by rw [← cubicForm_blockForm_rot, mul_comm]

end Sums

omit [Fintype D] in
lemma triple_perm (a b c : D) :
    ({a, b, c} : Finset D) = {b, a, c} ∧ ({a, b, c} : Finset D) = {a, c, b} ∧
      ({a, b, c} : Finset D) = {c, a, b} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp <;> tauto

/-- **A chordless cycle of at least five blocks obstructs the quartic lifting system** (new).
The blocks are `C_0 = {u_r, u_0, p}` and `C_i = {u_{i-1}, u_i, w_i}` for `1 ≤ i ≤ r`, `r ≥ 4`.
The hypotheses on adjacency hold for a shortest cycle of length at least five in a linear
3-uniform hypergraph. -/
theorem not_liftable_of_cycle {blocks : Finset (Finset D)}
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (u w : ℕ → D) (p : D) (r : ℕ) (hr : 4 ≤ r)
    (hC0 : ({p, u 0, u r} : Finset D) ∈ blocks)
    (hC : ∀ i, 1 ≤ i → i ≤ r → ({u (i - 1), u i, w i} : Finset D) ∈ blocks)
    (hp0 : p ≠ u 0) (hpr : p ≠ u r) (h0r : u 0 ≠ u r)
    (hd1 : ∀ i, 1 ≤ i → i ≤ r → u (i - 1) ≠ u i)
    (hd2 : ∀ i, 1 ≤ i → i ≤ r → u (i - 1) ≠ w i)
    (hd3 : ∀ i, 1 ≤ i → i ≤ r → u i ≠ w i)
    (hpu : ∀ i, 1 ≤ i → i ≤ r - 1 → ¬ Adjacent blocks p (u i))
    (hww : ¬ Adjacent blocks (w 1) (w r)) (huu : ¬ Adjacent blocks (u 1) (u (r - 1))) :
    ¬ QuarticLiftable (cubicForm (blockForm blocks)) := by
  rintro ⟨α, hdiag, hα, hsym⟩
  -- evaluation of the lifting form
  have ev_na : ∀ {a b c g e0 : D}, ({e0, c, g} : Finset D) ∈ blocks → e0 ≠ c → e0 ≠ g →
      c ≠ g → ¬ Adjacent blocks a b →
      liftForm (cubicForm (blockForm blocks)) α a b c g = α a b e0 := by
    intro a b c g e0 hb h1 h2 h3 hn
    rw [liftForm, sum_cubicForm_of_mem hlin hb h1 h2 h3, sum_cubicForm_left_of_not_adjacent hn,
      add_zero]
  have ev_aa : ∀ {a b c g e0 f0 : D}, ({e0, c, g} : Finset D) ∈ blocks → e0 ≠ c → e0 ≠ g →
      c ≠ g → ({f0, a, b} : Finset D) ∈ blocks → f0 ≠ a → f0 ≠ b → a ≠ b →
      liftForm (cubicForm (blockForm blocks)) α a b c g = α a b e0 + α c g f0 := by
    intro a b c g e0 f0 hb h1 h2 h3 hb' h1' h2' h3'
    rw [liftForm, sum_cubicForm_of_mem hlin hb h1 h2 h3,
      sum_cubicForm_left_of_mem hlin hb' h1' h2' h3']
  have ev_nn : ∀ {a b c g : D}, ¬ Adjacent blocks c g → ¬ Adjacent blocks a b →
      liftForm (cubicForm (blockForm blocks)) α a b c g = 0 := by
    intro a b c g hn hn'
    rw [liftForm, sum_cubicForm_of_not_adjacent hn, sum_cubicForm_left_of_not_adjacent hn',
      add_zero]
  have hF13 : ∀ a b c g, liftForm (cubicForm (blockForm blocks)) α a b c g =
      liftForm (cubicForm (blockForm blocks)) α c b a g := by
    intro a b c g
    rw [liftForm_swap α hα, hsym, liftForm_swap α hα]
  have adj_symm : ∀ {x y : D}, ¬ Adjacent blocks x y → ¬ Adjacent blocks y x := by
    intro x y h h'; obtain ⟨B, hB, h1, h2⟩ := h'; exact h ⟨B, hB, h2, h1⟩
  -- the chain `s_i = s_{i+1}`
  have hchain : ∀ i, 1 ≤ i → i + 1 ≤ r - 1 →
      α (u i) p (u i) = α (u (i + 1)) p (u (i + 1)) := by
    intro i hi1 hi2
    have hb := hC (i + 1) (by omega) (by omega)
    have e1 : u i ≠ u (i + 1) := by simpa using hd1 (i + 1) (by omega) (by omega)
    have e2 : u i ≠ w (i + 1) := by simpa using hd2 (i + 1) (by omega) (by omega)
    have e3 : u (i + 1) ≠ w (i + 1) := hd3 (i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hb
    have hb' : ({u (i + 1), u i, w (i + 1)} : Finset D) ∈ blocks := by
      rwa [← (triple_perm _ _ _).1]
    have e := hF13 (u i) p (u (i + 1)) (w (i + 1))
    rw [ev_na hb e1 e2 e3 (adj_symm (hpu i hi1 (by omega))),
      ev_na hb' (Ne.symm e1) e3 e2 (adj_symm (hpu (i + 1) (by omega) hi2))] at e
    exact e
  have hchain' : ∀ i, 1 ≤ i → i ≤ r - 1 → α (u 1) p (u 1) = α (u i) p (u i) := by
    intro i hi1 hi2
    induction i, hi1 using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [ih (by omega), hchain n hn (by omega)]
  -- block `C_1`
  have hb1 := hC 1 le_rfl (by omega)
  simp only [Nat.sub_self] at hb1
  have f1 : u 0 ≠ u 1 := by simpa using hd1 1 le_rfl (by omega)
  have f2 : u 0 ≠ w 1 := by simpa using hd2 1 le_rfl (by omega)
  have f3 : u 1 ≠ w 1 := hd3 1 le_rfl (by omega)
  have hb1' : ({u 1, u 0, w 1} : Finset D) ∈ blocks := by rwa [← (triple_perm _ _ _).1]
  have hA1 : ({u 0, p, u r} : Finset D) ∈ blocks := by
    convert hC0 using 1; ext; simp; tauto
  have hA2 : ({u r, u 0, p} : Finset D) ∈ blocks := by
    convert hC0 using 1; ext; simp; tauto
  have hA3 : ({u r, p, u 0} : Finset D) ∈ blocks := by
    convert hC0 using 1; ext; simp; tauto
  have hA4 : ({u 0, u r, p} : Finset D) ∈ blocks := by
    convert hC0 using 1; ext; simp; tauto
  have E1 := hF13 (u 1) p (u 0) (w 1)
  rw [ev_na hb1' (Ne.symm f1) f3 f2 (adj_symm (hpu 1 le_rfl (by omega))),
    ev_aa hb1 f1 f2 f3 hA2 h0r.symm hpr.symm (Ne.symm hp0)] at E1
  -- block `C_r`
  have hbr := hC r (by omega) le_rfl
  have g1 : u (r - 1) ≠ u r := hd1 r (by omega) le_rfl
  have g2 : u (r - 1) ≠ w r := hd2 r (by omega) le_rfl
  have g3 : u r ≠ w r := hd3 r (by omega) le_rfl
  have hbr' : ({u r, u (r - 1), w r} : Finset D) ∈ blocks := by rwa [← (triple_perm _ _ _).1]
  have E2 := hF13 (u (r - 1)) p (u r) (w r)
  rw [ev_na hbr g1 g2 g3 (adj_symm (hpu (r - 1) (by omega) le_rfl)),
    ev_aa hbr' (Ne.symm g1) g3 g2 hA4 h0r (Ne.symm hp0) (Ne.symm hpr)] at E2
  -- the cross quadruple
  have E3 := hsym (u 1) (w 1) (u (r - 1)) (w r)
  rw [ev_aa hbr' (Ne.symm g1) g3 g2 hb1 f1 f2 f3, ev_nn hww huu] at E3
  -- the block `C_0` at `p`
  have E4 := hsym p p (u 0) (u r)
  have hpp : ∀ f, cubicForm (blockForm blocks) p p f = 0 := by
    intro f; simp [cubicForm]
  rw [liftForm, sum_cubicForm_of_mem hlin hC0 hp0 hpr h0r, hdiag,
    Fintype.sum_eq_zero _ (fun f => by rw [hpp, zero_mul]), add_zero,
    ev_aa hA1 (Ne.symm hp0) h0r hpr hA3 hpr.symm (Ne.symm h0r) hp0] at E4
  simp only [Pi.single_eq_same] at E4
  rw [hα (u 0) p] at E1
  rw [hα (u r) p] at E2
  have hs := hchain' (r - 1) (by omega) le_rfl
  have key : (1 : ZMod 2) = 2 * α (u 1) p (u 1) := by
    linear_combination E4 - E1 - E2 - hs - E3
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul] at key
  exact one_ne_zero key


omit [Fintype D] in
/-- A qubit outside a block forms no block with two qubits of it. -/
lemma cubicForm_eq_zero_of_mem {blocks : Finset (Finset D)}
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    {x y z w : D} (hB : ({x, y, z} : Finset D) ∈ blocks) (hxy : x ≠ y) (hwx : w ≠ x)
    (hwy : w ≠ y) (hwz : w ≠ z) : cubicForm (blockForm blocks) w x y = 0 := by
  simp only [cubicForm, blockForm]
  split_ifs with hd hm
  · exfalso
    have hne : ({w, x, y} : Finset D) ≠ {x, y, z} := by
      intro h
      have : w ∈ ({x, y, z} : Finset D) := h ▸ (by simp)
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact hwx h
      · exact hwy h
      · exact hwz h
    have := hlin _ hm _ hB hne
    have hsub : ({x, y} : Finset D) ⊆ {w, x, y} ∩ {x, y, z} := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> simp
    have := card_le_card hsub
    rw [card_pair hxy] at this
    omega
  · rfl
  · rfl

/-- Evaluation lemmas for the lifting form of a linear block pattern. -/
structure LiftData (blocks : Finset (Finset D)) (α : D → D → D → ZMod 2) : Prop where
  diag : ∀ a, α a a = Pi.single a 1
  symm : ∀ a b, α a b = α b a
  sym : ∀ a b c g, liftForm (cubicForm (blockForm blocks)) α a b c g =
    liftForm (cubicForm (blockForm blocks)) α a c b g

lemma LiftData.p13 {blocks : Finset (Finset D)} {α : D → D → D → ZMod 2}
    (h : LiftData blocks α) (a b c g : D) :
    liftForm (cubicForm (blockForm blocks)) α a b c g =
      liftForm (cubicForm (blockForm blocks)) α a g b c := by
  rw [liftForm_comm, liftForm_swap α h.symm, liftForm_comm, h.sym]

/-- **A triangle of blocks with one uncrossed pair obstructs the quartic lifting system**
(new). Blocks `{a,b,c}`, `{a,d,e}`, `{b,d,f}` of a linear pattern, with `a` not adjacent to `f`.
Every other pair may be adjacent through further blocks. -/
theorem not_liftable_of_triangle {blocks : Finset (Finset D)}
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    {a b c d e f : D} (h1 : ({a, b, c} : Finset D) ∈ blocks)
    (h2 : ({a, d, e} : Finset D) ∈ blocks) (h3 : ({b, d, f} : Finset D) ∈ blocks)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e)
    (hbd : b ≠ d) (hbf : b ≠ f) (hdf : d ≠ f) (hce : c ≠ e) (heb : e ≠ b)
    (haf : ¬ Adjacent blocks a f) :
    ¬ QuarticLiftable (cubicForm (blockForm blocks)) := by
  rintro ⟨α, hdiag, hα, hsym⟩
  have L : LiftData blocks α := ⟨hdiag, hα, hsym⟩
  have perm : ∀ {x y z : D}, ({x, y, z} : Finset D) ∈ blocks →
      ({y, x, z} : Finset D) ∈ blocks ∧ ({z, x, y} : Finset D) ∈ blocks ∧
      ({x, z, y} : Finset D) ∈ blocks ∧ ({y, z, x} : Finset D) ∈ blocks ∧
      ({z, y, x} : Finset D) ∈ blocks := by
    intro x y z h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (convert h using 1; ext; simp; tauto)
  have S := fun {x y z : D} (h : ({x, y, z} : Finset D) ∈ blocks) hxy hxz hyz w =>
    sum_cubicForm_of_mem hlin (x := w) h hxy hxz hyz
  have SL := fun {x y z : D} (h : ({x, y, z} : Finset D) ∈ blocks) hxy hxz hyz w =>
    sum_cubicForm_left_of_mem hlin (y := w) h hxy hxz hyz
  have hfa : ¬ Adjacent blocks f a := fun ⟨B, hB, h1, h2⟩ => haf ⟨B, hB, h2, h1⟩
  -- E1 : Q(ad|ef) = Q(af|de)
  have E1 := L.p13 a d e f
  rw [liftForm, liftForm, SL (perm h2).2.1 (Ne.symm hae) (Ne.symm hde) had,
    S h2 had hae hde, sum_cubicForm_left_of_not_adjacent haf, add_zero] at E1
  -- E2 : Q(ab|cf) = Q(af|bc)
  have E2 := L.p13 a b c f
  rw [liftForm, liftForm, SL (perm h1).2.1 (Ne.symm hac) (Ne.symm hbc) hab,
    S h1 hab hac hbc, sum_cubicForm_left_of_not_adjacent haf, add_zero] at E2
  -- E3 : Q(ab|cf) = Q(ac|bf)
  have E3 := L.sym a b c f
  rw [liftForm, liftForm, SL (perm h1).2.1 (Ne.symm hac) (Ne.symm hbc) hab,
    S (perm h3).1 (Ne.symm hbd) hdf hbf, SL (perm h1).1 (Ne.symm hab) hbc hac] at E3
  -- E4 : Q(aa|ce) = Q(ac|ae)
  have E4 := L.sym a a c e
  have hace : cubicForm (blockForm blocks) a c e = 0 := by
    rw [cubicForm_blockForm_rot]
    exact cubicForm_eq_zero_of_mem hlin (perm h1).2.2.1 hac (Ne.symm hae) (Ne.symm hce) heb
  have haa : ∀ x, cubicForm (blockForm blocks) a a x = 0 := fun x => by simp [cubicForm]
  rw [liftForm, liftForm, hdiag, Fintype.sum_eq_single a (fun x hx => by simp [hx]),
    Pi.single_eq_same, one_mul, hace, Fintype.sum_eq_zero _ (fun x => by rw [haa, zero_mul]),
    zero_add, S (perm h2).1 (Ne.symm had) hde hae, SL (perm h1).1 (Ne.symm hab) hbc hac] at E4
  -- E5 : Q(bd|ff) = Q(bf|df)
  have E5 := L.sym b d f f
  have hff : ∀ x, cubicForm (blockForm blocks) x f f = 0 := fun x => by simp [cubicForm]
  rw [liftForm, liftForm, Fintype.sum_eq_zero _ (fun x => by rw [hff, mul_zero]), zero_add,
    SL (perm h3).2.1 (Ne.symm hbf) (Ne.symm hdf) hbd, hdiag, Pi.single_eq_same,
    S h3 hbd hbf hdf, SL (perm h3).1 (Ne.symm hbd) hdf hbf] at E5
  -- E6 : Q(ad|ef) = Q(ae|df)
  have E6 := L.sym a d e f
  rw [liftForm, liftForm, SL (perm h2).2.1 (Ne.symm hae) (Ne.symm hde) had,
    S h3 hbd hbf hdf, SL (perm h2).1 (Ne.symm had) hde hae] at E6
  have key : (1 : ZMod 2) = 2 * (α d f d - α a c d) := by
    linear_combination E5 - E1 + E6 + E2 - E3 - E4
  have h2' : (2 : ZMod 2) = 0 := rfl
  rw [h2', zero_mul] at key
  exact one_ne_zero key

/-- **A cycle of four blocks obstructs the quartic lifting system** (new). Blocks
`B_0 = {v₃, v₀, w₀}`, `B_1 = {v₀, v₁, w₁}`, `B_2 = {v₁, v₂, w₂}`, `B_3 = {v₂, v₃, w₃}` of a
linear pattern. The six non-adjacencies hold for a shortest cycle of length four (each would
close a triangle); the pairs `w₀ w₂` and `w₁ w₃` may be adjacent. -/
theorem not_liftable_of_square {blocks : Finset (Finset D)}
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    {v0 v1 v2 v3 w0 w1 w2 w3 : D}
    (h0 : ({v3, v0, w0} : Finset D) ∈ blocks) (h1 : ({v0, v1, w1} : Finset D) ∈ blocks)
    (h2 : ({v1, v2, w2} : Finset D) ∈ blocks) (h3 : ({v2, v3, w3} : Finset D) ∈ blocks)
    (d30 : v3 ≠ v0) (d3w : v3 ≠ w0) (d0w : v0 ≠ w0) (d01 : v0 ≠ v1) (d0w1 : v0 ≠ w1)
    (d1w1 : v1 ≠ w1) (d12 : v1 ≠ v2) (d1w2 : v1 ≠ w2) (d2w2 : v2 ≠ w2) (d23 : v2 ≠ v3)
    (d2w3 : v2 ≠ w3) (d3w3 : v3 ≠ w3)
    (n1 : ¬ Adjacent blocks w0 w3) (n2 : ¬ Adjacent blocks v2 w0) (n3 : ¬ Adjacent blocks w0 w1)
    (n4 : ¬ Adjacent blocks v1 w0) (n5 : ¬ Adjacent blocks v2 w1)
    (n6 : ¬ Adjacent blocks v1 w3) :
    ¬ QuarticLiftable (cubicForm (blockForm blocks)) := by
  rintro ⟨α, hdiag, hα, hsym⟩
  have L : LiftData blocks α := ⟨hdiag, hα, hsym⟩
  have perm : ∀ {x y z : D}, ({x, y, z} : Finset D) ∈ blocks →
      ({y, x, z} : Finset D) ∈ blocks ∧ ({z, x, y} : Finset D) ∈ blocks ∧
      ({x, z, y} : Finset D) ∈ blocks ∧ ({y, z, x} : Finset D) ∈ blocks ∧
      ({z, y, x} : Finset D) ∈ blocks := by
    intro x y z h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (convert h using 1; ext; simp; tauto)
  have S := fun {x y z : D} (h : ({x, y, z} : Finset D) ∈ blocks) hxy hxz hyz w =>
    sum_cubicForm_of_mem hlin (x := w) h hxy hxz hyz
  have SL := fun {x y z : D} (h : ({x, y, z} : Finset D) ∈ blocks) hxy hxz hyz w =>
    sum_cubicForm_left_of_mem hlin (y := w) h hxy hxz hyz
  have Z := fun {c g : D} (h : ¬ Adjacent blocks c g) x =>
    sum_cubicForm_of_not_adjacent (blocks := blocks) h x
  have ZL := fun {c g : D} (h : ¬ Adjacent blocks c g) y =>
    sum_cubicForm_left_of_not_adjacent (blocks := blocks) h y
  have sw : ∀ {x y : D}, ¬ Adjacent blocks x y → ¬ Adjacent blocks y x :=
    fun h ⟨B, hB, h1, h2⟩ => h ⟨B, hB, h2, h1⟩
  have E1 := L.sym v2 v3 w0 w3
  rw [liftForm, liftForm, Z n1, zero_add, SL (perm h3).2.1 (Ne.symm d2w3) (Ne.symm d3w3) d23,
    S h3 d23 d2w3 d3w3, ZL n2, add_zero] at E1
  have E2 := L.sym v1 v2 w1 w3
  rw [liftForm, liftForm, SL (perm h2).2.1 (Ne.symm d1w2) (Ne.symm d2w2) d12,
    S (perm h3).1 (Ne.symm d23) d3w3 d2w3, SL h1 d01 d0w1 d1w1] at E2
  have E3 := L.p13 v0 v1 w0 w1
  rw [liftForm, liftForm, Z n3, zero_add, SL (perm h1).2.1 (Ne.symm d0w1) (Ne.symm d1w1) d01,
    Z n4, zero_add, SL (perm h1).1 (Ne.symm d01) d1w1 d0w1] at E3
  have E4 := L.sym v1 v2 w0 w2
  rw [liftForm, liftForm, SL (perm h2).2.1 (Ne.symm d1w2) (Ne.symm d2w2) d12,
    S h2 d12 d1w2 d2w2, ZL n4, add_zero] at E4
  have E5 := L.p13 v1 v2 w0 w2
  rw [liftForm, liftForm, SL (perm h2).2.1 (Ne.symm d1w2) (Ne.symm d2w2) d12,
    Z n2, zero_add, SL (perm h2).1 (Ne.symm d12) d2w2 d1w2] at E5
  have E6 := L.sym v0 v3 w0 w0
  have hww : ∀ x, cubicForm (blockForm blocks) x w0 w0 = 0 := fun x => by simp [cubicForm]
  rw [liftForm, liftForm, Fintype.sum_eq_zero _ (fun x => by rw [hww, mul_zero]), zero_add,
    SL (perm h0).2.2.2.2 (Ne.symm d0w) (Ne.symm d3w) (Ne.symm d30), hdiag, Pi.single_eq_same,
    S (perm h0).1 (Ne.symm d30) d0w d3w, SL h0 d30 d3w d0w] at E6
  have E7 := L.sym v0 v1 w0 w1
  rw [liftForm, liftForm, Z n3, zero_add, SL (perm h1).2.1 (Ne.symm d0w1) (Ne.symm d1w1) d01,
    S h1 d01 d0w1 d1w1, SL h0 d30 d3w d0w] at E7
  have E8 := L.p13 v2 v3 w0 w3
  rw [liftForm, liftForm, Z n1, zero_add, SL (perm h3).2.1 (Ne.symm d2w3) (Ne.symm d3w3) d23,
    S (perm h0).1 (Ne.symm d30) d0w d3w, SL (perm h3).1 (Ne.symm d23) d3w3 d2w3] at E8
  have E9 := L.p13 v1 v2 w1 w3
  rw [liftForm, liftForm, SL (perm h2).2.1 (Ne.symm d1w2) (Ne.symm d2w2) d12,
    Z n5, zero_add, ZL n6] at E9
  have key : (1 : ZMod 2) = 2 * (α v3 w0 v3 + α v2 w3 v0) := by
    linear_combination E6 - E7 + E8 + E3 - E4 + E5 - E1 + E2 - E9
  have h2' : (2 : ZMod 2) = 0 := rfl
  rw [h2', zero_mul] at key
  exact one_ne_zero key

namespace Circuit

variable {A : Type*} [DecidableEq A] [Nonempty D] {blocks : Finset (Finset D)}
  {C : List (Gate (D ⊕ A))}

/-- **A chordless cycle of at least five `CCZ` blocks: the sharing floor is not attained**
(new; the "only if" direction of arXiv:2610.01024v3, Conjecture 40, for such patterns).
Every Hadamard-free `{CNOT, X, T}` circuit with clean ancillas implementing `∏_B CCZ_B` needs
at least `2n + 3` `T` gates. -/
theorem cycle_tCount_ge (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcov : ∀ p : D, ∃ B ∈ blocks, p ∈ B) (hC : Implements C (cczPhase blocks))
    (u w : ℕ → D) (p : D) (r : ℕ) (hr : 4 ≤ r)
    (hC0 : ({p, u 0, u r} : Finset D) ∈ blocks)
    (hCi : ∀ i, 1 ≤ i → i ≤ r → ({u (i - 1), u i, w i} : Finset D) ∈ blocks)
    (hp0 : p ≠ u 0) (hpr : p ≠ u r) (h0r : u 0 ≠ u r)
    (hd1 : ∀ i, 1 ≤ i → i ≤ r → u (i - 1) ≠ u i)
    (hd2 : ∀ i, 1 ≤ i → i ≤ r → u (i - 1) ≠ w i)
    (hd3 : ∀ i, 1 ≤ i → i ≤ r → u i ≠ w i)
    (hpu : ∀ i, 1 ≤ i → i ≤ r - 1 → ¬ Adjacent blocks p (u i))
    (hww : ¬ Adjacent blocks (w 1) (w r)) (huu : ¬ Adjacent blocks (u 1) (u (r - 1))) :
    2 * Fintype.card D + 3 ≤ tCount C :=
  tCount_ge_of_not_liftable hC (cczPhase_isPureCubic h3) (nondegenerate_of_linear h3 hlin hcov)
    (not_liftable_of_cycle hlin u w p r hr hC0 hCi hp0 hpr h0r hd1 hd2 hd3 hpu hww huu)

/-- **A triangle of `CCZ` blocks with an uncrossed pair: the sharing floor is not attained**
(new). -/
theorem triangle_tCount_ge (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcov : ∀ p : D, ∃ B ∈ blocks, p ∈ B) (hC : Implements C (cczPhase blocks))
    {a b c d e f : D} (h1 : ({a, b, c} : Finset D) ∈ blocks)
    (h2 : ({a, d, e} : Finset D) ∈ blocks) (h3' : ({b, d, f} : Finset D) ∈ blocks)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e)
    (hbd : b ≠ d) (hbf : b ≠ f) (hdf : d ≠ f) (hce : c ≠ e) (heb : e ≠ b)
    (haf : ¬ Adjacent blocks a f) :
    2 * Fintype.card D + 3 ≤ tCount C :=
  tCount_ge_of_not_liftable hC (cczPhase_isPureCubic h3) (nondegenerate_of_linear h3 hlin hcov)
    (not_liftable_of_triangle hlin h1 h2 h3' hab hac hbc had hae hde hbd hbf hdf hce heb haf)

/-- **A cycle of four `CCZ` blocks: the sharing floor is not attained** (new). -/
theorem square_tCount_ge (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcov : ∀ p : D, ∃ B ∈ blocks, p ∈ B) (hC : Implements C (cczPhase blocks))
    {v0 v1 v2 v3 w0 w1 w2 w3 : D}
    (h0 : ({v3, v0, w0} : Finset D) ∈ blocks) (h1 : ({v0, v1, w1} : Finset D) ∈ blocks)
    (h2 : ({v1, v2, w2} : Finset D) ∈ blocks) (h3' : ({v2, v3, w3} : Finset D) ∈ blocks)
    (d30 : v3 ≠ v0) (d3w : v3 ≠ w0) (d0w : v0 ≠ w0) (d01 : v0 ≠ v1) (d0w1 : v0 ≠ w1)
    (d1w1 : v1 ≠ w1) (d12 : v1 ≠ v2) (d1w2 : v1 ≠ w2) (d2w2 : v2 ≠ w2) (d23 : v2 ≠ v3)
    (d2w3 : v2 ≠ w3) (d3w3 : v3 ≠ w3)
    (n1 : ¬ Adjacent blocks w0 w3) (n2 : ¬ Adjacent blocks v2 w0) (n3 : ¬ Adjacent blocks w0 w1)
    (n4 : ¬ Adjacent blocks v1 w0) (n5 : ¬ Adjacent blocks v2 w1)
    (n6 : ¬ Adjacent blocks v1 w3) :
    2 * Fintype.card D + 3 ≤ tCount C :=
  tCount_ge_of_not_liftable hC (cczPhase_isPureCubic h3) (nondegenerate_of_linear h3 hlin hcov)
    (not_liftable_of_square hlin h0 h1 h2 h3' d30 d3w d0w d01 d0w1 d1w1 d12 d1w2 d2w2 d23 d2w3
      d3w3 n1 n2 n3 n4 n5 n6)

end Circuit

/-- The triangle of blocks `{0,1,2}, {0,3,4}, {1,3,5}` (arXiv:2610.01024v3, Remark 41). -/
def triangleBlocks : Finset (Finset (Fin 6)) := {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}}

/-- A phase polynomial for the triangle with `15` odd terms (found by computer search). -/
def triangleTerms : List (Term (Fin 6)) :=
  let v := fun i : Fin 6 => Aff.var (D := Fin 6) i
  [⟨7, v 0 + v 1⟩, ⟨1, v 2⟩, ⟨7, v 0 + v 2⟩, ⟨7, v 1 + v 2⟩, ⟨1, v 0 + v 1 + v 2⟩,
    ⟨7, v 0 + v 3⟩, ⟨7, v 1 + v 3⟩, ⟨1, v 4⟩, ⟨7, v 0 + v 4⟩, ⟨7, v 3 + v 4⟩,
    ⟨1, v 0 + v 3 + v 4⟩, ⟨1, v 5⟩, ⟨7, v 1 + v 5⟩, ⟨7, v 3 + v 5⟩, ⟨1, v 1 + v 3 + v 5⟩,
    ⟨2, v 0⟩, ⟨2, v 1⟩, ⟨2, v 3⟩]

lemma triangleTerms_eval (x : Fin 6 → ZMod 2) :
    evalTerms triangleTerms x = cczPhase triangleBlocks x + 0 := by
  have hb : cczPhase triangleBlocks x =
      four (x 0 * x 1 * x 2) + four (x 0 * x 3 * x 4) + four (x 1 * x 3 * x 5) := by
    simp only [cczPhase, triangleBlocks]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.prod_insert (show (0 : Fin 6) ∉ ({1, 2} : Finset (Fin 6)) by decide),
      Finset.prod_insert (show (1 : Fin 6) ∉ ({2} : Finset (Fin 6)) by decide),
      Finset.prod_insert (show (0 : Fin 6) ∉ ({3, 4} : Finset (Fin 6)) by decide),
      Finset.prod_insert (show (3 : Fin 6) ∉ ({4} : Finset (Fin 6)) by decide),
      Finset.prod_insert (show (1 : Fin 6) ∉ ({3, 5} : Finset (Fin 6)) by decide),
      Finset.prod_insert (show (3 : Fin 6) ∉ ({5} : Finset (Fin 6)) by decide),
      Finset.prod_singleton, mul_assoc]
    ring
  rw [hb, add_zero]
  simp only [triangleTerms, evalTerms_cons, evalTerms_nil, Term.eval, Aff.eval_add,
    Aff.eval_var, add_zero]
  generalize x 0 = a; generalize x 1 = b; generalize x 2 = c; generalize x 3 = d
  generalize x 4 = e; generalize x 5 = f
  revert a b c d e f; decide

/-- **The triangle of `CCZ` gates has `T`-count exactly `15`** (new formal proof; the value is
reported in arXiv:2610.01024v3, Remark 41, from exact Reed–Muller decoding). The floor is `13`.
A Hadamard-free circuit with one clean ancilla implements `CCZ_{012} CCZ_{034} CCZ_{135}` with
`15` `T` gates, and every Hadamard-free `{CNOT, X, T}` circuit with clean ancillas implementing
it uses at least `15`. -/
theorem Circuit.triangle_tCount_eq_fifteen :
    (∃ C : List (Gate (Fin 6 ⊕ Unit)),
      Circuit.Implements C (cczPhase triangleBlocks) ∧ Circuit.tCount C = 15) ∧
    ∀ {A : Type} [DecidableEq A] (C : List (Gate (Fin 6 ⊕ A))),
      Circuit.Implements C (cczPhase triangleBlocks) → 15 ≤ Circuit.tCount C := by
  refine ⟨?_, fun C hC => ?_⟩
  · obtain ⟨himpl, hcount⟩ := Circuit.realize_implements triangleTerms_eval
    refine ⟨_, himpl, ?_⟩
    rw [hcount]
    decide
  · have hnadj : ¬ Adjacent triangleBlocks 0 5 := by unfold Adjacent; decide
    have := Circuit.triangle_tCount_ge (blocks := triangleBlocks) (by decide) (by decide)
      (by decide) hC (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hnadj
    simpa using this

end TCount

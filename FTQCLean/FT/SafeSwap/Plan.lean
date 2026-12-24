/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SafeSwap.Fill

/-!
# The safe SWAPs of a circuit on two lines

Gottesman, Sections 15.2.1 and 15.2.2 (Figures 11.2 and 15.1): the qubits of a circuit are at the
columns of the bottom line of two lines, ancillas at the columns of the top line. For a `CNOT` the
second qubit is moved next to the first one by safe exchanges of neighbouring columns, the `CNOT` is
done, and the exchanges are undone. The other locations are done at home.

## Main definitions

* `HilbertMB.MemTower.IsSwapRule`: a rule for the exchange of neighbouring columns, by safe SWAPs
  between neighbours, for lines of any length.
* `HilbertMB.MemTower.home`: the qubits at home.
* `HilbertMB.MemTower.walkTo`, `HilbertMB.MemTower.walkBack`: the SWAPs before and after a `CNOT`.
* `HilbertMB.MemTower.QSpec.planOf`: the plan of a circuit.

## Main statements

* `HilbertMB.MemTower.isSwapRule_triangle`, `HilbertMB.MemTower.isSwapRule_square`: the exchanges
  through the triangles of two offset lines, and through the squares of two rows of the square
  lattice.
* `HilbertMB.MemTower.QSpec.isSafePlan_planOf`: **the plan is safe**.
* `HilbertMB.MemTower.QSpec.isPlan_planOf`: the plan of a circuit whose `CNOT`s act on qubits less
  than `H` columns apart fits into windows of `6 K H + 1` steps, for exchanges of `K` SWAPs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 15.2.1, 15.2.2.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip MemEC BlockCode SafeSwap Geometry

namespace MemTower

/-! ### Exchanges on lines of any length -/

/-- **The site of a wire**: its column and its line. -/
def wireSite {m : ℕ} (u : Fin m × Bool) : ℕ × Bool := (u.1.val, u.2)

theorem wireSite_injective {m : ℕ} : Function.Injective (wireSite (m := m)) := fun u v h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Fin.ext h1) h2

/-- The number of a site in the enumeration of two lines column by column. -/
def sitePos (u : ℕ × Bool) : ℕ := 2 * u.1 + u.2.toNat

/-- Neighbours on two lines offset by half a site (`Geometry.StripAdj`, Figure 15.1a). -/
def StripNbr (u v : ℕ × Bool) : Prop := StripAdj (sitePos u) (sitePos v)

/-- Neighbours on two rows of the square lattice (`Geometry.GridAdj`, Figure 15.1b). -/
def RowsNbr (u v : ℕ × Bool) : Prop := GridAdj (u.1, u.2.toNat) (v.1, v.2.toNat)

/-- A rule that gives SWAPs for two columns of lines of any length. -/
abbrev SwapRule : Type :=
  ∀ m : ℕ, Fin m → Fin m → List ((Fin m × Bool) × (Fin m × Bool))

/-- **A rule for the exchange of neighbouring columns** by at most `K` safe SWAPs between
neighbours for `Adj` in the two columns (`SafeSwap.IsExchange`), for a relation `Adj` between sites
at most two apart in the enumeration column by column, in which neighbouring sites of the bottom
line are neighbours. -/
def IsSwapRule (Adj : ℕ × Bool → ℕ × Bool → Prop) (r : SwapRule) (K : ℕ) : Prop :=
  (∀ m, IsExchange (m := m) (fun u v => Adj (wireSite u) (wireSite v)) (r m)) ∧
    (∀ m (x y : Fin m), LineAdj x.val y.val → (r m x y).length ≤ K ∧
      ∀ g ∈ r m x y, g.1 ≠ g.2 ∧ (g.1.1 = x ∨ g.1.1 = y) ∧ (g.2.1 = x ∨ g.2.1 = y)) ∧
    (∀ x y, LineAdj x y → Adj (x, false) (y, false)) ∧ (∀ u v, Adj u v → Adj v u) ∧
      ∀ u v, Adj u v → sitePos u ≤ sitePos v + 2

/-- **The safe exchange through the triangles of two offset lines** (Figures 11.2 and 15.1a), three
SWAPs. -/
theorem isSwapRule_triangle :
    IsSwapRule StripNbr (fun _ x y => triangle x y (min x y)) 3 := by
  refine ⟨fun m => isExchange_triangle, fun m x y h => ⟨le_rfl, fun g hg => ?_⟩, fun x y h => ?_,
    fun u v h => ?_, fun u v h => ?_⟩
  · have hne : x ≠ y := by
      rintro rfl
      unfold LineAdj at h
      omega
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨by simp, Or.inl rfl, min_choice x y⟩
    · exact ⟨by simpa using hne, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨by simp, Or.inr rfl, min_choice x y⟩
  all_goals
    unfold StripNbr StripAdj LineAdj at *
    simp only [sitePos] at *
    omega

/-- **The safe exchange through the squares of two rows of the square lattice** (Figure 15.1b),
four SWAPs. -/
theorem isSwapRule_square : IsSwapRule RowsNbr (fun _ x y =>
    LocalFrame.SquareSafeSwap.swapsOf (x, false) (y, false) (x, true) (y, true)) 4 := by
  refine ⟨fun m => isExchange_square, fun m x y h => ⟨le_rfl, fun g hg => ?_⟩, fun x y h => ?_,
    fun u v h => ?_, fun u v h => ?_⟩
  · have hne : x ≠ y := by
      rintro rfl
      unfold LineAdj at h
      omega
    simp only [LocalFrame.SquareSafeSwap.swapsOf, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨by simp, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨by simpa using hne, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨by simpa using hne, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨by simp, Or.inr rfl, Or.inr rfl⟩
  · exact Or.inr ⟨rfl, h⟩
  · unfold RowsNbr GridAdj at *
    omega
  · unfold RowsNbr GridAdj sitePos at *
    have h1 := Bool.toNat_le u.2
    simp only at h
    omega

/-! ### The columns between two columns -/

variable {m : ℕ}

/-- **The columns between the columns of a set.** -/
def colSpan (S : Finset (Fin m)) : Finset (Fin m) :=
  univ.filter fun x => (∃ a ∈ S, a ≤ x) ∧ ∃ b ∈ S, x ≤ b

theorem mem_colSpan {S : Finset (Fin m)} {x : Fin m} :
    x ∈ colSpan S ↔ (∃ a ∈ S, a ≤ x) ∧ ∃ b ∈ S, x ≤ b := by simp [colSpan]

theorem subset_colSpan (S : Finset (Fin m)) : S ⊆ colSpan S := fun x hx =>
  mem_colSpan.2 ⟨⟨x, hx, le_rfl⟩, x, hx, le_rfl⟩

theorem colSpan_subset {S S' : Finset (Fin m)} (h : S ⊆ colSpan S') : colSpan S ⊆ colSpan S' := by
  intro x hx
  obtain ⟨⟨a, ha, hax⟩, b, hb, hxb⟩ := mem_colSpan.1 hx
  obtain ⟨⟨a', ha', haa⟩, -⟩ := mem_colSpan.1 (h ha)
  obtain ⟨-, b', hb', hbb⟩ := mem_colSpan.1 (h hb)
  exact mem_colSpan.2 ⟨⟨a', ha', haa.trans hax⟩, b', hb', hxb.trans hbb⟩

theorem colDist_comm (a b : Fin m) : colDist a b = colDist b a := by
  unfold colDist
  omega

/-- The columns between columns less than `H` apart are less than `H` apart. -/
theorem colDist_lt_of_mem_colSpan {S : Finset (Fin m)} {H : ℕ}
    (h : ∀ a ∈ S, ∀ b ∈ S, colDist a b < H) {x y : Fin m} (hx : x ∈ colSpan S)
    (hy : y ∈ colSpan S) : colDist x y < H := by
  obtain ⟨⟨a, ha, hax⟩, b, hb, hxb⟩ := mem_colSpan.1 hx
  obtain ⟨⟨a', ha', hay⟩, b', hb', hyb⟩ := mem_colSpan.1 hy
  have h1 := h a ha b' hb'
  have h2 := h a' ha' b hb
  rw [Fin.le_def] at hax hxb hay hyb
  unfold colDist at *
  omega

theorem towards_mem {a b : Fin m} (h : 2 ≤ colDist a b) : towards a b ∈ colSpan {a, b} := by
  have h1 := (towards_spec h).1
  have h2 := (towards_spec h).2.1
  rw [mem_colSpan]
  unfold LineAdj colDist at *
  rcases le_total a b with hab | hab
  · refine ⟨⟨a, by simp, ?_⟩, b, by simp, ?_⟩ <;> rw [Fin.le_def] at * <;> omega
  · refine ⟨⟨b, by simp, ?_⟩, a, by simp, ?_⟩ <;> rw [Fin.le_def] at * <;> omega

/-! ### The SWAPs of a gate -/

section Walk

variable (r : Fin m → Fin m → List ((Fin m × Bool) × (Fin m × Bool)))

/-- **The SWAPs before a gate** on the columns `a` and `b`: `k` exchanges that bring the qubit at
`b` towards `a`. -/
def walkTo : ℕ → Fin m → Fin m → List ((Fin m × Bool) × (Fin m × Bool))
  | 0, _, _ => []
  | k + 1, a, b => r b (towards a b) ++ walkTo k a (towards a b)

/-- **The SWAPs after a gate** on the columns `a` and `b`: the same exchanges, the last one
first. -/
def walkBack : ℕ → Fin m → Fin m → List ((Fin m × Bool) × (Fin m × Bool))
  | 0, _, _ => []
  | k + 1, a, b => walkBack k a (towards a b) ++ r b (towards a b)

/-- The column that the qubit at `b` reaches after `k` exchanges. -/
def lastCol : ℕ → Fin m → Fin m → Fin m
  | 0, _, b => b
  | k + 1, a, b => lastCol k a (towards a b)

theorem colDist_lastCol : ∀ (k : ℕ) (a b : Fin m), k + 1 ≤ colDist a b ∨ k = 0 →
    colDist a (lastCol k a b) + k = colDist a b
  | 0, _, _, _ => rfl
  | k + 1, a, b, h => by
    obtain ⟨-, h2, -, -⟩ := towards_spec (a := a) (b := b) (by omega)
    have := colDist_lastCol k a (towards a b) (by omega)
    rw [lastCol]
    omega

theorem lastCol_mem : ∀ (k : ℕ) (a b : Fin m), k + 1 ≤ colDist a b ∨ k = 0 →
    lastCol k a b ∈ colSpan {a, b}
  | 0, a, b, _ => subset_colSpan _ (by simp [lastCol])
  | k + 1, a, b, h => by
    have h2 : 2 ≤ colDist a b := by omega
    have h3 := (towards_spec h2).2.1
    refine colSpan_subset ?_ (lastCol_mem k a (towards a b) (by omega))
    exact insert_subset_iff.2 ⟨subset_colSpan _ (by simp),
      singleton_subset_iff.2 (towards_mem h2)⟩

variable {r} {adj : Fin m × Bool → Fin m × Bool → Prop}

/-- Every SWAP of a gate is one of an exchange of neighbouring columns between the two columns. -/
theorem mem_walk : ∀ (k : ℕ) (a b : Fin m), k + 1 ≤ colDist a b ∨ k = 0 →
    ∀ g ∈ walkTo r k a b ++ walkBack r k a b, ∃ x y, LineAdj x.val y.val ∧ g ∈ r x y ∧
      x ∈ colSpan {a, b} ∧ y ∈ colSpan {a, b}
  | 0, _, _, _, _, hg => by simp [walkTo, walkBack] at hg
  | k + 1, a, b, h, g, hg => by
    have h2 : 2 ≤ colDist a b := by omega
    obtain ⟨h1, h3, -, -⟩ := towards_spec h2
    have h4 : g ∈ r b (towards a b) ∨
        g ∈ walkTo r k a (towards a b) ++ walkBack r k a (towards a b) := by
      simp only [walkTo, walkBack, List.mem_append] at hg ⊢
      tauto
    rcases h4 with hg | hg
    · exact ⟨b, towards a b, h1, hg, subset_colSpan _ (by simp), towards_mem h2⟩
    · obtain ⟨x, y, h5, h6, hx, hy⟩ := mem_walk k a (towards a b) (by omega) g hg
      have h7 : ({a, towards a b} : Finset (Fin m)) ⊆ colSpan {a, b} :=
        insert_subset_iff.2 ⟨subset_colSpan _ (by simp), singleton_subset_iff.2 (towards_mem h2)⟩
      exact ⟨x, y, h5, h6, colSpan_subset h7 hx, colSpan_subset h7 hy⟩

theorem length_walk_le {K : ℕ} (hK : ∀ x y : Fin m, LineAdj x.val y.val → (r x y).length ≤ K) :
    ∀ (k : ℕ) (a b : Fin m), k + 1 ≤ colDist a b ∨ k = 0 →
      (walkTo r k a b).length ≤ K * k ∧ (walkBack r k a b).length ≤ K * k
  | 0, _, _, _ => ⟨le_rfl, le_rfl⟩
  | k + 1, a, b, h => by
    obtain ⟨h1, h3, -, -⟩ := towards_spec (a := a) (b := b) (by omega)
    obtain ⟨h4, h5⟩ := length_walk_le hK k a (towards a b) (by omega)
    have h6 := hK _ _ h1
    rw [walkTo, walkBack, List.length_append, List.length_append, Nat.mul_succ]
    omega

open QSpec in
/-- **The SWAPs of a gate are safe**: they bring the qubit at `b` to its column next to the qubit at
`a`, which stays, and the SWAPs after the gate undo those before it. -/
theorem walk_spec (hr : IsExchange adj r) : ∀ (k : ℕ) (a b : Fin m) (σ τ : Equiv.Perm (Fin m)),
    k + 1 ≤ colDist a b ∨ k = 0 → ∃ σ' τ' : Equiv.Perm (Fin m),
      moved (walkTo r k a b) (lines σ τ) = lines σ' τ' ∧ σ' a = σ a ∧
        σ' (lastCol k a b) = σ b ∧ SafeFrom (lines σ τ) ((walkTo r k a b).map Sum.inl) ∧
          SafeFrom (lines σ' τ') ((walkBack r k a b).map Sum.inl) ∧
            moved (walkBack r k a b) (lines σ' τ') = lines σ τ
  | 0, _, _, σ, τ, _ => ⟨σ, τ, rfl, rfl, rfl, trivial, trivial, rfl⟩
  | k + 1, a, b, σ, τ, h => by
    obtain ⟨h1, h2, h3, h4⟩ := towards_spec (a := a) (b := b) (by omega)
    obtain ⟨-, T, hT, hrT⟩ := hr b (towards a b) h1
    obtain ⟨s1, f1⟩ := hrT σ τ
    obtain ⟨σ', τ', e1, e2, e3, s2, s3, f2⟩ := walk_spec hr k a (towards a b)
      ((Equiv.swap b (towards a b)).trans σ) (T.trans τ) (by omega)
    obtain ⟨s4, f3⟩ := hrT ((Equiv.swap b (towards a b)).trans σ) (T.trans τ)
    have hσ : (Equiv.swap b (towards a b)).trans ((Equiv.swap b (towards a b)).trans σ) = σ := by
      ext
      simp
    have hτ : T.trans (T.trans τ) = τ := by rw [← Equiv.trans_assoc, hT, Equiv.refl_trans]
    rw [hσ, hτ] at f3
    unfold moved at e1 f2 ⊢
    refine ⟨σ', τ', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [walkTo, List.map_append, final_append, f1, e1]
    · rw [e2, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h3 h4]
    · rw [lastCol, e3, Equiv.trans_apply, Equiv.swap_apply_right]
    · rw [walkTo, List.map_append]
      exact safeFrom_append s1 (by rw [f1]; exact s2)
    · rw [walkBack, List.map_append]
      exact safeFrom_append s3 (by rw [f2]; exact s4)
    · rw [walkBack, List.map_append, final_append, f2, f3]

end Walk

/-! ### The plan of a circuit -/

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {Out : Type}

/-- **The qubits at home**: the qubit `d` at the column `col d` of the bottom line, an ancilla at
every column of the top line. -/
def home (col : D ≃ Fin m) : Fin m × Bool ≃ D ⊕ Fin m :=
  (lines 1 1).trans (Equiv.sumCongr col.symm (Equiv.refl _))

omit [Fintype D] [DecidableEq D] in
@[simp]
theorem home_symm_inl (col : D ≃ Fin m) (d : D) : (home col).symm (Sum.inl d) = (col d, false) :=
  rfl

omit [Fintype D] [DecidableEq D] in
theorem moved_home (col : D ≃ Fin m) : ∀ (r : List ((Fin m × Bool) × (Fin m × Bool)))
    (e : Fin m × Bool ≃ Fin m ⊕ Fin m),
    QSpec.moved r (e.trans (Equiv.sumCongr col.symm (Equiv.refl _))) =
      (QSpec.moved r e).trans (Equiv.sumCongr col.symm (Equiv.refl _))
  | [], _ => rfl
  | g :: r, e => moved_home col r ((Equiv.swap g.1 g.2).trans e)

omit [Fintype D] [DecidableEq D] in
theorem safeFrom_home (col : D ≃ Fin m) : ∀ {r : List ((Fin m × Bool) × (Fin m × Bool))}
    {e : Fin m × Bool ≃ Fin m ⊕ Fin m}, SafeFrom e (r.map Sum.inl) →
    SafeFrom (e.trans (Equiv.sumCongr col.symm (Equiv.refl _))) (r.map Sum.inl)
  | [], _, _ => trivial
  | g :: r, e, h => by
    refine ⟨?_, safeFrom_home col h.2⟩
    have h1 : ∀ x : Fin m ⊕ Fin m,
        ((Equiv.sumCongr col.symm (Equiv.refl _)) x).isRight = x.isRight := by
      rintro (x | x) <;> rfl
    change g.1 = g.2 ∨ (Equiv.sumCongr col.symm (Equiv.refl _) (e g.1)).isRight ∨
      (Equiv.sumCongr col.symm (Equiv.refl _) (e g.2)).isRight
    rw [h1, h1]
    exact h.1

/-- **The SWAPs before a location**: those that bring the second qubit of a `CNOT` next to the first
one. -/
def swapsTo (r : SwapRule) (col : D ≃ Fin m) : QK D → List ((Fin m × Bool) × (Fin m × Bool))
  | .cx a b => walkTo (r m) (colDist (col a) (col b) - 1) (col a) (col b)
  | _ => []

/-- **The SWAPs after a location**: those that bring the second qubit of a `CNOT` home. -/
def swapsBack (r : SwapRule) (col : D ≃ Fin m) : QK D → List ((Fin m × Bool) × (Fin m × Bool))
  | .cx a b => walkBack (r m) (colDist (col a) (col b) - 1) (col a) (col b)
  | _ => []

namespace QSpec

/-- **The plan of a circuit**: a location uses the columns between those of its qubits, and the
second qubit of a `CNOT` is moved next to the first one and back. -/
def planOf (C : QSpec D n Out) (r : SwapRule) (col : D ≃ Fin m) : Plan (Fin m × Bool) n := fun j =>
  (colSpan ((C.blk j).image col) ×ˢ univ, swapsTo r col (C.kind j), swapsBack r col (C.kind j))

variable {C : QSpec D n Out} {r : SwapRule} {col : D ≃ Fin m} {Adj : ℕ × Bool → ℕ × Bool → Prop}
  {K : ℕ}

theorem planOf_eq_nil {j : Fin (n + 2)} (h : ∀ a b, C.kind j ≠ .cx a b) :
    (C.planOf r col j).2 = ([], []) := by
  unfold planOf
  cases hk : C.kind j with
  | cx a b => exact absurd hk (h a b)
  | _ => rfl

theorem planOf_of_cx {j : Fin (n + 2)} {a b : D} (h : C.kind j = .cx a b) :
    C.planOf r col j = (colSpan {col a, col b} ×ˢ univ,
      walkTo (r m) (colDist (col a) (col b) - 1) (col a) (col b),
      walkBack (r m) (colDist (col a) (col b) - 1) (col a) (col b)) := by
  unfold planOf blk
  rw [h]
  refine Prod.ext (congrArg (fun S => colSpan S ×ˢ univ) ?_) rfl
  change ({a, b} : Finset D).image col = _
  rw [image_insert, image_singleton]

/-- **The plan of a circuit is safe** (Section 15.2.1). -/
theorem isSafePlan_planOf (hr : IsSwapRule Adj r K) (C : QSpec D n Out) (col : D ≃ Fin m) :
    C.IsSafePlan (home col) (C.planOf r col) := by
  intro j
  by_cases h : ∃ a b, C.kind j = .cx a b
  · obtain ⟨a, b, h⟩ := h
    rw [planOf_of_cx h]
    obtain ⟨σ', τ', e1, -, -, s1, s2, f⟩ := walk_spec (hr.1 m) (colDist (col a) (col b) - 1)
      (col a) (col b) 1 1 (by omega)
    refine ⟨safeFrom_home col s1, ?_, ?_, fun g hg => ?_, fun h' => absurd h (h' a b)⟩
    · unfold home
      rw [moved_home, e1]
      exact safeFrom_home col s2
    · unfold home
      rw [moved_home, e1, moved_home, f]
    · obtain ⟨x, y, h1, h2, -, -⟩ := mem_walk _ _ _ (by omega) g hg
      exact ((hr.2.1 m x y h1).2 g h2).1
  · push Not at h
    rw [planOf_eq_nil h]
    exact ⟨trivial, trivial, rfl, by simp, fun _ => rfl⟩

/-- **The place of a location after the SWAPs**: the first qubit of a `CNOT` at home, the second one
at the column next to it. -/
theorem gateAt_of_cx (hr : IsSwapRule Adj r K) {j : Fin (n + 2)} {a b : D}
    (h : C.kind j = .cx a b) : C.gateAt (home col) (C.planOf r col) j =
      .cx (col a, false) (lastCol (colDist (col a) (col b) - 1) (col a) (col b), false) := by
  obtain ⟨σ', τ', e1, e2, e3, -, -, -⟩ := walk_spec (hr.1 m) (colDist (col a) (col b) - 1)
    (col a) (col b) 1 1 (by omega)
  unfold gateAt
  rw [h, planOf_of_cx h]
  unfold home
  rw [moved_home, e1]
  change QK.cx (σ'.symm (col a), false) (σ'.symm (col b), false) = _
  rw [show σ'.symm (col a) = col a from (Equiv.symm_apply_eq _).2 e2.symm,
    show σ'.symm (col b) = _ from (Equiv.symm_apply_eq _).2 e3.symm]

/-- The locations other than `CNOT`s are at home. -/
theorem gateAt_of_ne {j : Fin (n + 2)} (h : ∀ a b, C.kind j ≠ .cx a b) :
    C.gateAt (home col) (C.planOf r col) j =
      (C.kind j).at (fun d => (col d, false)) fun d => (col d, false) := by
  unfold gateAt
  rw [planOf_eq_nil h]
  rfl

/-- A location uses wires at the columns between those of its qubits. -/
theorem supp_gateAt_subset (hr : IsSwapRule Adj r K) (j : Fin (n + 2)) :
    (C.gateAt (home col) (C.planOf r col) j).supp ⊆ colSpan ((C.blk j).image col) ×ˢ univ := by
  by_cases h : ∃ a b, C.kind j = .cx a b
  · obtain ⟨a, b, h⟩ := h
    have h1 : (C.planOf r col j).1 = colSpan ((C.blk j).image col) ×ˢ univ := rfl
    rw [gateAt_of_cx hr h, ← h1, planOf_of_cx h]
    refine insert_subset_iff.2 ⟨mem_product.2 ⟨subset_colSpan _ (by simp), mem_univ _⟩,
      singleton_subset_iff.2 (mem_product.2 ⟨lastCol_mem _ _ _ (by omega), mem_univ _⟩)⟩
  · push Not at h
    rw [gateAt_of_ne h, QK.supp_at]
    intro w hw
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hw
    exact mem_product.2 ⟨subset_colSpan _ (mem_image_of_mem col hd), mem_univ _⟩

/-- **The plan of a circuit whose locations act on qubits less than `H` columns apart fits into
windows of `6 K H + 1` steps**: a `CNOT` needs less than `2 H` exchanges of `K` SWAPs of three steps
each. -/
theorem isPlan_planOf (hr : IsSwapRule Adj r K) {H : ℕ}
    (hH : ∀ j, ∀ a ∈ C.blk j, ∀ b ∈ C.blk j, colDist (col a) (col b) < H) :
    C.IsPlan (home col) (C.planOf r col) (6 * K * H + 1) := by
  intro j
  refine ⟨fun g hg => ?_, supp_gateAt_subset hr j, ?_⟩
  all_goals
    by_cases h : ∃ a b, C.kind j = .cx a b
  · obtain ⟨a, b, h⟩ := h
    rw [planOf_of_cx h] at hg ⊢
    obtain ⟨x, y, h1, h2, hx, hy⟩ := mem_walk _ _ _ (by omega) g hg
    obtain ⟨-, h3, h4⟩ := (hr.2.1 m x y h1).2 g h2
    refine ⟨mem_product.2 ⟨?_, mem_univ _⟩, mem_product.2 ⟨?_, mem_univ _⟩⟩
    · rcases h3 with h3 | h3 <;> rw [h3] <;> assumption
    · rcases h4 with h4 | h4 <;> rw [h4] <;> assumption
  · push Not at h
    rw [planOf_eq_nil h] at hg
    cases hg
  · obtain ⟨a, b, h⟩ := h
    rw [planOf_of_cx h]
    obtain ⟨h1, h2⟩ := length_walk_le (fun x y hxy => (hr.2.1 m x y hxy).1)
      (colDist (col a) (col b) - 1) (col a) (col b) (by omega)
    have h3 : colDist (col a) (col b) - 1 ≤ H := by
      have := hH j a (by rw [blk, h]; exact mem_insert_self a _) b
        (by rw [blk, h]; exact mem_insert_of_mem (mem_singleton_self b))
      omega
    have h4 := Nat.mul_le_mul_left K h3
    have h5 : 6 * K * H = 6 * (K * H) := by ring
    dsimp only
    omega
  · push Not at h
    rw [planOf_eq_nil h]
    change 3 * 0 + 1 + 3 * 0 ≤ _
    omega

/-- **The SWAPs of the plan are between neighbours.** -/
theorem adj_of_mem_planOf (hr : IsSwapRule Adj r K) {j : Fin (n + 2)}
    {g : (Fin m × Bool) × (Fin m × Bool)}
    (hg : g ∈ (C.planOf r col j).2.1 ++ (C.planOf r col j).2.2) :
    Adj (wireSite g.1) (wireSite g.2) := by
  by_cases h : ∃ a b, C.kind j = .cx a b
  · obtain ⟨a, b, h⟩ := h
    rw [planOf_of_cx h] at hg
    obtain ⟨x, y, h1, h2, -, -⟩ := mem_walk _ _ _ (by omega) g hg
    exact (hr.1 m x y h1).1 g h2
  · push Not at h
    rw [planOf_eq_nil h] at hg
    cases hg

/-- **The `CNOT`s after the SWAPs are between two neighbours.** -/
theorem adj_gateAt (hr : IsSwapRule Adj r K) {j : Fin (n + 2)} {u v : Fin m × Bool}
    (h : C.gateAt (home col) (C.planOf r col) j = .cx u v) :
    u ≠ v ∧ Adj (wireSite u) (wireSite v) := by
  by_cases h' : ∃ a b, C.kind j = .cx a b
  · obtain ⟨a, b, h'⟩ := h'
    rw [gateAt_of_cx hr h', QK.cx.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 := colDist_lastCol (colDist (col a) (col b) - 1) (col a) (col b) (by omega)
    have h2 : col a ≠ col b := fun h2 => by
      have h3 := C.valid j
      rw [h'] at h3
      exact h3 _ _ rfl (col.injective h2)
    have h3 : colDist (col a) (col b) ≠ 0 := fun h3 =>
      h2 (Fin.ext (by unfold colDist at h3; omega))
    have h4 : colDist (col a) (lastCol (colDist (col a) (col b) - 1) (col a) (col b)) = 1 := by
      omega
    generalize lastCol (colDist (col a) (col b) - 1) (col a) (col b) = c at h4 ⊢
    refine ⟨fun h5 => ?_, hr.2.2.1 _ _ (show LineAdj (col a).val c.val from ?_)⟩
    · obtain rfl : col a = c := congrArg Prod.fst h5
      unfold colDist at h4
      omega
    · unfold colDist at h4
      unfold LineAdj
      omega
  · push Not at h'
    rw [gateAt_of_ne h'] at h
    cases hk : C.kind j with
    | cx a b => exact absurd hk (h' a b)
    | _ => rw [hk] at h; cases h

end QSpec

end MemTower

end HilbertMB

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.ParallelPhase
import FTQCLean.FT.Decoding.Window.Schedule

/-!
# A phase channel concealing the entire register of a linked code

Independently sample one uniform label and one mask per block of each
wire. Place phase faults at the marked layers of the paths. Complementing
all masks on an outer logical operator preserves the law and translates
the fault by that operator modulo stabilizers. All these symmetries hold
for the same channel. The optimal entanglement fidelity is precisely
`2⁻ᴷ` for `K` logical qubits.
-/

open Finset Matrix SmallSetFlip SyndromePacking.BranchCode.Blocks

namespace WindowCode.Linked.Layout

abbrev Sites (V : Type*) (r q k h L : ℕ) :=
  Wire V (alphabet k h) (width r L) (layers r q k L)

abbrev Sample (V : Type*) (r q k h L : ℕ) :=
  MaskBudget.Draw (V × Block r q k L) (Label k h L) L

variable {V X : Type*} {A : Matrix X V F2} {q r k h L m : ℕ} (P : Layout A r q)
  [Fintype V] [DecidableEq V] [NeZero h]

/-- Offset within a block and block index are recovered from the layer. -/
noncomputable def marks (a : Sample V r q k h L) : Finset (Sites V r q k h L) :=
  univ.filter fun x =>
    ((layer r q k L).symm x.2.1).2 ∈ a.2 (x.1, ((layer r q k L).symm x.2.1).1) ∧
      P.paths a.1 x.1 x.2.1 = x.2.2

omit [DecidableEq V] in
theorem mem_marks {a : Sample V r q k h L} {v : V} {i : Block r q k L} {d : Fin L}
    {s : State (alphabet k h) (width r L)} :
    (v, layer r q k L (i, d), s) ∈ P.marks a ↔
    d ∈ a.2 (v, i) ∧ P.paths a.1 v (layer r q k L (i, d)) = s := by
  simp [marks]

def drop (x : Sites V r q k h L) := (x.1, x.2.1)

def seen (D : Finset (Sites V r q k h L)) (w : V × Block r q k L) : Finset (Fin L) :=
  univ.filter fun d => (w.1, layer r q k L (w.2, d)) ∈ D.image drop

theorem count (D : Finset (Sites V r q k h L)) (a : Sample V r q k h L)
    (hD : D ⊆ P.marks a) : ∑ w, #(seen D w) = #D := by
  have hin : Set.InjOn drop (D : Set (Sites V r q k h L)) := by
    rintro ⟨v, t, s⟩ hx ⟨v', t', s'⟩ hy he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have h1 : P.paths a.1 v t = s := (mem_filter.mp (hD hx)).2.2
    have h2 : P.paths a.1 v t = s' := (mem_filter.mp (hD hy)).2.2
    rw [h1.symm, h2.symm]
  have hc : #(D.image drop) =
      ∑ v : V, ∑ t : Fin (layers r q k L), if (v, t) ∈ D.image drop then 1 else 0 := by
    rw [← Fintype.sum_prod_type (f := fun x => if x ∈ D.image drop then 1 else 0), ← card_filter]
    simp
  rw [card_image_of_injOn hin] at hc
  rw [hc, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [← Equiv.sum_comp (layer r q k L) (fun t => if (v, t) ∈ D.image drop then 1 else 0),
    Fintype.sum_prod_type (f := fun i => if (v, layer r q k L i) ∈ D.image drop then 1 else 0)]
  simp only [seen, card_filter]

omit [NeZero h] [Fintype V] in
theorem mem_seen {D : Finset (Sites V r q k h L)} {v : V} {i : Block r q k L} {d : Fin L} :
    d ∈ seen D (v, i) ↔ ∃ s, (v, layer r q k L (i, d), s) ∈ D := by
  constructor
  · intro hd
    obtain ⟨⟨u, t, s⟩, hx, he⟩ := mem_image.mp (mem_filter.mp hd).2
    change (u, t) = (v, layer r q k L (i, d)) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨s, hx⟩
  · rintro ⟨s, hs⟩
    exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨(_, _, s), hs, rfl⟩⟩

/-- Probability of a phase pattern, using a uniform label independently
at every block of every wire. -/
noncomputable def law (k h : ℕ) [NeZero h] (μ : Finset (Fin L) → ℝ)
    (D : Finset (Sites V r q k h L)) :=
  ∑ a : Sample V r q k h L with P.marks a = D, MaskBudget.mass μ a

variable [NeZero L] [NeZero k]

theorem localStochastic {μ : Finset (Fin L) → ℝ} {p : ℝ}
    (hb : MaskBudget (Fintype.card (Label k h L)) μ p) :
    IsLocalStochastic (P.law k h μ) (fun _ => p) := by
  apply IsLocalStochasticSet.isLocalStochastic
    (w := fun a : Sample V r q k h L => MaskBudget.mass μ a) (X := P.marks)
    hb.mass_nn hb.sum_mass
  refine hb.assigned P.marks seen P.count ?_ ?_
  · rintro D a ha ⟨v, i⟩ d hd
    obtain ⟨s, hs⟩ := mem_seen.mp hd
    exact (P.mem_marks.mp (ha hs)).1
  · rintro D a a' ha ha' ⟨v, i⟩ hi
    obtain ⟨d, hd⟩ := ne_empty_iff_nonempty.mp hi
    obtain ⟨s, hs⟩ := mem_seen.mp hd
    exact P.determined ((P.mem_marks.mp (ha hs)).2.trans (P.mem_marks.mp (ha' hs)).2.symm)

/-! ## Outer logicals act by mask complementation -/

/-- Toggle all the layers on precisely the indicated wires. -/
def toggle (z : V → F2) (a : Sample V r q k h L) : Sample V r q k h L :=
  (a.1, fun w => if z w.1 = 0 then a.2 w else (a.2 w)ᶜ)

def swap (r q k h L : ℕ) (z : V → F2) : Equiv.Perm (Sample V r q k h L) :=
  let hi : Function.Involutive (toggle (r := r) (q := q) (k := k) (h := h) (L := L) z) := by
    intro a
    refine Prod.ext rfl (funext fun w => ?_)
    by_cases hw : z w.1 = 0 <;> simp [toggle, hw]
  hi.toPerm

omit [NeZero h] [NeZero L] [NeZero k] [DecidableEq V] in
theorem mass_swap {μ : Finset (Fin L) → ℝ} (hμ : ∀ S, μ Sᶜ = μ S) (z : V → F2)
    (a : Sample V r q k h L) :
    MaskBudget.mass μ (swap r q k h L z a) = MaskBudget.mass μ a := by
  change MaskBudget.mass μ (toggle z a) = _
  unfold MaskBudget.mass
  congr 1
  refine prod_congr rfl fun w _ => ?_
  by_cases hw : z w.1 = 0 <;> simp [toggle, hw, hμ]

omit [NeZero L] [NeZero k] in
theorem swap_marks (z : V → F2) (a : Sample V r q k h L) :
    F2.indicator (P.marks (swap r q k h L z a)) + F2.indicator (P.marks a) =
      path (P.paths a.1) z := by
  change F2.indicator (P.marks (toggle z a)) + _ = _
  funext ⟨v, t, s⟩
  obtain ⟨⟨i, d⟩, rfl⟩ := (layer r q k L).surjective t
  rcases F2.eq_zero_or_eq_one (z v) with hz | hz <;>
    by_cases hd : d ∈ a.2 (v, i) <;> by_cases ht : P.paths a.1 v (layer r q k L (i, d)) = s <;>
      simp [F2.indicator_apply, mem_marks, toggle, hz, hd, ht, line, path,
        eq_comm (a := s), F2.add_self]

variable [NeZero q] {C : CSSCode V}

/-- All the logical phase translations are hidden by the same distribution. -/
theorem hides {μ : Finset (Fin L) → ℝ} (hμ : ∀ S, μ Sᶜ = μ S)
    (hA : LinearCode.ofGenerator A = C.C_X) {z : V → F2}
    (hz : z ∈ C.C_X.dual) (hn : z ∉ C.C_Z) :
    (linked (alphabet k h) (width r L) C A (P.time k L)).HidesPhase (P.law k h μ)
      (straight (layers r q k L) 0 z) := by
  refine CSSCode.HidesPhase.of_pairs (MaskBudget.mass μ) P.marks (swap r q k h L z)
    (mass_swap hμ z) (straight_dual hA hz _) ?_ (fun a => ?_)
  · intro he
    exact hn (by simpa only [read_straight] using (phase_mem.mp he).2)
  · rw [← add_assoc, P.swap_marks]
    have hu : path (P.paths a.1) z ∈
        (linked (alphabet k h) (width r L) C A (P.time k L)).C_X.dual :=
      dual.mpr (path_kernel (P.route a.1) (P.synced a.1) ((outer_dual hA).mp hz))
    simpa only [read_path] using reduce hA hu 0

/-- Every pair of dual bases for the outer code lifts to a concealed basis. -/
theorem register {μ : Finset (Fin L) → ℝ} (hμ : ∀ S, μ Sᶜ = μ S)
    (hA : LinearCode.ofGenerator A = C.C_X) {K : Type*} [Fintype K]
    {lx lz : K → V → F2} (B : C.IsLogicalBasis lx lz) :
    ∃ x z : K → Sites V r q k h L → F2,
      (linked (alphabet k h) (width r L) C A (P.time k L)).IsLogicalBasis x z ∧
      ∀ i, (linked (alphabet k h) (width r L) C A (P.time k L)).HidesPhase (P.law k h μ) (z i) := by
  refine ⟨_, _, basis hA B 0, fun i => P.hides hμ hA (B.lz_mem i) ?_⟩
  intro he
  have hh := LinearCode.mem_dual.mp (B.lx_mem i) _ he
  rw [dotProduct_comm, B.dotProduct_self] at hh
  exact one_ne_zero hh

omit [NeZero h] [NeZero k] [NeZero L] [NeZero q] in
theorem balanced_compl (S : Finset (Fin (2 * m))) : balanced m Sᶜ = balanced m S := by
  simpa [SyndromePacking.BranchCode.Blocks.flip, product] using flip_product (fun _ : Fin 1 => S)

omit [NeZero L] [NeZero q] in
theorem budget [NeZero m] {p : ℝ} (hp : 0 < p) (hmp : 2 * (m : ℝ) * p ≤ 1) :
    MaskBudget (Fintype.card (Label k h (2 * m))) (balanced m) p ↔
      2 * (h : ℝ) ≤ m.centralBinom * ((alphabet k h : ℝ) ^ 2 * p) ^ m := by
  have he : (Fintype.card (Label k h (2 * m)) : ℝ) * (2 * h) =
      (alphabet k h : ℝ) ^ (2 * m) := by exact_mod_cast label_card k h (2 * m)
  rw [MaskBudget.sparse_iff (by positivity) (NeZero.pos m) hp hmp, mul_pow, ← pow_mul, ← he]
  have hh : 0 < (h : ℝ) := Nat.cast_pos.mpr (NeZero.pos h)
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (h : ℝ)), mul_one]
  ring_nf

end WindowCode.Linked.Layout

open Capacity IndependentNoise

namespace WindowCode.Linked.Layout

variable {V X K : Type} [Fintype V] [DecidableEq V] [Finite X] [Fintype K] [DecidableEq K]
  [Nonempty K] {C : CSSCode V} {A : Matrix X V F2} {r q k h L m : ℕ}
  [NeZero q] [NeZero k] [NeZero h] (P : Layout A r q)

/-- For any encoder of the full logical Hilbert space, an unrestricted
recovery cannot improve on uniform guessing of the logical phases.
A single recovery attains both optima. -/
theorem optimum [NeZero L] {μ : Finset (Fin L) → ℝ} {p : ℝ}
    (hA : LinearCode.ofGenerator A = C.C_X) (hμ : ∀ S, μ Sᶜ = μ S)
    (hb : MaskBudget (Fintype.card (Label k h L)) μ p)
    (U : Encoder (linked (alphabet k h) (width r L) C A (P.time k L)).toStabCode.codeSpace K) :
    CSSCode.PhaseOptimum U (P.law k h μ) (1 / 2 ^ C.toStabCode.numLogical) := by
  obtain ⟨x, z, hx, hz, he, hd⟩ := C.exists_logicalVectors
  have hB : C.IsLogicalBasis x z := CSSCode.IsLogicalBasis.ofPairing hx hz
    (by
      intro i j
      split
      · subst j; exact he i
      · exact hd i j ‹_›) (Fintype.card_fin _)
  obtain ⟨_, _, hB', hh⟩ := P.register (k := k) (h := h) hμ hA hB
  have hls := P.localStochastic hb
  have ho := CSSCode.HidesPhase.quantum hh hB'
    (H := checks (alphabet k h) (width r L) A (P.time k L)) rfl hls.nonneg hls.sum_eq_one U
  rwa [numLogical hA] at ho

/-- A finite-parameter criterion for a single local stochastic channel
that conceals every logical phase. -/
theorem attack [NeZero m] {p : ℝ}
    (hA : LinearCode.ofGenerator A = C.C_X) (hp : 0 < p) (hmp : 2 * (m : ℝ) * p ≤ 1)
    (hc : 2 * (h : ℝ) ≤ m.centralBinom * ((alphabet k h : ℝ) ^ 2 * p) ^ m) :
    IsLocalStochastic (P.law k h (balanced m)) (fun _ => p) ∧
    ∀ U : Encoder
      (linked (alphabet k h) (width r (2 * m)) C A (P.time k (2 * m))).toStabCode.codeSpace K,
      CSSCode.PhaseOptimum U (P.law k h (balanced m)) (1 / 2 ^ C.toStabCode.numLogical) :=
  let hb := (budget hp hmp).mpr hc
  ⟨P.localStochastic hb, P.optimum hA balanced_compl hb⟩

end WindowCode.Linked.Layout

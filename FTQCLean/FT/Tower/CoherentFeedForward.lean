/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentInput
import FTQCLean.FT.Tower.MagicTower

/-!
# Coherent non-Markovian noise with classical feed-forward

`QCoh.QNoise` (`FTQCLean.FT.Tower.CoherentClifford`) puts coherent noise with a shared bath on a
Clifford circuit whose gates are fixed in advance. Universality through `T` gates by injection
(Gottesman, Section 13.2) needs **classical feed-forward**: the `S` correction of an injection is
applied or not according to a measurement outcome, and at the level `L` of the concatenated
tower according to the logical outcome *decoded* from the physical record. This file sets up
coherent noise on the levels of the feed-forward tower `MTower.ilevel` (the Steane tower of a
circuit with causal feed-forward, `MTower.FCircuit`, `MTower.ILevel`) and proves the two facts
the threshold theorem needs: the evolution is still a sum of locally bounded fault-path
operators, and it is **causal**: on every register it agrees with the evolution of the circuit
whose gates are those the controller chooses on that register.

## The model

* **Register-controlled operators** (`QFF.selOp g X`): the component at the configuration `p` is
  the component of `X (g p.1)`, the operator chosen by the label `g` of the register. When the
  operators `X k` act at a cell `l` (`QFF.ReadsAt`: their component at `p` only reads the input
  at the register of `p` with the cell `l` cleared, as every location `QCoh.slotOp` and every
  faulty part does) and the label does not see the cell `l` (`QFF.CellInv`), the controlled
  operator is bounded by the bounds of the `X k` (`QFF.norm_selOp_le`) and is isometric on the
  states with a clear cell when they are (`QFF.norm_selOp_eq`).
* **The controller** (`QFF.sel lv l s`): on the register `s`, the logical record decoded in time
  order from the physical record of `s` (`MTower.ILevel.dec`), cut to the outcomes of smaller
  rank than the owner of `l`. It depends only on the cells of earlier ranks (`QFF.sel_congr`),
  in particular not on the cell of `l`.
* **Coherent noise with feed-forward** (`QFF.FFNoise lv H q`): for every logical record `κ` the
  slice `lv.slice κ` (the level with the gates chosen on `κ`; all slices share locations,
  qubits and program) carries a coherent noise `N κ` (`QCoh.QNoise`: ideal part the ideal
  location of the slice with any bath dynamics, faulty part of norm at most `q` acting on the
  qubits of the location, its cell and a shared bath), **causal**: at `l` it depends only on the
  outcomes decided before `l`. The physical location `l` applies the operator of the branch the
  controller chooses (`QFF.FFNoise.V`), and the evolution is their time-ordered product
  (`QFF.FFNoise.evolution`). The noise may depend on the classical information available to the
  controller.

## Main statements

* `QFF.norm_selOp_le`, `QFF.norm_selOp_eq`: controlled choices of operators acting at a cell.
* `QFF.FFNoise.sum_pathOp_and_isLocallyBounded` (**eqs. (15.34)-(15.38) with feed-forward**):
  the evolution is the sum of the fault-path operators, locally bounded with the rate `q`.
* `QFF.prod_apply_causal`, `QFF.FFNoise.pathOp_apply`, `QFF.FFNoise.evolution_apply`
  (**causality**): at a configuration `p`, every fault-path operator (and the evolution) with
  feed-forward agrees with that of the noise `N κ` of the branch `κ` decoded from the register of
  `p`. The record cells once written are never changed, and every decision only reads earlier
  cells.
* `QFF.FFNoise.norm_evolution`: isometric noise with feed-forward preserves the norm.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2 (eqs. (15.33)-(15.38)), Section 15.8.3 (Definition 15.2, Theorem 15.5), Section
13.2 (`T` by injection with classical feed-forward), Section 14.7 (Definition 14.9).
-/

open Matrix Finset

namespace QFF

open CSSTower HTower STower QCoh CoherentTower MTower QRead ATower

section Sel

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **A register-controlled operator**: the component at the configuration `p` is that of the
operator `X (g p.1)` chosen by the label `g` of the register `p.1`. -/
noncomputable def selOp {K : Type*} (g : (L → Bool) → K) (X : K → CoherentTower.Op (Cfg L Q) H) :
    CoherentTower.Op (Cfg L Q) H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Cfg L Q => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun p : Cfg L Q =>
      PiLp.proj (𝕜 := ℂ) 2 (fun _ : Cfg L Q => H) p ∘L X (g p.1)

theorem selOp_apply {K : Type*} (g : (L → Bool) → K) (X : K → CoherentTower.Op (Cfg L Q) H)
    (Ψ : StateSp (Cfg L Q) H) (p : Cfg L Q) : selOp g X Ψ p = X (g p.1) Ψ p := by
  simp [selOp]

/-- **An operator acting at the cell `l`**: its component at `p` only reads the input at the
configurations with the register of `p`, the cell `l` cleared (any qubits). The locations of a
circuit (`QCoh.slotOp`) and their sums act at their cell. -/
def ReadsAt (l : L) (X : CoherentTower.Op (Cfg L Q) H) : Prop :=
  ∀ (Ψ Ψ' : StateSp (Cfg L Q) H) (p : Cfg L Q),
    (∀ y, Ψ (Function.update p.1 l false, y) = Ψ' (Function.update p.1 l false, y)) →
      X Ψ p = X Ψ' p

theorem readsAt_slotOp (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) (E : Bool → H →L[ℂ] H) :
    ReadsAt l (slotOp l M E) := fun Ψ Ψ' p h => by
  rw [slotOp_apply, slotOp_apply]
  exact sum_congr rfl fun y _ => by rw [h y]

theorem ReadsAt.add {l : L} {X Y : CoherentTower.Op (Cfg L Q) H} (hX : ReadsAt l X)
    (hY : ReadsAt l Y) : ReadsAt l (X + Y) := fun Ψ Ψ' p h => by
  simp only [_root_.add_apply, PiLp.add_apply, hX Ψ Ψ' p h, hY Ψ Ψ' p h]

theorem ReadsAt.sub {l : L} {X Y : CoherentTower.Op (Cfg L Q) H} (hX : ReadsAt l X)
    (hY : ReadsAt l Y) : ReadsAt l (X - Y) := fun Ψ Ψ' p h => by
  simp only [_root_.sub_apply, PiLp.sub_apply, hX Ψ Ψ' p h, hY Ψ Ψ' p h]

theorem readsAt_zero (l : L) : ReadsAt l (0 : CoherentTower.Op (Cfg L Q) H) := fun _ _ _ _ => by
  simp

theorem ReadsAt.sum {ι : Type*} (s : Finset ι) {l : L} {X : ι → CoherentTower.Op (Cfg L Q) H}
    (hX : ∀ i ∈ s, ReadsAt l (X i)) : ReadsAt l (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using readsAt_zero (H := H) (Q := Q) l
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (hX i (mem_insert_self i s)).add (ih fun j hj => hX j (mem_insert_of_mem hj))

theorem ReadsAt.apply_eq_zero {l : L} {X : CoherentTower.Op (Cfg L Q) H} (hX : ReadsAt l X)
    {Ψ : StateSp (Cfg L Q) H} {p : Cfg L Q} (h : ∀ y, Ψ (Function.update p.1 l false, y) = 0) :
    X Ψ p = 0 := by
  rw [hX Ψ 0 p fun y => by rw [h y]; rfl, map_zero]
  rfl

/-- An operator acting at the cell `l` writes no other cell. -/
theorem ReadsAt.clearOff {l : L} {X : CoherentTower.Op (Cfg L Q) H} (hX : ReadsAt l X)
    {S : L → Prop} {Ψ : StateSp (Cfg L Q) H} (hΨ : ClearOff S Ψ) :
    ClearOff (fun l' => S l' ∨ l' = l) (X Ψ) := by
  intro p l' hl hp
  have hne : l' ≠ l := fun h => hl (Or.inr h)
  refine hX.apply_eq_zero fun y => hΨ _ l' (fun h => hl (Or.inl h)) ?_
  change Function.update p.1 l false l' = true
  rw [Function.update_of_ne hne]
  exact hp

theorem readsAt_selOp {K : Type*} (g : (L → Bool) → K) {l : L}
    {X : K → CoherentTower.Op (Cfg L Q) H} (hX : ∀ k, ReadsAt l (X k)) :
    ReadsAt l (selOp g X) := fun Ψ Ψ' p h => by
  rw [selOp_apply, selOp_apply]
  exact hX _ Ψ Ψ' p h

/-- **The block of the label `k`**: the components of `Ψ` at the registers labelled `k`. -/
def blk {K : Type*} (g : (L → Bool) → K) [DecidableEq K] (k : K) (Ψ : StateSp (Cfg L Q) H) :
    StateSp (Cfg L Q) H :=
  WithLp.toLp 2 fun p => if g p.1 = k then Ψ p else 0

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] [InnerProductSpace ℂ H] in
theorem blk_apply {K : Type*} (g : (L → Bool) → K) [DecidableEq K] (k : K)
    (Ψ : StateSp (Cfg L Q) H) (p : Cfg L Q) : blk g k Ψ p = if g p.1 = k then Ψ p else 0 := rfl

/-- A label not seeing the cell `l`. -/
def CellInv {K : Type*} (g : (L → Bool) → K) (l : L) : Prop :=
  ∀ s b, g (Function.update s l b) = g s

variable {K : Type*}

theorem selOp_apply_blk [DecidableEq K] {g : (L → Bool) → K} {l : L} (hg : CellInv g l)
    {X : K → CoherentTower.Op (Cfg L Q) H} (hX : ∀ k, ReadsAt l (X k))
    (Ψ : StateSp (Cfg L Q) H) (p : Cfg L Q) :
    selOp g X Ψ p = X (g p.1) (blk g (g p.1) Ψ) p := by
  rw [selOp_apply]
  refine hX _ _ _ p fun y => ?_
  rw [blk_apply, hg, ite_eq_left rfl]

theorem apply_blk_eq_zero [DecidableEq K] {g : (L → Bool) → K} {l : L} (hg : CellInv g l)
    {X : CoherentTower.Op (Cfg L Q) H} (hX : ReadsAt l X) {k : K}
    (Ψ : StateSp (Cfg L Q) H) {p : Cfg L Q} (hp : g p.1 ≠ k) : X (blk g k Ψ) p = 0 :=
  hX.apply_eq_zero fun y => by rw [blk_apply, hg, ite_eq_right hp]

theorem norm_sq_selOp [Fintype K] [DecidableEq K] {g : (L → Bool) → K} {l : L} (hg : CellInv g l)
    {X : K → CoherentTower.Op (Cfg L Q) H} (hX : ∀ k, ReadsAt l (X k))
    (Ψ : StateSp (Cfg L Q) H) :
    ‖selOp g X Ψ‖ ^ 2 = ∑ k, ‖X k (blk g k Ψ)‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [selOp_apply_blk hg hX, sum_eq_single (g p.1)]
  · intro k _ hk
    rw [apply_blk_eq_zero hg (hX k) Ψ (Ne.symm hk), norm_zero]
    norm_num
  · simp

omit [InnerProductSpace ℂ H] in
theorem norm_sq_eq_sum_blk [Fintype K] [DecidableEq K] (g : (L → Bool) → K)
    (Ψ : StateSp (Cfg L Q) H) :
    ‖Ψ‖ ^ 2 = ∑ k, ‖blk g k Ψ‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (g p.1)]
  · rw [blk_apply, ite_eq_left rfl]
  · intro k _ hk
    rw [blk_apply, ite_eq_right (Ne.symm hk), norm_zero]
    norm_num
  · simp

/-- **A register-controlled choice of operators acting at the cell `l` is bounded by their
bounds**, when the label does not see the cell `l`. -/
theorem norm_selOp_le [Finite K] {g : (L → Bool) → K} {l : L} (hg : CellInv g l)
    {X : K → CoherentTower.Op (Cfg L Q) H} (hX : ∀ k, ReadsAt l (X k)) {c : ℝ} (hc : 0 ≤ c)
    (hXc : ∀ k, ‖X k‖ ≤ c) : ‖selOp g X‖ ≤ c := by
  classical
  have := Fintype.ofFinite K
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun Ψ => ?_
  have hsq : ‖selOp g X Ψ‖ ^ 2 ≤ (c * ‖Ψ‖) ^ 2 := by
    rw [norm_sq_selOp hg hX, mul_pow, norm_sq_eq_sum_blk g Ψ, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((X k).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hXc k) (norm_nonneg _))) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **A register-controlled choice of isometries is an isometry** on the states whose cell `l`
is clear. -/
theorem norm_selOp_eq [Finite K] {g : (L → Bool) → K} {l : L} (hg : CellInv g l)
    {X : K → CoherentTower.Op (Cfg L Q) H} (hX : ∀ k, ReadsAt l (X k))
    (hiso : ∀ k (Φ : StateSp (Cfg L Q) H), (∀ p : Cfg L Q, p.1 l = true → Φ p = 0) →
      ‖X k Φ‖ = ‖Φ‖)
    {Ψ : StateSp (Cfg L Q) H} (hΨ : ∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) :
    ‖selOp g X Ψ‖ = ‖Ψ‖ := by
  classical
  have := Fintype.ofFinite K
  have hsq : ‖selOp g X Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    rw [norm_sq_selOp hg hX, norm_sq_eq_sum_blk g Ψ]
    refine sum_congr rfl fun k _ => ?_
    rw [hiso k _ fun p hp => by rw [blk_apply, hΨ p hp, ite_self]]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

end Sel

/-! ### The locations of coherent noise act at their cells -/

section Loc

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem _root_.QCoh.QNoise.readsAt_G {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q) (l : D.L) :
    ReadsAt l (N.G l) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
  obtain ⟨A, hA⟩ := N.ideal x hx
  rw [hA]
  exact readsAt_slotOp _ _ _

theorem _root_.QCoh.QNoise.readsAt_sub {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q)
    (l : D.L) : ReadsAt l (N.V l - N.G l) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
  obtain ⟨n, M, E, -, hME⟩ := N.local_fault x hx
  rw [hME]
  exact ReadsAt.sum _ fun i _ => readsAt_slotOp _ _ _

theorem _root_.QCoh.QNoise.readsAt_V {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q) (l : D.L) :
    ReadsAt l (N.V l) := by
  have e : N.V l = N.G l + (N.V l - N.G l) := by abel
  rw [e]
  exact (N.readsAt_G l).add (N.readsAt_sub l)

end Loc

/-! ### The controller of a level -/

section Controller

variable {Out : Type} {A : FCircuit Out}

theorem regRec_apply_congr {L Q : Type} [DecidableEq L] (P : List (L × Op Q)) {s s' : L → Bool}
    {t : L} (h : s t = s' t) : regRec P s t = regRec P s' t := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P x ih =>
    rw [regRec_snoc, regRec_snoc]
    obtain ⟨l, op⟩ := x
    cases op with
    | meas q =>
      change Function.update (regRec P s) l (s l) t = Function.update (regRec P s') l (s' l) t
      by_cases hl : t = l
      · subst hl
        rw [Function.update_self, Function.update_self, h]
      · rw [Function.update_of_ne hl, Function.update_of_ne hl, ih]
    | wait q => exact ih
    | prep q => exact ih
    | cnot a b hab => exact ih

/-- The logical record `κ` cut to the decisions before the location `l`: its outcomes of rank
smaller than that of the owner of `l`. -/
def trunc (lv : ILevel A) (l : lv.B.L) (κ : A.C.L → Bool) : A.C.L → Bool :=
  fun i => if A.rk i < A.rk (lv.own l) then κ i else false

theorem trunc_apply_of_lt (lv : ILevel A) (l : lv.B.L) (κ : A.C.L → Bool) {i : A.C.L}
    (hi : A.rk i < A.rk (lv.own l)) : trunc lv l κ i = κ i := by
  rw [trunc, ite_eq_left hi]

/-- **The decision of the controller at the location `l`** on the register `s`: the logical
record decoded in time order from the physical record of `s` (`MTower.ILevel.dec`), cut to the
outcomes decided before `l`. -/
noncomputable def sel (lv : ILevel A) (l : lv.B.L) (s : lv.B.L → Bool) : A.C.L → Bool :=
  trunc lv l (lv.dec (regRec lv.B.prog s))

/-- **The controller is causal**: its decision at `l` depends only on the cells of the locations
of smaller rank. -/
theorem sel_congr {lv : ILevel A} (hg : IGood A lv) (l : lv.B.L) {s s' : lv.B.L → Bool}
    (h : ∀ t, A.rk (lv.own t) < A.rk (lv.own l) → s t = s' t) : sel lv l s = sel lv l s' := by
  funext i
  unfold sel trunc
  split_ifs with hi
  · exact ILevel.dec_congr hg i fun t ht => regRec_apply_congr _ (h t (lt_of_le_of_lt ht hi))
  · rfl

theorem cellInv_sel {lv : ILevel A} (hg : IGood A lv) (l : lv.B.L) : CellInv (sel lv l) l :=
  fun _ _ => sel_congr hg l fun _ ht => Function.update_of_ne (fun h => (h ▸ ht).false) _ _

end Controller

/-! ### Coherent noise with feed-forward -/

section FF

variable {Out : Type} {A : FCircuit Out}

/-- **Coherent non-Markovian noise on a level with feed-forward.** For every logical record `κ`
the slice `lv.slice κ` (the level with the gates chosen on `κ`) carries coherent noise `N κ`
(`QCoh.QNoise`: ideal parts performing the gates of the slice, faulty parts of norm at most `q`
on the qubits of the location, its cell and a shared bath). The noise is **causal**: at the
location `l` it depends only on the outcomes decided before `l` (as the gates do,
`MTower.IGood.flags`). The physical location `l` applies the operator of the branch chosen by
the controller from the register (`QFF.FFNoise.V`). -/
structure FFNoise (lv : ILevel A) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : ℝ) where
  /-- The noise of the slice on every logical record. -/
  N : (κ : A.C.L → Bool) → QNoise (lv.slice κ) H q
  /-- The noise at a location depends only on the outcomes decided before it. -/
  causal : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) →
    (N κ).V l = (N κ').V l ∧ (N κ).G l = (N κ').G l

namespace FFNoise

variable {lv : ILevel A} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q : ℝ}

/-- **The physical location with feed-forward**: on the register `s`, the location operator of
the branch chosen by the controller (`QFF.sel`). -/
noncomputable def V (N : FFNoise lv H q) (l : lv.B.L) :
    CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  selOp (sel lv l) fun κ => (N.N κ).V l

/-- The ideal part of the physical location: the ideal location of the branch chosen by the
controller, with its bath dynamics. -/
noncomputable def G (N : FFNoise lv H q) (l : lv.B.L) :
    CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  selOp (sel lv l) fun κ => (N.N κ).G l

/-- **The evolution with feed-forward**: the time-ordered product of the physical locations. -/
noncomputable def evolution (N : FFNoise lv H q) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  evolS lv.B _ N.V

/-- The fault-path operators of the evolution with feed-forward (eq. (15.34)). -/
noncomputable def pathOp (N : FFNoise lv H q) (Φ : Finset lv.B.L) :
    CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  evolS lv.B _ (Φ.piecewise (fun l => N.V l - N.G l) N.G)

theorem V_sub_G (N : FFNoise lv H q) (l : lv.B.L) :
    N.V l - N.G l = selOp (sel lv l) fun κ => (N.N κ).V l - (N.N κ).G l := by
  ext Ψ p
  simp only [_root_.sub_apply, PiLp.sub_apply, V, G, selOp_apply]

theorem readsAt_V (N : FFNoise lv H q) (l : lv.B.L) : ReadsAt l (N.V l) :=
  readsAt_selOp _ fun κ => (N.N κ).readsAt_V l

theorem norm_V_le (N : FFNoise lv H q) (hg : IGood A lv) (l : lv.B.L) : ‖N.V l‖ ≤ 1 :=
  norm_selOp_le (cellInv_sel hg l) (fun κ => (N.N κ).readsAt_V l) zero_le_one
    fun κ => (N.N κ).norm_V_le l

theorem norm_sub_le (N : FFNoise lv H q) (hg : IGood A lv) (l : lv.B.L) :
    ‖N.V l - N.G l‖ ≤ q := by
  rw [V_sub_G]
  exact norm_selOp_le (cellInv_sel hg l) (fun κ => (N.N κ).readsAt_sub l)
    ((norm_nonneg _).trans ((N.N 0).norm_sub_le l)) fun κ => (N.N κ).norm_sub_le l

variable [Nontrivial H]

/-- **Eqs. (15.34)-(15.38) with feed-forward**: the evolution is the sum of the fault-path
operators, which are locally bounded with the rate `q`. -/
theorem sum_pathOp_and_isLocallyBounded (N : FFNoise lv H q) (hg : IGood A lv) :
    ∑ Φ, N.pathOp Φ = N.evolution ∧ IsLocallyBounded N.pathOp fun _ => q := by
  obtain ⟨h1, h2⟩ := NonMarkovianModel.isLocallyBounded_split
    (evolS lv.B (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)) (norm_evolS_le lv.B) N.G
    (fun l => N.V l - N.G l) fun l => by
      rw [add_sub_cancel]
      exact N.norm_V_le hg l
  refine ⟨h1.trans (by simp only [add_sub_cancel]; rfl), fun S => (h2 S).trans ?_⟩
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => N.norm_sub_le hg l

end FFNoise

end FF

/-! ### Causality: the feed-forward evolution on a register is that of its branch -/

section Causal

variable {Out : Type} {A : FCircuit Out} {lv : ILevel A}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Causality, prefix form.** For operators `Y κ l` acting at their cells and depending only
on the outcomes decided before `l`, the time-ordered product of the controlled operators over a
prefix of the program agrees, at every configuration whose register leads the controller to the
decisions of the logical record `κ`, with the product of the operators of the branch `κ`. -/
theorem prod_apply_causal (hg : IGood A lv)
    (Y : (A.C.L → Bool) → lv.B.L → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)
    (hY : ∀ κ l, ReadsAt l (Y κ l))
    (hc : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) → Y κ l = Y κ' l)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) :
    ∀ P : List (lv.B.L × Op lv.B.Q), P <+: lv.B.prog → ∀ (κ : A.C.L → Bool) (p : Cfg lv.B.L lv.B.Q),
      (∀ x ∈ P, sel lv x.1 p.1 = trunc lv x.1 κ) →
        (P.map fun x => selOp (sel lv x.1) fun τ => Y τ x.1).reverse.prod Ψ p =
          (P.map fun x => Y κ x.1).reverse.prod Ψ p := by
  intro P
  induction P using List.reverseRecOn with
  | nil => intro _ _ _ _; rfl
  | append_singleton P x ih =>
    intro hpre κ p hp
    have hP : P <+: lv.B.prog := (List.prefix_append P [x]).trans hpre
    have hsort : ∀ x' ∈ P, A.rk (lv.own x'.1) ≤ A.rk (lv.own x.1) := fun x' hx' =>
      (List.pairwise_append.mp (hg.sorted.sublist hpre.sublist)).2.2 x' hx' x
        (List.mem_singleton_self _)
    simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, selOp_apply,
      hp x (List.mem_append_right _ (List.mem_singleton_self _)),
      hc (trunc lv x.1 κ) κ x.1 fun i hi => trunc_apply_of_lt lv x.1 κ hi]
    refine hY κ x.1 _ _ p fun y => ih hP κ _ fun x' hx' => ?_
    rw [← hp x' (List.mem_append_left _ hx')]
    refine sel_congr hg x'.1 fun t ht => Function.update_of_ne (fun h => ?_) _ _
    subst h
    exact absurd (hsort x' hx') (not_le.mpr ht)

/-- **Causality**: the evolution with the controlled operators, at a configuration `p`, is the
evolution of the branch of the logical record decoded from the register of `p`. -/
theorem evolS_selOp_apply (hg : IGood A lv)
    (Y : (A.C.L → Bool) → lv.B.L → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)
    (hY : ∀ κ l, ReadsAt l (Y κ l))
    (hc : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) → Y κ l = Y κ' l)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    evolS lv.B _ (fun l => selOp (sel lv l) fun τ => Y τ l) Ψ p =
      evolS lv.B _ (Y (lv.dec (regRec lv.B.prog p.1))) Ψ p := by
  rw [evolS_apply, evolS_apply]
  exact prod_apply_causal hg Y hY hc Ψ lv.B.prog (List.prefix_refl _) _ p fun _ _ => rfl

namespace FFNoise

variable {q : ℝ}

/-- **The fault-path operators with feed-forward are causal**: at a configuration `p`, the
fault-path operator of `Φ` is that of the noise of the branch decoded from the register of `p`. -/
theorem pathOp_apply (N : FFNoise lv H q) (hg : IGood A lv) (Φ : Finset lv.B.L)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    N.pathOp Φ Ψ p = (N.N (lv.dec (regRec lv.B.prog p.1))).pathOp Φ Ψ p := by
  set Y : (A.C.L → Bool) → lv.B.L → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
    fun κ => Φ.piecewise (fun l => (N.N κ).V l - (N.N κ).G l) (N.N κ).G with hYdef
  have e : Φ.piecewise (fun l => N.V l - N.G l) N.G = fun l => selOp (sel lv l) fun τ => Y τ l := by
    funext l
    by_cases hl : l ∈ Φ
    · simp only [hYdef, Finset.piecewise_eq_of_mem _ _ _ hl, V_sub_G]
    · simp only [hYdef, Finset.piecewise_eq_of_notMem _ _ _ hl]
      rfl
  have hY : ∀ κ l, ReadsAt l (Y κ l) := fun κ l => by
    by_cases hl : l ∈ Φ
    · simp only [hYdef, Finset.piecewise_eq_of_mem _ _ _ hl]
      exact (N.N κ).readsAt_sub l
    · simp only [hYdef, Finset.piecewise_eq_of_notMem _ _ _ hl]
      exact (N.N κ).readsAt_G l
  have hc : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) → Y κ l = Y κ' l := by
    intro κ κ' l h
    obtain ⟨h1, h2⟩ := N.causal κ κ' l h
    by_cases hl : l ∈ Φ
    · simp only [hYdef, Finset.piecewise_eq_of_mem _ _ _ hl, h1, h2]
    · simp only [hYdef, Finset.piecewise_eq_of_notMem _ _ _ hl, h2]
  rw [pathOp, e, evolS_selOp_apply hg Y hY hc Ψ p]
  rfl

/-- **The evolution with feed-forward is causal**: at a configuration `p` it is the evolution of
the noise of the branch decoded from the register of `p`. -/
theorem evolution_apply (N : FFNoise lv H q) (hg : IGood A lv)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    N.evolution Ψ p = (N.N (lv.dec (regRec lv.B.prog p.1))).evolution Ψ p := by
  exact evolS_selOp_apply hg (fun κ l => (N.N κ).V l) (fun κ l => (N.N κ).readsAt_V l)
    (fun κ κ' l h => (N.causal κ κ' l h).1) Ψ p

/-- **Isometric coherent noise with feed-forward preserves the norm** of every input with a
clear register: the controlled locations are isometries on the states whose cell is clear. -/
theorem norm_evolution (N : FFNoise lv H q) (hg : IGood A lv) (hN : ∀ κ, (N.N κ).IsIsometric)
    {v : StateSp (Cfg lv.B.L lv.B.Q) H} (hv : ClearOff (fun _ => False) v) :
    ‖N.evolution v‖ = ‖v‖ := by
  have key : ∀ P : List (lv.B.L × Op lv.B.Q), (P.map Prod.fst).Nodup →
      ClearOff (fun l => l ∈ P.map Prod.fst) ((P.map fun x => N.V x.1).reverse.prod v) ∧
        ‖(P.map fun x => N.V x.1).reverse.prod v‖ = ‖v‖ := by
    intro P
    induction P using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨fun p l' _ hp => hv p l' id hp, ?_⟩
      rw [List.map_nil, List.reverse_nil, List.prod_nil, one_apply_eq_self]
    | append_singleton P x ih =>
      intro hnd
      have hnd' : (P.map Prod.fst).Nodup := by
        rw [List.map_append] at hnd
        exact (List.nodup_append.mp hnd).1
      have hx : x.1 ∉ P.map Prod.fst := by
        rw [List.map_append] at hnd
        intro h
        exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
      obtain ⟨hc, hn⟩ := ih hnd'
      have e : ((P ++ [x]).map fun x => N.V x.1).reverse.prod =
          N.V x.1 * (P.map fun x => N.V x.1).reverse.prod := by simp
      rw [e, mul_apply_eq_comp]
      refine ⟨fun p l' hl hp => (N.readsAt_V x.1).clearOff hc p l' (fun h => hl ?_) hp, ?_⟩
      · rcases h with h | h
        · exact List.mem_map.mpr (by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
                                     exact ⟨y, List.mem_append_left _ hy, rfl⟩)
        · exact List.mem_map.mpr ⟨x, List.mem_append_right _ (List.mem_singleton_self _), h.symm⟩
      · refine (norm_selOp_eq (cellInv_sel hg x.1) (fun κ => (N.N κ).readsAt_V x.1)
          (fun κ Φ hΦ => hN κ x.1 Φ hΦ) fun p hp => hc p x.1 hx hp).trans hn
  have h := (key lv.B.prog lv.B.nodup).2
  rwa [evolution, evolS_apply]

end FFNoise

end Causal

end QFF

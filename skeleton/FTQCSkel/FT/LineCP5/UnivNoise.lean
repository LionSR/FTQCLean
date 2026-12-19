/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.Threshold
import FTQCLean.FT.Tower.BaconShor5Universal
import FTQCLean.FT.Tower.CoherentFeedForward

/-!
# Coherent noise with classical feed-forward on the universal `[[25, 1, 5]]` tower

Gottesman, Section 15.2.2 (p. 284) with Section 15.8.3: the fault-tolerant computer on a single
line of qubits, under coherent non-Markovian noise. Universality of the `[[25, 1, 5]]` tower
(`BS5Tower.UCirc`, `BS5Tower.ULevel`) is by measurements and preparations whose bases are chosen
by a classical controller on the logical record decoded from the physical record. This file
puts coherent noise with a shared bath on such a level, as `QFF.FFNoise` does on the Steane
levels, and proves that the evolution is a sum of locally bounded fault-path operators and is
causal: on every register it is the evolution of the circuit with the bases the controller
chooses on that register.

## Main definitions

* `BS5Tower.ULevel.cut`, `BS5Tower.ULevel.ctl`: the decision of the controller at a location.
* `BS5Tower.ULevel.sliceS`: the level with the bases chosen on a logical record, as a Clifford
  circuit.
* `BS5Tower.UNoise`: coherent noise with feed-forward on a level; `UNoise.V`, `UNoise.G`,
  `UNoise.evolution`, `UNoise.pathOp`.

## Main statements

* `BS5Tower.UNoise.sum_pathOp_and_isLocallyBounded` (**eqs. (15.34)-(15.38) with
  feed-forward**).
* `BS5Tower.UNoise.pathOp_apply`, `BS5Tower.UNoise.evolution_apply` (**causality**).
* `BS5Tower.UNoise.norm_evolution`: isometric noise with feed-forward preserves the norm.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 15.8.2 (eqs. (15.33)-(15.38)), Section 15.8.3 (Definition 15.2,
Theorem 15.5), Section 13.2.
-/

open Finset QCoh QFF CoherentTower
open CSSTower (Circuit Op)

namespace BS5Tower

/-! ### The controller of a level -/

section Controller

variable {Out : Type} {A : UCirc Out}

/-- The logical record `κ` cut to the decisions before the location `l`: its outcomes of rank
smaller than that of the owner of `l`. -/
def ULevel.cut (lv : ULevel A) (l : lv.B.L) (κ : A.C.L → Bool) : A.C.L → Bool :=
  fun i => if A.rk i < A.rk (lv.own l) then κ i else false

theorem ULevel.cut_apply_of_lt (lv : ULevel A) (l : lv.B.L) (κ : A.C.L → Bool) {i : A.C.L}
    (hi : A.rk i < A.rk (lv.own l)) : lv.cut l κ i = κ i := by
  rw [ULevel.cut, ite_eq_left hi]

/-- **The decision of the controller at the location `l`** on the register `s`: the logical
record decoded in time order from the physical record of `s` (`BS5Tower.ULevel.dec`), cut to
the outcomes decided before `l`. -/
noncomputable def ULevel.ctl (lv : ULevel A) (l : lv.B.L) (s : lv.B.L → Bool) : A.C.L → Bool :=
  lv.cut l (lv.dec (regRec lv.B.prog s))

/-- **The controller is causal**: its decision at `l` depends only on the cells of the locations
of smaller rank. -/
theorem ULevel.ctl_congr {lv : ULevel A} (hg : UGood A lv) (l : lv.B.L) {s s' : lv.B.L → Bool}
    (h : ∀ t, A.rk (lv.own t) < A.rk (lv.own l) → s t = s' t) : lv.ctl l s = lv.ctl l s' := by
  funext i
  unfold ULevel.ctl ULevel.cut
  split_ifs with hi
  · exact ULevel.dec_congr hg i fun t ht => regRec_apply_congr _ (h t (lt_of_le_of_lt ht hi))
  · rfl

/-- The decision of the controller at `l` does not read the cell of `l`. -/
theorem ULevel.cellInv_ctl {lv : ULevel A} (hg : UGood A lv) (l : lv.B.L) :
    CellInv (lv.ctl l) l :=
  fun _ _ => ULevel.ctl_congr hg l fun _ ht =>
    Function.update_of_ne (fun h => (h ▸ ht).false) _ _

/-- **A CSS circuit as a Clifford circuit**, as a reducible definition (it is `BS5Line.toS`):
no location is a Hadamard or a phase gate. -/
abbrev cssS {O : Type} (C : Circuit O) : STower.Circuit O :=
  { toHCircuit := { toCircuit := C, had := fun _ => false }, ph := fun _ => false,
    dg := fun _ => false }

theorem cssS_eq_toS {O : Type} (C : Circuit O) : cssS C = BS5Line.toS C := rfl

theorem isCSS_cssS {O : Type} (C : Circuit O) : PhaseInput.IsCSS (cssS C) := fun _ => ⟨rfl, rfl⟩

/-- **The level with the bases chosen on the logical record `κ`, as a Clifford circuit** without
Hadamard or phase gates. All these circuits share locations, qubits and program. -/
abbrev ULevel.sliceS (lv : ULevel A) (κ : A.C.L → Bool) : STower.Circuit (A.C.L → Bool) :=
  cssS (lv.slice κ)

end Controller

/-! ### Coherent noise with feed-forward -/

section Noise

variable {Out : Type} {A : UCirc Out}

/-- **Coherent non-Markovian noise on a level of the universal tower** (Gottesman,
Definition 15.2 with the classical controller of Section 13.2). For every logical record `κ` the
level with the bases chosen on `κ` carries coherent noise `N κ` with a shared bath
(`QCoh.QNoise`: ideal parts performing the locations of that circuit with any bath dynamics,
faulty parts of norm at most `q` on the qubits of the location, its cell and the bath). The
noise is **causal**: at the location `l` it depends only on the outcomes decided before `l`.
The physical location `l` applies the operator of the branch chosen by the controller from the
register (`BS5Tower.UNoise.V`). -/
structure UNoise (lv : ULevel A) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : ℝ) where
  /-- The noise of the level on every logical record. -/
  N : (κ : A.C.L → Bool) → QNoise (lv.sliceS κ) H q
  /-- The noise at a location depends only on the outcomes decided before it. -/
  causal : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) →
    (N κ).V l = (N κ').V l ∧ (N κ).G l = (N κ').G l

namespace UNoise

variable {lv : ULevel A} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q : ℝ}

/-- **The physical location with feed-forward**: on the register `s`, the location operator of
the branch chosen by the controller. -/
noncomputable def V (N : UNoise lv H q) (l : lv.B.L) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  selOp (lv.ctl l) fun κ => (N.N κ).V l

/-- The ideal part of the physical location: the ideal location of the branch chosen by the
controller, with its bath dynamics. -/
noncomputable def G (N : UNoise lv H q) (l : lv.B.L) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  selOp (lv.ctl l) fun κ => (N.N κ).G l

/-- **The evolution with feed-forward**: the time-ordered product of the physical locations. -/
noncomputable def evolution (N : UNoise lv H q) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  evolS (cssS lv.B) _ N.V

/-- The fault-path operators of the evolution with feed-forward (eq. (15.34)). -/
noncomputable def pathOp (N : UNoise lv H q) (Φ : Finset lv.B.L) :
    CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  evolS (cssS lv.B) _ (Φ.piecewise (fun l => N.V l - N.G l) N.G)

theorem V_sub_G (N : UNoise lv H q) (l : lv.B.L) :
    N.V l - N.G l = selOp (lv.ctl l) fun κ => (N.N κ).V l - (N.N κ).G l := by
  ext Ψ p
  rw [_root_.sub_apply, PiLp.sub_apply, V, G, selOp_apply, selOp_apply, selOp_apply]
  rfl

theorem readsAt_V (N : UNoise lv H q) (l : lv.B.L) : ReadsAt l (N.V l) :=
  readsAt_selOp _ fun κ => (N.N κ).readsAt_V l

theorem norm_V_le (N : UNoise lv H q) (hg : UGood A lv) (l : lv.B.L) : ‖N.V l‖ ≤ 1 :=
  norm_selOp_le (ULevel.cellInv_ctl hg l) (fun κ => (N.N κ).readsAt_V l) zero_le_one
    fun κ => (N.N κ).norm_V_le l

theorem norm_sub_le (N : UNoise lv H q) (hg : UGood A lv) (l : lv.B.L) :
    ‖N.V l - N.G l‖ ≤ q := by
  rw [V_sub_G]
  exact norm_selOp_le (ULevel.cellInv_ctl hg l) (fun κ => (N.N κ).readsAt_sub l)
    ((norm_nonneg _).trans ((N.N 0).norm_sub_le l)) fun κ => (N.N κ).norm_sub_le l

/-- **Eqs. (15.34)-(15.38) with feed-forward on the universal tower**: the evolution is the sum
of the fault-path operators, which are locally bounded with the rate `q`. -/
theorem sum_pathOp_and_isLocallyBounded [Nontrivial H] (N : UNoise lv H q) (hg : UGood A lv) :
    ∑ Φ, N.pathOp Φ = N.evolution ∧ IsLocallyBounded N.pathOp fun _ => q := by
  obtain ⟨h1, h2⟩ := NonMarkovianModel.isLocallyBounded_split
    (evolS (cssS lv.B) (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H))
    (norm_evolS_le (cssS lv.B)) N.G (fun l => N.V l - N.G l) fun l => by
      rw [add_sub_cancel]
      exact N.norm_V_le hg l
  refine ⟨h1.trans (by simp only [add_sub_cancel]; rfl), fun S => (h2 S).trans ?_⟩
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => N.norm_sub_le hg l

end UNoise

end Noise

/-! ### Causality: the evolution on a register is that of its branch -/

section Causal

variable {Out : Type} {A : UCirc Out} {lv : ULevel A}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Causality, prefix form.** For operators `Y κ l` acting at their cells and depending only
on the outcomes decided before `l`, the time-ordered product of the controlled operators over a
prefix of the program agrees, at every configuration whose register leads the controller to the
decisions of the logical record `κ`, with the product of the operators of the branch `κ`. -/
theorem prod_apply_causal (hg : UGood A lv)
    (Y : (A.C.L → Bool) → lv.B.L → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)
    (hY : ∀ κ l, ReadsAt l (Y κ l))
    (hc : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) → Y κ l = Y κ' l)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) :
    ∀ P : List (lv.B.L × Op lv.B.Q), P <+: lv.B.prog → ∀ (κ : A.C.L → Bool) (p : Cfg lv.B.L lv.B.Q),
      (∀ x ∈ P, lv.ctl x.1 p.1 = lv.cut x.1 κ) →
        (P.map fun x => selOp (lv.ctl x.1) fun τ => Y τ x.1).reverse.prod Ψ p =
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
      hc (lv.cut x.1 κ) κ x.1 fun i hi => lv.cut_apply_of_lt x.1 κ hi]
    refine hY κ x.1 _ _ p fun y => ih hP κ _ fun x' hx' => ?_
    rw [← hp x' (List.mem_append_left _ hx')]
    refine ULevel.ctl_congr hg x'.1 fun t ht => Function.update_of_ne (fun h => ?_) _ _
    subst h
    exact absurd (hsort x' hx') (not_le.mpr ht)

/-- **Causality**: the evolution with the controlled operators, at a configuration `p`, is the
evolution of the branch of the logical record decoded from the register of `p`. -/
theorem evolS_selOp_apply (hg : UGood A lv)
    (Y : (A.C.L → Bool) → lv.B.L → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)
    (hY : ∀ κ l, ReadsAt l (Y κ l))
    (hc : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) → Y κ l = Y κ' l)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    evolS (cssS lv.B) _ (fun l => selOp (lv.ctl l) fun τ => Y τ l) Ψ p =
      evolS (cssS lv.B) _ (Y (lv.dec (regRec lv.B.prog p.1))) Ψ p := by
  rw [evolS_apply, evolS_apply]
  exact prod_apply_causal hg Y hY hc Ψ lv.B.prog (List.prefix_refl _) _ p fun _ _ => rfl

namespace UNoise

variable {q : ℝ}

/-- **The fault-path operators with feed-forward are causal**: at a configuration `p`, the
fault-path operator of `Φ` is that of the noise of the branch decoded from the register of `p`. -/
theorem pathOp_apply (N : UNoise lv H q) (hg : UGood A lv) (Φ : Finset lv.B.L)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    N.pathOp Φ Ψ p = (N.N (lv.dec (regRec lv.B.prog p.1))).pathOp Φ Ψ p := by
  set Y : (A.C.L → Bool) → lv.B.L → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
    fun κ => Φ.piecewise (fun l => (N.N κ).V l - (N.N κ).G l) (N.N κ).G with hYdef
  have e : Φ.piecewise (fun l => N.V l - N.G l) N.G = fun l => selOp (lv.ctl l) fun τ => Y τ l := by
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
theorem evolution_apply (N : UNoise lv H q) (hg : UGood A lv)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    N.evolution Ψ p = (N.N (lv.dec (regRec lv.B.prog p.1))).evolution Ψ p := by
  exact evolS_selOp_apply hg (fun κ l => (N.N κ).V l) (fun κ l => (N.N κ).readsAt_V l)
    (fun κ κ' l h => (N.causal κ κ' l h).1) Ψ p

/-- **Isometric coherent noise with feed-forward preserves the norm** of every input with a
clear register: the controlled locations are isometries on the states whose cell is clear. -/
theorem norm_evolution (N : UNoise lv H q) (hg : UGood A lv) (hN : ∀ κ, (N.N κ).IsIsometric)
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
      · refine (norm_selOp_eq (ULevel.cellInv_ctl hg x.1) (fun κ => (N.N κ).readsAt_V x.1)
          (fun κ Φ hΦ => hN κ x.1 Φ hΦ) fun p hp => hc p x.1 hx hp).trans hn
  have h := (key lv.B.prog lv.B.nodup).2
  rwa [evolution, evolS_apply]

end UNoise

end Causal

end BS5Tower

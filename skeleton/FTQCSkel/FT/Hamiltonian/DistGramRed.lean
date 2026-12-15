/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistLeafTwist

/-!
# The coherent level reduction of Pauli-instrument runs

Lemma 14.5 reduces the outcome distribution of a level with Pauli faults to that of the level
below with the faults of the bad locations (`QHam.exists_bornLawI_jbadToW`). Lemma 15.7 needs
the same reduction for the decoded Gram form of a *pair* of runs with Pauli instruments
(`QHam.pinstM`), whose bad sets lie in the input waits of the raw magic states: the Gram form at
the level `n + 1` is a constant times the Gram form at the level `n` of the runs with the
reduced faults.

The reduced faults are explicit, so that the same Pauli operator on the raw register serves
every input state and both runs of a pair:
* `QHam.pinstF`: the Pauli fault of a Pauli instrument, its record flip moved into the flip of
  the recorded bit;
* `QHam.redFill`: the faults of the waits of a filled circuit moved to the attributed locations
  (`QHam.wfault`, with the operations of the program);
* `QHam.redW`: one level of the scheduled tower, the waits removed and then the deterministic
  Lemma 14.5 with an injection prefix (`CTower.simJ`, `CFrame.injG`), which does not depend on
  the input state;
* `QHam.redP`, `QHam.redPTo`: the reduced Pauli instruments of one level and of all levels;
* `QHam.leafP`: the *leaf Pauli*, the frame on the raw register read off the reduced faults at
  the input waits of the raw magic states.

## Main statements

* `QHam.bornLawI_redW`: the explicit reduction preserves the outcome distribution on every
  input (the witness of `QHam.exists_bornLawI_jbad` and `QHam.exists_bornLawI_fillW`, fixed).
* `QHam.exists_pframe_pinst`: a run with Pauli instruments is a monomial frame of the ideal run.
* `QHam.exists_gram_redW`: the coherent level reduction of the Gram form of a pair of
  Pauli-instrument runs with leaf bad sets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5 and Theorem 14.6 (level reduction), Section 13.2 (injection, L11774, L11813),
Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

section Gen

variable {L : Type} [DecidableEq L]

/-- **The Pauli fault of a Pauli instrument** on the fault path `Ψ` (`QHam.pinstOp`): the Pauli
operator of the instrument after the location, and its record flip added to the flip of the
recorded bit in both pictures; trivial off `Ψ`. -/
def pinstF (Ψ : Finset L) (g : L → Fault × Bool × Bool) (l : L) : Fault :=
  if l ∈ Ψ then
    (((g l).1.1.1, xor (g l).1.1.2 (g l).2.1), ((g l).1.2.1, xor (g l).1.2.2 (g l).2.1))
  else 0

theorem pinstF_of_notMem {Ψ : Finset L} (g : L → Fault × Bool × Bool) {l : L} (hl : l ∉ Ψ) :
    pinstF Ψ g l = 0 :=
  ite_eq_right_of_eq_false _ _ (eq_false hl)

end Gen

section Push

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

open PFrame

/-- **The frame push through a location with a change of operators**: if the frame is clean at
the cell `l` and `K b π = ν b (π' K' (b + a))` for both outcomes `b`, then the location with the
operators `K` applied after the frame is the frame flipping the cell by `a`, with the phase `ν`
on it and the Pauli operator `π'`, applied after the location with the operators `K'`. -/
theorem slotC_act_of_mul {U : PFrame L Q} {l : L} (hU : U.Clean l)
    (K K' : Bool → Matrix (Q → F2) (Q → F2) ℂ) (a : Bool) (ν : Bool → ℂ) (π' : Pauli Q)
    (h : ∀ b, K b * Pauli.toMatrix U.pauli = ν b • (Pauli.toMatrix π' * K' (b + a)))
    (ξ : Cfg L Q → ℂ) : slotC l K (U.act ξ) = (U.next l a ν π').act (slotC l K' ξ) := by
  funext p
  obtain ⟨s, x⟩ := p
  rw [slotC_eq_mulVec, act, ph_next hU.2]
  simp only [act, slotC_eq_mulVec]
  rw [ph_update_of_clean hU.2]
  have e1 : (fun y => U.ph s * (Pauli.toMatrix U.pauli *ᵥ fun y' =>
      ξ (Function.update s l false + U.flip, y')) y) =
      U.ph s • (Pauli.toMatrix U.pauli *ᵥ fun y' => ξ (Function.update (s + U.flip) l false, y'))
      := by
    funext y
    rw [update_add_of_false hU.1]
    rfl
  have e2 : (fun y => (K' ((s + (U.next l a ν π').flip) l) *ᵥ fun y' =>
      ξ (Function.update (s + (U.next l a ν π').flip) l false, y')) y) =
      (K' (s l + a) *ᵥ fun y' => ξ (Function.update (s + U.flip) l false, y')) := by
    have h1 : (s + (U.next l a ν π').flip) l = s l + a := by
      simp [next]
    have h2 : Function.update (s + (U.next l a ν π').flip) l false =
        Function.update (s + U.flip) l false := by
      funext l'
      by_cases h : l' = l
      · subst h
        simp
      · simp [next, Function.update_of_ne h]
    rw [h1, h2]
  rw [e1, e2, mulVec_smul, mulVec_mulVec, mulVec_mulVec, h (s l), smul_mulVec, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring_nf
  rfl

omit [DecidableEq L] in
/-- The trivial frame acts as the identity. -/
theorem act_one (ξ : Cfg L Q → ℂ) : (⟨0, fun _ _ => 1, 1⟩ : PFrame L Q).act ξ = ξ := by
  funext p
  simp [act, ph]

end Push

section SStep

variable {Q : Type} [DecidableEq Q]

/-- **Every location has a symplectic step** from any bits: the bits after a preparation are
cleared on its qubit, a measurement keeps them, gates conjugate them. -/
theorem exists_sstep (β h p : Bool) (op : Op Q) (w : (Q → F2) × (Q → F2)) :
    ∃ w' a, SStep β h p op w w' a := by
  cases op with
  | prep q =>
    refine ⟨(if β then w.1 else Function.update w.1 q 0,
      if β then Function.update w.2 q 0 else w.2), _, rfl, fun j hj => ?_, ?_⟩
    · cases β <;> simp [Function.update_of_ne hj]
    · cases β <;> simp
  | meas q => exact ⟨w, _, rfl, fun j _ => ⟨rfl, rfl⟩, by cases β <;> rfl⟩
  | cnot c t _ => exact ⟨_, false, rfl, rfl⟩
  | wait q => exact ⟨_, false, rfl, rfl⟩

end SStep

section Fill

variable {Out : Type}

/-- **The faults of the waits of a filled circuit, moved to the attributed locations**: the
faults `QHam.wfault` with the operations of the program. -/
noncomputable def redFill (D : STower.Circuit Out) (τ : D.L → ℕ) (G : (wfill D τ).L → Fault) :
    D.L → Fault :=
  wfault G (opOf D)

/-- The moved faults vanish at a location to which no fault is attributed. -/
theorem redFill_eq_zero (D : STower.Circuit Out) (τ : D.L → ℕ) (G : (wfill D τ).L → Fault)
    {l : D.L} (hl : ∀ x, wattr D.prog τ x = l → G x = 0) : redFill D τ G l = 0 := by
  simp only [redFill, wfault]
  rw [hl (Sum.inl l) rfl, Finset.sum_eq_zero fun c hc => ?_, add_zero]
  rw [hl (Sum.inr c) (Finset.mem_filter.mp hc).2, emb_zero]

/-- **The waits removed from the record distribution, with explicit faults**: the distribution
of the records of the locations of `D` in the filled circuit with Pauli faults `G` is the
record distribution of `D` with the moved faults `QHam.redFill`, on every input. -/
theorem recDistI_redFill (D : STower.Circuit Out) (τ : D.L → ℕ) (hτ : IsSched D.prog τ)
    (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (G : (wfill D τ).L → Fault) (r : D.L → Bool) :
    ∑ ρ' : (wfill D τ).L → Bool,
      (if (fun l => ρ' (Sum.inl l)) = r then recDistI (wfill D τ) ρ G ρ' else 0) =
        recDistI D ρ (redFill D τ G) r := by
  have hop : ∀ y ∈ D.prog, opOf D y.1 = y.2 := fun y hy => opOf_eq' D hy
  suffices h : (fun r : D.L → Bool => ∑ ρ' : (wfill D τ).L → Bool,
      if (fun l => ρ' (Sum.inl l)) = r then recDistI (wfill D τ) ρ G ρ' else 0) =
        recDistI D ρ (redFill D τ G) from congrFun h r
  refine eq_of_fhat_eq fun a => ?_
  have hm : fhat (fun r : D.L → Bool => ∑ ρ' : (wfill D τ).L → Bool,
      if (fun l => ρ' (Sum.inl l)) = r then recDistI (wfill D τ) ρ G ρ' else 0) a =
        fhat (recDistI (wfill D τ) ρ G) (Sum.elim a fun _ => false) := fhat_marg _ a
  rw [hm]
  refine (fourier_recDistI (wfill D τ) ρ G _).trans
    (Eq.trans ?_ (fourier_recDistI D ρ _ a).symm)
  have e1 := sback_wprog (P := D.prog) (τ := τ) hτ D.nodup (Sum.elim D.basis fun _ => false)
    (Sum.elim D.had fun _ => false) (Sum.elim D.ph fun _ => false)
    (Sum.elim D.dg fun _ => false) (Sum.elim a fun _ => false) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) G (opOf D) hop (some (0, 0, 0))
  have e2 := pmatO_sback_sortP D.basis D.had D.ph D.dg a (wfault G (opOf D)) τ hτ
    (fun y _ => lt_wsteps τ y.1) D.nodup (some (0, 0, 0))
  exact congrArg (fun M => (trace (ρ * M)).re) ((congrArg pmatO e1).trans e2)

/-- **The waits removed from the outcome distribution, with explicit faults**: the filled
circuit with Pauli faults `G` has the outcome distribution of the circuit with the moved faults
`QHam.redFill`, on every input. -/
theorem bornLawI_redFill [DecidableEq Out] (D : STower.Circuit Out) (τ : D.L → ℕ)
    (hτ : IsSched D.prog τ) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (G : (wfill D τ).L → Fault) :
    bornLawI D ρ (redFill D τ G) = bornLawI (wfill D τ) ρ G := by
  funext x
  simp only [bornLawI, ← recDistI_redFill D τ hτ ρ G]
  have h : ∀ r : D.L → Bool, (if D.readout r = x then ∑ ρ' : (wfill D τ).L → Bool,
      (if (fun l => ρ' (Sum.inl l)) = r then recDistI (wfill D τ) ρ G ρ' else 0) else 0) =
        ∑ ρ' : (wfill D τ).L → Bool, if (fun l => ρ' (Sum.inl l)) = r then
          (if D.readout (fun l => ρ' (Sum.inl l)) = x then recDistI (wfill D τ) ρ G ρ' else 0)
          else 0 := by
    intro r
    split_ifs with hr
    · refine Finset.sum_congr rfl fun ρ' _ => ?_
      split_ifs with h1 h2 <;> simp_all
    · refine (Finset.sum_eq_zero fun ρ' _ => ?_).symm
      split_ifs with h1 h2 <;> simp_all
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

end Fill

section Level

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **One level of the explicit reduction**: the faults `G` of the next level with its waits,
moved off the waits (`QHam.redFill`) and then simulated by the faults of the bad locations of
the level (`CTower.simJ`, the deterministic Lemma 14.5 with an injection prefix on the circuit
of the record `κ'`). -/
noncomputable def redW (lv : JLevel A R) (τ : lv.B.L → ℕ) (κ' : A.C.L → Bool)
    (Φ : Finset (lv.nextW τ).B.L) (G : (lv.nextW τ).B.L → Fault) : lv.B.L → Fault :=
  CTower.simJ lv (Φ.image (wattr lv.next.B.prog (lv.injTime τ)))
    (fun _ => redFill lv.next.B (lv.injTime τ) G) κ'

/-- The reduced faults vanish off the bad locations. -/
theorem redW_eq_zero (lv : JLevel A R) (τ : lv.B.L → ℕ) (κ' : A.C.L → Bool)
    (Φ : Finset (lv.nextW τ).B.L) (G : (lv.nextW τ).B.L → Fault) {l : lv.B.L}
    (hl : l ∉ jbadW lv τ Φ) : redW lv τ κ' Φ G l = 0 :=
  ite_eq_right_of_eq_false _ _ (eq_false hl)

/-- **The explicit level reduction preserves the outcome distribution** (Lemma 14.5 and
Theorem 14.6 with an injection prefix): the circuit of the record `κ'` at the next level with
its waits, with Pauli faults `F` confined to `Φ`, has the outcome distribution of the circuit of
`κ'` at the level with the faults `QHam.redW`, on every input density `σ`. -/
theorem bornLawI_redW (lv : JLevel A R) (hg : JGood A lv) {τ : lv.B.L → ℕ}
    (hτ : IsSched lv.next.B.prog (lv.injTime τ)) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (κ' : A.C.L → Bool) {Φ : Finset (lv.nextW τ).B.L}
    {F : (lv.nextW τ).B.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    bornLawI ((lv.toI σ).slice κ') (lv.toI σ).inp (redW lv τ κ' Φ F) =
      bornLawI (((lv.nextW τ).toI σ).slice κ') ((lv.nextW τ).toI σ).inp F := by
  have hP : PrepFirstS (Set.range lv.ι) lv.fP := by
    rw [← lv.coe_regT]
    exact prepFirstS_fixP lv.range_subset_regT (hg.pf κ').prepFirst
  have hF' : ∀ s, s ∉ Φ.image (wattr lv.next.B.prog (lv.injTime τ)) →
      redFill lv.next.B (lv.injTime τ) F s = 0 := fun s hs =>
    redFill_eq_zero _ _ _ fun x hx => hF x fun hxΦ => hs (mem_image.mpr ⟨x, hxΦ, hx⟩)
  have h2 := CFrame.bornLawI_injG (C := fixT ((lv.toI σ).slice κ') lv.regT) hg.inj hP
    (wl := lv.wl) (fun r => firstOn_fixP (lv.mem_regT r) (hg.first r))
    (fun r => (hg.wlf κ' r).1) (fun r => (hg.wlf κ' r).2) hσ hF'
  exact ((bornLawI_fixT ((lv.toI σ).slice κ') lv.range_subset_regT (hg.pf κ') (lv.toI σ).inp
    (redW lv τ κ' Φ F)).symm.trans h2).trans
    (bornLawI_redFill ((lv.next.toI σ).slice κ') (lv.injTime τ) hτ (lv.next.toI σ).inp F)

end Level

section Inst

variable {Out : Type}

open PFrame

/-- **The frame step of a Pauli instrument over an ideal step**: if a frame clean at the cell of
`x` steps through the ideal location `x` with the flip `a`, the phase `ν` and the Pauli operator
`π'`, then the Pauli instrument `(f, d, e)` at `x` after the frame is the frame with the flip
`d + a`, the phase `b ↦ (-1)^{e b} ν (b + d)` and the Pauli operator `P_f π'` after the ideal
location. -/
theorem slotC_pinstOp_act (D : STower.Circuit Out) {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    (g₀ : Fault × Bool × Bool) {U : PFrame D.L D.Q} (hc : U.Clean x.1) {a : Bool}
    {ν : Bool → ℂ} {π' : Pauli D.Q}
    (hK : ∀ b, idealK D x b * Pauli.toMatrix U.pauli =
      ν b • (Pauli.toMatrix π' * idealK D x (b + a))) (ξ : Cfg D.L D.Q → ℂ) :
    slotC x.1 (pinstOp D x.1 g₀) (U.act ξ) =
      (U.next x.1 (g₀.2.1 + a) (fun b => (if g₀.2.2 && b then (-1 : ℂ) else 1) * ν (b + g₀.2.1))
        (⟨toF (faultX x.2 g₀.1), toF (faultZ x.2 g₀.1), 0⟩ * π')).act
        (slotC x.1 (idealM D x.1) ξ) := by
  obtain ⟨f, d, e⟩ := g₀
  set Pf : Pauli D.Q := ⟨toF (faultX x.2 f), toF (faultZ x.2 f), 0⟩
  have hpin : ∀ b, pinstOp D x.1 (f, d, e) b =
      (if e && b then (-1 : ℂ) else 1) • (Pauli.toMatrix Pf * idealK D x (b + d)) := by
    intro b
    unfold pinstOp
    rw [opOf_eq' D hx, skraus_eq_pmat_mul]
    rfl
  refine slotC_act_of_mul hc _ _ _ _ _ (fun b => ?_) ξ
  rw [hpin, idealM_eq D hx, Matrix.smul_mul, Matrix.mul_assoc, hK, Matrix.mul_smul, smul_smul,
    map_mul, ← Matrix.mul_assoc, add_assoc]

/-- **A Pauli-instrument run along a program is a frame of the ideal run**: from a frame of
unit phases clean at the cells of the program, pushing the Pauli instruments on `Φ` through the
program gives one frame of unit phases after the ideal run. -/
theorem exists_pframe_foldl (D : STower.Circuit Out) (Φ : Finset D.L)
    (g : D.L → Fault × Bool × Bool) :
    ∀ (P : List (D.L × Op D.Q)) (U : PFrame D.L D.Q), (∀ x ∈ P, x ∈ D.prog) →
      (P.map Prod.fst).Nodup → (∀ y ∈ P, U.Clean y.1) →
      (∀ l b, star (U.cph l b) * U.cph l b = 1) →
      ∃ V : PFrame D.L D.Q, (∀ l b, star (V.cph l b) * V.cph l b = 1) ∧ ∀ ξ,
        P.foldl (fun ξ x => slotC x.1 (pinstM D Φ g x.1) ξ) (U.act ξ) =
          V.act (P.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ) ξ)
  | [], U, _, _, _, hU => ⟨U, hU, fun _ => rfl⟩
  | x :: P, U, hsub, hnd, hcl, hU => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne : ∀ y ∈ P, y.1 ≠ x.1 := fun y hy e => hnd.1 (e ▸ List.mem_map_of_mem hy)
    have hx := hsub x List.mem_cons_self
    have hc := hcl x List.mem_cons_self
    obtain ⟨w', a, hs⟩ := exists_sstep (D.basis x.1) (D.had x.1) (D.ph x.1) x.2
      (U.pauli.x, U.pauli.z)
    obtain ⟨ν, π', ⟨a', ν', π'', -, hν, hK, hW⟩, -⟩ := exists_fstep_of_sstep (d := D.dg x.1) hc hs
    obtain ⟨W, hWc, hWu, hstep⟩ : ∃ W : PFrame D.L D.Q, (∀ y ∈ P, W.Clean y.1) ∧
        (∀ l b, star (W.cph l b) * W.cph l b = 1) ∧ ∀ ξ,
          slotC x.1 (pinstM D Φ g x.1) (U.act ξ) = W.act (slotC x.1 (idealM D x.1) ξ) := by
      have hcl' : ∀ (a₀ : Bool) (ν₀ : Bool → ℂ) (π₀ : Pauli D.Q), ∀ y ∈ P,
          (U.next x.1 a₀ ν₀ π₀).Clean y.1 := fun _ _ _ y hy =>
        clean_next U (hne y hy) _ _ _ (hcl y (List.mem_cons_of_mem _ hy))
      have hun : ∀ (a₀ : Bool) (ν₀ : Bool → ℂ) (π₀ : Pauli D.Q),
          (∀ b, star (ν₀ b) * ν₀ b = 1) →
            ∀ l b, star ((U.next x.1 a₀ ν₀ π₀).cph l b) * (U.next x.1 a₀ ν₀ π₀).cph l b = 1 :=
        fun _ ν₀ _ hν₀ l b => by
          by_cases hl : l = x.1
          · subst hl
            simp only [next, Function.update_self]
            exact hν₀ b
          · simp only [next, Function.update_of_ne hl]
            exact hU l b
      have hK' : ∀ b, idealK D x b * Pauli.toMatrix U.pauli =
          ν' b • (Pauli.toMatrix π'' * idealK D x (b + a')) := hK
      by_cases hxΦ : x.1 ∈ Φ
      · have e : pinstM D Φ g x.1 = pinstOp D x.1 (g x.1) := ite_eq_left hxΦ
        refine ⟨_, hcl' _ _ _, hun _ _ _ fun b => ?_, fun ξ =>
          (congrArg (fun K => slotC x.1 K (U.act ξ)) e).trans
            (slotC_pinstOp_act D hx (g x.1) hc hK' ξ)⟩
        rw [star_mul', mul_mul_mul_comm, hν]
        split_ifs <;> simp
      · have e : pinstM D Φ g x.1 = idealM D x.1 := ite_eq_right hxΦ
        refine ⟨_, hcl' a' ν' π'', hun _ _ _ hν, fun ξ => ?_⟩
        rw [e]
        exact slotC_act_of_mul hc _ _ a' ν' π'' (fun b => by rw [idealM_eq D hx]; exact hK' b) ξ
    obtain ⟨V, hV, e⟩ := exists_pframe_foldl D Φ g P W
      (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hnd.2 hWc hWu
    refine ⟨V, hV, fun ξ => ?_⟩
    simp only [List.foldl_cons]
    rw [hstep]
    exact e _

end Inst

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The reduced Pauli instruments of one level**: the Pauli instruments `g` on `Φ` at the
level `n + 1`, as Pauli faults (`QHam.pinstF`), reduced to the level `n` (`QHam.redW`), with no
record flip and no outcome sign. -/
noncomputable def redP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (Φ : Finset (jlevelW (compMagic A M F) (n + 1)).B.L)
    (g : (jlevelW (compMagic A M F) (n + 1)).B.L → Fault × Bool × Bool) :
    (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool :=
  fun l => (redW (jlevelW (compMagic A M F) n) (jtimeW (compMagic A M F) n) κ' Φ
    (pinstF Φ g) l, false, false)

/-- **The reduced Pauli instruments at the level `0`**: the fault path and the Pauli instruments
of the level `n`, reduced level by level (`QHam.redP`, on the bad sets `QHam.jbadW`). -/
noncomputable def redPTo (κ' : (compW A M F).C.L → Bool) :
    (n : ℕ) → Finset (jlevelW (compMagic A M F) n).B.L →
      ((jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) →
        Finset (jlevelW (compMagic A M F) 0).B.L ×
          ((jlevelW (compMagic A M F) 0).B.L → Fault × Bool × Bool)
  | 0, Φ, g => (Φ, g)
  | n + 1, Φ, g => redPTo κ' n (jbadW (jlevelW (compMagic A M F) n) (jtimeW (compMagic A M F) n) Φ)
      (redP A M F κ' n Φ g)

/-- **The leaf Pauli of Pauli instruments at the level `0`**: the `X` and `Z` bits, on the raw
magic qubit `r`, of the faults moved to its input wait from the waits attributed to it. -/
noncomputable def leafP0 (Φ₀ : Finset (jlevelW (compMagic A M F) 0).B.L)
    (g₀ : (jlevelW (compMagic A M F) 0).B.L → Fault × Bool × Bool) : Fr (Rm × F.Lv) :=
  (fun r => toF (faultX (opOf (jlevel0 (compMagic A M F)).B (Sum.inl r))
      (redFill (jlevel0 (compMagic A M F)).B (seqTime (jlevel0 (compMagic A M F)).B)
        (pinstF Φ₀ g₀) (Sum.inl r))) ((jlevel0 (compMagic A M F)).ι r),
    fun r => toF (faultZ (opOf (jlevel0 (compMagic A M F)).B (Sum.inl r))
      (redFill (jlevel0 (compMagic A M F)).B (seqTime (jlevel0 (compMagic A M F)).B)
        (pinstF Φ₀ g₀) (Sum.inl r))) ((jlevel0 (compMagic A M F)).ι r))

/-- **The leaf Pauli of Pauli instruments at the level `n`**: the leaf Pauli of their reduction
to the level `0`. -/
noncomputable def leafP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (Φ : Finset (jlevelW (compMagic A M F) n).B.L)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) : Fr (Rm × F.Lv) :=
  leafP0 A M F (redPTo A M F κ' n Φ g).1 (redPTo A M F κ' n Φ g).2

variable {A M F}

/-- **A Pauli-instrument run is a monomial frame of the ideal run**: pushing the Pauli operators,
record flips and outcome signs of the instruments forward through the ideal locations gives one
frame `V` with unit cell phases mapping the ideal run from `ψ` to the run with the
instruments from `ψ`, for every `ψ`. -/
theorem exists_pframe_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (Φ : Finset (jlevelW (compMagic A M F) n).B.L)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ V : PFrame (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q,
      (∀ l b, star (V.cph l b) * V.cph l b = 1) ∧ ∀ ψ,
        runW A M F n (pinstM ((lvn A M F n).slice κ') Φ g) ψ =
          V.act (runW A M F n (pinstM ((lvn A M F n).slice κ') ∅ g) ψ) := by
  set D := (lvn A M F n).slice κ'
  obtain ⟨V, hV, e⟩ := exists_pframe_foldl D Φ g D.prog ⟨0, fun _ _ => 1, 1⟩ (fun _ h => h)
    D.nodup (fun _ _ => ⟨rfl, rfl⟩) fun _ _ => by simp
  have hid : pinstM D ∅ g = idealM D := funext fun l => by simp [pinstM]
  refine ⟨V, hV, fun ψ => ?_⟩
  have h := e (QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ ψ))
  rw [act_one] at h
  unfold runW QRead.runF
  rw [hid]
  exact h

-- SKEL unit=g15.dtw_gram size=L route=frames of the two runs, decoder per rectangle; unit file
/-- **The coherent level reduction of a pair of Pauli-instrument runs** (Lemma 14.5 in Gram
form, Lemma 15.7). For Pauli instruments `g` on `Φ` and `g'` on `Φ'` at the level `n + 1`,
whose level-`0` bad sets lie in the input waits of the raw magic states, the decoded Gram form
of their runs is one constant `j` times the decoded Gram form at the level `n` of the runs with
the reduced Pauli instruments `QHam.redP` on the bad sets `QHam.jbadW`, for all inputs `ψ`, `φ`
and every logical record `κ`.

**Parked (false as stated):** a measurement-record flip bit on a leaf error correction changes the
right side but not the left, and at level `n ≥ 1` `redP` drops the simulated record flips.
Correcting `pinstF` and `redP` does not suffice: the corrected statement depends on the gauge
choice of `CFrame.simG` at bad measurement locations. Closing it needs an amplitude-level
Lemma 14.5 through bad Steane exRecs, estimated at 2.7k-5.5k lines. The word version of
Theorem 15.5 is proved in the wrong-outcome form `QHam.exists_threshold_word_hamiltonian`. -/
theorem exists_gram_redW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) (n + 1)).B.L}
    (hΦ : jbadToW (compMagic A M F) (n + 1) Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) (n + 1) Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) (n + 1)).B.L → Fault × Bool × Bool) :
    ∃ j : ℂ, ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
      gramQ (readQ ((lvn A M F (n + 1)).slice κ'))
          (runW A M F (n + 1) (pinstM ((lvn A M F (n + 1)).slice κ') Φ g) ψ)
          (runW A M F (n + 1) (pinstM ((lvn A M F (n + 1)).slice κ') Φ' g') φ) κ =
        j * gramQ (readQ ((lvn A M F n).slice κ'))
          (runW A M F n (pinstM ((lvn A M F n).slice κ')
            (jbadW (jlevelW (compMagic A M F) n) (jtimeW (compMagic A M F) n) Φ)
            (redP A M F κ' n Φ g)) ψ)
          (runW A M F n (pinstM ((lvn A M F n).slice κ')
            (jbadW (jlevelW (compMagic A M F) n) (jtimeW (compMagic A M F) n) Φ')
            (redP A M F κ' n Φ' g')) φ) κ := by
  sorry

end QHam

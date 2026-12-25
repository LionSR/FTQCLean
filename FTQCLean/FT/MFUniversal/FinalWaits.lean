/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.Waits

/-!
# Wires that wait until the end of the circuit (Sections 10.1.3, 15.4.3)

Gottesman, Section 10.1.3 with Section 15.4.3: if measurements are possible only at the end of the
computation, a qubit waits from its last gate to the end, and a wait is a location that can be
faulty. So at the end of a circuit with classical wires every wire waits once more. If no such wait
is faulty, the outcome distribution is that of the circuit without them: an operator of a wait is
diagonal in the values of the wires, and the values of the wires are all that is read.

## Main definitions

* `MFGad.LvlT.padded X`: **the circuit `X` followed by a wait of every wire**.

## Main statements

* `HilbertStrip.KFam.sum_diag_app`: a map with operators diagonal on the register does not change
  the distribution of the values of the register.
* `MFGad.LvlT.exists_real_padded`: if no wait at the end is faulty, the outcome distribution is that
  of a realization of the circuit.
* `MFGad.LvlT.ideal_padded`, `MFGad.LvlT.cohClose_padded`: the ideal outcome distribution, and the
  cost of the fault paths that change it.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 10.1.3, 15.4.3 (pp. 299–300).
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertStrip

namespace KFam

variable {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- **A trace-preserving map whose operators are diagonal on the register does not change the
distribution of the values of the register.** -/
theorem sum_diag_app {K : KFam (L × R)} (hK : K.IsTP)
    (h : ∀ k x y e e', x ≠ y → K.op k (x, e) (y, e') = 0) (ρ : Matrix (L × R) (L × R) ℂ) (x : L) :
    ∑ e, K.app ρ (x, e) (x, e) = ∑ e, ρ (x, e) (x, e) := by
  set P : Matrix (L × R) (L × R) ℂ := diagonal fun p => if p.1 = x then 1 else 0 with hP
  have hPM : ∀ M : Matrix (L × R) (L × R) ℂ, (P * M).trace = ∑ e, M (x, e) (x, e) := by
    intro M
    simp only [trace, diag_apply, hP, diagonal_mul, Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp
  have hc : ∀ k, P * K.op k = K.op k * P := by
    intro k
    ext p q
    rw [hP, diagonal_mul, mul_diagonal]
    by_cases hpq : p.1 = q.1
    · rw [hpq, mul_comm]
    · rw [h k p.1 q.1 p.2 q.2 hpq, mul_zero, zero_mul]
  rw [← hPM, ← hPM, app, Matrix.mul_sum, trace_sum]
  calc ∑ k, (P * (K.op k * ρ * (K.op k)ᴴ)).trace
      = ∑ k, ((K.op k)ᴴ * K.op k * (P * ρ)).trace := by
        refine sum_congr rfl fun k _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (P * ρ).trace := by
        rw [← trace_sum, ← Matrix.sum_mul, show ∑ k, (K.op k)ᴴ * K.op k = 1 from hK, Matrix.one_mul]

end KFam

end HilbertStrip

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

open WLoc AmplitudeRep

variable {Out : Type} [Fintype Out] [DecidableEq Out] (X : LvlT Out)

/-- **The locations of the circuit followed by a wait of every wire.** -/
noncomputable def LvlT.padKind (l : Fin (X.n + Fintype.card X.W + 2)) : WLoc X.W :=
  if h : l.val < X.n + 2 then X.Ws.kind ⟨l, h⟩
  else wait X.Ws.bit ((Fintype.equivFin X.W).symm ⟨l.val - (X.n + 2), by have := l.isLt; omega⟩)

/-- The locations of the circuit. -/
theorem LvlT.padKind_of_lt {l : Fin (X.n + Fintype.card X.W + 2)} (h : l.val < X.n + 2) :
    X.padKind l = X.Ws.kind ⟨l, h⟩ :=
  dite_eq_left h

/-- The waits at the end. -/
theorem LvlT.padKind_of_ge {l : Fin (X.n + Fintype.card X.W + 2)} (h : ¬l.val < X.n + 2) :
    ∃ w, X.padKind l = wait X.Ws.bit w :=
  ⟨_, dite_eq_right h⟩

/-- Every location of the circuit with waits at the end has a gadget. -/
theorem LvlT.padKind_mem (l : Fin (X.n + Fintype.card X.W + 2)) :
    X.padKind l ∈ mfDomT X.Ws.bit := by
  by_cases h : l.val < X.n + 2
  · rw [X.padKind_of_lt h]
    exact X.hdom _
  · obtain ⟨w, hw⟩ := X.padKind_of_ge h
    rw [hw]
    exact mem_mfDomT_of_mem_mfDom (wait_mem_mfDom _ _)

/-- **The circuit followed by a wait of every wire.** -/
noncomputable def LvlT.padded : LvlT Out where
  W := X.W
  n := X.n + Fintype.card X.W
  Ws :=
    { bit := X.Ws.bit
      kind := X.padKind
      ok := fun l => ok_of_mem_mfDomT (X.padKind_mem l)
      fresh := fun l q c hl => by
        have h : l.val < X.n + 2 := by
          by_contra h
          obtain ⟨w, hw⟩ := X.padKind_of_ge h
          exact wait_ne_copy _ _ _ _ (hw.symm.trans hl)
        rw [X.padKind_of_lt h] at hl
        obtain ⟨i, hi, hr, hm⟩ := X.Ws.fresh _ q c hl
        have hi2 := i.isLt
        refine ⟨⟨i, by omega⟩, hi, (X.padKind_of_lt i.isLt).trans hr, fun m h1 h2 hc => ?_⟩
        have h3 : m.val < X.n + 2 := h2.trans h
        rw [X.padKind_of_lt h3] at hc ⊢
        exact hm ⟨m, h3⟩ h1 h2 hc
      input := X.Ws.input
      input_norm := X.Ws.input_norm
      read := X.Ws.read }
  hdom := X.padKind_mem

/-- The locations of the circuit among those of the circuit with waits at the end. -/
def LvlT.padEmb : Fin (X.n + 2) ↪ Fin (X.padded.n + 2) :=
  ⟨fun j => ⟨j, j.isLt.trans_le (by change _ ≤ X.n + Fintype.card X.W + 2; omega)⟩,
    fun _ _ h => Fin.ext (congrArg (fun l : Fin (X.padded.n + 2) => l.val) h)⟩

/-- The location `j` of the circuit. -/
theorem LvlT.kind_padEmb (j : Fin (X.n + 2)) : X.padded.Ws.kind (X.padEmb j) = X.Ws.kind j :=
  X.padKind_of_lt j.isLt

/-- **The waits at the end.** -/
noncomputable def LvlT.pads : Finset (Fin (X.padded.n + 2)) :=
  univ.filter fun l => ¬l.val < X.n + 2

/-- The number of waits at the end is the number of wires. -/
theorem LvlT.card_pads_le : X.pads.card ≤ Fintype.card X.W := by
  refine (card_le_card_of_injOn (fun l : Fin (X.padded.n + 2) => l.val - (X.n + 2))
    (t := range (Fintype.card X.W)) (fun l hl => ?_) fun l hl l' hl' h => ?_).trans_eq
      (card_range _)
  · have h1 := (mem_filter.1 hl).2
    have h2 : l.val < X.n + Fintype.card X.W + 2 := l.isLt
    exact mem_range.2 (show l.val - (X.n + 2) < _ by omega)
  · have h1 := (mem_filter.1 (mem_coe.1 hl)).2
    have h2 := (mem_filter.1 (mem_coe.1 hl')).2
    dsimp only at h
    exact Fin.ext (by omega)

/-- **If no wait at the end is faulty, the outcome distribution is that of a realization of the
circuit** with the same faults. -/
theorem LvlT.exists_real_padded {Φ : Finset (Fin (X.padded.n + 2))} (r : X.padded.Ws.noisy.Real Φ)
    (hΦ : ∀ l ∈ X.pads, l ∉ Φ) :
    ∃ r₀ : X.Ws.noisy.Real (Φ.preimage X.padEmb X.padEmb.injective.injOn),
      X.Ws.noisy.out r₀ = X.padded.Ws.noisy.out r := by
  obtain ⟨E, r⟩ := r
  set s := (ChCircuit.CohLocalRealization.toCohRealization r).toShadow with hs
  let s₀ : X.Ws.circuit.shadow.Realization (X.W → E.1) univ :=
    { env := s.env
      env_psd := s.env_psd
      env_trace := s.env_trace
      loc := fun j => s.loc (X.padEmb j)
      loc_tp := fun j => s.loc_tp _
      loc_ideal := fun j hj => absurd (mem_univ j) hj }
  have hid : ∀ j ∉ Φ.preimage X.padEmb X.padEmb.injective.injOn,
      KFam.CohIdealOn (X.Ws.circuit.gate j) (s₀.loc j) := by
    intro j hj
    have h := ChCircuit.CohLocalRealization.loc_ideal r (X.padEmb j) fun h => hj (mem_preimage.2 h)
    change KFam.CohIdealOn (X.padded.Ws.kind (X.padEmb j)).fam _ at h
    rwa [X.kind_padEmb] at h
  have hloc : ∀ j k, IsBlockLocal ((s₀.loc j).op k) (X.Ws.supp j) := by
    intro j k
    have h := ChCircuit.CohLocalRealization.loc_local r (X.padEmb j) k
    rwa [WSpec.supp, X.kind_padEmb] at h
  refine ⟨⟨E, ChCircuit.CohLocalRealization.ofShadow s₀ hid hloc⟩, ?_⟩
  have h₀ : ∀ m ≤ X.n + 2, s₀.state m = s.state m := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      rw [s₀.state_succ, s.state_succ, ih (by omega)]
      congr 1
      have h1 : m < X.n + 2 := by omega
      have h2 : m < X.padded.n + 2 := h1.trans_le (by
        change _ ≤ X.n + Fintype.card X.W + 2
        omega)
      rw [StripCircuit.Realization.locN, StripCircuit.Realization.locN, dite_eq_left h1,
        dite_eq_left h2]
      rfl
  -- the waits at the end do not change the distribution of the values of the wires
  have h₁ : ∀ m, X.n + 2 + m ≤ X.padded.n + 2 → ∀ x, ∑ e, s.state (X.n + 2 + m) (x, e) (x, e) =
      ∑ e, s.state (X.n + 2) (x, e) (x, e) := by
    intro m
    induction m with
    | zero => exact fun _ _ => rfl
    | succ m ih =>
      intro hm x
      rw [← ih (by omega) x, ← Nat.add_assoc, s.state_succ]
      refine KFam.sum_diag_app (s.isTP_locN _) (fun k y y' e e' hy => ?_) _ x
      have hlt : X.n + 2 + m < X.padded.n + 2 := by omega
      have hnot : ¬(X.n + 2 + m) < X.n + 2 := by omega
      revert k
      rw [StripCircuit.Realization.locN, dite_eq_left hlt]
      intro k
      obtain ⟨A, hA⟩ := ChCircuit.CohLocalRealization.loc_ideal r ⟨_, hlt⟩
        (hΦ _ (mem_filter.2 ⟨mem_univ _, hnot⟩)) k
      obtain ⟨w, hw⟩ := X.padKind_of_ge (l := ⟨_, hlt⟩) hnot
      have hA' : (s.loc ⟨_, hlt⟩).op k = ∑ a, (X.padded.Ws.kind ⟨_, hlt⟩).fam.op a ⊗ₖ A a := hA
      rw [hA', Matrix.sum_apply]
      refine sum_eq_zero fun a _ => ?_
      have hd : ∃ d : (X.W → F2) → ℂ, (X.padded.Ws.kind ⟨_, hlt⟩).fam.op a = diagonal d := by
        have key : ∀ (k : WLoc X.W), k = wait X.Ws.bit w → ∀ a : k.fam.idx,
            ∃ d : (X.W → F2) → ℂ, k.fam.op a = diagonal d := by
          rintro _ rfl a
          obtain ⟨d, hd, -⟩ := (isWait_wait X.Ws.bit w).exists_diagonal a
          exact ⟨d, hd⟩
        exact key _ hw a
      obtain ⟨d, hd⟩ := hd
      exact mul_eq_zero_of_left ((congrFun (congrFun hd y) y').trans (diagonal_apply_ne d hy)) _
  have e₀ : X.Ws.noisy.out ⟨E, ChCircuit.CohLocalRealization.ofShadow s₀ hid hloc⟩ =
      X.Ws.circuit.shadow.readout (s₀.state (X.n + 2)) :=
    (ChCircuit.CohLocalRealization.toCohRealization
      (ChCircuit.CohLocalRealization.ofShadow s₀ hid hloc)).out_eq_readout
  have e₁ : X.padded.Ws.noisy.out ⟨E, r⟩ =
      X.padded.Ws.circuit.shadow.readout (s.state (X.padded.n + 2)) :=
    (ChCircuit.CohLocalRealization.toCohRealization r).out_eq_readout
  rw [e₀, e₁, h₀ _ le_rfl]
  funext o
  refine sum_congr rfl fun x _ => ?_
  have h2 := h₁ (Fintype.card X.W) (by change _ ≤ X.n + Fintype.card X.W + 2; omega) x
  have h3 : X.n + 2 + Fintype.card X.W = X.padded.n + 2 := by
    change _ = X.n + Fintype.card X.W + 2
    omega
  rw [h3] at h2
  exact (Complex.re_sum _ _).symm.trans ((congrArg Complex.re h2.symm).trans (Complex.re_sum _ _))

/-- **The waits at the end do not change the ideal outcome distribution.** -/
theorem LvlT.ideal_padded : X.padded.Ws.circuit.ideal = X.Ws.circuit.ideal := by
  obtain ⟨r⟩ := X.padded.Ws.nonempty_real
  obtain ⟨r₀, h⟩ := X.exists_real_padded r fun _ _ => notMem_empty _
  exact (X.padded.Ws.noisy.out_empty r).symm.trans
    (h.symm.trans (X.Ws.noisy.out_eq_ideal r₀ preimage_empty))

/-- **The cost of the fault paths that change the outcome distribution**, with the waits at the
end. -/
theorem LvlT.cohClose_padded {τ : Out → ℝ} {ρ : Fin (X.padded.n + 2) → ℝ} (hρ : ∀ l, 0 ≤ ρ l)
    {κ : ℝ} (h : CohClose X.Ws.noisy τ (fun j => ρ (X.padEmb j)) κ) :
    CohClose X.padded.Ws.noisy τ ρ ((∏ l ∈ X.pads, (1 + ρ l)) * (1 + κ) - 1) := by
  classical
  obtain ⟨G, hG, hτ, hc⟩ := h
  have hG1 := hc.comap X.padEmb
  have hdis : ((univ : Finset Bool) : Set Bool).PairwiseDisjoint
      fun b => if b then X.pads else univ.map X.padEmb := by
    have h0 : Disjoint X.pads (univ.map X.padEmb) := by
      refine disjoint_left.2 fun l hl hl' => ?_
      obtain ⟨j, -, rfl⟩ := mem_map.1 hl'
      exact (mem_filter.1 hl).2 j.isLt
    intro b _ b' _ hb
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact h0.symm
    · exact h0
    · exact absurd rfl hb
  have h1 := hasRepW_one_sub_prod (ρ := ρ) (univ : Finset Bool)
    (Cs := fun b => if b then X.pads else univ.map X.padEmb)
    (Gs := fun b Φ => if b then (if ∃ l ∈ X.pads, l ∈ Φ then 1 else 0)
      else G (Φ.preimage X.padEmb X.padEmb.injective.injOn))
    (κs := fun b => if b then ∏ l ∈ X.pads, (1 + ρ l) - 1 else κ)
    (fun b _ => by
      cases b
      · exact hG1
      · simp only [↓reduceIte]
        convert hasRepW_exists hρ X.pads) hdis hρ
  refine ⟨_, fun Φ => ?_, fun {Φ} r hΦ => ?_, h1.mono (subset_univ _) (le_of_eq ?_)⟩
  · rw [Fintype.prod_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rcases hG (Φ.preimage X.padEmb X.padEmb.injective.injOn) with h2 | h2 <;> rw [h2] <;>
      split_ifs <;> simp
  · rw [Fintype.prod_bool] at hΦ
    simp only [ite_true, Bool.false_eq_true, ite_false] at hΦ
    split_ifs at hΦ with h2
    · simp at hΦ
    · obtain ⟨r₀, h3⟩ := X.exists_real_padded r fun l hl hl' => h2 ⟨l, hl, hl'⟩
      rw [← h3]
      refine hτ r₀ ?_
      linarith
  · rw [Fintype.prod_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

end MFGad

end HilbertMB

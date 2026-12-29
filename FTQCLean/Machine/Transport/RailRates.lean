/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.RailScale
import FTQCLean.Machine.Transport.RailDevice
import FTQCLean.Machine.Transport.RailCollective

/-!
# A residual error profile for the paired array

Long transfers can have order-one collective phase at every slot.
Residual errors on the unprotected local work and on pulses have a
separate, size-independent allowance for bounded degrees and widths.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome

namespace AtomArray.Transport.Rail

noncomputable section

open Cat (GateLayer Source)
open Cat.Contacts (Register Tips Closed)
open Cat.Cells (gates)
open Cat.Perturbations (Raw)

variable {J K Q V : Type} {s nx nz u : ℕ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)}
  {τ : Perm (Fin s)} {cx : Ports D.Aᵀ (Fin nx)} {cz : Ports D.Bᵀ (Fin nz)}
  {params : Params} {F : ℕ → ℕ} {Z : Finset Point}

set_option synthInstance.maxSize 2048

local notation "U" => Tips J K V
local notation "A" => Register J K Q V s
local notation "B" => Stock Q U s
local notation "R" => Array Q U s
local notation "tLast" => Fin.last (s + 2)


def stepScale (e s nx nz : ℕ) := matchingCount s nx nz * (48 * (e + 1) + 5) + 7

def tickScale (params : Params) (e h s nx nz : ℕ) :=
  let S := matchingCount s nx nz
  stepScale e s nx nz + (roundScale params e h S + extraTime params S) + 2 * S + (s + 6)

theorem scale_steps (s nx nz : ℕ) {d t e q : ℕ}
    (ht : t = e * q) (hd : d ≤ t + 1) (hd' : 2 ≤ d) :
    stepLimit t d s nx nz ≤ stepScale e s nx nz * 2 ^ q := by
  refine (step_saving s nx nz hd hd').trans ?_
  have hq : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  have h₁ : t + 1 ≤ (e + 1) * 2 ^ q := by
    rw [Nat.succ_mul, ht]
    have := Nat.mul_le_mul_left e (show q ≤ 2 ^ q by omega)
    omega
  have h₂ : 48 * (t + 1) + 5 ≤ (48 * (e + 1) + 5) * 2 ^ q := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  rw [stepScale, Nat.add_mul, Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₂) (by omega)

abbrev Signal (J K Q V : Type) (s : ℕ) :=
  Field (Register J K Q V s) (Stock Q (Tips J K V) s)

namespace Compiled

variable {r : Array Q (Tips J K V) s → Array Q (Tips J K V) s → Prop}
  {p : Array Q (Tips J K V) s → Point} (L : Compiled D τ cx cz params u F Z r p)

variable (f : Fin (s + 3) → ℕ → Signal J K Q V s) (g : ℕ → Signal J K Q V s)


section Coherent

open Collective (Response)

variable {E : Type} [Fintype E] [DecidableEq E]
  (outward : ∀ t : Fin (s + 3), ℕ → Response
    (allocate t : Register J K Q V s ↪ Stock Q (Tips J K V) s) E)
  (inward : Raw J K V s → ℕ → Response
    (allocate (Fin.last (s + 2)) : Register J K Q V s ↪ Stock Q (Tips J K V) s) E)

/-- Joint, possibly noncommuting bath unitaries conditioned on
the full vector of active pair charges and dormant bits. These
replace the nominal phase histories at every protected slot. -/
def collective : Drives (L.program f g) E where
  pre t := Collective.drive _ (f t) _ (L.valid t) (outward t)
  post y := Collective.drive _ g _ (Code.valid_inbound _ _ _ _) (inward y)
  certified y M N h₁ h₂ := by
    choose f' hf using fun t => Collective.written _ _ _ _ _ (h₁ t)
    obtain ⟨g', hg⟩ := Collective.written _ _ _ _ _ h₂
    exact ⟨L.program f' g', funext hf, hg⟩

/-- Keep every residual interaction, replacing the control on
long flights only. The return response may depend on the detector. -/
def expose {v₀ : V} (P : Device (L.program f g) v₀ E) : Device (L.program f g) v₀ E :=
  { P with drive := L.collective f g outward inward }

theorem exposure_budget {v₀ : V} (P : Device (L.program f g) v₀ E) (η : ℝ) :
    (L.expose f g outward inward P).Budget η ↔ P.Budget η := Iff.rfl

end Coherent

def cycle : (L.program f g).Tick → Cycle A B
  | .inl ⟨t,i⟩ =>
    (L.stage t).get (Fin.cast (Code.run_length (allocate t : A ↪ B) (f t) (L.stage t)) i)
  | .inr i => L.back.get (Fin.cast (Code.run_length (allocate tLast : A ↪ B) g L.back) i)

private theorem cost_of_run (w : Cycle A B → ℕ) (x : Code A B)
    (e : A ↪ B) (f : ℕ → Signal J K Q V s) :
    (∑ i, w (x.get (Fin.cast (Code.run_length e f x) i))) = (x.map w).sum := by
  calc
    _ = ∑ i, w (x.get i) :=
      (finCongr (Code.run_length e f x)).sum_comp (fun i => w (x.get i))
    _ = (List.ofFn (w ∘ x.get)).sum := List.sum_ofFn.symm
    _ = _ := by rw [← List.map_ofFn, List.ofFn_get]

theorem charge (w : Cycle A B → ℕ) :
    (∑ i, w (L.cycle f g i)) = L.account (fun x => (x.map w).sum) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, account]
  exact congrArg₂ Nat.add
    (sum_congr rfl fun _ _ => cost_of_run _ _ _ _) (cost_of_run _ _ _ _)

def profile (γ δ ε : ℝ) (d : (L.program f g).Tick) :=
  γ + (L.cycle f g d).localCost * δ + (L.cycle f g d).pulseCost * ε

theorem total_profile (γ δ ε : ℝ) :
    (∑ i, L.profile f g γ δ ε i) =
      (L.ticks : ℝ) * γ + L.localTicks * δ + L.pulses * ε := by
  simp only [profile, sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
    L.charge, sum_const, card_univ, Program.card_tick, L.ticks_eq, nsmul_eq_mul]
  rfl

variable {E : Type} [Fintype E] [DecidableEq E] {v₀ : V} {γ δ ε η : ℝ}
  {f g} (P : Device (L.program f g) v₀ E)

theorem budget (ha : ∀ i l, P.rates (i, l) ≤ L.profile f g γ δ ε i)
    (h : (L.ticks : ℝ) * γ + L.localTicks * δ + L.pulses * ε ≤ η) :
    P.Budget η := by
  rw [← L.total_profile f g] at h
  exact fun l => (P.budget_of_profile _ ha l).trans h

/-- This bound counts all residual slots, including one before the
first nontrivial control and ones following the detector. -/
theorem scale_ticks {d e h q : ℕ} (he : 0 < e) (hd : d ≤ e * q + 1) (hd' : 2 ≤ d)
    (hs : L.SizedFor (Transport.ticks e h) (e * q) d) :
    L.ticks ≤ tickScale params e h s nx nz * 2 ^ q := by
  let S := matchingCount s nx nz
  obtain ⟨ha,hb,hc,_⟩ := L.totals hs
  have hs' := ha.trans (scale_steps s nx nz rfl hd hd')
  have ht : L.time ≤ (roundScale params e h S + extraTime params S) * 2 ^ q := by
    rw [Nat.add_mul]
    refine (hb.trans (time_le s nx nz params _ hd (by omega))).trans ?_
    exact Nat.add_le_add (roundTime_le he params h S q)
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hx : 2 * S ≤ 2 * S * 2 ^ q := Nat.le_mul_of_pos_right _ (by positivity)
  have hy : s + 6 ≤ (s + 6) * 2 ^ q := Nat.le_mul_of_pos_right _ (by positivity)
  unfold tickScale
  dsimp only
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  exact hc.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hs' ht) hx) hy)

theorem fixed_local_budget {d e h q : ℕ} (he : 0 < e) (hd : d ≤ e * q + 1) (hd' : 2 ≤ d)
    (hs : L.SizedFor (Transport.ticks e h) (e * q) d) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (ha : ∀ i l, P.rates (i, l) ≤ L.profile f g (γ / 2 ^ q) δ ε i)
    (hw : (tickScale params e h s nx nz : ℝ) * γ +
      localLimit params (Transport.ticks e h) d s nx nz * δ + unitaryCount s nx nz * ε ≤ η) :
    P.Budget η := by
  obtain ⟨_,_,_,hl,hp⟩ := L.totals hs
  refine L.budget P ha (le_trans ?_ hw)
  rw [hp]
  refine add_le_add_left ?_ _
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hδ)
  have ht : (L.ticks : ℝ) ≤ (tickScale params e h s nx nz : ℝ) * 2 ^ q := by
    exact_mod_cast L.scale_ticks he hd hd' hs
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ q)]
  exact (mul_le_mul_of_nonneg_right ht hγ).trans_eq (by ring)

end Compiled

end

end AtomArray.Transport.Rail

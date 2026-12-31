/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Synthesis
import FTQCLean.FT.AharonovBenOr.Network.Basis.Threshold

/-!
# Compilation of a circuit gate by gate

Substitution of synthesized scripts for the gates of a source circuit, the accuracy of the resulting
simulation, and polylogarithmic bounds on its time, space and size.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

/-!
## Bringing a finite script to a common time

Wait on its inputs or on its outputs. This choice also handles
rectangular channels such as adding or discarding a register.
-/

namespace Script

structure Charge (u : Script G A B) (w t : ℕ) : Prop where
  timed : u.Timed
  space : u.space ≤ w
  time : u.ticks ≤ t
  size : u.events.length ≤ t

def Pulse (G : Alphabet Q) (A : Ports) (w : ℕ) : Prop :=
  ∃ h : Script G A A, h.Charge w w ∧ h.ticks = 1 ∧ h.ideal.map = LinearMap.id

theorem Charge.mono {u : Script G A B} (h : u.Charge w t) (hw : w ≤ d) (ht : t ≤ s) :
    u.Charge d s := ⟨h.timed, h.space.trans hw, h.time.trans ht, h.size.trans ht⟩

theorem Pulse.mono (h : Pulse G A w) (hw : w ≤ d) : Pulse G A d := by
  obtain ⟨u, hu, ha⟩ := h
  exact ⟨u, hu.mono hw hw, ha⟩

theorem ideal_then (u : Script G A B) (v : Script G B C) :
    (u.thenDo v).ideal.map = v.ideal.map.comp u.ideal.map :=
  LinearMap.ext (KrausFamily.map_comp v.ideal u.ideal)

variable {u : Script G A B}

theorem Charge.thenDo {v : Script G B C} (hu : u.Charge w t) (hv : v.Charge w s) :
    Charge (u.thenDo v) w (t + s) := by
  refine ⟨⟨hu.timed, hv.timed⟩, max_le hu.space hv.space,
    Nat.add_le_add hu.time hv.time, ?_⟩
  rw [Net.events, List.length_append]
  exact Nat.add_le_add hu.size hv.size

theorem Charge.wait (hu : u.Charge w t) (h : Pulse G A w ∨ Pulse G B w) (n : ℕ) :
    ∃ v : Script G A B, v.Charge w (t + n * w) ∧
      v.ticks = u.ticks + n ∧ v.ideal.map = u.ideal.map := by
  induction n with
  | zero => exact ⟨u, by simpa using hu, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨v, hv, ht, he⟩ := ih
    rw [Nat.succ_mul, ← Nat.add_assoc]
    rcases h with ⟨a, ha, h₁, h₂⟩ | ⟨a, ha, h₁, h₂⟩
    · rw [add_comm _ w]
      refine ⟨a.thenDo v, ha.thenDo hv, ?_, ?_⟩
      · rw [Net.ticks, ht, h₁]
        omega
      rw [ideal_then, h₂, LinearMap.comp_id, he]
    refine ⟨v.thenDo a, hv.thenDo ha, ?_, ?_⟩
    · rw [Net.ticks, ht, h₁]
      omega
    rw [ideal_then, h₂, LinearMap.id_comp, he]

def slots (w t : ℕ) : ℕ := t + t * w

theorem Charge.pad (hu : u.Charge w t) (h : Pulse G A w ∨ Pulse G B w) :
    ∃ v : Script G A B, v.Charge w (slots w t) ∧ v.ticks = t ∧ v.ideal.map = u.ideal.map := by
  obtain ⟨v, hv, ht, he⟩ := hu.wait h (t - u.ticks)
  exact ⟨v, hv.mono le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right w
    (Nat.sub_le _ _)) _), ht.trans (Nat.add_sub_of_le hu.time), he⟩

end Script

/-!
## Cost bounds uniform over bounded fan-in

Layouts with equivalent input and output wire sets can use the
same implementation and clock after relabelling the ports.
-/

def arity (A B : Ports) := max (Fintype.card A) (Fintype.card B)

def Alphabet.Bounded (G : Alphabet Q) (b : ℕ) :=
  ∀ g : G.Symbol, 0 < arity (G.input g) (G.output g) ∧ arity (G.input g) (G.output g) ≤ b

/-- A circuit of gates of arity at most `k` occupies at most `k` wires for each gate. -/
theorem Net.space_le_mul_length {k : ℕ} {J : Type} (hg : G.Bounded k) (u : Net G J A B) :
    u.space ≤ k * u.events.length := by
  induction u with
  | gate _ g => rw [Net.space, Net.events, List.length_singleton, mul_one]; exact (hg g).2
  | thenDo _ _ h l =>
    rw [Net.space, Net.events, List.length_append, Nat.mul_add]
    exact max_le (h.trans (Nat.le_add_right _ _)) (l.trans (Nat.le_add_left _ _))
  | both _ _ h l =>
    rw [Net.space, Net.events, List.length_append, Nat.mul_add]
    exact Nat.add_le_add h l
  | wires _ _ _ h => exact h

namespace Script

open Program

def Offers (G : Alphabet Q) (T : Device Q A B) (w d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ v : Script G A B, v.Charge w (budget w d ε) ∧
    Diamond (v.ideal.map - T.map) ε

structure Menu (G : Alphabet Q) (A B : Ports) (w d : ℕ) : Prop where
  work : 0 < w
  gates : ∀ T : Device Q A B, T.IsTP → Offers G T w d
  rest : 0 < arity A B → Pulse G A w ∨ Pulse G B w

theorem Offers.mono {T : Device Q A B} (h : Offers G T w d) (hw : w ≤ s)
    (hd : d ≤ t) : Offers G T s t := by
  intro ε hp hb
  obtain ⟨v, hv, he⟩ := h ε hp hb
  exact ⟨v, hv.mono hw (budget_mono hw hd hp le_rfl), he⟩

theorem Menu.mono (h : Menu G A B w d) (hw : w ≤ s) (hd : d ≤ t) :
    Menu G A B s t :=
  ⟨h.work.trans_le hw, fun T ht => (h.gates T ht).mono hw hd,
    fun hp => (h.rest hp).imp (fun u => u.mono hw) (fun u => u.mono hw)⟩

theorem Charge.wires {v : Script G A B} (h : v.Charge w t) (i : C ≃ A) (o : D ≃ B) :
    Charge (v.wires i o) w t := ⟨h.timed, h.space, h.time, h.size⟩

theorem Pulse.wires (h : Pulse G A w) (i : C ≃ A) : Pulse G C w := by
  obtain ⟨v, hv, ht, he⟩ := h
  refine ⟨v.wires i i, hv.wires i i, ht, ?_⟩
  change (v.ideal.reindex (move Q i) (move Q i)).map = _
  rw [← forward_route, he]
  apply LinearMap.ext
  intro M
  ext x y
  change M ((move Q i).symm ((move Q i) x)) ((move Q i).symm ((move Q i) y)) = M x y
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem Offers.wires {T : Device Q A B} (h : Offers G T w d) (i : C ≃ A) (o : D ≃ B) :
    Offers G (T.reindex (move Q i) (move Q o)) w d := by
  intro ε hp hb
  obtain ⟨v, hv, he⟩ := h ε hp hb
  exact ⟨v.wires i o, hv.wires i o, he.ports _ _ hp.le⟩

theorem Menu.wires (h : Menu G A B w d) (i : C ≃ A) (o : D ≃ B) : Menu G C D w d := by
  refine ⟨h.work, fun T ht => ?_, ?_⟩
  · have hh := (h.gates _ (ht.reindex (move Q i).symm (move Q o).symm)).wires i o
    have he : ((T.reindex (move Q i).symm (move Q o).symm).reindex
        (move Q i) (move Q o)) = T := by
      obtain ⟨I, p⟩ := T
      simp only [KrausFamily.reindex, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
        Matrix.submatrix_id_id]
      rfl
    rwa [he] at hh
  rw [arity, Fintype.card_congr i, Fintype.card_congr o]
  exact fun hp => (h.rest hp).imp (fun a => a.wires i) (fun a => a.wires o)

end Script

namespace Script

open Program

/-!
## One cost polynomial for an infinite family of gates

The finite maximum is over pairs of arities. The gates themselves
can be parametrized by an infinite set.
-/

def Complete (G : Alphabet Q) := ∀ A B : Ports, ∃ w d : ℕ, Menu G A B w d

theorem uniform_nat {I : Type} [Finite I] {p : I → ℕ → ℕ → Prop}
    (h : ∀ i, ∃ w d, p i w d)
    (hm : ∀ i w d w' d', p i w d → w ≤ w' → d ≤ d' → p i w' d') :
    ∃ w d, ∀ i, p i w d := by
  let := Fintype.ofFinite I
  choose w d hh using h
  refine ⟨∑ i, w i, ∑ i, d i, fun i => hm i _ _ _ _ (hh i) ?_ ?_⟩
  · exact Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

def ports (n : ℕ) : Ports := .of (Fin n)

theorem Complete.uniform (h : Complete G) (b : ℕ) :
    ∃ w d : ℕ, 0 < w ∧ ∀ {A B : Ports}, arity A B ≤ b → Menu G A B w d := by
  let p := fun i : Fin (b + 1) × Fin (b + 1) => Menu G (ports i.1) (ports i.2)
  obtain ⟨w, d, hwd⟩ := uniform_nat (p := p)
    (fun i => h _ _) (fun _ _ _ _ _ h => h.mono)
  refine ⟨w, d, (hwd (0, 0)).work, fun {A B} hab => ?_⟩
  let a : Fin (b + 1) := ⟨Fintype.card A, Nat.lt_succ_of_le (max_le_iff.mp hab).1⟩
  let c : Fin (b + 1) := ⟨Fintype.card B, Nat.lt_succ_of_le (max_le_iff.mp hab).2⟩
  exact (hwd (a, c)).wires (Fintype.equivFin A) (Fintype.equivFin B)

theorem place_ideal (u : Script G A B) (h : u.events.length ≤ s) :
    (u.place h).ideal = u.ideal := by
  calc
    _ = (u.place h).forget.ideal := (Net.ideal_index _ _).symm
    _ = _ := congrArg Net.ideal (u.place_forget h)

theorem Menu.clocked (h : Menu G A B w d) (ha : 0 < arity A B)
    (T : Device Q A B) (ht : T.IsTP) (hp : 0 < ε) (hb : ε ≤ 1) :
    let t := budget w d ε
    ∃ v : Net G (Fin (slots w t)) A B, v.events.Nodup ∧ v.Timed ∧
      v.ticks = t ∧ v.space ≤ w ∧ Diamond (v.ideal.map - T.map) ε := by
  intro t
  obtain ⟨v, hv, he⟩ := h.gates T ht ε hp hb
  obtain ⟨u, hu, hu', hm⟩ := hv.pad (h.rest ha)
  refine ⟨u.place hu.size, u.place_once _, (u.place_timed _).mpr hu.timed,
    (u.place_ticks _).trans hu', (u.place_space _).trans_le hu.space, ?_⟩
  rw [place_ideal, hm]
  exact he

/-!
## From clocks for local channels to a synchronized gate library

There is one common clock for the whole gate set. Prices are
uniform over all channels with the allowed arities.
-/

def bus (Q A : Ports) : Layout Q (Wire A Q) := ⟨A, Equiv.refl _⟩

theorem on_bus {T : Device Q A B}
    (h : Achieves G (bus Q A) (bus Q B) w d T.map) : Offers G T w d := by
  intro ε hp hb
  obtain ⟨v, hu, he⟩ := h ε hp hb
  exact ⟨v.net, ⟨v.timed, hu.space, hu.time, hu.size⟩, he⟩

theorem pulse_of_line [Nonempty Q] (P : Program G (bus Q A) (bus Q A))
    (ht : P.time = 1) (hp : P.Line 1) : Pulse G A P.charge := by
  have h := P.own_charge
  refine ⟨P.net, ⟨P.timed, h.space, h.time, h.size⟩, ht, ?_⟩
  let : Nonempty (Wire A Q) := ⟨fun _ => Classical.arbitrary Q⟩
  change P.channel.map = _
  rw [hp.channel (by simp)]
  apply LinearMap.ext
  intro M
  simp [KrausFamily.map_single]

theorem complete_of_programs
    (hp : ∀ A : Ports, Nonempty A → ∃ w, Pulse G A w)
    (hc : ∀ A B : Ports, ∃ w d : ℕ, 0 < w ∧ ∀ T : Device Q A B,
      T.IsTP → Achieves G (bus Q A) (bus Q B) w d T.map) :
    Complete G := by
  intro A B
  obtain ⟨w, d, hw, ht⟩ := hc A B
  by_cases ha : 0 < arity A B
  · have hx : ∃ z, Pulse G A z ∨ Pulse G B z := by
      rcases lt_max_iff.mp ha with h | h
      · obtain ⟨z, hz⟩ := hp A (Fintype.card_pos_iff.mp h)
        exact ⟨z, .inl hz⟩
      obtain ⟨z, hz⟩ := hp B (Fintype.card_pos_iff.mp h)
      exact ⟨z, .inr hz⟩
    obtain ⟨z, hz⟩ := hx
    exact ⟨w + z, d, by omega, fun T h => (on_bus (ht T h)).mono (by omega) le_rfl,
      fun _ => hz.imp (fun u => u.mono (by omega)) (fun u => u.mono (by omega))⟩
  exact ⟨w, d, hw, fun T h => on_bus (ht T h), fun h => (ha h).elim⟩

def Library (K G : Alphabet Q) (w d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → let t := budget w d ε
    ∃ L : Implementation K G (slots w t), L.Fits t w ∧ L.Approximates ε

theorem Complete.libraries (hg : Complete G) (b : ℕ) :
    ∃ w d, 0 < w ∧ ∀ K : Alphabet Q, K.Bounded b → Library K G w d := by
  obtain ⟨w, d, hw, h⟩ := hg.uniform b
  refine ⟨w, d, hw, fun K hk ε hp hb => ?_⟩
  choose v hn ht he hs ha using fun g =>
    (h (hk g).2).clocked (hk g).1 (K.gate g) (K.complete g) hp hb
  refine ⟨⟨v⟩, ⟨hn, ht, he, fun g => ?_⟩, ha⟩
  exact (hs g).trans (Nat.le_mul_of_pos_left _ (hk g).1)

theorem Complete.library (hg : Complete G) (hk : K.Bounded b) :
    ∃ w d, 0 < w ∧ Library K G w d := by
  obtain ⟨w, d, hw, h⟩ := hg.libraries b
  exact ⟨w, d, hw, h K hk⟩

end Script

/-!
## Source substitution for all repeated classical input labels

A single application of the norm bound commutes with all basis
preparations. The source size determines the local tolerance.
-/

section

open SupportedChannel

namespace Entrance

def tolerance (v : ℕ) (ε : ℝ) := min (sourceTolerance v ε) 1

theorem tolerance_pos (v : ℕ) (h : 0 < ε) : 0 < tolerance v ε :=
  lt_min (sourceTolerance_pos _ h) zero_lt_one

theorem tolerance_one (v : ℕ) (ε : ℝ) : tolerance v ε ≤ 1 := min_le_right _ _

theorem tolerance_error (v : ℕ) (h : 0 < ε) : (v : ℝ) * tolerance v ε ≤ ε :=
  (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)).trans
    (total_tolerance _ h)

theorem source_error {I : Type} (u : Net K J A B) (v : Net G I A B)
    (h : Diamond (v.ideal.map - u.ideal.map) ε) (hp : 0 ≤ ε)
    (x : Wire A Q) [Fintype O] [DecidableEq O] (g : Wire B Q → O) :
    statDist (expected v x g) (expected u x g) ≤ ε / 2 := by
  have he : Diamond ((v.ideal.comp (prepare x)).map -
      (u.ideal.comp (prepare x)).map) ε := by
    have ha : (v.ideal.comp (prepare x)).map = v.ideal.map.comp (prepare x).map :=
      LinearMap.ext (KrausFamily.map_comp _ _)
    have hb : (u.ideal.comp (prepare x)).map = u.ideal.map.comp (prepare x).map :=
      LinearMap.ext (KrausFamily.map_comp _ _)
    rw [ha, hb, ← LinearMap.sub_comp]
    simpa only [mul_one] using h.comp (Diamond.tp (prepare_tp x)) hp
  have ht := measured_error he g
  rw [KrausFamily.map_comp, KrausFamily.map_comp, one_div, inv_mul_eq_div] at ht
  exact ht

open Program Script

def period (w d v : ℕ) (ε : ℝ) := budget w d (tolerance v ε)

def factor (w d v : ℕ) (ε : ℝ) := slots w (period w d v ε)

structure Translation (u : Net K J A B) {I : Type} [Fintype I]
    (v : Net G I A B) (w d : ℕ) (ε : ℝ) : Prop where
  numbered : v.Numbered
  timed : v.Timed
  time : v.ticks = u.ticks * period w d u.events.length ε
  size : v.events.length ≤ u.events.length * factor w d u.events.length ε
  space : v.space ≤ u.space * w
  close : Diamond (v.ideal.map - u.ideal.map) ε

theorem translate (hl : Library K G w d) (u : Net K J A B)
    (ht : u.Timed) (hp : 0 < ε) :
    ∃ (I : Ports) (v : Net G I A B), Translation u v w d ε := by
  have h₀ := tolerance_pos u.events.length hp
  obtain ⟨L, hf, ha⟩ := hl _ h₀ (tolerance_one _ _)
  let y := canonical u
  have hn := canonical_numbered u
  obtain ⟨hv, ht', he, hs, hc⟩ := hf.compile y hn.once ((canonical_timed u).mpr ht)
  refine ⟨Ports.of (L.expand y).Live, L.compile y, hv, ht', ?_, ?_, ?_, ?_⟩
  · rwa [show y = canonical u from rfl, canonical_ticks] at he
  · rwa [show y = canonical u from rfl, canonical_length] at hc
  · rwa [show y = canonical u from rfl, canonical_space] at hs
  have he' := hf.translate ha h₀.le y
  rw [show y = canonical u from rfl, canonical_ideal, canonical_length] at he'
  rw [← Net.packed_ideal (L.expand (canonical u))] at he'
  exact he'.mono (tolerance_error _ hp)

end Entrance

end

section

open PhysicalClock Program

namespace Entrance

/-!
## A common resource factor for all source substitutions

The depth calculation uses the volume after substitution. The
source itself remains the argument of the final logarithm.
-/

section

def digits (v : ℕ) (ε : ℝ) : ℕ := bits (tolerance v ε)

def price (w : ℕ) : ℕ := 7 * (w + w * w) + 1

def scale (w d v : ℕ) (ε : ℝ) := price w * digits v ε ^ d

variable {v : ℕ}

theorem digits_pos (v : ℕ) (ε : ℝ) : 0 < digits v ε := bits_pos _

theorem digits_one (v : ℕ) (ε : ℝ) : 1 ≤ (digits v ε : ℝ) := by
  exact_mod_cast digits_pos v ε

theorem digits_log (hp : 0 < ε) :
    Real.log (((v : ℝ) + 1) / ε) ≤ (digits v ε : ℝ) := by
  have h : (v : ℝ) + 1 > 0 := by positivity
  have hu : ((v : ℝ) + 1) / ε ≤ 2 / tolerance v ε := by
    rw [div_le_div_iff₀ hp (tolerance_pos _ hp)]
    calc
      _ ≤ ((v : ℝ) + 1) * (ε / (v + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) h.le
      _ = ε := mul_div_cancel₀ _ h.ne'
      _ ≤ _ := by linarith
  exact (Real.log_le_log (by positivity) hu).trans
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))

theorem price_pos (w : ℕ) : 0 < price w := Nat.succ_pos _

theorem price_scale (w d v : ℕ) (ε : ℝ) : price w ≤ scale w d v ε :=
  Nat.le_mul_of_pos_right _ (pow_pos (digits_pos _ _) _)

theorem width_scale (w d v : ℕ) (ε : ℝ) : w ≤ scale w d v ε :=
  le_trans (show w ≤ price w by unfold price; omega) (price_scale _ _ _ _)

theorem period_scale (w d v : ℕ) (ε : ℝ) :
    period w d v ε ≤ scale w d v ε :=
  Nat.mul_le_mul_right (digits v ε ^ d) (show w ≤ price w by unfold price; omega)

theorem factor_scale (w d v : ℕ) (ε : ℝ) :
    7 * factor w d v ε ≤ scale w d v ε := by
  change 7 * (w * digits v ε ^ d + w * digits v ε ^ d * w) ≤ _
  unfold scale price
  apply le_of_eq_of_le (b := 7 * (w + w * w) * digits v ε ^ d) (by ring)
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem scale_bound {n : ℕ} (h : n ≤ v * factor w d v ε) :
    7 * n ≤ v * scale w d v ε := by
  calc
    _ ≤ 7 * (v * factor w d v ε) := Nat.mul_le_mul_left 7 h
    _ = v * (7 * factor w d v ε) := by ring
    _ ≤ _ := Nat.mul_le_mul_left v (factor_scale _ _ _ _)

end

/-!
## Logarithmic accuracy after source compilation

The inner logarithm is paid for using the original circuit size and error.
The factor of four reserves both signed and stochastic error budgets.
-/

section

variable {v : ℕ}

theorem digits_upper (v : ℕ) (hp : 0 < ε) (he : ε ≤ 1) :
    (digits v ε : ℝ) ≤ Real.log (2 * ((v : ℝ) + 1) / ε) + 2 := by
  have hs : 0 < (v : ℝ) + 1 := by positivity
  have ht : ε / ((v : ℝ) + 1) ≤ 1 := (div_le_one hs).mpr
    (he.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  unfold digits bits tolerance sourceTolerance
  rw [min_eq_left ht, div_div_eq_mul_div, Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (Real.log_nonneg (show 1 ≤ 2 * ((v : ℝ) + 1) / ε from
    (one_le_div hp).mpr (by linarith [Nat.cast_nonneg (α := ℝ) v])))]

theorem ratio_bound (hm : m ≤ v * scale w d v ε) (hp : 0 < ε) :
    ((m : ℝ) + 1) / (ε / 2 / 2) ≤
      (4 * price w : ℝ) * (((v : ℝ) + 1) / ε) * (digits v ε : ℝ) ^ d := by
  have h := price_scale w d v ε
  have h₀ : 1 ≤ scale w d v ε := (price_pos w).trans_le h
  have hx : m + 1 ≤ (v + 1) * scale w d v ε := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hm h₀
  have hx' : (m : ℝ) + 1 ≤ ((v : ℝ) + 1) * (price w * (digits v ε : ℝ) ^ d) := by
    unfold scale at hx
    exact_mod_cast hx
  apply le_trans (div_le_div_of_nonneg_right hx' (by positivity : 0 ≤ ε / 2 / 2))
  exact le_of_eq (by ring)

def coefficient (w d : ℕ) : ℝ :=
  1 + (4 * price w + 1 + d) / Real.log 2

theorem coefficient_one (w d : ℕ) : 1 ≤ coefficient w d := by
  unfold coefficient
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact le_add_of_nonneg_right (by positivity)

theorem log_bound (hm : m ≤ v * scale w d v ε) (hp : 0 < ε) :
    logTarget m (ε / 2 / 2) ≤ coefficient w d * digits v ε := by
  have hd := digits_one v ε
  have hd' : 0 < (digits v ε : ℝ) := by linarith
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : 0 < (price w : ℝ) := by exact_mod_cast price_pos w
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le (coefficient_one _ _) hd
  rw [show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv],
    div_neg_eq_neg_div, ← neg_div, ← Real.log_inv, inv_div, div_le_iff₀ h₂]
  apply le_trans (Real.log_le_log (by positivity) (ratio_bound hm hp))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have ha : Real.log (4 * price w) ≤ 4 * price w * (digits v ε : ℝ) := by
    apply (Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * (price w : ℝ))).trans
    nlinarith
  have hb : (d : ℝ) * Real.log (digits v ε) ≤ d * (digits v ε : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hd']) (Nat.cast_nonneg _)
  unfold coefficient
  field_simp
  nlinarith [digits_log (v := v) hp]

end

/-!
## Polylogarithmic overhead in the original circuit parameters

The exponent is the sum of the source synthesis exponent and the
one-level resource exponent. The coefficient uses only fixed hardware
and synthesis constants.
-/

section

variable {n a v : ℕ}

def overhead (w d b v : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  n * (price w * ((b : ℝ) ^ 2 * coefficient w d ^ Real.logb 2 b)) *
    (digits v ε : ℝ) ^ ((d : ℝ) + Real.logb 2 b)

theorem overhead_bound (hm : m ≤ v * scale w d v ε)
    (ha : a ≤ n * scale w d v ε) (hp : 0 < ε) (hb : 1 ≤ b) :
    allowance 1 m (ε / 2 / 2) a b ≤ overhead w d b v ε n := by
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hl : 0 ≤ logTarget m (ε / 2 / 2) := zero_le_one.trans (logTarget_ge _ _)
  have hd : 0 < (digits v ε : ℝ) := by exact_mod_cast digits_pos v ε
  have hc : 0 ≤ coefficient w d := zero_le_one.trans (coefficient_one _ _)
  have H := Real.rpow_le_rpow hl (log_bound hm hp)
    (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hb')
  have ha' : (a : ℝ) ≤ (n : ℝ) * (price w * (digits v ε : ℝ) ^ d) := by
    unfold scale at ha
    exact_mod_cast ha
  unfold allowance overhead
  rw [Nat.cast_one, one_add_one_eq_two]
  refine (mul_le_mul ha' (mul_le_mul_of_nonneg_left H (sq_nonneg _))
    (by positivity) (by positivity)).trans ?_
  rw [Real.mul_rpow hc hd.le, Real.rpow_add hd, Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem flat_bound (w d v n : ℕ) (ε : ℝ) : n ≤ n * scale w d v ε :=
  Nat.le_mul_of_pos_right n ((price_pos w).trans_le (price_scale w d v ε))

end

/-!
## Costs of the entire numbered simulation

All endpoints, storage, physical gates and idles are included. Costs refer
to the original source net before synthesis. Widths count physical qudits.
-/

section

variable {I : Type} {p : ℕ}

structure Resources {T : Ports} {V : Alphabet T} (u : Net K J A B)
    (z : Net V I C D) (w d s m t p : ℕ) (ε : ℝ) : Prop where
  input : (Fintype.card C : ℝ) ≤ overhead w d s u.events.length ε (Fintype.card A)
  output : (Fintype.card D : ℝ) ≤ overhead w d s u.events.length ε (Fintype.card B)
  size : (z.events.length : ℝ) ≤ overhead w d m u.events.length ε u.events.length
  time : (z.ticks : ℝ) ≤ overhead w d t u.events.length ε u.ticks
  space : (z.space : ℝ) ≤ overhead w d p u.events.length ε u.space

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

def cycleTime (L R : Reader G S m) (t : ℕ) := L.body.ticks + (t + R.body.ticks)

def workspace (L R : Reader G S m) (p : ℕ) := max L.body.space (max p R.body.space)

theorem resources [Fintype I] [DecidableEq I] {u : Net K J A B} {v : Net G I A B}
    (h : Translation u v w d ε) (hp : 0 < ε) (hm : 1 ≤ m) (ht : 1 ≤ t) (hs : 1 ≤ p)
    (hc : Bounds P L R t p 1 (ε / 2 / 2) r v) :
    Resources u (physical P L R r v) w d (Fintype.card S) m
      (cycleTime L R t) (workspace L R p) ε := by
  have hv := scale_bound h.size
  have ht' : 1 ≤ cycleTime L R t := ht.trans
    ((Nat.le_add_right t R.body.ticks).trans (Nat.le_add_left _ L.body.ticks))
  have hs' : 1 ≤ workspace L R p :=
    hs.trans ((le_max_left p R.body.space).trans (le_max_right L.body.space _))
  obtain ⟨et, es, en, _⟩ := physical_resources P L R r v
  refine ⟨hc.input.trans (overhead_bound hv (flat_bound _ _ _ _ _) hp Fintype.card_pos),
    hc.output.trans (overhead_bound hv (flat_bound _ _ _ _ _) hp Fintype.card_pos), ?_, ?_, ?_⟩
  · rw [en]
    exact hc.size.trans (overhead_bound hv hv hp hm)
  · rw [et]
    exact hc.time.trans (overhead_bound hv (h.time.le.trans
      (Nat.mul_le_mul_left _ (period_scale _ _ _ _))) hp ht')
  rw [es]
  exact hc.space.trans (overhead_bound hv (h.space.trans
    (Nat.mul_le_mul_left _ (width_scale _ _ _ _))) hp hs')

end

end Entrance

end

/-!
## Comparing noisy compiled outputs to the original source

The convergence budgets include all input labels and classical
postprocessing maps. The local and joint models have distinct rates.
-/

section

namespace Net

variable [Fintype O] [DecidableEq O]

/-- An arbitrary local CPTP replacement may depend on the occurrence.
The input is a specified computational basis vector. -/
def LocalOutput (z : Net G J A B) (x : Wire A Q) (f : Wire B Q → O)
    (p : O → ℝ) (q ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < q → ∀ d : Hardware G J, d.Close η →
    IsProbDist (z.noisy d (Entrance.density x) f) ∧
      statDist (z.noisy d (Entrance.density x) f) p ≤ ε

theorem LocalOutput.transfer {z : Net G J A B} {x : Wire A Q}
    {f : Wire B Q → O} {p p' : O → ℝ}
    (h : z.LocalOutput x f p q ε) (hp : statDist p p' ≤ δ) (he : ε + δ ≤ μ) :
    z.LocalOutput x f p' q μ := by
  intro η hη hr d hd
  obtain ⟨ht, hs⟩ := h η hη hr d hd
  exact ⟨ht, (statDist_triangle _ p p').trans ((add_le_add hs hp).trans he)⟩

end Net

open PhysicalClock

namespace Entrance

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]
    {I : Type} [Fintype I] [DecidableEq I] [DecidableEq O] [Fintype O]

def JointOutput (r : ℕ) (v : Net G I A B)
    (ht : (executed P L R r v).Timed) (a : Wire A Q) (f : Wire B Q → O)
    (p : O → ℝ) (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (Occurrence P L R r v) Ω),
    (∀ i, law.rates i ≤ q) →
    ∀ d, IsProbDist (mixture P L R r v ht a f law d) ∧
      statDist (mixture P L R r v ht a f law d) p ≤ ε

variable {u : Net K J A B} {v : Net G I A B} {a : Wire A Q} {f : Wire B Q → O}

theorem joint_output (tr : Translation u v w d ε) (hp : 0 < ε) (he : ε ≤ μ)
    {ht : (executed P L R r v).Timed}
    (h : Accuracy P L R r v ht a f q (ε / 2 / 2)) :
    JointOutput P L R r v ht a f (expected u a f) q μ := by
  intro Ω _ law hq d
  obtain ⟨ht', hs⟩ := h Ω law hq d
  refine ⟨ht', (statDist_triangle _ (expected v a f) _).trans ?_⟩
  exact (add_le_add hs (source_error u v tr.close hp.le a f)).trans (by linarith)

theorem local_output (tr : Translation u v w d ε) (hp : 0 < ε) (he : ε ≤ μ)
    (h : Coherent P L R r v a f q (ε / 2)) :
    (physical P L R r v).LocalOutput (repetition S r a) (f ∘ R.ballot r B)
      (expected u a f) q μ := by
  exact Net.LocalOutput.transfer (p := expected v a f) h (source_error u v tr.close hp.le a f)
    (by linarith)

end Entrance

end

/-!
## A single implementation at each accuracy

The two models use the same occurrence set, timing and repetition
depth. The circuit is fixed before inputs and noise are chosen.
-/

section

open PhysicalClock Program

namespace Entrance

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]
    {I : Type} [Fintype I] [DecidableEq I] {p : ℕ}

structure Simulation (u : Net K J A B) (v : Net G I A B)
    (w d t p r : ℕ) (q η ε : ℝ) : Prop where
  translation : Translation u v w d (min ε 1)
  depth_eq : r = depth 1 (volume v) (min ε 1 / 2 / 2)
  timed : (executed P L R r v).Timed
  count : Fintype.card (Occurrence P L R r v) = (executed P L R r v).events.length
  packed : (physical P L R r v).Numbered
  clock : (physical P L R r v).Timed
  cost : Resources u (physical P L R r v) w d (Fintype.card S) m
    (cycleTime L R t) (workspace L R p) (min ε 1)
  joint : ∀ (a : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    JointOutput P L R r v timed a f (expected u a f) q ε
  coherent : ∀ (a : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    (physical P L R r v).LocalOutput (repetition S r a) (f ∘ R.ballot r B)
      (expected u a f) η ε

theorem simulation {u : Net K J A B} {v : Net G I A B} (hε : 0 < ε)
    (tr : Translation u v w d (min ε 1)) (hm : 1 ≤ m) (ht : 1 ≤ t) (hs : 1 ≤ p)
    (hc : Bounds P L R t p 1 (min ε 1 / 2 / 2) (depth 1 (volume v) (min ε 1 / 2 / 2)) v)
    (hj : ∀ (a : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
      Accuracy P L R (depth 1 (volume v) (min ε 1 / 2 / 2)) v hc.timed a f q
        (min ε 1 / 2 / 2))
    (hl : ∀ (a : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
      Coherent P L R (SignedClock.depth 1 (volume v) (min ε 1 / 2)) v a f η
        (min ε 1 / 2)) :
    Simulation P L R u v w d t p (depth 1 (volume v) (min ε 1 / 2 / 2)) q η ε := by
  have hp : 0 < min ε 1 := lt_min hε zero_lt_one
  have he : min ε 1 / 2 / 2 ≤ 1 / 2 := by linarith [min_le_right ε 1]
  rw [SignedClock.depth, min_eq_left he] at hl
  exact ⟨tr, rfl, hc.timed, count P L R hc.once, physical_numbered P L R hc.once,
    (physical_resources P L R _ v).2.2.2.mpr hc.timed, resources P L R tr hp hm ht hs hc,
    fun a O _ _ f => joint_output P L R tr hp (min_le_left _ _) (hj a O f),
    fun a O _ _ f => local_output P L R tr hp (min_le_left _ _) (hl a O f)⟩

end Entrance

end

end

end FTQCLean.AharonovBenOr.Network

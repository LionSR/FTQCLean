/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Rail.Array

/-!
# Physical cost of a protected syndrome round

Low column bits are reserved by each row. The savings from omitting
their routing switches pay for local alignment. The long-distance
time bound has the same leading coefficient as the single-rail
bound on a grid of the same side length.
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
local notation "tLast" => Fin.last (s + 2)

/-- Number of primary Hadamard banks, excluding the protection circuit. -/
def hadamardCount (s nx : ℕ) := 2 * (s + 2 + nx) + 2

/-- Number of primary CZ matchings. -/
def matchingCount (s nx nz : ℕ) := s + 2 + nx + nz

/-- Excludes the detector pulse, which is handled by its own projector. -/
def unitaryCount (s nx nz : ℕ) (m : ℕ := 1) :=
  hadamardCount s nx + matchingCount s nx nz * (6 * m + 1) + 6 * m

/-- Includes preparation and detector fault slots, and counts the
time spent moving into position at each end of a long trip. -/
def localLimit (params : Params) (clock : ℕ → ℕ) (d s nx nz : ℕ) (m : ℕ := 1) :=
  (s + 3) + hadamardCount s nx + matchingCount s nx nz * visitLocal params clock d m +
    2 * (m * pairTicks params clock d + 1)

def stepLimit (t d s nx nz : ℕ) (m : ℕ := 1) :=
  hadamardCount s nx + matchingCount s nx nz * visitSteps t d m + 2 * (m * pairSteps d) + 3

def timeLimit (params : Params) (clock : ℕ → ℕ) (t d s nx nz : ℕ) (m : ℕ := 1) :=
  hadamardCount s nx * params.tRaman + matchingCount s nx nz * visitTime params clock t d m +
    2 * (m * pairTime params clock d) + (2 * clock (t + 1) + params.tMeasure)

namespace Compiled

variable (H : Scheme Q (Tips J K V) s)

local notation "B" => H.stock.Atom

variable {H} {r : Register J K Q V s ⊕ H.stock.Atom → Register J K Q V s ⊕ H.stock.Atom → Prop}
  {p : Register J K Q V s ⊕ H.stock.Atom → Point} (L : Compiled H D τ cx cz params u F Z r p)
  {clock : ℕ → ℕ} {t d : ℕ}

def account (w : Code A B → ℕ) := (∑ i, w (L.stage i)) + w L.back

def ticks := L.account List.length

def localTicks := L.account Code.localTicks

def pulses := L.account Code.pulses

theorem ticks_eq (f : Fin (s + 3) → ℕ → H.Field) (g : ℕ → H.Field) :
    (L.program f g).ticks = L.ticks := by
  simp only [Program.ticks, program, Code.run_length, ticks, account]

theorem account_eq (w : Code A B → ℕ) (hz : w [] = 0)
    (ha : ∀ x y, w (x ++ y) = w x + w y) :
    L.account w = (s + 3) * w (Code.wait 1) + (∑ i, w (L.body i)) + w L.out + w L.back := by
  have hend : (∑ i, w (ending s L.out i)) = w L.out := by
    rw [Fin.sum_univ_castSucc]
    simp [ending, hz]
  simp only [account, stage, ha, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, hend]

theorem price (a b : ℕ) :
    (∑ i, (L.source i).cost a b) =
      hadamardCount s nx * a + matchingCount s nx nz * b :=
  Source.phase_cost _ _ _ _ _ _ _

theorem counts :
    L.ticks = (s + 3) + (∑ i, (L.body i).length) +
      2 * ((Code.bank (H.shield tLast).tracks (L.build tLast).aligned).length +
        L.readout.long + (L.readout.short + 1)) ∧
    L.localTicks = (s + 3) + (∑ i, (L.body i).localTicks) +
      2 * ((Code.bank (H.shield tLast).tracks (L.build tLast).aligned).length +
        (L.readout.short + 1)) ∧
    L.pulses = (∑ i, (L.body i).pulses) + 6 * H.m := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := Code.counts (H.shield tLast)
    (L.build tLast).aligned L.readout.long (L.readout.short + 1)
  rw [ticks, localTicks, pulses, L.account_eq List.length rfl (fun _ _ => List.length_append),
    L.account_eq Code.localTicks rfl Code.local_append,
    L.account_eq Code.pulses rfl Code.pulses_append, out, back, h₁, h₂, h₃, h₄, h₅, h₆, H.width,
    Code.local_wait, Code.pulses_wait, show (Code.wait 1 : Code A B).length = 1 from rfl]
  omega

theorem totals (h : L.SizedFor clock t d) :
    L.ops.length ≤ stepLimit t d s nx nz H.m ∧
    L.time ≤ timeLimit params clock t d s nx nz H.m ∧
    L.ticks ≤ L.ops.length + L.time + matchingCount s nx nz * (2 * H.m) + (s + 4 + 2 * H.m) ∧
    L.localTicks ≤ localLimit params clock d s nx nz H.m ∧
    L.pulses = unitaryCount s nx nz H.m := by
  have hi (i) := (L.build i).bound (h.layers i).layers (L.source i)
  have hs := sum_le_sum (s := univ) fun i _ => (hi i).1
  have ht := sum_le_sum (s := univ) fun i _ => (hi i).2.1
  have hu := sum_le_sum (s := univ) fun i _ => (hi i).2.2.1
  have hp := sum_congr (s₁ := univ) rfl fun i _ => (hi i).2.2.2.1
  have hn := sum_le_sum (s := univ) fun i _ => (hi i).2.2.2.2
  simp only [H.width] at hs ht hu hp hn
  rw [L.price, Nat.mul_one] at hs hu hp
  rw [L.price] at ht
  rw [sum_add_distrib, sum_add_distrib, L.price, Nat.mul_zero, Nat.zero_add] at hn
  obtain ⟨hn',hu',hp'⟩ := L.counts
  rw [L.steps, time, stepLimit, timeLimit, localLimit, unitaryCount]
  unfold piece body at *
  have ha := h.layers tLast
  have hf := (L.build tLast).charge
  have hr := L.readout.charge
  have := h.steps
  have := h.time
  have := h.localTicks
  have hh := ha.steps
  have hg := ha.time
  have hk := ha.ticks
  rw [H.width] at hh hg hk hf
  omega

end Compiled

section Savings

variable {t d : ℕ} (s nx nz : ℕ)

/-- Exact operation count comparison with the unprotected matching
allowance on a grid of the *same* side length. -/
theorem step_account (hd : d ≤ t + 1) :
    let S := matchingCount s nx nz
    stepLimit t d s nx nz + 16 * d * S + 2 * nz =
      S * (48 * (t + 1) + 5) + 7 + 16 * S + 8 * d + 14 := by
  have hc : visitSteps t d + 16 * d = (48 * (t + 1) + 5) + 14 := by
    unfold visitSteps pairSteps Rows.remoteSteps
    omega
  have hh := congrArg (fun v => matchingCount s nx nz * v) hc
  dsimp only at hh ⊢
  unfold stepLimit hadamardCount pairSteps
  have he : matchingCount s nx nz = s + 2 + nx + nz := rfl
  linarith only [hh,he]

theorem step_saving (hd : d ≤ t + 1) (h₂ : 2 ≤ d) :
    stepLimit t d s nx nz ≤ matchingCount s nx nz * (48 * (t + 1) + 5) + 7 := by
  have he := step_account s nx nz hd
  dsimp only at he
  have hs : 2 ≤ matchingCount s nx nz := by unfold matchingCount; omega
  have h₁ := Nat.mul_le_mul_right (matchingCount s nx nz) h₂
  have h₃ := Nat.mul_le_mul_left d hs
  nlinarith only [he,hs,h₂,h₁,h₃]

variable (params : Params) (clock : ℕ → ℕ)

def extraTime (params : Params) (S : ℕ) :=
  2 * (S + 1) * (params.tRydberg + 2 * params.tRaman)

theorem time_account (hd : d ≤ t + 1) :
    let S := matchingCount s nx nz
    let c := ∑ i ∈ range d, clock i
    timeLimit params clock t d s nx nz + 20 * S * c + 2 * nz * params.tRaman =
      roundTime params t S clock + extraTime params S + 4 * S * clock 0 + 4 * c +
        2 * clock 0 := by
  have he : (∑ i ∈ range (t + 1), clock i) =
      (∑ i ∈ range d, clock i) + ∑ i ∈ range (t + 1 - d), clock (d + i) := by
    rw [← sum_range_add, Nat.add_sub_of_le hd]
  dsimp only
  unfold timeLimit hadamardCount matchingCount visitTime Rows.remoteTime pairTime
    Rows.localTime roundTime layerTime extraTime
  rw [he]
  ring

/-- Every common translation saved at low scales offsets local
travel time even when the move clock depends nonlinearly on distance. -/
theorem time_saving (hd : d ≤ t + 1) (hd' : 0 < d) :
    let S := matchingCount s nx nz
    let c := ∑ i ∈ range d, clock i
    timeLimit params clock t d s nx nz + (16 * S - 6) * c + 2 * nz * params.tRaman ≤
      roundTime params t S clock + extraTime params S := by
  have he := time_account s nx nz params clock hd
  have hs : 2 ≤ matchingCount s nx nz := by unfold matchingCount; omega
  have hc : clock 0 ≤ ∑ i ∈ range d, clock i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hd')
  dsimp only at he ⊢
  have hk := Nat.mul_le_mul_left (matchingCount s nx nz) hc
  have hh := Nat.sub_add_cancel (show 6 ≤ 16 * matchingCount s nx nz by omega)
  have hm := congrArg (fun a => a * ∑ i ∈ range d, clock i) hh
  linarith only [he,hk,hc,hm]

theorem time_le (hd : d ≤ t + 1) (hd' : 0 < d) :
    timeLimit params clock t d s nx nz ≤ roundTime params t (matchingCount s nx nz) clock +
      extraTime params (matchingCount s nx nz) := by
  have := time_saving s nx nz params clock hd hd'
  dsimp only at this
  omega

end Savings

/-- Allow for complete rows and the minimum side that accommodates
even one row. For seven comparisons this is `max 64 (8 * N)`. -/
def footprintSize (d N : ℕ) := max (4 ^ (d - 1)) (2 ^ (d - 1) * N)

def rowBits (s : ℕ) := Nat.clog 2 (s + 4)

theorem row_bits (s : ℕ) : s + 4 ≤ 2 ^ rowBits s ∧ 2 ≤ rowBits s := by
  have h := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (s + 4)
  refine ⟨h,?_⟩
  by_contra hn
  have he := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show rowBits s ≤ 1 by omega)
  unfold rowBits at *
  omega

theorem footprint_pos (d N : ℕ) : 0 < footprintSize d N :=
  lt_of_lt_of_le (pow_pos (by decide) _) (le_max_left _ _)

theorem footprint_fits {t d N : ℕ} (hd : 0 < d) (h : footprintSize d N ≤ 4 ^ t) :
    d ≤ t + 1 ∧ 2 ^ d * N ≤ 2 * 4 ^ t := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < (4 : ℕ))).mp h₁
  refine ⟨by omega,?_⟩
  rw [← Nat.sub_add_cancel hd, pow_succ', Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 h₂

/-- Additional local CNOT matchings, including the detector visit.
The entire overhead for more rails at fixed grid size is local. -/
def additions (S m : ℕ) := 2 * (S + 1) * (m - 1)

theorem more_steps (t d s nx nz m : ℕ) :
    stepLimit t d s nx nz m ≤ stepLimit t d s nx nz +
      additions (matchingCount s nx nz) m * pairSteps d := by
  have h : m ≤ m - 1 + 1 := by omega
  calc
    _ ≤ stepLimit t d s nx nz (m - 1 + 1) := by
      unfold stepLimit visitSteps
      gcongr
    _ = _ := by unfold stepLimit visitSteps additions; ring

theorem more_time (params : Params) (clock : ℕ → ℕ) (t d s nx nz m : ℕ) :
    timeLimit params clock t d s nx nz m ≤ timeLimit params clock t d s nx nz +
      additions (matchingCount s nx nz) m * pairTime params clock d := by
  have h : m ≤ m - 1 + 1 := by omega
  calc
    _ ≤ timeLimit params clock t d s nx nz (m - 1 + 1) := by
      unfold timeLimit visitTime
      gcongr
    _ = _ := by unfold timeLimit visitTime additions; ring

def timeScale (params : Params) (e h d S m : ℕ) :=
  roundScale params e h S + extraTime params S +
    additions S m * pairTime params (ticks e h) d

theorem scale_time (params : Params) (s nx nz m : ℕ) {e h t d q : ℕ}
    (he : 0 < e) (ht : t = e * q) (hd : d ≤ t + 1) (hd' : 0 < d) :
    timeLimit params (ticks e h) t d s nx nz m ≤
      timeScale params e h d (matchingCount s nx nz) m * 2 ^ q := by
  subst t
  rw [timeScale, Nat.add_mul, Nat.add_mul]
  refine (more_time _ _ _ _ _ _ _ _).trans (Nat.add_le_add ?_
    (Nat.le_mul_of_pos_right _ (by positivity)))
  exact (time_le s nx nz params _ hd hd').trans (Nat.add_le_add (roundTime_le he params h _ q)
    (Nat.le_mul_of_pos_right _ (by positivity)))

theorem power_bound {e d N : ℕ} (s nx nz m : ℕ) (params : Params) (h : ℕ) (he : 0 < e)
    (hd : 0 < d) (hN : 0 < N) (ht : d ≤ bitsPerSide e N + 1) :
    let S := matchingCount s nx nz
    timeLimit params (ticks e h) (bitsPerSide e N) d s nx nz m ^ (2 * e) ≤
      timeScale params e h d S m ^ (2 * e) * (4 ^ e * N) := by
  let q := Nat.clog (4 ^ e) N
  let S := matchingCount s nx nz
  have hscale := scale_time params s nx nz m (h := h) (q := q) he (t := bitsPerSide e N) rfl ht hd
  refine (Nat.pow_le_pow_left hscale _).trans ?_
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  have hpow : (2 ^ q) ^ (2 * e) = 4 ^ bitsPerSide e N := by
    rw [← pow_mul, show q * (2 * e) = 2 * (e * q) by ring, pow_mul]
    rfl
  rw [hpow]
  exact (cells_bound he hN).2

/-- End-to-end physical realization. All resource bounds refer to
one schedule for all choices of the unknown phases. The associated
`L.program f g` is the input of the shared-bath noise theorems. -/
theorem realize (D : Quantum.Design C J K V (s + 1)) (τ : Perm (Fin s))
    (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz)) (hτ : ∀ i, τ i ≠ i)
    {e h v : ℕ} (hz : Zoned params) (he : 0 < e) (hs : params.tMove ≤ h)
    (hr : 6 * u * 2 ^ (e - 1) ≤ v * h ^ e) :
    let d := rowBits s
    let M := footprintSize d (Fintype.card A)
    let t := bitsPerSide e M
    let S := matchingCount s nx nz
    ∃ (P : Rows A (Stock Q U s) t d)
      (L : Compiled (Scheme.dual Q U s) D τ cx cz params u (fun x => v * x ^ e) (footprint t)
        P.bundle.peers (centre P.layout)),
      (∀ k i, P.house (allocate k i) = i) ∧ L.SizedFor (ticks e h) t d ∧
      Function.Injective (centre P.layout) ∧ (footprint t).card ≤ 72 * (4 ^ e * M) ∧
      Implements params u (fun x => v * x ^ e) (footprint t)
        (centre P.layout) (centre P.layout) L.emits L.ops.length L.time ∧
      L.ops.length ≤ S * (48 * (t + 1) + 5) + 7 ∧
      L.time ^ (2 * e) ≤ (roundScale params e h S + extraTime params S) ^ (2 * e) * (4 ^ e * M) ∧
      L.ticks ≤ L.ops.length + L.time + 2 * S + (s + 6) ∧
      L.localTicks ≤ localLimit params (ticks e h) d s nx nz ∧ L.pulses = unitaryCount s nx nz := by
  let d := rowBits s
  let M := footprintSize d (Fintype.card A)
  let t := bitsPerSide e M
  obtain ⟨hh,h₂⟩ := row_bits s
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) h₂
  have hm : 0 < M := footprint_pos _ _
  obtain ⟨ha,hb⟩ := cells_bound he hm
  obtain ⟨ht,hn⟩ := footprint_fits hd ha
  obtain ⟨P,hP⟩ := Rows.for_stock (Q := Q) («U» := U) ht hh hn
  have ha (i) : ∀ a ∈ ((Scheme.dual Q U s).shield i).tracks, ∀ j, P.house (a j) = j := by
    intro a ha j
    obtain rfl : a = allocate i := List.mem_singleton.mp ha
    exact hP i j
  obtain ⟨L,hL⟩ := compile (Scheme.dual Q U s) D τ cx cz hτ (hz.array he hs hr t) P ht ha
  obtain ⟨h₁,h₂',h₃,h₄,h₅⟩ := L.totals hL
  change L.ticks ≤ L.ops.length + L.time + matchingCount s nx nz * (2 * 1) + (s + 4 + 2 * 1) at h₃
  have htime := power_bound s nx nz 1 params h he hd hm ht
  simp only [timeScale, additions, Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at htime
  exact ⟨P,L,hP,hL,centre_injective _,(card_footprint _).trans (Nat.mul_le_mul_left 72 hb),
    L.implements,h₁.trans (step_saving _ _ _ ht h₂),
    (Nat.pow_le_pow_left h₂' _).trans htime,by omega,h₄,h₅⟩

end

end AtomArray.Transport.Rail

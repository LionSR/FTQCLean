/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRunLift
import FTQCLean.FT.Threshold.Fibonacci.Decode

/-!
# Encoded Bell pairs

A *Bell pair of level `j`* (a `j`-BP of the source) is a pair of blocks of level `j` in an encoded
Bell state. The circuits that prepare it are circuits with choices (`CSSTower.SelectCircuit`)
whose outcome is an acceptance bit and a Pauli frame for the two blocks. In each picture the
corrected bits of both blocks are codewords of the *same* value with errors
(`FibonacciScheme.IsBell`); the errors and the acceptance depend only on the faults, and the common
value is a uniform bit. The errors of an accepted pair are quasi-independent with given strengths
(`FibonacciScheme.Good`).

## Main definitions

* `FibonacciScheme.Carries m w n u`: the word `w` is a codeword of value `u` with the errors `n`.
* `FibonacciScheme.IsBell`: a circuit prepares a Bell pair, with given acceptance, errors and
  value.
* `FibonacciScheme.Good`: the strengths of the errors of accepted pairs, and the probability of
  rejection.
* `FibonacciScheme.bell₀`: the physical Bell pair: two preparations and a `CNOT`.

## Main statements

* `FibonacciScheme.Carries.dec`: the decoder on a codeword with errors.
* `FibonacciScheme.isBell_bell₀`, `FibonacciScheme.good_bell₀`: the physical Bell pair, whose
  halves have errors of strength `q`.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 13.1.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace FibonacciScheme

/-! ### Codewords with errors -/

section Carries

variable {m : Bool} {j : ℕ}

/-- **The word `w` is a codeword of value `u` with the errors `n`**, in the picture `m`. -/
def Carries (m : Bool) (w : Addr j → Bool) (n : Noise j) (u : Bool) : Prop :=
  ∃ c, IsCw m c u ∧ ∀ a, w a = vec m n a + c a

theorem Carries.congr {w w' : Addr j → Bool} {n n' : Noise j} {u u' : Bool}
    (h : Carries m w n u) (hw : ∀ a, w' a = w a) (hn : n' = n) (hu : u' = u) :
    Carries m w' n' u' := by
  obtain rfl : w' = w := funext hw
  rwa [hn, hu]

theorem Carries.add {w w' : Addr j → Bool} {n n' : Noise j} {u u' : Bool}
    (h : Carries m w n u) (h' : Carries m w' n' u') :
    Carries m (fun a => w a + w' a) (n + n') (u + u') := by
  obtain ⟨c, hc, h1⟩ := h
  obtain ⟨c', hc', h2⟩ := h'
  refine ⟨c + c', hc.add hc', fun a => ?_⟩
  change w a + w' a = _
  rw [h1, h2, vec_add, Pi.add_apply]
  ring

/-- Errors on single qubits. -/
theorem Carries.leaf (v : Addr j → Bool) : Carries m v (leafN v) 0 :=
  ⟨0, isCw_zero m, fun a => by rw [vec_leafN, Pi.zero_apply, add_zero]⟩

theorem Carries.zero : Carries m (fun _ : Addr j => 0) 0 0 :=
  ⟨0, isCw_zero m, fun a => by rw [vec_zero, Pi.zero_apply, add_zero]⟩

/-- A logical shift changes the value. -/
theorem Carries.shift {w : Addr j → Bool} {n : Noise j} {u : Bool} (h : Carries m w n u)
    (t : Bool) : Carries m (fun a => w a + t * lvec m a) n (u + t) := by
  obtain ⟨c, hc, h1⟩ := h
  exact ⟨c + fun a => t * lvec m a, hc.add (isCw_mul_lvec m t), fun a => by
    change w a + _ = _
    rw [h1, Pi.add_apply, add_assoc]⟩

/-- **Four subblocks of even parity form a block.** -/
theorem Carries.node {w : Addr (j + 1) → Bool} {n : Fin 4 → Noise j} {y : Fin 4 → Bool}
    (h : ∀ k, Carries m (fun a => w (Addr.cons k a)) (n k) (y k)) (hy : par y = 0) :
    Carries m w (Noise.node 0 n) (lg m y) := by
  choose c hc h1 using h
  refine ⟨fun a => c a.fst a.snd, ⟨y, hy, rfl, fun k => hc k⟩, fun a => ?_⟩
  have h2 : w a = vec m (n a.fst) a.snd + c a.fst a.snd := h1 a.fst a.snd
  rw [h2]
  change _ = vec m (n a.fst) a.snd + 0 * lvec m a + _
  rw [zero_mul, add_zero]

/-- **The subblocks of a block.** -/
theorem Carries.sub {w : Addr (j + 1) → Bool} {n : Noise (j + 1)} {u : Bool}
    (h : Carries m w n u) : ∃ y : Fin 4 → Bool, par y = 0 ∧ lg m y = u ∧
      ∀ k, Carries m (fun a => w (Addr.cons k a)) (n.sub k) (y k + n.top * lv m k) := by
  obtain ⟨c, ⟨y, hy, hu, hc⟩, h1⟩ := h
  refine ⟨y, hy, hu, fun k => ?_⟩
  refine ⟨_, (hc k).add (isCw_mul_lvec m (n.top * lv m k)), fun a => ?_⟩
  change w (Addr.cons k a) = _
  rw [h1]
  simp only [vec, lvec, Addr.fst_cons, Addr.snd_cons, Pi.add_apply]
  ring

/-- A logical error is a change of the value. -/
theorem Carries.top {w : Addr (j + 1) → Bool} {n : Fin 4 → Noise j} {t u : Bool}
    (h : Carries m w (Noise.node t n) u) (s : Bool) :
    Carries m w (Noise.node (t + s) n) (u + s) := by
  obtain ⟨c, hc, h1⟩ := h
  refine ⟨c + fun a => s * lvec m a, hc.add (isCw_mul_lvec m s), fun a => ?_⟩
  rw [h1, vec_node_true, vec_node_true, Pi.add_apply]
  grind

/-- A logical error added to the errors is a change of the value. -/
theorem Carries.addTop {w : Addr (j + 1) → Bool} {n : Noise (j + 1)} {u : Bool}
    (h : Carries m w n u) (s : Bool) : Carries m w (n + Noise.node s 0) (u + s) := by
  obtain ⟨c, hc, h1⟩ := h
  refine ⟨c + fun a => s * lvec m a, hc.add (isCw_mul_lvec m s), fun a => ?_⟩
  rw [h1, vec_add, vec_node_true, Pi.add_apply]
  change _ = vec m n a + (vec m (0 : Noise j) a.snd + s * lvec m a) + (c a + s * lvec m a)
  rw [vec_zero]
  grind

/-- **Four subblocks form a block**, with a logical error of the block. -/
theorem Carries.ofSub {w : Addr (j + 1) → Bool} {n : Noise (j + 1)} {y : Fin 4 → Bool}
    (hy : par y = 0)
    (h : ∀ k, Carries m (fun a => w (Addr.cons k a)) (n.sub k) (y k + n.top * lv m k)) :
    Carries m w n (lg m y) := by
  have hv : (fun k => y k + n.top * lv m k) = y + fun k => n.top * lv m k := rfl
  have h1 : ∀ t : Bool, par (fun k => t * lv m k) = 0 ∧ lg m (fun k => t * lv m k) = t := by
    cases m <;> decide
  have h2 := (Carries.node h (by rw [hv, par_add, hy, (h1 _).1, add_zero])).top n.top
  refine h2.congr (fun _ => rfl) ?_ ?_
  · rw [zero_add]
    rfl
  · rw [hv, lg_add, (h1 _).2]
    grind

/-- The errors of a logical error of a block of any level. -/
def ofTop : ∀ (j : ℕ), Bool → Noise j
  | 0, s => s
  | _ + 1, s => Noise.node s 0

/-- A logical error added to the errors is a change of the value, at every level. -/
theorem Carries.addOfTop {j : ℕ} {w : Addr j → Bool} {n : Noise j} {u : Bool}
    (h : Carries m w n u) (s : Bool) : Carries m w (n + ofTop j s) (u + s) := by
  cases j with
  | zero =>
    obtain ⟨c, hc, h1⟩ := h
    refine ⟨fun a => c a + s, congrArg (· + s) hc, fun a => ?_⟩
    rw [h1, vec_add]
    change _ = vec m n a + s + (c a + s)
    grind
  | succ j => exact h.addTop s

/-- **The decoder on a codeword with errors.** -/
theorem Carries.dec {w : Addr j → Bool} {n : Noise j} {u : Bool} (h : Carries m w n u) :
    FibonacciScheme.dec m w = ((decN m n).1, (decN m n).2 + u) := by
  obtain ⟨c, hc, h1⟩ := h
  rw [← dec_vec_add m n hc]
  exact congrArg _ (funext h1)

end Carries

/-! ### Circuits that prepare Bell pairs -/

/-- **A Pauli frame** for the two blocks of a pair: for every half and picture a flip for every
qubit. -/
abbrev Frame (j : ℕ) : Type := Bool → Bool → Addr j → Bool

/-- The picture `m` of a pair: the X picture for `false`, the Z picture for `true`. -/
def pic {α : Type*} (m : Bool) (x : α × α) : α := bif m then x.2 else x.1

/-- **The circuit `S` prepares a Bell pair of level `j`** on the qubits `out`, with the acceptance
`acc`, the errors `n` (by picture and half) and the common value `cb`: in every picture the
corrected bits of both halves are codewords of value `cb` with the errors `n`, and the value is a
uniform bit (a change of the tape flips it). -/
structure IsBell {j : ℕ} (S : SelectCircuit (Bool × Frame j)) (out : Bool × Addr j → S.Q)
    (acc : (S.L → Fault) → Bool) (n : (S.L → Fault) → Bool → Bool → Noise j)
    (cb : (S.L → Fault) → (S.L → Bool) → Bool → Bool) : Prop where
  /-- The circuit has locations. -/
  ne_nil : S.prog ≠ []
  /-- The acceptance bit. -/
  accept : ∀ F ω, (S.outcome F ω).1 = acc F
  /-- The corrected bits of the halves. -/
  carries : ∀ F ω m h, Carries m (fun a => (pic m (S.run F ω)).v (out (h, a)) +
    (S.outcome F ω).2 h m a) (n F m h) (cb F ω m)
  /-- The common value is a uniform bit. -/
  flip : ∀ F m, ∃ δ, ∀ ω, cb F (ω + δ) m = cb F ω m + 1

/-- The errors of a pair can be written in another way, with a common change of the value. -/
theorem IsBell.congr {j : ℕ} {S : SelectCircuit (Bool × Frame j)} {out : Bool × Addr j → S.Q}
    {acc : (S.L → Fault) → Bool} {n n' : (S.L → Fault) → Bool → Bool → Noise j}
    {cb : (S.L → Fault) → (S.L → Bool) → Bool → Bool} (h : IsBell S out acc n cb)
    (s : (S.L → Fault) → Bool → Bool)
    (hn : ∀ F m h w u, Carries m w (n F m h) u → Carries m w (n' F m h) (u + s F m)) :
    IsBell S out acc n' fun F ω m => cb F ω m + s F m where
  ne_nil := h.ne_nil
  accept := h.accept
  carries F ω m h' := hn F m h' _ _ (h.carries F ω m h')
  flip F m := by
    obtain ⟨δ, hδ⟩ := h.flip F m
    exact ⟨δ, fun ω => by rw [hδ]; ring⟩

/-- **The quality of a preparation** under local stochastic noise of rate `q`: the errors of
accepted pairs are quasi-independent, in each picture `m` with the strengths `x m`, and a pair is
rejected with probability at most `ρ`. -/
def Good {j : ℕ} {L : Type} (q : ℝ≥0∞) (x : Bool → ℕ → ℝ≥0∞) (ρ : ℝ≥0∞) (acc : (L → Fault) → Bool)
    (n : (L → Fault) → Bool → Bool → Noise j) : Prop :=
  (∀ (m : Bool) (p : Bool → Pat j), Cov q {F | acc F = true ∧ ∀ h, (p h).Match (n F m h)}
    (∏ h, (p h).wt (x m))) ∧ Cov q {F | acc F = false} ρ

/-! ### The physical Bell pair -/

/-- The circuit of the physical Bell pair: `|+⟩` on the first qubit, `|0⟩` on the second, and a
`CNOT` from the first to the second. -/
def bellCirc : Circuit (Bool × Frame 0) where
  Q := Bool
  L := Fin 3
  prog := [(0, .prep false), (1, .prep true), (2, .cnot false true Bool.false_ne_true)]
  nodup := by decide
  complete := by decide
  basis l := l == 0
  readout _ := (true, 0)

/-- **The physical Bell pair**, without choices. -/
def bell₀ : SelectCircuit (Bool × Frame 0) where
  toCircuit := bellCirc
  sel _ := []

/-- The errors of the physical Bell pair: the relative fault of the `CNOT`, and the fault of the
preparation whose bit is not free. -/
def noise₀ (F : Fin 3 → Fault) (m h : Bool) : Bool :=
  if h = m then (pic m (F (if m then 0 else 1))).1.1
  else (pic m (F 2)).1.1 + (pic m (F 2)).1.2

/-- The value of the physical Bell pair. -/
def value₀ (F : Fin 3 → Fault) (ω : Fin 3 → Bool) (m : Bool) : Bool :=
  if m then ω 1 + (F 1).2.1.1 + (F 2).2.1.2 + (F 0).2.1.1
  else ω 0 + (F 0).1.1.1 + (F 2).1.1.1 + (F 1).1.1.1

theorem isBell_bell₀ : IsBell (j := 0) bell₀ Prod.fst (fun _ => true) noise₀ value₀ where
  ne_nil := by simp [bell₀, bellCirc]
  accept _ _ := rfl
  carries F ω m h := by
    refine ⟨fun _ => value₀ F ω m, rfl, fun a => ?_⟩
    have h1 : bell₀.run F ω = _ :=
      SelectCircuit.foldl_stepBoth_of_sel_nil bell₀ F ω bell₀.prog (fun _ _ => rfl) (0, 0)
    change (pic m (bell₀.run F ω)).v h + 0 = noise₀ F m h + value₀ F ω m
    rw [h1]
    have h2 : ∀ f₀ f₁ f₂ : PF, ∀ w : Fin 3 → Bool,
        (CSSTower.run bellCirc.basis bellCirc.prog ![f₀, f₁, f₂] w 0).v h =
          (bif h then f₂.1.1 + f₂.1.2 else f₁.1.1) + (w 0 + f₀.1.1 + f₂.1.1 + f₁.1.1) := by
      intro f₀ f₁ f₂ w
      cases h
      · change w 0 + f₀.1.1 + f₂.1.1 = f₁.1.1 + _
        grind
      · change 0 + f₁.1.1 + (w 0 + f₀.1.1) + f₂.1.2 = f₂.1.1 + f₂.1.2 + _
        grind
    have h3 : ∀ f₀ f₁ f₂ : PF, ∀ w : Fin 3 → Bool,
        (CSSTower.run (fun l => !bellCirc.basis l) bellCirc.prog ![f₀, f₁, f₂] w 0).v h =
          (bif h then f₀.1.1 else f₂.1.1 + f₂.1.2) + (w 1 + f₁.1.1 + f₂.1.2 + f₀.1.1) := by
      intro f₀ f₁ f₂ w
      cases h
      · change 0 + f₀.1.1 + (w 1 + f₁.1.1) + f₂.1.1 = f₂.1.1 + f₂.1.2 + _
        grind
      · change w 1 + f₁.1.1 + f₂.1.2 = f₀.1.1 + _
        grind
    have e : ∀ f : Fin 3 → PF, f = ![f 0, f 1, f 2] := fun f => by
      funext i
      fin_cases i <;> rfl
    cases m
    · have := h2 (F (0 : Fin 3)).1 (F (1 : Fin 3)).1 (F (2 : Fin 3)).1 ω
      rw [← e fun l => (F l).1] at this
      refine (Bool.xor_false _).trans (this.trans ?_)
      cases h <;> rfl
    · have := h3 (F (0 : Fin 3)).2 (F (1 : Fin 3)).2 (F (2 : Fin 3)).2 ω
      rw [← e fun l => (F l).2] at this
      refine (Bool.xor_false _).trans (this.trans ?_)
      cases h <;> rfl
  flip F m := ⟨fun _ => 1, fun ω => by
    cases m
    · change ω (0 : Fin 3) + 1 + _ + _ + _ = ω (0 : Fin 3) + _ + _ + _ + 1
      ring
    · change ω (1 : Fin 3) + 1 + _ + _ + _ = ω (1 : Fin 3) + _ + _ + _ + 1
      ring⟩

theorem good_bell₀ (q : ℝ≥0∞) : Good (j := 0) q (fun _ _ => q) 0 (fun _ => true) noise₀ := by
  refine ⟨fun m p => ?_, Cov.empty.mono (fun F hF => by simp at hF) le_rfl⟩
  classical
  let loc : Bool → Fin 3 := fun h => if h = m then (if m then 0 else 1) else 2
  have hloc : Function.Injective loc := by
    intro a b
    simp only [loc]
    revert a b
    cases m <;> decide
  refine (Cov.faulty ((univ.filter fun h => p h = (true : Bool)).image loc)).mono
    (fun F hF l hl => ?_) (le_of_eq ?_)
  · obtain ⟨h, hh, rfl⟩ := mem_image.mp hl
    have h1 : noise₀ F m h = true := hF.2 h (mem_filter.mp hh).2
    intro h0
    revert h1
    simp only [noise₀, loc] at h0 ⊢
    cases m <;> cases h <;> simp_all [pic]
  · rw [card_image_of_injective _ hloc, card_filter, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun h _ => ?_
    have key : ∀ (b : Bool) (d : Decidable (b = true)),
        (q ^ @ite ℕ (b = true) d 1 0) = bif b then q else 1 := by
      intro b d
      cases b <;> simp
    exact key (p h) _

end FibonacciScheme

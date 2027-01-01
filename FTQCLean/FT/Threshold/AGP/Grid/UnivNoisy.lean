/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Instrument
import FTQCLean.FT.Threshold.AGP.Grid.KitLaw
import FTQCLean.FT.Threshold.AGP.Grid.UnivKit

/-!
# The levels with magic states and feed-forward as noisy circuits on the grid

The levels `AGP.Grid.gl` of the simulation of a placed circuit with arriving magic states, whose
measurement bases are chosen on earlier outcomes, are circuits over the gate alphabet
`Kit.magicAlphabet` on the square grid in time steps (`AGP.Grid.gl_onGridInTime`) and on two of its
rows (`AGP.Grid.gl_onLines`). For circuits without arriving states and without feed-forward see
`AGP.Grid.lev_onGridInTime`.

The controller has to know an outcome before the time step in which a basis depends on it. The EC
gadgets of a level end up to six time steps after the start of the next gadgets, so the decoded
outcome of a location is known only two time steps of the circuit later
(`AGP.Grid.time_lev`). If in the circuit a basis depends only on outcomes that are at least
two time steps older, then at every level a basis depends only on outcomes of earlier time steps
(`AGP.Grid.basK_time`).

## Main definitions

* `AGP.Grid.rawM`: the magic states of a level, on the qubits at which its raw states arrive.
* `AGP.Grid.levU`: a level as a circuit on the grid.

## Main statements

* `AGP.Grid.exists_raw`, `AGP.Grid.raw_own`: the raw states of a level are those of the circuit.
* `AGP.Grid.basK_time`: **the bases of a level depend only on outcomes of earlier time steps.**
* `AGP.Grid.realizedAlong_levU`, `AGP.Grid.ideal_levU`: a pattern of Pauli faults on the level is a
  pattern of completely positive maps on the systems of the same locations on the grid.
* `AGP.Grid.gl_onGridInTime`, `AGP.Grid.gl_onLines`: **every level is a noisy circuit on the square
  grid, or on two of its rows, in time steps.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.2, 14.1, Sections 12.3, 13.2, 13.4 and 15.2.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk wend WPre wpost Fault qrec)
open HilbertStrip HilbertMB HilbertMB.Kit
open BS5Fac (roundsU FCirc)

section Levels

variable {Out : Type} {tw : Bool} {x : (C : CSSTower.Circuit Out) × (C.L → Sch)}

/-! ### The arriving states of a level -/

theorem raw_exists : ∀ tw b : Bool, ∀ d : Option (Fin 4), d ≠ none →
    ∃ i : Fin (prepG tw b d).length, (((prepG tw b d).get i).1 = .prep0 5 ∨
      ((prepG tw b d).get i).1 = .prepP 5) ∧ arrE ((prepG tw b d).get i) = true := by
  decide +kernel

/-- **A raw state arrives at every level** for every state that arrives in the circuit. -/
theorem exists_raw {q : x.1.Q} {l : x.1.L} (hl : (l, CSSTower.Op.prep q) ∈ x.1.prog)
    (ha : (x.2 l).1.isSome = true) : ∀ k, ∃ s, (s, CSSTower.Op.prep (rawL tw x k q)) ∈
      (lev tw x k).1.prog ∧ ((lev tw x k).2 s).1.isSome = true
  | 0 => ⟨l, hl, ha⟩
  | k + 1 => by
    obtain ⟨s, hs, h1⟩ := exists_raw hl ha k
    have h2 : gadAt (lev tw x k).1.prog (lev tw x k).1.basis (tags (lev tw x k).2) tw s =
        prepG tw ((lev tw x k).1.basis s) ((lev tw x k).2 s).1 := gadAt_eq (lev tw x k).1.nodup hs
    have h3 := raw_exists tw ((lev tw x k).1.basis s) ((lev tw x k).2 s).1
      (Option.isSome_iff_ne_none.mp h1)
    rw [← h2] at h3
    obtain ⟨i, h4, h5⟩ := h3
    obtain ⟨⟨t, op⟩, ht, h6⟩ := List.mem_map.mp ((lev tw x (k + 1)).1.complete (Sum.inr ⟨s, i⟩))
    obtain rfl : t = Sum.inr ⟨s, i⟩ := h6
    have h7 : siteBlk (lev tw x k).1.prog (lev tw x k).1.basis (tags (lev tw x k).2) tw
        (Sum.inr ⟨s, i⟩) = gadBlk (.prep (rawL tw x k q)) := gadBlkAt_eq (lev tw x k).1.nodup hs
    have h8 : op = CSSTower.Op.prep (rawL tw x (k + 1) q) := by
      refine (eq_siteLoc ht).trans ?_
      rw [siteLoc, h7]
      change ((gadAt (lev tw x k).1.prog (lev tw x k).1.basis (tags (lev tw x k).2) tw s).get
        i).1.place _ = _
      rcases h4 with h4 | h4 <;> rw [h4] <;> rfl
    refine ⟨Sum.inr ⟨s, i⟩, h8 ▸ ht, ?_⟩
    exact ((arrives_ft ht).1.trans h5 : arrives _ op = true) |> fun h => by rwa [h8] at h

theorem bitL_own {b : x.1.L → Bool} : ∀ (k : ℕ) (s : (lev tw x k).1.L),
    bitL tw x b k s = true → b (ownL tw x k s) = true
  | 0, _, h => h
  | k + 1, _, h => bitL_own k _ (Bool.and_eq_true_iff.mp h).2

/-- **A raw state of a level belongs to an arriving state of the circuit.** -/
theorem raw_own {k : ℕ} {s : (lev tw x k).1.L} {q' : (lev tw x k).1.Q}
    (hs : (s, CSSTower.Op.prep q') ∈ (lev tw x k).1.prog)
    (ha : ((lev tw x k).2 s).1.isSome = true) : ∃ q, q' = rawL tw x k q ∧
      (ownL tw x k s, CSSTower.Op.prep q) ∈ x.1.prog ∧ (x.2 (ownL tw x k s)).1.isSome = true := by
  classical
  obtain ⟨q, h1, h2⟩ := raw_spec k s q' hs ha
  refine ⟨q, h1, ?_⟩
  have h3 := bitL_own k s ((h2 fun q' => decide (q' = q)).trans (by simp))
  obtain ⟨⟨l, op⟩, hx, hl⟩ := List.mem_map.mp (x.1.complete (ownL tw x k s))
  change l = _ at hl
  rw [← hl] at h3 ⊢
  simp only [bt, Compile.lookup_eq_of_mem x.1.nodup hx] at h3
  cases op with
  | prep q₁ =>
    obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.mp h3
    obtain rfl : q₁ = q := of_decide_eq_true h5
    exact ⟨hx, h4⟩
  | _ => simp at h3

/-! ### The time order of a level -/

theorem time_check : ∀ tw : Bool,
    (ecL tw).all (fun e => decide (e.2.2.2.1 < period tw + 6)) = true ∧
    (∀ b d, (prepG tw b d).all (fun e => decide (e.2.2.2.1 < period tw + 6)) = true) ∧
    (∀ b, (measL tw b).all (fun e => decide (e.2.2.2.1 < period tw + 6)) = true) ∧
    (∀ d u, (cnotL tw d u).all (fun e => decide (e.2.2.2.1 < period tw + 6)) = true) ∧
    ∀ d u, (goL tw d u).all (fun e => decide (e.2.2.2.1 < period tw + 6)) = true := by
  decide +kernel

/-- **The time steps of the locations that replace a location**: the gadget and the EC gadgets of a
location of the time step `t` start at `T t` and end before `T (t + 1) + 6`. -/
theorem time_liftC (C : CSSTower.Circuit Out) (σ : C.L → Sch) (s : (ft C (tags σ) tw).L) :
    period tw * (σ (ownS s)).2.1 ≤ (liftC tw C σ s).2.1 ∧
      (liftC tw C σ s).2.1 < period tw * (σ (ownS s)).2.1 + (period tw + 6) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := time_check tw
  rcases s with ⟨k, e⟩ | ⟨j, i⟩
  · exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left
      (of_decide_eq_true (List.all_eq_true.mp h1 _ (List.get_mem _ e))) _⟩
  · refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ?_ _⟩
    obtain ⟨⟨l, op⟩, hj, rfl⟩ := List.mem_map.mp (C.complete j)
    have hm : (gadAt C.prog C.basis (tags σ) tw l).get i ∈ gadE tw (C.basis l) (tags σ l) op := by
      rw [← gadAt_eq C.nodup hj]
      exact List.get_mem _ i
    refine of_decide_eq_true (p := _ < period tw + 6) ?_
    cases op with
    | prep q => exact List.all_eq_true.mp (h2 _ _) _ hm
    | meas q => exact List.all_eq_true.mp (h3 _) _ hm
    | cnot a c h => exact List.all_eq_true.mp (h4 _ _) _ hm
    | wait q => exact List.all_eq_true.mp (h5 _ _) _ hm

/-- **The time steps of a level**: with the period `T` of the gadgets, the locations of the level
`k` that replace a location of the time step `t` are in the time steps from `T ^ k t` to
`T ^ k (t + 2)`. -/
theorem time_lev : ∀ (k : ℕ) (s : (lev tw x k).1.L),
    period tw ^ k * (x.2 (ownL tw x k s)).2.1 ≤ ((lev tw x k).2 s).2.1 ∧
      ((lev tw x k).2 s).2.1 + 2 ≤ period tw ^ k * ((x.2 (ownL tw x k s)).2.1 + 2)
  | 0, s => by
    rw [pow_zero, one_mul, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  | k + 1, s => by
    obtain ⟨h1, h2⟩ := time_lev k (ownS s)
    obtain ⟨h3, h4⟩ := time_liftC (tw := tw) (lev tw x k).1 (lev tw x k).2 s
    have hT : 8 ≤ period tw := by cases tw <;> decide
    change _ * (x.2 (ownL tw x k (ownS s))).2.1 ≤ (liftC tw (lev tw x k).1 (lev tw x k).2 s).2.1 ∧
      (liftC tw (lev tw x k).1 (lev tw x k).2 s).2.1 + 2 ≤
        _ * ((x.2 (ownL tw x k (ownS s))).2.1 + 2)
    have h5 := Nat.mul_le_mul_left (period tw) h1
    have h6 := Nat.mul_le_mul_left (period tw) h2
    rw [← Nat.mul_assoc, ← pow_succ'] at h5 h6
    exact ⟨h5.trans h3, le_trans (by linarith) h6⟩

/-! ### The bases of a level -/

section Bases

variable {bas : (x.1.L → Bool) → x.1.L → Bool} {rk : x.1.L → ℕ} {fr : x.1.L → Bool}
  {hc : CSSInput.CausalB (arrC x.1 x.2) bas rk} {ρ : Matrix (x.1.Q → F2) (x.1.Q → F2) ℂ}
  {hρ : MTower.IsDensity ρ}

/-- **The bases of a level depend only on outcomes of earlier time steps**, if in the circuit a
basis depends only on outcomes that are at least two time steps older. -/
theorem basK_time (hf : Free x.1.prog x.1.basis (tags x.2) fr)
    (hb : ∀ κ l, fr l = false → bas κ l = x.1.basis l)
    (ht : x.1.prog.Pairwise fun y z => (x.2 y.1).2.1 ≤ (x.2 z.1).2.1)
    (hd : ∀ κ κ' l, (∀ l', (x.2 l').2.1 + 2 ≤ (x.2 l).2.1 → κ l' = κ' l') → bas κ l = bas κ' l)
    (k : ℕ) (r r' : (lev tw x k).1.L → Bool) (s : (lev tw x k).1.L)
    (h : ∀ s', ((lev tw x k).2 s').2.1 < ((lev tw x k).2 s).2.1 → r s' = r' s') :
    (gl tw fr hc hρ k).basK ((gl tw fr hc hρ k).dec r) s =
      (gl tw fr hc hρ k).basK ((gl tw fr hc hρ k).dec r') s := by
  have hg := ugood_gl (tw := tw) (hc := hc) (hρ := hρ) hf hb k
  have key : ∀ (n : ℕ) (l : x.1.L), (x.2 l).2.1 = n →
      (x.2 l).2.1 + 2 ≤ (x.2 (ownL tw x k s)).2.1 →
      (gl tw fr hc hρ k).dec r l = (gl tw fr hc hρ k).dec r' l := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hl hle
      rw [← BS5Tower.ULevel.roK_dec hg r, ← BS5Tower.ULevel.roK_dec hg r']
      generalize hκ : (gl tw fr hc hρ k).dec r = κ at ih ⊢
      generalize hκ' : (gl tw fr hc hρ k).dec r' = κ' at ih ⊢
      have h1 : bas κ l = bas κ' l := hd _ _ _ fun l' hl' => ih _ (by omega) l' rfl (by omega)
      have h2 : ∀ p : Pic, p.basis (bas κ l) = false →
          trL tw x fr p k r l = trL tw x fr p k r' l := fun p hp =>
        trL_congr (rk := fun l => (x.2 l).2.1) hf ht (basis_bpc hf hb p hp) k
            fun s' _ _ hs => h s' <| by
          have h3 := (time_lev (tw := tw) (x := x) k s').2
          have h4 := (time_lev (tw := tw) (x := x) k s).1
          have h5 := Nat.mul_le_mul_left (period tw ^ k)
            (show (x.2 (ownL tw x k s')).2.1 + 2 ≤ (x.2 (ownL tw x k s)).2.1 by
              omega)
          omega
      change (if bas κ l then trL tw x fr .Z k r l else trL tw x fr .X k r l) =
        if bas κ' l then trL tw x fr .Z k r' l else trL tw x fr .X k r' l
      rw [← h1]
      split_ifs with h6
      · exact h2 .Z (by simp [Pic.basis, h6])
      · exact h2 .X (by simpa [Pic.basis] using h6)
  change (if bas _ (ownL tw x k s) then _ else _) = if bas _ (ownL tw x k s) then _ else _
  rw [hd _ _ _ fun l hl => key _ l rfl hl]

/-! ### The levels as noisy circuits on the grid -/

variable {μ : x.1.Q → Option Bool}

/-- **The magic states of a level**: those of the circuit, on the qubits at which the raw states
arrive. -/
noncomputable def rawM (tw : Bool) (μ : x.1.Q → Option Bool) (k : ℕ) :
    (lev tw x k).1.Q → Option Bool := Function.extend (rawL tw x k) μ fun _ => none

theorem rawM_arrives (hμ : ∀ q, (μ q).isSome = true →
      ∃ l, (l, CSSTower.Op.prep q) ∈ x.1.prog ∧ (x.2 l).1.isSome = true) (k : ℕ)
    (q' : (lev tw x k).1.Q) (h : (rawM tw μ k q').isSome = true) :
    ∃ s, (s, CSSTower.Op.prep q') ∈ (lev tw x k).1.prog ∧
      ((lev tw x k).2 s).1.isSome = true := by
  by_cases hq : ∃ q, rawL tw x k q = q'
  · obtain ⟨q, rfl⟩ := hq
    rw [rawM, (rawL_injective k).extend_apply] at h
    obtain ⟨l, hl, ha⟩ := hμ q h
    exact exists_raw hl ha k
  · rw [rawM, Function.extend_apply' _ _ _ hq] at h
    exact absurd h (by simp)

variable [Fintype Out] [DecidableEq Out]

section Real

variable (hp : PlacedA tw x.1 x.2) (hf : Free x.1.prog x.1.basis (tags x.2) fr)
  (hb : ∀ κ l, fr l = false → bas κ l = x.1.basis l)
  (ha : ∀ κ l q, (l, CSSTower.Op.prep q) ∈ x.1.prog → (x.2 l).1.isSome = true → bas κ l = false)
  (hμ : ∀ q, (μ q).isSome = true →
    ∃ l, (l, CSSTower.Op.prep q) ∈ x.1.prog ∧ (x.2 l).1.isSome = true)
  (hμρ : ρ = vecMulVec (magSt μ) (star (magSt μ))) (h2 : 2 ≤ x.1.prog.length) (k : ℕ)

variable (tw fr μ hc hρ) in
/-- **The level `k` on the grid**: the placed circuit with its magic states, with the bases and the
readout of the decoded record. -/
noncomputable def levU : KSpec magicAlphabet Out :=
  kitU (lev tw x k).1 (lev tw x k).2 (rawM tw μ k)
    (fun r => (gl tw fr hc hρ k).basK ((gl tw fr hc hρ k).dec r))
    (fun r => x.1.readout ((gl tw fr hc hρ k).dec r)) (hp.lev k).2.1 (two_le_length_lev h2 k)

omit [Fintype Out] in
include hf hb ha hμ hμρ in
/-- The outcome distribution of a pattern of Pauli faults on the grid is that on the level. -/
theorem out_levU (F : (lev tw x k).1.L → Fault)
    (Φ : Finset (Fin ((lev tw x k).1.prog.length - 2 + 2)))
    (hF : ∀ j ∉ Φ, F ((lev tw x k).1.prog[j.val]'(lt_length (two_le_length_lev h2 k) j)).1 = 0)
    (o : Out) :
    (faultRealU (rawM tw μ k) (fun r => (gl tw fr hc hρ k).basK ((gl tw fr hc hρ k).dec r))
      (fun r => x.1.readout ((gl tw fr hc hρ k).dec r)) (hp.lev k).2.1 (two_le_length_lev h2 k)
      F Φ hF).toViewRealization.out o = (gl tw fr hc hρ k).physLaw F o := by
  have hg := ugood_gl (tw := tw) (hc := hc) (hρ := hρ) hf hb k
  have hc' := BS5Tower.ULevel.causal_dec hg
  have hf' := hf.lev (tw := tw) k
  have hb' : ∀ r s, frL tw x fr k s = false ∨
      bas ((gl tw fr hc hρ k).dec r) (ownL tw x k s) = false →
      (gl tw fr hc hρ k).basK ((gl tw fr hc hρ k).dec r) s = (lev tw x k).1.basis s := by
    intro r s h
    change (if bas _ (ownL tw x k s) then freeB _ _ s else _) = _
    split_ifs with h1
    · rw [freeB, h.resolve_right (by simp [h1]), Bool.or_false]
    · rfl
  have ha' : ∀ r s q, (s, CSSTower.Op.prep q) ∈ (lev tw x k).1.prog →
      ((lev tw x k).2 s).1.isSome = true → bas ((gl tw fr hc hρ k).dec r) (ownL tw x k s) = false :=
    fun r s q hs h => by
      obtain ⟨q₀, -, h3, h4⟩ := raw_own hs h
      exact ha _ _ _ h3 h4
  refine (out_faultRealU (rk := fun s => rk (ownL tw x k s)) ⟨hc'.sorted, hc'.bas⟩ (hp.lev k).1
    (fun r s op hs hm _ => hb' r s ?_) (rawM_arrives hμ k) (fun r s q hs h => ?_) o).trans ?_
  · cases hfr : frL tw x fr k s with
    | false => exact .inl rfl
    | true =>
      refine .inr ?_
      rcases ((hf' s op hs).1 hfr).2 with ⟨q, hq⟩ | h
      · exact absurd hq (hm q)
      · cases op with
        | prep q => exact ha' r s q hs h
        | _ => simp [arrives] at h
  · rw [hb' r s (.inr (ha' r s q hs h))]
    exact ((hf' s _ hs).1 ((hf' s _ hs).2 h)).1
  · have h5 : CSSInput.loadM (rawL tw x k) ρ =
        vecMulVec (magSt (rawM tw μ k)) (star (magSt (rawM tw μ k))) := by
      rw [hμρ]
      exact loadM_magSt (rawL_injective k) μ
    exact Finset.sum_congr rfl fun r _ => congrArg (fun M =>
      if x.1.readout ((gl tw fr hc hρ k).dec r) = o then CSSInput.recDistI
        ((gl tw fr hc hρ k).slice ((gl tw fr hc hρ k).dec r)) M F r else 0) h5.symm

include hf hb ha hμ hμρ in
/-- **The noisy level is realized in the noisy circuit on the grid**, location by location. -/
theorem realizedAlong_levU : (BS5Tower.pnoisy (gl tw fr hc hρ k)
      (ugood_gl hf hb k)).RealizedAlong
    ((levU tw fr hc hρ μ hp h2 k).circ.cm.noisyViewAny (levU tw fr hc hρ μ hp h2 k).circ.blk)
      (locEquiv (two_le_length_lev h2 k)).toEmbedding ∅ := by
  rintro Φ ⟨F, hF⟩
  have hF' : ∀ j ∉ Φ.map (locEquiv (two_le_length_lev h2 k)).toEmbedding,
      F ((lev tw x k).1.prog[j.val]'(lt_length (two_le_length_lev h2 k) j)).1 = 0 := fun j hj =>
    hF _ fun h => hj (mem_map.mpr ⟨_, h, locEquiv_apply (two_le_length_lev h2 k) j⟩)
  exact ⟨_, ⟨Unit, faultRealU _ _ _ (hp.lev k).2.1 (two_le_length_lev h2 k) F _ hF'⟩,
    subset_union_right, funext fun o => out_levU hp hf hb ha hμ hμρ h2 k F _ hF' o⟩

include hf hb ha hμ hμρ in
/-- The circuit on the grid has the ideal outcome distribution of the level. -/
theorem ideal_levU : (levU tw fr hc hρ μ hp h2 k).circ.cm.ideal =
    (BS5Tower.pnoisy (gl tw fr hc hρ k) (ugood_gl hf hb k)).ideal := by
  have h := (faultRealU (rawM tw μ k)
    (fun r => (gl tw fr hc hρ k).basK ((gl tw fr hc hρ k).dec r))
    (fun r => x.1.readout ((gl tw fr hc hρ k).dec r)) (hp.lev k).2.1 (two_le_length_lev h2 k)
    0 ∅ fun _ _ => rfl).toViewRealization |>.out_eq_ideal_of_empty
  exact h.symm.trans (funext fun o => out_levU hp hf hb ha hμ hμρ h2 k 0 _ (fun _ _ => rfl) o)

include hp hf hb ha hμ hμρ h2 in
/-- **Every level of the simulation of a circuit with arriving magic states and feed-forward is a
noisy circuit on the square grid in time steps** (Gottesman, Definition 10.1, Section 15.2.2): the
level `k` is a circuit over the gate alphabet of the CSS circuits, the preparations of `|Y⟩` and
`|A⟩` and the exchange of two qubits, whose measurement bases are chosen on outcomes of earlier time
steps, with gates between neighbours, a location on every system in use in every time step and one
system in use at every site at a time. Its locations are those of the level `k`, a pattern of Pauli
faults is a pattern of completely positive maps on the systems of the same locations with the same
outcome distribution, and the ideal circuits have the same outcome distribution. -/
theorem gl_onGridInTime (ht : x.1.prog.Pairwise fun y z => (x.2 y.1).2.1 ≤ (x.2 z.1).2.1)
    (hd : ∀ κ κ' l, (∀ l', (x.2 l').2.1 + 2 ≤ (x.2 l).2.1 → κ l' = κ' l') →
      bas κ l = bas κ' l) :
    ∃ (s : KSpec magicAlphabet Out) (e : (lev tw x k).1.L ≃ Fin (s.n + 2)), s.OnGridInTime ∧
      (BS5Tower.pnoisy (gl tw fr hc hρ k) (ugood_gl hf hb k)).RealizedAlong
        (s.circ.cm.noisyViewAny s.circ.blk) e.toEmbedding ∅ ∧
      s.circ.cm.ideal = (BS5Tower.pnoisy (gl tw fr hc hρ k) (ugood_gl hf hb k)).ideal := by
  have hc' := BS5Tower.ULevel.causal_dec (ugood_gl (tw := tw) (hc := hc) (hρ := hρ) hf hb k)
  exact ⟨levU tw fr hc hρ μ hp h2 k, locEquiv (two_le_length_lev h2 k),
    kitU_onGridInTime (hp.lev k).2.2.1 (rk := fun s => rk (ownL tw x k s)) ⟨hc'.sorted, hc'.bas⟩
      (basK_time hf hb ht hd k), realizedAlong_levU hp hf hb ha hμ hμρ h2 k,
    ideal_levU hp hf hb ha hμ hμρ h2 k⟩

include hp hf hb ha hμ hμρ h2 in
/-- **Every level on two lines is a noisy circuit on two rows of the square grid in time steps**
(Gottesman, Section 15.2.2): the statement `AGP.Grid.gl_onGridInTime` with the sites of all
locations in the rows `0` and `1`. -/
theorem gl_onLines (htw : tw = true)
    (ht : x.1.prog.Pairwise fun y z => (x.2 y.1).2.1 ≤ (x.2 z.1).2.1)
    (hd : ∀ κ κ' l, (∀ l', (x.2 l').2.1 + 2 ≤ (x.2 l).2.1 → κ l' = κ' l') →
      bas κ l = bas κ' l) :
    ∃ (s : KSpec magicAlphabet Out) (e : (lev tw x k).1.L ≃ Fin (s.n + 2))
      (site : s.B → ℕ × ℕ) (τ : Fin (s.n + 2) → ℕ),
      s.circ.prog.IsSched id τ ∧ s.circ.prog.IsFull τ ∧
      (∀ x y q, s.circ.prog.InUse τ x q → s.circ.prog.InUse τ y q → site x = site y → x = y) ∧
      (∀ i c c', c ≠ c' →
        Geometry.GridAdj (site (s.circ.prog.pos i c)) (site (s.circ.prog.pos i c'))) ∧
      (∀ i c, (site (s.circ.prog.pos i c)).2 < 2) ∧
      (BS5Tower.pnoisy (gl tw fr hc hρ k) (ugood_gl hf hb k)).RealizedAlong
        (s.circ.cm.noisyViewAny s.circ.blk) e.toEmbedding ∅ ∧
      s.circ.cm.ideal = (BS5Tower.pnoisy (gl tw fr hc hρ k) (ugood_gl hf hb k)).ideal := by
  have hc' := BS5Tower.ULevel.causal_dec (ugood_gl (tw := tw) (hc := hc) (hρ := hρ) hf hb k)
  have h3 := hp.lev k
  have h4 := two_le_length_lev (tw := tw) h2 k
  obtain ⟨site, h5, h6, h7⟩ := exists_site_of_blk (hw := h3.2.1) (h2 := h4)
    (mem_blk_kitU (μ := rawM tw μ k)
      (bas := fun r => (gl tw fr hc hρ k).basK ((gl tw fr hc hρ k).dec r))
      (ro := fun r => x.1.readout ((gl tw fr hc hρ k).dec r))) h3.2.2.1
  exact ⟨levU tw fr hc hρ μ hp h2 k, locEquiv h4, site, timeOf _ h4,
    isSched_kitU (rk := fun s => rk (ownL tw x k s)) ⟨hc'.sorted, hc'.bas⟩
      (basK_time hf hb ht hd k), isFull_of_blk (hw := h3.2.1) mem_blk_kitU, h5, h6,
    fun i c => h7 (h3.2.2.2 htw) i _ (mem_map_of_mem _ (mem_univ c)),
    realizedAlong_levU hp hf hb ha hμ hμρ h2 k, ideal_levU hp hf hb ha hμ hμρ h2 k⟩

end Real

end Bases

end Levels

end Grid

end AGP

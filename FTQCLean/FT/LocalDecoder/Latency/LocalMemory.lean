/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.ToricAutomaton
import FTQCLean.Binary.UnionFind.AutomatonRule
import FTQCLean.FT.LocalDecoder.Automata.Pipeline

/-!
# A quantum memory with a local decoder in real time

The point syndromes of the toric code on `(ℤ/L)^D` with noisy measurements (phenomenological
noise). In each of the rounds `s = 0, …, T` errors occur on the edges, then every vertex is
measured; the outcome is flipped by a measurement error, except in the last round, which stands for
the final readout. `outcome z s x` is the outcome for the faults `z`.

The decoder `machine D L T R` is a cellular automaton on the `D`-dimensional lattice itself:

* it takes one outcome per site and round, makes one update per round, and reads adjacent sites only
  (it is a `Pipeline.StreamMachine`), so its input rate is constant and no backlog can arise;
* a site has at most `2 (2^(8D+13) N²)^(3(A+1))` states, `N = (T+1) L^D`, `A = (3R+5)(3R+1)`,
  that is `O(R² log N)` bits (`card_site_le`);
* the correction for the errors of the round `s` is read from the sites in the round `s + 2A`, with
  only the outcomes up to this round (`correction_congr`).

**Main theorem** (`prob_memory_fail_le`). For every local stochastic noise of rate `p ≤ q^6` on data
and measurements, with `r = 8 e (D+1) q ≤ 1/2`, the state after `T + 1` rounds and all corrections
has a syndrome or a logical error with probability at most `(T+1) L^D (r^L + r^(R+1))`.

With `R` of order `log ((T+1) L^D / δ)` this is at most `δ + (T+1) L^D exp(-Ω(L))`, with latency and
memory polylogarithmic in `T L / δ`; an explicit form is `prob_memory_fail_log_le` in
`FTQCLean/FT/LocalDecoder/Latency/LocalMemoryWindow.lean`. With `R = L` it is
`(T+1) L^D exp(-Ω(L))`, with latency `O(L²)` rounds.

## The model

The classical processors are noiseless, have a common clock and know their coordinates and `T`; the
identity numbers of the space-time vertices use both. In each round a site carries out `A + 1`
updates of constant size, one for each step of the automaton. Corrections are kept in software (a
Pauli frame) and are not applied to the qubits. The initial state has no syndrome.

## Comparison with the sources

E. Lake, *Local active error correction from simulated confinement*, arXiv:2510.08056, theorem on
the "existence of a threshold", and N. Selub, A. Bhardwaj and E. Lake, arXiv:2609.11457, theorem on
the "stretched-exponential lifetime", have a real-time local decoder with failure per round
`exp(-c L^β)` for some `β > 0`. Here the exponent of `L` is `1`. Their decoders are better in
other respects: they need fewer bits per site (`polylog L`, and `polyloglog L` in the second paper)
for their failure bound, while here a failure probability `exp(-Ω(L))` needs `R` of order `L` and so
a number of bits polynomial in `L`; those of the second paper are invariant under translations; and
they correct the qubits during the computation. Pipelined hardware for the
union-find decoder is standard engineering, compare arXiv:2406.01701 and arXiv:2611.33665; the
bounds proved here are not in these sources.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Memory

open Torus Pipeline ClusterAutomaton

/-- The sites. -/
abbrev Site (D L : ℕ) : Type := Fin D → ZMod L

/-- The vertices of the space-time graph: a site and a round. -/
abbrev Vert (D L T : ℕ) : Type := Site D L × Fin (T + 1)

/-- The faults: an error on an edge in a round, or a wrong outcome in a round before the last. -/
abbrev Fault (D L T : ℕ) : Type := ((Site D L × Fin D) × Fin (T + 1)) ⊕ (Site D L × Fin T)

variable {D L T : ℕ}

/-- The ends of a fault in the space-time graph. -/
def stEnds : Fault D L T → Vert D L T × Vert D L T
  | .inl (e, s) => (((ends e).1, s), ((ends e).2, s))
  | .inr (x, s) => ((x, s.castSucc), (x, s.succ))

/-- There are no open vertices. -/
abbrev stOpen (_ : Vert D L T) : Prop := False

/-- The errors on the edges in the round `s`. -/
def dataErr (z : Fault D L T → F2) (s : Fin (T + 1)) : Site D L × Fin D → F2 :=
  fun e => z (.inl (e, s))

/-- The product of the errors of the rounds `0, …, s`. -/
def accum (z : Fault D L T → F2) (s : ℕ) : Site D L × Fin D → F2 :=
  ∑ s' ∈ univ.filter (fun s' : Fin (T + 1) => (s' : ℕ) ≤ s), dataErr z s'

variable [NeZero L]

/-- **The measured outcomes**: the syndrome of the accumulated errors, flipped by the measurement
error in all rounds but the last. After the last round there is no input. -/
def outcome (z : Fault D L T → F2) (s : ℕ) (x : Site D L) : F2 :=
  if s ≤ T then
    relBd ends noOpen (accum z s) x + if h : s < T then z (.inr (x, ⟨s, h⟩)) else 0
  else 0

/-! ### The syndrome of the space-time graph -/

theorem relBd_st (w : Fault D L T → F2) (x : Site D L) (s : Fin (T + 1)) :
    relBd stEnds stOpen w (x, s) = relBd ends noOpen (dataErr w s) x +
      ∑ s' : Fin T, w (.inr (x, s')) *
        ((if s'.castSucc = s then 1 else 0) + if s'.succ = s then 1 else 0) := by
  rw [relBd_eq_ite, ite_eq_right not_false, bd_apply, Fintype.sum_sum_type]
  congr 1
  · rw [relBd_eq_ite, ite_eq_right not_false, bd_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_eq_single_of_mem s (mem_univ _) fun s' _ hs => ?_]
    · simp [stEnds, dataErr, EndpointPairing.mark, Pi.single_apply, Prod.ext_iff]
    · simp [stEnds, EndpointPairing.mark, Prod.ext_iff, Ne.symm hs]
  · rw [Fintype.sum_prod_type, sum_eq_single_of_mem x (mem_univ _) fun y _ hy => ?_]
    · refine sum_congr rfl fun s' _ => ?_
      simp [stEnds, EndpointPairing.mark, Pi.single_apply, Prod.ext_iff, eq_comm]
    · refine sum_eq_zero fun s' _ => ?_
      simp [stEnds, EndpointPairing.mark, Prod.ext_iff, Ne.symm hy]

/-- **The syndrome of the faults on the space-time graph is the change of the outcomes.** -/
theorem relBd_eq_outcome (z : Fault D L T → F2) (x : Site D L) (s : Fin (T + 1)) :
    relBd stEnds stOpen z (x, s) =
      outcome z s x + if (s : ℕ) = 0 then 0 else outcome z (s - 1) x := by
  have hs : (s : ℕ) ≤ T := Nat.lt_succ_iff.1 s.isLt
  -- the two measurement errors
  have h1 : ∑ s' : Fin T, z (.inr (x, s')) *
      ((if s'.castSucc = s then 1 else 0) + if s'.succ = s then 1 else 0) =
      (if h : (s : ℕ) < T then z (.inr (x, ⟨s, h⟩)) else 0) +
        if h : (s : ℕ) = 0 then 0 else z (.inr (x, ⟨s - 1, by omega⟩)) := by
    simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
    congr 1
    · split_ifs with h
      · refine (sum_eq_single_of_mem (⟨s, h⟩ : Fin T) (mem_univ _) fun s' _ hs' => ?_).trans ?_
        · exact ite_eq_right fun h' => hs' (Fin.ext (congrArg Fin.val h' : (s' : ℕ) = s))
        · exact ite_eq_left (Fin.ext rfl)
      · refine sum_eq_zero fun s' _ => ite_eq_right fun h' => h ?_
        have := congrArg Fin.val h'
        simp only [Fin.val_castSucc] at this
        omega
    · split_ifs with h
      · refine sum_eq_zero fun s' _ => ite_eq_right fun h' => ?_
        have := congrArg Fin.val h'
        simp only [Fin.val_succ] at this
        omega
      · refine (sum_eq_single_of_mem ⟨s - 1, by omega⟩ (mem_univ _) fun s' _ hs' =>
          ite_eq_right fun h' => hs' (Fin.ext ?_)).trans ?_
        · have := congrArg Fin.val h'
          simp only [Fin.val_succ] at this
          simp only; omega
        · refine ite_eq_left (Fin.ext ?_)
          simp only [Fin.val_succ]; omega
  rw [relBd_st, h1]
  unfold outcome
  rw [ite_eq_left hs]
  by_cases h0 : (s : ℕ) = 0
  · have h2 : accum z s = dataErr z s := by
      unfold accum
      refine sum_eq_single_of_mem s (by simp) fun s' h' hne => absurd (Fin.ext ?_) hne
      have := (mem_filter.1 h').2
      omega
    rw [dite_eq_left h0, ite_eq_left h0, h2, add_zero, add_zero]
  · have hlt : (s : ℕ) - 1 < T := by omega
    have h2 : accum z s = accum z (s - 1) + dataErr z s := by
      unfold accum
      rw [show (univ.filter fun s' : Fin (T + 1) => (s' : ℕ) ≤ s) =
        insert s (univ.filter fun s' : Fin (T + 1) => (s' : ℕ) ≤ s - 1) by
          ext s'
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          omega, sum_insert (fun h' => by have := (mem_filter.1 h').2; omega), add_comm]
    rw [dite_eq_right h0, ite_eq_right h0, ite_eq_left hlt.le, dite_eq_left hlt, h2,
      map_add, Pi.add_apply]
    generalize relBd ends noOpen (accum z (s - 1)) x = a
    generalize relBd ends noOpen (dataErr z s) x = b
    generalize (if h : (s : ℕ) < T then z (.inr (x, ⟨s, h⟩)) else 0) = c
    generalize z (.inr (x, ⟨(s : ℕ) - 1, _⟩)) = d
    revert a b c d
    decide

/-! ### From space-time to space -/

/-- The product of the errors on an edge over all rounds. -/
def proj (D L T : ℕ) : (Fault D L T → F2) →ₗ[F2] (Site D L × Fin D → F2) where
  toFun w e := ∑ s : Fin (T + 1), w (.inl (e, s))
  map_add' a b := by funext e; simp [sum_add_distrib]
  map_smul' a b := by funext e; simp [mul_sum]

theorem relBd_proj (w : Fault D L T → F2) (x : Site D L) :
    relBd ends noOpen (proj D L T w) x = ∑ s : Fin (T + 1), relBd stEnds stOpen w (x, s) := by
  have h1 : proj D L T w = ∑ s : Fin (T + 1), dataErr w s := by
    funext e; simp [proj, dataErr]
  simp only [relBd_st, sum_add_distrib]
  rw [h1, map_sum, Finset.sum_apply, sum_comm]
  symm
  convert add_zero _
  refine sum_eq_zero fun s' _ => ?_
  rw [← mul_sum, sum_add_distrib]
  simp [F2.add_self]

omit [NeZero L] in
theorem accum_last (z : Fault D L T → F2) : accum z T = proj D L T z := by
  funext e
  simp only [accum, proj, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, dataErr]
  refine sum_congr ?_ fun _ _ => rfl
  ext s
  simp [Nat.lt_succ_iff.1 s.isLt]

/-- The vectors on the space-time graph without winding in the space directions. -/
def stNoWinding (D L T : ℕ) [NeZero L] : Submodule F2 (Fault D L T → F2) :=
  (noWinding D L).comap (proj D L T)

/-- **The distance**: a space-time cycle of weight less than `L` has no winding. -/
theorem mem_stNoWinding {w : Fault D L T → F2} (hw : relBd stEnds stOpen w = 0)
    (hL : #(univ.filter (w · ≠ 0)) < L) : w ∈ stNoWinding D L T := by
  refine mem_noWinding (funext fun x => ?_) (lt_of_le_of_lt ?_ hL)
  · rw [relBd_proj]; simp [hw]
  · let f : Fault D L T → Option (Site D L × Fin D) := Sum.elim (fun g => some g.1) fun _ => none
    calc #(univ.filter (proj D L T w · ≠ 0))
        = #((univ.filter (proj D L T w · ≠ 0)).map ⟨some, Option.some_injective _⟩) :=
          (card_map _).symm
      _ ≤ #((univ.filter (w · ≠ 0)).image f) := by
          refine card_le_card fun o ho => ?_
          obtain ⟨e, he, rfl⟩ := mem_map.1 ho
          have he' : ∑ s : Fin (T + 1), w (.inl (e, s)) ≠ 0 := (mem_filter.1 he).2
          obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero he'
          exact mem_image.2 ⟨.inl (e, s), mem_filter.2 ⟨mem_univ _, hs⟩, rfl⟩
      _ ≤ _ := card_image_le

/-! ### Ports and degree -/

/-- The directions at a vertex: the edges in the space directions, and those to the next (`true`)
and the previous (`false`) round. -/
abbrev Port (D : ℕ) : Type := (Fin D × Bool) ⊕ Bool

/-- The half-edge at a vertex in a direction. Missing directions in the first and the last round
repeat the first one. -/
def port (hD : 0 < D) (v : Vert D L T) : Port D → Fault D L T × Bool
  | .inl (i, false) => (.inl ((v.1, i), v.2), false)
  | .inl (i, true) => (.inl ((v.1 - Pi.single i 1, i), v.2), true)
  | .inr true => if h : (v.2 : ℕ) < T then (.inr (v.1, ⟨v.2, h⟩), false)
      else (.inl ((v.1, ⟨0, hD⟩), v.2), false)
  | .inr false => if h : (v.2 : ℕ) = 0 then (.inl ((v.1, ⟨0, hD⟩), v.2), false)
      else (.inr (v.1, ⟨v.2 - 1, by omega⟩), true)

omit [NeZero L] in
theorem endOf_port (hD : 0 < D) (v : Vert D L T) (p : Port D) :
    endOf stEnds (port hD v p) = v := by
  obtain ⟨x, s⟩ := v
  rcases p with ⟨i, b⟩ | b
  · cases b <;> simp [port, endOf, stEnds, ends]
  · cases b
    · simp only [port]
      split_ifs with h
      · simp [endOf, stEnds, ends]
      · refine Prod.ext rfl (Fin.ext ?_)
        simp only [endOf, stEnds, ite_true, Fin.val_succ]; omega
    · simp only [port]
      split_ifs with h
      · exact Prod.ext rfl (Fin.ext rfl)
      · simp [endOf, stEnds, ends]

omit [NeZero L] in
theorem exists_port (hD : 0 < D) (v : Vert D L T) (h : Fault D L T × Bool)
    (hh : endOf stEnds h = v) : ∃ p, port hD v p = h := by
  subst hh
  obtain ⟨(⟨⟨x, i⟩, s⟩ | ⟨x, s⟩), b⟩ := h <;> cases b
  · exact ⟨.inl (i, false), rfl⟩
  · exact ⟨.inl (i, true), by simp [port, endOf, stEnds, ends]⟩
  · refine ⟨.inr true, ?_⟩
    have : ((endOf (stEnds (D := D) (L := L) (T := T)) (.inr (x, s), false)).2 : ℕ) < T := s.isLt
    simp only [port, dite_eq_left this]
    rfl
  · refine ⟨.inr false, ?_⟩
    have : ¬ ((endOf (stEnds (D := D) (L := L) (T := T)) (.inr (x, s), true)).2 : ℕ) = 0 :=
      Nat.succ_ne_zero _
    simp only [port, dite_eq_right this]
    rfl

open Classical in
theorem st_card_neighbor_le (hD : 0 < D) (e : Fault D L T) :
    #((edgeGraph (stEnds (D := D) (L := L) (T := T)) stOpen).neighborFinset e) ≤ 4 * (D + 1) := by
  have hsub : (edgeGraph (stEnds (D := D) (L := L) (T := T)) stOpen).neighborFinset e ⊆
      (univ : Finset (Bool × Port D)).image fun a => (port hD (endOf stEnds (e, a.1)) a.2).1 := by
    intro f hf
    rw [SimpleGraph.mem_neighborFinset] at hf
    obtain ⟨-, w, -, h1, h2⟩ := hf
    obtain ⟨b, hb⟩ : ∃ b, endOf stEnds (e, b) = w := by
      rcases h1 with h1 | h1
      · exact ⟨false, h1⟩
      · exact ⟨true, h1⟩
    obtain ⟨c, hc⟩ : ∃ c, endOf stEnds (f, c) = w := by
      rcases h2 with h2 | h2
      · exact ⟨false, h2⟩
      · exact ⟨true, h2⟩
    obtain ⟨p, hp⟩ := exists_port hD w (f, c) hc
    exact mem_image.2 ⟨(b, p), mem_univ _, by simp only [hb, hp]⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool,
    Fintype.card_fin]
  omega

/-! ### The machine -/

/-- Adjacent sites. -/
def SiteAdj (x x' : Site D L) : Prop := ∃ i, x' = x + Pi.single i 1 ∨ x = x' + Pi.single i 1

/-- The identity numbers of the space-time vertices. -/
noncomputable def stNumber (v : Vert D L T) : ℕ := Fintype.equivFin _ v

theorem stNumber_injective : Function.Injective (stNumber (D := D) (L := L) (T := T)) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

/-- The syndrome on the space-time graph, from the syndromes of the layers. -/
def stSyn (T : ℕ) (d : ℕ → Site D L → F2) (v : Vert D L T) : F2 := d v.2 v.1

/-- The automaton on the space-time graph. -/
noncomputable def stRun (T R : ℕ) (d : ℕ → Site D L → F2) (n : ℕ) :
    Automaton.Machine (Vert D L T) (Fault D L T) :=
  Automaton.run stEnds stOpen stNumber (stSyn T d) ∅ R (3 * R) n

/-- The states of the automaton, as finite codes. -/
noncomputable def stCode (hD : 0 < D) (T R : ℕ) (d : ℕ → Site D L → F2) (n : ℕ) (x : Site D L)
    (s : ℕ) : Automaton.Code (Fintype.card (Vert D L T)) (Port D) :=
  Automaton.code (port hD) (stSyn T d) (stRun T R d n) (x, Fin.ofNat (T + 1) s)

/-- The initial codes. -/
noncomputable def stCode₀ (hD : 0 < D) (T : ℕ) (x : Site D L) (s : ℕ) (a : F2) :
    Automaton.Code (Fintype.card (Vert D L T)) (Port D) :=
  Automaton.code (port hD) (fun _ => a) (Automaton.init stOpen stNumber ∅)
    (x, Fin.ofNat (T + 1) s)

theorem stCode_localRule (hD : 0 < D) (T R : ℕ) :
    LocalRule SiteAdj T (stCode (L := L) hD T R) (stCode₀ hD T) where
  zero d x s hs := by
    unfold stCode stCode₀ Automaton.code
    refine Prod.ext ?_ rfl
    simp only [stSyn, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hs)]
  succ d d' n x s hs h := by
    have hval : ((Fin.ofNat (T + 1) s : Fin (T + 1)) : ℕ) = s :=
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hs)
    refine Automaton.code_run_succ (fun v => (Fintype.equivFin _ v).isLt) (endOf_port hD)
      (exists_port hD) R (3 * R) n (h x s (Or.inl rfl) hs (by omega) (by omega)) fun g hg => ?_
    -- the neighbour in the direction of `g`
    obtain ⟨x', s', hx', hs', h1, h2, heq⟩ : ∃ x' s', (x' = x ∨ SiteAdj x x') ∧ s' ≤ T ∧
        s' ≤ s + 1 ∧ s ≤ s' + 1 ∧ endOf stEnds (mirror g) = (x', Fin.ofNat (T + 1) s') := by
      have hof : ∀ t : Fin (T + 1), Fin.ofNat (T + 1) (t : ℕ) = t := fun t =>
        Fin.ext (Nat.mod_eq_of_lt t.isLt)
      obtain ⟨(⟨⟨y, i⟩, t⟩ | ⟨y, t⟩), b⟩ := g <;> cases b <;>
        obtain ⟨hy, ht⟩ := Prod.ext_iff.1 hg <;> have ht' := congrArg Fin.val ht <;>
        rw [hval] at ht' <;>
        simp only [endOf, stEnds, ends, mirror, Bool.not_false, Bool.not_true, ite_true,
          Bool.false_eq_true, ite_false, Fin.val_castSucc, Fin.val_succ] at hy ht' ⊢
      · exact ⟨_, t, Or.inr ⟨i, Or.inl (by rw [← hy])⟩, by omega, by omega, by omega,
          by rw [hof]⟩
      · exact ⟨_, t, Or.inr ⟨i, Or.inr hy.symm⟩, by omega, by omega, by omega, by rw [hof]⟩
      · refine ⟨_, t + 1, Or.inl hy, by omega, by omega, by omega, Prod.ext rfl (Fin.ext ?_)⟩
        simp [Nat.mod_eq_of_lt (show (t : ℕ) + 1 < T + 1 by omega)]
      · refine ⟨_, t, Or.inl hy, by omega, by omega, by omega, Prod.ext rfl (Fin.ext ?_)⟩
        simp
    rw [heq]
    exact h x' s' hx' hs' h1 h2

/-- The number of steps of the automaton. -/
def steps (R : ℕ) : ℕ := Automaton.len R (3 * R)

/-- The state of a site: three codes for each step, and the last outcome. -/
abbrev SiteState (D L T R : ℕ) [NeZero L] : Type :=
  (Fin 3 → Fin (steps R + 1) → Option (Automaton.Code (Fintype.card (Vert D L T)) (Port D))) × F2

/-- **The real-time decoder**: the pipelined automaton, applied to the changes of the outcomes. -/
noncomputable def machine (hD : 0 < D) (L T R : ℕ) [NeZero L] :
    StreamMachine (Site D L) F2 (SiteState D L T R) SiteAdj :=
  let M := pipeline SiteAdj T (stCode (L := L) hD T R) (stCode₀ hD T) (steps R)
  { init := fun x => (M.init x, 0)
    next := fun t x a β => (M.next t x (a + (β x).2) fun x' => (β x').1, a)
    next_congr := fun t x a β β' h0 h => by
      rw [h0]
      exact Prod.ext (M.next_congr t x _ _ _ (congrArg Prod.fst h0)
        fun x' hx => congrArg Prod.fst (h x' hx)) rfl }

/-- The correction of the errors on the edge `(x, i)` in the round `s`: the bit of the site `x`
after the round `s + 2A` was processed. -/
noncomputable def correction (hD : 0 < D) (L T R : ℕ) [NeZero L] (m : ℕ → Site D L → F2) (s : ℕ)
    (e : Site D L × Fin D) : F2 :=
  match ((machine hD L T R).run m (s + 2 * steps R + 1) e.1).1 0 (Fin.last _) with
  | some c => c.2.2.2.2.2.2 (.inl (e.2, false))
  | none => 0

/-- **Causality**: the correction for the round `s` uses only the outcomes of the rounds up to
`s + 2A`. -/
theorem correction_congr (hD : 0 < D) (R : ℕ) {m m' : ℕ → Site D L → F2} {s : ℕ}
    (h : ∀ t ≤ s + 2 * steps R, m t = m' t) :
    correction hD L T R m s = correction hD L T R m' s := by
  funext e
  unfold correction
  rw [(machine hD L T R).run_congr fun t ht => h t (by omega)]

/-- The changes of the outcomes. -/
def change (m : ℕ → Site D L → F2) (t : ℕ) (x : Site D L) : F2 :=
  m t x + if t = 0 then 0 else m (t - 1) x

theorem machine_run (hD : 0 < D) (T R : ℕ) (m : ℕ → Site D L → F2) (t : ℕ) (x : Site D L) :
    (machine hD L T R).run m t x =
      ((pipeline SiteAdj T (stCode (L := L) hD T R) (stCode₀ hD T) (steps R)).run (change m) t x,
        if t = 0 then 0 else m (t - 1) x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    change ((pipeline SiteAdj T (stCode (L := L) hD T R) (stCode₀ hD T) (steps R)).next t x
      (m t x + ((machine hD L T R).run m t x).2) (fun x' => ((machine hD L T R).run m t x').1),
        m t x) = _
    simp only [ih]
    rfl

/-- **The real-time decoder returns the output of the automaton on the whole space-time graph.** -/
theorem correction_eq (hD : 0 < D) (T R : ℕ) (m : ℕ → Site D L → F2) (s : Fin (T + 1))
    (e : Site D L × Fin D) :
    correction hD L T R m s e = (stRun T R (change m) (steps R)).out (.inl (e, s)) := by
  unfold correction
  rw [machine_run]
  dsimp only
  rw [pipeline_read (stCode_localRule hD T R) _ _ (Nat.lt_succ_iff.1 s.isLt)]
  have hs : Fin.ofNat (T + 1) (s : ℕ) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
  simp only [stCode, Automaton.code, port, hs]

/-! ### The failure probability -/

/-- **The memory fails** for the faults `z` if after the last round the errors times all corrections
have a syndrome or wind around the torus. -/
def Fails (hD : 0 < D) (L T R : ℕ) [NeZero L] (z : Fault D L T → F2) : Prop :=
  ¬ (relBd ends noOpen
      (accum z T + ∑ s : Fin (T + 1), correction hD L T R (outcome z) s) = 0 ∧
    accum z T + ∑ s : Fin (T + 1), correction hD L T R (outcome z) s ∈ noWinding D L)

theorem stSyn_change (z : Fault D L T → F2) :
    stSyn T (change (outcome z)) = relBd stEnds stOpen z := by
  funext ⟨x, s⟩
  rw [relBd_eq_outcome]
  rfl

/-- If the corrections are those of the union-find decoder and it is successful, the residual error
has no syndrome and no winding. -/
theorem residual_of_eq {z : Fault D L T → F2} {c : Fin (T + 1) → Site D L × Fin D → F2}
    (h1 : ∀ s e, c s e =
      Automaton.ufCorr stEnds stOpen stNumber (relBd stEnds stOpen z) ∅ (.inl (e, s)))
    (h2 : z + Automaton.ufCorr stEnds stOpen stNumber (relBd stEnds stOpen z) ∅ ∈
      stNoWinding D L T) :
    relBd ends noOpen (accum z T + ∑ s, c s) = 0 ∧ accum z T + ∑ s, c s ∈ noWinding D L := by
  set C := Automaton.ufCorr stEnds stOpen stNumber (relBd stEnds stOpen z) ∅ with hC
  have h3 : accum z T + ∑ s, c s = proj D L T (z + C) := by
    rw [accum_last, map_add]
    congr 1
    funext e
    rw [Finset.sum_apply]
    exact sum_congr rfl fun s _ => h1 s e
  have h4 : relBd stEnds stOpen C = relBd stEnds stOpen z := by
    rw [hC, ← Automaton.run_out_final stNumber_injective 0 0 le_rfl]
    exact Automaton.relBd_run_out stNumber_injective 0 0 le_rfl _ _
  refine ⟨?_, h3 ▸ h2⟩
  rw [h3]
  funext x
  rw [relBd_proj, map_add, h4, F2.vec_add_self]
  simp

/-- If the automaton returns the union-find correction and this is successful, so is the memory. -/
theorem not_fails (hD : 0 < D) {R : ℕ} {z : Fault D L T → F2}
    (h1 : (Automaton.run stEnds stOpen stNumber (relBd stEnds stOpen z) ∅ R (3 * R)
      (steps R)).out = Automaton.ufCorr stEnds stOpen stNumber (relBd stEnds stOpen z) ∅)
    (h2 : z + Automaton.ufCorr stEnds stOpen stNumber (relBd stEnds stOpen z) ∅ ∈
      stNoWinding D L T) : ¬ Fails hD L T R z :=
  not_not.2 (residual_of_eq (fun s e => by rw [correction_eq, stRun, stSyn_change, h1]) h2)

/-- The output after `A` steps is not that of the union-find decoder, for some faults in `Φ`. -/
def Late (D L T R : ℕ) [NeZero L] (Φ : Finset (Fault D L T)) : Prop :=
  ∃ z ε n, faults z ε ⊆ Φ ∧ Automaton.len R (3 * R) ≤ n ∧
    (Automaton.run stEnds stOpen stNumber (relBd stEnds stOpen z) ε R (3 * R) n).out ≠
      Automaton.ufCorr stEnds stOpen stNumber (relBd stEnds stOpen z) ε

/-- The union-find decoder fails for some faults in `Φ`. -/
def Wrong (D L T : ℕ) [NeZero L] (Φ : Finset (Fault D L T)) : Prop :=
  ∃ z ε n, faults z ε ⊆ Φ ∧ Automaton.len 0 0 + Automaton.len (Fintype.card (Vert D L T))
      (Fintype.card (Fault D L T × Bool)) ≤ n ∧
    z + (Automaton.run stEnds stOpen stNumber (relBd stEnds stOpen z) ε 0 0 n).out ∉
      stNoWinding D L T

theorem late_or_wrong (hD : 0 < D) {R : ℕ} {Φ : Finset (Fault D L T)}
    (h : Fails hD L T R (F2.indicator Φ)) : Late D L T R Φ ∨ Wrong D L T Φ := by
  have hf : faults (F2.indicator Φ) ∅ ⊆ Φ := fun e he => by
    by_contra h'
    have h2 : e ∉ univ.filter (F2.indicator Φ · ≠ 0) := by
      rw [mem_filter]; simp only [F2.indicator, ite_eq_right h']; simp
    exact h2 (by simpa only [faults, empty_union] using he)
  by_contra hno
  obtain ⟨h1, h2⟩ := not_or.1 hno
  refine not_fails hD ?_ ?_ h
  · by_contra hne
    exact h1 ⟨F2.indicator Φ, ∅, steps R, hf, le_rfl, hne⟩
  · by_contra hne
    refine h2 ⟨F2.indicator Φ, ∅, _, hf, le_rfl, ?_⟩
    rwa [Automaton.run_out_final stNumber_injective 0 0 le_rfl]

theorem card_fault_le (D L T : ℕ) [NeZero L] :
    (Fintype.card (Fault D L T) : ℝ) ≤ (T + 1) * (L : ℝ) ^ D * (D + 1) := by
  have : Fintype.card (Fault D L T) ≤ (T + 1) * L ^ D * (D + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    nlinarith [Nat.zero_le (L ^ D)]
  exact_mod_cast this

/-- The prefactor of the bounds for the space-time graph. -/
theorem prefactor_le (D L T : ℕ) [NeZero L] {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / 2) (k : ℕ) :
    (Fintype.card (Fault D L T) : ℝ) / (Real.exp 1 * ((4 * (D + 1) : ℕ) : ℝ)) * r ^ k / (1 - r) ≤
      (T + 1) * (L : ℝ) ^ D * r ^ k := by
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 := card_fault_le D L T
  have h2 : (Fintype.card (Fault D L T) : ℝ) / (Real.exp 1 * ((4 * (D + 1) : ℕ) : ℝ)) ≤
      (T + 1) * (L : ℝ) ^ D / 2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have h3 : (0 : ℝ) ≤ (T + 1) * (L : ℝ) ^ D * (D + 1) := by positivity
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  have h3 : (0 : ℝ) ≤ r ^ k := by positivity
  calc _ ≤ (T + 1) * (L : ℝ) ^ D / 2 * r ^ k := by gcongr
    _ = (T + 1) * (L : ℝ) ^ D * r ^ k * (1 / 2) := by ring
    _ ≤ _ := by gcongr; linarith

open Classical in
/-- **A quantum memory with a local real-time decoder.** Let the errors on the edges in the rounds
`0, …, T` and the wrong outcomes be local stochastic with rate `p ≤ q^6`, where
`r = 8 e (D+1) q ≤ 1/2`. With the corrections of `machine D L T R`, the residual error after the
last round has a syndrome or winds around the torus with probability at most
`(T+1) L^D (r^L + r^(R+1))`. -/
theorem prob_memory_fail_le (hD : 0 < D) (hL : 2 ≤ L) {R : ℕ} (hR : 1 ≤ R)
    {w : Finset (Fault D L T) → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 6) (hq : 16 * Real.exp 1 * (D + 1) * q ≤ 1) :
    ∑ Φ with Fails hD L T R (F2.indicator Φ), w Φ ≤ (T + 1) * (L : ℝ) ^ D *
      ((8 * Real.exp 1 * (D + 1) * q) ^ L + (8 * Real.exp 1 * (D + 1) * q) ^ (R + 1)) := by
  set r := 8 * Real.exp 1 * (D + 1) * q with hr
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ≤ 1 / 2 := by rw [hr]; linarith
  have hrr : 2 * Real.exp 1 * ((4 * (D + 1) : ℕ) : ℝ) * q = r := by rw [hr]; push_cast; ring
  have hq1 : q ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 16 * Real.exp 1 * (D + 1) := by nlinarith
    nlinarith
  have hr1 : 2 * Real.exp 1 * ((4 * (D + 1) : ℕ) : ℝ) * q < 1 := by rw [hrr]; linarith
  have hdeg := st_card_neighbor_le (L := L) (T := T) hD
  have hpre := prefactor_le D L T hr0 hr2
  have hlate := Automaton.prob_late_le (O := stOpen) (num := stNumber)
    (stNumber_injective (D := D) (L := L) (T := T)) hdeg (by omega) h hp0 hq0 hq1 hpq hr1 hR
  have hfail := Automaton.prob_run_fail_le (O := stOpen) (num := stNumber)
    (stNumber_injective (D := D) (L := L) (T := T)) hL
    (fun w hw hw' => mem_stNoWinding hw hw') hdeg (by omega) h hp0 hq0 hq1 hpq hr1 0 0
  rw [hrr] at hlate hfail
  rw [mul_add]
  refine le_trans ?_ (add_le_add (hfail.trans (hpre _)) (hlate.trans (hpre _)))
  rw [← sum_union_inter]
  refine le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_)
    fun Φ _ _ => h.nonneg Φ) (sum_nonneg fun Φ _ => h.nonneg Φ)
  rcases late_or_wrong hD (mem_filter.1 hΦ).2 with h1 | h1
  · exact mem_union_right _ (by simp only [mem_filter, mem_univ, true_and]; exact h1)
  · exact mem_union_left _ (by simp only [mem_filter, mem_univ, true_and]; exact h1)

/-! ### Memory -/

/-- **The number of states of a site** is at most `2 (2^(8D+13) N²)^(3(A+1))` with
`N = (T+1) L^D`: these are at most `3 (A+1) (8D + 13 + 2 log₂ N) + 1` bits. -/
theorem card_site_le (D L T R : ℕ) [NeZero L] : Fintype.card (SiteState D L T R) ≤
    2 * (2 ^ (8 * D + 13) * ((T + 1) * L ^ D) ^ 2) ^ (3 * (steps R + 1)) := by
  have hN : Fintype.card (Vert D L T) = (T + 1) * L ^ D := by simp [mul_comm]
  have hN1 : 1 ≤ (T + 1) * L ^ D := Nat.mul_pos (Nat.succ_pos T) (Nat.pow_pos (NeZero.pos L))
  have hcode : Fintype.card (Automaton.Code (Fintype.card (Vert D L T)) (Port D)) + 1 ≤
      2 ^ (8 * D + 13) * ((T + 1) * L ^ D) ^ 2 := by
    rw [Automaton.card_code, hN]
    set N := (T + 1) * L ^ D
    have hP : Fintype.card (Port D) = 2 * D + 2 := by simp; ring
    rw [hP]
    have h1 : N * (N + 1) + 1 ≤ 3 * N ^ 2 := by nlinarith
    have h2 : 2 * D + 2 + 1 ≤ 2 ^ (2 * D + 2) := Nat.lt_two_pow_self
    have h3 : 4 ^ (2 * D + 2) * 2 ^ (2 * D + 2) = 2 ^ (6 * D + 6) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
    rw [h3]
    calc 2 * ((N * (N + 1) + 1) * ((2 * D + 2 + 1) * (2 * (2 * 2 ^ (6 * D + 6))))) + 1
        ≤ 2 * ((3 * N ^ 2) * (2 ^ (2 * D + 2) * (2 * (2 * 2 ^ (6 * D + 6))))) +
          N ^ 2 * 2 ^ (8 * D + 8) := by
          refine Nat.add_le_add (by gcongr) (Nat.mul_pos (by positivity) (by positivity))
      _ ≤ 2 ^ (8 * D + 13) * N ^ 2 := by
          have h4 : 2 ^ (2 * D + 2) * 2 ^ (6 * D + 6) = 2 ^ (8 * D + 8) := by
            rw [← pow_add]; congr 1; ring
          have h5 : 2 ^ (8 * D + 13) = 32 * 2 ^ (8 * D + 8) := by
            rw [show 8 * D + 13 = 5 + (8 * D + 8) by ring, pow_add]; norm_num
          rw [h5]
          calc _ = 24 * N ^ 2 * (2 ^ (2 * D + 2) * 2 ^ (6 * D + 6)) +
                N ^ 2 * 2 ^ (8 * D + 8) := by ring
            _ = 25 * (2 ^ (8 * D + 8) * N ^ 2) := by rw [h4]; ring
            _ ≤ 32 * (2 ^ (8 * D + 8) * N ^ 2) := Nat.mul_le_mul_right _ (by norm_num)
            _ = _ := by ring
  have hcard : Fintype.card (SiteState D L T R) =
      ((Fintype.card (Automaton.Code (Fintype.card (Vert D L T)) (Port D)) + 1) ^
        (steps R + 1)) ^ 3 * 2 := by
    simp only [SiteState, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_fin]
    congr 1
  rw [hcard, ← pow_mul, mul_comm _ 2, mul_comm (steps R + 1) 3]
  gcongr

end LocalDecoder.Memory

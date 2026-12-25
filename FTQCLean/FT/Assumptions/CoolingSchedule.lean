/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NoisySchedule
import FTQCLean.FT.Assumptions.NonUnitalRegister
import Mathlib.Data.List.Sort

/-!
# A circuit with a pool of registers that are cooled again and again (Section 15.4.3)

Gottesman, Section 15.4.3: used ancillas wait until they are near the fixed state of the noise,
algorithmic cooling extracts cold ancillas, and the other ancillas wait again. In a computer that
runs in time steps, every wire `v` has `N + 1` registers of `3 ^ L` qubits, where `N` is the number
of steps of a cycle, the steps of waiting included. The register `p` is at the disposal of the
location that acts on `v` in a time step `t ≡ p` modulo `N + 1`, and goes through a cycle in the `N`
time steps between two such time steps. So in every time step one register of every wire has just
completed a cycle, whether or not the location uses it, and all registers are used again and again.
In the first `P` time steps there are only the registers: "We prepare ancillas at the beginning of
the computation".

The circuit is a list of layers of gates with disjoint supports, one layer in every time step. Every
qubit is subject to the noise `K` in every time step: the wires, the registers that wait or are
cooled, and those that are not used. This file shows that its channel is the product, in the order
of the locations, of one channel for every location: the steps of the registers of its wires since
their last use, then the gate of the location, all with their noise
(`NonUnitalQubit.prod_coolOps`).

## Main definitions

* `NonUnitalQubit.CoolQ`: the qubits, the wires and the registers.
* `NonUnitalQubit.useSites`: the wires of a location with the registers at its disposal.
* `NonUnitalQubit.FirstUse`: the first time step from a given one on in which a register is at the
  disposal of a location.
* `NonUnitalQubit.coolOps`: the operations in the order of the locations.
* `NonUnitalQubit.segFam`: the channel of a location with the steps of its registers.

## Main statements

* `NonUnitalQubit.pairwise_coolOps`: operations on a common qubit are in the order of their time
  steps.
* `NonUnitalQubit.exists_mem_coolOps`: every qubit is in an operation in every time step.
* `NonUnitalQubit.prod_coolOps`: the product of the operations is the product of the channels of the
  locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 10.1.1, 15.4.3.
-/

open Matrix Finset FreshAncilla IndependentNoise NonUnital WaitingAncillas HilbertMB
open HilbertMB.SteaneCh (liftI liftI_mul liftI_one liftI_conjTranspose isSupportedOn_liftI)
open BravyiKoenig (IsLayer layerMat)

namespace NonUnitalQubit

/-! ### Products of channels -/

section Seq

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The product of a list of channels**, the last one applied first. -/
def seqFam (Fs : List (KrausFamily X X)) : KrausFamily X X :=
  Fs.foldr (fun F G => F.comp G) (KrausFamily.single 1)

theorem map_seqFam : ∀ Fs : List (KrausFamily X X),
    (seqFam Fs).map = (Fs.map fun F => (F.map : Module.End ℂ (Matrix X X ℂ))).prod
  | [] => map_single_one
  | F :: Fs => by
    rw [List.map_cons, List.prod_cons, ← map_seqFam Fs]
    exact LinearMap.ext fun _ => KrausFamily.map_comp _ _ _

/-- A property of operators that passes to products holds for the operators of a product. -/
theorem seqFam_forall {p : Matrix X X ℂ → Prop} (h1 : p 1) (hm : ∀ A B, p A → p B → p (A * B)) :
    ∀ {Fs : List (KrausFamily X X)}, (∀ F ∈ Fs, ∀ i, p (F.op i)) → ∀ i, p ((seqFam Fs).op i)
  | [], _, _ => h1
  | _ :: _, h, i => hm _ _ (h _ List.mem_cons_self i.1)
      (seqFam_forall h1 hm (fun F hF => h F (List.mem_cons_of_mem _ hF)) i.2)

theorem seqFam_isTP : ∀ {Fs : List (KrausFamily X X)}, (∀ F ∈ Fs, F.IsTP) → (seqFam Fs).IsTP
  | [], _ => isTP_single (by rw [conjTranspose_one, Matrix.one_mul])
  | _ :: _, h => (h _ List.mem_cons_self).comp
      (seqFam_isTP fun F hF => h F (List.mem_cons_of_mem _ hF))

end Seq

/-! ### The qubits and the time steps of the registers -/

/-- **The qubits of the computer**: the wires, and `N + 1` registers of `3 ^ L` qubits for every
wire. -/
abbrev CoolQ (W : Type) (N L : ℕ) : Type := W ⊕ (W × Fin (N + 1) × CIdx L)

/-- The register at the disposal of the locations of the time step `t`. -/
def phase (N t : ℕ) : Fin (N + 1) := ⟨t % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩

/-- **The time step `t` is a step of the register `p`**: the register is not at the disposal of a
location. In the first `P` time steps there is no location. -/
def IsStep (N P : ℕ) (p : Fin (N + 1)) (t : ℕ) : Prop := phase N t ≠ p ∨ t < P

/-- **The time step `s` is the first one from `t` on in which the register `p` is at the disposal of
a location**, or the last time step of the circuit, if there is no such time step. -/
def FirstUse (N P T : ℕ) (p : Fin (N + 1)) (t s : ℕ) : Prop :=
  t ≤ s ∧ P ≤ s ∧ (phase N s = p ∨ s + 1 = T) ∧ ∀ s' < s, t ≤ s' → P ≤ s' → phase N s' ≠ p

instance (N P : ℕ) (p : Fin (N + 1)) (t : ℕ) : Decidable (IsStep N P p t) := by
  unfold IsStep
  infer_instance

instance (N P T : ℕ) (p : Fin (N + 1)) (t s : ℕ) : Decidable (FirstUse N P T p t s) := by
  unfold FirstUse
  infer_instance

section Times

variable {N P T : ℕ} {p : Fin (N + 1)} {t t' s s' : ℕ}

theorem exists_firstUse (p : Fin (N + 1)) (hP : P < T) (ht : t < T) :
    ∃ s < T, FirstUse N P T p t s := by
  classical
  have h : ∃ s, t ≤ s ∧ P ≤ s ∧ (phase N s = p ∨ s + 1 = T) :=
    ⟨T - 1, by omega, by omega, Or.inr (by omega)⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
  refine ⟨Nat.find h, ?_, h1, h2, h3, fun s' hs' ht' hP' hp => ?_⟩
  · have := Nat.find_min' h ⟨show t ≤ T - 1 by omega, by omega, Or.inr (by omega)⟩
    omega
  · exact Nat.find_min h hs' ⟨ht', hP', Or.inl hp⟩

/-- The steps of a register for an earlier use are earlier. -/
theorem FirstUse.lt_of_lt (h : FirstUse N P T p t s) (h' : FirstUse N P T p t' s') (hs' : s' < T)
    (hss : s < s') : t < t' := by
  obtain ⟨h1, h2, h3, -⟩ := h
  by_contra hcon
  rcases h3 with h3 | h3
  · exact h'.2.2.2 s hss ((not_lt.1 hcon).trans h1) h2 h3
  · omega

/-- A use of a register is earlier than its steps for a later use. -/
theorem FirstUse.lt_of_use (h : FirstUse N P T p t s) (hp : phase N s' = p) (hP : P ≤ s')
    (hss : s' < s) : s' < t := by
  by_contra hcon
  exact h.2.2.2 s' hss (not_lt.1 hcon) hP hp

/-- The steps of a register for a use are before the use. -/
theorem FirstUse.lt_use (h : FirstUse N P T p t s) (hp : phase N s = p) (ht : IsStep N P p t) :
    t < s := by
  refine h.1.lt_of_ne fun e => ?_
  rcases ht with ht | ht
  · exact ht (e ▸ hp)
  · exact absurd h.2.1 (by omega)

variable (N P T) in
/-- **The time steps of the register `p` in which it is prepared for the time step `s`**, the last
one first. -/
def runTimes (p : Fin (N + 1)) (s : ℕ) : List ℕ :=
  (List.range T).reverse.filter fun t => decide (IsStep N P p t ∧ FirstUse N P T p t s)

theorem mem_runTimes : t ∈ runTimes N P T p s ↔ t < T ∧ IsStep N P p t ∧ FirstUse N P T p t s := by
  rw [runTimes, List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq]

theorem pairwise_runTimes : (runTimes N P T p s).Pairwise fun a b => b < a :=
  (List.pairwise_reverse.2 List.pairwise_lt_range).filter _

/-- **A register completes a cycle before every use**, if the first `N` time steps are without
locations. -/
theorem runTimes_phase (hN : N ≤ P) (hP : P ≤ s) (hs : s < T) :
    ∃ l, runTimes N P T (phase N s) s = ((List.range N).map fun i => s - N + i).reverse ++ l := by
  have hmod : ∀ {t}, s - N ≤ t → t < s → phase N t ≠ phase N s := by
    intro t h1 h2 h
    have h3 : t % (N + 1) = s % (N + 1) := Fin.ext_iff.1 h
    have h4 := (Nat.modEq_iff_dvd' h2.le).1 h3
    have h5 := Nat.le_of_dvd (by omega) h4
    omega
  refine ⟨(runTimes N P T (phase N s) s).filter fun t => decide (t < s - N),
    pairwise_runTimes.eq_of_mem_iff (List.pairwise_append.2 ⟨List.pairwise_reverse.2
      (List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => Nat.add_lt_add_left h _)),
      pairwise_runTimes.filter _, fun a ha b hb => ?_⟩) fun t => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
    have := of_decide_eq_true (List.mem_filter.1 hb).2
    omega
  rw [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_reverse, List.mem_map]
  constructor
  · intro h
    have h4 := (mem_runTimes.1 h).2.2.lt_use rfl (mem_runTimes.1 h).2.1
    by_cases h5 : t < s - N
    · exact Or.inr ⟨h, h5⟩
    · exact Or.inl ⟨t - (s - N), List.mem_range.2 (by omega), by omega⟩
  · rintro (⟨i, hi, rfl⟩ | h)
    · have hi' := List.mem_range.1 hi
      exact mem_runTimes.2 ⟨by omega, Or.inl (hmod (by omega) (by omega)), by omega, hP, Or.inl rfl,
        fun s' h1 h2 _ => hmod (by omega) h1⟩
    · exact h.1

end Times

/-! ### The gates -/

section Gates

variable {W : Type} [DecidableEq W] {N L : ℕ}

/-- **The wires `A` with the registers at their disposal in the time step `t`.** -/
def useSites (A : Finset W) (t : ℕ) : Finset (CoolQ W N L) :=
  A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (A ×ˢ ({phase N t} : Finset (Fin (N + 1))) ×ˢ (univ : Finset (CIdx L))).map
      ⟨Sum.inr, Sum.inr_injective⟩

theorem inl_mem_useSites {A : Finset W} {t : ℕ} {v : W} :
    (Sum.inl v : CoolQ W N L) ∈ useSites A t ↔ v ∈ A := by
  simp [useSites]

theorem inr_mem_useSites {A : Finset W} {t : ℕ} {y : W × Fin (N + 1) × CIdx L} :
    (Sum.inr y : CoolQ W N L) ∈ useSites A t ↔ y.1 ∈ A ∧ y.2.1 = phase N t := by
  simp [useSites, Prod.ext_iff, eq_comm]

theorem card_useSites (A : Finset W) (t : ℕ) :
    (useSites A t : Finset (CoolQ W N L)).card = A.card * (1 + 3 ^ L) := by
  rw [useSites, card_union_of_disjoint, card_map, card_map, card_product, card_product,
    card_singleton, card_univ, card_cIdx]
  · ring
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨v, -, rfl⟩ := mem_map.1 hx
    obtain ⟨y, -, hy⟩ := mem_map.1 hx'
    exact Sum.inr_ne_inl hy

/-- The qubits of the register `p` of the wire `v`. -/
def regEmb (v : W) (p : Fin (N + 1)) : CIdx L ↪ CoolQ W N L :=
  ⟨fun c => Sum.inr (v, p, c), fun c c' h => by simpa using h⟩

omit [DecidableEq W] in
theorem mem_map_regEmb {v : W} {p : Fin (N + 1)} {x : CoolQ W N L} :
    x ∈ univ.map (regEmb v p) ↔ ∃ c, x = Sum.inr (v, p, c) := by
  rw [mem_map]
  exact ⟨fun ⟨c, _, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, mem_univ c, h.symm⟩⟩

/-- A gate on the qubits `C`, placed on the qubits `κ c`. -/
noncomputable def placeGate {C ι : Type} [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι]
    (κ : C ↪ ι) (U : Matrix.unitaryGroup (C → ZMod 2) ℂ) : BravyiKoenig.Gate ι where
  mat := liftI κ U.val
  supp := univ.map κ
  unitary := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, liftI_conjTranspose, ← liftI_mul κ.injective,
      ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.property, liftI_one]
  isSupportedOn := isSupportedOn_liftI κ.injective (isSupportedOn_univ U.val)

/-- **A noisy circuit placed on some qubits** is the product of its placed gates with their noise.
-/
theorem map_placeFam_noisyRun {C ι : Type} [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι]
    (κ : C ↪ ι) (K : KrausFamily (ZMod 2) (ZMod 2)) :
    ∀ us : List (Matrix.unitaryGroup (C → ZMod 2) ℂ),
      (placeFam κ (noisyRun K (us.map fun U => U.val))).map = (us.reverse.map fun U =>
        ((gateNoise K (placeGate κ U)).map : Module.End ℂ (Op ι))).prod
  | [] => by
    have h : placeFam κ (KrausFamily.single 1) = KrausFamily.single (1 : Op ι) :=
      congrArg KrausFamily.single (liftI_one κ)
    rw [List.map_nil, noisyRun, h, map_single_one]
    rfl
  | U :: us => by
    rw [List.map_cons, noisyRun, map_placeFam_comp, map_placeFam_noisyRun κ K us,
      map_placeFam_comp, map_placeFam_pi, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, map_gateNoise]
    rfl

variable [Fintype W] {m : ℕ} (P T : ℕ) (S : Fin m → Finset W) (τ : Fin m → ℕ)
  (lg : Fin m → BravyiKoenig.Gate (CoolQ W N L))
  (u : ℕ → Matrix.unitaryGroup (Bits L) ℂ)

/-- **The gate of the register `p` of the wire `v` in the time step `t`** between two uses: the step
number `t - (p + 1)` modulo `N + 1` of the cycle. -/
noncomputable def regGate (v : W) (p : Fin (N + 1)) (t : ℕ) : BravyiKoenig.Gate (CoolQ W N L) :=
  placeGate (regEmb v p) (u ((t + (N - p)) % (N + 1)))

/-- The operations: a location `j`, or the time step `t` of the register `p` of the wire `v`. -/
abbrev CoolE (W : Type) (N m : ℕ) : Type := Fin m ⊕ (W × Fin (N + 1) × ℕ)

/-- The gates of the operations. -/
noncomputable def elGate : CoolE W N m → BravyiKoenig.Gate (CoolQ W N L) :=
  Sum.elim lg fun e => regGate u e.1 e.2.1 e.2.2

/-- The time steps of the operations. -/
def elTime : CoolE W N m → ℕ := Sum.elim τ fun e => e.2.2

/-- The steps of the registers of the wires of the location `j` before `j`, the register at the
disposal of `j` first. -/
noncomputable def regSeg (j : Fin m) : List (CoolE W N m) :=
  (phase N (τ j) :: (List.finRange (N + 1)).filter fun p => decide (p ≠ phase N (τ j))).flatMap
    fun p => (S j).toList.flatMap fun v =>
      (runTimes N P T p (τ j)).map fun t => Sum.inr (v, p, t)

/-- **The operations in the order of the locations**, the last one first. -/
noncomputable def coolOps : List (CoolE W N m) :=
  (List.finRange m).reverse.flatMap fun j => Sum.inl j :: regSeg P T S τ j

variable {P T S τ lg u}

omit [Fintype W] [DecidableEq W] in
theorem mem_regSeg {j : Fin m} {e : CoolE W N m} : e ∈ regSeg P T S τ j ↔
    ∃ v ∈ S j, ∃ p t, t < T ∧ IsStep N P p t ∧ FirstUse N P T p t (τ j) ∧
      e = Sum.inr (v, p, t) := by
  rw [regSeg, List.mem_flatMap]
  constructor
  · rintro ⟨p, -, h⟩
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2, h3⟩ := mem_runTimes.1 ht
    exact ⟨v, mem_toList.1 hv, p, t, h1, h2, h3, rfl⟩
  · rintro ⟨v, hv, p, t, h1, h2, h3, rfl⟩
    refine ⟨p, ?_, List.mem_flatMap.2 ⟨v, mem_toList.2 hv, List.mem_map.2
      ⟨t, mem_runTimes.2 ⟨h1, h2, h3⟩, rfl⟩⟩⟩
    by_cases hp : p = phase N (τ j)
    · rw [hp]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨List.mem_finRange p, decide_eq_true hp⟩)

theorem mem_supp_regGate {v : W} {p : Fin (N + 1)} {t : ℕ} {x : CoolQ W N L} :
    x ∈ (regGate u v p t).supp ↔ ∃ c, x = Sum.inr (v, p, c) :=
  mem_map_regEmb

/-- Steps of different registers are on different qubits. -/
theorem disjoint_regGate {v v' : W} {p p' : Fin (N + 1)} (h : v ≠ v' ∨ p ≠ p') (t t' : ℕ) :
    Disjoint (regGate (L := L) u v p t).supp (regGate u v' p' t').supp := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨c, rfl⟩ := mem_supp_regGate.1 hx
  obtain ⟨c', hc⟩ := mem_supp_regGate.1 hx'
  simp only [Sum.inr.injEq, Prod.mk.injEq] at hc
  exact h.elim (fun h => h hc.1) fun h => h hc.2.1

/-- **Operations on a common qubit are in the order of their time steps.** -/
theorem pairwise_coolOps (h0 : ∀ j, P ≤ τ j) (h1 : ∀ j, τ j < T)
    (h2 : ∀ j j' w, j < j' → w ∈ S j → w ∈ S j' → τ j < τ j')
    (hlg : ∀ j, (lg j).supp = useSites (S j) (τ j)) :
    (coolOps P T S τ).Pairwise fun a b => Disjoint (elGate lg u a).supp (elGate lg u b).supp ∨
      elTime τ b < elTime τ a := by
  rw [coolOps, List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨fun e he => ?_, ?_⟩
    · obtain ⟨v, hv, p, t, h3, h4, h5, rfl⟩ := mem_regSeg.1 he
      by_cases hp : phase N (τ j) = p
      · exact Or.inr (h5.lt_use hp h4)
      · refine Or.inl (disjoint_left.2 fun x hx hx' => ?_)
        obtain ⟨c, rfl⟩ := mem_supp_regGate.1 hx'
        have hx1 : (Sum.inr (v, p, c) : CoolQ W N L) ∈ (lg j).supp := hx
        rw [hlg, inr_mem_useSites] at hx1
        exact hp hx1.2.symm
    · rw [regSeg, List.pairwise_flatMap]
      refine ⟨fun p _ => ?_, ?_⟩
      · rw [List.pairwise_flatMap]
        refine ⟨fun v _ => ?_, ?_⟩
        · rw [List.pairwise_map]
          exact pairwise_runTimes.imp fun h => Or.inr h
        · refine (S j).nodup_toList.imp fun {v v'} hv x hx y hy => ?_
          obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
          obtain ⟨t', -, rfl⟩ := List.mem_map.1 hy
          exact Or.inl (disjoint_regGate (Or.inl hv) t t')
      · have hnd : (phase N (τ j) :: (List.finRange (N + 1)).filter fun p =>
            decide (p ≠ phase N (τ j))).Nodup := by
          rw [List.nodup_cons]
          refine ⟨fun h => ?_, (List.nodup_finRange _).filter _⟩
          exact of_decide_eq_true (List.mem_filter.1 h).2 rfl
        refine hnd.imp fun {p p'} hp x hx y hy => ?_
        obtain ⟨v, -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨v', -, hy⟩ := List.mem_flatMap.1 hy
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
        obtain ⟨t', -, rfl⟩ := List.mem_map.1 hy
        exact Or.inl (disjoint_regGate (Or.inr hp) t t')
  · refine List.pairwise_reverse.2 ((List.pairwise_lt_finRange m).imp fun {j' j} hjj e he e' he' =>
      ?_)
    by_cases hd : Disjoint (elGate lg u e).supp (elGate lg u e').supp
    · exact Or.inl hd
    refine Or.inr ?_
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hd
    rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
    · have hx1 : x ∈ (lg j).supp := hx
      have hx2 : x ∈ (lg j').supp := hx'
      rw [hlg] at hx1 hx2
      rcases x with v | y
      · exact h2 j' j v hjj (inl_mem_useSites.1 hx2) (inl_mem_useSites.1 hx1)
      · exact h2 j' j y.1 hjj (inr_mem_useSites.1 hx2).1 (inr_mem_useSites.1 hx1).1
    · obtain ⟨v, hv, p, t, h3, h4, h5, rfl⟩ := mem_regSeg.1 he'
      obtain ⟨c, rfl⟩ := mem_supp_regGate.1 hx'
      have hx1 : (Sum.inr (v, p, c) : CoolQ W N L) ∈ (lg j).supp := hx
      rw [hlg, inr_mem_useSites] at hx1
      exact h5.1.trans_lt (h2 j' j v hjj hv hx1.1)
    · obtain ⟨v, hv, p, t, h3, h4, h5, rfl⟩ := mem_regSeg.1 he
      obtain ⟨c, rfl⟩ := mem_supp_regGate.1 hx
      have hx2 : (Sum.inr (v, p, c) : CoolQ W N L) ∈ (lg j').supp := hx'
      rw [hlg, inr_mem_useSites] at hx2
      exact h5.lt_of_use hx2.2.symm (h0 j') (h2 j' j v hjj hx2.1 hv)
    · obtain ⟨v, hv, p, t, h3, h4, h5, rfl⟩ := mem_regSeg.1 he
      obtain ⟨v', hv', p', t', h3', h4', h5', rfl⟩ := mem_regSeg.1 he'
      obtain ⟨c, rfl⟩ := mem_supp_regGate.1 hx
      obtain ⟨c', hc⟩ := mem_supp_regGate.1 hx'
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, -⟩ := hc
      exact h5'.lt_of_lt h5 (h1 j) (h2 j' j v hjj hv' hv)

omit [Fintype W] [DecidableEq W] in
/-- The time steps of the operations are those of the circuit. -/
theorem elTime_lt (h1 : ∀ j, τ j < T) : ∀ e ∈ (coolOps P T S τ : List (CoolE W N m)),
    elTime τ e < T := by
  intro e he
  obtain ⟨j, -, he⟩ := List.mem_flatMap.1 he
  rcases List.mem_cons.1 he with rfl | he
  · exact h1 j
  · obtain ⟨v, -, p, t, h3, -, -, rfl⟩ := mem_regSeg.1 he
    exact h3

/-- **Every qubit is in an operation in every time step**, except the wires in the first `P` time
steps. -/
theorem exists_mem_coolOps (hPT : P < T) (h3 : ∀ w, ∀ s < T, P ≤ s → ∃ j, w ∈ S j ∧ τ j = s)
    (hlg : ∀ j, (lg j).supp = useSites (S j) (τ j)) {t : ℕ} (ht : t < T) (x : CoolQ W N L)
    (hx : ∀ v, x = Sum.inl v → P ≤ t) :
    ∃ e ∈ (coolOps P T S τ : List (CoolE W N m)), elTime τ e = t ∧ x ∈ (elGate lg u e).supp := by
  have hj : ∀ j, j ∈ (List.finRange m).reverse := fun j =>
    List.mem_reverse.2 (List.mem_finRange j)
  rcases x with v | ⟨v, p, c⟩
  · obtain ⟨j, hv, hjt⟩ := h3 v t ht (hx v rfl)
    refine ⟨Sum.inl j, List.mem_flatMap.2 ⟨j, hj j, List.mem_cons_self⟩, hjt, ?_⟩
    change _ ∈ (lg j).supp
    rw [hlg]
    exact inl_mem_useSites.2 hv
  · by_cases hp : IsStep N P p t
    swap
    · have hp1 : phase N t = p := not_not.1 fun h => hp (Or.inl h)
      obtain ⟨j, hv, hjt⟩ := h3 v t ht (not_lt.1 fun h => hp (Or.inr h))
      refine ⟨Sum.inl j, List.mem_flatMap.2 ⟨j, hj j, List.mem_cons_self⟩, hjt, ?_⟩
      change _ ∈ (lg j).supp
      rw [hlg]
      exact inr_mem_useSites.2 ⟨hv, by rw [hjt, hp1]⟩
    · obtain ⟨s, hs, hf⟩ := exists_firstUse p hPT ht
      obtain ⟨j, hv, hjs⟩ := h3 v s hs hf.2.1
      refine ⟨Sum.inr (v, p, t), List.mem_flatMap.2 ⟨j, hj j, List.mem_cons_of_mem _
        (mem_regSeg.2 ⟨v, hv, p, t, ht, hp, hjs ▸ hf, rfl⟩)⟩, rfl, ?_⟩
      exact mem_supp_regGate.2 ⟨c, rfl⟩

/-- The gates of the operations act on a bounded number of qubits. -/
theorem card_supp_elGate_le {k : ℕ} (hk : 1 ≤ k) (hS : ∀ j, (S j).card ≤ k)
    (hlg : ∀ j, (lg j).supp = useSites (S j) (τ j)) (e : CoolE W N m) :
    (elGate lg u e).supp.card ≤ k * (1 + 3 ^ L) := by
  rcases e with j | e
  · change (lg j).supp.card ≤ _
    rw [hlg, card_useSites]
    exact Nat.mul_le_mul_right _ (hS j)
  · change (univ.map _).card ≤ _
    rw [card_map, card_univ, card_cIdx]
    exact (Nat.le_add_left _ 1).trans (Nat.le_mul_of_pos_left _ hk)

variable (P T S τ lg u) (K : KrausFamily (ZMod 2) (ZMod 2))

/-- The channels of the steps of the registers of the wires of the location `j` before `j`. -/
noncomputable def regFams (j : Fin m) : List (KrausFamily (CoolQ W N L → ZMod 2)
    (CoolQ W N L → ZMod 2)) :=
  (regSeg P T S τ j).map fun e => gateNoise K (elGate lg u e)

/-- **The channel of the location `j`**: the steps of the registers of its wires since their last
use, then the gate of the location, with their noise. -/
noncomputable def segFam (j : Fin m) :
    KrausFamily (CoolQ W N L → ZMod 2) (CoolQ W N L → ZMod 2) :=
  seqFam (gateNoise K (lg j) :: regFams P T S τ lg u K j)

variable {P T S τ lg u K}

/-- **The product of the operations is the product of the channels of the locations.** -/
theorem prod_coolOps : ((coolOps P T S τ).map fun e =>
    ((gateNoise K (elGate lg u e)).map : Module.End ℂ (Op (CoolQ W N L)))).prod =
      (List.ofFn fun i : Fin m =>
        ((segFam P T S τ lg u K i.rev).map : Module.End ℂ (Op (CoolQ W N L)))).prod := by
  rw [coolOps, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map,
    List.finRange_reverse, List.map_map, List.ofFn_eq_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  rw [segFam, map_seqFam, regFams, List.map_cons, List.map_map]
  rfl

end Gates

end NonUnitalQubit

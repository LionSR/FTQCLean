/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Locality.LaneRates
import FTQCLean.FT.Generic.Locality.StripCore
import FTQCLean.FT.Generic.CoherentNoise.CutClose
import FTQCLean.FT.NearestNeighbor.Routed.SharpRates

/-!
# A circuit arranged on two lines simulates the circuit

Gottesman, Section 15.2.2, Figure 15.3. The circuit on two lines of an arrangement (`Kit.Strip`)
runs in time steps with a wait location on every idle system, and it simulates the circuit with an
operator between two time steps. A location of the circuit is faulty if one of the locations that
belong to it is. Their number depends only on the largest distance of the systems of a location, so
the rate of the faults grows by a constant factor.

The same holds for the compilation by a gadget table with an operator between two time steps, so
that the two steps can be alternated at the levels of a concatenation.

## Main definitions

* `Kit.Strip.spec`: the circuit on two lines; `Kit.Strip.cut`: the position of a time step.

## Main statements

* `Kit.Strip.inStepsCut`: it runs in time steps.
* `Kit.Strip.cutSim`: **it simulates the circuit.**
* `Kit.InTimeSteps.ftSpecCut`, `Kit.cutSim_ftSpec`: the compilation by a gadget table.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.2.2, Figure 15.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip Compile QHam QCoh CoherentTower Geometry

universe w

/-- **The number of locations that belong to one location** of a circuit whose locations act on
systems at a distance at most `R`. -/
def stripSize (R : ℕ) : ℕ := Strip.per R (4 * (R + 1) + 2) * ((R + 1) * 2)

theorem KSpec.CutSim.mono {Lb Lb' : Type} [Fintype Lb] [DecidableEq Lb] [Fintype Lb']
    [DecidableEq Lb'] {A : Alphabet Lb} {A' : Alphabet Lb'} {Out : Type} {s' : KSpec A' Out}
    {s : KSpec A Out} {k' k : ℕ} {ρ' : Fin (s'.n + 2) → ℝ} {ρ ρ₁ : Fin (s.n + 2) → ℝ}
    (h : s'.CutSim.{w} k' ρ' s k ρ) (h0 : ∀ j, 0 ≤ ρ j) (h1 : ∀ j, ρ j ≤ ρ₁ j) :
    s'.CutSim.{w} k' ρ' s k ρ₁ := by
  obtain ⟨bad, Lg, J, hJ, Dec, h2, h3, h4, h5⟩ := h
  exact ⟨bad, Lg, J, hJ, Dec, h2, h3, h4, fun E _ _ Wt hW T => (h5 E Wt hW T).trans
    (prod_le_prod₀ (fun j _ => h0 j) fun j _ => h1 j)⟩

/-! ### The circuit on two lines -/

namespace Strip

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type}
  {s : KSpec A Out} {N R D : ℕ} (S : Strip s N R D)

include S in
theorem nonempty_lines : Nonempty (Fin N × Bool) := s.neB.map S.ι

theorem time_lt_len (y : S.WaitI ⊕ Σ i, Fin (S.L i)) : S.time y < S.len := by
  rcases y with j | ⟨i, r⟩
  · exact j.val.1.isLt
  · have h := S.mul_per_lt_len i (S.turn_le i (r.isLt.trans_le (S.L_le i)))
    change S.start i + r.val < S.len
    rw [start]
    omega

variable [Inhabited Lb]

/-- **The circuit on two lines** (Gottesman, Section 15.2.2, Figure 15.3): the locations of the
arrangement in the order of their times. -/
noncomputable def spec : KSpec A Out :=
  haveI := S.nonempty_lines
  s.refined S.locs S.time S.two_le_card S.ι

/-- **The position of the time step `c`** of the circuit. -/
noncomputable def cut (c : ℕ) : ℕ := timeCut S.time S.two_le_card (c * per R D)

theorem cut_le (c : ℕ) : S.cut c ≤ S.spec.n + 2 := timeCut_le _ _ _

omit [Inhabited Lb] in
theorem cut_zero : S.cut 0 = 0 := by
  rw [cut, Nat.zero_mul, timeCut_zero]

omit [Inhabited Lb] in
/-- **There is a wait location on every idle system** (Gottesman, Definition 10.1): a system on
which a location acts after another one has a location in the time step before. -/
theorem exists_time_succ {x y : S.WaitI ⊕ Σ i, Fin (S.L i)} {z : Fin N × Bool}
    (hx : z ∈ univ.map (S.locs.pos x)) (hy : z ∈ univ.map (S.locs.pos y))
    (hxy : S.time x < S.time y) :
    ∃ y', z ∈ univ.map (S.locs.pos y') ∧ S.time y' + 1 = S.time y := by
  have hlen := S.time_lt_len y
  have hz : z.2 = true ∨ ∃ i, S.Reg i (S.time y - 1) z := by
    cases hoy : S.own y with
    | none => exact .inl (snd_of_own_none hoy hy)
    | some j =>
      cases hox : S.own x with
      | none => exact .inl (snd_of_own_none hox hx)
      | some i =>
        obtain ⟨p, _ | _⟩ := z
        · obtain ⟨h1, b, hb, rfl⟩ := reg_false.1 (own_reg hox hx)
          obtain ⟨h2, b', hb', h3⟩ := reg_false.1 (own_reg hoy hy)
          obtain rfl := S.x.injective h3
          refine .inr ?_
          by_cases h4 : (S.time y - 1) / per R D = S.τ j
          · exact ⟨j, reg_false.2 ⟨h4, _, hb', rfl⟩⟩
          · -- the first time step of a period
            have h5 : (S.time y - 1) / per R D < S.τ j :=
              lt_of_le_of_ne (h2 ▸ Nat.div_le_div_right (Nat.sub_le _ _)) h4
            have h6 : S.time y - 1 < S.τ j * per R D := (Nat.div_lt_iff_lt_mul per_pos).1 h5
            have h7 : S.τ j * per R D ≤ S.time y := by
              rw [← h2]
              exact Nat.div_mul_le_self _ _
            have h8 : S.τ i < S.τ j := by
              rw [← h1]
              exact (Nat.div_lt_iff_lt_mul per_pos).2 (by omega)
            obtain ⟨k, hk, hk'⟩ := S.isFull i j _ hb hb' h8
            refine ⟨k, reg_false.2 ⟨?_, _, hk, rfl⟩⟩
            have h9 : S.time y - 1 = S.τ k * per R D + (per R D - 1) := by
              have h10 := per_pos (R := R) (D := D)
              rw [← hk', Nat.succ_mul] at h6 h7
              omega
            rw [h9]
            exact S.add_div_per k (Nat.sub_lt per_pos one_pos)
        · exact .inl rfl
  obtain ⟨y', h1, h2⟩ := exists_loc (S := S) (t := S.time y - 1) (by omega) hz
  exact ⟨y', h2, by omega⟩

/-- **The circuit on two lines runs in time steps with a wait location on every idle system**
(Gottesman, Definition 10.1). -/
theorem inStepsCut (c : ℕ) : S.spec.InStepsCut (S.cut c) S.len :=
  haveI := S.nonempty_lines
  KSpec.inStepsCut_timed S.two_le_card _ _
    (fun x y hne h => S.refines.indep x y hne h.le (.inl h.ge))
    (fun _ _ _ hx hy hxy => S.exists_time_succ hx hy hxy) _ S.time_lt_len

/-- **The first location on a system**, from a time step of the circuit on, is a wait location. -/
theorem firstIn {Q : A.Sh → Prop} (hQ : ∀ z, Q (S.wait z).1) (c : ℕ) :
    S.spec.circ.FirstIn Q (S.cut c) := by
  have := S.nonempty_lines
  intro (z : Fin N × Bool) x hx
  have h1 : S.locs.nxt (timeList S.time S.two_le_card fun x => ¬S.time x < c * per R D) z =
      some (timeEnum S.time S.two_le_card x) :=
    (KSpec.nxt_timed S.two_le_card _ _ _ z).symm.trans (congrArg (Option.map _) hx)
  change Q (S.locs.sh (timeEnum S.time S.two_le_card x))
  generalize timeEnum S.time S.two_le_card x = y at h1 ⊢
  cases y with
  | inl j => exact hQ _
  | inr y =>
    exfalso
    have hz : z ∈ univ.map (S.locs.pos (.inr y)) :=
      of_decide_eq_true (List.find?_some (p := fun i => decide (z ∈ univ.map (S.locs.pos i))) h1)
    have hm : Sum.inr y ∈ timeList S.time S.two_le_card fun x => ¬S.time x < c * per R D :=
      List.mem_of_find?_eq_some h1
    have h2 : c * per R D ≤ S.time (.inr y) :=
      not_lt.1 ((mem_timeList S.time S.two_le_card).1 hm)
    have hr := own_reg (S := S) (y := .inr y) rfl hz
    have h3 : c ≤ S.τ y.1 := by
      rw [← own_time (S := S) (y := .inr y) rfl]
      exact (Nat.le_div_iff_mul_le per_pos).2 h2
    have h4 : z.2 = true ∨ ∃ i, S.Reg i (S.τ y.1 * per R D) z := by
      obtain ⟨p, _ | _⟩ := z
      · exact .inr ⟨y.1, reg_false.2 ⟨Nat.mul_div_cancel _ per_pos, (reg_false.1 hr).2⟩⟩
      · exact .inl rfl
    obtain ⟨y', h5, h6⟩ := exists_loc (S := S) (t := S.τ y.1 * per R D)
      (S.mul_per_lt_len y.1 per_pos) h4
    have h7 := LocData.le_of_nxt_timeList _ _ h1 (y := y')
      (by rw [h5]; exact not_lt.2 (Nat.mul_le_mul_right _ h3)) h6
    have h8 := S.lt_start y.1
    have h9 : S.time (.inr y) = S.start y.1 + y.2 := rfl
    omega

/-- **The locations of the circuit on two lines act on neighbours**, if those that perform the
locations of the circuit do. -/
theorem gridAdj (hadj : ∀ i r c c', c ≠ c' →
      GridAdj (ladder ((S.core i).pos r c)) (ladder ((S.core i).pos r c')))
    (x) (c c') (hc : c ≠ c') :
    GridAdj (ladder (S.spec.circ.prog.pos x c)) (ladder (S.spec.circ.prog.pos x c')) := by
  have key : ∀ y (c c' : Fin (A.ar (S.locs.sh y))), c ≠ c' →
      GridAdj (ladder (S.locs.pos y c)) (ladder (S.locs.pos y c')) := by
    rintro (j | y) c c' hc
    · have h := fun c => mem_wait.1 (mem_map_of_mem (S.locs.pos (.inl j)) (mem_univ c))
      exact absurd ((S.locs.pos (.inl j)).injective ((h c).trans (h c').symm)) hc
    · exact hadj y.1 y.2 c c' hc
  exact key _ c c' hc

/-- **The circuit on two lines simulates the circuit** (Gottesman, Section 15.2.2, Figure 15.3, and
Lemma 15.7), with an operator between two time steps. Let the wait locations and the locations that
perform the ordinary locations have ordinary shapes, and let one location perform a fragile one. The
rates `r` of the ordinary and of the fragile locations are mapped by `Kit.laneRate`. -/
theorem cutSim (har : ∀ σ, 0 < A.ar σ) {fr : A.Sh → Bool} (hw : ∀ z, fr (S.wait z).1 = false)
    (hfr : ∀ i r, fr ((S.core i).sh r) = true → fr (s.circ.prog.sh i) = true ∧ S.L i ≤ 1)
    {r : Bool → ℝ} (hr : 0 ≤ r) {k c : ℕ} (hc : ∀ i : Fin (s.n + 2), i.val < k ↔ S.τ i < c) :
    S.spec.CutSim.{w} (S.cut c) (fun x => r (fr (S.spec.circ.prog.sh x))) s k
      fun j => laneRate (per R D * ((R + 1) * 2)) r (fr (s.circ.prog.sh j)) := by
  classical
  have := S.nonempty_lines
  obtain ⟨J, hJ, Dec, hDec⟩ := S.refines.exists_isSpanDecoder (fun i j h h' =>
    S.indep_of_start h h') (T₀ := c * per R D) (k := k) fun x j hx => by
      rw [hc, ← own_time hx, Nat.div_lt_iff_lt_mul per_pos]
  refine ⟨ownBad S.time S.two_le_card S.own, (liftA S.ι).toLinearMap, J, hJ, Dec,
    map_one (liftA (Lb := Lb) S.ι),
    fun U hU => ?_, hDec, fun E _ _ Wt hW => ?_⟩
  · change (lift S.ι U)ᴴ * lift S.ι U = 1
    rw [lift_conjTranspose, ← lift_mul, hU, lift_one]
  · refine AmplitudeRep.isLocallyBounded_attr (fun x => S.own (timeEnum S.time S.two_le_card x))
      (fun Φ j => mem_filter.trans (and_iff_right (mem_univ _))) (fun x => hr _) (fun j => ?_) hW
    refine Eq.trans_le ?_ ((S.prod_own_le har hw hfr hr j).trans_eq (add_sub_cancel _ _).symm)
    exact prod_equiv (timeEnum S.time S.two_le_card) (fun x => by simp) fun _ _ => rfl

end Strip

/-! ### The compilation by a gadget table -/

section Compile

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] [Nonempty W] [Fintype Sc] [DecidableEq Sc] {Out : Type}
  {K : Kit A' A W Sc Rb} {s : KSpec A' Out} {k : ℕ}

omit [Nonempty W] [Fintype Sc] [DecidableEq Sc] in
/-- **The locations of the compiled circuit before the position of the location `k`** are those of
the gadgets and error corrections of the locations before `k`. -/
theorem lt_cutPos_iff {n : ℕ} {B M : Type} [Fintype B] [DecidableEq B]
    (C : ACircuit A' n B M Out) (x : Fin (K.nc C + 2)) :
    x.val < K.cutPos C k ↔ (K.csrc C (K.locE C x)).val < k := by
  have h1 : x ∈ (List.finRange (K.nc C + 2)).take (K.cutPos C k) ↔
      K.locE C x ∈ ((List.finRange (n + 2)).take k).flatMap (K.segL C) := by
    rw [← K.take_cutPos C k, List.mem_map]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, h⟩ => (K.locE C).injective h ▸ hy⟩
  have h2 : ∀ j, ∀ l ∈ K.segL C j, K.csrc C l = j := fun j l hl => by
    rcases l with ⟨j', i⟩ | ⟨b, i⟩ <;> exact Fin.ext (ckey_of_mem_segL hl)
  rw [← mem_take_finRange, h1, List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hl⟩
    rw [h2 j _ hl]
    exact mem_take_finRange.1 hj
  · intro h
    have h3 : K.locE C x ∈ K.allL C := by
      rw [← K.map_locE C]
      exact List.mem_map_of_mem (List.mem_finRange x)
    obtain ⟨j, -, hl⟩ := List.mem_flatMap.1 h3
    exact ⟨j, mem_take_finRange.2 (h2 j _ hl ▸ h), hl⟩

/-- **The compiled circuit of a circuit in time steps runs in time steps**, with a position between
two time steps. A time step of the circuit takes at most twice as many steps as the error correction
has locations. -/
theorem InTimeSteps.ftSpecCut {D : ℕ} (hK : K.InTimeSteps id) (h : s.InStepsCut k D) :
    (K.ftSpec s).InStepsCut (K.cutPos s.circ k) (D * (2 * (K.ne + 2))) := by
  obtain ⟨τ, c, h1, h2, h3, h7⟩ := h
  obtain ⟨τ', T, h4, h5, ⟨hT, hT'⟩, h6⟩ := hK.compile h1 h2
  refine ⟨τ', c * T, h4, h5, fun x => (lt_cutPos_iff s.circ x).trans ?_, fun x =>
    ((Nat.div_lt_iff_lt_mul hT).1 (h6 x ▸ h7 _)).trans_le (Nat.mul_le_mul_left _ (hT' ‹_›))⟩
  exact (h3 _).trans ((iff_of_eq (congrArg (· < c) (h6 x).symm)).trans
    (Nat.div_lt_iff_lt_mul hT))

/-- **The compiled circuit simulates the circuit**, with an operator before the location `k`
(Gottesman, Lemma 15.7, eqs. (15.62)-(15.69)), for the rates `Kit.fragTrunc`. -/
theorem cutSim_ftSpec [Inhabited Lb] {fr' : A'.Sh → Bool} {fr : A.Sh → Bool} {t : ℕ}
    (hF : K.IsFTF t fr')
    (hsz : ∀ σ, fr' σ = true → t + 1 ≤ K.ng σ + 2) (hl : K.FragLocal fr' fr) (ht : 1 ≤ t)
    {Q : A.Sh → Prop} {Q' : A'.Sh → Prop} (hQ : ∀ σ, Q' σ → K.Idle Q σ) (hk : k ≤ s.n + 2)
    (h0 : s.circ.FirstIn Q' 0) (h1 : s.circ.FirstIn Q' k) {r : Bool → ℝ} (hr : 0 ≤ r)
    (hq : 32 * K.recSize t * r false ≤ 1) (hx : 8 * r true ≤ 1) :
    (K.ftSpec s).CutSim.{w} (K.cutPos s.circ k)
      (fun x => r (fr ((K.ftSpec s).circ.prog.sh x))) s k
        fun j => fragTrunc (K.recSize t) t r (fr' (s.circ.prog.sh j)) :=
  ⟨K.badF s.circ fr' t, ⟨⟨K.logOp, logOp_add K⟩, logOp_smul K⟩, _, inferInstance, K.runDec s.circ,
    logOp_one K, fun _ hU => logOp_isometry K hU,
    fun U => isSpanDecoder_runDec_cut hF hsz hk (fun b j hj => hQ _ (h0 b j hj))
      (fun b j hj => hQ _ (h1 b j hj)) U,
    fun _ _ _ _ hW => isLocallyBounded_badF hl ht hr hq hx hW⟩

end Compile

end Kit

end HilbertMB

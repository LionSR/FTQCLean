/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UnivModel
import FTQCSkel.FT.Hamiltonian.PreModel

/-!
# The scheduled tower with magic states, with its prewaits

The levels `QHam.jlevelW` of the tower with injected magic states couple a qubit to the bath only
between its first and its last location (`QHam.Alive`). This file adds the prewaits of
`QHam.pfill` to a level: every qubit except the register qubits, which receive the raw magic
states, carries a plain wait at every step before its first location. A prewait carries no flag,
is ignored by the decoder and is owned by the owner of a location of the latest step at or
before its own, or by a location of minimal rank if there is none, so that the rank of the owner
stays a monotone function of the time step.

The register qubits keep no prewait. Their first location is the wait of the raw magic state,
and no preparation follows a coupling before it: it would act on the raw magic state, at a
number of steps that grows with the level, while the rates of `QHam.exists_rates_jpushW` allow
one location of the raw state there. A level with no location keeps no prewait either: a
prewait then has no location to be owned by.

## Main definitions

* `MInj.JLevel.preT`: the qubits without prewaits.
* `MInj.JLevel.pfillW`: a level with its prewaits along a schedule.
* `QHam.jlevelP`, `QHam.jtimeP`: the level `n` of the tower with its prewaits, and its schedule.
* `QHam.PreCoupled`: the qubits coupled to the bath at a step.

## Main statements

* `MInj.JLevel.jgood_pfillW`: the invariants of a level pass to the level with its prewaits.
* `MInj.JLevel.rank_pfillW`: the rank of the owner stays monotone in the time step.
* `QHam.preCoupled_iff`: a qubit is coupled from time `0` to its last location, a register qubit
  from its first location.
* `QHam.exists_ffHamModelP`: the Hamiltonian model with feed-forward of the level with its
  prewaits.

The coupling after the last location of a qubit, typically its measurement, is not added; see
the module docstring of `FTQCLean.FT.Hamiltonian.UnivThreshold`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309); Section 13.5 for the raw magic
states.
-/

open Matrix Finset

namespace QHam

open CSSTower MInj

variable {L Q : Type} [DecidableEq Q] [Fintype L] [Fintype Q]

/-- **The first location on a qubit without prewaits stays first** when the prewaits are
added. -/
theorem firstOn_pprog {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ) {T : Set Q}
    {q : Q} (hq : q ∈ T) {s : L} (h : FirstOn q s P) : FirstOn q (Sum.inl s) (pprog P τ T) := by
  have hmem : ((Sum.inl s : L ⊕ PCell P τ T), CSSTower.Op.wait q) ∈ pprog P τ T := by
    obtain ⟨P1, P2, he, -⟩ := h
    exact mem_pprog.mpr (Or.inl ⟨(s, .wait q), he ▸ List.mem_append_right _ List.mem_cons_self,
      rfl⟩)
  have hle : ∀ e ∈ pprog P τ T, q ∈ QCoh.opSupp e.2 → τ s ≤ ptime P τ T e.1 := by
    intro e he hqe
    rcases mem_pprog.mp he with ⟨y, hy, rfl⟩ | ⟨c, rfl⟩
    · exact le_of_firstOn hτ h hy hqe
    · simp only [QCoh.opSupp, Finset.mem_singleton] at hqe
      exact absurd (hqe ▸ hq) c.property.1
  obtain ⟨W1, W2, hW⟩ := List.append_of_mem hmem
  refine ⟨W1, W2, hW, fun e he hqe => ?_⟩
  have hs : IsSched (pprog P τ T) (ptime P τ T) := isSched_pprog hτ T
  rw [IsSched, hW] at hs
  have h1 : ptime P τ T e.1 < ptime P τ T (Sum.inl s) := (List.pairwise_append.mp hs).2.2 e he _
    List.mem_cons_self
    (Finset.not_disjoint_iff.mpr ⟨q, (mem_opSupp_iff_mem_supp _ _).mpr hqe, by simp [QCoh.opSupp]⟩)
  exact absurd h1 (not_lt.mpr
    (hle e (hW ▸ List.mem_append_left _ he) ((mem_opSupp_iff_mem_supp _ _).mpr hqe)))

/-- **Without a location at or before the step `j`**, `lastLoc τ j d` is the default `d`. -/
theorem lastLoc_of_forall_lt {L : Type} {τ : L → ℕ} {j : ℕ} (d : L) (h : ∀ l, j < τ l) :
    lastLoc τ j d = d :=
  dite_eq_right fun ⟨l, hl, _⟩ => absurd hl (not_le.mpr (h l))

end QHam

namespace MInj.JLevel

open CSSTower HTower STower ATower MTower MInj QCoh QHam

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The qubits without prewaits** of a level: the register qubits, which receive the raw magic
states; every qubit if the level has no location. -/
def preT (lv : JLevel A R) : Set lv.B.Q :=
  {q | q ∈ Set.range lv.ι ∨ IsEmpty lv.B.L}

omit [Fintype R] [DecidableEq R] in
/-- The register qubits have no prewaits. -/
theorem range_subset_preT (lv : JLevel A R) : Set.range lv.ι ⊆ lv.preT :=
  fun _ h => Or.inl h

omit [Fintype R] [DecidableEq R] in
/-- A qubit with prewaits lies in a level with a location. -/
theorem nonempty_of_notMem_preT (lv : JLevel A R) {q : lv.B.Q} (h : q ∉ lv.preT) :
    Nonempty lv.B.L :=
  not_isEmpty_iff.mp fun he => h (Or.inr he)

omit [Fintype R] [DecidableEq R] in
/-- In a level with a location, the qubits without prewaits are the register qubits. -/
theorem mem_preT_iff (lv : JLevel A R) [Nonempty lv.B.L] (q : lv.B.Q) :
    q ∈ lv.preT ↔ q ∈ Set.range lv.ι := by
  simp [preT]

/-- **A location of minimal rank** of a level with a location. -/
noncomputable def minLoc (lv : JLevel A R) (h : Nonempty lv.B.L) : lv.B.L :=
  haveI := h
  (Finite.exists_min fun l : lv.B.L => A.rk (lv.own l)).choose

omit [Fintype R] [DecidableEq R] in
/-- The owner of the location `minLoc` has minimal rank. -/
theorem minLoc_le (lv : JLevel A R) (h : Nonempty lv.B.L) (l : lv.B.L) :
    A.rk (lv.own (lv.minLoc h)) ≤ A.rk (lv.own l) :=
  haveI := h
  (Finite.exists_min fun l : lv.B.L => A.rk (lv.own l)).choose_spec l

/-- **A level with its prewaits** along a schedule `τ`: a plain wait at every step before the
first location on every qubit outside `lv.preT`. The prewaits carry no flag and are ignored by
the decoder; a prewait is owned by the owner of a location of the latest step at or before its
own, or by a location of minimal rank if there is none. -/
noncomputable def pfillW (lv : JLevel A R) (τ : lv.B.L → ℕ) : JLevel A R where
  B := pfill lv.B τ lv.preT
  hadK κ := Sum.elim (lv.hadK κ) fun _ => false
  phK κ := Sum.elim (lv.phK κ) fun _ => false
  roK κ ρ := lv.roK κ fun l => ρ (Sum.inl l)
  own := Sum.elim lv.own fun c : PCell lv.B.prog τ lv.preT =>
    lv.own (lastLoc τ c.val.1 (lv.minLoc (lv.nonempty_of_notMem_preT c.property.1)))
  ι := lv.ι
  wl r := Sum.inl (lv.wl r)

/-- The circuit of a logical record of a level with its prewaits is the circuit of the record
with its prewaits. -/
theorem slice_pfillW (lv : JLevel A R) (τ : lv.B.L → ℕ) (σ : Matrix (R → F2) (R → F2) ℂ)
    (κ : A.C.L → Bool) :
    ((lv.pfillW τ).toI σ).slice κ = pfill ((lv.toI σ).slice κ) τ lv.preT :=
  rfl

/-- The decoder of a level with its prewaits reads the cells of the level. -/
theorem dec_pfillW (lv : JLevel A R) (τ : lv.B.L → ℕ) (σ : Matrix (R → F2) (R → F2) ℂ)
    (ρ : (lv.pfillW τ).B.L → Bool) :
    ((lv.pfillW τ).toI σ).dec ρ = (lv.toI σ).dec fun l => ρ (Sum.inl l) :=
  rfl

omit [Fintype R] [DecidableEq R] in
/-- The owner of a location of a level with its prewaits is the owner of a location `a` of the
level performed at the latest step at or before its own, or, if there is no location at or before
its step, of a location of minimal rank. -/
theorem exists_own_pfillW {lv : JLevel A R} {τ : lv.B.L → ℕ} (x : (lv.pfillW τ).B.L) :
    ∃ a, (lv.pfillW τ).own x = lv.own a ∧
      (∀ l, τ l ≤ ptime lv.B.prog τ lv.preT x → τ l ≤ τ a) ∧
      (τ a ≤ ptime lv.B.prog τ lv.preT x ∨ ∀ l, A.rk (lv.own a) ≤ A.rk (lv.own l)) := by
  rcases x with l | c
  · exact ⟨l, rfl, fun _ h => h, Or.inl le_rfl⟩
  · refine ⟨_, rfl, ?_⟩
    by_cases hex : ∃ l, τ l ≤ (c.val.1 : ℕ)
    · obtain ⟨h1, h2⟩ := lastLoc_spec (lv.minLoc (lv.nonempty_of_notMem_preT c.property.1)) hex
      exact ⟨h2, Or.inl h1⟩
    · push Not at hex
      rw [lastLoc_of_forall_lt _ hex]
      exact ⟨fun l hl => absurd hl (not_le.mpr (hex l)), Or.inr (lv.minLoc_le _)⟩

omit [Fintype R] [DecidableEq R] in
/-- **The rank of the owner stays monotone in the time step** when the prewaits are added. -/
theorem rank_pfillW {lv : JLevel A R} {τ : lv.B.L → ℕ}
    (hrk : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → τ l < τ l')
    (x y : (lv.pfillW τ).B.L)
    (h : A.rk ((lv.pfillW τ).own x) < A.rk ((lv.pfillW τ).own y)) :
    ptime lv.B.prog τ lv.preT x < ptime lv.B.prog τ lv.preT y := by
  obtain ⟨a, ha, hmx, -⟩ := exists_own_pfillW x
  obtain ⟨b, hb, -, hby⟩ := exists_own_pfillW y
  rw [ha, hb] at h
  have hab := hrk a b h
  by_contra hle
  rcases hby with hby | hmin
  · have := hmx b (hby.trans (not_lt.mp hle))
    omega
  · exact absurd h (not_lt.mpr (hmin a))

omit [Fintype R] [DecidableEq R] in
/-- **The invariants of a level pass to the level with its prewaits**, along a schedule of the
level in which the rank of the owner of a location is a monotone function of its time step. -/
theorem jgood_pfillW {lv : JLevel A R} (hg : JGood A lv) {τ : lv.B.L → ℕ}
    (hτ : IsSched lv.B.prog τ)
    (hrk : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → τ l < τ l') :
    JGood A (lv.pfillW τ) where
  flags κ κ' s h := by
    rcases s with l | c
    · exact hg.flags κ κ' l h
    · exact ⟨rfl, rfl⟩
  sorted := (sorted_pprog lv.B.prog τ lv.preT).imp fun {x y} h =>
    not_lt.mp fun h' => (not_lt.mpr h) (rank_pfillW hrk _ _ h')
  ro κ κ' ρ ρ' i hκ hρ := hg.ro κ κ' _ _ i hκ fun t ht => hρ (Sum.inl t) ht
  inj := hg.inj
  pf κ := by
    have e : (fun l => (lv.pfillW τ).hadK κ l || (lv.pfillW τ).phK κ l) =
        Sum.elim (fun l => lv.hadK κ l || lv.phK κ l) fun _ => false := by
      funext x
      rcases x with l | c <;> rfl
    rw [e]
    exact prepFirstH_pprog hτ (hg.pf κ) lv.preT
  first r := firstOn_pprog hτ (lv.range_subset_preT ⟨r, rfl⟩) (hg.first r)
  wlf κ r := hg.wlf κ r
  wlinj := Sum.inl_injective.comp hg.wlinj
  minr r t := by
    rcases t with l | c
    · exact hg.minr r l
    · exact hg.minr r _

end MInj.JLevel

namespace QHam

open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The level `n` of the scheduled tower with injected magic states, with its prewaits.** -/
noncomputable def jlevelP (M : MagicIn A R) (n : ℕ) : JLevel A R :=
  (jlevelW M n).pfillW (jtimeW M n)

/-- The schedule of the level `n` with its prewaits. -/
noncomputable def jtimeP (M : MagicIn A R) (n : ℕ) : (jlevelP M n).B.L → ℕ :=
  ptime (jlevelW M n).B.prog (jtimeW M n) (jlevelW M n).preT

/-- **The level `n` with its prewaits is good.** -/
theorem jgood_levelP (M : MagicIn A R) (n : ℕ) : JGood A (jlevelP M n) :=
  JLevel.jgood_pfillW (jgood_levelW M n) (isSched_jtimeW M n) (rank_jtimeW M n)

/-- **The rank of the owner is monotone in the time step** on the level `n` with its
prewaits. -/
theorem rank_jtimeP (M : MagicIn A R) (n : ℕ) (x y : (jlevelP M n).B.L)
    (h : A.rk ((jlevelP M n).own x) < A.rk ((jlevelP M n).own y)) :
    jtimeP M n x < jtimeP M n y :=
  JLevel.rank_pfillW (rank_jtimeW M n) x y h

omit [Fintype R] [DecidableEq R] in
/-- **The qubits of a level coupled to the bath at the step `j`** once its prewaits are added
along `τ`: the alive qubits, and the qubits with prewaits before their first location. -/
def PreCoupled (lv : JLevel A R) (τ : lv.B.L → ℕ) (j : ℕ) (q : lv.B.Q) : Prop :=
  Alive lv.B.prog τ j q ∨ (q ∉ lv.preT ∧ Fresh lv.B.prog τ j q)

omit [Fintype R] [DecidableEq R] in
/-- **The coupled qubits, in words**: in a level with a location, a qubit is coupled at the step
`j` exactly when it is not done at `j` and, if it is a register qubit, its first location is at
`j` or before. A qubit is coupled from time `0` to its last location, a register qubit from its
first location to its last. -/
theorem preCoupled_iff (lv : JLevel A R) (τ : lv.B.L → ℕ) [Nonempty lv.B.L] (j : ℕ)
    (q : lv.B.Q) : PreCoupled lv τ j q ↔
      ¬ Done lv.B.prog τ j q ∧ (q ∈ Set.range lv.ι → ¬ Fresh lv.B.prog τ j q) := by
  rw [PreCoupled, JLevel.mem_preT_iff]
  by_cases hq : q ∈ Set.range lv.ι
  · simp only [hq, not_true_eq_false, false_and, or_false, forall_const, Alive, Done, Fresh]
    push Not
    exact ⟨fun ⟨⟨x, hx, hqx, hxj⟩, y, hy, hqy, hjy⟩ => ⟨fun _ => ⟨y, hy, hqy, hjy⟩,
      ⟨x, hx, hqx, hxj⟩⟩, fun ⟨hd, x, hx, hqx, hxj⟩ => ⟨⟨x, hx, hqx, hxj⟩, hd ⟨x, hx, hqx⟩⟩⟩
  · simp only [hq, not_false_eq_true, true_and, IsEmpty.forall_iff, and_true, Alive, Done,
      Fresh]
    push Not
    constructor
    · rintro (⟨-, y, hy, hqy, hjy⟩ | h) _
      · exact ⟨y, hy, hqy, hjy⟩
      · obtain ⟨x, hx, hqx⟩ := ‹∃ x ∈ lv.B.prog, q ∈ opSupp x.2›
        exact ⟨x, hx, hqx, (h x hx hqx).le⟩
    · intro h
      by_cases hf : ∀ x ∈ lv.B.prog, q ∈ opSupp x.2 → j < τ x.1
      · exact Or.inr hf
      · push Not at hf
        obtain ⟨x, hx, hqx, hxj⟩ := hf
        exact Or.inl ⟨⟨x, hx, hqx, hxj⟩, h ⟨x, hx, hqx⟩⟩

omit [Fintype R] [DecidableEq R] in
/-- **The busy qubits of a level with its prewaits are the coupled ones**, below the number of
steps, along a schedule in which a location acts on every alive qubit at every step. -/
theorem busy_pfillW_iff (lv : JLevel A R) (τ : lv.B.L → ℕ) (hfull : IsFull lv.B.prog τ) {j : ℕ}
    (hj : j < wsteps τ) (q : lv.B.Q) :
    Busy (lv.pfillW τ).B.prog (ptime lv.B.prog τ lv.preT) j q ↔ PreCoupled lv τ j q := by
  change Busy (pprog lv.B.prog τ lv.preT) _ j q ↔ _
  rw [busy_pprog_iff]
  simp only [hj, true_and, PreCoupled]
  exact or_congr_left ⟨fun ⟨x, hx, hxj, hq⟩ => ⟨⟨x, hx, hq, hxj.le⟩, ⟨x, hx, hq, hxj.ge⟩⟩,
    hfull j q⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
/-- **The Hamiltonian model of Definition 15.2 on the level `n` of the scheduled tower with its
prewaits.** For any continuous self-adjoint Hamiltonian `HB` of the bath and any continuous
self-adjoint coupling `g q` of each qubit `q` to the bath of norm at most `η`, there is a
Hamiltonian model with feed-forward of the level `n` with its prewaits, its schedule and the
bath `HB`, with coupling terms of norm at most `η`, at most two of them at every location, whose
sum at every time is the sum of the `g q` over the coupled qubits (`QHam.preCoupled_iff`): every
qubit from time `0` to its last location, a register qubit from its first location.

Restricted relative to Definition 15.2: a qubit is not coupled after its last location, a
register qubit not before its first location. -/
theorem exists_ffHamModelP (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (n : ℕ)
    (HB : ℝ → CoherentTower.Op (Cfg (jlevelP M n).B.L (jlevelP M n).B.Q) H)
    (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc (jlevelP M n).B.L H (∅ : Finset (jlevelP M n).B.Q))
    (hBc : Continuous HB)
    (g : (jlevelP M n).B.Q → ℝ → CoherentTower.Op (Cfg (jlevelP M n).B.L (jlevelP M n).B.Q) H)
    (hgs : ∀ q s, IsSelfAdjoint (g q s)) (hgm : ∀ q s, g q s ∈ qloc (jlevelP M n).B.L H {q})
    (hgc : ∀ q, Continuous (g q)) {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ Mh : FFHamModel ((jlevelP M n).toI σ) H (Fintype.card (jlevelP M n).B.Q - 1),
      Mh.time = jtimeP M n ∧ Mh.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η) ∧
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) ∧
      ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, Mh.hSB a (j + s) =
        ∑ q with PreCoupled (jlevelW M n) (jtimeW M n) j q, g q (j + s) := by
  obtain ⟨M₀, hst, htime, hHB, hη', hcount, hsum⟩ :=
    exists_hamModel_sched (jlevelP M n).B (jtimeP M n) (wsteps (jtimeW M n))
      (isSched_pprog (isSched_jtimeW M n) _) (sorted_pprog _ _ _) (ptime_lt _ _ _)
      (Nat.succ_pos _) HB hB hBm hBc g hgs hgm hgc hη hgη
  obtain ⟨Mh, h1, h2, h3, h4, h5⟩ := exists_ffHamModel_of_hamModel
    ((jgood_levelP M n).igood hσ) M₀ fun l l' h => by rw [htime]; exact rank_jtimeP M n l l' h
  refine ⟨Mh, h2.trans htime, h3.trans hHB, ?_, ?_, fun j hj s hs => ?_⟩
  · rw [h1, h4]
    exact hη'
  · rw [h1, h5]
    exact hcount
  · rw [h1, h4] at *
    refine (hsum j hj s hs).trans ?_
    rw [sum_filter, sum_filter]
    exact sum_congr rfl fun q _ =>
      if_congr (busy_pfillW_iff _ _ (isFull_jtimeW M n) (hst ▸ hj) q) rfl rfl

end QHam

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.CodeCells
import FTQCLean.FT.Hamiltonian.UniformDecoder.Lift
import FTQCLean.FT.Hamiltonian.UniformDecoder.SymFr
import FTQCLean.FT.Hamiltonian.UniformDecoder.Exact
import FTQCLean.FT.Hamiltonian.UniformDecoder.Supp
import FTQCLean.FT.Hamiltonian.UniformDecoder.Prepared
import FTQCLean.FT.Hamiltonian.UniformDecoder.LiftXRun

/-!
# Lemma 15.7: the lift of the exact frames on the ideal run

An exact frame of `E` (`QHam.xfr`) lifts to the simulation: with a fixed word of odd weight of
the Hamming code on every block, the transversal gates commute exactly with the lifted Pauli
operator, phase included, and on the configurations of the ideal run the phase of the lifted
frame is the phase of the frame of `E` at the decoded configuration (`QHam.lift_xfr`).

The change of basis of the decoder is handled once (`QHam.lift_of_frame`): a stabilizer of the
ideal run of the simulation whose flips and `X` part are those of the frame `QHam.flFrame` of
the flips of the blocks, and whose phase is that of `QHam.flFrame` times a phase that the change
of basis does not see, gives the lift as soon as that phase is the phase of the frame of `E` at
the decoded configuration on the configurations of the ideal run.

## Main statements

* `QHam.decB_mul`: the change of basis of the decoder does not see the other coordinates.
* `QHam.runB0_eq_of_frame`, `QHam.lift_of_frame`: the lift from a stabilizer of the simulation.
* `QHam.lift_xfr`: the lift of an exact frame on the ideal run.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The change of basis of the decoder -/

/-- **The Hadamard transform of the cells of `C` does not see a phase that depends on the
other coordinates**: if `φ` takes the value `φ p` at every configuration that agrees with `p`
off `C`, multiplying by `φ` commutes with the transform at `p`. -/
theorem cellHad_mul_of_agree {L Q : Type} [Fintype L] [DecidableEq L] (C : Finset L)
    (φ ξ : Cfg L Q → ℂ) (p : Cfg L Q)
    (h : ∀ s : L → Bool, (∀ l, l ∉ C → s l = p.1 l) → φ (s, p.2) = φ p) :
    cellHad C (fun r => φ r * ξ r) p = φ p * cellHad C ξ p := by
  rw [cellHad_apply, cellHad_apply, mul_left_comm, mul_sum _ _ (φ p)]
  refine congrArg (_ * ·) (sum_congr rfl fun s _ => ?_)
  split_ifs with hs
  · rw [h s hs]
    ring
  · simp

/-- **The change of basis of the decoder does not see a phase that depends on the other
coordinates**: multiplying by a function of the configuration that depends neither on the
cells of `QHam.prepCells` nor on the measured ancillas commutes with `QHam.decB`. -/
theorem decB_mul (E : STower.Circuit Out) (σ : E.L → ℕ)
    (φ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ)
    (hφ : ∀ p p' : Cfg (ftW E σ).L (ftW E σ).Q, (∀ l, l ∉ prepCells E σ → p.1 l = p'.1 l) →
      (∀ y, (∀ l i, ancQub E σ l i ≠ y) → p.2 y = p'.2 y) → φ p = φ p')
    (ξ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    decB E σ (fun r => φ r * ξ r) p = φ p * decB E σ ξ p := by
  have hm : ∀ y, (∀ l i, ancQub E σ l i ≠ y) → mCopy E σ p.1 y = 0 := fun y hy =>
    sum_eq_zero fun l _ => sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => absurd h.2 (hy l i)
  have hp : φ (mShift E σ p) = φ p :=
    hφ _ _ (fun _ _ => rfl) fun y hy => by simp [mShift, hm y hy]
  change mSign E σ p * cellHad (prepCells E σ) (fun r => φ r * ξ r) (mShift E σ p) =
    φ p * (mSign E σ p * cellHad (prepCells E σ) ξ (mShift E σ p))
  rw [cellHad_mul_of_agree (prepCells E σ) φ ξ (mShift E σ p) fun s hs =>
    hφ (s, (mShift E σ p).2) (mShift E σ p) hs fun _ _ => rfl, hp]
  ring

/-- **The ideal run in the basis of the decoder from a stabilizer of the simulation**: a frame
`U` that fixes the ideal run of the simulation, with the flips and the `X` part of the frame
`QHam.flFrame E σ T x` of a flip after the change of basis, and with the phase of that frame
times a phase `φ` that the change of basis does not see, gives the ideal run in the basis of
the decoder at a configuration as `φ` times its value at the configuration flipped by `T` and
`x`. -/
theorem runB0_eq_of_frame (E : STower.Circuit Out) (σ : E.L → ℕ) (T : (ftW E σ).L → Bool)
    (x : (ftW E σ).Q → F2)
    (hx : ∀ l i, measKind E l = some true → x (ancQub E σ l i) = 0)
    (U : PFrame (ftW E σ).L (ftW E σ).Q)
    (hU : U.act (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)))
    (hfl : U.flip = (flFrame E σ T x).flip) (hpx : U.pauli.x = (flFrame E σ T x).pauli.x)
    (φ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ)
    (hφ : ∀ p, U.mono p = φ p * (flFrame E σ T x).mono p)
    (hinv : ∀ p p' : Cfg (ftW E σ).L (ftW E σ).Q, (∀ l, l ∉ prepCells E σ → p.1 l = p'.1 l) →
      (∀ y, (∀ l i, ancQub E σ l i ≠ y) → p.2 y = p'.2 y) → φ p = φ p')
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    runB0 E σ p = φ p * runB0 E σ (p.1 + T, p.2 + x) := by
  set R := runC (ftW E σ).prog (idealM (ftW E σ))
  have hsh : U.shiftE = (flFrame E σ T x).shiftE := by
    simp only [PFrame.shiftE, hfl, hpx]
  have hact : U.act R = fun r => φ r * (flFrame E σ T x).act R r := by
    rw [PFrame.act_eq_mono, PFrame.act_eq_mono, hsh]
    funext r
    rw [hφ, mul_assoc]
  rw [runB0_eq_decB]
  calc decB E σ R p = decB E σ (U.act R) p := by rw [hU]
    _ = φ p * decB E σ ((flFrame E σ T x).act R) p := by rw [hact]; exact decB_mul E σ φ hinv _ p
    _ = φ p * decB E σ R (p.1 + T, p.2 + x) := by rw [decB_shift E σ T x hx]

/-! ### The flips of the blocks -/

/-- The cells flipped by the flips of a list of blocks of the \*-decoder by representatives. -/
noncomputable def flLCells (E : STower.Circuit Out) (σ : E.L → ℕ)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) : (ftW E σ).L → Bool :=
  (is.map fun i => blkT E σ i (oddRep (o i))).sum

/-- The qubits flipped by the flips of a list of blocks of the \*-decoder by representatives. -/
noncomputable def flLQubs (E : STower.Circuit Out) (σ : E.L → ℕ)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) : (ftW E σ).Q → F2 :=
  (is.map fun i => blkX E σ i (oddRep (o i))).sum

/-- **The flips of a list of blocks of the \*-decoder** by representatives are the flip of the
cells `QHam.flLCells` and of the qubits `QHam.flLQubs`. -/
theorem starFam_flL_eq (E : STower.Circuit Out) (σ : E.L → ℕ)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).flL o is p = (p.1 + flLCells E σ o is, p.2 + flLQubs E σ o is) := by
  induction is with
  | nil => simp [BlockFam.flL, flLCells, flLQubs]
  | cons i is ih =>
    change (starFam E σ).fl i _ ((starFam E σ).flL o is p) = _
    rw [ih, starFam_fl_eq]
    simp only [flLCells, flLQubs, List.map_cons, List.sum_cons]
    exact Prod.ext (add_right_comm _ _ _ |>.trans (add_assoc _ _ _))
      (add_right_comm _ _ _ |>.trans (add_assoc _ _ _))

/-- The flips of the blocks do not touch the measured ancillas. -/
theorem flLQubs_ancQub (E : STower.Circuit Out) (σ : E.L → ℕ)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) (l : E.L) (j : Fin 7) :
    flLQubs E σ o is (ancQub E σ l j) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [flLQubs, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
    rw [blkX_ancQub, ih, add_zero]

/-- **The lift of a frame of `E` from a stabilizer of the simulation** (Lemma 15.7, eq. (15.63),
the change of basis of the decoder): if a frame `U` that fixes the ideal run of the simulation
has the flips and the `X` part of the frame `QHam.flFrame` of the flips of the blocks that `t`
flips by the representatives `o`, and the phase of that frame times a nowhere-zero phase `φ`
that the change of basis does not see and that is, on the configurations of the ideal run, the
phase of `W` at the decoded configuration, then the ideal run in the basis of the decoder is
its value at the flipped configuration times this phase. -/
theorem lift_of_frame (E : STower.Circuit Out) (σ : E.L → ℕ) (t : Cfg E.L E.Q)
    (W : PFrame E.L E.Q) (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (U : PFrame (ftW E σ).L (ftW E σ).Q)
    (hU : U.act (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)))
    (hfl : U.flip = (flFrame E σ (flLCells E σ o (flipped E t)) (flLQubs E σ o (flipped E t))).flip)
    (hpx : U.pauli.x =
      (flFrame E σ (flLCells E σ o (flipped E t)) (flLQubs E σ o (flipped E t))).pauli.x)
    (φ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ)
    (hφ : ∀ p, U.mono p =
      φ p * (flFrame E σ (flLCells E σ o (flipped E t)) (flLQubs E σ o (flipped E t))).mono p)
    (hinv : ∀ p p' : Cfg (ftW E σ).L (ftW E σ).Q, (∀ l, l ∉ prepCells E σ → p.1 l = p'.1 l) →
      (∀ y, (∀ l i, ancQub E σ l i ≠ y) → p.2 y = p'.2 y) → φ p = φ p')
    (h0 : ∀ p, φ p ≠ 0)
    (hsupp : ∀ p, runB0 E σ p ≠ 0 → φ p = W.mono ((starFam E σ).dCfg (IsLive E) p)) :
    (∀ p, runB0 E σ p = 0 → runB0 E σ ((starFam E σ).flL o (flipped E t) p) = 0) ∧
      ∀ p, runB0 E σ p ≠ 0 →
        runB0 E σ p = W.mono ((starFam E σ).dCfg (IsLive E) p) *
          runB0 E σ ((starFam E σ).flL o (flipped E t) p) := by
  have key : ∀ p, runB0 E σ p = φ p * runB0 E σ ((starFam E σ).flL o (flipped E t) p) :=
    fun p => by
      rw [starFam_flL_eq]
      exact runB0_eq_of_frame E σ _ _ (fun l j _ => flLQubs_ancQub E σ o _ l j) U hU hfl hpx φ hφ
        hinv p
  refine ⟨fun p hp => ?_, fun p hp => by rw [← hsupp p hp]; exact key p⟩
  have := key p
  rw [hp, eq_comm, mul_eq_zero] at this
  exact this.resolve_left (h0 p)

/-! ### The flips of the blocks on the cells of the gadgets -/

section Blocks

/-- The cells of a gadget read by the word `0` are none. -/
theorem gadCell_zero {Q : Type} (op : Op Q) (g : HLoc) : gadCell op 0 g = false := by
  rcases op with q | ⟨a, b, h⟩ | q | q <;>
    rcases g with ((⟨c, i | j⟩ | ⟨j, b', i⟩) | ⟨b', i⟩) <;>
    first | rfl | exact Bool.and_false _

/-- A location that is neither a preparation nor a measurement has no cell read by a word. -/
theorem gadCell_opOf_of_not_live (E : STower.Circuit Out) {l : E.L} (hl : ¬ IsLive E l)
    (w : W7) (g : HLoc) : gadCell (opOf E.fixC l) w g = false := by
  obtain ⟨⟨l', op⟩, hx, rfl⟩ := List.mem_map.mp (E.fixC.complete l)
  have ho : opOf E.fixC l' = op := opOf_eq' E.fixC hx
  change gadCell (opOf E.fixC l') w g = false
  rw [ho]
  rcases op with q | ⟨a, b, h⟩ | q | q
  · exact absurd ⟨_, hx, rfl, Or.inl ⟨q, rfl⟩⟩ hl
  · rcases g with ((⟨c, i | j⟩ | ⟨j, b', i⟩) | ⟨b', i⟩) <;> rfl
  · exact absurd ⟨_, hx, rfl, Or.inr ⟨q, rfl⟩⟩ hl
  · rcases g with ((⟨c, i | j⟩ | ⟨j, b', i⟩) | ⟨b', i⟩) <;> rfl

/-- **The cells of the block of a live location on its gadget** are the cells `QHam.gadCell` of
its operation. -/
theorem cellWord_liveCell_gs (E : STower.Circuit Out) (σ : E.L → ℕ) {l : E.L} (hl : IsLive E l)
    (u : W7) (g : HLoc) :
    cellWord (liveCell E σ l) u (Sum.inl (gs E.fixC.prog l g)) = gadCell (opOf E.fixC l) u g := by
  obtain ⟨⟨l', op⟩, hx, hl', hop⟩ := hl
  change l' = l at hl'
  subst hl'
  have ho : opOf E.fixC l' = op := opOf_eq' E.fixC hx
  rcases hop with ⟨q, hq⟩ | ⟨q, hq⟩
  · change op = .prep q at hq
    subst hq
    have hc : liveCell E σ l' = prepCell E σ l' := by unfold liveCell; rw [ho]
    rw [hc, ho]
    by_cases hg : ∃ i, g = Sum.inl (Sum.inl (0, Sum.inl i))
    · obtain ⟨i, rfl⟩ := hg
      exact cellWord_apply (prepCell_injective E σ l') u i
    · refine (cellWord_apply_of_ne u fun j he => hg ⟨j, ?_⟩).trans ?_
      · exact ((gs_inj (Sum.inl.inj he)).2).symm
      · rcases g with ((⟨c, i | j⟩ | ⟨j, b', i⟩) | ⟨b', i⟩) <;> try rfl
        have hc0 : c ≠ 0 := fun h => hg ⟨i, by rw [h]⟩
        simp [gadCell, hc0]
  · change op = .meas q at hq
    subst hq
    have hc : liveCell E σ l' = measCell E σ l' := by unfold liveCell; rw [ho]
    rw [hc, ho]
    by_cases hg : ∃ i, g = Sum.inr (true, i)
    · obtain ⟨i, rfl⟩ := hg
      exact (cellWord_apply (measCell_injective E σ l') u i).trans (Bool.true_and _).symm
    · refine (cellWord_apply_of_ne u fun j he => hg ⟨j, ?_⟩).trans ?_
      · exact ((gs_inj (Sum.inl.inj he)).2).symm
      · rcases g with ((⟨c, i | j⟩ | ⟨j, b', i⟩) | ⟨b', i⟩) <;> try rfl
        have hb : b' = false := by
          cases b'
          · rfl
          · exact absurd ⟨i, rfl⟩ hg
        rw [hb]
        rfl

/-- **The cells flipped by the blocks that a shift flips**, with the representative `λ` on every
block: on the gadget of every location the cells `QHam.gadCell` read by `λ` times the flip of
the location, and none on the EC gadgets. -/
theorem flLCells_inl (E : STower.Circuit Out) (σ : E.L → ℕ) (t : Cfg E.L E.Q)
    (s : Site E.fixC.prog) :
    flLCells E σ (fun _ => some 6) (flipped E t) (Sum.inl s) =
      gadFn (opOf E.fixC) (fun l => lamB (t.1 l)) s := by
  rw [flLCells, flipped, Finset.sum_map_toList]
  refine (Finset.sum_apply (Sum.inl s) _ _).trans ?_
  have hz : ∀ (l : {l : E.L // IsLive E l}) (s' : Site E.fixC.prog),
      (∀ i, liveCell E σ l.val i ≠ Sum.inl s') →
        blkT E σ (Sum.inl l : {l : E.L // IsLive E l} ⊕ E.Q) (oddRep (some 6)) (Sum.inl s') =
          false :=
    fun l s' h => cellWord_apply_of_ne (oddRep (some 6)) h
  rcases s with s | ⟨l₀, g⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    rcases i with l | q
    · refine hz l _ fun j he => ?_
      rcases liveCell_eq E σ l.val with hc | hc <;> rw [hc] at he <;>
        exact Sum.inr_ne_inl (Sum.inl.inj he)
    · rfl
  change _ = gadCell (opOf E.fixC l₀) (lamB (t.1 l₀)) g
  have hne : ∀ i ∈ univ.filter fun i => cfgIdx (IsLive E) t i = true,
      (∀ h : IsLive E l₀, i ≠ Sum.inl ⟨l₀, h⟩) →
        blkT E σ i (oddRep (some 6)) (Sum.inl (gs E.fixC.prog l₀ g)) = false := by
    rintro (l | q) - hi
    · have hl : l.val ≠ l₀ := fun e => hi (e ▸ l.property) (by subst e; rfl)
      exact hz l _ fun i => liveCell_ne σ hl i g
    · rfl
  by_cases hl : IsLive E l₀
  · cases ht : t.1 l₀
    · refine (Finset.sum_eq_zero fun i hi => hne i hi fun h e => ?_).trans ?_
      · subst e
        have h2 := (Finset.mem_filter.mp hi).2
        change t.1 l₀ = true at h2
        rw [ht] at h2
        exact Bool.false_ne_true h2
      · rw [show lamB false = 0 from rfl, gadCell_zero]
        rfl
    · have hmem : (Sum.inl ⟨l₀, hl⟩ : {l : E.L // IsLive E l} ⊕ E.Q) ∈
          univ.filter fun i => cfgIdx (IsLive E) t i = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
      refine (Finset.sum_eq_single (Sum.inl ⟨l₀, hl⟩) (fun i hi hne' => hne i hi fun _ e => hne' e)
        (fun hn => (hn hmem).elim)).trans ?_
      exact cellWord_liveCell_gs E σ hl _ g
  · exact (Finset.sum_eq_zero fun i hi => hne i hi fun h => absurd h hl).trans
      (gadCell_opOf_of_not_live E hl _ g).symm

end Blocks
/-! ### The flips of the blocks on the qubits and on the measured ancillas -/

section Qubits

/-- A sum over the measured ancillas, at one of them. -/
theorem sum_ite_ancQub (E : STower.Circuit Out) (σ : E.L → ℕ) (P : E.L → Prop)
    [DecidablePred P] (f : E.L → Fin 7 → F2) (l : E.L) (i : Fin 7) :
    (∑ l' : E.L, ∑ j : Fin 7,
      if P l' ∧ ancQub E σ l' j = ancQub E σ l i then f l' j else 0) =
      if P l then f l i else 0 := by
  rw [Finset.sum_eq_single l (fun l' _ hl' => Finset.sum_eq_zero fun j _ =>
      ite_eq_right_iff.mpr fun h => absurd (ancQub_inj h.2).1 hl')
      (fun h => absurd (Finset.mem_univ l) h),
    Finset.sum_eq_single i
      (fun j _ hj => ite_eq_right_iff.mpr fun h => absurd (ancQub_inj h.2).2 hj)
      (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- A sum over the measured ancillas, at a qubit that is none of them. -/
theorem sum_ite_ancQub_of_ne (E : STower.Circuit Out) (σ : E.L → ℕ) (P : E.L → Prop)
    [DecidablePred P] (f : E.L → Fin 7 → F2) {r : (ftW E σ).Q}
    (hr : ∀ l i, ancQub E σ l i ≠ r) :
    (∑ l' : E.L, ∑ j : Fin 7, if P l' ∧ ancQub E σ l' j = r then f l' j else 0) = 0 :=
  Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j _ =>
    ite_eq_right_iff.mpr fun h => absurd h.2 (hr l j)

/-- The blocks flip no qubit outside the data blocks. -/
theorem flLQubs_of_ne (E : STower.Circuit Out) (σ : E.L → ℕ)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7)) {r : (ftW E σ).Q}
    (hr : ∀ q i, dataQub E σ q i ≠ r) :
    ∀ is : List ({l : E.L // IsLive E l} ⊕ E.Q), flLQubs E σ o is r = 0
  | [] => rfl
  | i :: is => by
    have ih := flLQubs_of_ne E σ o hr is
    simp only [flLQubs, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
    rw [ih, add_zero]
    rcases i with l | q
    · rfl
    · exact qubWord_apply_of_ne _ fun j => hr q j

/-- The blocks flip no cell outside the cells of the blocks of the live locations. -/
theorem flLCells_of_ne (E : STower.Circuit Out) (σ : E.L → ℕ)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7)) {c : (ftW E σ).L}
    (hc : ∀ l i, liveCell E σ l i ≠ c) :
    ∀ is : List ({l : E.L // IsLive E l} ⊕ E.Q), flLCells E σ o is c = false
  | [] => rfl
  | i :: is => by
    have ih := flLCells_of_ne E σ o hc is
    simp only [flLCells, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
    rw [ih]
    rcases i with l | q
    · exact (congrArg (· + false) (cellWord_apply_of_ne _ fun j => hc l.val j)).trans rfl
    · rfl

/-- **The qubits of a data block flipped by the blocks that a shift flips**, with the
representative `λ`: the word `λ` on the data block of every qubit whose `X` bit the shift
flips. -/
theorem flLQubs_dataQub (E : STower.Circuit Out) (σ : E.L → ℕ) (t : Cfg E.L E.Q) (q : E.Q)
    (i : Fin 7) :
    flLQubs E σ (fun _ => some 6) (flipped E t) (dataQub E σ q i) =
      F2.ofBool (lamB (decide (t.2 q = 1)) i) := by
  rw [flLQubs, flipped, Finset.sum_map_toList]
  refine (Finset.sum_apply (dataQub E σ q i) _ _).trans ?_
  have hinj : Function.Injective (dataQub E σ q) := fun i j h => congrArg Prod.snd h
  have hz : ∀ j ∈ univ.filter fun j => cfgIdx (IsLive E) t j = true, j ≠ Sum.inr q →
      blkX E σ j (oddRep (some 6)) (dataQub E σ q i) = 0 := by
    rintro (l | q') - hj
    · rfl
    · refine qubWord_apply_of_ne _ fun j he => hj ?_
      exact congrArg Sum.inr (Sum.inl.inj (congrArg Prod.fst he))
  by_cases ht : t.2 q = 1
  · have hmem : (Sum.inr q : {l : E.L // IsLive E l} ⊕ E.Q) ∈
        univ.filter fun i => cfgIdx (IsLive E) t i = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ht⟩
    refine (Finset.sum_eq_single (Sum.inr q) hz fun hn => (hn hmem).elim).trans ?_
    change qubWord (dataQub E σ q) (oddRep (some 6)) (dataQub E σ q i) = _
    rw [qubWord_apply hinj, decide_eq_true ht]
    rfl
  · refine (Finset.sum_eq_zero fun j hj => hz j hj fun e => ?_).trans ?_
    · subst e
      exact ht (of_decide_eq_true (Finset.mem_filter.mp hj).2)
    · rw [decide_eq_false ht]
      rfl

/-- The cells of the gadget of a preparation in `QHam.prepCells` are read by no multiple of
`λ`. -/
theorem gadFn_of_mem_prepCells (E : STower.Circuit Out) (σ : E.L → ℕ) (w : E.L → Bool)
    {s : Site E.fixC.prog} (hs : (Sum.inl s : (ftW E σ).L) ∈ prepCells E σ) :
    gadFn (opOf E.fixC) (fun l => lamB (w l)) s = false := by
  classical
  unfold prepCells at hs
  obtain ⟨x, hx, ⟨q, hq⟩, i, hi, he⟩ := (Finset.mem_filter.mp hs).2
  rw [Sum.inl.inj he]
  change gadCell (opOf E.fixC x.1) (lamB (w x.1)) (Sum.inl (Sum.inl (0, Sum.inl i))) = false
  rw [opOf_eq' E.fixC hx, hq]
  change (true && (w x.1 && lamW i)) = false
  rcases hi with rfl | rfl | rfl <;> simp [show lamW 0 = false from rfl,
    show lamW 1 = false from rfl, show lamW 3 = false from rfl]

end Qubits
/-! ### The lift from its phase on the configurations of the ideal run -/

/-- The leftover word of the flip of a measurement in the basis `β` on its measured ancilla: the
word read by its cells, if it is a measurement in the basis `β`. -/
theorem lamB_measKind (E : STower.Circuit Out) (l : E.L) (β w : Bool) (i : Fin 7) :
    F2.ofBool (lamB (isMeas (opOf E.fixC l) && (if β then E.basis l else !E.basis l) && w) i) =
      if measKind E l = some β then F2.ofBool (gadCell (opOf E.fixC l) (lamB w) (Sum.inr (true, i)))
      else 0 := by
  unfold measKind
  rcases opOf E.fixC l with q | ⟨a, b, hab⟩ | q | q
  · rfl
  · rfl
  · change F2.ofBool (lamB ((if β then E.basis l else !E.basis l) && w) i) =
      if some (E.basis l) = some β then F2.ofBool (true && lamB w i) else 0
    cases β <;> cases E.basis l <;> cases w <;> rfl
  · rfl

/-- The `Z` part of the lift of the operator of an exact frame of `E` on the data blocks. -/
noncomputable def liftZ (E : STower.Circuit Out) (σ : E.L → ℕ) (W : XFr E.L E.Q) :
    (ftW E σ).Q → F2 :=
  fun r : FQ E.fixC.prog => F2.ofBool (liftWords (fun q => F2.toBool (W.π.z q)) 0 r.1 r.2)

/-- The `X` part of the lift of the operator of an exact frame of `E` on the data blocks. -/
noncomputable def liftX (E : STower.Circuit Out) (σ : E.L → ℕ) (W : XFr E.L E.Q) :
    (ftW E σ).Q → F2 :=
  fun r : FQ E.fixC.prog => F2.ofBool (liftWords (fun q => F2.toBool (W.π.x q)) 0 r.1 r.2)

/-- **The phase of the lift of an exact frame `W` of `E`** that the change of basis of the
decoder does not see: the signs of the cells of the gadgets read by the word `λ` times the sign
bits of `W`, with its constants; the phase of its operator; and the sign of the `Z` part of the
lift of its operator against the data blocks and the `X` part of the lift. -/
noncomputable def liftPh (E : STower.Circuit Out) (σ : E.L → ℕ) (W : XFr E.L E.Q)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : ℂ :=
  (∏ s : Site E.fixC.prog, F2.sign ℂ (F2.ofBool (gadFn (opOf E.fixC) (fun l => lamB (W.a l)) s &&
      (p.1 (Sum.inl s) + gadK W.k s)))) *
    (Complex.I ^ W.π.phase.val * F2.sign ℂ (liftZ E σ W ⬝ᵥ (p.2 + liftX E σ W)))

/-- **The lift of an exact frame from its phase on the ideal run** (Lemma 15.7, eq. (15.63)):
if on the configurations of the ideal run the phase `QHam.liftPh` of the lift of the exact frame
`xfr E g z₀` is its phase at the decoded configuration, then the flips of the blocks that it
flips, by the representative `λ`, keep the configurations of the ideal run, and on them the
ideal run is its value at the flipped configuration times this phase. -/
theorem lift_xfr_of_liftPh (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) (g : E.L → Bool) (z₀ : E.Q → F2)
    (hsupp : ∀ p, runB0 E σ p ≠ 0 →
      liftPh E σ (xfr E g z₀) p = (xfr E g z₀).toP.mono ((starFam E σ).dCfg (IsLive E) p)) :
    (∀ p, runB0 E σ p = 0 → runB0 E σ ((starFam E σ).flL (fun _ => some 6)
        (flipped E ((xfr E g z₀).c, (xfr E g z₀).π.x)) p) = 0) ∧
      ∀ p, runB0 E σ p ≠ 0 →
        runB0 E σ p = (xfr E g z₀).toP.mono ((starFam E σ).dCfg (IsLive E) p) *
          runB0 E σ ((starFam E σ).flL (fun _ => some 6)
            (flipped E ((xfr E g z₀).c, (xfr E g z₀).π.x)) p) := by
  obtain ⟨U, xb, zb, φ, hU, hπ, hfl, hcph, hpau⟩ := exists_simFrame E hW g z₀
  set W := xfr E g z₀ with hWdef
  set t : Cfg E.L E.Q := (W.c, W.π.x) with ht
  set T := flLCells E σ (fun _ => some 6) (flipped E t) with hT
  set x := flLQubs E σ (fun _ => some 6) (flipped E t) with hx
  set U' : PFrame (ftW E σ).L (ftW E σ).Q :=
    ⟨Sum.elim U.flip fun _ => false, Sum.elim U.cph fun _ _ => 1, U.pauli⟩ with hU'
  have hU'act : U'.act (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)) :=
    act_runC_ftW E σ (QLocal.prepFirstH_of_prepFirstS hW) hσ U hU
  have hxb : ∀ q, F2.toBool (W.π.x q) = xb q := fun q => by rw [hπ]; exact F2.toBool_ofBool _
  have hzb : ∀ q, F2.toBool (W.π.z q) = zb q := fun q => by rw [hπ]; exact F2.toBool_ofBool _
  have hph : W.π.phase = φ := by rw [hπ]; rfl
  have hTinr : ∀ c : (ftW E σ).L, (∀ s, c ≠ Sum.inl s) → T c = false := fun c hc =>
    flLCells_of_ne E σ _ (fun l i h => by
      rcases liveCell_eq E σ l with he | he <;> rw [he] at h <;> exact hc _ h.symm) _
  have hTp : ∀ c ∈ prepCells E σ, T c = false := by
    intro c hc
    rcases c with s | w
    · exact (flLCells_inl E σ t s).trans (gadFn_of_mem_prepCells E σ _ hc)
    · exact hTinr _ fun s h => Sum.inr_ne_inl h
  have hfl' : U'.flip = (flFrame E σ T x).flip := by
    funext c
    change Sum.elim U.flip (fun _ => false) c = if c ∈ prepCells E σ then false else T c
    split_ifs with hc
    · rcases c with s | w
      · change U.flip s = false
        rw [hfl]
        exact gadFn_of_mem_prepCells E σ _ hc
      · rfl
    · rcases c with s | w
      · change U.flip s = T (Sum.inl s)
        rw [hfl]
        exact (flLCells_inl E σ t s).symm
      · exact (hTinr _ fun s h => Sum.inr_ne_inl h).symm
  have hm0 : ∀ (β : Bool) (r : (ftW E σ).Q), (∀ l i, ancQub E σ l i ≠ r) →
      (∑ l' : E.L, ∑ j : Fin 7, if measKind E l' = some β ∧ ancQub E σ l' j = r
        then F2.ofBool (T (measCell E σ l' j)) else 0) = 0 :=
    fun β r hr => sum_ite_ancQub_of_ne E σ _ _ hr
  have hmT : ∀ (β : Bool) (l : E.L) (i : Fin 7),
      (∑ l' : E.L, ∑ j : Fin 7, if measKind E l' = some β ∧ ancQub E σ l' j = ancQub E σ l i
        then F2.ofBool (T (measCell E σ l' j)) else 0) =
      F2.ofBool (lamB (isMeas (opOf E.fixC l) && (if β then E.basis l else !E.basis l) && W.c l) i)
        :=
    fun β l i => (sum_ite_ancQub E σ _ _ l i).trans ((lamB_measKind E l β (W.c l) i).trans
      (by rw [show T (measCell E σ l i) = gadCell (opOf E.fixC l) (lamB (W.c l))
        (Sum.inr (true, i)) from flLCells_inl E σ t _])).symm
  have hxd : ∀ (b : BN E.Q E.L (Lnk E.fixC.prog)) (i : Fin 7), (∀ q, b ≠ Sum.inl q) →
      x (b, i) = 0 := fun b i hb =>
    flLQubs_of_ne E σ _ (fun q j h => hb q (congrArg Prod.fst h).symm) _
  have hpx' : U.pauli.x = x + mCopy E σ T := by
    rw [hpau]
    funext r
    obtain ⟨b, i⟩ := r
    change F2.ofBool (liftWords xb (fun l => isMeas (opOf E.fixC l) && !E.basis l && W.c l) b i) =
      x (b, i) + mCopy E σ T (b, i)
    rcases b with q | (⟨l, c⟩ | e)
    · have h1 : x (Sum.inl q, i) = F2.ofBool (lamB (xb q) i) :=
        (flLQubs_dataQub E σ t q i).trans (by rw [← hxb q])
      rw [h1, show mCopy E σ T (Sum.inl q, i) = 0 from
        hm0 false _ fun l j h => Sum.inr_ne_inl (congrArg Prod.fst h), add_zero]
      rfl
    · refine Eq.trans ?_ ((congrArg (· + mCopy E σ T _)
        (hxd _ i fun q h => Sum.inr_ne_inl h)).trans (zero_add _)).symm
      by_cases hc : c = 0
      · subst hc
        exact (hmT false l i).symm
      · refine Eq.trans ?_ (hm0 false _ fun l' j h =>
          hc (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Prod.mk.inj h).1))).2.symm).symm
        change F2.ofBool ((if c = 0 then lamB _ else (0 : W7)) i) = 0
        split_ifs
        rfl
    · refine Eq.trans ?_ ((congrArg (· + mCopy E σ T _)
        (hxd _ i fun q h => Sum.inr_ne_inl h)).trans (zero_add _)).symm
      exact (hm0 false _ fun l' j h => Sum.inl_ne_inr (Sum.inr.inj (Prod.mk.inj h).1)).symm
  have hz' : U.pauli.z = liftZ E σ W + mZ E σ T := by
    rw [hpau]
    funext r
    obtain ⟨b, i⟩ := r
    change F2.ofBool (liftWords zb (fun l => isMeas (opOf E.fixC l) && E.basis l && W.c l) b i) =
      F2.ofBool (liftWords (fun q => F2.toBool (W.π.z q)) 0 b i) + mZ E σ T (b, i)
    rcases b with q | (⟨l, c⟩ | e)
    · rw [show mZ E σ T (Sum.inl q, i) = 0 from
        hm0 true _ fun l j h => Sum.inr_ne_inl (congrArg Prod.fst h), add_zero]
      change F2.ofBool (lamB (zb q) i) = F2.ofBool (lamB (F2.toBool (W.π.z q)) i)
      rw [hzb q]
    · have h0 : F2.ofBool (liftWords (Lk := Lnk E.fixC.prog) (fun q => F2.toBool (W.π.z q)) (0
          : E.L →
        Bool)
          (Sum.inr (Sum.inl (l, c))) i) = 0 := by
        change F2.ofBool ((if c = 0 then lamB false else 0) i) = 0
        split_ifs <;> rfl
      refine Eq.trans ?_ ((congrArg (· + mZ E σ T _) h0).trans (zero_add _)).symm
      by_cases hc : c = 0
      · subst hc
        exact (hmT true l i).symm
      · refine Eq.trans ?_ (hm0 true _ fun l' j h =>
          hc (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Prod.mk.inj h).1))).2.symm).symm
        change F2.ofBool ((if c = 0 then lamB _ else (0 : W7)) i) = 0
        split_ifs
        rfl
    · refine Eq.trans ?_ ((congrArg (· + mZ E σ T _) (rfl : F2.ofBool ((0 : W7) i) = 0)).trans
        (zero_add _)).symm
      exact (hm0 true _ fun l' j h => Sum.inl_ne_inr (Sum.inr.inj (Prod.mk.inj h).1)).symm
  have hU'ph : ∀ s : (ftW E σ).L → Bool, U'.ph s =
      ∏ c : Site E.fixC.prog, F2.sign ℂ (F2.ofBool (gadFn (opOf E.fixC) (fun l => lamB (W.a l)) c &&
        (s (Sum.inl c) + gadK W.k c))) := fun s => by
    refine (Fintype.prod_sum_type fun l => U'.cph l (s l)).trans ?_
    simp only [U', Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, mul_one]
    exact Finset.prod_congr rfl fun c _ => hcph c _
  have hfph : ∀ s, (flFrame E σ T x).ph s = 1 := fun s =>
    Finset.prod_eq_one fun c _ => by
      change (if c ∈ prepCells E σ ∧ T c = true ∧ s c = true then -1 else 1) = (1 : ℂ)
      split_ifs with h
      · exact Bool.noConfusion (h.2.1.symm.trans (hTp c h.1))
      · rfl
  have hxq : ∀ q i, (x + mCopy E σ T) (Sum.inl q, i) = liftX E σ W (Sum.inl q, i) :=
    fun q i => by
      change x (Sum.inl q, i) + mCopy E σ T (Sum.inl q, i) = F2.ofBool (lamB (F2.toBool (W.π.x q))
          i)
      rw [show mCopy E σ T (Sum.inl q, i) = 0 from
        hm0 false _ fun l j h => Sum.inr_ne_inl (congrArg Prod.fst h), add_zero, hxb q]
      exact (flLQubs_dataQub E σ t q i).trans (by rw [← hxb q])
  have hzr : ∀ (b : (E.L × Fin 3) ⊕ (Lnk E.fixC.prog × Bool × Fin 3)) (i : Fin 7),
      liftZ E σ W (Sum.inr b, i) = 0 := by
    rintro (⟨l, c⟩ | e) i
    · change F2.ofBool ((if c = 0 then lamB _ else (0 : W7)) i) = 0
      split_ifs <;> rfl
    · rfl
  have hdot : ∀ y : (ftW E σ).Q → F2,
      liftZ E σ W ⬝ᵥ (y + (x + mCopy E σ T)) = liftZ E σ W ⬝ᵥ (y + liftX E σ W) := fun y => by
    refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨b | b, i⟩ := r
    · exact congrArg (fun v => liftZ E σ W (Sum.inl b, i) * (y (Sum.inl b, i) + v)) (hxq b i)
    · rw [hzr b i, zero_mul, zero_mul]
  have hpx'' : U'.pauli.x = x + mCopy E σ T := hpx'
  have hz'' : U'.pauli.z = liftZ E σ W + mZ E σ T := hz'
  have hφ : ∀ p, U'.mono p = liftPh E σ W p * (flFrame E σ T x).mono p := fun p => by
    have e : U'.pauli.z ⬝ᵥ (p.2 + U'.pauli.x) =
        liftZ E σ W ⬝ᵥ (p.2 + liftX E σ W) + mZ E σ T ⬝ᵥ (p.2 + (x + mCopy E σ T)) := by
      rw [hpx'', hz'', add_dotProduct, hdot]
    have e2 : U'.pauli.phase = W.π.phase := by rw [hph]; exact congrArg GenPauli.phase hpau
    change U'.ph p.1 * (Complex.I ^ U'.pauli.phase.val * F2.sign ℂ (U'.pauli.z ⬝ᵥ (p.2 +
      U'.pauli.x))) =
      liftPh E σ W p * ((flFrame E σ T x).ph p.1 * (Complex.I ^ (0 : ZMod 4).val *
        F2.sign ℂ (mZ E σ T ⬝ᵥ (p.2 + (x + mCopy E σ T)))))
    rw [hU'ph, hfph, e, e2, F2.sign_add, ZMod.val_zero, pow_zero, liftPh]
    ring
  have hinv : ∀ p p' : Cfg (ftW E σ).L (ftW E σ).Q, (∀ l, l ∉ prepCells E σ → p.1 l = p'.1 l) →
      (∀ y, (∀ l i, ancQub E σ l i ≠ y) → p.2 y = p'.2 y) →
        liftPh E σ W p = liftPh E σ W p' := by
    intro p p' h1 h2
    unfold liftPh
    congr 1
    · refine Finset.prod_congr rfl fun c _ => ?_
      by_cases hc : (Sum.inl c : (ftW E σ).L) ∈ prepCells E σ
      · rw [gadFn_of_mem_prepCells E σ _ hc, Bool.false_and, Bool.false_and]
      · rw [h1 _ hc]
    · refine congrArg (fun v => Complex.I ^ W.π.phase.val * F2.sign ℂ v) (Finset.sum_congr rfl ?_)
      rintro ⟨b | b, i⟩ _
      · change liftZ E σ W (Sum.inl b, i) * (p.2 (Sum.inl b, i) + _) =
          liftZ E σ W (Sum.inl b, i) * (p'.2 (Sum.inl b, i) + _)
        rw [h2 (Sum.inl b, i) fun l j h => Sum.inr_ne_inl (congrArg Prod.fst h)]
      · rw [hzr b i, zero_mul, zero_mul]
  have h0 : ∀ p, liftPh E σ W p ≠ 0 := fun p =>
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun c _ => F2.sign_ne_zero _)
      (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (F2.sign_ne_zero _))
  exact lift_of_frame E σ t W.toP (fun _ => some 6) U' hU'act hfl'
    hpx'' (liftPh E σ W) hφ hinv h0 hsupp

/-! ### The phase of the lift on the decoded configuration -/

/-- The sum of the bits of a word with a constant on the three positions of the representative
is the parity of the word on the representative plus the constant. -/
theorem sum_lamW_and_add : ∀ (w : W7) (k : Bool),
    ∑ i, F2.ofBool (lamW i && (w i + k)) = F2.ofBool (par (fun i => lamW i && w i) + k) := by
  decide +kernel

/-- The pairing of the lifts of `Z^a` and of `X^b` with a word `w` on a block: `a` times the
parity of `w` on the representative plus `b`, since the representative has odd weight. -/
theorem sum_lamB_mul : ∀ (w : W7) (a b : Bool),
    ∑ i, F2.ofBool (lamB a i) * (F2.ofBool (w i) + F2.ofBool (lamB b i)) =
      F2.ofBool a * (F2.ofBool (par (fun i => lamW i && w i)) + F2.ofBool b) := by
  decide +kernel

/-- The signs of the cells of the gadget of a preparation read by a word `w`: the signs of the
cells of the preparations of the encoder of its output copy. -/
theorem prod_gadCell_prep {Q : Type} (q : Q) (w : W7) (x : HLoc → Bool) (k : Bool) :
    ∏ g : HLoc, F2.sign ℂ (F2.ofBool (gadCell (.prep q) w g && (x g + k))) =
      ∏ i, F2.sign ℂ (F2.ofBool (w i && (x (Sum.inl (Sum.inl (0, Sum.inl i))) + k))) := by
  refine (Fintype.prod_of_injective (fun i : Fin 7 => (Sum.inl (Sum.inl (0, Sum.inl i)) : HLoc))
    (fun i j h => ?_) _ _ (fun g hg => ?_) (fun i => ?_)).symm
  · simpa using h
  · rcases g with ((⟨c, i | j⟩ | e) | e)
    · have hc : c ≠ 0 := fun hc => hg ⟨i, by rw [hc]⟩
      simp [gadCell, hc]
    all_goals simp [gadCell]
  · simp [gadCell]

/-- The signs of the cells of the gadget of a measurement read by a word `w`: the signs of the
cells of its transversal measurement. -/
theorem prod_gadCell_meas {Q : Type} (q : Q) (w : W7) (x : HLoc → Bool) (k : Bool) :
    ∏ g : HLoc, F2.sign ℂ (F2.ofBool (gadCell (.meas q) w g && (x g + k))) =
      ∏ i, F2.sign ℂ (F2.ofBool (w i && (x (Sum.inr (true, i)) + k))) := by
  refine (Fintype.prod_of_injective (fun i : Fin 7 => (Sum.inr (true, i) : HLoc))
    (fun i j h => ?_) _ _ (fun g hg => ?_) (fun i => ?_)).symm
  · simpa using h
  · rcases g with e | ⟨b, i⟩
    · simp [gadCell]
    · cases b
      · simp [gadCell]
      · exact absurd ⟨i, rfl⟩ hg
  · simp [gadCell]

/-- The gadgets of the other locations have no cells read by a word. -/
theorem prod_gadCell_of_not_live {Q : Type} {o : Op Q} (ho : ∀ q, o ≠ .prep q ∧ o ≠ .meas q)
    (w : W7) (x : HLoc → Bool) (k : Bool) :
    ∏ g : HLoc, F2.sign ℂ (F2.ofBool (gadCell o w g && (x g + k))) = 1 := by
  refine Finset.prod_eq_one fun g _ => ?_
  rcases o with q | ⟨a, b, hab⟩ | q | q
  · exact absurd rfl (ho q).1
  · simp [gadCell]
  · exact absurd rfl (ho q).2
  · simp [gadCell]

/-- The signs of the three cells read by the representative are the sign of the parity of the
word on the representative plus the constant. -/
theorem prod_sg_lamW (x : W7) (k : Bool) :
    ∏ i, F2.sign ℂ (F2.ofBool (lamW i && (x i + k))) = F2.sign ℂ (F2.ofBool (par (fun i => lamW i &&
      x i) + k)) := by
  rw [← sum_lamW_and_add, F2.sign_sum]

/-- The lift of the `Z` part of an exact frame vanishes off the data blocks. -/
theorem liftZ_inr (E : STower.Circuit Out) (σ : E.L → ℕ) (W : XFr E.L E.Q)
    (b : (E.L × Fin 3) ⊕ (Lnk E.fixC.prog × Bool × Fin 3)) (i : Fin 7) :
    liftZ E σ W (Sum.inr b, i) = 0 := by
  rcases b with ⟨l, c⟩ | e
  · change F2.ofBool ((if c = 0 then lamB _ else (0 : W7)) i) = 0
    split_ifs <;> rfl
  · rfl

/-- **The phase of the lift on the decoded configuration** (Lemma 15.7, eq. (15.63)): the phase
`QHam.liftPh` of the lift of an exact frame `W` at `p` is the phase of `W` at `d` as soon as
`d` decodes every block that `W` reads by the parity of its word on the representative: the
cells of the preparations of the encoder of the output copy of a preparation and the cells of
the transversal measurement of a measurement, whose sign bit is set in `W`, and the data block
of every qubit with `Z` in `W`; and only the gadgets of preparations and measurements have their
sign bit set in `W`. -/
theorem liftPh_eq_mono (E : STower.Circuit Out) (σ : E.L → ℕ) (W : XFr E.L E.Q)
    (xb zb : E.Q → Bool) (φ : ZMod 4) (hπ : W.π = bp xb zb φ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (d : Cfg E.L E.Q)
    (hA : ∀ l, W.a l = true →
      (∃ q, opOf E.fixC l = .prep q) ∨ ∃ q, opOf E.fixC l = .meas q)
    (hP : ∀ l q, opOf E.fixC l = .prep q → W.a l = true →
      d.1 l = par (fun i => lamW i && prepWord E σ l p i))
    (hM : ∀ l q, opOf E.fixC l = .meas q → W.a l = true →
      d.1 l = par (fun i => lamW i && p.1 (measCell E σ l i)))
    (hD : ∀ q, zb q = true → d.2 q = F2.ofBool (par (fun i => lamW i && dataWord E σ q p i))) :
    liftPh E σ W p = W.toP.mono d := by
  unfold liftPh
  change _ * _ = (∏ l, F2.sign ℂ (F2.ofBool (W.a l && (d.1 l + W.k l)))) *
    (Complex.I ^ W.π.phase.val * F2.sign ℂ (W.π.z ⬝ᵥ (d.2 + W.π.x)))
  congr 1
  · rw [Fintype.prod_sum_type, Finset.prod_eq_one fun _ _ => by simp [gadFn], one_mul,
      Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun l _ => ?_
    change ∏ g, F2.sign ℂ (F2.ofBool (gadCell (opOf E.fixC l) (lamB (W.a l)) g &&
      (p.1 (Sum.inl (Sum.inr ⟨l, g⟩)) + W.k l))) = _
    cases ha : W.a l
    · refine (Finset.prod_eq_one fun g _ => ?_).trans (by simp)
      rw [show lamB false = 0 from rfl, gadCell_zero]
      simp
    · rcases hA l ha with ⟨q, hq⟩ | ⟨q, hq⟩
      · rw [hq, prod_gadCell_prep]
        refine (prod_sg_lamW (prepWord E σ l p) (W.k l)).trans ?_
        rw [hP l q hq ha]
        rfl
      · rw [hq, prod_gadCell_meas]
        refine (prod_sg_lamW (fun i => p.1 (measCell E σ l i)) (W.k l)).trans ?_
        rw [hM l q hq ha]
        rfl
  · refine congrArg (fun v => Complex.I ^ W.π.phase.val * F2.sign ℂ v) ?_
    change ∑ r : FQ E.fixC.prog, liftZ E σ W r * (p.2 r + liftX E σ W r) =
      ∑ q, W.π.z q * (d.2 q + W.π.x q)
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    refine (add_eq_left.mpr (Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun i _ =>
      mul_eq_zero.mpr (Or.inl (liftZ_inr E σ W b i)))).trans ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    have hz : ∀ i, liftZ E σ W (Sum.inl q, i) = F2.ofBool (lamB (zb q) i) := fun i => by
      change F2.ofBool (lamB (F2.toBool (W.π.z q)) i) = _
      rw [hπ]
      exact congrArg (fun b => F2.ofBool (lamB b i)) (F2.toBool_ofBool _)
    have hx : ∀ i, liftX E σ W (Sum.inl q, i) = F2.ofBool (lamB (xb q) i) := fun i => by
      change F2.ofBool (lamB (F2.toBool (W.π.x q)) i) = _
      rw [hπ]
      exact congrArg (fun b => F2.ofBool (lamB b i)) (F2.toBool_ofBool _)
    have hp : ∀ i, p.2 (Sum.inl q, i) = F2.ofBool (dataWord E σ q p i) := fun i =>
      (F2.ofBool_decide (p.2 (Sum.inl q, i))).symm
    refine (Finset.sum_congr rfl fun i _ => by rw [hz, hx, hp]).trans ?_
    rw [sum_lamB_mul, hπ]
    change _ = F2.ofBool (zb q) * (d.2 q + F2.ofBool (xb q))
    cases hzq : zb q
    · simp
    · rw [hD q hzq]

/-! ### The decoded blocks on the support of the ideal run -/

/-- **Only preparations and measurements set sign bits**: a sign bit of an exact frame after a
program is set before it or by a preparation or a measurement of the program. -/
theorem xRun_a_eq_true {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (β h p d g : L → Bool) (l : L) :
    ∀ (P : List (L × Op Q)) (W : XFr L Q), (xRun β h p d g P W).a l = true →
      W.a l = true ∨ ∃ y ∈ P, y.1 = l ∧ ((∃ q, y.2 = .prep q) ∨ ∃ q, y.2 = .meas q)
  | [], _, hW => Or.inl hW
  | y :: P, W, hW => by
    rcases xRun_a_eq_true β h p d g l P _ hW with h1 | ⟨y', hy', e⟩
    · dsimp only at h1
      by_cases hl : l = y.1
      · subst hl
        rw [Function.update_self] at h1
        refine Or.inr ⟨y, List.mem_cons_self, rfl, ?_⟩
        obtain ⟨l', op⟩ := y
        cases op with
        | prep q => exact Or.inl ⟨q, rfl⟩
        | meas q => exact Or.inr ⟨q, rfl⟩
        | cnot a b hab => simp [xStep] at h1
        | wait q => simp [xStep] at h1
      · exact Or.inl (by rwa [Function.update_of_ne hl] at h1)
    · exact Or.inr ⟨y', List.mem_cons_of_mem _ hy', e⟩

/-- **The sign bits of an exact frame of `E` are at its preparations and measurements.** -/
theorem xfr_a_live (E : STower.Circuit Out) (hW : PrepFirstS ∅ E.prog) (g : E.L → Bool)
    (z₀ : E.Q → F2) (l : E.L) (ha : (xfr E g z₀).a l = true) :
    (∃ q, opOf E.fixC l = .prep q) ∨ ∃ q, opOf E.fixC l = .meas q := by
  rcases xRun_a_eq_true _ _ _ _ _ l E.prog _ ha with h | ⟨y, hy, rfl, hpm⟩
  · exact Bool.noConfusion h
  · have hy' : y ∈ E.fixC.prog := by rw [fixC_prog_of_prepFirstS E hW]; exact hy
    rw [opOf_eq' E.fixC hy']
    exact hpm

/-- The record of the measurement of the gadget of a measurement is the word of its cells. -/
theorem hRec_recS_meas (E : STower.Circuit Out) (σ : E.L → ℕ) {l : E.L} {q : E.fixC.Q}
    (h : (l, Op.meas q) ∈ E.fixC.prog) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    hRec (gs E.fixC.prog l) (recS E σ p) = fun i => p.1 (measCell E σ l i) := by
  funext i
  obtain ⟨y, hy, hy1, q', hq'⟩ := exists_meas_gs h i
  have hm : ((Sum.inl y.1, y.2) : (ftW E σ).L × Op (ftW E σ).Q) ∈ (ftW E σ).prog :=
    mem_wprog.mpr (Or.inl ⟨y, hy, rfl⟩)
  rw [hq'] at hm
  have e := regRec_of_meas (ftW E σ).nodup p.1 hm
  rw [hy1] at e
  exact e

/-- **The decoded bit of a measurement on the ideal run** is the parity of the word of its cells
on the representative: the record is a word of the Hamming code and the estimates vanish. -/
theorem liveDec_meas (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (hσ : IsSched E.prog σ) (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0)
    {l : E.L} {q : E.Q} (hl : opOf E.fixC l = .meas q) :
    liveDec E σ l p = par (fun i => lamW i && p.1 (measCell E σ l i)) := by
  have hE : PrepFirstH E.gates ∅ E.prog := QLocal.prepFirstH_of_prepFirstS hW
  have hm : (l, Op.meas q) ∈ E.fixC.prog := hl ▸ mem_prog_opOf E.fixC l
  have e1 : liveDec E σ l p = decP E σ p l := by
    unfold liveDec
    rw [hl]
  obtain ⟨h1, h2⟩ := trkBefore_est_zero E σ hE hσ p hp l
  have he : (if E.fixC.basis l then (trkBefore E σ l p).2 else (trkBefore E σ l p).1).est q =
      0 := by
    split_ifs
    · rw [h2]; rfl
    · rw [h1]; rfl
  have hg := goodRec_recS E σ hE hσ p hp
  rw [e1, decP_of_meas E σ p hm, he, p0est_of_exact' ((hg.1 l).2 0), add_zero, add_zero,
    hRec_recS_meas E σ hm p] at *
  have hs : syn (fun i => p.1 (measCell E σ l i)) = 0 := by
    rw [← hRec_recS_meas E σ hm p]
    exact (hg.1 l).1
  rw [CSSTower.dec_of_syn hs, par_lamW_and _ hs]

/-- A word of seven bits that every check of the Hamming code reads as `0` is a codeword. -/
theorem syn_eq_zero_of_rows : ∀ w : W7,
    (∀ k : Fin 3, par (fun i => rowW k i && w i) = false) → syn w = 0 := by
  decide +kernel

/-- **A frame of type `Z` that fixes an amplitude vector** gives the sign `1` on its support. -/
theorem sg_eq_one_of_act_z {L Q : Type} [Fintype L] [Fintype Q]
    [DecidableEq Q] (ξ : Cfg L Q → ℂ) (z : Q → F2)
    (h : (⟨0, fun _ _ => 1, ⟨0, z, 0⟩⟩ : PFrame L Q).act ξ = ξ) {p : Cfg L Q} (hp : ξ p ≠ 0) :
    F2.sign ℂ (z ⬝ᵥ p.2) = 1 := by
  have e := congrFun h p
  rw [PFrame.act_eq_mono] at e
  dsimp only at e
  have hs : (⟨0, fun _ _ => 1, ⟨0, z, 0⟩⟩ : PFrame L Q).shiftE p = p := by
    simp [PFrame.shiftE]
  have hm : (⟨0, fun _ _ => 1, ⟨0, z, 0⟩⟩ : PFrame L Q).mono p = F2.sign ℂ (z ⬝ᵥ p.2) := by
    simp [PFrame.mono, PFrame.ph, F2.sign]
  rw [hs, hm] at e
  exact mul_right_cancel₀ hp (e.trans (one_mul _).symm)

/-- **A qubit that no location touches is `0`** on the support of the ideal run. -/
theorem eq_zero_of_runC_of_notMem (D : STower.Circuit Out) {z : D.Q}
    (hz : ∀ y ∈ D.prog, z ∉ y.2.supp) {p : Cfg D.L D.Q}
    (hp : runC D.prog (idealM D) p ≠ 0) : p.2 z = 0 := by
  have hx : xfr D (fun _ => false) (Pi.single z 1) = ⟨0, 0, 0, zPauli z⟩ :=
    xRun_eq_self _ _ _ _ _ _ D.prog (fun y hy => xStep_zPauli_of_notMem _ _ _ _ (hz y hy))
      fun _ _ => ⟨rfl, rfl, rfl⟩
  have e := runC_xfr D (fun _ => false) (Pi.single z 1) p
  rw [hx] at e
  have hs : (⟨0, 0, 0, zPauli z⟩ : XFr D.L D.Q).toP.shiftE p = p := by
    simp [PFrame.shiftE, XFr.toP, zPauli]
  have hm : (⟨0, 0, 0, zPauli z⟩ : XFr D.L D.Q).toP.mono p = F2.sign ℂ (p.2 z) := by
    simp [PFrame.mono, PFrame.ph, XFr.toP, zPauli, F2.sign, show (0 : Bool) = false from rfl]
  rw [hs, hm] at e
  have h1 : F2.sign ℂ (p.2 z) = 1 := mul_right_cancel₀ hp (e.symm.trans (one_mul _).symm)
  rcases F2.eq_zero_or_eq_one (p.2 z) with h | h
  · exact h
  · rw [h, F2.sign_one] at h1
    norm_num at h1

/-- **The data blocks on the ideal run are words of the Hamming code** (Sections 12.3 and
13.1.2): the stabilizers of type `Z` of the code fix the run on the data block of a prepared
qubit, and the data block of a qubit that no location touches stays `0`. -/
theorem syn_dataWord (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (hσ : IsSched E.prog σ) (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0)
    (q : E.Q) : syn (dataWord E σ q p) = 0 := by
  have hE : PrepFirstH E.gates ∅ E.prog := QLocal.prepFirstH_of_prepFirstS hW
  obtain ⟨s, -, hrun⟩ := exists_runC_of_runB0_ne_zero E σ p hp
  rw [runC_ftW E σ hE hσ] at hrun
  split_ifs at hrun with hw
  swap
  · exact absurd rfl hrun
  have hyq : ∀ i, (p.2 + mCopy E σ p.1) (dataQub E σ q i) = p.2 (dataQub E σ q i) := fun i => by
    change p.2 _ + mCopy E σ p.1 _ = _
    rw [show mCopy E σ p.1 (dataQub E σ q i) = 0 from
      sum_ite_ancQub_of_ne E σ _ _ fun l j h => Sum.inr_ne_inl (congrArg Prod.fst h), add_zero]
  by_cases hq : ∃ x ∈ E.fixC.prog, x.2 = Op.prep q
  · refine syn_eq_zero_of_rows _ fun k => ?_
    have hst := act_code_prefix E σ hE E.fixC.prog [] (List.append_nil _).symm q hq (rowW k)
      ⟨syn_rowW k, par_rowW k⟩ true
    have h1 : F2.sign ℂ (qubWord (dataQub E σ q) (rowW k) ⬝ᵥ (p.2 + mCopy E σ p.1)) = 1 :=
      sg_eq_one_of_act_z _ _ hst hrun
    rw [dotProduct_comm, sg_dotProduct_qubWord (c := dataQub E σ q) _
      (fun i j h => (Prod.mk.inj h).2)] at h1
    simp only [hyq] at h1
    change ((pairing (rowW k) (dataWord E σ q p) : ℤ) : ℂ) = 1 at h1
    rw [pairing] at h1
    split_ifs at h1 with hk
    · norm_num at h1
    · simpa using hk
  · have hnot : ∀ y ∈ E.fixC.prog, q ∉ y.2.supp := fun y hy => by
      rw [fixC_prog_of_prepFirstS E hW] at hy
      exact notMem_supp_of_forall_ne_prep q E.prog ∅ ∅ hE (by simp) (by simp)
        (fun y hy h => hq ⟨y, hy, h⟩) y hy
    have h0 : ∀ i, p.2 (dataQub E σ q i) = 0 := fun i => by
      rw [← hyq i]
      refine eq_zero_of_runC_of_notMem (sft E.fixC) (z := dataQub E σ q i) (fun a ha hz => ?_)
        hrun
      obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp ha
      rcases supp_blockProg E.fixC.prog ha hz with ⟨q', hq', j, e⟩ | e
      · have e' : q = q' := Sum.inl_injective (congrArg Prod.fst e)
        exact hnot x hx (e' ▸ hq')
      · simp [dataQub, ancOwner] at e
    have hd : dataWord E σ q p = 0 := funext fun i => by
      change decide (p.2 (dataQub E σ q i) = 1) = false
      rw [h0 i]
      rfl
    rw [hd]
    decide

/-! ### The cells of the encoder of a preparation on the ideal run -/

/-- **A location off the qubit `z` keeps the `X` bit of the operator at `z`.** -/
theorem xStep_x_of_notMem {Q : Type} [Fintype Q] [DecidableEq Q] (β h p d g : Bool) {z : Q}
    {op : Op Q} (hz : z ∉ op.supp) (π : Pauli Q) :
    (xStep β h p d g op π).1.x z = π.x z := by
  cases op with
  | prep r =>
    have hr : z ≠ r := fun e => hz (by simp [Op.supp, e])
    cases g <;> cases β <;> simp [xStep, offQ_x, sq_x, hr]
  | meas r =>
    have hr : z ≠ r := fun e => hz (by simp [Op.supp, e])
    cases g <;> cases β <;> simp [xStep, sq_x, hr]
  | cnot a b hab =>
    have ha : z ≠ a := fun e => hz (by simp [Op.supp, e])
    have hb : z ≠ b := fun e => hz (by simp [Op.supp, e])
    cases β <;> simp [xStep, Pauli.cnotFun, ha, hb]
  | wait r =>
    have hr : z ≠ r := fun e => hz (by simp [Op.supp, e])
    cases p <;> cases d <;> cases h <;>
      simp [xStep, Pauli.phaseFun, Pauli.phaseInvFun, Pauli.hadamardFun, hr]

/-- **A program off the qubit `z` keeps the `X` bit of the operator at `z`.** -/
theorem xRun_x_of_notMem {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (β h p d g : L → Bool) {z : Q} :
    ∀ (P : List (L × Op Q)) (W : XFr L Q), (∀ y ∈ P, z ∉ y.2.supp) →
      (xRun β h p d g P W).π.x z = W.π.x z
  | [], _, _ => rfl
  | y :: P, _, hP =>
    (xRun_x_of_notMem β h p d g P _ fun y' hy' => hP y' (List.mem_cons_of_mem _ hy')).trans
      (xStep_x_of_notMem _ _ _ _ _ (hP y List.mem_cons_self) _)

/-- **A qubit that no preparation of a prefix of the program prepares is on no location of the
prefix**, when every location of `E` acts on prepared qubits. -/
theorem notMem_supp_prefix (E : STower.Circuit Out) (hW : PrepFirstS ∅ E.prog)
    {P₁ P₂ : List (E.fixC.L × Op E.fixC.Q)} (hP : E.fixC.prog = P₁ ++ P₂) {q : E.Q}
    (hq : ∀ x ∈ P₁, x.2 ≠ .prep q) : ∀ x ∈ P₁, q ∉ x.2.supp := by
  have hPS : PrepFirstS ∅ E.fixC.prog := by rw [fixC_prog_of_prepFirstS E hW]; exact hW
  intro x hx hqx
  by_cases hp : ∃ q', x.2 = .prep q'
  · obtain ⟨q', e⟩ := hp
    rw [e] at hqx
    exact hq x hx (List.mem_singleton.mp hqx ▸ e)
  · push Not at hp
    obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hx
    rw [hP, List.append_assoc, List.cons_append] at hPS
    rcases prepared_of_prepFirstS x hp q hqx A₁ _ ∅ hPS with h | ⟨y, hy, e⟩
    · exact h
    · exact hq y (List.mem_append_left _ hy) e

/-- **The sign bit of a first preparation in the basis `X`** in an exact frame of `E` is `0`:
the operator before it has no `X` bit on the qubit, which no earlier location touches. -/
theorem xfr_a_eq_false_of_first (E : STower.Circuit Out) (g : E.L → Bool) (z₀ : E.Q → F2)
    {l : E.L} {q : E.Q} {P₁ P₂ : List (E.L × Op E.Q)}
    (hP : E.prog = P₁ ++ (l, Op.prep q) :: P₂) (hnot : ∀ x ∈ P₁, q ∉ x.2.supp)
    (hb : E.basis l = true) : (xfr E g z₀).a l = false := by
  have hnd := E.nodup
  rw [hP, List.map_append, List.map_cons, List.nodup_append] at hnd
  have hl2 : l ∉ P₂.map Prod.fst := (List.nodup_cons.mp hnd.2.1).1
  unfold xfr
  rw [hP, xRun_append]
  change (xRun E.basis E.had E.ph E.dg g P₂ _).a l = false
  rw [(xRun_of_notMem _ _ _ _ _ l P₂ _ hl2).2.1]
  dsimp only
  rw [Function.update_self]
  simp only [xStep, hb, ↓reduceIte, xRun_x_of_notMem _ _ _ _ _ P₁ _ hnot]
  rfl

/-- **Flipping cells of `C` before the Hadamard transform of the cells of `C`** multiplies the
transform by the sign of the flip against the configuration. -/
theorem cellHad_flip_of_subset {L Q : Type} [Fintype L] [DecidableEq L] (C : Finset L)
    (F : L → Bool) (hF : ∀ l, l ∉ C → F l = false) (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    cellHad C (fun r => ξ (r.1 + F, r.2)) p = cellSign C F p.1 * cellHad C ξ p := by
  have hag : ∀ s : L → Bool, (∀ l, l ∉ C → (s + F) l = p.1 l) ↔ ∀ l, l ∉ C → s l = p.1 l :=
    fun s => forall_congr' fun l => imp_congr_right fun hl => by
      rw [Pi.add_apply, hF l hl, Bool.add_false]
  have hb : ∀ a b c : Bool, ((if (a + b && c) = true then (-1 : ℂ) else 1) *
      if (b && c) = true then -1 else 1) = if (a && c) = true then -1 else 1 := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [show (true + true : Bool) = false from rfl]
  have hsg : ∀ s : L → Bool, cellSign C (s + F) p.1 * cellSign C F p.1 = cellSign C s p.1 :=
    fun s => by
      simp only [cellSign, ← prod_mul_distrib]
      exact prod_congr rfl fun l _ => hb (s l) (F l) (p.1 l)
  rw [cellHad_apply, cellHad_apply, mul_left_comm (cellSign C F p.1)]
  refine congrArg _ ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight F) _ _ fun s => ?_
  dsimp only [Equiv.coe_addRight]
  split_ifs with h1 h2 h2
  · rw [← hsg s]
    ring
  · exact absurd ((hag s).mpr h1) h2
  · exact absurd ((hag s).mp h2) h1
  · rw [mul_zero]

/-- **A frame of the simulation that flips cells of `QHam.prepCells` and reads other cells** is,
after the change of basis of the decoder, the sign of the flipped and the read cells against
the configuration. -/
theorem runB0_eq_of_signFrame (E : STower.Circuit Out) (σ : E.L → ℕ) (F A : (ftW E σ).L → Bool)
    (hF : ∀ c, F c = true → c ∈ prepCells E σ) (hA : ∀ c, A c = true → c ∉ prepCells E σ)
    (hU : (⟨F, fun c b => F2.sign ℂ (F2.ofBool (A c && b)), ⟨0, 0, 0⟩⟩ :
        PFrame (ftW E σ).L (ftW E σ).Q).act (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)))
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    runB0 E σ p = (∏ c, F2.sign ℂ (F2.ofBool (p.1 c && (F c + A c)))) * runB0 E σ p := by
  set R := runC (ftW E σ).prog (idealM (ftW E σ)) with hRdef
  set C := prepCells E σ with hC
  have hR : R = fun r => (∏ c, F2.sign ℂ (F2.ofBool (A c && r.1 c))) * R (r.1 + F, r.2) := by
    funext r
    have e := congrFun hU r
    rw [PFrame.act_eq_mono] at e
    rw [← e]
    obtain ⟨s, x⟩ := r
    simp [PFrame.mono, PFrame.ph, PFrame.shiftE, Prod.mk_add_mk]
  have hcs : cellSign C F p.1 = ∏ c, F2.sign ℂ (F2.ofBool (p.1 c && F c)) := by
    rw [cellSign, ← prod_subset (subset_univ C) fun c _ hc => ?_]
    · refine prod_congr rfl fun c _ => ?_
      rw [sg_bf, Bool.and_comm]
    · have : F c = false := by
        by_contra h
        exact hc (hF c (by simpa using h))
      rw [this]
      simp
  rw [runB0_eq_decB]
  change mSign E σ p * cellHad C R (mShift E σ p) =
    _ * (mSign E σ p * cellHad C R (mShift E σ p))
  conv_lhs => rw [hR]
  rw [cellHad_mul_of_agree C (fun r => ∏ c, F2.sign ℂ (F2.ofBool (A c && r.1 c))) (fun r => R (r.1 +
    F, r.2))
    (mShift E σ p) fun s hs => prod_congr rfl fun c _ => ?_]
  · rw [cellHad_flip_of_subset C F (fun c hc => ?_) R]
    · change mSign E σ p * ((∏ c, F2.sign ℂ (F2.ofBool (A c && p.1 c))) * (cellSign C F p.1 *
        cellHad C R (mShift E σ p))) = _
      have hpr : (∏ c, F2.sign ℂ (F2.ofBool (p.1 c && (F c + A c)))) =
          (∏ c, F2.sign ℂ (F2.ofBool (A c && p.1 c))) * ∏ c, F2.sign ℂ (F2.ofBool (p.1 c && F c)) :=
            by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun c _ => by rw [sg_bf_and_add_mul, Bool.and_comm (A c), mul_comm]
      rw [hcs, hpr]
      ring
    · by_contra h
      exact hc (hF c (by simpa using h))
  · dsimp only
    cases hc : A c
    · simp
    · rw [hs c (hA c hc)]

/-- **The operator of type `t` of a word of the simplex code on the data block of `q` fixes the
run before the block of a preparation of `q`**, when `q` is prepared before it or the operator
is of type `Z`. -/
theorem act_pz_prefix_of (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (q : E.Q) (P₁ P₂ : List (E.fixC.L × Op E.fixC.Q)) (hP : E.fixC.prog = P₁ ++ P₂) (d : W7)
    (hd : Exact d false) (t : Bool) (ht : (∃ x ∈ P₁, x.2 = Op.prep q) ∨ t = true) :
    (⟨0, 0, 0, pz t (qubWord (dataQub E σ q) d)⟩ :
        XFr (sft E.fixC).L (sft E.fixC).Q).toP.act
        (runC (P₁.flatMap (blockProg E.fixC.prog)) (idealM (sft E.fixC))) =
      runC (P₁.flatMap (blockProg E.fixC.prog)) (idealM (sft E.fixC)) := by
  have hE : PrepFirstH E.gates ∅ E.prog := QLocal.prepFirstH_of_prepFirstS hW
  by_cases hq : ∃ x ∈ P₁, x.2 = Op.prep q
  · have h := act_code_prefix E σ hE P₁ P₂ hP q hq d hd t
    have hY : (⟨0, 0, 0, pz t (qubWord (dataQub E σ q) d)⟩ :
        XFr (sft E.fixC).L (sft E.fixC).Q).toP = ⟨0, fun _ _ => 1, if t then
          ⟨0, qubWord (dataQub E σ q) d, 0⟩ else ⟨qubWord (dataQub E σ q) d, 0, 0⟩⟩ :=
      PFrame.mk_eq rfl (funext fun _ => funext fun _ => by
        change F2.sign ℂ (F2.ofBool (false && _)) = 1
        simp) rfl
    rw [hY]
    exact h
  have ht' : t = true := ht.resolve_left hq
  subst ht'
  push Not at hq
  have hnot := notMem_supp_prefix E hW hP hq
  have hmem : ∀ x ∈ P₁.flatMap (blockProg E.fixC.prog), x ∈ (sft E.fixC).prog := fun x hx => by
    obtain ⟨x', hx', hxb⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨x', by rw [hP]; exact List.mem_append_left _ hx', hxb⟩
  change (⟨0, 0, 0, ⟨0, qubWord (dataQub E σ q) d, 0⟩⟩ :
      XFr (sft E.fixC).L (sft E.fixC).Q).toP.act _ = _
  have htr : ∀ x ∈ P₁.flatMap (blockProg E.fixC.prog),
      (⟨0, 0, 0, ⟨0, qubWord (dataQub E σ q) d, 0⟩⟩ :
        XFr (sft E.fixC).L (sft E.fixC).Q).toP.Clean x.1 ∧
      PTriv (⟨0, 0, 0, ⟨0, qubWord (dataQub E σ q) d, 0⟩⟩ :
        XFr (sft E.fixC).L (sft E.fixC).Q).toP.pauli (opSupp x.2) := by
    intro x hx
    obtain ⟨x', hx', hxb⟩ := List.mem_flatMap.mp hx
    refine ⟨⟨rfl, funext fun b => ?_⟩, fun z hz => ⟨rfl, ?_⟩⟩
    · change F2.sign ℂ (F2.ofBool (false && _)) = 1
      simp
    · refine qubWord_apply_of_ne d fun i he => ?_
      rcases mem_supp_blockProg _ x' hxb ((mem_opSupp_iff _ _).mp hz) with
        ⟨q', hq', j, rfl⟩ | ⟨c, j, rfl⟩ | ⟨k, h, c, j, rfl⟩
      · have e : q = q' := Sum.inl_injective (congrArg Prod.fst he)
        exact hnot x' hx' (e ▸ hq')
      · exact Sum.inl_ne_inr (congrArg Prod.fst he)
      · exact Sum.inl_ne_inr (congrArg Prod.fst he)
  have key := foldl_slotC_act_of_ptriv _ (idealM (sft E.fixC)) _ (fun x hx b => by
      rw [idealM_eq (sft E.fixC) (hmem x hx)]
      exact isLocalMat_skraus _ _ _ _ _ _) htr cfg0
  have h0 : (⟨0, 0, 0, ⟨0, qubWord (dataQub E σ q) d, 0⟩⟩ :
      XFr (sft E.fixC).L (sft E.fixC).Q).toP.act cfg0 = cfg0 := act_cfg0_z _
  rw [h0] at key
  exact key.symm

/-- **The signs of the cells of the encoder of a preparation fix the ideal run of the
simulation**: at a preparation of `q` whose sign bit the exact frame `xfr E g z₀` sets, a word
`w` of the simplex code read on the seven cells of the preparations of the data block of its
gadget, after the change of basis of the decoder, is a frame of the simulation before it: the
cells of the positions `0`, `1`, `3` are flipped by `w` and the others give the sign of `w`.
It is the stabilizer of the code of the type other than the basis of the preparation on the
block that the gadget replaces, pushed through the seven preparations. -/
theorem act_prepSign_sft (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (g : E.L → Bool) (z₀ : E.Q → F2) {l : E.L} {q : E.Q} (hl : opOf E.fixC l = .prep q)
    (ha : (xfr E g z₀).a l = true) (w : W7) (hw : Exact w false) :
    (⟨fun s => cellWord (prepCell E σ l) (fun i => srcs i && w i) (Sum.inl s),
      fun s b => F2.sign ℂ (F2.ofBool (cellWord (prepCell E σ l) (fun i => !srcs i && w i) (Sum.inl
        s) && b)),
      ⟨0, 0, 0⟩⟩ : PFrame (sft E.fixC).L (sft E.fixC).Q).act
        (runC (sft E.fixC).prog (idealM (sft E.fixC))) =
      runC (sft E.fixC).prog (idealM (sft E.fixC)) := by
  have hm : ((l, Op.prep q) : E.fixC.L × Op E.fixC.Q) ∈ E.fixC.prog :=
    hl ▸ mem_prog_opOf E.fixC l
  obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem hm
  set P := E.fixC.prog with hPdef
  set t := E.basis l with ht
  set D := sft E.fixC with hD
  set v : D.Q → F2 := qubWord (dataQub E σ q) w with hv
  set lab : Fin 7 → D.L := fun i => gs P l (Sum.inl (Sum.inl (0, Sum.inl i))) with hlab
  set G7 : List (D.L × Op D.Q) :=
    (List.finRange 7).map fun i => (lab i, Op.prep (Sum.inl q, i)) with hG7
  obtain ⟨Gr, hG⟩ := blockProg_prep P l q
  set Rest : List (D.L × Op D.Q) := Gr ++ P₂.flatMap (blockProg P) with hRest
  set R₁ : List (D.L × Op D.Q) := P₁.flatMap (blockProg P) with hR₁
  have hprog : D.prog = R₁ ++ (G7 ++ Rest) := by
    change P.flatMap (blockProg P) = _
    rw [show P.flatMap (blockProg P) =
        (P₁ ++ ((l, Op.prep q) : E.fixC.L × Op E.fixC.Q) :: P₂).flatMap (blockProg P)
      from congrArg (fun R => R.flatMap (blockProg P)) hP, List.flatMap_append, List.flatMap_cons,
      hG, List.append_assoc]
    rfl
  have hnd : ((R₁ ++ (G7 ++ Rest)).map Prod.fst).Nodup := hprog ▸ D.nodup
  rw [List.map_append, List.map_append] at hnd
  have hnd7 : (G7.map Prod.fst).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
  have hdisj : ∀ s ∈ G7.map Prod.fst, s ∉ Rest.map Prod.fst := fun s hs hs' =>
    (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2 s hs s hs' rfl
  have hM : ∀ y ∈ D.prog, idealM D y.1 =
      fun b => skraus (D.basis y.1) (D.had y.1) (D.ph y.1) (D.dg y.1) y.2 0 b :=
    fun y hy => idealM_eq D hy
  have hmem7 : ∀ y ∈ G7, y ∈ D.prog := fun y hy => by
    rw [hprog]; exact List.mem_append_right _ (List.mem_append_left _ hy)
  have hmemR : ∀ y ∈ Rest, y ∈ D.prog := fun y hy => by
    rw [hprog]; exact List.mem_append_right _ (List.mem_append_right _ hy)
  -- the words on the cells
  set F' : (ftW E σ).L → Bool := cellWord (prepCell E σ l) (fun i => srcs i && w i) with hF'
  set A' : (ftW E σ).L → Bool := cellWord (prepCell E σ l) (fun i => !srcs i && w i) with hA'
  have hlab7 : ∀ s, s ∉ G7.map Prod.fst → ∀ i, prepCell E σ l i ≠ Sum.inl s := fun s hs i he =>
    hs (by
      rw [← Sum.inl.inj he]
      exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩)
  have hF0 : ∀ s, s ∉ G7.map Prod.fst → F' (Sum.inl s) = false := fun s hs =>
    cellWord_apply_of_ne _ (hlab7 s hs)
  have hA0 : ∀ s, s ∉ G7.map Prod.fst → A' (Sum.inl s) = false := fun s hs =>
    cellWord_apply_of_ne _ (hlab7 s hs)
  have hv' : ∀ i, v (Sum.inl q, i) = F2.ofBool (w i) := fun i =>
    qubWord_apply (c := dataQub E σ q) (fun i j h => congrArg Prod.snd h) w i
  have hv0 : ∀ x : BN E.Q E.L (Lnk P) × Fin 7, x.1 ≠ Sum.inl q → v x = 0 := fun x hx =>
    qubWord_apply_of_ne w fun i he => hx (congrArg Prod.fst he).symm
  set F : D.L → Bool := fun s => F' (Sum.inl s) with hF
  set A : D.L → Bool := fun s => A' (Sum.inl s) with hA
  have hFl : ∀ i, F (lab i) = (srcs i && w i) := fun i =>
    cellWord_apply (prepCell_injective E σ l) _ i
  have hAl : ∀ i, A (lab i) = (!srcs i && w i) := fun i =>
    cellWord_apply (prepCell_injective E σ l) _ i
  have hpr := pRun_tprep (!t) D.basis 0 F A (Sum.inl q : BN E.Q E.L (Lnk P)) lab
    (fun _ _ => rfl) v (fun i => by
      change F (lab i) = if t + srcs i = !t then F2.toBool (v (Sum.inl q, i)) else false
      rw [hv', hFl]
      cases t <;> cases srcs i <;> cases w i <;> rfl) (fun i => by
      change A (lab i) = if t + srcs i = !t then false else F2.toBool (v (Sum.inl q, i))
      rw [hv', hAl]
      cases t <;> cases srcs i <;> cases w i <;> rfl)
  have hv'' : (fun x : BN E.Q E.L (Lnk P) × Fin 7 => if x.1 = Sum.inl q then
      (if D.basis (lab x.2) = !t then 0 else F2.ofBool ((0 : D.L →
        Bool) (lab x.2))) else v x) = 0 := by
    funext x
    by_cases hx : x.1 = Sum.inl q
    · simp only [hx, ↓reduceIte]
      split_ifs <;> rfl
    · simp only [hx, ↓reduceIte]
      exact hv0 x hx
  have hU := toP_xRun_of_pRun (!t) D.basis D.had D.ph D.dg 0 F A G7 v _ hpr hnd7
  rw [hv''] at hU
  set U : PFrame D.L D.Q :=
    (xRun D.basis D.had D.ph D.dg 0 G7 ⟨0, 0, 0, pz (!t) v⟩).toP with hUdef
  have hx := foldl_slotC_xRun D.basis D.had D.ph D.dg 0 (idealM D) G7 hnd7
    (fun y hy => hM y (hmem7 y hy)) ⟨0, 0, 0, pz (!t) v⟩
    (runC R₁ (idealM D)) (fun _ _ => ⟨rfl, rfl⟩)
  have h1 : (⟨0, 0, 0, pz (!t) v⟩ : XFr D.L D.Q).toP.act (runC R₁ (idealM D)) =
      runC R₁ (idealM D) := by
    refine act_pz_prefix_of E σ hW q P₁ _ hP w hw (!t) ?_
    by_cases hq : ∃ x ∈ P₁, x.2 = Op.prep q
    · exact Or.inl hq
    · refine Or.inr ?_
      cases hb : t
      · rfl
      · exfalso
        push Not at hq
        have hP' : E.prog = P₁ ++ ((l, Op.prep q) : E.fixC.L × Op E.fixC.Q) :: P₂ :=
          (fixC_prog_of_prepFirstS E hW).symm.trans hP
        rw [xfr_a_eq_false_of_first E g z₀ hP' (notMem_supp_prefix E hW hP hq) hb] at ha
        exact Bool.false_ne_true ha
  rw [h1] at hx
  have hpass := foldl_slotC_act_of_ptriv U (idealM D) Rest
    (fun y hy b => by rw [hM y (hmemR y hy)]; exact isLocalMat_skraus _ _ _ _ _ _)
    (fun y hy => by
      have hy7 : y.1 ∉ G7.map Prod.fst := fun h => hdisj y.1 h (List.mem_map_of_mem hy)
      refine ⟨⟨by simp only [hU, hy7, ↓reduceIte],
        funext fun b => by simp only [hU, hy7, false_and, ↓reduceIte]⟩, fun x _ => ?_⟩
      simp only [hU]
      unfold pz
      split_ifs <;> exact ⟨rfl, rfl⟩)
    (List.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ) (runC R₁ (idealM D)) G7)
  have hfix : U.act (runC D.prog (idealM D)) = runC D.prog (idealM D) := by
    have hrun : runC D.prog (idealM D) = List.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ)
        (List.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ)
          (runC R₁ (idealM D)) G7) Rest :=
      runC_append3 _ _ _ _ hprog _
    rw [← hUdef] at hx
    rw [hrun, ← hpass, ← hx]
  have hfr : (⟨fun s => F' (Sum.inl s), fun s b => F2.sign ℂ (F2.ofBool (A' (Sum.inl s) && b)), ⟨0,
    0, 0⟩⟩ :
      PFrame D.L D.Q) = U := by
    rw [hU]
    refine PFrame.mk_eq (funext fun s => ?_) (funext fun s => funext fun b => ?_) ?_
    · by_cases hs : s ∈ G7.map Prod.fst
      · simp only [hs, ↓reduceIte, hF]
      · simp only [hs, ↓reduceIte, hF0 s hs]
    · by_cases hs : s ∈ G7.map Prod.fst
      · simp only [hs, true_and, hA]
        cases A' (Sum.inl s) <;> cases b <;> simp
      · simp only [hs, false_and, ↓reduceIte, hA0 s hs, Bool.false_and, F2.ofBool_false,
          F2.sign_zero]
    · cases t <;> rfl
  rw [hfr]
  exact hfix

/-- **The cells of the encoder of a preparation read by a frame are a word of the Hamming code
on the ideal run**: at a preparation of `q` whose sign bit the exact frame `xfr E g z₀` sets,
the stabilizers of the code of the other type than the basis of the preparation, pushed through
the seven preparations of the encoder of its output copy, give the cells signs at the positions
of the word in the basis of the decoder. -/
theorem syn_prepWord (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (hσ : IsSched E.prog σ) (g : E.L → Bool) (z₀ : E.Q → F2)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) {l : E.L} {q : E.Q}
    (hl : opOf E.fixC l = .prep q) (ha : (xfr E g z₀).a l = true) :
    syn (prepWord E σ l p) = 0 := by
  have hE : PrepFirstH E.gates ∅ E.prog := QLocal.prepFirstH_of_prepFirstS hW
  have hm : ((l, Op.prep q) : E.fixC.L × Op E.fixC.Q) ∈ E.fixC.prog :=
    hl ▸ mem_prog_opOf E.fixC l
  refine syn_eq_zero_of_rows _ fun k => ?_
  set w := rowW k with hw
  set F' : (ftW E σ).L → Bool := cellWord (prepCell E σ l) (fun i => srcs i && w i) with hF'
  set A' : (ftW E σ).L → Bool := cellWord (prepCell E σ l) (fun i => !srcs i && w i) with hA'
  have hU := act_runC_ftW E σ hE hσ _
    (act_prepSign_sft E σ hW g z₀ hl ha w ⟨syn_rowW k, par_rowW k⟩)
  have hr : ∀ (u : W7) (c : WCell (sft E.fixC).prog (sftTime E.fixC σ)),
      cellWord (prepCell E σ l) u (Sum.inr c) = false := fun u c =>
    cellWord_apply_of_ne u fun i h => Sum.inl_ne_inr h
  have hfr : (⟨Sum.elim (fun s => F' (Sum.inl s)) fun _ => false,
      Sum.elim (fun s b => F2.sign ℂ (F2.ofBool (A' (Sum.inl s) && b))) fun _ _ => 1, ⟨0, 0, 0⟩⟩ :
        PFrame (ftW E σ).L (ftW E σ).Q) = ⟨F', fun c b => F2.sign ℂ (F2.ofBool (A' c && b)), ⟨0, 0,
          0⟩⟩ :=
    PFrame.mk_eq (funext fun c => by rcases c with s | c <;> [rfl; exact (hr _ c).symm])
      (funext fun c => funext fun b => by rcases c with s | c <;> [rfl; simp [hA', hr]]) rfl
  have hF : ∀ c, F' c = true → c ∈ prepCells E σ := fun c hc => by
    obtain ⟨i, rfl, hi⟩ := cellWord_eq_true hc
    exact (prepCell_mem_prepCells E σ hm i).mpr ((Bool.and_eq_true _ _).mp hi).1
  have hA : ∀ c, A' c = true → c ∉ prepCells E σ := fun c hc hmem => by
    obtain ⟨i, rfl, hi⟩ := cellWord_eq_true hc
    have h1 := (prepCell_mem_prepCells E σ hm i).mp hmem
    simp [h1] at hi
  have e := runB0_eq_of_signFrame E σ F' A' hF hA (hfr ▸ hU) p
  have hsum : F' + A' = cellWord (prepCell E σ l) w := by
    rw [hF', hA', ← cellWord_add]
    congr 1
    funext i
    simp only [Pi.add_apply]
    cases srcs i <;> cases w i <;> rfl
  have hpr : (∏ c, F2.sign ℂ (F2.ofBool (p.1 c && (F' c + A' c)))) = pairing w (prepWord E σ l p) :=
    by
    rw [show prepWord E σ l p = fun j => p.1 (prepCell E σ l j) from rfl,
      ← prod_sg_cellWord p.1 (prepCell_injective E σ l) w]
    exact prod_congr rfl fun c _ => by rw [← Pi.add_apply F' A', hsum]
  rw [hpr] at e
  have h1 : ((pairing w (prepWord E σ l p) : ℤ) : ℂ) = 1 :=
    mul_right_cancel₀ hp (e.symm.trans (one_mul _).symm)
  rw [pairing] at h1
  split_ifs at h1 with hk
  · norm_num at h1
  · simpa using hk

/-- **The decoded bit of a preparation on the ideal run** is the parity of the word of the
cells of its encoder on the representative, when the frame sets its sign bit. -/
theorem liveDec_prep (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (hσ : IsSched E.prog σ) (g : E.L → Bool) (z₀ : E.Q → F2)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) {l : E.L} {q : E.Q}
    (hl : opOf E.fixC l = .prep q) (ha : (xfr E g z₀).a l = true) :
    liveDec E σ l p = par (fun i => lamW i && prepWord E σ l p i) := by
  have hE : PrepFirstH E.gates ∅ E.prog := QLocal.prepFirstH_of_prepFirstS hW
  obtain ⟨h1, h2⟩ := trkBefore_est_zero E σ hE hσ p hp l
  have he : (if E.fixC.basis l then (trkBefore E σ l p).2 else (trkBefore E σ l p).1).est q =
      0 := by
    split_ifs
    · rw [h2]; rfl
    · rw [h1]; rfl
  have hs := syn_prepWord E σ hW hσ g z₀ p hp hl ha
  have e1 : liveDec E σ l p = dec (prepWord E σ l p +
      (if E.fixC.basis l then (trkBefore E σ l p).2 else (trkBefore E σ l p).1).est q) := by
    unfold liveDec
    rw [hl]
  rw [e1, he, add_zero, CSSTower.dec_of_syn hs, par_lamW_and _ hs]

/-- **The phase of the lift of an exact frame on the ideal run** is its phase at the decoded
configuration. -/
theorem liftPh_xfr (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (hσ : IsSched E.prog σ) (g : E.L → Bool) (z₀ : E.Q → F2) (xb zb : E.Q → Bool)
    (φ : ZMod 4) (hπ : (xfr E g z₀).π = bp xb zb φ) (p : Cfg (ftW E σ).L (ftW E σ).Q)
    (hp : runB0 E σ p ≠ 0) :
    liftPh E σ (xfr E g z₀) p = (xfr E g z₀).toP.mono ((starFam E σ).dCfg (IsLive E) p) := by
  have hE : PrepFirstH E.gates ∅ E.prog := QLocal.prepFirstH_of_prepFirstS hW
  have hlive : ∀ l, ((∃ q, opOf E.fixC l = .prep q) ∨ ∃ q, opOf E.fixC l = .meas q) →
      IsLive E l := fun l h => ⟨(l, opOf E.fixC l), mem_prog_opOf E.fixC l, rfl, h⟩
  have hd1 : ∀ l (h : IsLive E l), ((starFam E σ).dCfg (IsLive E) p).1 l = liveDec E σ l p :=
    fun l h => by
      change (if h : IsLive E l then liveDec E σ l p else false) = _
      simp only [h, ↓reduceDIte]
  refine liftPh_eq_mono E σ _ xb zb φ hπ p _ (xfr_a_live E hW g z₀)
    (fun l q hl ha => ?_) (fun l q hl ha => ?_) (fun q _ => ?_)
  · rw [hd1 l (hlive l (Or.inl ⟨q, hl⟩))]
    exact liveDec_prep E σ hW hσ g z₀ p hp hl ha
  · rw [hd1 l (hlive l (Or.inr ⟨q, hl⟩))]
    exact liveDec_meas E σ hW hσ p hp hl
  · have hs := syn_dataWord E σ hW hσ p hp q
    change (if dec (dataWord E σ q p + (trkEnd E σ p).1.est q) then 1 else 0) = _
    rw [(trkEnd_est_zero E σ hE hσ p hp).1]
    change (if dec (dataWord E σ q p + 0) then 1 else 0) = _
    rw [add_zero, CSSTower.dec_of_syn hs, par_lamW_and _ hs]
    rfl
/-- **The lift of an exact frame on the ideal run** (Lemma 15.7, eq. (15.63), without faults;
Section 14.4.2): for an exact frame of `E` there are representatives `o` of the logical
operator on the blocks such that the flips of the blocks that the frame flips keep the
configurations of the ideal run, and on them the ideal run is its value at the flipped
configuration times the phase of the frame at the decoded configuration. Every location of `E`,
waits included, acts on prepared qubits (`hW`). -/
theorem lift_xfr (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) (g : E.L → Bool)
    (z₀ : E.Q → F2) :
    ∃ o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7),
      (∀ p, runB0 E σ p = 0 →
        runB0 E σ ((starFam E σ).flL o (flipped E ((xfr E g z₀).c, (xfr E g z₀).π.x)) p) = 0) ∧
      ∀ p, runB0 E σ p ≠ 0 →
        runB0 E σ p = (xfr E g z₀).toP.mono ((starFam E σ).dCfg (IsLive E) p) *
          runB0 E σ ((starFam E σ).flL o (flipped E ((xfr E g z₀).c, (xfr E g z₀).π.x)) p) := by
  obtain ⟨-, xb, zb, φ, -, hπ, -⟩ := exists_simFrame E hW g z₀
  exact ⟨fun _ => some 6, lift_xfr_of_liftPh E σ hW hσ g z₀ fun p hp =>
    liftPh_xfr E σ hW hσ g z₀ xb zb φ hπ p hp⟩

end QHam

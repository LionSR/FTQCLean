/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent157Complete
import FTQCLean.FT.Hamiltonian.Uniform157Gadget
import FTQCLean.FT.Hamiltonian.Uniform157SymFr

/-!
# The *-decoder on weighted runs and its logical shifts

The decoder of one level of the simulation (Lemma 15.7 of the book, eq. (15.67)) sends the fault
runs of the simulation of a circuit to combinations of fault runs of the circuit. This file
proves two further properties of it.

* **Weights** (`QHam.exists_starDec`, third statement). A weight is a function of a configuration
  of the simulation that is changed neither by the flips of the blocks of the decoder nor by the
  cells of the preparations. The decoder also sends the fault runs times a weight to combinations
  of fault runs. The function that is `1` if the measurements in the EC gadgets of a part of the
  program without measurements record `0`, and `0` otherwise, is a weight.
* **Logical shifts** (fourth statement). A logical flip of the data block of a qubit, on vectors
  whose frame tracked at the end is trivial on the qubit, is a flip of the decoded qubit.

They are used to extend the decoder to simulations whose input is any state of a register.

## Main statements

* `QHam.decB_weight`: the basis of the decoder commutes with the weights.
* `QHam.exists_starDec`: the decoder with its record, weights and logical shifts.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### Weights and the basis of the decoder -/

/-- **The Hadamard transform of a set of cells commutes with the functions that do not depend on
these cells.** -/
theorem cellHad_mul_of {L Q : Type} [Fintype L] [DecidableEq L] (C : Finset L)
    {f : Cfg L Q → ℂ}
    (hf : ∀ p p' : Cfg L Q, p'.2 = p.2 → (∀ l, l ∉ C → p'.1 l = p.1 l) → f p' = f p)
    (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    cellHad C (fun r => f r * ξ r) p = f p * cellHad C ξ p := by
  simp only [cellHad_apply]
  rw [mul_left_comm (f p), mul_sum _ _ (f p)]
  refine congrArg (_ * ·) (sum_congr rfl fun t _ => ?_)
  split_ifs with h
  · rw [hf p (t, p.2) rfl h]
    ring
  · rw [mul_zero]

section Star

variable (E : STower.Circuit Out) (σ : E.L → ℕ)

/-- Two registers that agree off the cells of the preparations have the same record. -/
theorem recS_eq_of_prepCells {p p' : Cfg (ftW E σ).L (ftW E σ).Q}
    (h : ∀ l, l ∉ prepCells E σ → p'.1 l = p.1 l) : recS E σ p' = recS E σ p := by
  funext s
  refine congrFun (regRec_congr_of_meas (ftW E σ).prog fun x hx q hq => h x.1 fun hmem => ?_) _
  simp only [prepCells, mem_filter, mem_univ, true_and] at hmem
  obtain ⟨y, hy, ⟨q', hq'⟩, i, -, hxi⟩ := hmem
  rcases mem_wprog.mp hx with ⟨z, hz, rfl⟩ | ⟨c, rfl⟩
  · have hmem : (gs E.fixC.prog y.1 (Sum.inl (Sum.inl (0, Sum.inl i))),
        gadOp y.1 y.2 (Sum.inl (Sum.inl (0, Sum.inl i)))) ∈ CSSTower.ftProg E.fixC.prog :=
      List.mem_flatMap.mpr ⟨y, hy, List.mem_append_left _
        (List.mem_map.mpr ⟨_, mem_hLabels _, rfl⟩)⟩
    have hz' := List.inj_on_of_nodup_map (CSSTower.nodup_ftProg E.fixC.nodup) hz hmem
      (Sum.inl_injective hxi)
    subst hz'
    simp only [hq'] at hq
    cases hq
  · exact Sum.inr_ne_inl hxi

/-- The tracked frames depend on the record only. -/
theorem trkEnd_congr {p p' : Cfg (ftW E σ).L (ftW E σ).Q} (h : recS E σ p' = recS E σ p) :
    trkEnd E σ p' = trkEnd E σ p := by
  unfold trkEnd
  rw [h]

/-- **A weight of the \*-decoder**: a function of the configuration of the simulation that depends
neither on the cells of the preparations of the data blocks nor on the copies of the measured
ancillas, and that the flips of the blocks of the decoder do not change. -/
structure IsWeight (f : Cfg (ftW E σ).L (ftW E σ).Q → ℂ) : Prop where
  prep : ∀ p p' : Cfg (ftW E σ).L (ftW E σ).Q, p'.2 = p.2 →
    (∀ l, l ∉ prepCells E σ → p'.1 l = p.1 l) → f p' = f p
  copy : ∀ p, f (mShift E σ p) = f p
  flip : ∀ i u p, f ((starFam E σ).fl i u p) = f p

/-- **The function `1` of the configurations with record `0` at a set of sites** without the
measurements of the gadgets of the measurements of `E` is a weight. -/
theorem isWeight_rec (S : Site E.fixC.prog → Prop)
    (hS : ∀ s, S s → ∀ l q i, opOf E.fixC l = .meas q → s ≠ gs E.fixC.prog l (Sum.inr (true, i))) :
    open Classical in
    IsWeight E σ fun p => if ∀ s, S s → recS E σ p s = false then 1 else 0 := by
  classical
  refine ⟨fun p p' _ h => ?_, fun p => rfl, fun i u p => ?_⟩
  · simp only [recS_eq_of_prepCells E σ h]
  · refine if_congr (forall_congr' fun s => forall_congr' fun hs => ?_) rfl rfl
    rcases i with l | q
    · refine iff_of_eq (congrArg (· = false) ?_)
      rcases isLive_cases l.property with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hc : liveCell E σ l.val = prepCell E σ l.val := by rw [liveCell, hq]
        refine (recS_flCells E σ _ u p s).trans ?_
        cases h : regRec (ftProg E.fixC.prog)
          (fun s' => cellWord (liveCell E σ l.val) u (Sum.inl s')) s
        · exact HTower.bool_add_false _
        · exfalso
          obtain ⟨⟨y, hy, hys, q', hq'⟩, hw⟩ := regRec_eq_true h
          obtain ⟨i, hci, -⟩ := cellWord_eq_true hw
          rw [hc] at hci
          obtain ⟨x, -, -, hop⟩ := mem_ftProg_gs hy (hys.trans (Sum.inl.inj hci).symm)
          exact gadOp_inl_inl_ne_meas _ _ _ _ q' (hop.symm.trans hq')
      · exact recS_flCells_liveCell E σ l.val u p (hS s hs l.val q · hq)
    · exact Iff.rfl

variable {E σ}

/-- **The basis of the decoder commutes with the weights.** -/
theorem decB_weight {f : Cfg (ftW E σ).L (ftW E σ).Q → ℂ} (hf : IsWeight E σ f)
    (ξ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ) :
    decB E σ (fun p => f p * ξ p) = fun p => f p * decB E σ ξ p := by
  funext p
  change mSign E σ p * cellHad (prepCells E σ) (fun p => f p * ξ p) (mShift E σ p) =
    f p * (mSign E σ p * cellHad (prepCells E σ) ξ (mShift E σ p))
  rw [cellHad_mul_of _ hf.prep, hf.copy]
  ring

/-- **The logical shifts commute with the weights.** -/
theorem shCfg_weight {f : Cfg (ftW E σ).L (ftW E σ).Q → ℂ} (hf : IsWeight E σ f)
    (t : Cfg E.L E.Q) (ξ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ) :
    (starFam E σ).shCfg (IsLive E) t (fun p => f p * ξ p) =
      fun p => f p * (starFam E σ).shCfg (IsLive E) t ξ p := by
  have key : ∀ is : List ({l : E.L // IsLive E l} ⊕ E.Q),
      (is.map fun i => blockShift ((starFam E σ).fl i) ((starFam E σ).e i)).foldr
        (fun A B => A ∘ₗ B) LinearMap.id (fun p => f p * ξ p) =
      fun p => f p * (is.map fun i => blockShift ((starFam E σ).fl i)
        ((starFam E σ).e i)).foldr (fun A B => A ∘ₗ B) LinearMap.id ξ p := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply]
      rw [ih]
      exact blockShift_mul _ _ (hf.flip i) _
  exact key _

/-! ### The support of the basis of the decoder -/

/-- **The basis of the decoder changes only the cells of the preparations and the measured
ancillas.** -/
theorem exists_of_decB_ne_zero {ξ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ}
    {p : Cfg (ftW E σ).L (ftW E σ).Q} (h : decB E σ ξ p ≠ 0) :
    ∃ p', ξ p' ≠ 0 ∧ (∀ l, l ∉ prepCells E σ → p.1 l = p'.1 l) ∧
      p'.2 = p.2 + mCopy E σ p.1 := by
  have h' : cellHad (prepCells E σ) ξ (mShift E σ p) ≠ 0 :=
    right_ne_zero_of_mul (show mSign E σ p * cellHad (prepCells E σ) ξ (mShift E σ p) ≠ 0 from h)
  rw [cellHad_apply] at h'
  obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h')
  split_ifs at hs with hA
  · exact ⟨(s, p.2 + mCopy E σ p.1), right_ne_zero_of_mul hs, fun l hl => (hA l hl).symm, rfl⟩
  · exact absurd rfl hs

/-- The copy of the cells does not touch the data blocks. -/
theorem dataWord_mShift (q : E.Q) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    dataWord E σ q (mShift E σ p) = dataWord E σ q p := by
  funext i
  have h0 : mCopy E σ p.1 (dataQub E σ q i) = 0 :=
    sum_eq_zero fun l _ => sum_eq_zero fun i' _ => ite_eq_right_iff.mpr fun h =>
      absurd (congrArg Prod.fst h.2) Sum.inr_ne_inl
  change decide ((p.2 + mCopy E σ p.1) (dataQub E σ q i) = 1) = _
  rw [Pi.add_apply, h0, add_zero]
  rfl

/-- **The decoded qubits of a configuration of the simulation**: the decoded bits of the data
blocks in the frame tracked to the end. -/
noncomputable def decQ (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : E.Q → F2 :=
  fun q => if dec (dataWord E σ q p + (trkEnd E σ p).1.est q) then 1 else 0

/-- The weights of the representatives with a trivial frame add up to `1`. -/
theorem sum_shiftCoef_zero : ∑ o, shiftCoef o 0 = 1 := by
  have h : ∀ o, shiftCoef o 0 = ((starWt o : ℤ) : ℂ) / 4 := fun o => by
    rw [shiftCoef, pairing_comm, pairing_zero_left, mul_one]
  simp only [h, ← sum_div]
  rw [← Int.cast_sum, sum_starWt]
  norm_num

/-! ### The decoder -/

/-- **The \*-decoder of one level, on weighted runs and with its logical shifts** (Lemma 15.7,
eq. (15.67); Section 14.4.2): an isometry `Dec` of the amplitude vectors of the simulation of `E`
into those of `E` with junk such that

* the decoded configurations of a vector carry the decoded record and the decoded qubits of its
  configurations,
* the fault runs with bad locations in `Ω`, times a weight, become combinations of the fault runs
  of `E` on `Ω`,
* a logical flip of the data block of `q` on a vector whose tracked frame is trivial on `q` is
  a flip of the decoded qubit `q`. -/
theorem exists_starDec (E : STower.Circuit Out) (σ : E.L → ℕ) (hW : PrepFirstS ∅ E.prog)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      (∀ ξ ξ', ∑ q, star (Dec ξ q) * Dec ξ' q = ∑ p, star (ξ p) * ξ' p) ∧
      (∀ ξ q, Dec ξ q ≠ 0 → ∃ p, ξ p ≠ 0 ∧ regRec E.prog q.1.1 = decR E σ p ∧
        q.1.2 = decQ E σ p) ∧
      (∀ f, IsWeight E σ f → ∀ (Ω : Finset E.L) (Φ : Finset (ftW E σ).L), badW E σ Φ ⊆ Ω →
        ∀ M ∈ Frames (ftW E σ) Φ, ∀ j,
          (fun y => Dec (fun p => f p * runC (ftW E σ).prog M p) (y, j)) ∈ runSpanC E Ω) ∧
      ∀ (q : E.Q) (ξ ξ' : Cfg (ftW E σ).L (ftW E σ).Q → ℂ),
        (∀ p, ξ' p ≠ 0 → (trkEnd E σ p).2.est q = 0) →
        (∀ o p, ξ (p.1, p.2 + qubWord (dataQub E σ q) (oddRep o)) = ξ' p) →
        ∀ y j, Dec ξ' (y, j) = Dec ξ (y + (0, Pi.single q 1), j) := by
  classical
  set S := starShiftB E σ hW hσ with hS
  obtain ⟨Dec, hin, hsup, hsh, hmul⟩ :=
    exists_shiftDecoder S.T S.dC S.sh S.dC_mem S.sh_add S.sh_inner S.sh_fibre
  refine ⟨Cfg (ftW E σ).L (ftW E σ).Q, inferInstance, Dec ∘ₗ S.B,
    fun ξ ξ' => (hin _ _).trans (S.B_inner ξ ξ'), fun ξ q h => ?_, fun f hf Ω Φ hΦ M hM j => ?_,
    fun q ξ ξ' h0 hfl y j => ?_⟩
  · obtain ⟨p', hp', hq⟩ : ∃ p', S.B ξ p' ≠ 0 ∧ Dec (Pi.single p' 1) q ≠ 0 := by
      by_contra! hc
      refine h ?_
      rw [LinearMap.comp_apply, eq_sum_single (S.B ξ), map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun p' _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases h0 : S.B ξ p' = 0
      · rw [h0, zero_mul]
      · rw [hc p' h0, mul_zero]
    obtain ⟨p, hp, hp1, hp2⟩ := exists_of_decB_ne_zero (E := E) (σ := σ) hp'
    have hrec : recS E σ p' = recS E σ p := recS_eq_of_prepCells E σ hp1
    have hy : q.1 = (starFam E σ).dCfg (IsLive E) p' := hsup p' q hq
    refine ⟨p, hp, ?_, ?_⟩
    · rw [hy]
      refine (S.rec_dC p').trans ?_
      exact congrArg (fun r => regRec E.prog (decRecS E.fixC.prog E.fixC.had E.fixC.ph
        E.fixC.basis false r)) hrec
    · rw [hy]
      funext q₀
      have hd : dataWord E σ q₀ p = dataWord E σ q₀ p' := by
        rw [← dataWord_mShift q₀ p']
        exact funext fun i => congrArg (fun z : (ftW E σ).Q → F2 =>
          decide (z (dataQub E σ q₀ i) = 1)) hp2
      change (if dec (dataWord E σ q₀ p' + (trkEnd E σ p').1.est q₀) then (1 : F2) else 0) = _
      rw [decQ, trkEnd_congr E σ hrec, hd]
  · refine stabFix_le_runSpanC E hE Ω (mem_stabFix.mpr fun V hV => ?_)
    rw [PFrame.act_eq_mono]
    funext y
    have e : (fun p => V.mono (S.dC p) * S.sh (V.flip, V.pauli.x)
        (S.B fun p => f p * runC (ftW E σ).prog M p) p) =
        S.B fun p => f p * runC (ftW E σ).prog M p := by
      have h1 : S.B (fun p => f p * runC (ftW E σ).prog M p) =
          fun p => f p * S.B (runC (ftW E σ).prog M) p := decB_weight hf _
      have h2 : S.sh (V.flip, V.pauli.x) (fun p => f p * S.B (runC (ftW E σ).prog M) p) =
          fun p => f p * S.sh (V.flip, V.pauli.x) (S.B (runC (ftW E σ).prog M)) p :=
        shCfg_weight hf _ _
      rw [h1, h2]
      funext p
      rw [mul_left_comm]
      exact congrArg (f p * ·) (congrFun (S.fix Ω V hV Φ hΦ M hM) p)
    have e := congrArg (fun η => Dec η (y, j)) e
    simp only [hmul (fun y => V.mono y)] at e
    rw [hsh _ (S.stab_mem Ω V hV)] at e
    exact e
  · have hT : ((0, Pi.single q 1) : Cfg E.L E.Q) ∈ S.T := fun _ _ => rfl
    have key : S.sh (0, Pi.single q 1) (S.B ξ) = S.B ξ' := by
      have hsing : (univ.filter fun i => cfgIdx (IsLive E)
          ((0, Pi.single q 1) : Cfg E.L E.Q) i = true) = {Sum.inr q} := by
        ext i
        rw [mem_filter, mem_singleton]
        rcases i with l | q'
        · exact ⟨fun h => absurd h.2 Bool.false_ne_true, fun h => absurd h Sum.inl_ne_inr⟩
        · change _ ∧ decide ((Pi.single q 1 : E.Q → F2) q' = 1) = true ↔ _
          by_cases hq : q' = q
          · subst hq
            simp
          · simp [hq]
      have hsh1 : S.sh (0, Pi.single q 1) =
          blockShift ((starFam E σ).fl (Sum.inr q)) ((starFam E σ).e (Sum.inr q)) := by
        change ((univ.filter fun i => cfgIdx (IsLive E)
          ((0, Pi.single q 1) : Cfg E.L E.Q) i = true).toList.map _).foldr _ _ = _
        rw [hsing, toList_singleton]
        rfl
      have hB : ∀ o p, S.B ξ ((starFam E σ).fl (Sum.inr q) (oddRep o) p) = S.B ξ' p := by
        intro o p
        set x := qubWord (dataQub E σ q) (oddRep o) with hx
        have hx0 : ∀ l i, x (ancQub E σ l i) = 0 := blkX_ancQub E σ (Sum.inr q) (oddRep o)
        have h1 : mSign E σ (p.1, p.2 + x) = mSign E σ p :=
          prod_congr rfl fun l _ => prod_congr rfl fun i _ => by
            simp only [Pi.add_apply, hx0, add_zero]
        have h2 : mShift E σ (p.1, p.2 + x) = (p.1, p.2 + mCopy E σ p.1 + x) :=
          Prod.ext rfl (add_right_comm _ _ _)
        change mSign E σ (p.1, p.2 + x) * cellHad (prepCells E σ) ξ (mShift E σ (p.1, p.2 + x)) =
          mSign E σ p * cellHad (prepCells E σ) ξ' (mShift E σ p)
        rw [h1, h2, cellHad_add_snd]
        refine congrArg (fun η => _ * cellHad (prepCells E σ) η (mShift E σ p)) (funext fun r => ?_)
        exact hfl o r
      rw [hsh1]
      funext p
      rw [blockShift_apply]
      by_cases hp : S.B ξ' p = 0
      · rw [hp]
        exact sum_eq_zero fun o _ => by rw [hB, hp, mul_zero]
      · obtain ⟨p', hp', hp1, -⟩ := exists_of_decB_ne_zero (E := E) (σ := σ) hp
        have he : (starFam E σ).e (Sum.inr q) p = 0 := by
          change (trkEnd E σ p).2.est q = 0
          rw [trkEnd_congr E σ (recS_eq_of_prepCells E σ hp1)]
          exact h0 p' hp'
        simp only [hB, he, ← sum_mul, sum_shiftCoef_zero, one_mul]
    exact (congrArg (fun η => Dec η (y, j)) key).symm.trans (hsh _ hT _ y j)

end Star

end QHam

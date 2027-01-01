/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.CliffordMeasurement.VerGadgets

/-!
# Shor error correction with verified cat states, in Hilbert space

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 12.3 (§12.2) with the
cat states prepared and verified as in Section 12.1.3. The circuit
`PauliFrame.Ancilla.verShorStateCircuit S t ρ γ` measures the generators of the stabilizer of the
code `S` in `(t + 1)²` rounds, the cat state of the measurement of the generator `j` in the round
`i` being `γ i j`, and corrects the agreed syndrome. Here it is applied to an arbitrary code
block, and is shown to be fault-tolerant error correction when every `γ i j` is the accepted
output of a branch of the verified cat preparation, with arbitrary faults everywhere.

A Pauli branch of the circuit is linear in each cat state. For cat states hit by Pauli errors it
is, up to a phase, a Pauli branch of the circuit with ideal cat states, the errors being faults at
the cat locations; so Theorem 12.3 for ideal cat states followed by faults
(`PauliFrame.AncCircuit.shorCircuit_hilbert_isFTECH`) applies.

## Main definitions

* `PauliFrame.Ancilla.CatRec`: the data of the cat states of Shor error correction.
* `StabProtocol.Multi.VerPrepared.VerShorECBranch`: the Kraus branches of Shor error correction
  with verified cat states, with their faults.

## Main statements

* `PauliFrame.Ancilla.verShorStateCircuit_krausOp_isFTECH`: Theorem 12.3 with given cat states.
* `StabProtocol.Multi.VerPrepared.VerShorECBranch.isFTEC`: Theorem 12.3 with verified cat
  states.
-/

open Finset Matrix

namespace PauliFrame.Ancilla

open QCode PauliFrame.ECCircuit PauliFrame.AncCircuit PauliFrame.CatMeasCircuit VerifiedCatChain

variable {Q : Type} [Fintype Q] [DecidableEq Q] {S : StabCode Q} {t : ℕ}

/-! ### Dependence on the cat states -/

/-- The Pauli branches of the circuit with given cat states do not depend on the cat states. -/
theorem verShorStateCircuit_isPauliFault_iff {ρ : ℕ → ℕ → Q → F2}
    {Ψ : Finset (VecShorLoc S t)} {Pf : VecShorLoc S t → Pauli (Q ⊕ Q)}
    {γ γ' : ℕ → ℕ → (Q → F2) → ℂ} :
    (verShorStateCircuit S t ρ γ).IsPauliFault Ψ Pf ↔
      (verShorStateCircuit S t ρ γ').IsPauliFault Ψ Pf := by
  simp only [LocGadget.IsPauliFault, verShorStateCircuit]

/-- A Pauli branch of the circuit with given cat states: the rounds, then the correction. -/
theorem verShorStateCircuit_pauliBranch_eq (S : StabCode Q) (t : ℕ) (ρ : ℕ → ℕ → Q → F2)
    (γ : ℕ → ℕ → (Q → F2) → ℂ) (Pf : VecShorLoc S t → Pauli (Q ⊕ Q)) :
    (verShorStateCircuit S t ρ γ).pauliBranch Pf =
      (corrGadget (κ := Q) ((minWeightSympDecoder fun j : Fin (shorGenCount S) =>
          (shorGen S j).toSymp) (agreed ((t + 1) * (t + 1)) t
            (recSynd (shorGenCount S) ρ)))).pauliBranch (fun l => Pf (Sum.inr l)) *
        (seqGadget (fun i => verShorRound S (ρ i) (γ i)) ((t + 1) * (t + 1))).eval
          (fun l => Pauli.toMatrix (Pf (Sum.inl l))) :=
  rfl

/-- A Pauli branch of the circuit with given cat states only depends on the cat states of its
steps. -/
theorem verShorStateCircuit_pauliBranch_congr (ρ : ℕ → ℕ → Q → F2)
    (Pf : VecShorLoc S t → Pauli (Q ⊕ Q)) {γ γ' : ℕ → ℕ → (Q → F2) → ℂ}
    (h : ∀ i < (t + 1) * (t + 1), ∀ j < shorGenCount S, γ i j = γ' i j) :
    (verShorStateCircuit S t ρ γ).pauliBranch Pf =
      (verShorStateCircuit S t ρ γ').pauliBranch Pf := by
  have hs : (seqGadget (fun i => verShorRound S (ρ i) (γ i)) ((t + 1) * (t + 1))).eval =
      (seqGadget (fun i => verShorRound S (ρ i) (γ' i)) ((t + 1) * (t + 1))).eval :=
    seqGadget_eval_congr fun i hi => seqGadget_eval_congr fun j hj => by rw [h i hi j hj]
  rw [verShorStateCircuit_pauliBranch_eq, verShorStateCircuit_pauliBranch_eq, hs]

/-- **Linearity in one cat state.** A Pauli branch of the circuit with given cat states is linear
in the cat state of the step `(i₀, j₀)`. -/
theorem verShorStateCircuit_pauliBranch_update (ρ : ℕ → ℕ → Q → F2)
    (Pf : VecShorLoc S t → Pauli (Q ⊕ Q)) (γ : ℕ → ℕ → (Q → F2) → ℂ) {i₀ j₀ : ℕ}
    (hi : i₀ < (t + 1) * (t + 1)) (hj : j₀ < shorGenCount S) :
    ∃ Λ : ((Q → F2) → ℂ) →ₗ[ℂ] Matrix (Q → F2) (Q → F2) ℂ, ∀ c,
      (verShorStateCircuit S t ρ
        (Function.update γ i₀ (Function.update (γ i₀) j₀ c))).pauliBranch Pf = Λ c := by
  have hround : ∀ N, ∃ Λ : ((Q → F2) → ℂ) →ₗ[ℂ] Matrix (Q → F2) (Q → F2) ℂ, ∀ c,
      (verShorRound S (ρ i₀)
        (Function.update γ i₀ (Function.update (γ i₀) j₀ c) i₀)).eval N = Λ c := by
    intro N
    simp only [Function.update_self]
    exact seqGadget_eval_linear (fun c j => stepGadget
      (fullLayer (shorGen S j).toSymp (shorCtrl S j)) (CatCircuit.full (shorGen S j).toSymp).pos
      (vecPrep (Function.update (γ i₀) j₀ c j)) (ρ i₀ j))
      (fun j hj c c' => by simp only [Function.update_of_ne hj])
      (fun N' => ⟨(gadgetBil (Equiv.refl _) (contractX (ρ i₀ j₀))).flip ((mlSumElim seqBilQ
        (layerQ (fullLayer (shorGen S j₀).toSymp (shorCtrl S j₀)).mat)
        (layerQ 1)) fun l => N' (Sum.inr l)), fun c => by simp only [Function.update_self]; rfl⟩)
      hj N
  obtain ⟨Λ, hΛ⟩ := seqGadget_eval_linear (fun c i => verShorRound S (ρ i)
      (Function.update γ i₀ (Function.update (γ i₀) j₀ c) i))
    (fun i hi c c' => by simp only [Function.update_of_ne hi]) hround hi
    (fun l => Pauli.toMatrix (Pf (Sum.inl l)))
  refine ⟨LinearMap.mulLeft ℂ ((corrGadget (κ := Q)
    ((minWeightSympDecoder fun j : Fin (shorGenCount S) => (shorGen S j).toSymp)
      (agreed ((t + 1) * (t + 1)) t
        (recSynd (shorGenCount S) ρ)))).pauliBranch fun l => Pf (Sum.inr l)) ∘ₗ Λ, fun c => ?_⟩
  rw [verShorStateCircuit_pauliBranch_eq, hΛ]
  rfl

/-- **Linearity of a Pauli branch in the cat states.** If a subspace `V` of operators contains
the Pauli branch on `Pf` for every family of cat states with `γ i j ∈ G i j`, and every `G i j`
is nonempty, it contains it for every family with `γ i j` in the span of `G i j`. -/
theorem verShorStateCircuit_pauliBranch_mem_of_span {ρ : ℕ → ℕ → Q → F2}
    {Pf : VecShorLoc S t → Pauli (Q ⊕ Q)} {V : Submodule ℂ (Matrix (Q → F2) (Q → F2) ℂ)}
    {G : ℕ → ℕ → Set ((Q → F2) → ℂ)} (hG : ∀ i j, (G i j).Nonempty)
    (h : ∀ γ : ℕ → ℕ → (Q → F2) → ℂ, (∀ i j, γ i j ∈ G i j) →
      (verShorStateCircuit S t ρ γ).pauliBranch Pf ∈ V)
    {γ : ℕ → ℕ → (Q → F2) → ℂ} (hγ : ∀ i j, γ i j ∈ Submodule.span ℂ (G i j)) :
    (verShorStateCircuit S t ρ γ).pauliBranch Pf ∈ V := by
  classical
  set N := (t + 1) * (t + 1)
  set m := shorGenCount S
  have key : ∀ A : Finset (ℕ × ℕ), A ⊆ range N ×ˢ range m → ∀ δ : ℕ → ℕ → (Q → F2) → ℂ,
      (∀ i j, δ i j ∈ Submodule.span ℂ (G i j)) → (∀ i j, (i, j) ∉ A → δ i j ∈ G i j) →
      (verShorStateCircuit S t ρ δ).pauliBranch Pf ∈ V := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact fun _ δ _ hδ => h δ fun i j => hδ i j (Finset.notMem_empty _)
    | insert p A hp ih =>
      intro hA δ hδs hδ
      obtain ⟨i₀, j₀⟩ := p
      have hp' := hA (Finset.mem_insert_self _ _)
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp'
      obtain ⟨Λ, hΛ⟩ := verShorStateCircuit_pauliBranch_update (S := S) ρ Pf δ hp'.1 hp'.2
      have hupd : ∀ c i j, Function.update δ i₀ (Function.update (δ i₀) j₀ c) i j =
          if i = i₀ ∧ j = j₀ then c else δ i j := by
        intro c i j
        by_cases hi : i = i₀
        · subst hi
          by_cases hj : j = j₀
          · subst hj
            simp
          · simp [hj]
        · simp [hi]
      have hsub : Submodule.span ℂ (G i₀ j₀) ≤ V.comap Λ := by
        refine Submodule.span_le.2 fun c hc => ?_
        rw [SetLike.mem_coe, Submodule.mem_comap, ← hΛ]
        refine ih ((Finset.subset_insert _ _).trans hA) _ (fun i j => ?_) (fun i j hij => ?_)
        · rw [hupd]
          split_ifs with h'
          · obtain ⟨rfl, rfl⟩ := h'
            exact Submodule.subset_span hc
          · exact hδs i j
        · rw [hupd]
          split_ifs with h'
          · obtain ⟨rfl, rfl⟩ := h'
            exact hc
          · refine hδ i j fun hm => ?_
            rcases Finset.mem_insert.1 hm with he | he
            · exact h' (Prod.mk.inj he)
            · exact hij he
      have hmem := hsub (hδs i₀ j₀)
      rwa [Submodule.mem_comap, ← hΛ, Function.update_eq_self, Function.update_eq_self] at hmem
  choose g hg using hG
  have hcongr := verShorStateCircuit_pauliBranch_congr (S := S) ρ Pf
    (γ' := fun i j => if i < N ∧ j < m then γ i j else g i j)
    (γ := γ) fun i hi j hj => by
      simp only [show i < N ∧ j < m from ⟨hi, hj⟩, and_self, ↓reduceIte]
  rw [hcongr]
  refine key _ subset_rfl _ (fun i j => ?_) (fun i j hij => ?_)
  · split_ifs
    · exact hγ i j
    · exact Submodule.subset_span (hg i j)
  · have hij' : ¬ (i < N ∧ j < m) := fun h' => hij (by simpa using h')
    simp only [hij', ↓reduceIte]
    exact hg i j

/-! ### Pauli-damaged cat states as faults of the circuit with ideal cat states -/

/-- **The faults of `shorFill` are a Pauli branch** of the circuit with ideal cat states, on the
fault path `shorFillSet`. -/
theorem shorStateCircuit_isPauliFault_shorFill {ρ : ℕ → ℕ → Q → F2}
    {γ : ℕ → ℕ → (Q → F2) → ℂ} (E : ℕ → ℕ → Pauli Q) {Ψ : Finset (VecShorLoc S t)}
    {Pf : VecShorLoc S t → Pauli (Q ⊕ Q)}
    (hPf : (verShorStateCircuit S t ρ γ).IsPauliFault Ψ Pf) :
    (shorStateCircuit S t ρ).IsPauliFault (shorFillSet _ t E Ψ) (shorFill _ t E Pf) := by
  have hPf0 := (verShorStateCircuit_isPauliFault_iff (γ' := fun _ _ => 0)).1 hPf
  have hL : (seqGadget (fun i => verShorRound S (ρ i) fun _ => 0)
      ((t + 1) * (t + 1))).IsPauliFault Ψ.toLeft (fun l => Pf (Sum.inl l)) :=
    ⟨fun l hl => hPf0.1 (Sum.inl l) (Finset.mem_toLeft.1 hl),
      fun l hl => hPf0.2 (Sum.inl l) fun h' => hl (Finset.mem_toLeft.2 h')⟩
  have hlift := seqGadget_isPauliFault_seqLift
    (G := fun i => roundGadget (fun j => fullLayer (shorGen S j).toSymp (shorCtrl S j))
      (fun j => CatCircuit.full (shorGen S j).toSymp)
      (idealPrep (subState (AncCircuit.catCode Q))) (shorGenCount S) (ρ i))
    (fun i Φ g hg => seqGadget_isPauliFault_seqLift
      (fun j Φ' g' hg' => stepGadget_isPauliFault_catFill _ _ _ 0 _ (E i j) hg') _ Φ g hg)
    _ _ _ hL
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rcases l with l | q
    · exact hlift.1 l (Finset.inl_mem_disjSum.1 hl)
    · exact hPf0.1 (Sum.inr q) (Finset.mem_toRight.1 (Finset.inr_mem_disjSum.1 hl))
  · rcases l with l | q
    · exact hlift.2 l fun h' => hl (Finset.inl_mem_disjSum.2 h')
    · exact hPf0.2 (Sum.inr q) fun h' => hl (Finset.inr_mem_disjSum.2 (Finset.mem_toRight.2 h'))

/-- **A Pauli branch with Pauli-damaged cat states** is, up to a phase, the Pauli branch
`shorFill` of the circuit with ideal cat states. -/
theorem verShorStateCircuit_pauliBranch_eq_smul [Nonempty Q] (S : StabCode Q) (t : ℕ)
    (ρ : ℕ → ℕ → Q → F2) {E : ℕ → ℕ → Pauli Q} {c : ℕ → ℕ → ℂ}
    (hc : ∀ i j, Pauli.toMatrix (E i j) = c i j • Pauli.toMatrix (lprod (siteP (E i j))))
    (Pf : VecShorLoc S t → Pauli (Q ⊕ Q)) :
    (verShorStateCircuit S t ρ fun i j => Pauli.toMatrix (E i j) *ᵥ catVec Q).pauliBranch Pf =
      (∏ i ∈ range ((t + 1) * (t + 1)), ∏ j ∈ range (shorGenCount S), c i j) •
        (shorStateCircuit S t ρ).pauliBranch (shorFill _ t E Pf) := by
  have hseq := seqGadget_pauliBranch_seqLift
    (G := fun i => roundGadget (fun j => fullLayer (shorGen S j).toSymp (shorCtrl S j))
      (fun j => CatCircuit.full (shorGen S j).toSymp)
      (idealPrep (subState (AncCircuit.catCode Q))) (shorGenCount S) (ρ i))
    (G' := fun i => verShorRound S (ρ i) fun j => Pauli.toMatrix (E i j) *ᵥ catVec Q)
    (fun i g => seqGadget_pauliBranch_seqLift
      (fun j g' => stepGadget_vecPrep_pauliBranch _ _ _ (hc i j) g') _ g)
    ((t + 1) * (t + 1)) (fun l => Pf (Sum.inl l))
  rw [verShorStateCircuit_pauliBranch_eq]
  change (_ * (seqGadget _ _).pauliBranch fun l => Pf (Sum.inl l)) = _
  rw [hseq, Matrix.mul_smul]
  rfl

/-! ### Theorem 12.3 with given cat states -/

variable {lam κ : Type} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]

/-- **Theorem 12.3 for the circuit with ideal cat states** followed by a fault location on every
cat qubit: every Pauli branch on a fault path `Φ` satisfies the error-correction properties with
`#Φ` faults. -/
theorem shorStateCircuit_pauliBranch_isFTECH (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) (ρ : ℕ → ℕ → Q → F2)
    {Φ : Finset (ShorLoc S t)} {Pf : ShorLoc S t → Pauli (Q ⊕ Q)}
    (hPf : (shorStateCircuit S t ρ).IsPauliFault Φ Pf) :
    Gadget.IsFTECH F z t ((shorStateCircuit S t ρ).pauliBranch Pf) Φ.card := by
  obtain ⟨hspan, hgS, hk₀⟩ := shorGen_spec S
  obtain ⟨hGc, hPc⟩ := idealCat_hyps (κ := Q) t
  exact shorCircuit_hilbert_isFTECH (fun j k => fullLayer_toSymp _ _ k)
    (fun j => (hk₀ j).symm ▸ hgS j) (by simpa only [CatCircuit.full_pauli] using hspan) hd le_rfl
    (by simpa only [CatCircuit.full_pauli] using isSympDecoder_minWeightSympDecoder _ t)
    hGc hPc F z hMin ρ (A := fun _ => Unit) (K := fun l _ => Pauli.toMatrix (Pf l))
    (fun _ => hPf.isFaultFamily) fun _ => ()

/-- **Theorem 12.3 with given cat states, for Pauli branches**: with the cat state of the step
`(i, j)` within `s i j` Pauli errors of the cat state, every Pauli branch on a fault path `Ψ`
satisfies the error-correction properties with `#Ψ + ∑ s i j` faults. -/
theorem verShorStateCircuit_pauliBranch_isFTECH [Nonempty Q] (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    (ρ : ℕ → ℕ → Q → F2) {γ : ℕ → ℕ → (Q → F2) → ℂ} {s : ℕ → ℕ → ℕ}
    (hγ : ∀ i j, γ i j ∈ nearSpace (catVec Q) (s i j)) {Ψ : Finset (VecShorLoc S t)}
    {Pf : VecShorLoc S t → Pauli (Q ⊕ Q)}
    (hPf : (verShorStateCircuit S t ρ γ).IsPauliFault Ψ Pf) :
    Gadget.IsFTECH F z t ((verShorStateCircuit S t ρ γ).pauliBranch Pf)
      (Ψ.card + catBudget S t s) := by
  rw [← Gadget.mem_ftecSpace]
  refine verShorStateCircuit_pauliBranch_mem_of_span
    (G := fun i j => {φ | ∃ E : Pauli Q, E.weight ≤ s i j ∧ φ = Pauli.toMatrix E *ᵥ catVec Q})
    (fun i j => ⟨_, 1, by simp, rfl⟩) (fun γ' hγ' => ?_) hγ
  choose E hE hγE using hγ'
  obtain rfl : γ' = fun i j => Pauli.toMatrix (E i j) *ᵥ catVec Q :=
    funext fun i => funext fun j => hγE i j
  choose c hc using fun i j => exists_toMatrix_eq_smul_lprod_siteP (E i j)
  rw [verShorStateCircuit_pauliBranch_eq_smul S t ρ hc]
  exact Submodule.smul_mem _ _ (Gadget.mem_ftecSpace.2 (isFTECH_mono'
    (shorStateCircuit_pauliBranch_isFTECH F z hMin hd ρ
      (shorStateCircuit_isPauliFault_shorFill E hPf)) (card_shorFillSet_le S t hE Ψ)))

/-- **Theorem 12.3 with given cat states** (Corollary 10.2): with the cat state of the step
`(i, j)` within `s i j` Pauli errors of the cat state, every Kraus operator of Shor error
correction with arbitrary faults on the fault path `Φ` satisfies the error-correction properties
with `#Φ + ∑ s i j` faults. -/
theorem verShorStateCircuit_krausOp_isFTECH [Nonempty Q] (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    (ρ : ℕ → ℕ → Q → F2) {γ : ℕ → ℕ → (Q → F2) → ℂ} {s : ℕ → ℕ → ℕ}
    (hγ : ∀ i j, γ i j ∈ nearSpace (catVec Q) (s i j)) {Φ : Finset (VecShorLoc S t)}
    {A : VecShorLoc S t → Type*} {K : ∀ l, A l → Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ}
    (hK : (verShorStateCircuit S t ρ γ).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z t ((verShorStateCircuit S t ρ γ).krausOp K a)
      (Φ.card + catBudget S t s) :=
  Gadget.mem_ftecSpace.1 ((verShorStateCircuit S t ρ γ).krausOp_mem_of_forall_pauli
    (fun _ hPf => Gadget.mem_ftecSpace.2
      (verShorStateCircuit_pauliBranch_isFTECH F z hMin hd ρ hγ hPf)) hK a)

/-- **Theorem 12.3 with given cat states**, for the ideal decoder of a frame of least weight. -/
theorem verShorStateCircuit_krausOp_isFTEC [Nonempty Q] (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    (ρ : ℕ → ℕ → Q → F2) {γ : ℕ → ℕ → (Q → F2) → ℂ} {s : ℕ → ℕ → ℕ}
    (hγ : ∀ i j, γ i j ∈ nearSpace (catVec Q) (s i j)) {Φ : Finset (VecShorLoc S t)}
    {A : VecShorLoc S t → Type*} {K : ∀ l, A l → Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ}
    (hK : (verShorStateCircuit S t ρ γ).IsKrausFault Φ K) (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin hd).IsFTEC ((verShorStateCircuit S t ρ γ).krausOp K a)
      (Φ.card + catBudget S t s) :=
  (Gadget.isFTECH_iff_isFTEC F z hMin hd).mp
    (verShorStateCircuit_krausOp_isFTECH F z hMin hd ρ hγ hK a)

/-! ### Verified cat states -/

/-- **The data of the cat states of Shor error correction**: the readout records, and a Kraus
branch `cb i j` of the verified preparation (Section 12.1.3) of the cat state of the measurement
of the generator `j` in the round `i`. -/
structure CatRec (Q : Type) [Fintype Q] where
  /-- The readout records of the cat states. -/
  ρ : ℕ → ℕ → Q → F2
  /-- The branches of the verified cat preparations. -/
  cb : ℕ → ℕ → VerCat (catDeg Q)

/-- The cat states of a branch: the accepted outputs of the verified preparations with `t`
rounds of checks, on the register `Q`. -/
noncomputable def CatRec.cats [Nonempty Q] (r : CatRec Q) (t : ℕ) : ℕ → ℕ → (Q → F2) → ℂ :=
  fun i j => reindexVec (catEquiv Q) ((r.cb i j).state t)

/-- The faults of the verified cat preparations of a branch of Shor error correction of the
code `S`. -/
noncomputable def CatRec.faults (r : CatRec Q) (S : StabCode Q) (t : ℕ) : ℕ :=
  catBudget S t fun i j => (r.cb i j).faults t

/-- A verified cat state is within as many Pauli errors of the cat state as its branch has
faults (eq. (12.6)). -/
theorem CatRec.cats_mem_nearSpace [Nonempty Q] (r : CatRec Q) (t i j : ℕ) :
    r.cats t i j ∈ nearSpace (catVec Q) ((r.cb i j).faults t) :=
  filterSpace_catCode_le_nearSpace _
    (reindexVec_mem_filterSpace (catEquiv Q) ((r.cb i j).mem_filterSpace t))

end PauliFrame.Ancilla

namespace StabProtocol.Multi

namespace VerPrepared

open QCode PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla ShorPrepared

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι} {t : ℕ}
  {lam κ : Type} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]

/-- **A Kraus branch of Shor error correction with verified cat states** (Theorem 12.3): the
records, the branches of the verified cat preparations, and arbitrary faults at the locations of
the controlled gates, of the readouts and of the correction. -/
abbrev VerShorECBranch (S : StabCode ι) (t : ℕ) :=
  Σ r : CatRec ι, KBranch (verShorStateCircuit S t r.ρ (r.cats t))

/-- The faults of a branch of Shor error correction: its faulty locations and the faults of the
cat verifications. -/
noncomputable def VerShorECBranch.faults (b : VerShorECBranch S t) : ℕ :=
  b.2.Φ.card + b.1.faults S t

/-- **Shor error correction with verified cat states is fault-tolerant** (Theorem 12.3,
Definitions 10.17 and 10.18), for every stabilizer code of distance at least `2 t + 1`. -/
theorem VerShorECBranch.isFTEC (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) (b : VerShorECBranch S t) :
    (F.toIdealDecoder z hMin hd).IsFTEC b.2.op b.faults :=
  verShorStateCircuit_krausOp_isFTEC F z hMin hd b.1.ρ (b.1.cats_mem_nearSpace t)
    (A := fun _ => Unit) (fun _ => b.2.isFault) _

end VerPrepared

end StabProtocol.Multi

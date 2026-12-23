/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicThreshold
import FTQCLean.FT.Hamiltonian.UnivTower

/-!
# Level reduction of one logical record of the scheduled tower with injected magic states

The support side of Lemma 15.7 for the tower `QHam.jlevelW`. For one logical record, the
circuit of the record at a level with its waits, with Pauli faults, has the outcome distribution
of the circuit without the waits with the faults attributed to the locations
(`QHam.exists_bornLawI_fillW`); with `QHam.exists_bornLawI_jbad` this gives the reduction of
every level, down to the circuit. A Hamiltonian model on a level then gives an outcome of
ideal-probability zero only through fault paths whose bad set in the circuit is not good.

## Main statements

* `QHam.recDistI_wfill`, `QHam.bornLawI_wfill`: the waits of a circuit, removed, on any input.
* `QHam.exists_bornLawI_fillW`: the waits of a level, removed.
* `QHam.exists_bornLawI_jbadToW`, `QHam.exists_level0_of_recDistI_posW`: level reduction of one
  record, down the tower.
* `QHam.wrongProbFF_le_of_goodW`, `QHam.wrongProbFF_le_of_badW`: the probability of an
  impossible outcome is at most the squared norm of the fault paths with a bad set in the
  circuit that is not good.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5, Theorem 14.6, and the proof of Theorem 15.5 (p. 309).
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF

variable {Out : Type}

section Fill

/-- **Pauli faults at the waits are Pauli faults at the attributed locations, on any input**:
for every Pauli fault pattern `G` of the circuit `F` filled with waits there is a pattern `G₀` of
`F`, trivial at the locations to which no fault of `G` is attributed, with the same distribution
of the records of the locations of `F` on the input `ρ`. -/
theorem recDistI_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (hτ : IsSched F.prog τ)
    (ρ : Matrix (F.Q → F2) (F.Q → F2) ℂ) (G : (wfill F τ).L → Fault) :
    ∃ G₀ : F.L → Fault, (∀ l, (∀ x, wattr F.prog τ x = l → G x = 0) → G₀ l = 0) ∧
      ∀ r : F.L → Bool, ∑ ρ' : (wfill F τ).L → Bool,
        (if (fun l => ρ' (Sum.inl l)) = r then recDistI (wfill F τ) ρ G ρ' else 0) =
          recDistI F ρ G₀ r := by
  have hex : ∀ l : F.L, ∃ op, (l, op) ∈ F.prog := fun l => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (F.complete l)
    exact ⟨y.2, hy⟩
  choose op hop' using hex
  have hop : ∀ y ∈ F.prog, op y.1 = y.2 := fun y hy =>
    congrArg Prod.snd (List.inj_on_of_nodup_map F.nodup (hop' y.1) hy rfl)
  refine ⟨wfault G op, fun l hl => ?_, fun r => ?_⟩
  · simp only [wfault]
    rw [hl (Sum.inl l) rfl, Finset.sum_eq_zero fun c hc => ?_, add_zero]
    rw [hl (Sum.inr c) (Finset.mem_filter.mp hc).2, emb_zero]
  · suffices h : (fun r : F.L → Bool => ∑ ρ' : (wfill F τ).L → Bool,
        if (fun l => ρ' (Sum.inl l)) = r then recDistI (wfill F τ) ρ G ρ' else 0) =
          recDistI F ρ (wfault G op) from congrFun h r
    refine eq_of_fhat_eq fun a => ?_
    have hm : fhat (fun r : F.L → Bool => ∑ ρ' : (wfill F τ).L → Bool,
        if (fun l => ρ' (Sum.inl l)) = r then recDistI (wfill F τ) ρ G ρ' else 0) a =
          fhat (recDistI (wfill F τ) ρ G) (Sum.elim a fun _ => false) := fhat_marg _ a
    rw [hm]
    refine (fourier_recDistI (wfill F τ) ρ G _).trans
      (Eq.trans ?_ (fourier_recDistI F ρ _ a).symm)
    have e1 := sback_wprog (P := F.prog) (τ := τ) hτ F.nodup (Sum.elim F.basis fun _ => false)
      (Sum.elim F.had fun _ => false) (Sum.elim F.ph fun _ => false)
      (Sum.elim F.dg fun _ => false) (Sum.elim a fun _ => false) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) G op hop (some (0, 0, 0))
    have e2 := pmatO_sback_sortP F.basis F.had F.ph F.dg a (wfault G op) τ hτ
      (fun y _ => lt_wsteps τ y.1) F.nodup (some (0, 0, 0))
    exact congrArg (fun M => (trace (ρ * M)).re) ((congrArg pmatO e1).trans e2)

/-- **The waits removed from the outcome distribution, on any input**: the circuit `F` filled
with waits, with Pauli faults `G`, has the outcome distribution on the input `ρ` of `F` with
Pauli faults that vanish at the locations to which no fault of `G` is attributed. -/
theorem bornLawI_wfill [DecidableEq Out] (F : STower.Circuit Out) (τ : F.L → ℕ)
    (hτ : IsSched F.prog τ) (ρ : Matrix (F.Q → F2) (F.Q → F2) ℂ) (G : (wfill F τ).L → Fault) :
    ∃ G₀ : F.L → Fault, (∀ l, (∀ x, wattr F.prog τ x = l → G x = 0) → G₀ l = 0) ∧
      bornLawI F ρ G₀ = bornLawI (wfill F τ) ρ G := by
  obtain ⟨G₀, hG₀, hrec⟩ := recDistI_wfill F τ hτ ρ G
  refine ⟨G₀, hG₀, funext fun x => ?_⟩
  simp only [bornLawI, ← hrec]
  have h : ∀ r : F.L → Bool, (if F.readout r = x then ∑ ρ' : (wfill F τ).L → Bool,
      (if (fun l => ρ' (Sum.inl l)) = r then recDistI (wfill F τ) ρ G ρ' else 0) else 0) =
        ∑ ρ' : (wfill F τ).L → Bool, if (fun l => ρ' (Sum.inl l)) = r then
          (if F.readout (fun l => ρ' (Sum.inl l)) = x then recDistI (wfill F τ) ρ G ρ' else 0)
          else 0 := by
    intro r
    split_ifs with hr
    · refine Finset.sum_congr rfl fun ρ' _ => ?_
      split_ifs with h1 h2 <;> simp_all
    · refine (Finset.sum_eq_zero fun ρ' _ => ?_).symm
      split_ifs with h1 h2 <;> simp_all
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

end Fill

variable {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The waits of a level, removed.** The circuit of the record `κ` at a scheduled level filled
with waits, with Pauli faults `G`, has the outcome distribution of the circuit of `κ` at the
level with Pauli faults that vanish at the locations to which no fault of `G` is attributed. -/
theorem exists_bornLawI_fillW (lv : JLevel A R) {τ : lv.B.L → ℕ} (hτ : IsSched lv.B.prog τ)
    {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ) (κ : A.C.L → Bool)
    (G : (lv.fillW τ).B.L → Fault) :
    ∃ G₀ : lv.B.L → Fault, (∀ l, (∀ x, wattr lv.B.prog τ x = l → G x = 0) → G₀ l = 0) ∧
      bornLawI ((lv.toI σ).slice κ) (lv.toI σ).inp G₀ =
        bornLawI (((lv.fillW τ).toI σ).slice κ) ((lv.fillW τ).toI σ).inp G := by
  have _ := hσ
  exact bornLawI_wfill ((lv.toI σ).slice κ) τ hτ (lv.toI σ).inp G

/-- **Level reduction of one logical record, down the scheduled tower**: the circuit of the
record `κ` at the level `n` with Pauli faults confined to `Φ` has the outcome distribution of
the circuit of `κ` with Pauli faults confined to `jbadToW M n Φ`. -/
theorem exists_bornLawI_jbadToW (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (κ : A.C.L → Bool) (n : ℕ) {Φ : Finset (jlevelW M n).B.L}
    {F : (jlevelW M n).B.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : (jlevel M 0).B.L → Fault, (∀ l, l ∉ jbadToW M n Φ → G l = 0) ∧
      bornLawI (((jlevel M 0).toI σ).slice κ) ((jlevel M 0).toI σ).inp G =
        bornLawI (((jlevelW M n).toI σ).slice κ) ((jlevelW M n).toI σ).inp F := by
  induction n with
  | zero =>
    obtain ⟨G, hG, e⟩ := exists_bornLawI_fillW (jlevel0 M) (isSched_seqTime (jlevel0 M).B) hσ κ F
    refine ⟨G, fun l hl => hG l fun x hx => hF x fun hxΦ => hl ?_, e⟩
    exact mem_image.mpr ⟨x, hxΦ, hx⟩
  | succ n ih =>
    obtain ⟨G₁, hG₁, e₁⟩ :=
      exists_bornLawI_fillW (jlevelW M n).next (isSched_injTime M n) hσ κ F
    obtain ⟨G₂, hG₂, e₂⟩ := exists_bornLawI_jbad (jlevelW M n) (jgood_levelW M n).toLate hσ κ
      (Φ := Φ.image (wattr (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n))))
      (F := G₁) fun l hl => hG₁ l fun x hx => hF x fun hxΦ => hl (mem_image.mpr ⟨x, hxΦ, hx⟩)
    obtain ⟨G, hG, e⟩ := ih (Φ := jbadW (jlevelW M n) (jtimeW M n) Φ) hG₂
    exact ⟨G, hG, e.trans (e₂.trans e₁)⟩

/-- **From a record of the level `n` to the circuit.** If the circuit of the logical record
decoded from a physical record `ρ` gives `ρ` positive probability with Pauli faults confined to
`Φ`, then the circuit of this logical record, with Pauli faults confined to `jbadToW M n Φ`,
gives the logical record positive probability. -/
theorem exists_level0_of_recDistI_posW (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (n : ℕ) {Φ : Finset (jlevelW M n).B.L} {F : (jlevelW M n).B.L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) (ρ : (jlevelW M n).B.L → Bool)
    (h : 0 < recDistI (((jlevelW M n).toI σ).slice (((jlevelW M n).toI σ).dec ρ))
      ((jlevelW M n).toI σ).inp F ρ) :
    ∃ G : (jlevel M 0).B.L → Fault, (∀ l, l ∉ jbadToW M n Φ → G l = 0) ∧
      0 < bornLawI (((jlevel M 0).toI σ).slice (((jlevelW M n).toI σ).dec ρ))
        ((jlevel M 0).toI σ).inp G (((jlevelW M n).toI σ).dec ρ) := by
  set lv := (jlevelW M n).toI σ
  have hg : IGood A lv := (jgood_levelW M n).igood hσ
  obtain ⟨G, hG, e⟩ := exists_bornLawI_jbadToW M hσ (lv.dec ρ) n hF
  refine ⟨G, hG, ?_⟩
  rw [e]
  unfold bornLawI
  refine Finset.sum_pos' (fun r _ => ?_) ⟨ρ, Finset.mem_univ ρ, ?_⟩
  · exact ite_nonneg (recDistI_nonneg (lv.slice (lv.dec ρ)) hg.inp.psd F r) le_rfl
  · rwa [ite_eq_left (ILevel.roK_dec hg ρ)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The impossible outcomes come from the fault paths with a bad set in the circuit that is
not good.** Let the register of magic states be in a unit vector `ψ`, and let `good` be a
property of the sets of locations of the circuit such that Pauli faults confined to a good set
give a logical record positive probability only if its outcome has nonzero probability in
`ideal`. Then the probability of an outcome of `ideal`-probability zero is at most the squared
norm of the sum of the fault-path operators of the level `n` whose bad set in the circuit is not
good, times `‖h₀‖ ^ 2`. -/
theorem wrongProbFF_le_of_goodW (M : MagicIn A R) (n : ℕ) {ψ : (R → F2) → ℂ}
    (hψ : ∑ τ, ‖ψ τ‖ ^ 2 = 1) {r : ℕ}
    (Mh : FFHamModel ((jlevelW M n).toI (vecMulVec ψ (star ψ))) H r) (ideal : Out → ℝ)
    (good : Finset (jlevel M 0).B.L → Prop) [DecidablePred good]
    (hgood : ∀ (κ : A.C.L → Bool) (Ω₀ : Finset (jlevel M 0).B.L)
      (G : (jlevel M 0).B.L → Fault), good Ω₀ → (∀ l, l ∉ Ω₀ → G l = 0) →
      0 < bornLawI (((jlevel M 0).toI (vecMulVec ψ (star ψ))).slice κ)
        ((jlevel M 0).toI (vecMulVec ψ (star ψ))).inp G κ → ideal (A.C.readout κ) ≠ 0)
    (h₀ : H) :
    wrongProbFF ideal ((jlevelW M n).toI (vecMulVec ψ (star ψ)))
        (Mh.evolution (vec 0 (isoM (jlevelW M n).ι *ᵥ ψ) h₀)) ≤
      (‖∑ Ω with ¬ good (jbadToW M n Ω), Mh.W Ω‖ * ‖h₀‖) ^ 2 := by
  have hσ := isDensity_pure hψ
  have hg : IGood A ((jlevelW M n).toI (vecMulVec ψ (star ψ))) := (jgood_levelW M n).igood hσ
  have hzero : ∀ p : Cfg ((jlevelW M n).toI (vecMulVec ψ (star ψ))).B.L
        ((jlevelW M n).toI (vecMulVec ψ (star ψ))).B.Q,
      ideal (A.C.readout (((jlevelW M n).toI (vecMulVec ψ (star ψ))).dec
        (regRec (jlevelW M n).B.prog p.1))) = 0 →
        ∀ Ω, good (jbadToW M n Ω) → Mh.W Ω (vec 0 (isoM (jlevelW M n).ι *ᵥ ψ) h₀) p = 0 := by
    intro p hp Ω hΩ
    by_contra hne
    rw [Mh.W_apply hg Ω _ p] at hne
    obtain ⟨F, hF, hpos⟩ := (Mh.slice _).recDistI_pos_of_W _ Ω h₀ p hne
    have e2 : ((jlevelW M n).toI (vecMulVec ψ (star ψ))).inp =
        vecMulVec (isoM (jlevelW M n).ι *ᵥ ψ) (star (isoM (jlevelW M n).ι *ᵥ ψ)) :=
      embed_vecMulVec _ _
    have hpos' : 0 < recDistI (((jlevelW M n).toI (vecMulVec ψ (star ψ))).slice
        (((jlevelW M n).toI (vecMulVec ψ (star ψ))).dec (regRec (jlevelW M n).B.prog p.1)))
        ((jlevelW M n).toI (vecMulVec ψ (star ψ))).inp F (regRec (jlevelW M n).B.prog p.1) := by
      rw [e2]
      exact hpos
    obtain ⟨G, hG, hG0⟩ := exists_level0_of_recDistI_posW M hσ n hF _ hpos'
    exact hgood _ _ G hΩ hG hG0 hp
  have hev : ∀ p : Cfg ((jlevelW M n).toI (vecMulVec ψ (star ψ))).B.L
        ((jlevelW M n).toI (vecMulVec ψ (star ψ))).B.Q,
      ideal (A.C.readout (((jlevelW M n).toI (vecMulVec ψ (star ψ))).dec
        (regRec (jlevelW M n).B.prog p.1))) = 0 →
        Mh.evolution (vec 0 (isoM (jlevelW M n).ι *ᵥ ψ) h₀) p =
          (∑ Ω with ¬ good (jbadToW M n Ω), Mh.W Ω)
            (vec 0 (isoM (jlevelW M n).ι *ᵥ ψ) h₀) p := by
    intro p hp
    have hsplit : Mh.evolution = (∑ Ω with ¬ good (jbadToW M n Ω), Mh.W Ω) +
        ∑ Ω with good (jbadToW M n Ω), Mh.W Ω := by
      let : DecidablePred fun Ω : Finset ((jlevelW M n).toI (vecMulVec ψ (star ψ))).B.L =>
          good (jbadToW M n Ω) := fun Ω => ‹DecidablePred good› (jbadToW M n Ω)
      rw [← Mh.sum_W]
      exact (sum_filter_not_add_sum_filter _ _ _).symm
    rw [hsplit, _root_.add_apply, PiLp.add_apply, add_eq_left]
    have e : (∑ Ω with good (jbadToW M n Ω), Mh.W Ω) (vec 0 (isoM (jlevelW M n).ι *ᵥ ψ) h₀) =
        ∑ Ω with good (jbadToW M n Ω), Mh.W Ω (vec 0 (isoM (jlevelW M n).ι *ᵥ ψ) h₀) :=
      _root_.sum_apply _ _ _
    rw [e, QCoh.sum_apply']
    exact sum_eq_zero fun Ω hΩ => hzero p hp Ω (mem_filter.mp hΩ).2
  have hnorm : ‖(vec 0 (isoM (jlevelW M n).ι *ᵥ ψ) h₀ :
      StateSp (Cfg ((jlevelW M n).toI (vecMulVec ψ (star ψ))).B.L
        ((jlevelW M n).toI (vecMulVec ψ (star ψ))).B.Q) H)‖ ≤ ‖h₀‖ := by
    have h1 := QRead.norm_vec_zero (L := ((jlevelW M n).toI (vecMulVec ψ (star ψ))).B.L)
      (isoM (jlevelW M n).ι *ᵥ ψ) h₀
    have h2 : ∑ y, ‖(isoM (jlevelW M n).ι *ᵥ ψ) y‖ ^ 2 = 1 := by
      have h3 := (isDensity_embed (jgood_levelW M n).inj hσ).trace_eq
      rw [embed_vecMulVec, Matrix.trace_vecMulVec] at h3
      rw [← re_dotProduct_star', h3, Complex.one_re]
    rw [h2, one_mul] at h1
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1).le
  unfold wrongProbFF
  refine (sum_congr rfl fun p hp => by rw [hev p (mem_filter.mp hp).2]).trans_le ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
  rw [← PiLp.norm_sq_eq_of_L2]
  gcongr
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)

/-- **The impossible outcomes come from the fault paths with a bad set that is not good.** Let
the register of magic states be in a unit vector `ψ`, and let `q` be a property of the sets of
locations of the circuit such that Pauli faults confined to a set without `q` give a logical
record positive probability in its own circuit only when its outcome has nonzero probability in
`ideal`. If the grouped fault-path operators with a bad set in `q` sum to an operator of norm at
most `b`, the probability of an outcome of `ideal`-probability zero is at most `(b ‖h₀‖) ^ 2`. -/
theorem wrongProbFF_le_of_badW (M : MagicIn A R) (n : ℕ) {ψ : (R → F2) → ℂ}
    (hψ : ∑ τ, ‖ψ τ‖ ^ 2 = 1) {r : ℕ}
    (Mh : FFHamModel ((jlevelW M n).toI (vecMulVec ψ (star ψ))) H r) (ideal : Out → ℝ)
    (q : Finset (jlevel M 0).B.L → Prop) [DecidablePred q]
    (hgood : ∀ (κ : A.C.L → Bool) (Ω₀ : Finset (jlevel M 0).B.L)
      (G : (jlevel M 0).B.L → Fault), ¬ q Ω₀ → (∀ l, l ∉ Ω₀ → G l = 0) →
      0 < bornLawI (((jlevel M 0).toI (vecMulVec ψ (star ψ))).slice κ)
        ((jlevel M 0).toI (vecMulVec ψ (star ψ))).inp G κ → ideal (A.C.readout κ) ≠ 0)
    (h₀ : H) {b : ℝ} (hb : ‖∑ Ω₀ with q Ω₀, jpushW M n Mh.W Ω₀‖ ≤ b) :
    wrongProbFF ideal ((jlevelW M n).toI (vecMulVec ψ (star ψ)))
        (Mh.evolution (vec 0 (isoM (jlevelW M n).ι *ᵥ ψ) h₀)) ≤ (b * ‖h₀‖) ^ 2 := by
  refine (wrongProbFF_le_of_goodW M n hψ Mh ideal (fun Ω₀ => ¬ q Ω₀) hgood h₀).trans ?_
  have e : ∑ Ω with ¬ ¬ q (jbadToW M n Ω), Mh.W Ω = ∑ Ω₀ with q Ω₀, jpushW M n Mh.W Ω₀ := by
    refine Eq.trans ?_ (sum_jpushW M n Mh.W q).symm
    exact sum_congr (filter_congr fun Ω _ => not_not) fun _ _ => rfl
  rw [e]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) 2

end QHam

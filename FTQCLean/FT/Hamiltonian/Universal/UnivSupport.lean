/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Universal.UnivTower

/-!
# Level reduction of one logical record of the scheduled tower with injected magic states

The support side of Lemma 15.7 for the tower `QHam.jlevelW`. For one logical record, the
circuit of the record at a level with its waits, with Pauli faults, has the outcome distribution
of the circuit without the waits with the faults attributed to the locations
(`QHam.exists_bornLawI_fillW`); with `QHam.exists_bornLawI_jbad` this gives the reduction of
every level, down to the circuit.

## Main statements

* `QHam.recDistI_wfill`, `QHam.bornLawI_wfill`: the waits of a circuit, removed, on any input.
* `QHam.exists_bornLawI_fillW`: the waits of a level, removed.
* `QHam.exists_bornLawI_jbadToW`: level reduction of one record, down the tower.
* `QHam.norm_vec_isoM`, `QHam.norm_vec_isoM_tT`: the initial states have the norm of the bath
  state.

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
theorem exists_bornLawI_jbadToW {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (κ : A.C.L → Bool) (n : ℕ) {Φ : Finset (jlevelW M n).B.L}
    {F : (jlevelW M n).B.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : (jlev0 M).B.L → Fault, (∀ l, l ∉ jbadToW M n Φ → G l = 0) ∧
      bornLawI (((jlev0 M).toI σ).slice κ) ((jlev0 M).toI σ).inp G =
        bornLawI (((jlevelW M n).toI σ).slice κ) ((jlevelW M n).toI σ).inp F := by
  induction n with
  | zero =>
    obtain ⟨G, hG, e⟩ := exists_bornLawI_fillW (jlev0 M) (isSched_jtime0 M) hσ κ F
    refine ⟨G, fun l hl => hG l fun x hx => hF x fun hxΦ => hl ?_, e⟩
    exact mem_image.mpr ⟨x, hxΦ, hx⟩
  | succ n ih =>
    obtain ⟨G₁, hG₁, e₁⟩ :=
      exists_bornLawI_fillW (jlevelW M n).next (isSched_injTime M n) hσ κ F
    obtain ⟨G₂, hG₂, e₂⟩ := exists_bornLawI_jbad (jlevelW M n) (SMagic.jgood_levelW M n) hσ κ
      (Φ := Φ.image (wattr (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n))))
      (F := G₁) fun l hl => hG₁ l fun x hx => hF x fun hxΦ => hl (mem_image.mpr ⟨x, hxΦ, hx⟩)
    obtain ⟨G, hG, e⟩ := ih (Φ := jbadW (jlevelW M n) (jtimeW M n) Φ) hG₂
    exact ⟨G, hG, e.trans (e₂.trans e₁)⟩

section Initial

open DistillTower

/-- A normalized register state `ψ` placed on the qubits `ι`, with `|0⟩` on every other qubit, is
normalized. -/
theorem sum_norm_isoM {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    {ι : R → Q} (hι : Function.Injective ι) {ψ : (R → F2) → ℂ}
    (hψ : IsDensity (vecMulVec ψ (star ψ))) : ∑ y, ‖(isoM ι *ᵥ ψ) y‖ ^ 2 = 1 := by
  have h := (isDensity_embed hι hψ).trace_eq
  rw [embed_vecMulVec, Matrix.trace_vecMulVec] at h
  rw [← Matrix.re_dotProduct_star, h, Complex.one_re]

/-- **The initial state has the norm of the bath state**: a normalized register state `ψ` placed
on the qubits `ι`, with `|0⟩` on every other qubit, the empty record and the bath state `h₀`. -/
theorem norm_vec_isoM {L Q R : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    [Fintype R] [DecidableEq R] {ι : R → Q} (hι : Function.Injective ι) {ψ : (R → F2) → ℂ}
    (hψ : IsDensity (vecMulVec ψ (star ψ))) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (h₀ : H) :
    ‖(vec 0 (isoM ι *ᵥ ψ) h₀ : StateSp (Cfg L Q) H)‖ = ‖h₀‖ := by
  have h1 := QRead.norm_vec_zero (L := L) (isoM ι *ᵥ ψ) h₀
  rw [sum_norm_isoM hι hψ, one_mul] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

/-- **The initial state of a level of the scheduled tower has norm one**: the encoded perfect
magic states, the register `|0⟩` on every other cell and a normalized state `h₀` of the bath. -/
theorem norm_vec_isoM_tT {Out : Type} {R : Type} [Fintype R] [DecidableEq R]
    {A : FCircuit Out} {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) (n : ℕ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {h₀ : H} (hh₀ : ‖h₀‖ = 1) :
    ‖(vec 0 (isoM (jlevelW M n).ι *ᵥ tT) h₀ :
      StateSp (Cfg ((jlevelW M n).toI sigmaT).B.L ((jlevelW M n).toI sigmaT).B.Q) H)‖ = 1 :=
  (norm_vec_isoM (SMagic.jgood_levelW M n).inj isDensity_sigmaT h₀).trans hh₀

end Initial

end QHam

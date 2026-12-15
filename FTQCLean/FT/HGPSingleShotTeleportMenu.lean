/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTeleportPrep
import FTQCLean.FT.SingleShotJointPull

/-!
# Chains with prepared initial blocks fed by a menu of towers

Gottesman's Main Theorem (`arXiv:1310.2984v3`, Theorem 1, Sections 5–7) puts one local
stochastic noise model on all locations of the simulating circuit, those of the circuits
preparing the ancillas included. Here the noise is put on the locations of a family `Y` of `N`
towers, a menu, of which one run uses `Nt + Ni` towers: in branch `b` the pair of slot `c` (an
ancilla pair of a step for `c = Fin.castAdd Ni k`, an initial pair for `c = Fin.natAdd Nt j`) is
prepared by tower `pick b c` of the menu, a tower assigned to slot `c`. The run of branch `b`
reads the sample of the menu noise on its towers (`ConstantOverheadJointNoise.JointSampleOf.pull`).

When at most `Vd` towers of the menu are assigned to each slot, the towers of the menu placed on
the pairs of their slots are placed with degree at most `Vd`, and one failure event of the tower
bound covers every branch: outside it, the good event `SingleShotCSS.TeleInitGoodAll` holds in
every branch at once.

## Main statements

* `SingleShotCSS.TeleTowerBound.teleChain_menu`: the weight of the samples of the menu noise on
  which the residual errors of a chosen set of towers are supported in their bad regions and the
  good event fails in some branch is at most `ε`.

**Scope restriction (frame reading; paired initial blocks; sequential steps):** as in
`FTQCLean/FT/HGPSingleShotTeleportPrep.lean`, the statements are about error vectors and the
frame reading of the records, not states. See `docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset Matrix ConstantOverheadCircuit

namespace SingleShotCSS

open Relation SingleShot SingleShotPerc SingleShotCirc SingleShotBlocks HGPSSF CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip FTQCLean FTQCLean.Tower ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {S T B Nt Ni : ℕ}

/-- Pairs placed by slots with an injective placement of the slots, with at most `Vd` pairs on
each slot, are placed with degree at most `Vd`. -/
private theorem card_filter_slot_le {P E : Type*} [Fintype P] [DecidableEq E] {M N Vd : ℕ}
    {A : Fin M → P → E} (hA : Function.Injective fun ko : Σ _ : Fin M, P => A ko.1 ko.2)
    (slot : Fin N → Fin M) (hslot : ∀ c, #(univ.filter fun t => slot t = c) ≤ Vd) (e : E) :
    #(univ.filter fun ko : Σ _ : Fin N, P => A (slot ko.1) ko.2 = e) ≤ Vd := by
  rcases (univ.filter fun ko : Σ _ : Fin N, P => A (slot ko.1) ko.2 = e).eq_empty_or_nonempty
    with h | ⟨ko₀, hko₀⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  have hA' : ∀ {c c' : Fin M} {o o' : P}, A c o = A c' o' → c = c' ∧ o = o' := fun h' => by
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (hA (a₁ := ⟨_, _⟩) (a₂ := ⟨_, _⟩) h')
    exact ⟨h1, eq_of_heq h2⟩
  refine le_trans (card_le_card_of_injOn (fun ko => ko.1) (fun ko hko => ?_) fun ko hko ko' hko'
    hk => ?_) (hslot (slot ko₀.1))
  · rw [mem_coe, mem_filter] at hko ⊢
    exact ⟨mem_univ _, (hA' (hko.2.trans (mem_filter.1 hko₀).2.symm)).1⟩
  · rw [mem_coe, mem_filter] at hko hko'
    obtain ⟨t, o⟩ := ko
    obtain ⟨t', o'⟩ := ko'
    obtain rfl : t = t' := hk
    have ho : o = o' := (hA' (hko.2.trans hko'.2.symm)).2
    rw [ho]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The probability that some branch of a run fed by a menu of towers is not correct up to
carried defects** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 5). From the tower bound
with `N` towers of preparations `Y` fit for a tower, tower `t` assigned to the slot `slot t` of
the `Nt + Ni` pair slots, at most `Vd` towers to each slot: in branch `b` the pair of slot `c` is
prepared by tower `pick b c`, assigned to slot `c`. The weight of the samples of the menu noise
on which the residual error of every tower `t ∈ G` is supported in its bad region modulo `SpY t`
and the good event `TeleInitGoodAll` of the sample read on the towers `pick b c` fails for some
branch `b` is at most `ε`. One failure event of the tower bound covers all branches: the
injected representatives of every branch are supported in the bad regions of the menu towers
placed on the pairs of their slots. The hypothesis on the subspace `SpY t` of a tower `t ∉ G` is
that of `TeleTowerBound`; the towers of `G` carry no hypothesis, since the tower bound is applied
with the whole space as their subspace. -/
theorem TeleTowerBound.teleChain_menu {H : Matrix κ ι F2} {s K' Vd ℓ N : ℕ} {p ε : ℝ}
    (h : TeleTowerBound H S T B s K' Vd ℓ N p ε) (C : TeleChain B T Nt)
    (hNi : Ni ≤ C.off) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (Y : Fin N → OutCirc Unit (Qb κ ι ⊕ Qb κ ι)) (hY : ∀ t, (Y t).IsTowerPrep)
    (SpY : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSpY : ∀ t, ∀ v ∈ SpY t,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (i₁ i₂ : Fin Ni → Fin B) (hne : ∀ j, i₁ j ≠ i₂ j)
    (slot : Fin N → Fin (Nt + Ni)) (hslot : ∀ c, #(univ.filter fun t => slot t = c) ≤ Vd)
    {β : Type*} (pick : β → Fin (Nt + Ni) ↪ Fin N) (hpick : ∀ b c, slot (pick b c) = c)
    (w : Finset (JointLoc (steaneTowers Y fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κ' : Finset (JointLoc (steaneTowers Y fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers Y fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κ' Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ' Ψ x = 1) (G : Finset (Fin N))
    (h0 : ∀ t ∉ G, (∀ v : Symp (Y t).circ.Q F2, Symp.x v = 0 →
        pairSymp (Symp.comap (Y t).out ((Y t).circ.frag.outFrame v 0)) ∈ SpY t) ∨
      ∀ ω : JointSampleOf (steaneTowers Y fun _ => ℓ) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T),
        jointWeight w κ' ω ≠ 0 → IsSupportedMod (SpY t) (towerAnc Y (fun _ => ℓ) ω t)
          (pairRegion (towerReg Y (fun _ => ℓ) ω t))) :
    (∑ ω : JointSampleOf (steaneTowers Y fun _ => ℓ)
          (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) with
        (∀ t ∈ G, IsSupportedMod (SpY t) (towerAnc Y (fun _ => ℓ) ω t)
          (pairRegion (towerReg Y (fun _ => ℓ) ω t))) ∧
        ¬ ∀ b, TeleInitGoodAll H C hNi fin τX τZ decS decS₁ effX effZ (fun c => Y (pick b c))
          (fun _ => ℓ) (fun k => SpY (pick b (Fin.castAdd Ni k)))
          (fun j => SpY (pick b (Fin.natAdd Nt j))) i₁ i₂ (ω.pull (pick b)),
        jointWeight w κ' ω) ≤ ε := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => jointWeight_nonneg hw hκ0 ω)
    (h (C.mat false) (C.teleStep_mat false) (C.meas ∪ fin) τX τZ decS hdecS decS₁ hdecS₁ Λ effX
      effZ hsX hsZ hKX hKZ Y hY (fun t => if t ∈ G then ⊤ else SpY t) w hw κ' hκ0 hκ1
      (fun t => if ht : t ∈ G then
          Or.inl fun _ _ => by simp only [ht, ↓reduceIte, Submodule.mem_top]
        else by simp only [ht, ↓reduceIte]; exact h0 t ht)
      (fun t => Fin.append (fun k => C.pl k) (fun j => initPl (C.initRound hNi) i₁ i₂ j) (slot t))
      (fun t => Fin.append (fun k => C.pl k) (fun j => initPl (C.initRound hNi) i₁ i₂ j) (slot t))
      (card_filter_slot_le (C.append_pl_initPl_injective hNi i₁ i₂ hne) slot hslot)
      (card_filter_slot_le (C.append_pl_initPl_injective hNi i₁ i₂ hne) slot hslot))
  intro ω hω
  rw [mem_filter] at hω ⊢
  refine ⟨mem_univ _, ?_⟩
  by_contra hc
  obtain ⟨ht, hf0⟩ := not_or.1 hc
  have ht := not_exists_not.1 ht
  refine hω.2.2 fun b => ?_
  have hSp : Fin.append (fun k => SpY (pick b (Fin.castAdd Ni k)))
      (fun j => SpY (pick b (Fin.natAdd Nt j))) = fun c => SpY (pick b c) :=
    Fin.append_castAdd_natAdd (f := fun c => SpY (pick b c))
  have hanc : towerAnc (fun c => Y (pick b c)) (fun _ => ℓ) (ω.pull (pick b)) =
      fun c => towerAnc Y (fun _ => ℓ) ω (pick b c) :=
    funext fun c => towerAnc_pull Y _ (pick b) ω c
  have hreg : towerReg (fun c => Y (pick b c)) (fun _ => ℓ) (ω.pull (pick b)) =
      fun c => towerReg Y (fun _ => ℓ) ω (pick b c) :=
    funext fun c => towerReg_pull Y _ (pick b) ω c
  -- the injected region of branch `b` lies in the injected region of the menu
  have hsub : ∀ {E : Type} [DecidableEq E] (A : Fin (Nt + Ni) → Qb κ ι ⊕ Qb κ ι → E) {e : E},
      e ∈ towerInjReg A (fun c => towerReg Y (fun _ => ℓ) ω (pick b c)) →
        e ∈ towerInjReg (fun t => A (slot t)) (towerReg Y (fun _ => ℓ) ω) := by
    intro E _ A e he
    obtain ⟨⟨c, o⟩, hm, rfl⟩ := mem_image.1 he
    exact mem_image.2 ⟨⟨pick b c, o⟩, mem_sigma.2 ⟨mem_univ _, (mem_sigma.1 hm).2⟩,
      by simp only [hpick]⟩
  refine teleInitGoodAll_of_not_fail H C hNi fin τX τZ decS decS₁ effX effZ _ _ _
    (fun k => hSpY _) _ (fun j => hSpY _) i₁ i₂ _ (fun c => ?_) fun hb => ?_
  · rw [hSp, hanc, hreg]
    by_cases hG : pick b c ∈ G
    · exact hω.2.1 _ hG
    · simpa only [hG, ↓reduceIte] using ht (pick b c)
  · rw [hSp, hanc, hreg, toLeft_pull] at hb
    exact hf0 ⟨_, _, fun e he => hsub _ (towerInjX_ne_zero he),
      fun e he => hsub _ (towerInjZ_ne_zero he), hb⟩

end SingleShotCSS

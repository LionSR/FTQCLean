/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.Diagonal
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerWindow

/-!
# The same entropy bounds for three different optima

Measure the minimum peak degree on each side of the interaction
graph, and the minimum gate count at arbitrary width above the
redundancy. The converse permits redundant rows. Lowering a peak
cannot evade it since one may discard all but a basis.
-/

open StabCode Symp.Checks Finset

noncomputable section

namespace PauliReadout

/-- Site and check caps for a code with sufficient payload. -/
def Caps (n k d w : ℕ) : Prop :=
  ∃ (m : ℕ) (S : StabCode (Fin n)) (M : Fin m → Pauli (Fin n)),
    S.IsGeneratedBy M ∧ S.DistGE 3 ∧ k ≤ S.numLogical ∧
    (∀ i, #(rows M i) ≤ d) ∧ ∀ j, (M j).weight ≤ w

/-- Smallest achievable maximum number of data interactions per site. -/
def leastDegree (n k : ℕ) := sInf {d | ∃ w, Caps n k d w}

/-- Smallest achievable maximum weight of a measured check. -/
def leastWeight (n k : ℕ) := sInf {w | ∃ d, Caps n k d w}

variable {n k d w r A G T : ℕ} {x y : ℝ}

theorem Caps.degree (h : Caps n k d w) :
    (∃ w', Caps n k (leastDegree n k) w') ∧ leastDegree n k ≤ d :=
  ⟨Nat.sInf_mem (s := {j | ∃ a, Caps n k j a}) ⟨_, _, h⟩, Nat.sInf_le ⟨_, h⟩⟩

theorem Caps.weight (h : Caps n k d w) :
    (∃ d', Caps n k d' (leastWeight n k)) ∧ leastWeight n k ≤ w :=
  ⟨Nat.sInf_mem (s := {j | ∃ a, Caps n k a j}) ⟨_, _, h⟩, Nat.sInf_le ⟨_, h⟩⟩

/-- A site cap yields an actual circuit at this gate count.
Both caps can be used after discarding redundant measurements. -/
theorem Caps.direct (h : Caps n k d w) :
    Direct n k (n - k) (min (d * n) (w * (n - k))) (n + (n - k) - 1) := by
  obtain ⟨m, S, M, hM, hd, hk, hi, hj⟩ := h
  obtain ⟨f, hf, hw⟩ := hM.exists_basis_embedding
  have h₁ : ∑ j, (M j).weight ≤ d * n := by
    rw [sum_rows, mul_comm]
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_card_nsmul univ (fun i => #(rows M i)) d (fun i _ => hi i)
  have hr : S.rank ≤ n - k := by
    have := S.rank_add_numLogical
    rw [Fintype.card_fin] at this
    omega
  have h₂ : (∑ j, (M (f j)).weight) ≤ w * (n - k) := by
    refine le_trans ?_ (Nat.mul_le_mul_left w hr)
    rw [mul_comm]
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_card_nsmul univ (fun j => (M (f j)).weight) w (fun j _ => hj (f j))
  exact (Direct.diagonal hf.isGeneratedBy hd hk).mono le_rfl hr
    (le_min (hw.trans h₁) h₂) (by omega)

/-- A finite interval shared by the three optima, in units of work. -/
def WorkBand (n r : ℕ) (x y : ℝ) (g : ℕ) : Prop :=
  3 * ((n - r : ℕ) : ℝ) * x ≤ 2 * g ∧ (g : ℝ) ≤ (3 * y / 2 + 4) * n

/-- **Total gates, peak degree and peak check weight.** The two
peak optima are rescaled by the corresponding side sizes. -/
theorem work_bands (h : LayerWindow n r x y) (ha : r ≤ A) :
    WorkBand n r x y (leastGates n (n - r) A) ∧
    WorkBand n r x y (leastDegree n (n - r) * n) ∧
    WorkBand n r x y (leastWeight n (n - r) * r) := by
  obtain ⟨d, hd, hv, S, M, hM, hD, _, hi, hj, hk⟩ := h.upper
  have hr := h.rows
  have hn := LayerWindow.enough h.room
  have he : n - (n - r) = r := by omega
  have hc : Caps n (n - r) d (d * n / r) :=
    ⟨_, S, M, hM, hD, by omega, hi, fun j => (Nat.le_div_iff_mul_le hr).mpr
      ((Nat.mul_comm _ _).le.trans (hj j))⟩
  have hu : Direct n (n - r) A (d * n) (n + r - 1) := by
    have hh := hc.direct
    rw [he] at hh
    exact hh.mono le_rfl ha (min_le_left _ _) le_rfl
  obtain ⟨⟨T, hT⟩, hg⟩ := leastGates_spec hu
  obtain ⟨w, hw⟩ := hc.degree.1
  obtain ⟨d', hd'⟩ := hc.weight.1
  have hl {B G t : ℕ} (hx : Direct n (n - r) B G t) :
      3 * ((n - r : ℕ) : ℝ) * x ≤ 2 * G := by
    obtain ⟨P, hK, _, hG, _⟩ := hx
    have hh := h.lower P.generates P.distance hK
    have hv' : ∑ j, (P.M j).weight ≤ G := by
      change P.work ≤ G
      unfold Plan.gates at hG
      omega
    exact hh.trans (by gcongr)
  have hhi (g : ℕ) (hg : g ≤ d * n) : (g : ℝ) ≤ (3 * y / 2 + 4) * n := by
    refine (Nat.cast_le.mpr hg).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
  have h₁ := hw.direct
  have h₂ := hd'.direct
  rw [he] at h₁ h₂
  refine ⟨⟨hl hT, hhi _ hg⟩,
    ⟨hl (h₁.mono le_rfl le_rfl (min_le_left _ _) le_rfl),
      hhi _ (Nat.mul_le_mul_right _ hc.degree.2)⟩,
    ⟨hl (h₂.mono le_rfl le_rfl (min_le_right _ _) le_rfl), hhi _ ?_⟩⟩
  exact (Nat.le_div_iff_mul_le hr).mp hc.weight.2

end PauliReadout

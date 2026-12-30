/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Panels

/-!
# When the weights do not change the gate optimum

At a budget where a circuit reaches all three individual minima,
a weighted cap at their common level pins each positively priced
resource. This gives the same gate optimum for all weights with
the same support. With three positive weights the optimization
over lengths reduces exactly to a single fixed circuit size.
-/

open Filter Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {k n s A T b u v z d F G ρ : ℕ}

private theorem pin (hb : s ≤ b) (hp : u * b ≤ u * s + d) (hd : d < u) : b = s := by
  by_contra! hn
  have := Nat.mul_le_mul_left u (show s + 1 ≤ b by omega)
  rw [mul_add, mul_one] at this
  omega

private theorem charge (hb : 0 < u → b = s) : u * b = u * s := by
  rcases Nat.eq_zero_or_pos u with h | h
  · simp [h]
  rw [hb h]

namespace Direct

variable (h : Direct (k + s) k s F s) (hs : 0 < s)
  (hl : ∀ {n A T}, Direct n k A F T → s ≤ min T (min A (n - k)))
include h hs hl

/-- Every priced coordinate is fixed. The allowance `d` can be
any amount smaller than each nonzero price. The equivalence
applies to any gate budget, including those larger than `F`. -/
theorem weighted_cap_iff (hu : 0 < u → d < u) (hv : 0 < v → d < v) (hz : 0 < z → d < z) :
    gatesAtCost k ((u + v + z) * s + d) (fun b a t => u * b + v * a + z * t) ≤ G ↔
      ∃ n A T, Direct n k A G T ∧ (0 < u → n = k + s) ∧ (0 < v → A = s) ∧
        (0 < z → T = s) := by
  have hc : (fun b a t => u * b + v * a + z * t) (k + s - k) s s ≤ (u + v + z) * s + d :=
    (by rw [Nat.add_sub_cancel_left, add_mul, add_mul]; exact Nat.le_add_right _ _)
  constructor
  · intro hg
    let R := fun b a t => u * b + v * a + z * t
    obtain ⟨n, A, T, hd, hp⟩ := gatesAtCost_spec (R := R) h hc
    have hf := hl (hd.mono le_rfl le_rfl (h.cost_gates_le (R := R) hc) le_rfl)
    obtain ⟨ht, ha, hb⟩ := show s ≤ T ∧ s ≤ A ∧ s ≤ n - k by omega
    have := Nat.mul_le_mul_left u hb
    have := Nat.mul_le_mul_left v ha
    have := Nat.mul_le_mul_left z ht
    change u * (n - k) + v * A + z * T ≤ _ at hp
    rw [add_mul, add_mul] at hp
    refine ⟨_, _, _, hd.mono le_rfl le_rfl hg le_rfl, ?_, ?_, ?_⟩
    · intro hpos
      have := pin hb (by omega) (hu hpos)
      omega
    · exact fun hpos => pin ha (by omega) (hv hpos)
    · exact fun hpos => pin ht (by omega) (hz hpos)
  rintro ⟨n, A, T, hd, hn, ha, ht⟩
  apply hd.cost_gates_le
  have hb : 0 < u → n - k = s := fun hp => by rw [hn hp, Nat.add_sub_cancel_left]
  rw [charge hb, charge ha, charge ht, add_mul, add_mul]
  exact Nat.le_add_right _ _

/-- The gate price is invariant under every change of weights
that leaves the set of priced resources unchanged. -/
theorem weighted_support {x y w : ℕ}
    (hu : 0 < u ↔ 0 < x) (hv : 0 < v ↔ 0 < y) (hz : 0 < z ↔ 0 < w) :
    gatesAtCost k ((u + v + z) * s) (fun b a t => u * b + v * a + z * t) =
      gatesAtCost k ((x + y + w) * s) (fun b a t => x * b + y * a + w * t) := by
  apply eq_of_forall_ge_iff
  intro G
  have hi (i j m : ℕ) := h.weighted_cap_iff hs hl (G := G) (u := i) (v := j)
    (z := m) (d := 0) id id id
  simp only [Nat.add_zero] at hi
  simp only [hi, hu, hv, hz]

/-- With all prices positive, even a variable-length weighted
budget has the exact gate price at the common deadline. -/
theorem weighted_deadline (hu : d < u) (hv : d < v) (hz : d < z) :
    gatesAtCost k ((u + v + z) * s + d) (fun b a t => u * b + v * a + z * t) =
      deadlineGates (k + s) k s s := by
  have hi {G : ℕ} := h.weighted_cap_iff hs hl (G := G) (fun _ => hu) (fun _ => hv) (fun _ => hz)
  apply le_antisymm
  · exact hi.mpr ⟨_, _, _, (deadlineGates_spec h).1, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨n, A, T, hd, hn, ha, ht⟩ := hi.mp le_rfl
  rw [hn (by omega), ha (by omega), ht (by omega)] at hd
  exact (deadlineGates_spec hd).2

end Direct

namespace GateStep

variable (p : GateStep k ρ (panelPrice k ρ))
include p

/-- Every competitor meeting just one cap at or below the
panel's total gate count must use close to the same length.
A gate saved tightens the upper bound by one site. -/
theorem panel_length (hρ : 1 ≤ ρ) (ht : 172000 ≤ k.sqrt) (h : Relaxed n k A G T)
    (hg : G ≤ panelGates k ρ) (hc : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    let s := 3 * k.sqrt + 1 - ρ
    min T (min A (n - k)) = s ∧ k + s ≤ n ∧
      n + (panelGates k ρ - G) ≤
        k + s + 20 * (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt + 77 + 23 * ρ / 40 := by
  have := p.room
  have := p.total_floor rfl h hg
  have := h.panel_gap hρ (by omega) ht hc
  unfold panelGates at hg ⊢
  omega

theorem panel_weights (hρ : 1 ≤ ρ) (hu : d < u) (hv : d < v) (hz : d < z) :
    let s := 3 * k.sqrt + 1 - ρ
    gatesAtCost k ((u + v + z) * s + d) (fun b a t => u * b + v * a + z * t) =
      deadlineGates (k + s) k s s := by
  have := p.room
  apply (Direct.panel_total hρ (k := k) (by omega)).weighted_deadline (by omega) _ hu hv hz
  exact fun h => p.total_floor rfl h.relaxed le_rfl

omit p in
theorem panel_eventually (hρ : 1 ≤ ρ) :
    ∀ᶠ k in atTop, GateStep k ρ (panelPrice k ρ) := by
  let m := max 172000 (max (8192 ^ 7 * (ρ + 5) ^ 9) ((ρ + 5) * (24300 + 173 * ρ) ^ 2))
  filter_upwards [eventually_ge_atTop (m ^ 2)] with k hk
  obtain ⟨ht, hp, hl⟩ := show 172000 ≤ k.sqrt ∧ 8192 ^ 7 * (ρ + 5) ^ 9 ≤ k.sqrt ∧
      (ρ + 5) * (24300 + 173 * ρ) ^ 2 ≤ k.sqrt by
    simpa only [m, max_le_iff] using Nat.le_sqrt'.mpr hk
  exact panel_uniform hρ ht (hp.trans (Nat.le_self_pow (by decide) _))
    (hl.trans (Nat.le_mul_of_pos_left _ (by decide)))

end GateStep

/-- For every fixed positive saving, one threshold works for
all positive weights, even when they vary with the payload. -/
theorem positive_weights_eventually (hρ : 1 ≤ ρ) :
    ∀ᶠ k : ℕ in atTop, ∀ {u v z d : ℕ}, d < u → d < v → d < z →
      let s := 3 * k.sqrt + 1 - ρ
      gatesAtCost k ((u + v + z) * s + d) (fun b a t => u * b + v * a + z * t) =
        deadlineGates (k + s) k s s := by
  filter_upwards [GateStep.panel_eventually hρ] with k hk
  exact fun hu hv hz => hk.panel_weights hρ hu hv hz

end PauliReadout

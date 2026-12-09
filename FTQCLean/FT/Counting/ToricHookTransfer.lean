/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricHookRegion
import FTQCLean.FT.Counting.TransitionWalkCount

/-!
# DKLP's printed hook region from the orientational entropy of the hooks

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §7 ("Error-chain combinatorics",
toric.tex lines 1321–1403). DKLP's count uses that a hook sits on two *consecutive* links of the
chain and that only a few of the two-step continuations of a walk can be hooks (their
"orientational entropy", toric.tex lines 1327 and 1360). Here that count is made rigorous on
DKLP's model of mechanisms (`Toric.Spacetime.DKLPHooks`: single errors, a horizontal hook at the
corner of the two spatial links leaving each site, a vertical hook joining each spatial link to
the readout link at its first end) by a transfer matrix over the six *slots* of a link at a
vertex (its type, east–west, north–south or readout, and whether the vertex is its first end).

All hooks of the model sit at the first end of both of their links, so a step of a walk from
the link `j` to the link `i` at a vertex `x` is a hook step only if `x` is the first end of both
and their types differ: two of the thirty slot transitions are horizontal hooks and four are
vertical hooks, DKLP's `2` and `4` choices out of `25`.

* `Toric.Spacetime.slot`, `Toric.Spacetime.slotK`: the slot of a link at a vertex and the hook
  weight of a slot transition.
* `Toric.Spacetime.pairFactor_dklp_le`: the pair factor of two links at a vertex is at most
  `1 + slotK` of their slots.
* `Toric.Spacetime.prob_logicalFailure_le_dklpTransfer`: **the threshold theorem with the
  transfer matrix.** For DKLP's model with total rates at most `θ²` per link, a uniform decoder of
  weight `θ = b⁻¹`, and a slot certificate `G ≥ 1` with
  `∑_{s' ≠ s} 2 θ (1 + slotK s s') G (flip s') ≤ ρ G s`, `ρ < 1`, the logical failure probability
  is at most `(1 + κ / (4 θ⁴)) · 12 T L² θ Γ₀ · ρ ^ (L - 1) / (1 - ρ)`.
* `Toric.Spacetime.prob_logicalFailure_le_dklpPrinted`: **DKLP's printed region.** With DKLP's
  circuit rates, if `3 p_CNOT + 2 p_s < 3.5 × 10⁻⁴` (eq. (gate_accuracy)) and
  `p_p + p_m ≤ 2 × 10⁻³`, then the failure probability is at most
  `9 × 10⁴ T L² (199/200) ^ (L - 1)`; `prob_logicalFailure_le_dklpStorage`: storage errors only,
  `p_s < 1.75 × 10⁻⁴` (DKLP: `(p_s)_c > 1.7 × 10⁻⁴`).

**Local fix (hook count):** the printed region is derived, but not by DKLP's printed count.
Their count (toric.tex lines 1344–1376) treats a hook that meets the chain in one link as a
single error of rate `p_single`; here the per-link rate is the total rate of the mechanisms
meeting the link (`p_single + p_hook + q_hook` on spatial, `q_single + 2 q_hook` on readout
links). Their binomial placement `C(H₂, H_hook)` and the orientation count `5^(…)` are replaced
by the transfer matrix of the slots, whose certificate is checked exactly. Documented in
`docs/paper-gaps/dklp_hook_mechanisms.tex`, section "Transfer-matrix count".
-/

open Finset LabelledCycles HookPairs

namespace LabelledCycles

variable {ι V : Type*} [DecidableEq V]

/-- **One label per slot** (DKLP §5.3, degree count). If the labels have types and within a type
each end determines the label, two labels at `x` of the same type and with `x` at the same end
are equal. -/
theorem eq_of_type_of_end {k : ℕ} (ends : ι → V × V) (ty : ι → Fin k)
    (inj₁ : ∀ i j, ty i = ty j → (ends i).1 = (ends j).1 → i = j)
    (inj₂ : ∀ i j, ty i = ty j → (ends i).2 = (ends j).2 → i = j) {x : V} {i j : ι}
    (hi : Incident ends i x) (hj : Incident ends j x)
    (h : (ty i, decide ((ends i).1 = x)) = (ty j, decide ((ends j).1 = x))) : i = j := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  by_cases hx : (ends i).1 = x
  · have hjx : (ends j).1 = x := by simpa [hx] using h2.symm
    exact inj₁ i j h1 (hx.trans hjx.symm)
  · have hjx : ¬(ends j).1 = x := by simpa [hx] using h2.symm
    exact inj₂ i j h1 ((hi.resolve_left hx).trans (hj.resolve_left hjx).symm)

end LabelledCycles

namespace Toric.Spacetime

variable {L T : ℕ}

/-- The fault locations have decidable equality. -/
local instance : DecidableEq (Location L T) := instDecidableEqSum

/-- DKLP's mechanisms have decidable equality. -/
local instance instDecEqDKLPHooksT : DecidableEq (DKLPHooks L T) := instDecidableEqSum

/-- The type of a link of the spacetime lattice (DKLP §7): `0` east–west, `1` north–south
(spatial links), `2` readout (vertical links). -/
def linkType : Location L T → Fin 3
  | .inl (_, .inl _) => 0
  | .inl (_, .inr _) => 1
  | .inr _ => 2

/-- The slot of a link at a vertex (DKLP §7, orientations): its type and whether the vertex is its
first end. -/
def slot (i : Location L T) (x : Fin (T + 1) × Site L) : Fin 3 × Bool :=
  (linkType i, decide ((linkEnds i).1 = x))

/-- Links of one type are determined by their first end. -/
theorem linkEnds_fst_inj (i j : Location L T) (hty : linkType i = linkType j)
    (h : (linkEnds i).1 = (linkEnds j).1) : i = j := by
  rcases i with ⟨t, w | w⟩ | ⟨t, w⟩ <;> rcases j with ⟨t', w' | w'⟩ | ⟨t', w'⟩ <;>
    simp_all [linkType, linkEnds, Prod.ext_iff]

/-- Links of one type are determined by their second end. -/
theorem linkEnds_snd_inj (i j : Location L T) (hty : linkType i = linkType j)
    (h : (linkEnds i).2 = (linkEnds j).2) : i = j := by
  rcases i with ⟨t, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨t, w⟩ <;> rcases j with ⟨t', ⟨a', b'⟩ | ⟨a', b'⟩⟩ | ⟨t', w'⟩
  all_goals simp only [linkType, linkEnds, Prod.mk.injEq, Fin.castSucc_inj, Fin.succ_inj,
    Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hty h ⊢
  all_goals simp_all

/-- Two links at a vertex in the same slot are equal. -/
theorem slot_inj {x : Fin (T + 1) × Site L} {i j : Location L T} (hi : Incident linkEnds i x)
    (hj : Incident linkEnds j x) (h : slot i x = slot j x) : i = j :=
  eq_of_type_of_end linkEnds linkType linkEnds_fst_inj linkEnds_snd_inj hi hj h

/-- The slot of a link at its other end: the same type, the other end. -/
theorem slot_other (hL : 2 ≤ L) {x : Fin (T + 1) × Site L} {i : Location L T}
    (hi : Incident linkEnds i x) :
    slot i (other linkEnds i x) = ((slot i x).1, !(slot i x).2) := by
  have hne := linkEnds_ne (T := T) hL i
  unfold slot other
  by_cases h : (linkEnds i).1 = x
  · subst h
    simp [hne]
  · simp [h]

/-- The hook weight of a slot transition (DKLP §7): a step from a link in slot `(a, e)` to a link
in slot `(b, f)` at the same vertex is a hook step only if the vertex is the first end of both
(`e`, `f`) and their types differ; the weight is `q_hook / (4 θ⁴)` if one of them is a readout
link (a vertical hook) and `p_hook / (4 θ⁴)` otherwise (a horizontal hook). -/
noncomputable def slotK (ph qh θ : ℝ) (s s' : Fin 3 × Bool) : ℝ :=
  if s.2 = true ∧ s'.2 = true ∧ s.1 ≠ s'.1 then
    (if s.1 = 2 ∨ s'.1 = 2 then qh / (4 * θ ^ 4) else ph / (4 * θ ^ 4)) else 0

/-- The hook weights are nonnegative. -/
theorem slotK_nonneg {ph qh θ : ℝ} (hph : 0 ≤ ph) (hqh : 0 ≤ qh) (s s' : Fin 3 × Bool) :
    0 ≤ slotK ph qh θ s s' := by
  unfold slotK
  split_ifs <;> first | exact le_rfl | positivity

/-- The two links of a hook of DKLP's model share their first end (DKLP §7: the corner of the
hook). -/
theorem dklp_hook_corner (μ : DKLPHooks L T) (hμ : μ ∈ pairs dklpEff univ) :
    ∃ v, ∀ s ∈ dklpEff μ, (linkEnds s).1 = v := by
  rcases μ with s | ⟨t, w⟩ | ⟨t, e⟩
  · simp [mem_pairs_dklp] at hμ
  · exact ⟨(t.castSucc, w), by simp [dklpEff, linkEnds]⟩
  · rcases e with w | w <;> exact ⟨(t.castSucc, w), by simp [dklpEff, linkEnds, edgeSite]⟩

/-- The two links of a hook share a vertex. -/
theorem dklp_hook_share (μ : DKLPHooks L T) (hμ : μ ∈ pairs dklpEff univ) :
    ∃ v, ∀ s ∈ dklpEff μ, Incident linkEnds s v := by
  obtain ⟨v, hv⟩ := dklp_hook_corner μ hμ
  exact ⟨v, fun s hs => Or.inl (hv s hs)⟩

/-- A hook of DKLP's model is determined by its two links. -/
theorem dklpEff_inj {μ ν : DKLPHooks L T} (hμ : μ ∈ pairs dklpEff univ)
    (hν : ν ∈ pairs dklpEff univ) (h : dklpEff μ = dklpEff ν) : μ = ν := by
  have hmem := Finset.ext_iff.mp h
  rcases μ with s | ⟨t, w⟩ | ⟨t, e⟩ <;> rcases ν with s' | ⟨t', w'⟩ | ⟨t', e'⟩
  all_goals try (simp [mem_pairs_dklp] at hμ hν; done)
  · have h1 := (hmem (.inl (t, .inl w))).mp (by simp [dklpEff])
    simp [dklpEff] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rfl
  · have h1 := (hmem (.inl (t, .inl w))).mp (by simp [dklpEff])
    have h2 := (hmem (.inl (t, .inr w))).mp (by simp [dklpEff])
    simp [dklpEff] at h1 h2
    rw [← h1.2] at h2
    simp at h2
  · have h1 := (hmem (.inr (t, edgeSite e))).mp (by simp [dklpEff])
    simp [dklpEff] at h1
  · have h1 := (hmem (.inl (t, e))).mp (by simp [dklpEff])
    simp [dklpEff] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rfl

/-- Two distinct links of a hook of DKLP's model have distinct second ends. -/
theorem dklp_hook_snd_ne (hL : 2 ≤ L) {μ : DKLPHooks L T} (hμ : μ ∈ pairs dklpEff univ)
    {a b : Location L T} (ha : a ∈ dklpEff μ) (hb : b ∈ dklpEff μ) (hab : a ≠ b) :
    (linkEnds a).2 ≠ (linkEnds b).2 := by
  rcases μ with s | ⟨t, w⟩ | ⟨t, e⟩
  · simp [mem_pairs_dklp] at hμ
  · have hne := linkEnds_ne (T := T) hL (.inl (t, .inl w))
    simp only [dklpEff, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · intro h
      simp only [linkEnds, Prod.mk.injEq] at h hne
      exact hne (by rw [h.2.1])
    · intro h
      simp only [linkEnds, Prod.mk.injEq] at h hne
      exact hne (by rw [← h.2.1])
    · exact absurd rfl hab
  · have hlt := (Fin.castSucc_lt_succ (i := t)).ne
    simp only [dklpEff, mem_insert, mem_singleton] at ha hb
    rcases e with w | w <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first
      | exact absurd rfl hab
      | (intro h; simp only [linkEnds, edgeSite, Prod.mk.injEq] at h
         first | exact hlt h.1 | exact hlt h.1.symm)

/-- Two distinct links of a hook meeting at a vertex `x` both have `x` as their first end
(DKLP §7: a hook meets a walk only at its corner). -/
theorem dklp_hook_first (hL : 2 ≤ L) {μ : DKLPHooks L T} (hμ : μ ∈ pairs dklpEff univ)
    {a b : Location L T} (ha : a ∈ dklpEff μ) (hb : b ∈ dklpEff μ) (hab : a ≠ b)
    {x : Fin (T + 1) × Site L} (hax : Incident linkEnds a x) (hbx : Incident linkEnds b x) :
    (linkEnds a).1 = x ∧ (linkEnds b).1 = x := by
  obtain ⟨v, hv⟩ := dklp_hook_corner μ hμ
  by_cases hvx : v = x
  · exact ⟨(hv a ha).trans hvx, (hv b hb).trans hvx⟩
  · have h1 : (linkEnds a).2 = x := hax.resolve_left fun h => hvx ((hv a ha).symm.trans h)
    have h2 : (linkEnds b).2 = x := hbx.resolve_left fun h => hvx ((hv b hb).symm.trans h)
    exact absurd (h1.trans h2.symm) (dklp_hook_snd_ne hL hμ ha hb hab)

/-- The hook factor of DKLP's model with a uniform decoder weight `θ`:
`1 + ρ μ / 4`, `ρ μ = r μ / θ⁴` (DKLP §7, eq. (location_bound)). -/
noncomputable def dklpHookFactor (ps qs ph qh θ : ℝ) (μ : DKLPHooks L T) : ℝ :=
  1 + hookRatio dklpEff (dklpRate ps qs ph qh) (fun _ => θ) μ / 4

/-- The hook factors are at least one. -/
theorem one_le_dklpHookFactor {ps qs ph qh θ : ℝ} (hps : 0 ≤ ps) (hqs : 0 ≤ qs) (hph : 0 ≤ ph)
    (hqh : 0 ≤ qh) (μ : DKLPHooks L T) : 1 ≤ dklpHookFactor ps qs ph qh θ μ := by
  have := div_nonneg (dklpRate_nonneg (L := L) (T := T) hps hqs hph hqh μ)
    (prod_nonneg fun (t : Location L T) (_ : t ∈ dklpEff μ) => sq_nonneg θ)
  unfold dklpHookFactor hookRatio
  linarith

/-- The hook ratio of a hook at uniform weight: `r μ / θ⁴`. -/
theorem hookRatio_dklp_const {ps qs ph qh θ : ℝ} {μ : DKLPHooks L T}
    (hμ : μ ∈ pairs dklpEff univ) :
    hookRatio dklpEff (dklpRate ps qs ph qh) (fun _ => θ) μ =
      dklpRate ps qs ph qh μ / θ ^ 4 := by
  have h2 : (dklpEff μ).card = 2 := by
    simp only [pairs, mem_filter, mem_univ, true_and, subset_univ, and_true] at hμ
    exact hμ
  unfold hookRatio
  rw [prod_const, h2, ← pow_mul]

/-- **The pair factor at a vertex is bounded by the slot weight** (DKLP §7, orientational
entropy). For two distinct links `a`, `b` at a vertex `x`, the factor of the hooks with links
`{a, b}` is at most `1 + slotK (slot a x) (slot b x)`: a hook occurs only at the common first end
of two links of different types, with weight `p_hook / (4 θ⁴)` (two spatial links) or
`q_hook / (4 θ⁴)` (a spatial and a readout link). -/
theorem pairFactor_dklp_le (hL : 2 ≤ L) {ps qs ph qh θ : ℝ} (hps : 0 ≤ ps) (hqs : 0 ≤ qs)
    (hph : 0 ≤ ph) (hqh : 0 ≤ qh) {x : Fin (T + 1) × Site L} {a b : Location L T} (hab : a ≠ b)
    (hax : Incident linkEnds a x) (hbx : Incident linkEnds b x) :
    pairFactor dklpEff (dklpHookFactor ps qs ph qh θ) a b ≤
      1 + slotK ph qh θ (slot a x) (slot b x) := by
  set f := dklpHookFactor (L := L) (T := T) ps qs ph qh θ
  have hK := slotK_nonneg hph hqh (θ := θ) (slot a x) (slot b x)
  have hcard : ((pairs dklpEff univ).filter fun μ => dklpEff μ = {a, b}).card ≤ 1 :=
    card_le_one.mpr fun μ hμ ν hν => dklpEff_inj (mem_filter.mp hμ).1 (mem_filter.mp hν).1
      ((mem_filter.mp hμ).2.trans (mem_filter.mp hν).2.symm)
  have elem : ∀ μ ∈ (pairs dklpEff univ).filter (fun μ => dklpEff μ = {a, b}),
      f μ ≤ 1 + slotK ph qh θ (slot a x) (slot b x) := by
    intro μ hμ
    obtain ⟨hμp, heq⟩ := mem_filter.mp hμ
    have ha : a ∈ dklpEff μ := by rw [heq]; simp
    have hb : b ∈ dklpEff μ := by rw [heq]; simp
    obtain ⟨ha1, hb1⟩ := dklp_hook_first hL hμp ha hb hab hax hbx
    have sa : slot a x = (linkType a, true) := by simp [slot, ha1]
    have sb : slot b x = (linkType b, true) := by simp [slot, hb1]
    have hty : linkType a ≠ linkType b := fun h => hab (linkEnds_fst_inj a b h (ha1.trans hb1.symm))
    have hf : f μ = 1 + dklpRate ps qs ph qh μ / θ ^ 4 / 4 := by
      simp only [f, dklpHookFactor, hookRatio_dklp_const hμp]
    rw [hf, sa, sb]
    unfold slotK
    simp only [ne_eq, hty, not_false_eq_true, and_self, ite_true]
    rcases μ with s | ⟨t, w⟩ | ⟨t, e⟩
    · simp [mem_pairs_dklp] at hμp
    · simp only [dklpEff, mem_insert, mem_singleton] at ha hb
      have h2 : ¬(linkType a = 2 ∨ linkType b = 2) := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [linkType]
      rw [ite_eq_right h2]
      simp only [dklpRate]
      apply le_of_eq
      ring
    · simp only [dklpEff, mem_insert, mem_singleton] at ha hb
      have h2 : linkType a = 2 ∨ linkType b = 2 := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        all_goals first | exact absurd rfl hab | (rcases e with _ | _ <;> simp [linkType])
      rw [ite_eq_left h2]
      simp only [dklpRate]
      apply le_of_eq
      ring
  unfold pairFactor
  rcases ((pairs dklpEff univ).filter fun μ => dklpEff μ = {a, b}).eq_empty_or_nonempty with
    h | ⟨μ, hμ⟩
  · rw [h, prod_empty]
    linarith
  · rw [eq_singleton_iff_unique_mem.mpr ⟨hμ, fun ν hν => card_le_one.mp hcard ν hν μ hμ⟩,
      prod_singleton]
    exact elem μ hμ

/-- **A global bound on the pair factors**: every pair factor is at most `1 + κ / (4 θ⁴)` when
`p_hook, q_hook ≤ κ`. -/
theorem pairFactor_dklp_le_const {ps qs ph qh θ κ : ℝ} (hps : 0 ≤ ps) (hqs : 0 ≤ qs)
    (hph : 0 ≤ ph) (hqh : 0 ≤ qh) (hκh : ph ≤ κ) (hκq : qh ≤ κ) (a b : Location L T) :
    pairFactor dklpEff (dklpHookFactor ps qs ph qh θ) a b ≤ 1 + κ / (4 * θ ^ 4) := by
  have hκ0 : 0 ≤ κ := hph.trans hκh
  have hcard : ((pairs dklpEff univ).filter fun μ => dklpEff μ = {a, b}).card ≤ 1 :=
    card_le_one.mpr fun μ hμ ν hν => dklpEff_inj (mem_filter.mp hμ).1 (mem_filter.mp hν).1
      ((mem_filter.mp hμ).2.trans (mem_filter.mp hν).2.symm)
  unfold pairFactor
  rcases ((pairs dklpEff univ).filter fun μ => dklpEff μ = {a, b}).eq_empty_or_nonempty with
    h | ⟨μ, hμ⟩
  · rw [h, prod_empty]
    have : 0 ≤ κ / (4 * θ ^ 4) := by positivity
    linarith
  · rw [eq_singleton_iff_unique_mem.mpr ⟨hμ, fun ν hν => card_le_one.mp hcard ν hν μ hμ⟩,
      prod_singleton]
    have hμp : μ ∈ pairs dklpEff univ := (mem_filter.mp hμ).1
    rw [dklpHookFactor, hookRatio_dklp_const hμp]
    have hr : dklpRate ps qs ph qh μ ≤ κ := by
      rcases μ with s | ⟨t, w⟩ | ⟨t, e⟩
      · simp [mem_pairs_dklp] at hμp
      · exact hκh
      · exact hκq
    have : dklpRate ps qs ph qh μ / θ ^ 4 / 4 ≤ κ / (4 * θ ^ 4) := by
      rw [div_div, mul_comm (θ ^ 4) 4]
      exact div_le_div_of_nonneg_right hr (by positivity)
    linarith

end Toric.Spacetime

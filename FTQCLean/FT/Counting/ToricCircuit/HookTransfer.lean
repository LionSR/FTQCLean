/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuit.HookRegion
import FTQCLean.FT.Counting.SelfAvoidingWalks.TransitionWalkCount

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
  `p_p + p_m ≤ 2 × 10⁻³` (DKLP's proviso, toric.tex line 1398), then the failure probability
  is at most
  `9 × 10⁴ T L² (199/200) ^ (L - 1)`; `prob_logicalFailure_le_dklpStorage`: storage errors only,
  `p_s < 1.75 × 10⁻⁴` (DKLP: `(p_s)_c > 1.7 × 10⁻⁴`).

**Local fix (hook count):** the printed region is derived, but not by DKLP's printed count.
Their count (toric.tex lines 1344–1376) treats a hook that meets the chain in one link as a
single error of rate `p_single`; here the per-link rate is the total rate of the mechanisms
meeting the link (`p_single + p_hook + q_hook` on spatial, `q_single + 2 q_hook` on readout
links). Their binomial placement `C(H₂, H_hook)` and the orientation count `5^(…)` are replaced
by the transfer matrix of the slots, whose certificate is checked exactly. Documented in
`docs/paper-gaps/dklp02_hook_mechanisms.tex`, section "Transfer-matrix count".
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
    simp only [dklpEff, mem_insert, Sum.inl.injEq, Prod.mk.injEq, mem_singleton, reduceCtorEq,
      and_false, or_false] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rfl
  · have h1 := (hmem (.inl (t, .inl w))).mp (by simp [dklpEff])
    have h2 := (hmem (.inl (t, .inr w))).mp (by simp [dklpEff])
    simp only [dklpEff, mem_insert, Sum.inl.injEq, Prod.mk.injEq, mem_singleton, reduceCtorEq,
      or_false] at h1 h2
    rw [← h1.2] at h2
    simp at h2
  · have h1 := (hmem (.inr (t, edgeSite e))).mp (by simp [dklpEff])
    simp [dklpEff] at h1
  · have h1 := (hmem (.inl (t, e))).mp (by simp [dklpEff])
    simp only [dklpEff, mem_insert, Sum.inl.injEq, Prod.mk.injEq, mem_singleton, reduceCtorEq,
      or_false] at h1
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
theorem pairFactor_dklp_le (hL : 2 ≤ L) {ps qs ph qh θ : ℝ} (hph : 0 ≤ ph) (hqh : 0 ≤ qh)
    {x : Fin (T + 1) × Site L} {a b : Location L T} (hab : a ≠ b)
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
theorem pairFactor_dklp_le_const {ps qs ph qh θ κ : ℝ} (hph : 0 ≤ ph) (hκh : ph ≤ κ)
    (hκq : qh ≤ κ) (a b : Location L T) :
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

/-- **Toric memory with DKLP's hooks: the transfer-matrix count** (DKLP §7, toric.tex
lines 1321–1390). DKLP's model of mechanisms (single errors of rates `p_single`, `q_single`,
horizontal hooks `p_hook`, vertical hooks `q_hook`) with any local stochastic correlation; a
uniform minimum-weight decoder (`h = v = 1`) of weight `θ = b⁻¹`; total rates at most `θ²` on
spatial (`p_single + p_hook + q_hook`) and readout links (`q_single + 2 q_hook`); `p_hook,
q_hook ≤ κ`; and a slot certificate `1 ≤ G ≤ Γ₀` of rate `ρ < 1`:
`∑_{s' ≠ s} 2 θ (1 + slotK s s') G (s'.1, ¬s'.2) ≤ ρ G s` for each of the six slots. Then the
logical failure probability is at most
`(1 + κ / (4 θ⁴)) · 12 T L² θ Γ₀ · ρ ^ (L - 1) / (1 - ρ)`. -/
theorem prob_logicalFailure_le_dklpTransfer (hL : 2 ≤ L) (cut : Site L) {b : ℝ} (hb : 1 ≤ b)
    {ps qs ph qh κ : ℝ} (hps : 0 ≤ ps) (hqs : 0 ≤ qs) (hph : 0 ≤ ph) (hqh : 0 ≤ qh)
    {W : Finset (DKLPHooks L T) → ℝ} (noise : IsLocalStochastic W (dklpRate ps qs ph qh))
    (pat : Finset (DKLPHooks L T) → Finset (Location L T))
    (hpat : ∀ F, pat F ⊆ F.biUnion dklpEff) (htH : ps + ph + qh ≤ b⁻¹ ^ 2)
    (htV : qs + 2 * qh ≤ b⁻¹ ^ 2) (hκh : ph ≤ κ) (hκq : qh ≤ κ)
    (G : Fin 3 × Bool → ℝ) (hG1 : ∀ s, 1 ≤ G s) {Γ₀ : ℝ} (hGΓ : ∀ s, G s ≤ Γ₀) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hcert : ∀ s, ∑ s' ∈ univ.erase s, 2 * b⁻¹ * (1 + slotK ph qh b⁻¹ s s') * G (s'.1, !s'.2)
      ≤ ρ * G s) :
    ∑ F with logicalFailure cut 1 1 (pat F) = true, W F ≤
      (1 + κ / (4 * b⁻¹ ^ 4)) * (12 * T * L ^ 2 * b⁻¹ * Γ₀) * ρ ^ (L - 1) / (1 - ρ) := by
  have hb0 : 0 < b := by linarith
  set θ : ℝ := b⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  have hκ0 : 0 ≤ κ := hph.trans hκh
  have hθc : (fun t : Location L T => (b ^ edgeCost 1 1 t)⁻¹) = fun _ => θ := by
    funext t
    rcases t with _ | _ <;> simp [edgeCost, θ]
  set f := dklpHookFactor (L := L) (T := T) ps qs ph qh θ with hfdef
  set z : Location L T → Location L T → ℝ := pairFactor dklpEff f with hzdef
  set u : Location L T → ℝ := fun _ => 2 * θ with hudef
  set g : Location L T → Fin (T + 1) × Site L → ℝ := fun i y => G (slot i y) with hgdef
  have hf1 : ∀ μ, 1 ≤ f μ := one_le_dklpHookFactor hps hqs hph hqh
  have hz1 : ∀ a b, 1 ≤ z a b := fun a b => one_le_pairFactor dklpEff hf1 a b
  have hG0 : ∀ s, 0 ≤ G s := fun s => zero_le_one.trans (hG1 s)
  have htouch : ∀ s : Location L T,
      siteRate dklpEff (dklpRate ps qs ph qh) s ≤ ((b ^ edgeCost 1 1 s)⁻¹) ^ 2 := by
    intro s
    refine (siteRate_dklp_le hps hqs hph hqh s).trans ?_
    rcases s with _ | _
    · simp only [edgeCost, Sum.elim_inl, pow_one]
      exact htH
    · simp only [edgeCost, Sum.elim_inr, pow_one]
      exact htV
  have cert : ∀ j ∈ (univ : Finset (Location L T)), ∀ x, Incident linkEnds j x →
      ∑ i ∈ univ.filter (fun i => Incident linkEnds i x ∧ i ≠ j),
        u i * z j i * g i (other linkEnds i x) ≤ ρ * g j x := by
    intro j _ x hj
    set F : Fin 3 × Bool → ℝ :=
      fun s' => 2 * θ * (1 + slotK ph qh θ (slot j x) s') * G (s'.1, !s'.2) with hF
    have hF0 : ∀ s', 0 ≤ F s' := fun s' => by
      have hK := slotK_nonneg (θ := θ) hph hqh (slot j x) s'
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (hG0 _)
    set S := univ.filter (fun i : Location L T => Incident linkEnds i x ∧ i ≠ j)
    have hS : ∀ i ∈ S, u i * z j i * g i (other linkEnds i x) ≤ F (slot i x) := by
      intro i hi
      obtain ⟨hix, hij⟩ := (mem_filter.mp hi).2
      simp only [u, g, F]
      rw [slot_other hL hix]
      have hzji := pairFactor_dklp_le hL (ps := ps) (qs := qs) (θ := θ) hph hqh (Ne.symm hij)
        hj hix
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzji (by positivity))
        (hG0 _)
    calc ∑ i ∈ S, u i * z j i * g i (other linkEnds i x)
        ≤ ∑ i ∈ S, F (slot i x) := sum_le_sum hS
      _ = ∑ s' ∈ S.image (fun i => slot i x), F s' := by
          refine (sum_image fun i hi k hk h => ?_).symm
          exact slot_inj (mem_filter.mp hi).2.1 (mem_filter.mp hk).2.1 h
      _ ≤ ∑ s' ∈ univ.erase (slot j x), F s' := by
          refine sum_le_sum_of_subset_of_nonneg (fun s' hs' => ?_) fun s' _ _ => hF0 s'
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hs'
          refine mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
          exact (mem_filter.mp hi).2.2 (slot_inj (mem_filter.mp hi).2.1 hj h)
      _ ≤ ρ * g j x := hcert (slot j x)
  have bound := sum_le_of_cycle_witness_path linkEnds univ u z g (fun _ => by positivity)
    (fun a b => zero_le_one.trans (hz1 a b)) (fun i _ y => hG1 _) hρ0 hρ
    (Z := 1 + κ / (4 * θ ^ 4)) (by positivity)
    (fun a b => pairFactor_dklp_le_const hph hκh hκq a b) cert (fiberWeight pat W)
    (fun P => sum_nonneg fun F _ => noise.nonneg F)
    (fun P => logicalFailure cut 1 1 P = true)
    (fun C P => setCost 1 1 C ≤ 2 * setCost 1 1 (C ∩ P)) (L := L) (by omega)
    (fun F bad => by
      obtain ⟨C, cyc, _, _, long, heavy⟩ := exists_polygon_of_logicalFailure hL cut 1 1 bad
      exact ⟨C, subset_univ C, cyc, long.trans (setCost_one_zero_le_card C), heavy⟩)
    (fun C _ l nd hlC adj => by
      rw [sum_fiberWeight_filter pat W (fun P => setCost 1 1 C ≤ 2 * setCost 1 1 (C ∩ P))]
      have h1 := sum_heavy_le_cost_pairs dklpEff card_dklpEff_le noise (edgeCost 1 1) hb htouch
        pat hpat C
      rw [hθc] at h1
      refine h1.trans ?_
      have hprod : ∏ s ∈ C, 2 * (b ^ edgeCost 1 1 s)⁻¹ = (l.map u).prod := by
        rw [← hlC, List.prod_toFinset _ nd]
        congr 1
        refine List.map_congr_left fun s _ => ?_
        rw [show (b ^ edgeCost 1 1 s)⁻¹ = θ from congrFun hθc s]
      rw [hprod, ← hlC]
      exact mul_le_mul_of_nonneg_left (prod_pairs_le_cycPairs dklpEff hf1 linkEnds
        dklp_hook_share adj) (List.prod_nonneg fun a ha => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
          positivity))
  rw [sum_fiberWeight_filter pat W (fun P => logicalFailure cut 1 1 P = true)] at bound
  refine bound.trans ?_
  have hΓ : ∑ x, ∑ i ∈ (univ : Finset (Location L T)).filter (fun i => Incident linkEnds i x),
      u i * g i (other linkEnds i x) ≤ 12 * T * L ^ 2 * θ * Γ₀ := by
    calc _ ≤ ∑ x, ∑ i ∈ (univ : Finset (Location L T)).filter
          (fun i => Incident linkEnds i x), 2 * θ * Γ₀ :=
          sum_le_sum fun x _ => sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hGΓ _) (by positivity)
      _ = 2 * ∑ _i : Location L T, 2 * θ * Γ₀ :=
          sum_sum_incident linkEnds univ (fun i _ => linkEnds_ne hL i) _
      _ = 12 * T * L ^ 2 * θ * Γ₀ := by
          rw [sum_const, card_univ, card_location, nsmul_eq_mul]
          push_cast
          ring
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [div_le_div_iff_of_pos_right h1ρ]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ (by positivity))
    (pow_nonneg hρ0 _)

/-- The slot certificate of the printed region (DKLP §7): weights `80, 34` on the two ends of a
spatial link and `89, 33` on the two ends of a readout link. -/
def certG (s : Fin 3 × Bool) : ℝ :=
  if s.2 then (if s.1 = 2 then 89 else 80) else (if s.1 = 2 then 33 else 34)

/-- The certificate weights lie between `1` and `89` (DKLP §7). -/
theorem one_le_certG (s : Fin 3 × Bool) : 1 ≤ certG s := by
  unfold certG
  split_ifs <;> norm_num

/-- The certificate weights lie between `1` and `89` (DKLP §7). -/
theorem certG_le (s : Fin 3 × Bool) : certG s ≤ 89 := by
  unfold certG
  split_ifs <;> norm_num

/-- **The slot certificate of the printed region** (DKLP §7, toric.tex lines 1396–1401). With
decoder weight `θ = 1/16` and hook rates `p_hook ≤ 7/30000`, `q_hook ≤ 35/100000`, the weights
`certG` contract by `199/200` at every slot. -/
theorem certG_cert {ph qh : ℝ} (hph : ph ≤ 7 / 30000) (hqh : qh ≤ 35 / 100000)
    (s : Fin 3 × Bool) :
    ∑ s' ∈ univ.erase s, 2 * (16 : ℝ)⁻¹ * (1 + slotK ph qh (16 : ℝ)⁻¹ s s') *
      certG (s'.1, !s'.2) ≤ 199 / 200 * certG s := by
  rw [sum_erase_eq_sub (mem_univ s)]
  obtain ⟨a, e⟩ := s
  fin_cases a <;> cases e <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, slotK, certG] <;> norm_num <;> linarith

/-- **DKLP's printed gate-accuracy region, derived** (DKLP §7, eq. (gate_accuracy), toric.tex
line 1400). Under DKLP's model of the syndrome circuit (rates `p_single = 5 p_CNOT + 7 p_s`,
`q_single = p_p + 4 p_CNOT + 6 p_s + p_m`, `p_hook = 2 p_CNOT + p_s`,
`q_hook = 3 p_CNOT + 2 p_s`) with any local stochastic correlation, the uniform minimum-weight
decoder fails with probability at most `90000 T L² (199/200)^(L-1)` whenever
`3 p_CNOT + 2 p_s < 3.5 × 10⁻⁴` and `p_p + p_m ≤ 1/500`. The last hypothesis is DKLP's
proviso (toric.tex line 1398) that `q_single` is not dominated by preparation and measurement
errors. The count is the transfer-matrix count of the module's **Local fix (hook count)**. -/
theorem prob_logicalFailure_le_dklpPrinted (hL : 2 ≤ L) (cut : Site L) {pp pC ps pm : ℝ}
    (hpp : 0 ≤ pp) (hpC : 0 ≤ pC) (hps : 0 ≤ ps) (hpm : 0 ≤ pm)
    {W : Finset (DKLPHooks L T) → ℝ}
    (noise : IsLocalStochastic W (dklpRate (DKLPRegion.pSingle pC ps)
      (DKLPRegion.qSingle pp pC ps pm) (DKLPRegion.pHook pC ps) (DKLPRegion.qHook pC ps)))
    (pat : Finset (DKLPHooks L T) → Finset (Location L T))
    (hpat : ∀ F, pat F ⊆ F.biUnion dklpEff) (hq : DKLPRegion.qHook pC ps < 35 / 100000)
    (hprep : pp + pm ≤ 1 / 500) :
    ∑ F with logicalFailure cut 1 1 (pat F) = true, W F ≤
      90000 * T * L ^ 2 * (199 / 200) ^ (L - 1) := by
  simp only [DKLPRegion.qHook] at hq
  have hph : DKLPRegion.pHook pC ps ≤ 7 / 30000 := by
    unfold DKLPRegion.pHook; linarith
  have hqh : DKLPRegion.qHook pC ps ≤ 35 / 100000 := by
    unfold DKLPRegion.qHook; linarith
  have bnd := prob_logicalFailure_le_dklpTransfer hL cut (b := 16) (κ := 35 / 100000) (by norm_num)
    (by unfold DKLPRegion.pSingle; positivity) (by unfold DKLPRegion.qSingle; positivity)
    (by unfold DKLPRegion.pHook; positivity) (by unfold DKLPRegion.qHook; positivity) noise pat
    hpat
    (by simp only [DKLPRegion.pSingle, DKLPRegion.pHook, DKLPRegion.qHook]; norm_num; linarith)
    (by simp only [DKLPRegion.qSingle, DKLPRegion.qHook]; norm_num; linarith)
    (by linarith) hqh certG
    one_le_certG certG_le (by norm_num) (by norm_num) (certG_cert hph hqh)
  refine bnd.trans (le_of_sub_nonneg ?_)
  ring_nf
  positivity

/-- **DKLP's storage threshold, derived** (DKLP §7, toric.tex lines 1402–1405). With negligible
CNOT errors and `p_p + p_m ≤ 1/500`, storage errors `p_s < 1.75 × 10⁻⁴` give logical failure
probability at most `90000 T L² (199/200)^(L-1)`; this contains DKLP's
`(p_s)_c > 1.7 × 10⁻⁴`. The count is the transfer-matrix count of the module's
**Local fix (hook count)**. -/
theorem prob_logicalFailure_le_dklpStorage (hL : 2 ≤ L) (cut : Site L) {pp ps pm : ℝ}
    (hpp : 0 ≤ pp) (hps : 0 ≤ ps) (hpm : 0 ≤ pm) {W : Finset (DKLPHooks L T) → ℝ}
    (noise : IsLocalStochastic W (dklpRate (DKLPRegion.pSingle 0 ps)
      (DKLPRegion.qSingle pp 0 ps pm) (DKLPRegion.pHook 0 ps) (DKLPRegion.qHook 0 ps)))
    (pat : Finset (DKLPHooks L T) → Finset (Location L T))
    (hpat : ∀ F, pat F ⊆ F.biUnion dklpEff) (hs : ps < 175 / 1000000)
    (hprep : pp + pm ≤ 1 / 500) :
    ∑ F with logicalFailure cut 1 1 (pat F) = true, W F ≤
      90000 * T * L ^ 2 * (199 / 200) ^ (L - 1) :=
  prob_logicalFailure_le_dklpPrinted hL cut hpp le_rfl hps hpm noise pat hpat
    (by unfold DKLPRegion.qHook; linarith) hprep

end Toric.Spacetime

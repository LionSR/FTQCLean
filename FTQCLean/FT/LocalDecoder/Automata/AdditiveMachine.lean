/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Automata.UniformMachine

/-!
# Additive machines cannot protect a memory

A machine is *additive* if its states are vectors over `F₂`, the initial states are zero, and the
rule and the corrections are additive in the outcomes and the states, as for a linear cellular
automaton. The rule may depend on the site and the round, and the memory, the computation and the
latency are not bounded.

`additive_fails`: for independent faults of rate `p ≤ 1/2` every additive machine fails with
probability at least `p`, for every size `L`, every number of rounds and every latency.

The reason: the faults that an additive machine corrects are closed under sums. If it corrected
every single fault, it would correct the product of the errors along a line around the torus,
which has no syndrome and is a logical operator. So it fails for some single fault `f`, and then
for one of `Φ` and `Φ Δ {f}`, for every set `Φ`.

So a rule of a good local decoder is not additive. This is a statement about a restricted class of
rules; it is not a lower bound on the memory of general machines.
-/

open Finset Peeling UnionFind Pipeline

/-- **A single fault that decides.** If one of `Φ` and `Φ Δ {f}` is bad for every `Φ`, then the
independent faults of rate `p ≤ 1/2` are bad with probability at least `p`. -/
theorem le_sum_faultWeight_of_flip {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (f : Loc) (Bad : Finset Loc → Prop) [DecidablePred Bad]
    (h : ∀ Φ, Bad Φ ∨ Bad (symmDiff Φ {f})) :
    p ≤ ∑ Φ with Bad Φ, faultWeight (fun _ => p) Φ := by
  set w := faultWeight (Loc := Loc) fun _ => p with hw
  have hinv : ∀ Φ : Finset Loc, symmDiff (symmDiff Φ {f}) {f} = Φ := fun Φ => by
    rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
  have hre : ∀ g : Finset Loc → ℝ, ∑ Φ, g (symmDiff Φ {f}) = ∑ Φ, g Φ := fun g =>
    Fintype.sum_equiv (Function.Involutive.toPerm (fun Φ => symmDiff Φ ({f} : Finset Loc)) hinv) _ _
      fun _ => rfl
  -- the two weights of a pair
  have hpair : ∀ Φ, p * (w Φ + w (symmDiff Φ {f})) ≤ w Φ := by
    intro Φ
    obtain ⟨r, hr, h1⟩ : ∃ r : ℝ, 0 ≤ r ∧ ((w Φ = p * r ∧ w (symmDiff Φ {f}) = (1 - p) * r) ∨
        (w Φ = (1 - p) * r ∧ w (symmDiff Φ {f}) = p * r)) := by
      have key : ∀ Ψ : Finset Loc, f ∉ Ψ → ∃ r : ℝ, 0 ≤ r ∧ w Ψ = (1 - p) * r ∧
          w (insert f Ψ) = p * r := by
        intro Ψ hf
        refine ⟨(∏ _l ∈ Ψ, p) * ∏ _l ∈ (insert f Ψ)ᶜ, (1 - p), ?_, ?_, ?_⟩
        · exact mul_nonneg (prod_nonneg fun _ _ => hp0) (prod_nonneg fun _ _ => by linarith)
        · have h2 : Ψᶜ = insert f (insert f Ψ)ᶜ := by
            ext l
            simp only [mem_compl, mem_insert, not_or]
            by_cases hl : l = f
            · subst hl; simp [hf]
            · simp [hl]
          rw [hw]; unfold faultWeight
          rw [h2, prod_insert (by simp)]
          ring
        · rw [hw]; unfold faultWeight
          rw [prod_insert hf]
          ring
      by_cases hf : f ∈ Φ
      · obtain ⟨r, hr, h2, h3⟩ := key (Φ.erase f) (notMem_erase _ _)
        rw [insert_erase hf] at h3
        have h4 : symmDiff Φ {f} = Φ.erase f := by
          ext l
          simp only [mem_symmDiff, mem_singleton, mem_erase]
          by_cases hl : l = f
          · subst hl; simp [hf]
          · simp [hl]
        exact ⟨r, hr, Or.inl ⟨h3, h4 ▸ h2⟩⟩
      · obtain ⟨r, hr, h2, h3⟩ := key Φ hf
        have h4 : symmDiff Φ {f} = insert f Φ := by
          ext l
          simp only [mem_symmDiff, mem_singleton, mem_insert]
          by_cases hl : l = f
          · subst hl; simp [hf]
          · simp [hl]
        exact ⟨r, hr, Or.inr ⟨h2, h4 ▸ h3⟩⟩
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> nlinarith [mul_nonneg hp0 hr]
  have hnn : ∀ Φ, 0 ≤ w Φ := fun Φ =>
    faultWeight_nonneg (fun _ => hp0) (fun _ => by linarith) Φ
  set g : Finset Loc → ℝ := fun Φ => if Bad Φ then w Φ else 0 with hg
  have hg0 : ∀ Φ, 0 ≤ g Φ := fun Φ => by rw [hg]; dsimp only; split_ifs; exacts [hnn Φ, le_rfl]
  have hpt : ∀ Φ, p * (w Φ + w (symmDiff Φ {f})) ≤ g Φ + g (symmDiff Φ {f}) := by
    intro Φ
    rcases h Φ with h1 | h1
    · have h2 : g Φ = w Φ := ite_eq_left h1
      have := hpair Φ
      have := hg0 (symmDiff Φ {f})
      linarith
    · have h2 : g (symmDiff Φ {f}) = w (symmDiff Φ {f}) := ite_eq_left h1
      have h3 := hpair (symmDiff Φ {f})
      rw [hinv] at h3
      have := hg0 Φ
      linarith
  have hsum := sum_le_sum fun Φ (_ : Φ ∈ univ) => hpt Φ
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, hre, hre] at hsum
  have h1 : ∑ Φ, w Φ = 1 := sum_faultWeight _
  rw [h1] at hsum
  rw [sum_filter]
  change p ≤ ∑ Φ, g Φ
  linarith

namespace LocalDecoder.Memory

open Torus

variable {D L T : ℕ} [NeZero L] {B : Type} [AddCommGroup B]

/-- The rule and the corrections are additive, and the initial states are zero. -/
structure Additive (M : StreamMachine (Site D L) F2 B SiteAdj)
    (read : ℕ → Site D L → B → Fin D → F2) : Prop where
  init : ∀ x, M.init x = 0
  next : ∀ t x a a' β β', M.next t x (a + a') (β + β') = M.next t x a β + M.next t x a' β'
  read : ∀ t x s s', read t x (s + s') = read t x s + read t x s'

omit [NeZero L] in
theorem Additive.run {M : StreamMachine (Site D L) F2 B SiteAdj}
    {read : ℕ → Site D L → B → Fin D → F2} (h : Additive M read) (m m' : ℕ → Site D L → F2)
    (t : ℕ) : M.run (m + m') t = M.run m t + M.run m' t := by
  induction t with
  | zero =>
    funext x
    change M.init x = M.init x + M.init x
    rw [h.init, add_zero]
  | succ t ih =>
    funext x
    change M.next t x (m t x + m' t x) (M.run (m + m') t) = _
    rw [ih, h.next]
    rfl

omit [NeZero L] in
theorem accum_add (z z' : Fault D L T → F2) (t : ℕ) :
    accum (z + z') t = accum z t + accum z' t := by
  unfold accum
  rw [← sum_add_distrib]
  rfl

theorem outcome_add (z z' : Fault D L T → F2) :
    outcome (z + z') = outcome z + outcome z' := by
  funext t x
  simp only [Pi.add_apply]
  unfold outcome
  rw [accum_add, map_add, Pi.add_apply]
  split_ifs
  · simp only [Pi.add_apply]; ring
  · ring
  · ring

/-- **The faults that an additive machine corrects are closed under sums.** -/
theorem Additive.not_fails_add {M : StreamMachine (Site D L) F2 B SiteAdj}
    {read : ℕ → Site D L → B → Fin D → F2} (h : Additive M read) {ℓ : ℕ}
    {z z' : Fault D L T → F2} (hz : ¬ MachineFails M read T ℓ z)
    (hz' : ¬ MachineFails M read T ℓ z') : ¬ MachineFails M read T ℓ (z + z') := by
  unfold MachineFails at hz hz' ⊢
  rw [not_not] at hz hz' ⊢
  have e : (fun e : Site D L × Fin D => accum (z + z') T e + ∑ t ∈ range (T + 1 + ℓ),
      read t e.1 (M.run (outcome (z + z')) (t + 1) e.1) e.2) =
      (fun e => accum z T e + ∑ t ∈ range (T + 1 + ℓ),
        read t e.1 (M.run (outcome z) (t + 1) e.1) e.2) +
      fun e => accum z' T e + ∑ t ∈ range (T + 1 + ℓ),
        read t e.1 (M.run (outcome z') (t + 1) e.1) e.2 := by
    funext e
    simp only [accum_add, outcome_add, h.run, Pi.add_apply, h.read, sum_add_distrib]
    ring
  rw [e]
  exact ⟨by rw [map_add, hz.1, hz'.1, add_zero], Submodule.add_mem _ hz.2 hz'.2⟩

/-- An additive machine fails for the errors along a line around the torus. -/
theorem Additive.fails_line {M : StreamMachine (Site D L) F2 B SiteAdj}
    {read : ℕ → Site D L → B → Fin D → F2} (h : Additive M read) (i : Fin D) (T ℓ : ℕ) :
    MachineFails M read T ℓ (F2.indicator (halfChain D L T L i)) := by
  -- the line has no syndrome
  have hcl : relBd ends noOpen (chain D L L i) = 0 := by
    funext x
    rw [relBd_torus]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      have h3 : (∀ k, k ≠ j → (x - Pi.single j (1 : ZMod L) : Site D L) k = 0) ↔
          ∀ k, k ≠ j → x k = 0 := forall₂_congr fun k hk => by simp [hk]
      simp only [chain, h3, ZMod.val_lt, and_true, F2.add_self]
    · simp [chain, hj]
  have hout : outcome (F2.indicator (halfChain D L T L i)) = 0 := by
    funext t x
    rw [outcome_halfChain le_rfl, hcl]
    simp
  have hrun : ∀ t, M.run (0 : ℕ → Site D L → F2) t = 0 := fun t => by
    have h1 := h.run 0 0 t
    rw [add_zero] at h1
    exact left_eq_add.1 h1
  have hread : ∀ t x, read t x (0 : B) = 0 := fun t x => by
    have h1 := h.read t x 0 0
    rw [add_zero] at h1
    exact left_eq_add.1 h1
  have htotal : (fun e : Site D L × Fin D => accum (F2.indicator (halfChain D L T L i)) T e +
      ∑ t ∈ range (T + 1 + ℓ), read t e.1 (M.run (outcome (F2.indicator (halfChain D L T L i)))
        (t + 1) e.1) e.2) = chain D L L i := by
    funext e
    rw [hout, accum_halfChain le_rfl]
    simp [hrun, hread]
  unfold MachineFails
  rw [htotal]
  refine fun hall : _ ∧ _ => ?_
  have hw := hall.2
  have h1 : flux i 0 (chain D L L i) = 1 := by
    unfold flux
    rw [sum_eq_single_of_mem (0 : Site D L) (by simp) fun x hx hne => ?_]
    · exact ite_eq_left ⟨rfl, fun _ _ => rfl, ZMod.val_lt _⟩
    · refine ite_eq_right fun h8 => hne ?_
      funext k
      by_cases hk : k = i
      · subst hk; exact (mem_filter.1 hx).2
      · exact h8.2.1 k hk
  exact absurd (h1.symm.trans (hw i)) (by decide)

/-- An additive machine fails for some single fault. -/
theorem Additive.exists_fails_single {M : StreamMachine (Site D L) F2 B SiteAdj}
    {read : ℕ → Site D L → B → Fin D → F2} (h : Additive M read) (hD : 0 < D) (T ℓ : ℕ) :
    ∃ f : Fault D L T, MachineFails M read T ℓ (F2.indicator {f}) := by
  classical
  by_contra hno
  push Not at hno
  have key : ∀ Φ : Finset (Fault D L T), ¬ MachineFails M read T ℓ (F2.indicator Φ) := by
    intro Φ
    induction Φ using Finset.induction_on with
    | empty =>
      obtain ⟨f⟩ : Nonempty (Fault D L T) := ⟨.inl ((0, ⟨0, hD⟩), 0)⟩
      have h1 := h.not_fails_add (hno f) (hno f)
      have h2 : F2.indicator {f} + F2.indicator {f} = F2.indicator (∅ : Finset (Fault D L T)) := by
        rw [← F2.indicator_symmDiff, symmDiff_self]; rfl
      rwa [h2] at h1
    | insert f Φ hf ih =>
      have h2 : F2.indicator (insert f Φ) = F2.indicator {f} + F2.indicator Φ := by
        rw [← F2.indicator_symmDiff]
        congr 1
        rw [insert_eq, (disjoint_singleton_left.2 hf).symmDiff_eq_sup]
      rw [h2]
      exact h.not_fails_add (hno f) ih
  exact key _ (h.fails_line ⟨0, hD⟩ T ℓ)

open Classical in
/-- **Additive machines fail with probability at least `p`**, for independent faults of rate
`p ≤ 1/2`, whatever the size, the number of rounds, the latency and the memory. -/
theorem additive_fails {M : StreamMachine (Site D L) F2 B SiteAdj}
    {read : ℕ → Site D L → B → Fin D → F2} (h : Additive M read) (hD : 0 < D) (T ℓ : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) :
    p ≤ ∑ Φ with MachineFails M read T ℓ (F2.indicator Φ), faultWeight (fun _ => p) Φ := by
  obtain ⟨f, hf⟩ := h.exists_fails_single hD T ℓ
  refine le_sum_faultWeight_of_flip hp0 hp f _ fun Φ => ?_
  by_contra hno
  push Not at hno
  have h1 := h.not_fails_add hno.1 hno.2
  rw [← F2.indicator_symmDiff, ← symmDiff_assoc, symmDiff_self, bot_symmDiff] at h1
  exact h1 hf

end LocalDecoder.Memory

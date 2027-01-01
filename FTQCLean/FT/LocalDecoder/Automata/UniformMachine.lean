/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Hierarchical.SiteMemory

/-!
# Machines that look the same at every site

A machine on the torus `(ℤ/L)^D` is *uniform* if its initial state, its rule and its corrections are
invariant under translations. The rule may depend on the round, and the memory, the computation and
the latency are not bounded.

`uniform_fails`: for even `L` every uniform machine fails for a certain error of weight `L / 2`: a
straight chain of half the length of the torus, without wrong outcomes. The syndrome of the chain is
invariant under a translation, so the total correction is invariant as well, and no invariant
correction has this syndrome.

So a uniform machine cannot have the property of the decoders of `SiteMemory.lean`, that the final
state has no syndrome for every pattern of faults. The error has weight `L / 2`, so this is no
obstruction to a failure probability `exp(-Ω(L))`. In the hierarchical decoders the invariance is
broken by the positions of the blocks.
-/

open Finset Peeling UnionFind Pipeline

namespace LocalDecoder.Memory

open Torus

variable {D L : ℕ} [NeZero L] {B : Type}

/-- The machine and its corrections are invariant under translations. -/
structure Uniform (M : StreamMachine (Site D L) F2 B SiteAdj)
    (read : ℕ → Site D L → B → Fin D → F2) : Prop where
  init : ∀ x v, M.init (x + v) = M.init x
  next : ∀ t x v a β, M.next t (x + v) a β = M.next t x a fun y => β (y + v)
  read : ∀ t x v s, read t (x + v) s = read t x s

omit [NeZero L] in
theorem Uniform.run {M : StreamMachine (Site D L) F2 B SiteAdj}
    {read : ℕ → Site D L → B → Fin D → F2} (h : Uniform M read) {m : ℕ → Site D L → F2}
    {v : Site D L} (hm : ∀ t x, m t (x + v) = m t x) (t : ℕ) (x : Site D L) :
    M.run m t (x + v) = M.run m t x := by
  induction t generalizing x with
  | zero => exact h.init x v
  | succ t ih =>
    change M.next t (x + v) (m t (x + v)) _ = M.next t x (m t x) _
    rw [h.next, hm]
    congr 1
    exact funext ih

/-- The syndrome in a plane is the difference of the fluxes on its two sides. -/
theorem sum_plane (w : Site D L × Fin D → F2) (i : Fin D) (c : ZMod L) :
    ∑ x : Site D L with x i = c, relBd ends noOpen w x = flux i c w + flux i (c - 1) w := by
  simp only [relBd_torus]
  rw [sum_comm, sum_eq_single_of_mem i (mem_univ _) fun j _ hj => ?_, sum_add_distrib]
  · congr 1
    unfold flux
    refine sum_bij (fun x _ => x - Pi.single i 1) (fun x hx => ?_) (fun x _ y _ h => ?_)
      (fun y hy => ⟨y + Pi.single i 1, ?_, ?_⟩) fun x _ => rfl
    · simp [(mem_filter.1 hx).2]
    · exact sub_left_injective h
    · simp [(mem_filter.1 hy).2]
    · simp
  · have h1 : ∑ x : Site D L with x i = c, w (x - Pi.single j 1, j) =
        ∑ x : Site D L with x i = c, w (x, j) := by
      refine sum_bij (fun x _ => x - Pi.single j 1) (fun x hx => ?_) (fun x _ y _ h => ?_)
        (fun y hy => ⟨y + Pi.single j 1, ?_, ?_⟩) fun x _ => rfl
      · simp [(mem_filter.1 hx).2, Ne.symm hj]
      · exact sub_left_injective h
      · simp [(mem_filter.1 hy).2, Ne.symm hj]
      · simp
    rw [sum_add_distrib, h1, F2.add_self]

/-- The syndrome in the first `n` planes. -/
theorem sum_planes (w : Site D L × Fin D → F2) (i : Fin D) (n : ℕ) :
    ∑ c ∈ range n, ∑ x : Site D L with x i = (c : ZMod L), relBd ends noOpen w x =
      flux i ((n : ZMod L) - 1) w + flux i (-1) w := by
  induction n with
  | zero => rw [sum_range_zero, Nat.cast_zero, zero_sub, F2.add_self]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_plane]
    push_cast
    rw [add_sub_cancel_right]
    have h := F2.add_self (flux i ((n : ZMod L) - 1) w)
    linear_combination h

/-- The chain of `m` edges from the origin in the direction `i`, in the first round. -/
def halfChain (D L T m : ℕ) [NeZero L] (i : Fin D) : Finset (Fault D L T) :=
  (range m).image fun j : ℕ => .inl ((Pi.single i ((j : ℕ) : ZMod L), i), 0)

theorem card_halfChain_le (T m : ℕ) (i : Fin D) : #(halfChain D L T m i) ≤ m :=
  card_image_le.trans (card_range m).le

/-- The edges of the chain. -/
def chain (D L m : ℕ) [NeZero L] (i : Fin D) : Site D L × Fin D → F2 := fun f =>
  if f.2 = i ∧ (∀ k, k ≠ i → f.1 k = 0) ∧ (f.1 i).val < m then 1 else 0

theorem chi_halfChain {m : ℕ} (hm : m ≤ L) (T : ℕ) (i : Fin D) (f : Site D L × Fin D)
    (s : Fin (T + 1)) :
    F2.indicator (halfChain D L T m i) (.inl (f, s)) = if s = 0 then chain D L m i f else 0 := by
  have h : (.inl (f, s) : Fault D L T) ∈ halfChain D L T m i ↔
      s = 0 ∧ f.2 = i ∧ (∀ k, k ≠ i → f.1 k = 0) ∧ (f.1 i).val < m := by
    unfold halfChain
    rw [mem_image]
    constructor
    · rintro ⟨n, hn, h⟩
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
      subst h1
      refine ⟨rfl, rfl, fun k hk => by simp [hk], ?_⟩
      have h2 := mem_range.1 hn
      simpa [ZMod.val_natCast_of_lt (h2.trans_le hm)] using h2
    · rintro ⟨rfl, h1, h2, h3⟩
      refine ⟨(f.1 i).val, mem_range.2 h3, ?_⟩
      obtain ⟨x, j⟩ := f
      dsimp only at h1 h2 h3 ⊢
      subst h1
      rw [ZMod.natCast_zmod_val]
      congr 3
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk, h2 k hk]
  unfold F2.indicator chain
  by_cases hs : s = 0
  · subst hs; simp [h]
  · simp [h, hs]

theorem accum_halfChain {m : ℕ} (hm : m ≤ L) (T : ℕ) (i : Fin D) (t : ℕ) :
    accum (F2.indicator (halfChain D L T m i)) t = chain D L m i := by
  funext f
  unfold accum
  rw [Finset.sum_apply, sum_eq_single_of_mem 0 (by simp) fun s _ hs => ?_]
  · exact (chi_halfChain hm T i f 0).trans (ite_eq_left rfl)
  · exact (chi_halfChain hm T i f s).trans (ite_eq_right hs)

theorem outcome_halfChain {m : ℕ} (hm : m ≤ L) (T : ℕ) (i : Fin D) (t : ℕ) (x : Site D L) :
    outcome (F2.indicator (halfChain D L T m i)) t x =
      if t ≤ T then relBd ends noOpen (chain D L m i) x else 0 := by
  have h : ∀ e : Site D L × Fin T, F2.indicator (halfChain D L T m i) (.inr e) = 0 := by
    intro e
    simp [F2.indicator, halfChain]
  simp only [outcome, accum_halfChain hm, h, dite_eq_ite, ite_self, add_zero]

/-- The chain and its translate by half the length of the torus are a closed line. -/
theorem relBd_chain_add {m : ℕ} (hL : L = 2 * m) (i : Fin D) (x : Site D L) :
    relBd ends noOpen (chain D L m i) (x + Pi.single i (m : ZMod L)) =
      relBd ends noOpen (chain D L m i) x := by
  have hm : 0 < m := by have := NeZero.pos L; omega
  -- the closed line
  let line : Site D L × Fin D → F2 := fun f =>
    if f.2 = i ∧ ∀ k, k ≠ i → f.1 k = 0 then 1 else 0
  have h1 : ∀ y j, chain D L m i (y + Pi.single i (m : ZMod L), j) =
      chain D L m i (y, j) + line (y, j) := by
    intro y j
    have h2 : (y i + (m : ZMod L)).val < m ↔ ¬ (y i).val < m := by
      have h3 := ZMod.val_lt (y i)
      rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : m < L)]
      by_cases h4 : (y i).val < m
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have h5 : (∀ k, k ≠ i → (y + Pi.single i (m : ZMod L) : Site D L) k = 0) ↔
        ∀ k, k ≠ i → y k = 0 :=
      forall₂_congr fun k hk => by simp [hk]
    have h6 : (y + Pi.single i (m : ZMod L) : Site D L) i = y i + m := by simp
    simp only [chain, line, h5, h6, h2]
    by_cases h7 : j = i <;> by_cases h8 : ∀ k, k ≠ i → y k = 0 <;>
      by_cases h9 : (y i).val < m <;> simp [h7, h8, h9, F2.add_self]
  have h2 : ∀ j, line (x, j) + line (x - Pi.single j 1, j) = 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      have h3 : (∀ k, k ≠ j → (x - Pi.single j (1 : ZMod L) : Site D L) k = 0) ↔
          ∀ k, k ≠ j → x k = 0 :=
        forall₂_congr fun k hk => by simp [hk]
      simp only [line, h3, F2.add_self]
    · simp [line, hj]
  rw [relBd_torus, relBd_torus]
  refine sum_congr rfl fun j _ => ?_
  rw [add_sub_right_comm, h1, h1]
  linear_combination h2 j

/-- **A uniform machine fails for a chain of half the length of the torus**: for `L = 2 m`, every
machine which is invariant under translations, with any memory, any rule and any latency, fails for
the at most `m` errors of `halfChain` in the first round, with correct outcomes. -/
theorem uniform_fails {M : StreamMachine (Site D L) F2 B SiteAdj}
    {read : ℕ → Site D L → B → Fin D → F2} (h : Uniform M read) {m : ℕ} (hL : L = 2 * m)
    (i : Fin D) (T ℓ : ℕ) : MachineFails M read T ℓ (F2.indicator (halfChain D L T m i)) := by
  have hm : 0 < m := by have := NeZero.pos L; omega
  have hmL : m ≤ L := by omega
  let v : Site D L := Pi.single i (m : ZMod L)
  -- the outcomes and the corrections are invariant
  have h1 : ∀ t x, outcome (F2.indicator (halfChain D L T m i)) t (x + v) =
      outcome (F2.indicator (halfChain D L T m i)) t x := by
    intro t x
    rw [outcome_halfChain hmL, outcome_halfChain hmL, relBd_chain_add hL]
  let c : Site D L × Fin D → F2 := fun e => ∑ t ∈ range (T + 1 + ℓ),
    read t e.1 (M.run (outcome (F2.indicator (halfChain D L T m i))) (t + 1) e.1) e.2
  have hc : ∀ x j, c (x + v, j) = c (x, j) := fun x j =>
    sum_congr rfl fun t _ => by rw [h.run h1, h.read]
  rintro ⟨h2, -⟩
  have h3 : accum (F2.indicator (halfChain D L T m i)) T + c = chain D L m i + c := by
    rw [accum_halfChain hmL]
  change relBd ends noOpen (accum (F2.indicator (halfChain D L T m i)) T + c) = 0 at h2
  rw [h3] at h2
  -- the fluxes through the planes `m - 1` and `-1`
  have h4 := sum_planes (chain D L m i + c) i m
  simp only [h2, Pi.zero_apply, sum_const_zero] at h4
  have h5 : flux i ((m : ZMod L) - 1) c = flux i (-1) c := by
    unfold flux
    refine (sum_bij (fun x _ => x + v) (fun x hx => ?_) (fun x _ y _ h => add_right_cancel h)
      (fun y hy => ⟨y - v, ?_, sub_add_cancel y v⟩) fun x _ => (hc x i).symm).symm
    · have h6 := (mem_filter.1 hx).2
      simp only [mem_filter, mem_univ, true_and, Pi.add_apply, h6, v, Pi.single_eq_same]
      ring
    · have h6 := (mem_filter.1 hy).2
      simp only [mem_filter, mem_univ, true_and, Pi.sub_apply, h6, v, Pi.single_eq_same]
      ring
  have hval1 : ((m : ZMod L) - 1).val = m - 1 := by
    rw [← Nat.cast_pred hm, ZMod.val_natCast_of_lt (by omega)]
  have hval2 : (-1 : ZMod L).val = L - 1 := by
    have h6 : (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
      rw [Nat.cast_pred (NeZero.pos L), ZMod.natCast_self, zero_sub]
    rw [h6, ZMod.val_natCast_of_lt (by have := NeZero.pos L; omega)]
  have h7 : flux i ((m : ZMod L) - 1) (chain D L m i) = 1 := by
    unfold flux
    rw [sum_eq_single_of_mem (Pi.single i ((m : ZMod L) - 1)) (by simp) fun x hx hne => ?_]
    · refine ite_eq_left ⟨rfl, fun k hk => by simp [hk], ?_⟩
      simp only [Pi.single_eq_same, hval1]
      omega
    · refine ite_eq_right fun h8 => hne ?_
      funext k
      by_cases hk : k = i
      · subst hk; simpa using (mem_filter.1 hx).2
      · simpa [hk] using h8.2.1 k hk
  have h8 : flux i (-1) (chain D L m i) = 0 := by
    unfold flux
    refine sum_eq_zero fun x hx => ite_eq_right fun h9 => ?_
    have h10 := h9.2.2
    simp only [(mem_filter.1 hx).2, hval2] at h10
    omega
  have h9 : ∀ b, flux i b (chain D L m i + c) = flux i b (chain D L m i) + flux i b c :=
    fun b => sum_add_distrib
  rw [h9, h9, h5, h7, h8] at h4
  have h10 := F2.add_self (flux i (-1) c)
  exact one_ne_zero (α := F2) (by linear_combination -h4 - h10)

end LocalDecoder.Memory

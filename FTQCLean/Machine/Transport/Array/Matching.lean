/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Routing

/-!
# One Rydberg pulse per matching

Assign a distinct two-cell bay to every pair or idle atom. Route the atoms to cell centres,
compress each occupied pair by one selective translation, pulse, undo the compression and
route back. Paired atoms are one unit apart. All other pairs are at least three units apart,
including idle atoms in the entangling zone.
-/

open Finset

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {t u : ℕ} {F ticks : ℕ → ℕ}
  {W : Finset Point} {params : Params} {ps : List (A × A)}

section Pulses

variable {p q r : A → Point} {D T B D' T' B' : ℕ} {m n : FlatCircuit A}

/-- A bound on nonempty gate or measurement moments in addition to
the step and elapsed-time bounds, all for a single schedule. -/
def Pulsed (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point)
    (p q : A → Point) (m : FlatCircuit A) (D T B : ℕ) : Prop :=
  ∃ x : Implementation params u F W p q m,
    x.ops.length ≤ D ∧ x.trace.totalDur ≤ T ∧ x.trace.moments.length ≤ B

theorem Pulsed.implements (h : Pulsed params u F W p q m D T B) :
    Implements params u F W p q m D T := by
  obtain ⟨x,hd,ht,_⟩ := h
  exact x.implements hd ht

theorem Pulsed.mono (h : Pulsed params u F W p q m D T B)
    (hd : D ≤ D') (ht : T ≤ T') (hb : B ≤ B') :
    Pulsed params u F W p q m D' T' B' := by
  obtain ⟨x,hx,hy,hz⟩ := h
  exact ⟨x,hx.trans hd,hy.trans ht,hz.trans hb⟩

theorem Pulsed.append (h : Pulsed params u F W p q m D T B)
    (g : Pulsed params u F W q r n D' T' B') :
    Pulsed params u F W p r (m ++ n) (D + D') (T + T') (B + B') := by
  obtain ⟨x,hx,hy,hz⟩ := h
  obtain ⟨y,hx',hy',hz'⟩ := g
  exact ⟨x.append y,List.length_append.trans_le (Nat.add_le_add hx hx'),
    Nat.add_le_add hy hy',List.length_append.trans_le (Nat.add_le_add hz hz')⟩

private theorem lengths {M : _root_.Machine} {c : M.Conf} {σ : Schedule M} {tr : Trace M}
    (h : Schedule.run M c σ = some tr) :
    tr.moments.length ≤ σ.length ∧ tr.moments.length ≤ tr.moments.flatten.length := by
  induction σ generalizing c tr with
  | nil =>
    simp only [Schedule.run, Option.some.injEq] at h
    subst tr
    exact ⟨le_rfl, le_rfl⟩
  | cons op ops ih =>
    obtain ⟨_,r,hr,rfl⟩ := Schedule.run_cons_eq_some h
    obtain ⟨h₁,h₂⟩ := ih hr
    cases M.emit c op <;> simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true,
      ite_true, ite_false, List.length_cons, MomentCircuit.flatten_cons,
      List.length_append] <;> omega

theorem Implements.pulsed (h : Implements params u F W p q m D T) :
    Pulsed params u F W p q m D T D := by
  obtain ⟨x,hx,hy⟩ := h.exists_implementation
  exact ⟨x,hx,hy,(lengths x.run).1.trans hx⟩

theorem Implements.silent (h : Implements params u F W p q [] D T) :
    Pulsed params u F W p q [] D T 0 := by
  obtain ⟨x,hx,hy⟩ := h.exists_implementation
  exact ⟨x,hx,hy,(lengths x.run).2.trans_eq (congrArg List.length x.emits)⟩

end Pulses

/-- Hardware and timing conditions for a square of `2^(t+1)` cells on a side. -/
structure GridSpec (params : Params) (t u : ℕ) (F ticks : ℕ → ℕ) : Prop where
  minSep : params.minSep = 1
  gate : 1 ≤ params.rGate2
  safe : params.rSafe2 < 9
  zone : ∀ p ∈ square 0 (3 * 2 ^ (t + 1)), params.zoneOf p = .entangle
  clock : ∀ j < t + 1, params.tMove ≤ ticks j ∧ 2 * u * (3 * 2 ^ j) ≤ F (ticks j)

omit [Fintype A] [DecidableEq A] in
theorem matching_owners (hd : (ps.flatMap fun p ↦ [p.1, p.2]).Nodup) :
    ∃ r : A → A, (∀ i j, (i, j) ∈ ps → i ≠ j ∧ r i = i ∧ r j = i) ∧
      ∀ i j, i ≠ j → r i = r j → (i, j) ∈ ps ∨ (j, i) ∈ ps := by
  classical
  obtain ⟨hne, hpw⟩ := flatMap_pairs_nodup_props hd
  have unique (a b : A × A) (ha : a ∈ ps) (hb : b ∈ ps) (i : A)
      (hia : i ∈ ({a.1, a.2} : Finset A)) (hib : i ∈ ({b.1, b.2} : Finset A)) : a = b := by
    let : Std.Symm (fun x y : A × A ↦
        Disjoint ({x.1, x.2} : Finset A) ({y.1, y.2} : Finset A)) := ⟨fun _ _ h ↦ h.symm⟩
    by_contra h
    exact disjoint_left.mp (hpw.forall ha hb h) hia hib
  let r := fun i ↦ if h : ∃ a, (a, i) ∈ ps then h.choose else i
  have hr (i) : r i = i ∨ (r i, i) ∈ ps := by
    unfold r
    split
    · rename_i h
      exact Or.inr h.choose_spec
    · exact Or.inl rfl
  refine ⟨r, ?_, ?_⟩
  · intro i j h
    have hij : i ≠ j := hne _ h
    refine ⟨hij, ?_, ?_⟩
    · rcases hr i with hi | hi
      · exact hi
      · exact False.elim (hij (Prod.mk.inj (unique _ _ hi h i (by simp) (by simp))).2)
    · have hj : (r j, j) ∈ ps := by
        have hex : ∃ a, (a, j) ∈ ps := ⟨i, h⟩
        simp only [r, dite_eq_left hex]
        exact hex.choose_spec
      exact (Prod.mk.inj (unique _ _ hj h j (by simp) (by simp))).1
  · intro i j hij he
    rcases hr i with hi | hi <;> rcases hr j with hj | hj
    · exact (hij (hi.symm.trans (he.trans hj))).elim
    · left
      rw [← he, hi] at hj
      exact hj
    · right
      rw [he, hj] at hi
      exact hi
    · exact False.elim (hij (Prod.mk.inj (unique _ _ hi hj (r i) (by simp) (by simp [he]))).2)

theorem distSq_of_gap {a b : Point}
    (h : 3 ≤ (a.1 - b.1).natAbs ∨ 3 ≤ (a.2 - b.2).natAbs) : 9 ≤ distSq a b := by
  have hs (x : ℤ) (hx : 3 ≤ x.natAbs) : 9 ≤ x ^ 2 := by
    rw [← Int.natAbs_sq]
    exact_mod_cast Nat.pow_le_pow_left hx 2
  unfold distSq
  rcases h with h | h
  · exact (hs _ h).trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact (hs _ h).trans (le_add_of_nonneg_left (sq_nonneg _))

/-- Pair placement and a two-way compression move, with the actual blockade test. -/
private theorem GridSpec.pack (h : GridSpec params t u F ticks)
    (hW : square 0 (3 * 2 ^ (t + 1)) ⊆ W) (p : A ↪ Slot t)
    (hd : (ps.flatMap fun e ↦ [e.1, e.2]).Nodup) :
    ∃ (q : A ↪ Slot (t + 1)) (z : A → Point),
      (Machine params A).valid (layout params z) (.rydberg ps) = true ∧
      (∀ a, z a ∈ W) ∧
      Implements params u F W (centre q) z [] 1 (ticks 0) ∧
      Implements params u F W z (centre q) [] 1 (ticks 0) := by
  obtain ⟨r, hr, hr'⟩ := matching_owners hd
  let x := fun i ↦ (p (r i)).1.val
  let y := fun i ↦ (p (r i)).2.val
  let b := fun i ↦ if r i = i then 0 else 1
  have hb (i) : b i = 0 ∨ b i = 1 := by unfold b; split <;> simp
  have hpair {i j} (hij : (i, j) ∈ ps) : b i = 0 ∧ b j = 1 := by
    obtain ⟨hne, hi, hj⟩ := hr i j hij
    simp [b, hi, hj, hne]
  have hxy {i j} (hx : x i = x j) (hy : y i = y j) : r i = r j :=
    p.injective (Prod.ext (Fin.ext hx) (Fin.ext hy))
  have hinj {i j} (hx : x i = x j) (hy : y i = y j) (he : b i = b j) : i = j := by
    by_contra hne
    rcases hr' i j hne (hxy hx hy) with ha | ha <;> have := hpair ha <;> omega
  have hx (i) : 2 * x i + b i < 2 ^ (t + 1) := by
    have hi : x i < 2 ^ t := (p (r i)).1.isLt
    have := hb i
    rw [pow_succ']
    omega
  have hy (i) : y i < 2 ^ (t + 1) :=
    ((p (r i)).2.isLt).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  let q : A ↪ Slot (t + 1) :=
    ⟨fun i ↦ (⟨_, hx i⟩, ⟨_, hy i⟩), by
      intro i j he
      simp only [Prod.mk.injEq, Fin.mk.injEq] at he
      have := hb i
      have := hb j
      exact hinj (by omega) he.2 (by omega)⟩
  have heq (i) : centre q i =
      (3 * ((2 * x i + b i : ℕ) : ℤ) + 1, 3 * (y i : ℤ) + 1) := rfl
  let z := fun i ↦ ((6 * (x i : ℤ) + 1 + b i, 3 * (y i : ℤ) + 1) : Point)
  have hz (i) : z i ∈ square 0 (3 * 2 ^ (t + 1)) := by
    have := hx i
    have := hy i
    simp only [square, z, mem_product, mem_Ico, Prod.fst_zero, Prod.snd_zero]
    omega
  have hw (i) := hW (hz i)
  refine ⟨q, z, ?_, hw, ?_⟩
  · simp only [Machine, validRydbergB, Bool.and_eq_true, nodupB_iff, List.all_eq_true,
      decide_eq_true_eq, layout, Function.comp_apply]
    refine ⟨⟨hd, fun ⟨i, j⟩ hij ↦ ⟨⟨h.zone _ (hz _), h.zone _ (hz _)⟩, ?_⟩⟩, ?_⟩
    · obtain ⟨_, hi, hj⟩ := hr i j hij
      obtain ⟨bi, bj⟩ := hpair hij
      refine le_trans (b := (1 : ℤ)) ?_ h.gate
      simp [distSq, z, x, y, hi, hj, bi, bj]
    · intro i j hne _ _ hm
      have hdiff : r i ≠ r j := by
        intro he
        have hn : inPairsB ps i j = true := by
          rw [inPairsB, List.any_eq_true]
          rcases hr' i j hne he with hi | hi
          · exact ⟨_, hi, by simp⟩
          · exact ⟨_, hi, by simp⟩
        exact Bool.false_ne_true (hm.symm.trans hn)
      have hcoord : x i = x j → y i ≠ y j := fun hi hj ↦ hdiff (hxy hi hj)
      refine h.safe.trans_le (distSq_of_gap ?_)
      have := hb i
      have := hb j
      simp only [z]
      omega
  · have hc := h.clock 0 (Nat.zero_lt_succ _)
    refine Implements.move_pair (fun i ↦ hW (centre_mem q i)) hw hc.1 ?_ ?_ ?_
    · intro i j hne
      have hcoord : x i = x j → y i = y j → b i ≠ b j := fun h₁ h₂ h₃ ↦ hne (hinj h₁ h₂ h₃)
      have := hb i
      have := hb j
      simp only [nonCrossingPairB, h.minSep, heq, z,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · intro i
      refine (Nat.mul_le_mul_left _ ?_).trans hc.2
      have := hb i
      simp only [span, heq, z, pow_zero]
      omega
    · refine ⟨(-2, 0), Or.inr rfl, fun i ↦ ?_⟩
      have := hb i
      simp [heq, z, Prod.ext_iff]
      omega

/-- **One arbitrary CZ matching and return to the starting placement.** The upper bound
counts all moves, the global Rydberg pulse, and time spent returning to the original sites.
The machine checks all non-pairs in the entangling zone, even pairs of idle atoms. -/
theorem GridSpec.pulsed_matching (h : GridSpec params t u F ticks)
    (hW : square 0 (3 * 2 ^ (t + 1)) ⊆ W) (p : A ↪ Slot (t + 1))
    (hN : Fintype.card A ≤ 4 ^ t) (hd : (ps.flatMap fun e ↦ [e.1, e.2]).Nodup) :
    Pulsed params u F W (centre p) (centre p) (emitRydberg ps) (48 * (t + 1) + 3)
      (48 * (∑ j ∈ range (t + 1), ticks j) + 2 * ticks 0 + params.tRydberg) 1 := by
  have hn : Fintype.card A ≤ Fintype.card (Slot t) := by
    simpa [Slot, ← mul_pow] using hN
  obtain ⟨p₀⟩ := Function.Embedding.nonempty_of_card_le hn
  obtain ⟨q, z, hv, hw, hin, hout⟩ := h.pack hW p₀ hd
  have pulse : Implements params u F W z z (emitRydberg ps) 1 params.tRydberg :=
    Implements.single (op := .rydberg ps) hw hw hv rfl trivial trivial
  have hr := route hW h.minSep h.clock p q
  have hr' := route hW h.minSep h.clock q p
  have result := (((hr.silent.append hin.silent).append pulse.pulsed).append hout.silent).append
    hr'.silent
  simp only [List.nil_append, List.append_nil] at result
  exact result.mono (by omega) (by omega) le_rfl

/-- Forget the separate pulse count. -/
theorem GridSpec.matching (h : GridSpec params t u F ticks)
    (hW : square 0 (3 * 2 ^ (t + 1)) ⊆ W) (p : A ↪ Slot (t + 1))
    (hN : Fintype.card A ≤ 4 ^ t) (hd : (ps.flatMap fun e ↦ [e.1, e.2]).Nodup) :
    Implements params u F W (centre p) (centre p) (emitRydberg ps) (48 * (t + 1) + 3)
      (48 * (∑ j ∈ range (t + 1), ticks j) + 2 * ticks 0 + params.tRydberg) :=
  (h.pulsed_matching hW p hN hd).implements

end AtomArray.Transport

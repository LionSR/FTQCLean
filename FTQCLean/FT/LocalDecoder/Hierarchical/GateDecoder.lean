/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Hierarchical.LocalGates

/-!
# An explicit update rule with few gates

`GateDecoder M β g go` consists of an update rule for the `SiteDecoder` `M` and of `β` bits that
describe the state of a site, such that

* the new bits of a site are computed from the input, its bits and the bits of its neighbours by a
  Boolean circuit with at most `g` gates;
* the total correction of a site on the edge in each direction is computed from its bits with at
  most `go` gates.

The circuits may depend on the site and on the round.

* `gateLocal`: the local decoder.
* `gateCompose`: the composed decoder.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Memory

open Torus

variable {D L T L' T' b : ℕ}

/-- The neighbour of a site in a direction. -/
def nbSite (x : Site D L) (d : Fin D × Bool) : Site D L :=
  if d.2 then x + Pi.single d.1 1 else x - Pi.single d.1 1

theorem siteAdj_nbSite (x : Site D L) (d : Fin D × Bool) : SiteAdj x (nbSite x d) := by
  unfold nbSite
  split_ifs
  · exact ⟨d.1, Or.inl rfl⟩
  · exact ⟨d.1, Or.inr (sub_add_cancel _ _).symm⟩

theorem exists_nbSite {x x' : Site D L} (h : SiteAdj x x') : ∃ d, x' = nbSite x d := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨(i, true), h⟩
  · exact ⟨(i, false), eq_sub_of_add_eq h.symm⟩

theorem stepSite_eq (x : Site D L) (i : Fin D) (δ : ℤ) :
    stepSite x i (stepSign δ) = nbSite x (i, decide (0 < δ)) := by
  unfold stepSite stepSign nbSite
  by_cases h : 0 < δ
  · simp [h]
  · simp only [h, ite_false, decide_false, Bool.false_eq_true]
    rw [sub_eq_add_neg, ← Pi.single_neg]
    simp

/-! ### The register -/

/-- The contents of a register. -/
abbrev Content (D r W : ℕ) : Type := (Fin D → Fin (2 * r + 1)) → Fin W → F2

/-- The index one step nearer to zero in the direction `i`. -/
def closer {r : ℕ} (k : Fin D → Fin (2 * r + 1)) (i : Fin D) : Fin D → Fin (2 * r + 1) :=
  Function.update k i (Fin.ofNat (2 * r + 1) (nearer (disp k i) + r).toNat)

theorem disp_closer {r : ℕ} (k : Fin D → Fin (2 * r + 1)) {i : Fin D} (hi : disp k i ≠ 0) :
    disp (closer k i) = Function.update (disp k) i (nearer (disp k i)) := by
  have hlt := (k i).isLt
  funext j
  unfold closer
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    have h1 : (nearer (disp k j) + r).toNat < 2 * r + 1 := by
      unfold nearer disp at *
      split_ifs <;> omega
    have h2 : 0 ≤ nearer (disp k j) + r := by
      unfold nearer disp at *
      split_ifs <;> omega
    have h3 : disp (Function.update k j (Fin.ofNat (2 * r + 1) (nearer (disp k j) + r).toNat)) j =
        (((nearer (disp k j) + r).toNat % (2 * r + 1) : ℕ) : ℤ) - r := by
      conv_lhs => unfold disp
      rw [Function.update_self]
      rfl
    rw [h3, Nat.mod_eq_of_lt h1, Int.toNat_of_nonneg h2]
    ring
  · rw [Function.update_of_ne hj]
    unfold disp
    rw [Function.update_of_ne hj]

open Classical in
/-- The new content of the register of a site. -/
noncomputable def floodStep {r W : ℕ} (inp : F2) (own : Content D r W)
    (nbr : Fin D × Bool → Content D r W) : Content D r W := fun k a =>
  if h : ∃ i, disp k i ≠ 0 then
    nbr (h.choose, decide (0 < disp k h.choose)) (closer k h.choose) a
  else if (a : ℕ) = 0 then inp else own k ⟨a - 1, by omega⟩

theorem flood_step (r W : ℕ) (σ : Vert D L T → F2) (t : ℕ) (x : Site D L) :
    flood r W σ (t + 1) x = floodStep (input σ t x) (flood r W σ t x)
      fun d => flood r W σ t (nbSite x d) := by
  funext k a
  unfold floodStep
  by_cases hk : ∃ i, disp k i ≠ 0
  · rw [dite_eq_left hk]
    have hi := hk.choose_spec
    set i := hk.choose
    have hlen := len1_update hi
    rw [← disp_closer k hi] at hlen
    change _ = flood r W σ t (nbSite x (i, decide (0 < disp k i))) (closer k i) a
    rw [← stepSite_eq]
    unfold flood
    rw [disp_closer k hi, moved_stepSite, ← disp_closer k hi, ← hlen]
    by_cases hc : len1 (disp (closer k i)) + a < t
    · rw [ite_eq_left hc, ite_eq_left (by omega)]
      congr 1
      omega
    · rw [ite_eq_right hc, ite_eq_right (by omega)]
  · rw [dite_eq_right hk]
    push Not at hk
    have h0 : len1 (disp k) = 0 := sum_eq_zero fun i _ => by rw [hk i]; rfl
    have hx : moved x (disp k) = x := funext fun i => by simp [moved, hk i]
    unfold flood
    by_cases ha : (a : ℕ) = 0
    · rw [ite_eq_left ha, h0, ha, hx, ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right ha, h0, hx]
      by_cases hc : (a : ℕ) - 1 < t
      · rw [ite_eq_left (by omega), ite_eq_left (by simp only; omega)]
        congr 1
        simp only
        omega
      · rw [ite_eq_right (by omega), ite_eq_right (by simp only; omega)]

/-- Every bit of the new content is an input. -/
theorem floodStep_mem {α : Type*} {I : Set (BitFn α)} {r W : ℕ} {inp : α → F2}
    {own : α → Content D r W} {nbr : α → Fin D × Bool → Content D r W} (h1 : inp ∈ I)
    (h2 : ∀ k a, (fun s => own s k a) ∈ I) (h3 : ∀ d k a, (fun s => nbr s d k a) ∈ I)
    (k : Fin D → Fin (2 * r + 1)) (a : Fin W) :
    (fun s => floodStep (inp s) (own s) (nbr s) k a) ∈ I := by
  unfold floodStep
  split_ifs
  · exact h3 _ _ _
  · exact h1
  · exact h2 _ _

/-- What is read from a content is one of its bits or zero. -/
theorem readFlood_mem {α : Type*} {I : Set (BitFn α)} {r W : ℕ} {K : α → Content D r W}
    (h : ∀ k a, (fun s => K s k a) ∈ I) (t : ℕ) (x : Site D L) (v : Vert D L T) :
    (fun s => readFlood T t x (K s) v) ∈ I ∪ {fun _ => 0} := by
  unfold readFlood
  split_ifs
  · exact Or.inl (h _ _)
  · exact Or.inr rfl

/-! ### Decoders with an explicit rule -/

/-- The input and the bits of a site and its neighbours. -/
def stepInputs {W κ : Type} (D : ℕ) (bits : κ → W → F2) :
    Set (BitFn (F2 × W × (Fin D × Bool → W))) :=
  {fun a => a.1} ∪ (Set.range (fun (j : κ) a => bits j a.2.1) ∪
    Set.range fun (p : (Fin D × Bool) × κ) a => bits p.2 (a.2.2 p.1))

/-- An explicit rule for a decoder, with `β` bits for every site, `g` gates for the new bits and
`go` gates for the corrections on an edge. -/
structure GateDecoder (M : SiteDecoder D L T) (β g go : ℕ) where
  /-- the index set of the bits -/
  κ : Type
  fin : Fintype κ
  card_κ : @Fintype.card κ fin = β
  /-- the bits of a state -/
  bits : κ → M.W → F2
  bits_inj : ∀ w w', (∀ j, bits j w = bits j w') → w = w'
  /-- the new state from the round, the site, the input, the state and those of the neighbours -/
  step : ℕ → Site D L → F2 → M.W → (Fin D × Bool → M.W) → M.W
  state_step : ∀ σ t x, M.state σ (t + 1) x =
    step t x (input σ t x) (M.state σ t x) fun d => M.state σ t (nbSite x d)
  step_cost : ∀ t x, Cost (stepInputs D bits)
    (Set.range fun j a => bits j (step t x a.1 a.2.1 a.2.2)) g
  out_cost : ∀ t x (i : Fin D), Cost (Set.range bits)
    {fun w => ∑ r : Fin (T + 1), M.out t x w (.inl ((x, i), r))} go

variable [NeZero L] [NeZero L']

/-- **The local decoder with an explicit rule.** -/
noncomputable def gateLocal (hD : 0 < D) (L T R : ℕ) [NeZero L] :
    GateDecoder (floodLocal D L T R) ((2 * (6 * R) + 1) ^ D * (localDelay D R + 6 * R)) 0
      (locCost D R) where
  κ := (Fin D → Fin (2 * (6 * R) + 1)) × Fin (localDelay D R + 6 * R)
  fin := inferInstance
  card_κ := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  bits j w := w j.1 j.2
  bits_inj w w' h := funext fun k => funext fun a => h (k, a)
  step _ _ inp own nbr := floodStep inp own nbr
  state_step σ t x := flood_step _ _ σ t x
  step_cost t x := Cost.of_subset (by
    rintro _ ⟨j, rfl⟩
    exact floodStep_mem (Or.inl rfl) (fun k a => Or.inr (Or.inl ⟨(k, a), rfl⟩))
      (fun d k a => Or.inr (Or.inr ⟨(d, (k, a)), rfl⟩)) j.1 j.2)
  out_cost t x i := by
    let J : Set (BitFn (Content D (6 * R) (localDelay D R + 6 * R))) :=
      Set.range fun (j : (Fin D → Fin (2 * (6 * R) + 1)) × Fin (localDelay D R + 6 * R)) w =>
        w j.1 j.2
    have h0 : ∀ k a, (fun w : Content D (6 * R) (localDelay D R + 6 * R) => w k a) ∈ J :=
      fun k a => ⟨(k, a), rfl⟩
    let f : Fin (T + 1) → BitFn (Content D (6 * R) (localDelay D R + 6 * R)) := fun r w =>
      localDecoder D L T R (readFlood T (t + 1) x w) (.inl ((x, i), r))
    have h1 : ∀ r, Cost J {f r} (locCost D R) := fun r =>
      Cost.of_insert_zero (cost_localDecoder hD fun v _ =>
        readFlood_mem (K := fun w => w) h0 _ _ v)
    refine (Cost.sum_unique (univ : Finset (Fin (T + 1)))
      (fun r => x = x ∧ (r : ℕ) + localDelay D R = t + 1) (fun r _ r' _ h h' => ?_)
        fun r _ _ => h1 r).mono le_rfl (subset_of_eq rfl)
    exact Fin.ext (by have := h.2; have := h'.2; omega)

/-! ### The composed decoder -/

open Classical in
/-- A neighbour nearer to a corner, and the index of the block there. -/
noncomputable def nearNb (hD : 0 < D) (L' b : ℕ) (x : Site D L) (c : Fin D → Fin 3) :
    (Fin D × Bool) × (Fin D → Fin 3) :=
  if h : ∃ q : (Fin D × Bool) × (Fin D → Fin 3),
      nearBlock L' b (nbSite x q.1) q.2 = nearBlock L' b x c ∧
        len1 (cornerDisp b (nbSite x q.1) q.2) + 1 = len1 (cornerDisp b x c) then h.choose
  else ((⟨0, hD⟩, true), c)

open Classical in
/-- At a corner, a neighbour that knows the state of the neighbouring block in a direction, and the
index of that block there. -/
noncomputable def cornerNb (hD : 0 < D) (L' b : ℕ) (x : Site D L) (c : Fin D → Fin 3)
    (d : Fin D × Bool) : (Fin D × Bool) × (Fin D → Fin 3) :=
  if h : ∃ q : (Fin D × Bool) × (Fin D → Fin 3),
      nearBlock L' b (nbSite x q.1) q.2 = nbSite (nearBlock L' b x c) d ∧
        len1 (cornerDisp b (nbSite x q.1) q.2) = b - 1 then h.choose
  else ((⟨0, hD⟩, true), c)

variable {hT : T + 1 = b * (T' + 1)} {hb : 0 < b} {hL : L = b * L'} {R : ℕ}

open Classical in
/-- The new state of a site for the composed decoder. -/
noncomputable def composeStep (hD : 0 < D) (hT : T + 1 = b * (T' + 1)) (hb : 0 < b)
    (hL : L = b * L') (R : ℕ) {M : SiteDecoder D L' T'}
    (step : ℕ → Site D L' → F2 → M.W → (Fin D × Bool → M.W) → M.W) (t : ℕ) (x : Site D L) (inp : F2)
    (own : Content D (2 * b) (2 * blockDelay D b) × ((Fin D → Fin 3) → M.W))
    (nbr : Fin D × Bool → Content D (2 * b) (2 * blockDelay D b) × ((Fin D → Fin 3) → M.W)) :
    Content D (2 * b) (2 * blockDelay D b) × ((Fin D → Fin 3) → M.W) :=
  (floodStep inp own.1 fun d => (nbr d).1, fun c =>
    if len1 (cornerDisp b x c) = 0 then
      if h : ∃ k, t + 1 = b * (k + 1) + blockDelay D b then
        step h.choose (nearBlock L' b x c)
          (input (parities hT hb hL R (readFlood T (t + 1) x
            (floodStep inp own.1 fun d => (nbr d).1))) h.choose (nearBlock L' b x c))
          (own.2 c) fun d => (nbr (cornerNb hD L' b x c d).1).2 (cornerNb hD L' b x c d).2
      else own.2 c
    else (nbr (nearNb hD L' b x c).1).2 (nearNb hD L' b x c).2)

/-- **The explicit rule computes the states of the composed decoder.** -/
theorem composeState_step (hD : 0 < D) (hb1 : 1 < b) (hbR : 6 * R + 1 ≤ b)
    {M : SiteDecoder D L' T'} {step : ℕ → Site D L' → F2 → M.W → (Fin D × Bool → M.W) → M.W}
    (hstep : ∀ σ t x, M.state σ (t + 1) x =
      step t x (input σ t x) (M.state σ t x) fun d => M.state σ t (nbSite x d))
    (σ : Vert D L T → F2) (t : ℕ) (x : Site D L) :
    composeState hT hb hL R M σ (t + 1) x = composeStep hD hT hb hL R step t x (input σ t x)
      (composeState hT hb hL R M σ t x) fun d => composeState hT hb hL R M σ t (nbSite x d) := by
  have hflood := flood_step (2 * b) (2 * blockDelay D b) σ t x
  refine Prod.ext hflood (funext fun c => ?_)
  change M.state _ _ _ = if _ then _ else _
  by_cases hlen : len1 (cornerDisp b x c) = 0
  · rw [ite_eq_left hlen]
    have hd : ∀ i, cornerDisp b x c i = 0 := fun i => by
      have := single_le_sum (f := fun i => (cornerDisp b x c i).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      unfold len1 at hlen
      omega
    have hc : ∀ i, (c i : ℕ) = 1 ∧ (x i).val % b = 0 := fun i => by
      have h1 := hd i
      have h2 := Nat.mod_lt (x i).val hb
      have h3 := (c i).isLt
      unfold cornerDisp at h1
      have h4 : (c i : ℕ) = 0 ∨ (c i : ℕ) = 1 ∨ (c i : ℕ) = 2 := by omega
      rcases h4 with h4 | h4 | h4 <;> rw [h4] at h1 <;> push_cast at h1 <;> omega
    have hblock : nearBlock L' b x c = fun i => blockOf L' b (x i) := funext fun i => by
      unfold nearBlock; rw [(hc i).1]; simp
    have hown : (composeState hT hb hL R M σ t x).2 c =
        M.state (parities hT hb hL R σ) (blockSteps D b t) (nearBlock L' b x c) := by
      change M.state _ (blockSteps D b (t - _)) _ = _
      rw [hlen, Nat.sub_zero]
    rw [hlen, Nat.sub_zero]
    by_cases hk : ∃ k, t + 1 = b * (k + 1) + blockDelay D b
    · rw [dite_eq_left hk]
      have hk1 := hk.choose_spec
      set k := hk.choose
      have h2 : blockSteps D b t = k := by
        unfold blockSteps
        rw [mul_add, mul_one] at hk1
        rw [show t - blockDelay D b = b * k + (b - 1) by omega, Nat.mul_add_div hb,
          Nat.div_eq_of_lt (by omega), add_zero]
      have h3 : blockSteps D b (t + 1) = k + 1 := by rw [hk1, blockSteps_eq hb]
      rw [h3, hstep, hown, h2]
      congr 1
      · -- the parity of the block is known
        change _ = input (parities hT hb hL R (readFlood T (t + 1) x
          (floodStep (input σ t x) (flood _ _ σ t x) fun d => flood _ _ σ t (nbSite x d)))) k _
        rw [← hflood]
        unfold input
        split_ifs with hkT
        · refine parities_congr_near hbR (x := x) (fun i => ?_) fun u hu => ?_
          · rw [hblock]
          · exact (readFlood_flood σ (known_of_inWindow hbR hk1 hu)).symm
        · rfl
      · -- the states of the neighbouring blocks
        funext d
        have hex : ∃ q : (Fin D × Bool) × (Fin D → Fin 3),
            nearBlock L' b (nbSite x q.1) q.2 = nbSite (nearBlock L' b x c) d ∧
              len1 (cornerDisp b (nbSite x q.1) q.2) = b - 1 := by
          have h4 := siteAdj_nbSite (nearBlock L' b x c) d
          rw [hblock] at h4 ⊢
          obtain ⟨x', c', hadj, h5, h6⟩ :=
            exists_corner_neighbour hb1 hL (fun i => (hc i).2) h4
          obtain ⟨d', rfl⟩ := exists_nbSite hadj
          exact ⟨(d', c'), h5, h6⟩
        have hq : cornerNb hD L' b x c d = hex.choose := dite_eq_left hex
        obtain ⟨h5, h6⟩ := hex.choose_spec
        rw [hq]
        change _ = M.state _ (blockSteps D b (t - _)) _
        rw [h5, h6]
        congr 1
        rw [mul_add, mul_one] at hk1
        rw [show t - (b - 1) = b * k + blockDelay D b by omega, blockSteps_eq hb]
    · rw [dite_eq_right hk, hown]
      rcases blockSteps_succ (D := D) hb t with hs | ⟨k, hk', -⟩
      · rw [hs]
      · exact absurd ⟨k, hk'⟩ hk
  · rw [ite_eq_right hlen]
    have hex : ∃ q : (Fin D × Bool) × (Fin D → Fin 3),
        nearBlock L' b (nbSite x q.1) q.2 = nearBlock L' b x c ∧
          len1 (cornerDisp b (nbSite x q.1) q.2) + 1 = len1 (cornerDisp b x c) := by
      obtain ⟨x', c', hadj, h5, h6⟩ := exists_nearer hb1 hL x c hlen
      obtain ⟨d', rfl⟩ := exists_nbSite hadj
      exact ⟨(d', c'), h5, h6⟩
    have hq : nearNb hD L' b x c = hex.choose := dite_eq_left hex
    obtain ⟨h5, h6⟩ := hex.choose_spec
    rw [hq]
    generalize hex.choose = q at h5 h6
    change _ = M.state _ (blockSteps D b (t - _)) _
    rw [h5, ← h6, Nat.add_sub_add_right]

/-- The corrections of a coarse correction in all rounds depend only on the total coarse
corrections. -/
theorem lift_total {y : Site D L'} {c : Fault D L' T' → F2}
    (hc : ∀ e', c e' ≠ 0 → (stEnds e').1.1 = y) (x : Site D L) (i : Fin D) :
    ∑ r : Fin (T + 1), (coarsen hT hb hL).lift c (.inl ((x, i), r)) =
      ∑ j : Fin D, (∑ r' : Fin (T' + 1), c (.inl ((y, j), r'))) *
        ∑ r : Fin (T + 1), (coarsen hT hb hL).lift
          (Pi.single (.inl ((y, j), 0)) 1) (.inl ((x, i), r)) := by
  set Q := coarsen (D := D) hT hb hL with hQ
  -- the path over a coarse edge
  let g : Fault D L' T' → Fault D L T → F2 := fun e' => Pi.single (Q.cross e') 1 +
    Q.path (stEnds (Q.cross e')).1 + Q.path (stEnds (Q.cross e')).2
  have hlift : ∀ c : Fault D L' T' → F2, proj D L T (Q.lift c) = ∑ e', c e' • proj D L T (g e') :=
    fun c => by
      unfold Coarsening.lift
      rw [map_sum]
      exact sum_congr rfl fun e' _ => map_smul _ _ _
  have hproj : ∀ w : Fault D L T → F2,
      ∑ r : Fin (T + 1), w (.inl ((x, i), r)) = proj D L T w (x, i) := fun _ => rfl
  -- time-like edges contribute nothing, the others do not depend on the round
  have htime : ∀ e, proj D L T (g (.inr e)) = 0 := by
    intro e
    have h1 : proj D L T (Q.path (stEnds (Q.cross (.inr e))).1) =
        proj D L T (Q.path (stEnds (Q.cross (.inr e))).2) := proj_path hT hb hL rfl
    have h2 : proj D L T (Pi.single (Q.cross (.inr e)) 1) = 0 := by
      obtain ⟨z, s₀⟩ := e
      funext f
      change ∑ s : Fin (T + 1), (Pi.single (Q.cross (.inr (z, s₀))) (1 : F2) : Fault D L T → F2)
        (.inl (f, s)) = 0
      exact sum_eq_zero fun s _ => Pi.single_eq_of_ne (fun h => Sum.inl_ne_inr h) _
    simp only [g]
    rw [map_add, map_add, h1, h2, zero_add, F2.vec_add_self]
  have hspace : ∀ z j r r', proj D L T (g (.inl ((z, j), r))) =
      proj D L T (g (.inl ((z, j), r'))) := by
    intro z j r r'
    have h1 : proj D L T (Q.path (stEnds (Q.cross (.inl ((z, j), r)))).1) =
        proj D L T (Q.path (stEnds (Q.cross (.inl ((z, j), r')))).1) := proj_path hT hb hL rfl
    have h2 : proj D L T (Q.path (stEnds (Q.cross (.inl ((z, j), r)))).2) =
        proj D L T (Q.path (stEnds (Q.cross (.inl ((z, j), r')))).2) := proj_path hT hb hL rfl
    have h3 : ∀ (f : Site D L × Fin D) (s : Fin (T + 1)),
        proj D L T (Pi.single (.inl (f, s)) 1) = Pi.single f 1 := by
      intro f s
      funext f'
      change ∑ s' : Fin (T + 1), (Pi.single (.inl (f, s)) (1 : F2) : Fault D L T → F2)
        (.inl (f', s')) = _
      by_cases hf : f' = f
      · subst hf
        rw [sum_eq_single_of_mem s (mem_univ _) fun s' _ hs => Pi.single_eq_of_ne
          (fun h => hs (Prod.mk.inj (Sum.inl.inj h)).2) _, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hf]
        exact sum_eq_zero fun s' _ => Pi.single_eq_of_ne
          (fun h => hf (Prod.mk.inj (Sum.inl.inj h)).1) _
    simp only [g]
    rw [map_add, map_add, map_add, map_add, h1, h2]
    congr 2
    exact (h3 _ _).trans (h3 _ _).symm
  simp only [hproj]
  rw [hlift, Fintype.sum_sum_type]
  have h1 : ∑ e, c (.inr e) • proj D L T (g (.inr e)) = 0 :=
    sum_eq_zero fun e _ => by rw [htime, smul_zero]
  rw [h1, add_zero, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h2 : ∑ z, ∑ j, ∑ r, c (.inl ((z, j), r)) • proj D L T (g (.inl ((z, j), r))) =
      ∑ j, ∑ r, c (.inl ((y, j), r)) • proj D L T (g (.inl ((y, j), r))) := by
    refine sum_eq_single_of_mem y (mem_univ _) fun z _ hz => sum_eq_zero fun j _ =>
      sum_eq_zero fun r _ => ?_
    have h3 : c (.inl ((z, j), r)) = 0 := by
      by_contra h; exact hz (hc _ h)
    rw [h3, zero_smul]
  rw [h2, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [hlift, sum_mul, Finset.sum_apply]
  have h3 : ∑ e', ((Pi.single (.inl ((y, j), 0)) 1 : Fault D L' T' → F2) e' •
      proj D L T (g e')) (x, i) = proj D L T (g (.inl ((y, j), 0))) (x, i) := by
    rw [sum_eq_single_of_mem (.inl ((y, j), 0)) (mem_univ _) fun e' _ he => ?_]
    · rw [Pi.single_eq_same, one_smul]
    · rw [Pi.single_eq_of_ne he, zero_smul]; rfl
  have h4 : (∑ e', (Pi.single (.inl ((y, j), 0)) 1 : Fault D L' T' → F2) e' •
      proj D L T (g e')) (x, i) = proj D L T (g (.inl ((y, j), 0))) (x, i) := by
    rw [Finset.sum_apply]; exact h3
  rw [h4]
  refine sum_congr rfl fun r _ => ?_
  rw [hspace y j r 0]
  rfl

/-- The number of gates for the corrections of the composed decoder on an edge. -/
def outCost (D R b go : ℕ) : ℕ := layCost D R b + 3 ^ D * (D * (go + 2) + 1) + 1

/-- The number of gates for the new bits of the composed decoder. -/
def stepCost (D R b g : ℕ) : ℕ := 3 ^ D * (parCost D R b + g)

theorem composeStep_cost (hD : 0 < D) (hbR : 6 * R + 1 ≤ b) {M : SiteDecoder D L' T'}
    {β g go : ℕ} (G : GateDecoder M β g go) (t : ℕ) (x : Site D L) :
    let bits : ((Fin D → Fin (2 * (2 * b) + 1)) × Fin (2 * blockDelay D b)) ⊕
        ((Fin D → Fin 3) × G.κ) →
          Content D (2 * b) (2 * blockDelay D b) × ((Fin D → Fin 3) → M.W) → F2 :=
      Sum.elim (fun j w => w.1 j.1 j.2) fun j w => G.bits j.2 (w.2 j.1)
    Cost (stepInputs D bits) (Set.range fun j a =>
      bits j (composeStep hD hT hb hL R G.step t x a.1 a.2.1 a.2.2)) (stepCost D R b g) := by
  classical
  intro bits
  let St := Content D (2 * b) (2 * blockDelay D b) × ((Fin D → Fin 3) → M.W)
  let Arg := F2 × St × (Fin D × Bool → St)
  set I : Set (BitFn Arg) := stepInputs D bits with hI
  let K : Arg → Content D (2 * b) (2 * blockDelay D b) := fun s =>
    floodStep s.1 s.2.1.1 fun d => (s.2.2 d).1
  have hK : ∀ k a, (fun s => K s k a) ∈ I :=
    floodStep_mem (inp := fun s : Arg => s.1) (own := fun s : Arg => s.2.1.1)
      (nbr := fun (s : Arg) d => (s.2.2 d).1) (Or.inl rfl)
      (fun k a => Or.inr (Or.inl ⟨.inl (k, a), rfl⟩))
      fun d k a => Or.inr (Or.inr ⟨(d, .inl (k, a)), rfl⟩)
  have hown : ∀ c j, (fun s : Arg => G.bits j (s.2.1.2 c)) ∈ I :=
    fun c j => Or.inr (Or.inl ⟨.inr (c, j), rfl⟩)
  have hnbr : ∀ d c j, (fun s : Arg => G.bits j ((s.2.2 d).2 c)) ∈ I :=
    fun d c j => Or.inr (Or.inr ⟨(d, .inr (c, j)), rfl⟩)
  -- the states of the blocks
  have hrelay : ∀ c ∈ (univ : Finset (Fin D → Fin 3)), Cost I (Set.range fun (j : G.κ) a =>
      G.bits j ((composeStep hD hT hb hL R G.step t x a.1 a.2.1 a.2.2).2 c))
        (parCost D R b + g) := by
    intro c _
    unfold composeStep
    simp only
    by_cases hlen : len1 (cornerDisp b x c) = 0
    swap
    · simp only [hlen, ite_false]
      exact Cost.of_subset (by rintro _ ⟨j, rfl⟩; exact hnbr _ _ j)
    simp only [hlen, ite_true]
    by_cases hk : ∃ k, t + 1 = b * (k + 1) + blockDelay D b
    swap
    · simp only [hk, dite_false]
      exact Cost.of_subset (by rintro _ ⟨j, rfl⟩; exact hown _ j)
    simp only [hk, dite_true]
    generalize hk.choose = k
    -- a step for blocks: first the parity
    have hblock : ∀ i, blockOf L' b (x i) = nearBlock L' b x c i := by
      intro i
      have h1 := single_le_sum (f := fun i => (cornerDisp b x c i).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      have h2 := Nat.mod_lt (x i).val hb
      have h3 := (c i).isLt
      have h4 : cornerDisp b x c i = 0 := by unfold len1 at hlen; omega
      unfold cornerDisp at h4
      have h5 : (c i : ℕ) = 1 := by
        have h6 : (c i : ℕ) = 0 ∨ (c i : ℕ) = 1 ∨ (c i : ℕ) = 2 := by omega
        rcases h6 with h6 | h6 | h6 <;> rw [h6] at h4 <;> push_cast at h4 <;> omega
      unfold nearBlock
      rw [h5]
      simp
    let inp : BitFn Arg := fun a =>
      input (parities hT hb hL R (readFlood T (t + 1) x (K a))) k (nearBlock L' b x c)
    have h1 : Cost I {inp} (parCost D R b) := by
      by_cases hkT : k ≤ T'
      · have h2 : inp = fun a => parities hT hb hL R (readFlood T (t + 1) x (K a))
            (nearBlock L' b x c, ⟨k, Nat.lt_succ_of_le hkT⟩) :=
          funext fun a => dite_eq_left hkT
        rw [h2]
        exact Cost.of_insert_zero (cost_parities (σ := fun a => readFlood T (t + 1) x (K a))
          hD hbR (x := x) hblock fun u _ => readFlood_mem hK _ _ u)
      · have h2 : inp = fun _ => 0 := funext fun a => dite_eq_right hkT
        rw [h2]
        exact Cost.zero
    -- then the step
    refine h1.comp ?_
    let φ : Arg → F2 × M.W × (Fin D × Bool → M.W) := fun a => (inp a, a.2.1.2 c, fun d =>
      (a.2.2 (cornerNb hD L' b x c d).1).2 (cornerNb hD L' b x c d).2)
    have h2 := (G.step_cost k (nearBlock L' b x c)).pull φ
    refine (h2.mono_left ?_).mono le_rfl ?_
    · rintro _ ⟨f, hf | ⟨j, rfl⟩ | ⟨⟨d, j⟩, rfl⟩, rfl⟩
      · rw [Set.mem_singleton_iff.1 hf]; exact Or.inr rfl
      · exact Or.inl (hown c j)
      · exact Or.inl (hnbr _ _ j)
    · rintro _ ⟨j, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
  have h1 := Cost.biUnion univ hrelay
  have hcard : #(univ : Finset (Fin D → Fin 3)) = 3 ^ D := by simp
  rw [hcard] at h1
  refine ((Cost.of_subset (n := 0) subset_rfl).comp ((h1.mono_left Set.subset_union_left).trans
    (Cost.of_subset (n := 0) subset_rfl))).mono (by unfold stepCost; omega) ?_
  rintro _ ⟨j | j, rfl⟩
  · exact Or.inr (Or.inl (Or.inl (hK j.1 j.2)))
  · exact Or.inl (Set.mem_biUnion (mem_coe.2 (mem_univ j.1)) ⟨j.2, rfl⟩)

theorem composeOut_cost (hbR : 6 * R + 1 ≤ b) (hb1 : 1 < b) (hD : 0 < D)
    {M : SiteDecoder D L' T'} {β g go : ℕ} (G : GateDecoder M β g go) (ℓ' t : ℕ) (x : Site D L)
    (i : Fin D) :
    let bits : ((Fin D → Fin (2 * (2 * b) + 1)) × Fin (2 * blockDelay D b)) ⊕
        ((Fin D → Fin 3) × G.κ) →
          Content D (2 * b) (2 * blockDelay D b) × ((Fin D → Fin 3) → M.W) → F2 :=
      Sum.elim (fun j w => w.1 j.1 j.2) fun j w => G.bits j.2 (w.2 j.1)
    Cost (Set.range bits) {fun w => ∑ r : Fin (T + 1),
      (composeSite hT hb hL R hb1 hbR M ℓ').out t x w (.inl ((x, i), r))} (outCost D R b go) := by
  classical
  intro bits
  set J := Set.range bits with hJ
  let Q := coarsen (D := D) hT hb hL
  let St := Content D (2 * b) (2 * blockDelay D b) × ((Fin D → Fin 3) → M.W)
  -- the two parts of the output
  let lay : ℕ → BitFn St := fun k w => ∑ r : Fin (T + 1),
    layerCorr hT hb hL R k (readFlood T (t + 1) x w.1) (.inl ((x, i), r))
  let far : (Fin D → Fin 3) → ℕ → BitFn St := fun c k w => ∑ r : Fin (T + 1),
    Q.lift (M.out k (nearBlock L' b x c) (w.2 c)) (.inl ((x, i), r))
  have hlay : ∀ k, Cost J {lay k} (layCost D R b) := fun k =>
    Cost.of_insert_zero (cost_layer (I := J ∪ {fun _ => 0})
      (σ := fun w : St => readFlood T (t + 1) x w.1) hD hbR (fun u _ =>
        readFlood_mem (I := J) (K := fun w : St => w.1) (fun k a => ⟨.inl (k, a), rfl⟩) _ _ u) i)
  have hfar : ∀ c k, Cost J {far c k} (D * (go + 2)) := by
    intro c k
    let coef : Fin D → F2 := fun j => ∑ r : Fin (T + 1),
      Q.lift (Pi.single (.inl ((nearBlock L' b x c, j), 0)) 1) (.inl ((x, i), r))
    let tot : Fin D → BitFn St := fun j w =>
      ∑ r' : Fin (T' + 1), M.out k (nearBlock L' b x c) (w.2 c)
        (.inl ((nearBlock L' b x c, j), r'))
    have h1 : ∀ j, Cost J {tot j} go := fun j => by
      have h2 := (G.out_cost k (nearBlock L' b x c) j).pull fun w : St => w.2 c
      refine (h2.mono_left ?_).mono le_rfl ?_
      · rintro _ ⟨_, ⟨j', rfl⟩, rfl⟩
        exact ⟨.inr (c, j'), rfl⟩
      · rintro _ rfl
        exact ⟨_, rfl, rfl⟩
    have h2 : Cost J {fun w => ∑ j ∈ (univ : Finset (Fin D)), tot j w * coef j}
        (#(univ : Finset (Fin D)) * (go + 1 + 1)) :=
      Cost.sum (f := fun j w => tot j w * coef j) univ fun j _ => (h1 j).op₁ fun y => y * coef j
    refine h2.mono (by simp) (subset_of_eq ?_)
    congr 1
    funext w
    exact lift_total (fun e' he' => M.out_base _ _ _ e' he') x i
  let s := range (T' + 1 + ℓ')
  let first : BitFn St := fun w =>
    ∑ k ∈ s, if t + 1 = b * (k + 1) + blockDelay D b then lay k w else 0
  let second : (Fin D → Fin 3) → BitFn St := fun c w =>
    ∑ k ∈ s, if t + 1 = b * (k + 1) + blockDelay D b + len1 (cornerDisp b x c) then
      far c k w else 0
  have huniq : ∀ d k k' : ℕ, t + 1 = b * (k + 1) + d → t + 1 = b * (k' + 1) + d → k = k' := by
    intro d k k' h h'
    have := Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel (h.symm.trans h'))
    omega
  have h1 : Cost J {first} (layCost D R b) :=
    Cost.sum_unique s _ (fun k _ k' _ h h' => huniq _ k k' h h') fun k _ _ => hlay k
  have h2 : ∀ c ∈ (univ : Finset (Fin D → Fin 3)), Cost J {second c} (D * (go + 2)) :=
    fun c _ => Cost.sum_unique s _ (fun k _ k' _ h h' => huniq (blockDelay D b +
      len1 (cornerDisp b x c)) k k' (by rw [← add_assoc]; exact h) (by rw [← add_assoc]; exact h'))
        fun k _ _ => hfar c k
  have h3 := h1.op₂ (· + ·) (Cost.sum univ h2)
  have hcard : #(univ : Finset (Fin D → Fin 3)) = 3 ^ D := by simp
  rw [hcard] at h3
  refine h3.mono le_rfl (subset_of_eq ?_)
  congr 1
  funext w
  have hout : ∀ r : Fin (T + 1), (composeSite hT hb hL R hb1 hbR M ℓ').out t x w
      (.inl ((x, i), r)) = ∑ k ∈ s, ((if t + 1 = b * (k + 1) + blockDelay D b then
        layerCorr hT hb hL R k (readFlood T (t + 1) x w.1) (.inl ((x, i), r)) else 0) +
      ∑ c, if t + 1 = b * (k + 1) + blockDelay D b + len1 (cornerDisp b x c) then
        Q.lift (M.out k (nearBlock L' b x c) (w.2 c)) (.inl ((x, i), r)) else 0) :=
    fun r => ite_eq_left rfl
  rw [sum_congr rfl fun r _ => hout r, sum_comm]
  simp only [sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    split_ifs
    · rfl
    · exact sum_const_zero
  · refine Eq.trans (sum_congr rfl fun k _ => ?_) sum_comm
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    split_ifs
    · rfl
    · exact sum_const_zero

/-- **The composed decoder with an explicit rule.** -/
noncomputable def gateCompose (hD : 0 < D) (hT : T + 1 = b * (T' + 1)) (hb : 0 < b)
    (hL : L = b * L') (R : ℕ) (hb1 : 1 < b) (hbR : 6 * R + 1 ≤ b) {M : SiteDecoder D L' T'}
    {β g go : ℕ} (G : GateDecoder M β g go) (ℓ' : ℕ) :
    GateDecoder (composeSite hT hb hL R hb1 hbR M ℓ')
      ((2 * (2 * b) + 1) ^ D * (2 * blockDelay D b) + 3 ^ D * β) (stepCost D R b g)
        (outCost D R b go) where
  κ := ((Fin D → Fin (2 * (2 * b) + 1)) × Fin (2 * blockDelay D b)) ⊕ ((Fin D → Fin 3) × G.κ)
  fin := @instFintypeSum _ _ _ (@instFintypeProd _ _ _ G.fin)
  card_κ := by
    let := G.fin
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, G.card_κ]
    simp only [Fintype.card_fin]
  bits := Sum.elim (fun j w => w.1 j.1 j.2) fun j w => G.bits j.2 (w.2 j.1)
  bits_inj w w' h := Prod.ext (funext fun k => funext fun a => h (.inl (k, a)))
    (funext fun c => G.bits_inj _ _ fun j => h (.inr (c, j)))
  step := composeStep hD hT hb hL R G.step
  state_step := composeState_step hD hb1 hbR G.state_step
  step_cost := composeStep_cost hD hbR G
  out_cost := composeOut_cost hbR hb1 hD G ℓ'

end LocalDecoder.Memory

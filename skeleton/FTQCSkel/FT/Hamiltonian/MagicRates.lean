/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordTower
import FTQCSkel.FT.Hamiltonian.MagicAmplitude
import FTQCSkel.FT.Hamiltonian.MagicReduction

/-!
# Coherent level reduction for a tower with magic states: two rates

Lemma 15.7 for the injection rectangles. In the tower `MInj.jlevel` a fault in the encoder of a
register qubit makes the first rectangle on this qubit bad at the level below. The fault-path
operators are therefore locally bounded with two rates: `ω` at the first location on every
register qubit and `c` at the other locations. One level maps

`c ↦ p_c = 10484640 c ^ 2`,  `ω ↦ (1 + ω) (1 + c) ^ 17 (1 + p_c) - 1`:

the first is the bound of the truncated extended rectangles of the Clifford tower; the second
counts the `18` locations of an encoder (its first location at the rate `ω`) and one bad
rectangle. Down the tower `c` decreases doubly exponentially and `ω` stays below
`ω + 36 c (1 + ω)`.

## Main definitions

* `QHam.rate2 lv c ω`: the two rates of a level.
* `QHam.cAmp`, `QHam.wAmp`: the rates at the level `0` after `n` level reductions.
* `QHam.jpush M n Wt`: the fault-path operators of the level `n` grouped by their bad set at the
  level `0`.

## Main statements

* `QHam.jbad_eq`: the bad locations for faults `Φ` are those of the faults of `Φ` in the
  simulation, and the first rectangles of the register qubits whose encoder has a fault.
* `QHam.norm_sum_superset_jbad_le`: Lemma 15.7 for one level with two rates.
* `QHam.isLocallyBounded_jpush`: the same down the tower.
* `QHam.cAmp_eq`, `QHam.wAmp_le`: the rates in closed form.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312) with eqs. (15.59)-(15.104), applied to the gadgets with
magic states of Section 13.2.
-/

open Matrix Finset

namespace QHam

open CSSTower HTower STower ATower MTower MInj QCoh CoherentTower

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The two rates of a level**: `ω` at the first location on every register qubit, `c` at
the other locations. -/
noncomputable def rate2 (lv : JLevel A R) (c ω : ℝ) (l : lv.B.L) : ℝ :=
  open Classical in if ∃ r, lv.wl r = l then ω else c

/-- The rate of the ordinary locations at the level `0` after `n` level reductions. -/
noncomputable def cAmp : ℕ → ℝ → ℝ
  | 0, c => c
  | n + 1, c => cAmp n (cohS * c ^ 2)

/-- The rate of the first locations on the register qubits at the level `0` after `n` level
reductions. -/
noncomputable def wAmp : ℕ → ℝ → ℝ → ℝ
  | 0, _, ω => ω
  | n + 1, c, ω => wAmp n (cohS * c ^ 2) ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1)

/-- The rate of the ordinary locations in closed form: `p_th (c / p_th) ^ (2 ^ n)` with
`p_th = 1 / 10484640`. -/
theorem cAmp_eq : ∀ (n : ℕ) (c : ℝ), cAmp n c = (cohS * c) ^ (2 ^ n) / cohS
  | 0, c => by
    rw [cAmp, pow_zero, pow_one, mul_div_cancel_left₀ _ cohS_pos.ne']
  | n + 1, c => by
    rw [cAmp, cAmp_eq n, Nat.pow_succ', pow_mul]
    ring

/-- The rate of the first locations on the register qubits is nonnegative. -/
theorem wAmp_nonneg : ∀ (n : ℕ) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω → 0 ≤ wAmp n c ω
  | 0, _, _, _, hω => hω
  | n + 1, c, ω, hc, hω => by
    have h1 : 1 ≤ (1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) := by
      have := cohS_pos
      refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
        (one_le_pow₀ (by linarith))) (by nlinarith [sq_nonneg c])
    exact wAmp_nonneg n (by have := cohS_pos; positivity) (by linarith)

/-- For `0 ≤ c ≤ 1 / 20969280`, `(1 + c) ^ 17 ≤ 1 + 17 c + 289 c ^ 2`. -/
theorem one_add_pow_seventeen_le {c : ℝ} (hc : 0 ≤ c) (h : c ≤ 1 / 20969280) :
    (1 + c) ^ 17 ≤ 1 + 17 * c + 289 * c ^ 2 := by
  have h1 : (1 + c) ^ 17 ≤ Real.exp (17 * c) := by
    rw [show 17 * c = (17 : ℕ) * c by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp c]) _
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := 17 * c)
    (by rw [abs_le]; constructor <;> linarith))).2
  nlinarith

/-- The step of `wAmp_le`: for `0 ≤ c ≤ 1 / 20969280` and `0 ≤ c' ≤ c / 2`,
`(1 + c) ^ 17 (1 + c') (1 + 36 c') ≤ 1 + 36 c`. -/
theorem wAmp_step_le {c c' : ℝ} (hc : 0 ≤ c) (h : c ≤ 1 / 20969280) (hc' : 0 ≤ c')
    (hcc : c' ≤ c / 2) : (1 + c) ^ 17 * (1 + c') * (1 + 36 * c') ≤ 1 + 36 * c := by
  have e1 : (1 + c) ^ 17 * (1 + c') * (1 + 36 * c') ≤
      (1 + 17 * c + 289 * c ^ 2) * (1 + c / 2) * (1 + 18 * c) := by
    have : 1 + 36 * c' ≤ 1 + 18 * c := by linarith
    gcongr
    exact one_add_pow_seventeen_le hc h
  refine e1.trans ?_
  nlinarith [mul_nonneg hc hc, mul_nonneg (mul_nonneg hc hc) hc]

/-- The bound of `wAmp_le` in multiplicative form: `1 + ω_n ≤ (1 + ω) (1 + 36 c)`. -/
theorem one_add_wAmp_le : ∀ (n : ℕ) {c ω : ℝ}, 0 ≤ c → cohS * c ≤ 1 / 2 → 0 ≤ ω →
    1 + wAmp n c ω ≤ (1 + ω) * (1 + 36 * c)
  | 0, c, ω, hc, _, hω => by
    rw [wAmp]
    nlinarith
  | n + 1, c, ω, hc, hh, hω => by
    have hS := cohS_pos
    have hc2 : c ≤ 1 / 20969280 := by
      rw [cohS_eq] at hh
      linarith
    have hc' : 0 ≤ cohS * c ^ 2 := by positivity
    have hcc : cohS * c ^ 2 ≤ c / 2 := by
      have : cohS * c ^ 2 = (cohS * c) * c := by ring
      rw [this]
      nlinarith
    have hh' : cohS * (cohS * c ^ 2) ≤ 1 / 2 := by
      have : cohS * (cohS * c ^ 2) = (cohS * c) ^ 2 := by ring
      rw [this]
      nlinarith [mul_nonneg hS.le hc]
    have hω' : 0 ≤ (1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1 := by
      have : 1 ≤ (1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
          (one_le_pow₀ (by linarith))) (by linarith)
      linarith
    rw [wAmp]
    refine (one_add_wAmp_le n hc' hh' hω').trans ?_
    have hstep := wAmp_step_le hc hc2 hc' hcc
    calc (1 + ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1)) * (1 + 36 * (cohS * c ^ 2))
        = (1 + ω) * ((1 + c) ^ 17 * (1 + cohS * c ^ 2) * (1 + 36 * (cohS * c ^ 2))) := by
          ring
      _ ≤ (1 + ω) * (1 + 36 * c) := by gcongr

/-- **The rate of the first locations on the register qubits stays bounded down the tower**:
below half the threshold, `ω_n ≤ ω + 36 c (1 + ω)` at every level. -/
theorem wAmp_le : ∀ (n : ℕ) {c ω : ℝ}, 0 ≤ c → cohS * c ≤ 1 / 2 → 0 ≤ ω →
    wAmp n c ω ≤ ω + 36 * c * (1 + ω) := fun n _ _ hc hh hω => by
  have := one_add_wAmp_le n hc hh hω
  nlinarith

section Lists

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

omit [DecidableEq L] in
/-- If `s` occurs only once, the first use of `q'` in a program reaching `s` is `s` only if `q'`
is in the support of the operation at `s`. -/
theorem mem_supp_of_firstUse_skel {s : L} {op : Op Q} {q' : Q} :
    ∀ {P1 P2 : List (L × Op Q)}, s ∉ P1.map Prod.fst → s ∉ P2.map Prod.fst →
      BitTower.firstUse (skel (P1 ++ (s, op) :: P2)) q' = some s → q' ∈ op.supp
  | [], P2, _, h2, h => by
    rw [List.nil_append, skel_cons, BitTower.firstUse_cons] at h
    split_ifs at h with hq
    · simpa using hq
    · exact absurd (by simpa using BitTower.mem_of_firstUse h) h2
  | (l0, op0) :: P1, P2, h1, h2, h => by
    rw [List.cons_append, skel_cons, BitTower.firstUse_cons] at h
    simp only [List.map_cons, List.mem_cons, not_or] at h1
    split_ifs at h with hq
    · exact absurd (Option.some_inj.mp h).symm h1.1
    · exact mem_supp_of_firstUse_skel h1.2 h2 h

theorem nextUse_ne_of_firstOn {q : Q} {s : L} {q' : Q} {l : L} :
    ∀ {P1 P2 : List (L × Op Q)}, ((P1 ++ (s, .wait q) :: P2).map Prod.fst).Nodup →
      (∀ x ∈ P1, q ∉ x.2.supp) → q' ∈ BitTower.outs (skel (P1 ++ (s, .wait q) :: P2)) l →
      BitTower.nextUse (skel (P1 ++ (s, .wait q) :: P2)) l q' ≠ some s
  | [], P2, hP, _, _, h => by
    rw [List.nil_append, List.map_cons, List.nodup_cons] at hP
    rw [List.nil_append, skel_cons] at h
    simp only [BitTower.nextUse] at h
    split_ifs at h
    · exact hP.1 (by simpa using BitTower.mem_of_firstUse h)
    · exact hP.1 (by simpa using BitTower.mem_of_nextUse h)
  | (l0, op0) :: P1, P2, hP, h1, hq', h => by
    rw [List.cons_append, List.map_cons, List.nodup_cons] at hP
    rw [List.cons_append, skel_cons] at h hq'
    simp only [BitTower.nextUse, BitTower.outs] at h hq'
    split_ifs at h hq' with hl
    · have hd := hP.2
      rw [List.map_append, List.map_cons] at hd
      have hs : s ∉ P1.map Prod.fst := fun hm =>
        (List.nodup_append.mp hd).2.2 _ hm _ List.mem_cons_self rfl
      have hs2 : s ∉ P2.map Prod.fst := (List.nodup_cons.mp (List.nodup_append.mp hd).2.1).1
      have := mem_supp_of_firstUse_skel hs hs2 h
      simp only [Op.supp, List.mem_singleton] at this
      subst this
      exact h1 _ List.mem_cons_self (by simpa using hq')
    · exact nextUse_ne_of_firstOn hP.2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) hq' h

end Lists

section Wiring

open DagExRec

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} [DecidableEq Loc] [Fintype Loc]
  [DecidableEq (Site Lk Le Lg)] (W : Wiring Loc Lk)

/-- **Adding faults at the gadgets of locations consuming no link.** If every site of `G` is a
gadget site of a location of `D`, no location of `D` consumes a link, and every location of `D`
has at least `t + 1` gadget sites in `G`, then the bad locations for `Ψ ∪ G` are those for `Ψ`
outside `D`, together with `D`. -/
theorem bad_union_gad {t : ℕ} {Ψ G : Finset (Site Lk Le Lg)} {D : Finset Loc}
    (hG : ∀ x ∈ G, ∃ j ∈ D, ∃ a, x = Site.gad j a) (hcons : ∀ k, W.cons k ∉ D)
    (hD : ∀ j ∈ D, ∃ S ⊆ G, t + 1 ≤ #S ∧ ∀ x ∈ S, ∃ a, x = Site.gad j a) :
    W.bad t (Ψ ∪ G) = W.bad t Ψ ∪ D := by
  have key : ∀ n j, W.depth - W.rk j = n → j ∉ D →
      W.flagBy (Wiring.countBad (Le := Le) (Lg := Lg) t) (Ψ ∪ G) j =
        W.flagBy (Wiring.countBad (Le := Le) (Lg := Lg) t) Ψ j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hn hj
      have hcut : W.cutBy (Wiring.countBad (Le := Le) (Lg := Lg) t) (Ψ ∪ G) j =
          W.cutBy (Wiring.countBad (Le := Le) (Lg := Lg) t) Ψ j := by
        funext k
        unfold Wiring.cutBy
        split_ifs with hk
        · have h1 := W.rk_lt k
          have h2 := W.rk_lt_depth (W.cons k)
          rw [hk] at h1
          exact ih _ (by omega) _ rfl (hcons k)
        · rfl
      have hf : W.faultsIn (Ψ ∪ G) j (W.cutBy (Wiring.countBad (Le := Le) (Lg := Lg) t) Ψ j) =
          W.faultsIn Ψ j (W.cutBy (Wiring.countBad (Le := Le) (Lg := Lg) t) Ψ j) := by
        unfold Wiring.faultsIn
        rw [filter_union, union_eq_left]
        intro x hx
        obtain ⟨hxG, hx⟩ := mem_filter.mp hx
        obtain ⟨j', hj', a, rfl⟩ := hG x hxG
        have := (W.inExRec_gad j _ j' a).mp hx
        exact absurd (this ▸ hj') hj
      rw [W.flagBy_eq, W.flagBy_eq, hcut, hf]
  ext j
  rw [mem_union, W.mem_badBy_iff_flagBy, W.mem_badBy_iff_flagBy]
  by_cases hj : j ∈ D
  · simp only [hj, or_true, iff_true]
    obtain ⟨S, hSG, hS, hSj⟩ := hD j hj
    have hsub : S ⊆ W.faultsIn (Ψ ∪ G) j (W.cutOf t (Ψ ∪ G) j) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_union_right _ (hSG hx), ?_⟩
      obtain ⟨a, rfl⟩ := hSj x hx
      exact (W.inExRec_gad j _ j a).mpr rfl
    rw [W.flagBy_eq, decide_eq_true_iff]
    exact hS.trans (card_le_card hsub)
  · simp only [hj, or_false]
    rw [key _ j rfl hj]

end Wiring

open Classical in
/-- **The bad locations of a level with an injection prefix.** For faults `Φ` of the next level,
the bad locations are the bad locations of the faults of `Φ` in the simulation, together with
the first location on every register qubit whose encoder has a fault: such a location consumes
no error correction of an earlier rectangle, so its seven faulty gadget locations make it bad
and change no other truncated extended rectangle. -/
theorem jbad_eq (lv : JLevel A R) (hg : JGood A lv) (Φ : Finset lv.next.B.L) :
    jbad lv Φ = badX (fixT lv.B lv.regT).nodup
        (Φ.preimage (Sum.inr : (sft (fixT lv.B lv.regT)).L → lv.next.B.L)
          Sum.inr_injective.injOn) ∪
      (univ.filter fun r => ∃ k, (Sum.inl (r, k) : lv.next.B.L) ∈ Φ).image lv.wl := by
  set C := fixT lv.B lv.regT with hC
  set G : Finset (sft C).L := univ.filter fun s => ∃ r, (∃ k, Sum.inl (r, k) ∈ Φ) ∧
    ∃ i : Fin 7, s = gs C.prog (lv.wl r) (Sum.inr (false, i)) with hGdef
  have hphi : phiS C lv.wl Φ = Φ.preimage Sum.inr Sum.inr_injective.injOn ∪ G := by
    ext s
    unfold phiS
    simp only [mem_filter, mem_univ, true_and, mem_union, hGdef]
    exact or_congr_left Finset.mem_preimage.symm
  unfold jbad
  rw [hphi]
  refine bad_union_gad _ (fun x hx => ?_) (fun k hk => ?_) (fun j hj => ?_)
  · obtain ⟨r, hr, i, rfl⟩ := (mem_filter.mp hx).2
    exact ⟨lv.wl r, mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩, rfl⟩, _, rfl⟩
  · obtain ⟨r, -, hr⟩ := mem_image.mp hk
    obtain ⟨P1, P2, he, h1⟩ := firstOn_fixP (lv.mem_regT r) (hg.first r)
    have hn := k.nextUse_eq
    have ho := k.property.1
    have hnd := C.nodup
    change (fixP lv.regT lv.B.prog).map Prod.fst |>.Nodup at hnd
    change BitTower.nextUse (skel (fixP lv.regT lv.B.prog)) _ _ = _ at hn
    change _ ∈ BitTower.outs (skel (fixP lv.regT lv.B.prog)) _ at ho
    rw [he] at hn ho hnd
    exact nextUse_ne_of_firstOn hnd h1 ho (hn.trans (congrArg some hr.symm))
  · obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    refine ⟨univ.image fun i : Fin 7 => gs C.prog (lv.wl r) (Sum.inr (false, i)),
      fun x hx => ?_, ?_, fun x hx => ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _, r, (mem_filter.mp hr).2, i, rfl⟩
    · rw [card_image_of_injective _ fun i i' h => by simpa using gs_injective _ h]
      simp
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      exact ⟨_, rfl⟩

section Push

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

-- SKEL unit=g15.magic_rates size=L route=jbad_eq, expand over the register qubits, HasRepW
/-- **Lemma 15.7 for one level of a tower with magic states** (eqs. (15.91)-(15.96) with two
rates). If the fault-path operators of the next level are locally bounded with the rates
`(c, ω)` and `(1 + 4 c) ^ 810 ≤ 2`, the sum of the operators whose bad set contains `T` has norm
at most the product over `T` of the rates `(10484640 c ^ 2, (1 + ω) (1 + c) ^ 17
(1 + 10484640 c ^ 2) - 1)` of the level. -/
theorem norm_sum_superset_jbad_le (lv : JLevel A R) (hg : JGood A lv)
    {Wt : Finset lv.next.B.L → E} {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hsmall : (1 + 4 * c) ^ 810 ≤ 2) (hW : IsLocallyBounded Wt (rate2 lv.next c ω))
    (T : Finset lv.B.L) :
    ‖∑ Φ with T ⊆ jbad lv Φ, Wt Φ‖ ≤ ∏ l ∈ T, rate2 lv (cohS * c ^ 2)
      ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1) l := by
  sorry

/-- **The level weights of one level are locally bounded** with the rates of the level. -/
theorem isLocallyBounded_jbad (lv : JLevel A R) (hg : JGood A lv)
    {Wt : Finset lv.next.B.L → E} {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hsmall : (1 + 4 * c) ^ 810 ≤ 2) (hW : IsLocallyBounded Wt (rate2 lv.next c ω)) :
    IsLocallyBounded (fun Ω : Finset lv.B.L => ∑ Φ with jbad lv Φ = Ω, Wt Φ)
      (rate2 lv (cohS * c ^ 2) ((1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1)) :=
  NonMarkovianLevel.isLocallyBounded_levelWeight (bad := jbad lv) (AddMonoidHom.id E)
    (fun _ => le_rfl) (norm_sum_superset_jbad_le lv hg hc hω hsmall hW)

/-- **The fault-path operators of the level `n`, grouped by their bad set at the level `0`.** -/
noncomputable def jpush (M : MagicIn A R) (n : ℕ) (Wt : Finset (jlevel M n).B.L → E)
    (Ω : Finset (jlevel M 0).B.L) : E :=
  ∑ Φ with jbadTo M n Φ = Ω, Wt Φ

omit [NormedSpace ℝ E] in
/-- A sum over the fault paths of the level `n` whose bad set at the level `0` satisfies `P` is
the sum of the grouped operators over the sets satisfying `P`. -/
theorem sum_jpush (M : MagicIn A R) (n : ℕ) (Wt : Finset (jlevel M n).B.L → E)
    (P : Finset (jlevel M 0).B.L → Prop) [DecidablePred P] :
    ∑ Ω with P Ω, jpush M n Wt Ω = ∑ Φ with P (jbadTo M n Φ), Wt Φ := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ => P (jbadTo M n Φ))
    (t := univ.filter P) (g := jbadTo M n) (fun Φ hΦ => by simpa using hΦ)]
  refine sum_congr rfl fun Ω hΩ => ?_
  rw [jpush, filter_filter]
  refine sum_congr (ext fun Φ => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (mem_filter.mp hΩ).2, h⟩, fun h => h.2⟩

/-- **Lemma 15.7 for every level of a tower with magic states, concatenated.** If the
fault-path operators of the level `n` are locally bounded with the rates `(c, ω)` and `c` is at
most half the threshold `1 / 10484640`, the operators grouped at the level `0` are locally
bounded with the rates `(cAmp n c, wAmp n c ω)`. -/
theorem isLocallyBounded_jpush (M : MagicIn A R) :
    ∀ (n : ℕ) (Wt : Finset (jlevel M n).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω →
      cohS * c ≤ 1 / 2 → IsLocallyBounded Wt (rate2 (jlevel M n) c ω) →
        IsLocallyBounded (jpush M n Wt) (rate2 (jlevel M 0) (cAmp n c) (wAmp n c ω)) := by
  intro n
  induction n with
  | zero =>
    intro Wt c ω _ _ _ hW
    have h : jpush M 0 Wt = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h]
    exact hW
  | succ n ih =>
    intro Wt c ω hc hω hh hW
    have hS := cohS_pos
    have hc2 : c ≤ 1 / 10484640 := by
      rw [cohS_eq] at hh
      linarith
    have hstep := isLocallyBounded_jbad (jlevel M n) (jgood_level M n) hc hω
      (small_cohS hc hc2) hW
    have hh' : cohS * (cohS * c ^ 2) ≤ 1 / 2 := by
      have : cohS * (cohS * c ^ 2) = (cohS * c) ^ 2 := by ring
      rw [this]
      nlinarith [mul_nonneg hS.le hc]
    have hω' : 0 ≤ (1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) - 1 := by
      have : 1 ≤ (1 + ω) * (1 + c) ^ 17 * (1 + cohS * c ^ 2) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
          (one_le_pow₀ (by linarith))) (by nlinarith [sq_nonneg c])
      linarith
    have h := ih _ (by positivity) hω' hh' hstep
    have he : jpush M (n + 1) Wt =
        jpush M n (fun Ω => ∑ Φ with jbad (jlevel M n) Φ = Ω, Wt Φ) := by
      funext Ω
      exact sum_filter_comp_eq (jbad (jlevel M n)) (jbadTo M n) Wt Ω
    rw [he]
    exact h

end Push

end QHam

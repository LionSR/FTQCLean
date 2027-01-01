/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.PhaseCodeThreshold
import FTQCLean.FT.Hamiltonian.NonMarkovian.LevelReduction

/-!
# Coherent biased noise: the bad part of an extended rectangle of the phase code

Aliferis and Preskill (arXiv:0710.1301) prove a threshold for local stochastic biased noise with
the gates `CPHASE`, `P|+⟩`, `M_X`, and remark (p. 4) that "a more realistic Hamiltonian biased
noise model could also be analyzed" with the techniques of Terhal–Burkard and
Aliferis–Gottesman–Preskill. `FTQCLean.FT.Noise.BiasedNoise.PhaseCodeThreshold` proves the
stochastic one-level bound for the phase-code gadgets of Gottesman's Section 15.7.2: an extended
rectangle of `A` locations tolerating `t` phase faults is bad with probability at most
`C(A, t + 1) p_Z^{t+1} + A p_X` (`PhaseCodeThreshold.sum_isBad_le`). This file proves its coherent
analogue.

**The model.** Fault paths are typed, as in `PhaseCodeThreshold`: `Φ ⊆ L ⊕ L`, with `inl l` a
dephasing fault at `l` and `inr l` a fault of any other kind. The evolution of the extended
rectangle with its bath is `∑_Φ W_Φ`, and the fault-path operators are *locally bounded with the
biased rates* (`IsLocallyBounded W (biasedRate q_Z q_X)`): the sum of `W` over the fault paths
containing `S` has norm at most `q_Z^{#dephasing in S} q_X^{#other in S}`. This is the coherent
counterpart of the hypothesis `IsLocalStochastic w (biasedRate p_Z p_X)` of the stochastic bound,
and holds for the time-ordered product of location operators `V_l = G_l + D_l + O_l` with
`‖V_l‖ ≤ 1`, `‖D_l‖ ≤ q_Z`, `‖O_l‖ ≤ q_X` (`isLocallyBounded_pathOp`, eq. (15.61) with two kinds
of faults). By `FTQCLean.FT.Hamiltonian.NonMarkovian.BiasedHamiltonian`, Hamiltonian noise whose
coupling to the qubits of a `CZ`, wait or `Z`-rotation location is diagonal up to an off-diagonal
part `H_O` gives `D_l` of dephasing form and `‖O_l‖ ≤ T ‖H_O‖`; faults at `|+⟩` and `M_X` locations
are of dephasing form automatically.

## Main statements

* `BiasedCoherent.norm_sum_le_of_upward`: the amplitude bound of Claim 15.8 (eqs.
  (15.79)-(15.84)) with location-dependent rates: for an event `E` local to `C` and an
  upward-closed `U ⊇ E`, `‖∑_{Φ ∈ E} W_Φ‖ ≤ ∑_{Υ ⊆ C, U Υ} ∏_{x ∈ Υ} 2 p(x)`.
* `BiasedCoherent.norm_sum_isBad_le`: **the bad part of an extended rectangle** tolerating `t`
  phase faults, with `A` locations, has norm at most
  `(C(A, t + 1) (2 q_Z)^{t+1} + A (2 q_X)) ((1 + 2 q_Z) (1 + 2 q_X))^A`.
* `BiasedCoherent.norm_sum_isBad_le_of_mem_gateSet`: the same for every extended rectangle of the
  protocol with `A = exRecSize bp t`; with `bp = false` the gate set has no `CNOT` (the
  measurement-based `CNOT` of Figure 15.9), so it is the gate set of Aliferis–Preskill.
* `BiasedCoherent.isLocallyBounded_pathOp` (eq. (15.61) with two kinds of faults): the
  time-ordered products of location operators `V l = G l + D l + O l`, `‖V l‖ ≤ 1`,
  `‖D l‖ ≤ q_Z`, `‖O l‖ ≤ q_X`, are locally bounded with the biased rates; with it,
  `BiasedCoherent.norm_sum_isBad_pathOp_le` is the bound for such operators.

## Not proved here

* That the good part of the evolution (at most `t` dephasing faults, no other fault) gives the
  right decoded outcome in Hilbert space: `PhaseCodeThreshold` proves the gadget properties for
  phase-error patterns, and a Hilbert-space semantics of the gadgets is needed to apply them to
  coherent dephasing faults (expanded into `Z`-strings).
* The bound `‖∑_{Φ ⊇ S} W_Φ‖ ≤ (c₁ q_Z^{t+1} + c₂ q_X)^{|S|}` for sets of overlapping extended
  rectangles, and the threshold for the concatenated protocol.

See `docs/research/baths/biased-hamiltonian-plan.md`.
-/

open Finset PhaseCodeThreshold AmplitudeRep

namespace BiasedCoherent

section Weighted

variable {X : Type*} [Fintype X] [DecidableEq X] {E : Type*} [SeminormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **The amplitude bound with location-dependent rates** (Gottesman, Claim 15.8, eqs.
(15.79)-(15.84), with `∏_{x ∈ Υ} p x` in place of `q ^ |Υ|`). Let `W` be locally bounded with
nonnegative rates `p`, let the event `E` depend only on the faults in `C`, and let every fault path
in `E` satisfy the upward-closed condition `U`. Then the sum of `W` over `E` has norm at most the
sum of `∏_{x ∈ Υ} 2 p x` over the subsets `Υ` of `C` satisfying `U`. -/
theorem norm_sum_le_of_upward {W : Finset X → E} {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hW : IsLocallyBounded W p) {Ev U : Finset X → Prop} [DecidablePred Ev] [DecidablePred U]
    (C : Finset X) (hloc : ∀ Φ, Ev Φ ↔ Ev (Φ ∩ C)) (hEU : ∀ Ξ, Ev Ξ → U Ξ)
    (hU : ∀ Ξ Υ, Ξ ⊆ Υ → U Ξ → U Υ) :
    ‖∑ Φ with Ev Φ, W Φ‖ ≤ ∑ Υ ∈ C.powerset with U Υ, ∏ x ∈ Υ, 2 * p x := by
  set G : Finset X → ℝ := fun Φ => if Ev Φ then 1 else 0 with hGdef
  set a : Finset X → ℝ := fun Υ => ∑ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ with ha
  -- the indicator as a sum over the subsets of `Φ ∩ C`
  have hG : ∀ Φ, G Φ = ∑ Υ ∈ (Φ ∩ C).powerset, a Υ := fun Φ => by
    rw [ha, sum_powerset_moebius]
    simp only [hGdef, ← hloc Φ]
  have hsum : ∑ Φ with Ev Φ, W Φ = ∑ Υ ∈ C.powerset, a Υ • ∑ Φ with Υ ⊆ Φ, W Φ := by
    rw [sum_filter]
    have : ∀ Φ, (if Ev Φ then W Φ else 0) = G Φ • W Φ := fun Φ => by
      simp only [hGdef]; split_ifs <;> simp
    simp_rw [this, hG, sum_smul, smul_sum]
    refine (sum_comm' (s := univ) (t := fun Φ => (Φ ∩ C).powerset) (t' := C.powerset)
      (s' := fun Υ => univ.filter (Υ ⊆ ·)) (f := fun Φ Υ => a Υ • W Φ) ?_).trans ?_
    · intro Φ Υ
      simp only [mem_powerset, subset_inter_iff, mem_filter, mem_univ, true_and]
    · exact sum_congr rfl fun Υ _ => rfl
  -- `|a Υ| ≤ 2 ^ |Υ|`, and `a Υ = 0` unless `U Υ`
  have habs : ∀ Υ, |a Υ| ≤ #(Υ.powerset.filter Ev) := fun Υ => by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun Ξ _ => ?_
    simp only [hGdef, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    split_ifs <;> simp
  rw [hsum, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun Υ _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hprod : 0 ≤ ∏ x ∈ Υ, p x := prod_nonneg fun x _ => hp x
  have hW' : ‖∑ Φ with Υ ⊆ Φ, W Φ‖ ≤ ∏ x ∈ Υ, p x := hW Υ
  split_ifs with hUΥ
  · calc |a Υ| * ‖∑ Φ with Υ ⊆ Φ, W Φ‖ ≤ (2 ^ #Υ : ℝ) * ∏ x ∈ Υ, p x := by
          refine mul_le_mul ((habs Υ).trans ?_) hW' (norm_nonneg _) (by positivity)
          have := card_le_card (filter_subset Ev Υ.powerset)
          rw [card_powerset] at this
          exact_mod_cast this
      _ = ∏ x ∈ Υ, 2 * p x := by rw [prod_mul_distrib, prod_const]
  · have he : Υ.powerset.filter Ev = ∅ :=
      filter_false_of_mem fun Ξ hΞ hE => hUΥ (hU Ξ Υ (mem_powerset.mp hΞ) (hEU Ξ hE))
    have h0 : a Υ = 0 := by
      have := habs Υ
      rw [he, card_empty, Nat.cast_zero] at this
      exact abs_nonpos_iff.mp this
    rw [h0, abs_zero, zero_mul]

/-- **The supersets of a family of minimal sets.** The positive weight `∏_{x ∈ Υ} r x` summed
over the sets containing one of the sets of `F` is at most `∑_{M ∈ F} ∏_{x ∈ M} r x` times
`∏_x (1 + r x)`. -/
theorem sum_superset_family_le {r : X → ℝ} (hr : ∀ x, 0 ≤ r x) (F : Finset (Finset X)) :
    ∑ Υ ∈ (univ : Finset (Finset X)) with ∃ M ∈ F, M ⊆ Υ, ∏ x ∈ Υ, r x ≤
      (∑ M ∈ F, ∏ x ∈ M, r x) * ∏ x, (1 + r x) := by
  have hnn : ∀ Υ : Finset X, 0 ≤ ∏ x ∈ Υ, r x := fun Υ => prod_nonneg fun x _ => hr x
  -- a union bound over the minimal sets
  have hunion : ∑ Υ ∈ (univ : Finset (Finset X)) with ∃ M ∈ F, M ⊆ Υ, ∏ x ∈ Υ, r x ≤
      ∑ M ∈ F, ∑ Υ ∈ (univ : Finset (Finset X)) with M ⊆ Υ, ∏ x ∈ Υ, r x := by
    rw [sum_filter]
    calc ∑ Υ, (if ∃ M ∈ F, M ⊆ Υ then ∏ x ∈ Υ, r x else 0)
        ≤ ∑ Υ, ∑ M ∈ F, (if M ⊆ Υ then ∏ x ∈ Υ, r x else 0) := by
          refine sum_le_sum fun Υ _ => ?_
          split_ifs with h
          · obtain ⟨M, hM, hMΥ⟩ := h
            refine le_trans ?_ (single_le_sum (f := fun M => if M ⊆ Υ then ∏ x ∈ Υ, r x else 0)
              (fun M _ => by split_ifs <;> simp [hnn]) hM)
            simp [hMΥ]
          · exact sum_nonneg fun M _ => by split_ifs <;> simp [hnn]
      _ = ∑ M ∈ F, ∑ Υ ∈ (univ : Finset (Finset X)) with M ⊆ Υ, ∏ x ∈ Υ, r x := by
          rw [sum_comm]
          exact sum_congr rfl fun M _ => (sum_filter _ _).symm
  refine hunion.trans ?_
  rw [sum_mul]
  refine sum_le_sum fun M _ => ?_
  -- the supersets of `M` are `M ∪ T` with `T ⊆ Mᶜ`
  have hsup : ∑ Υ ∈ (univ : Finset (Finset X)) with M ⊆ Υ, ∏ x ∈ Υ, r x =
      (∏ x ∈ M, r x) * ∏ x ∈ Mᶜ, (1 + r x) := by
    rw [prod_one_add, mul_sum]
    refine sum_nbij' (fun Υ => Υ \ M) (fun T => M ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro Υ _
      simp only [mem_powerset]
      intro x hx
      simp_all [mem_compl]
    · intro T hT
      simp
    · intro Υ hΥ
      simp only [mem_filter, mem_univ, true_and] at hΥ
      exact union_sdiff_of_subset hΥ
    · intro T hT
      have hd : Disjoint M T := by
        rw [disjoint_left]
        intro x hxM hxT
        exact (mem_compl.mp ((mem_powerset.mp hT) hxT)) hxM
      exact union_sdiff_cancel_left hd
    · intro Υ hΥ
      simp only [mem_filter, mem_univ, true_and] at hΥ
      rw [← prod_union disjoint_sdiff, union_sdiff_of_subset hΥ]
  rw [hsup]
  refine mul_le_mul_of_nonneg_left ?_ (hnn M)
  have h1 : (1 : ℝ) ≤ ∏ x ∈ M, (1 + r x) := by
    exact one_le_prod₀ fun x _ => le_add_of_nonneg_right (hr x)
  rw [← prod_mul_prod_compl M (fun x => 1 + r x), mul_comm]
  exact le_mul_of_one_le_right (prod_nonneg fun x _ => by linarith [hr x]) h1

end Weighted

section ExRec

variable {L : Type*} [Fintype L] [DecidableEq L] {E : Type*} [SeminormedAddCommGroup E]
  [NormedSpace ℝ E]

omit [DecidableEq L] in
theorem prod_one_add_biasedRate (qZ qX : ℝ) :
    ∏ x : L ⊕ L, (1 + 2 * biasedRate qZ qX x) =
      ((1 + 2 * qZ) * (1 + 2 * qX)) ^ Fintype.card L := by
  rw [Fintype.prod_sum_type, mul_pow]
  simp [biasedRate]

/-- **The bad part of an extended rectangle under coherent biased noise**: the coherent analogue
of `PhaseCodeThreshold.sum_isBad_le`. If the extended rectangle tolerates `t` phase faults and
has `A` locations, and the fault-path operators are locally bounded with the rate `q_Z` for
dephasing faults and `q_X` for other faults, then the sum of the fault-path operators over the
bad fault paths has norm at most
`(C(A, t + 1) (2 q_Z)^{t+1} + A (2 q_X)) ((1 + 2 q_Z) (1 + 2 q_X))^A`. -/
theorem norm_sum_isBad_le {W : Finset (L ⊕ L) → E} {qZ qX : ℝ} (hZ : 0 ≤ qZ) (hX : 0 ≤ qX)
    (hW : IsLocallyBounded W (biasedRate qZ qX)) {Good : (L → Pat) → Prop} {t : ℕ}
    (hG : ∀ ρ, count ρ ≤ t → Good ρ) [DecidablePred (IsBad Good)] :
    ‖∑ Φ with IsBad Good Φ, W Φ‖ ≤
      (((Fintype.card L).choose (t + 1) : ℝ) * (2 * qZ) ^ (t + 1) +
        Fintype.card L * (2 * qX)) * ((1 + 2 * qZ) * (1 + 2 * qX)) ^ Fintype.card L := by
  classical
  have hp : ∀ x : L ⊕ L, 0 ≤ biasedRate qZ qX x := fun x => by
    cases x <;> simp [biasedRate, hZ, hX]
  have h1 := norm_sum_le_of_upward hp hW (Ev := IsBad Good)
    (U := fun Υ => ∃ M ∈ malFamily (L := L) t, M ⊆ Υ) univ (fun Φ => by rw [inter_univ])
    (fun Ξ h => exists_malFamily_subset hG h)
    (fun Ξ Υ h ⟨M, hM, hMΞ⟩ => ⟨M, hM, hMΞ.trans h⟩)
  rw [powerset_univ] at h1
  refine h1.trans ((sum_superset_family_le (fun x => by linarith [hp x]) _).trans ?_)
  have h2 : ∑ M ∈ malFamily (L := L) t, ∏ x ∈ M, 2 * biasedRate qZ qX x =
      ∑ M ∈ malFamily (L := L) t, ∏ x ∈ M, biasedRate (2 * qZ) (2 * qX) x := by
    refine sum_congr rfl fun M _ => prod_congr rfl fun x _ => ?_
    cases x <;> simp [biasedRate]
  rw [h2, prod_one_add_biasedRate]
  exact mul_le_mul_of_nonneg_right (sum_malFamily_le t (by linarith) (by linarith))
    (pow_nonneg (mul_nonneg (by linarith) (by linarith)) _)

/-- **Every extended rectangle of the phase-code protocol under coherent biased noise.** For
each extended rectangle `E` of the gate set (`bp = false`: no `CNOT`, the measurement-based
`CNOT` of Figure 15.9; this is the gate set `CPHASE`, `P|+⟩`, `M_X` of Aliferis–Preskill), and
every family of fault-path operators locally bounded with the biased rates, the bad part has
norm at most the bound of `norm_sum_isBad_le` with `A = exRecSize bp t`. -/
theorem norm_sum_isBad_le_of_mem_gateSet {bp : Bool} {t : ℕ} {qZ qX : ℝ} (hZ : 0 ≤ qZ)
    (hX : 0 ≤ qX) {Ex : ExRec} (hE : Ex ∈ ExRec.gateSet bp t)
    {W : Finset (Ex.Loc ⊕ Ex.Loc) → E} (hW : IsLocallyBounded W (biasedRate qZ qX))
    [DecidablePred (IsBad Ex.Good)] :
    ‖∑ Φ with IsBad Ex.Good Φ, W Φ‖ ≤
      (((exRecSize bp t).choose (t + 1) : ℝ) * (2 * qZ) ^ (t + 1) +
        exRecSize bp t * (2 * qX)) * ((1 + 2 * qZ) * (1 + 2 * qX)) ^ exRecSize bp t := by
  have hA := card_le_exRecSize hE
  refine (norm_sum_isBad_le hZ hX hW (ExRec.isFT_of_mem_gateSet hE)).trans ?_
  have h1 : (1 : ℝ) ≤ (1 + 2 * qZ) * (1 + 2 * qX) := by nlinarith
  gcongr

end ExRec

section TimeOrdered

/-! ### Local boundedness of the time-ordered product (eq. (15.61) with two kinds of faults) -/

variable {R : Type*} [NormedRing R] {L : Type*} [DecidableEq L]

/-- The factor of location `l` in the fault-path operator of `Φ`: the ideal part `G l`, the
dephasing part `D l` (for `inl l ∈ Φ`), the other part `O l` (for `inr l ∈ Φ`), or `0` if both. -/
def fac (G D O : L → R) (Φ : Finset (L ⊕ L)) (l : L) : R :=
  if Sum.inl l ∈ Φ then (if Sum.inr l ∈ Φ then 0 else D l) else
    (if Sum.inr l ∈ Φ then O l else G l)

/-- The fault-path operator: the product of the factors in the time order `ord`. -/
def pathOp (G D O : L → R) (ord : List L) (Φ : Finset (L ⊕ L)) : R :=
  (ord.map (fac G D O Φ)).prod

/-- The factor of the superset sum: `0`, `D l`, `O l`, or `V l = G l + D l + O l`. -/
def supFac (G D O : L → R) (S : Finset (L ⊕ L)) (l : L) : R :=
  if Sum.inl l ∈ S then (if Sum.inr l ∈ S then 0 else D l) else
    (if Sum.inr l ∈ S then O l else G l + D l + O l)

/-- The factor restricted to the fault paths containing `S` at `l`. -/
def facS (G D O : L → R) (S Φ : Finset (L ⊕ L)) (l : L) : R :=
  if (Sum.inl l ∈ S → Sum.inl l ∈ Φ) ∧ (Sum.inr l ∈ S → Sum.inr l ∈ Φ) then fac G D O Φ l else 0

/-- The sites of the locations of `ord`. -/
def sites (ord : List L) : Finset (L ⊕ L) := ord.toFinset.disjSum ord.toFinset

theorem facS_insert_of_ne (G D O : L → R) (S Φ : Finset (L ⊕ L)) {l l' : L} (h : l' ≠ l)
    (x : L ⊕ L) (hx : x = Sum.inl l ∨ x = Sum.inr l) :
    facS G D O S (insert x Φ) l' = facS G D O S Φ l' := by
  rcases hx with rfl | rfl <;> simp [facS, fac, h]

/-- The four fault-path choices at one location sum to the superset factor. -/
theorem facS_four (G D O : L → R) (S Φ : Finset (L ⊕ L)) (l : L) (h1 : Sum.inl l ∉ Φ)
    (h2 : Sum.inr l ∉ Φ) :
    facS G D O S Φ l + facS G D O S (insert (Sum.inr l) Φ) l +
      (facS G D O S (insert (Sum.inl l) Φ) l +
        facS G D O S (insert (Sum.inl l) (insert (Sum.inr l) Φ)) l) = supFac G D O S l := by
  by_cases a : Sum.inl l ∈ S <;> by_cases b : Sum.inr l ∈ S <;>
    simp [facS, fac, supFac, h1, h2, a, b, add_right_comm]

/-- **The superset sums factor** over the locations of a duplicate-free time order. -/
theorem sum_prod_facS (G D O : L → R) (S : Finset (L ⊕ L)) :
    ∀ ord : List L, ord.Nodup →
      ∑ Φ ∈ (sites ord).powerset, (ord.map (facS G D O S Φ)).prod =
        (ord.map (supFac G D O S)).prod
  | [], _ => by simp [sites]
  | l :: rest, hnd => by
    have hl : l ∉ rest := (List.nodup_cons.mp hnd).1
    have ih := sum_prod_facS G D O S rest (List.nodup_cons.mp hnd).2
    have hsites : sites (l :: rest) = insert (Sum.inl l) (insert (Sum.inr l) (sites rest)) := by
      ext x
      rcases x with x | x <;> simp [sites, eq_comm]
    have h1 : Sum.inl l ∉ insert (Sum.inr l) (sites rest) := by simp [sites, hl]
    have h2 : Sum.inr l ∉ sites rest := by simp [sites, hl]
    have hrest : ∀ Φ ⊆ sites rest, ∀ x, (x = Sum.inl l ∨ x = Sum.inr l) →
        (rest.map (facS G D O S (insert x Φ))).prod = (rest.map (facS G D O S Φ)).prod := by
      intro Φ _ x hx
      congr 1
      refine List.map_congr_left fun l' hl' => facS_insert_of_ne G D O S Φ ?_ x hx
      rintro rfl; exact hl hl'
    rw [hsites, sum_powerset_insert h1, sum_powerset_insert h2, sum_powerset_insert h2,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    simp only [List.map_cons, List.prod_cons]
    have hstep : ∀ Φ ∈ (sites rest).powerset,
        facS G D O S Φ l * (rest.map (facS G D O S Φ)).prod +
          facS G D O S (insert (Sum.inr l) Φ) l *
            (rest.map (facS G D O S (insert (Sum.inr l) Φ))).prod +
          (facS G D O S (insert (Sum.inl l) Φ) l *
              (rest.map (facS G D O S (insert (Sum.inl l) Φ))).prod +
            facS G D O S (insert (Sum.inl l) (insert (Sum.inr l) Φ)) l *
              (rest.map (facS G D O S (insert (Sum.inl l) (insert (Sum.inr l) Φ)))).prod) =
          supFac G D O S l * (rest.map (facS G D O S Φ)).prod := by
      intro Φ hΦ
      have hΦ' := mem_powerset.mp hΦ
      have hin1 : Sum.inl l ∉ Φ := fun h => hl (by simpa [sites] using hΦ' h)
      have hin2 : Sum.inr l ∉ Φ := fun h => hl (by simpa [sites] using hΦ' h)
      rw [hrest Φ hΦ' _ (Or.inr rfl), hrest Φ hΦ' _ (Or.inl rfl),
        ← facS_four G D O S Φ l hin1 hin2]
      have : (rest.map (facS G D O S (insert (Sum.inl l) (insert (Sum.inr l) Φ)))).prod =
          (rest.map (facS G D O S Φ)).prod := by
        congr 1
        refine List.map_congr_left fun l' hl' => ?_
        have hne : l' ≠ l := by rintro rfl; exact hl hl'
        rw [facS_insert_of_ne G D O S _ hne _ (Or.inl rfl),
          facS_insert_of_ne G D O S _ hne _ (Or.inr rfl)]
      rw [this]
      noncomm_ring
    rw [sum_congr rfl hstep, ← mul_sum, ih]

/-- **Two-type local boundedness of the time-ordered product** (eq. (15.61) with dephasing and
other faults). Let the time order `ord` list every location once, and let each location act as
`V l = G l + D l + O l` with `‖V l‖ ≤ 1`, `‖D l‖ ≤ q_Z`, `‖O l‖ ≤ q_X`. Then the fault-path
operators are locally bounded with the biased rates. -/
theorem isLocallyBounded_pathOp [NormOneClass R] [Fintype L] {G D O : L → R} {qZ qX : ℝ}
    (hZ : 0 ≤ qZ) (hX : 0 ≤ qX) (hV : ∀ l, ‖G l + D l + O l‖ ≤ 1) (hD : ∀ l, ‖D l‖ ≤ qZ)
    (hO : ∀ l, ‖O l‖ ≤ qX) {ord : List L} (hnd : ord.Nodup) (hall : ∀ l, l ∈ ord) :
    IsLocallyBounded (pathOp G D O ord) (biasedRate qZ qX) := by
  intro S
  have hsites : sites ord = univ := by
    ext x; rcases x with x | x <;> simp [sites, hall]
  -- the superset sum is the product of the superset factors
  have hsum : ∑ Φ with S ⊆ Φ, pathOp G D O ord Φ = (ord.map (supFac G D O S)).prod := by
    rw [← sum_prod_facS G D O S ord hnd, hsites, powerset_univ, sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    by_cases hS : S ⊆ Φ
    · simp only [hS, ↓reduceIte, pathOp]
      congr 1
      refine List.map_congr_left fun l _ => ?_
      have hc : (Sum.inl l ∈ S → Sum.inl l ∈ Φ) ∧ (Sum.inr l ∈ S → Sum.inr l ∈ Φ) :=
        ⟨fun h => hS h, fun h => hS h⟩
      unfold facS
      split_ifs
      rfl
    · simp only [hS, ↓reduceIte]
      obtain ⟨x, hxS, hxΦ⟩ := not_subset.mp hS
      have hl : (match x with | Sum.inl l => l | Sum.inr l => l) ∈ ord := hall _
      symm
      refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hl, ?_⟩)
      rcases x with l | l <;> simp [facS, hxS, hxΦ]
  rw [hsum]
  -- the norm bound, location by location
  have hloc : ∀ l, ‖supFac G D O S l‖ ≤
      (if Sum.inl l ∈ S then qZ else 1) * (if Sum.inr l ∈ S then qX else 1) := by
    intro l
    by_cases a : Sum.inl l ∈ S <;> by_cases b : Sum.inr l ∈ S <;>
      simp [supFac, a, b, hD l, hO l, hV l, mul_nonneg hZ hX]
  have hprod : ∏ x ∈ S, biasedRate qZ qX x =
      ∏ l, (if Sum.inl l ∈ S then qZ else 1) * (if Sum.inr l ∈ S then qX else 1) := by
    rw [← prod_ite_mem_eq, Fintype.prod_sum_type, ← prod_mul_distrib]
    simp [biasedRate]
  have htof : ord.toFinset = univ := eq_univ_of_forall fun l => List.mem_toFinset.mpr (hall l)
  rw [hprod]
  refine (List.norm_prod_le _).trans ?_
  rw [List.map_map, ← List.prod_toFinset _ hnd, htof]
  exact prod_le_prod₀ (fun l _ => norm_nonneg _) fun l _ => hloc l

/-- **The bad part of an extended rectangle of the protocol, for time-ordered location operators
with dephasing and other faults.** Each location of an extended rectangle `E` of the gate set
acts as `V l = G l + D l + O l` with `‖V l‖ ≤ 1`, `‖D l‖ ≤ q_Z`, `‖O l‖ ≤ q_X`, in the time
order `ord`; then the sum of the time-ordered fault-path operators over the bad fault paths has
norm at most `(C(A, t + 1) (2 q_Z)^{t+1} + A (2 q_X)) ((1 + 2 q_Z) (1 + 2 q_X))^A` with
`A = exRecSize bp t`. -/
theorem norm_sum_isBad_pathOp_le [NormedAlgebra ℝ R] [NormOneClass R] {bp : Bool} {t : ℕ}
    {qZ qX : ℝ} (hZ : 0 ≤ qZ) (hX : 0 ≤ qX) {Ex : ExRec} (hE : Ex ∈ ExRec.gateSet bp t)
    {G D O : Ex.Loc → R} (hV : ∀ l, ‖G l + D l + O l‖ ≤ 1)
    (hD : ∀ l, ‖D l‖ ≤ qZ) (hO : ∀ l, ‖O l‖ ≤ qX) {ord : List Ex.Loc} (hnd : ord.Nodup)
    (hall : ∀ l, l ∈ ord) [DecidablePred (IsBad Ex.Good)] :
    ‖∑ Φ with IsBad Ex.Good Φ, pathOp G D O ord Φ‖ ≤
      (((exRecSize bp t).choose (t + 1) : ℝ) * (2 * qZ) ^ (t + 1) +
        exRecSize bp t * (2 * qX)) * ((1 + 2 * qZ) * (1 + 2 * qX)) ^ exRecSize bp t :=
  norm_sum_isBad_le_of_mem_gateSet hZ hX hE
    (isLocallyBounded_pathOp hZ hX hV hD hO hnd hall)

end TimeOrdered

end BiasedCoherent

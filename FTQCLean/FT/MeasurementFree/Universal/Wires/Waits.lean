/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.CliffordT
import FTQCLean.FT.MeasurementFree.Universal.Magic.Sim
import FTQCLean.FT.MeasurementFree.Universal.Wires.Waiting
import FTQCLean.FT.Tower.Coherent.Reduction

/-!
# Waiting wires of a circuit without measurement (Sections 15.3.1, 15.4.3)

Gottesman, Section 10.1.3: a qubit that waits is a location of the circuit and suffers noise as the
others do. A circuit with classical wires is given as a list of locations. When it is run in time
steps, a wire waits in every time step in which no location acts on it. This file inserts such
waits: `wt j s = some w` says that the wire `w` waits once more before the location `j`, which acts
on `w`.

A wait without fault changes nothing: it is the identity on a qubit, and on a bit it only destroys
the coherences between the values of the bit, which the location `j` does as well. A faulty wait
counts as a fault of the location `j`. So the circuit with waits simulates the circuit, for
stochastic noise and for noise that is only close to the ideal circuit in norm.

## Main definitions

* `MFGad.LvlT.waited X K wt`: the circuit `X` with at most `K` waits before every location.

## Main statements

* `MFGad.LvlT.exists_sim_waited`, `MFGad.LvlT.cohReduces_waited`: the circuit with waits
  simulates the circuit.
* `MFGad.LvlT.ideal_waited`: both have the same ideal outcome distribution.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 10.1.3, 15.3.1, 15.4.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

open WLoc

/-! ### A location after waits of its wires -/

section Seg

variable {W : Type} [DecidableEq W] (bit : W → Bool) (K : ℕ) (wt : ℕ → Option W) (k : WLoc W)

/-- **The waits before the location `k`, then `k`**: the wire `w` waits at the step `s < K` if
`wt s = some w`; nothing happens at the steps `s < K` with `wt s = none`. The wire `(w, ())` is the
wire `w`. -/
noncomputable def waitSeg (s : ℕ) : WLoc (W × Unit) :=
  if s < K then (wt s).elim (.idle ∅) fun w => wait (fun p : W × Unit => bit p.1) (w, ())
  else k.map (Function.Embedding.sectL W ())

variable {bit K wt k}

/-- The wires of the waits before `k` and of `k` are wires of `k`. -/
theorem fst_mem_supp_of_mem_waitSeg (hwt : ∀ s w, wt s = some w → w ∈ k.supp) {s : ℕ}
    {x : W × Unit} (hx : x ∈ (waitSeg bit K wt k s).supp) : x.1 ∈ k.supp := by
  rw [waitSeg] at hx
  split_ifs at hx with h
  · cases hw : wt s with
    | none => simp [hw, WLoc.supp] at hx
    | some w =>
      rw [hw, Option.elim_some, supp_wait, mem_singleton] at hx
      subst hx
      exact hwt s w hw
  · rw [WLoc.supp_map] at hx
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
    exact hw

/-- The waits before `k` and `k` act on at most as many wires as `k`, or on one. -/
theorem card_supp_waitSeg_le (s : ℕ) :
    (waitSeg bit K wt k s).supp.card ≤ max k.supp.card 1 := by
  rw [waitSeg]
  split_ifs
  · cases wt s with
    | none => exact Nat.zero_le _
    | some w =>
      rw [Option.elim_some, supp_wait, card_singleton]
      exact le_max_right _ _
  · rw [WLoc.supp_map, card_map]
    exact le_max_left _ _

/-- A bit that is touched by a wait before `k` waits as a bit. -/
theorem waitSeg_eq_hold {s : ℕ} (hs : s < K) {c : W} (hc : bit c = true)
    (h : (c, ()) ∈ (waitSeg bit K wt k s).supp) : ∃ S, waitSeg bit K wt k s = .hold S := by
  rw [waitSeg, ite_eq_left hs] at h ⊢
  cases hw : wt s with
  | none => simp [hw, WLoc.supp] at h
  | some w =>
    rw [hw, Option.elim_some, supp_wait, mem_singleton] at h
    rw [Option.elim_some, ← h]
    exact ⟨_, wait_eq_hold hc⟩

variable [Fintype W]

/-- The waits before `k` and `k` have gadgets. -/
theorem waitSeg_mem_mfDomT (hk : k ∈ mfDomT bit) (s : ℕ) :
    waitSeg bit K wt k s ∈ mfDomT fun p : W × Unit => bit p.1 := by
  rw [waitSeg]
  split_ifs
  · cases wt s with
    | none => exact idle_empty_mem_mfDomT _
    | some w => exact mem_mfDomT_of_mem_mfDom (wait_mem_mfDom _ _)
  · exact map_mem_mfDomT _ (fun _ => rfl) hk

/-- Of the waits before `k` and `k`, only `k` can be the preparation of a magic state. -/
theorem waitSeg_mem_tFr_iff (hk : k ∈ mfDomT bit) (s : ℕ) :
    waitSeg bit K wt k s ∈ (tFr : Set (WLoc (W × Unit))) ↔
      ¬s < K ∧ k ∈ (tFr : Set (WLoc W)) := by
  rw [waitSeg]
  split_ifs with h
  · refine iff_of_false ?_ fun h' => h'.1 h
    cases wt s with
    | none => exact fun ⟨_, ha⟩ => nomatch ha
    | some w =>
      rw [Option.elim_some]
      exact wait_notMem_tFr _ _
  · refine ⟨fun h' => ⟨h, ?_⟩, ?_⟩
    · by_contra hf
      exact map_notMem_tFr _ hk hf h'
    · rintro ⟨-, a, rfl⟩
      rw [map_prepT]
      exact prepT_mem_tFr _

/-- **Waits without fault before a location without fault**: every product of their operators is a
multiple of an operator of the location. -/
theorem exists_sum_liftI_waitSeg (hk : k.Ok bit) (hwt : ∀ s w, wt s = some w → w ∈ k.supp)
    {Y : ℕ → Matrix (W × Unit → F2) (W × Unit → F2) ℂ}
    (hY : ∀ s < K + 1, Y s ∈ Set.range (waitSeg bit K wt k s).fam.op) :
    ∃ R : k.fam.idx → Matrix (W × Unit → F2) (W × Unit → F2) ℂ,
      (∀ a, Matrix.IsSupportedOn (X := fun _ : W × Unit => F2) (R a)
        (univ.filter fun x : W × Unit => x.2 ≠ ())) ∧
      prodUpTo Y (K + 1) = ∑ a, liftI (fun w : W => (w, ())) (k.fam.op a) * R a := by
  classical
  -- the product of the waits is diagonal and reads the bits of `k`
  have hd : ∀ l ≤ K, ∃ d : (W × Unit → F2) → ℂ, prodUpTo Y l = diagonal d ∧
      ∀ x x', (∀ w ∈ k.supp, bit w = true → x (w, ()) = x' (w, ())) → d x = d x' := by
    intro l
    induction l with
    | zero => exact fun _ => ⟨fun _ => 1, (prodUpTo_zero Y).trans diagonal_one.symm,
        fun _ _ _ => rfl⟩
    | succ l ih =>
      intro hl
      obtain ⟨d, h1, h2⟩ := ih (by omega)
      obtain ⟨a, ha⟩ := hY l (by omega)
      obtain ⟨d', h3, h4⟩ : ∃ d' : (W × Unit → F2) → ℂ, Y l = diagonal d' ∧
          ∀ x x', (∀ w ∈ k.supp, bit w = true → x (w, ()) = x' (w, ())) → d' x = d' x' := by
        rw [← ha]
        clear ha
        revert a
        rw [waitSeg, ite_eq_left (by omega)]
        cases hw : wt l with
        | none =>
          exact fun a => ⟨fun _ => 1,
            (Matrix.one_mul _).trans ((projOn_empty a).trans diagonal_one.symm),
            fun _ _ _ => rfl⟩
        | some w =>
          intro a
          obtain ⟨d', h3, h4⟩ :=
            (isWait_wait (fun p : W × Unit => bit p.1) (w, ())).exists_diagonal a
          refine ⟨d', h3, fun x x' h => h4 x x' fun p hp hb => ?_⟩
          rw [supp_wait, mem_singleton] at hp
          subst hp
          exact h w (hwt l w hw) hb
      refine ⟨fun x => d' x * d x, ?_, fun x x' h =>
        congrArg₂ (· * ·) (h4 x x' h) (h2 x x' h)⟩
      rw [prodUpTo_succ, h1, h3, diagonal_mul_diagonal]
  obtain ⟨d, h1, h2⟩ := hd K le_rfl
  obtain ⟨a, ha⟩ : ∃ a, Y K = liftI (fun w : W => (w, ())) (k.fam.op a) := by
    obtain ⟨b, hb⟩ := hY K (Nat.lt_succ_self K)
    revert b
    rw [waitSeg, ite_eq_right (lt_irrefl K)]
    intro b hb
    obtain ⟨a, ha⟩ := exists_fam_map_eq (Function.Embedding.sectL W ()) k b
    exact ⟨a, hb.symm.trans ha⟩
  obtain ⟨v, hv⟩ := exists_bits_eq hk a
  refine ⟨fun b => if b = a then d (fun p => v p.1) • 1 else 0, fun b => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact (isSupportedOn_one _).smul _
    · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  · refine Eq.trans ?_ (sum_eq_single a (fun b _ hb => by
      simp only [ite_eq_right hb, Matrix.mul_zero]) fun h => absurd (mem_univ a) h).symm
    simp only [↓reduceIte]
    rw [prodUpTo_succ, h1, ha, Matrix.mul_smul, Matrix.mul_one]
    ext y x
    rw [mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
    by_cases h0 : liftI (fun w : W => (w, ())) (k.fam.op a) y x = 0
    · rw [h0, mul_zero, mul_zero]
    · refine congrArg (· * _) (h2 _ _ fun w hw hb => ?_)
      refine hv (fun w => x (w, ())) (fun w => y (w, ())) (fun h => h0 ?_) w hw hb
      rw [liftI, of_apply]
      split_ifs
      · exact h
      · rfl

end Seg

/-! ### The circuit with waits -/

variable {Out : Type} [Fintype Out] [DecidableEq Out] (X : LvlT Out) (K : ℕ)
  (wt : Fin (X.n + 2) → ℕ → Option X.W)
  (hwt : ∀ j s w, wt j s = some w → w ∈ X.Ws.supp j)

/-- Every copy of the circuit with waits writes onto a fresh bit. -/
theorem LvlT.waited_fresh (p : Fin (slotN X.n (K + 1) + 2)) (q c : X.W × Unit)
    (h : slotKind (fun j => waitSeg X.Ws.bit K (wt j) (X.Ws.kind j)) p = WLoc.copy q c) :
    FreshAt (slotKind (K := K + 1) fun j => waitSeg X.Ws.bit K (wt j) (X.Ws.kind j)) p.val c := by
  obtain ⟨⟨j, s⟩, rfl⟩ := (slotIx X.n (K + 1)).surjective p
  rw [slotKind_slotIx] at h
  have hsK : ¬s.val < K := by
    intro hs
    rw [waitSeg, ite_eq_left hs] at h
    cases hw : wt j s with
    | none => simp [hw] at h
    | some w =>
      rw [hw, Option.elim_some, wait] at h
      split_ifs at h
  rw [waitSeg, ite_eq_right hsK] at h
  obtain ⟨q₀, c₀, hk, rfl⟩ := WLoc.eq_copy_of_map_eq_copy _ h
  obtain ⟨i, hi, hr, hm⟩ := X.Ws.fresh j q₀ c₀ hk
  have hbc : X.Ws.bit c₀ = true := by
    have := X.Ws.ok j
    rw [hk] at this
    exact this.2
  refine ⟨slotIx X.n (K + 1) (i, Fin.last K), ?_, ?_, fun l hl1 hl2 => ?_⟩
  · rw [← Fin.lt_def, slotIx_lt_iff]
    exact Or.inl hi
  · rw [slotKind_slotIx, waitSeg, ite_eq_right (show ¬(Fin.last K).val < K from lt_irrefl K), hr]
    rfl
  · obtain ⟨⟨j', s'⟩, rfl⟩ := (slotIx X.n (K + 1)).surjective l
    rw [← Fin.lt_def, slotIx_lt_iff] at hl1 hl2
    have h1 := s.isLt
    have h2 := s'.isLt
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_last] at hl1 hl2
    rw [slotKind_slotIx]
    intro hc
    by_cases hs' : s'.val < K
    · exact waitSeg_eq_hold hs' hbc hc
    · rw [waitSeg, ite_eq_right hs'] at hc ⊢
      rw [WLoc.supp_map] at hc
      obtain ⟨w, hw, hwc⟩ := mem_map.1 hc
      obtain rfl : w = c₀ := congrArg Prod.fst hwc
      obtain ⟨S, hS⟩ := hm j' (by omega) (by omega) hw
      rw [hS]
      exact ⟨_, rfl⟩

/-- **The circuit `X` with waits**, at most `K` before every location. The wire `(w, ())` is the
wire `w` of `X`. -/
noncomputable def LvlT.waited : LvlT Out where
  W := X.W × Unit
  n := slotN X.n (K + 1)
  Ws :=
    { bit := fun p => X.Ws.bit p.1
      kind := slotKind fun j => waitSeg X.Ws.bit K (wt j) (X.Ws.kind j)
      ok := fun _ => ok_of_mem_mfDomT (waitSeg_mem_mfDomT (X.hdom _) _)
      fresh := X.waited_fresh K wt
      input := ancInput () X.Ws.input
      input_norm := ancInput_norm () X.Ws.input_norm
      read := fun σ => X.Ws.read fun w => σ (w, ()) }
  hdom _ := waitSeg_mem_mfDomT (X.hdom _) _

/-- The locations of the circuit with waits. -/
theorem LvlT.kind_waited (j : Fin (X.n + 2)) (s : Fin (K + 1)) :
    (X.waited K wt).Ws.kind (slotIx X.n (K + 1) (j, s)) =
      waitSeg X.Ws.bit K (wt j) (X.Ws.kind j) s :=
  slotKind_slotIx (fun j => waitSeg X.Ws.bit K (wt j) (X.Ws.kind j)) j s

/-- The preparations of magic states of the circuit with waits are those of the circuit. -/
theorem LvlT.isT_waited (j : Fin (X.n + 2)) (s : Fin (K + 1)) :
    (X.waited K wt).isT (slotIx X.n (K + 1) (j, s)) = (decide (¬s.val < K) && X.isT j) := by
  rw [Bool.eq_iff_iff]
  simp only [LvlT.isT, Bool.and_eq_true, decide_eq_true_eq]
  rw [X.kind_waited K wt]
  exact waitSeg_mem_tFr_iff (X.hdom j) s

/-- The locations of the circuit with waits act on at most as many wires as those of the circuit,
or on one. -/
theorem LvlT.card_supp_waited_le {m : ℕ} (hm : ∀ j, (X.Ws.supp j).card ≤ m)
    (p : Fin ((X.waited K wt).n + 2)) : ((X.waited K wt).Ws.supp p).card ≤ max m 1 :=
  (card_supp_waitSeg_le _).trans (max_le_max_right _ (hm _))

/-- The outcome depends on the same types of wires. -/
theorem LvlT.waited_readsOn {R : Bool → Prop} (hb : X.Ws.ReadsOn R) :
    (X.waited K wt).Ws.ReadsOn R := fun _ _ h => hb _ _ fun w hw => h (w, ()) hw

/-- **The bad locations of a fault path of the circuit with waits**: a location is bad if it or a
wait before it is faulty. -/
noncomputable def LvlT.waitBad (Φ : Finset (Fin (slotN X.n (K + 1) + 2))) :
    Finset (Fin (X.n + 2)) :=
  univ.filter fun j => ∃ s, slotIx X.n (K + 1) (j, s) ∈ Φ

include hwt in
/-- **The circuit with waits simulates the circuit** (Gottesman, Sections 10.1.3, 15.3.1): every
realization with block-local faults confined to `Φ` and coherently ideal locations elsewhere has
the outcome distribution of such a realization of the circuit, a location being faulty if it or a
wait before it is. -/
theorem LvlT.exists_sim_waited {Φ : Finset (Fin (slotN X.n (K + 1) + 2))}
    (r : (X.waited K wt).Ws.noisy.Real Φ) :
    ∃ r₀ : X.Ws.noisy.Real (X.waitBad K Φ), X.Ws.noisy.out r₀ = (X.waited K wt).Ws.noisy.out r := by
  refine exists_cohReal_merge X.Ws.circuit X.Ws.supp (X.waited K wt).Ws () rfl (fun _ => rfl)
    (fun j s x hx => ?_) Φ (X.waitBad K Φ) (fun j hj Y hY => ?_) r
  · change x ∈ ((X.waited K wt).Ws.kind _).supp at hx
    rw [X.kind_waited K wt] at hx
    exact fst_mem_supp_of_mem_waitSeg (hwt j) hx
  · refine exists_sum_liftI_waitSeg (X.Ws.ok j) (hwt j) fun s hs => ?_
    have h := hY ⟨s, hs⟩
    rwa [X.kind_waited K wt, locSet, ite_eq_right fun h =>
      hj (mem_filter.2 ⟨mem_univ _, _, h⟩)] at h

include hwt in
/-- **The waits do not change the ideal outcome distribution.** -/
theorem LvlT.ideal_waited : (X.waited K wt).Ws.circuit.ideal = X.Ws.circuit.ideal := by
  obtain ⟨r⟩ := (X.waited K wt).Ws.nonempty_real
  obtain ⟨r₀, h⟩ := X.exists_sim_waited K wt hwt r
  have h0 : X.waitBad K ∅ = ∅ := by simp [waitBad]
  exact ((X.waited K wt).Ws.noisy.out_empty r).symm.trans
    (h.symm.trans (X.Ws.noisy.out_eq_ideal r₀ h0))

/-! ### The rates -/

/-- **The two rates of a circuit whose locations are preceded by `K` waits**: `b` is `true` for the
preparations of magic states. -/
def waitStep (K : ℕ) (r : Bool → ℝ) (b : Bool) : ℝ :=
  (1 + r false) ^ K * (1 + r b) - 1

/-- The waits preserve nonnegative rates. -/
theorem waitStep_nonneg (K : ℕ) {r : Bool → ℝ} (hr : ∀ b, 0 ≤ r b) (b : Bool) :
    0 ≤ waitStep K r b :=
  sub_nonneg.2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [hr false]))
    (by linarith [hr b]))

/-- **The locations of `I` with the waits before them.** -/
noncomputable def LvlT.waitedSet (I : Finset (Fin (X.n + 2))) :
    Finset (Fin ((X.waited K wt).n + 2)) :=
  univ.filter fun x => ((slotIx X.n (K + 1)).symm x).1 ∈ I

theorem LvlT.mem_waitedSet {I : Finset (Fin (X.n + 2))} {j : Fin (X.n + 2)} {s : Fin (K + 1)} :
    slotIx X.n (K + 1) (j, s) ∈ X.waitedSet K wt I ↔ j ∈ I := by
  refine (mem_filter_univ (p := fun x => ((slotIx X.n (K + 1)).symm x).1 ∈ I)
    (slotIx X.n (K + 1) (j, s))).trans ?_
  rw [Equiv.symm_apply_apply]

include hwt in
/-- **The waits as a reduction of noise close to the ideal circuit**, for any rates `ρ` of the
locations: a location fails if it or one of the `K` waits before it is faulty. -/
theorem LvlT.cohReduces_waited_of_rates (I : Finset (Fin (X.n + 2)))
    {ρ : Fin ((X.waited K wt).n + 2) → ℝ} (hρ : ∀ x, 0 ≤ ρ x) :
    CohReduces (X.waited K wt).Ws.noisy X.Ws.noisy (X.waitedSet K wt I) I ρ
      fun j => (∏ s : Fin (K + 1), (1 + ρ (slotIx X.n (K + 1) (j, s)))) - 1 := by
  classical
  have hinj : ∀ j, Function.Injective fun s => slotIx X.n (K + 1) (j, s) := fun j s s' h =>
    (Prod.ext_iff.1 ((slotIx X.n (K + 1)).injective h)).2
  refine cohReduces_of_disjoint (X.waitBad K) (fun r => X.exists_sim_waited K wt hwt r)
    hρ (fun j => univ.image fun s => slotIx X.n (K + 1) (j, s))
    (fun j j' hne => disjoint_left.2 fun x hx hx' => ?_) (fun j => ?_) fun j hj =>
      disjoint_left.2 fun x hx hx' => ?_
  · obtain ⟨s, -, rfl⟩ := mem_image.1 hx
    obtain ⟨s', -, hs'⟩ := mem_image.1 hx'
    exact hne (congrArg Prod.fst ((slotIx X.n (K + 1)).injective hs')).symm
  · refine ((AmplitudeRep.hasRepW_exists hρ (univ.image fun s =>
      slotIx X.n (K + 1) (j, s))).mono subset_rfl (le_of_eq ?_)).congr fun Φ => ?_
    · exact congrArg (· - 1) (prod_image fun s _ s' _ h => hinj j h)
    · have h : (∃ l ∈ univ.image fun s => slotIx X.n (K + 1) (j, s), l ∈ Φ) ↔
          j ∈ X.waitBad K Φ := by
        simp only [mem_image, mem_univ, true_and, exists_exists_eq_and, waitBad, mem_filter]
        exact Iff.rfl
      by_cases hj : j ∈ X.waitBad K Φ
      · exact (ite_eq_left (h.2 hj)).trans (ite_eq_left hj).symm
      · exact (ite_eq_right (mt h.1 hj)).trans (ite_eq_right hj).symm
  · obtain ⟨s, -, rfl⟩ := mem_image.1 hx
    exact hj ((X.mem_waitedSet K wt).1 hx')

include hwt in
/-- **The waits as a reduction of noise close to the ideal circuit** (Gottesman, Sections 10.1.3,
15.8.3): a location fails if it or one of the `K` waits before it is faulty. -/
theorem LvlT.cohReduces_waited (I : Finset (Fin (X.n + 2))) {r : Bool → ℝ} (hr : ∀ b, 0 ≤ r b) :
    CohReduces (X.waited K wt).Ws.noisy X.Ws.noisy (X.waitedSet K wt I) I
      (fun x => r ((X.waited K wt).isT x)) fun j => waitStep K r (X.isT j) := by
  have h : (fun j => (∏ s : Fin (K + 1),
      (1 + r ((X.waited K wt).isT (slotIx X.n (K + 1) (j, s))))) - 1) =
        fun j => waitStep K r (X.isT j) := by
    funext j
    rw [Fin.prod_univ_castSucc, waitStep]
    refine congrArg (· - 1) (congrArg₂ _ ?_ ?_)
    · rw [prod_congr rfl fun s _ => by
        rw [X.isT_waited K wt j s.castSucc, Fin.val_castSucc, decide_eq_false (not_not.2 s.isLt),
          Bool.false_and], prod_const, card_univ, Fintype.card_fin]
    · rw [X.isT_waited K wt j (Fin.last K), Fin.val_last, decide_eq_true (lt_irrefl K),
        Bool.true_and]
  exact h ▸ X.cohReduces_waited_of_rates K wt hwt I fun x => hr _

end MFGad

end HilbertMB

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.CompiledDistilled
import FTQCLean.FT.Tower.Magic.DistilledOutput

/-!
# The output of a Clifford + `T` circuit with magic states distilled in the tower

`MagicRealize.circ` runs a word of Hadamard, `T`, `T†` and controlled-NOT gates with one magic state
for each `T` and `T†`, and measures the register. Here the register is not measured. It is the
output, for use in another computation.

## Main statements

* `CDist.wordConsumer`: the word as a circuit with magic qubits and outputs
  (`DistillTower.Consumer`). The register starts in `|0…0⟩`.
* `CDist.ideal_word`: on perfect magic states the output is `U |0…0⟩` for every record, `U` the
  matrix of the word. No correction is left, because every injection is corrected at once.
* `CDist.word_out` (**the output of the tower**): with raw magic states that are distilled inside
  the tower, the output is a mixture of the vectors `P_e U |0…0⟩`, if the locations that fail
  contain no malignant set. The error `e` is zero at an output without a fault next to it.
* `CDist.card_word_le`: the size, for `r` rounds of distillation and `n` levels.

The probability of the bad cases is bounded by `DistillTower.Consumer.isNearLS_distilled`.

## Restrictions

* Pauli faults that are fixed before the circuit runs.
* The classical computation has no faults and takes no time.
* The waits that the tower needs are not listed as locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2–13.4, 14.7 and 15.1.2; *Fault-Tolerant Quantum Computation with
Constant Overhead*, `arXiv:1310.2984v3`, Section 5. The sources do not write out this statement.
-/

open Finset Matrix

namespace MagicRealize

open CSSTower HTower STower ATower MTower CompilingBudget

section Out

variable {ι : Type} [Fintype ι] {k : ℕ} (g : Fin k → RGate ι)

/-- A wait on every qubit of the register. -/
noncomputable def progW : List ((Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k)) :=
  (univ : Finset ι).toList.map fun q => (.inr q, .wait (.inl q))

theorem map_fst_progW : (progG g ++ progW).map Prod.fst = (progG g ++ progM).map Prod.fst := by
  simp [progW, progM, Function.comp_def]

variable [DecidableEq ι]

/-- **The circuit of a word without the final measurements**: the output is the register. -/
noncomputable def circO : FCircuit Unit where
  C :=
    { Q := ι ⊕ Fin k
      L := Fin k × Fin 3 ⊕ ι
      prog := progG g ++ progW
      nodup := (map_fst_progW g).symm ▸ nodup_prog g
      complete := fun l => (map_fst_progW g).symm ▸ complete_prog g l
      basis := fun _ => false
      readout := fun _ => ()
      had := hadL g
      ph := phL g 0
      dg := dgL g }
  had _ := hadL g
  ph := phL g
  rk := rkL
  causal :=
    { sorted := by
        have h : ((progG g ++ progM).map Prod.fst).Pairwise fun a b => rkL a ≤ rkL b :=
          List.pairwise_map.2 (sorted_prog g)
        rw [← map_fst_progW] at h
        exact (List.pairwise_map (f := Prod.fst) (R := fun a b => rkL a ≤ rkL b)).1 h
      flags := causal_flags g }

end Out

/-- Locations that do nothing to the state `v` for the outcome `0`, and do not have the outcome
`1`. -/
theorem foldl_trivial {Q L : Type} [Fintype Q] [DecidableEq Q] (h p d : L → Bool) (m : L → Bool)
    (v : (Q → F2) → ℂ) : ∀ P : List (L × Op Q),
      (∀ x ∈ P, skraus false (h x.1) (p x.1) (d x.1) x.2 0 (m x.1) *ᵥ v =
        (if m x.1 then (0 : ℂ) else 1) • v) → ∀ c : ℂ,
      P.foldl (fun v x => skraus false (h x.1) (p x.1) (d x.1) x.2 0 (m x.1) *ᵥ v) (c • v) =
        (c * (P.map fun x => if m x.1 then (0 : ℂ) else 1).prod) • v
  | [], _, c => by simp
  | x :: P, hP, c => by
    rw [List.foldl_cons, Matrix.mulVec_smul, hP x List.mem_cons_self, smul_smul,
      foldl_trivial h p d m v P (fun y hy => hP y (List.mem_cons_of_mem _ hy)), List.map_cons,
      List.prod_cons, mul_assoc]

theorem skraus_wait_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] (d : Bool) (q : Q) (a : Bool)
    (v : (Q → F2) → ℂ) :
    skraus false false false d (.wait q) 0 a *ᵥ v = (if a then (0 : ℂ) else 1) • v := by
  rw [skraus_wait]
  cases a <;> simp

theorem skraus_prep_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] (d : Bool) {q : Q} (a : Bool)
    {v : (Q → F2) → ℂ} (hv : DistillTower.ZeroAt v q) :
    skraus false false false d (.prep q) 0 a *ᵥ v = (if a then (0 : ℂ) else 1) • v := by
  have h : skraus false false false d (.prep q) 0 a =
      pmat (toF (Pi.single q a)) 0 * Pauli.measProj (Pauli.Z q) (F2.ofBool a) := by
    simp [skraus, hkraus, baseH, baseKraus, faultX_zero, faultZ_zero, pmat_zero_zero]
  have h0 : Pauli.measProj (Pauli.Z q) (F2.ofBool a) *ᵥ v = fun s => if s q =
    F2.ofBool a then v s else 0 :=
    funext (measZ_mulVec q (F2.ofBool a) v)
  rw [h, ← Matrix.mulVec_mulVec, h0]
  cases a
  · have h1 : (fun s => if s q = F2.ofBool false then v s else 0) = v := funext fun s => by
      split_ifs with hs
      · rfl
      · exact (hv s hs).symm
    have h2 : toF (Pi.single q false) = (0 : Q → F2) := by
      funext x
      by_cases hx : x = q
      · subst hx
        simp [toF_apply]
      · simp [toF_apply, hx]
    rw [h1, h2, pmat_zero_zero]
    simp
  · have h1 : (fun s => if s q = F2.ofBool true then v s else 0) = 0 := funext fun s => by
      split_ifs with hs
      · exact hv s (by rw [hs]; decide)
      · rfl
    rw [h1]
    simp

end MagicRealize

namespace CDist

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize MagicTwirl
  GateTeleportation

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι)

/-- The labels of `pcircO`: the preparations, the gadgets, and the waits of the register. -/
abbrev WLab : Type := (ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι)

/-- `|0⟩` prepared on the register and on the ancillas of the Clifford gates, then the word. -/
noncomputable def pcircO : FCircuit Unit := withPre (circO g) (prepPre (pQ g))

/-- The register is the output of `pcircO`. -/
noncomputable def pcircO_regs :
    OutRegions (pcircO g).C (Sum.inl : ι → ι ⊕ Fin k) :=
  OutRegions.ofWaits (C := (pcircO g).C) (f := fun q => Sum.inr (Sum.inr q))
    (P := (prepPre (pQ g)).prog.map (fun x : (ι ⊕ CIdx g) × Op (ι ⊕ Fin k) =>
        ((Sum.inl x.1 : WLab g), x.2)) ++
      (progG g).map (fun x : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k) =>
        ((Sum.inr x.1 : WLab g), x.2)))
    Sum.inl_injective (Sum.inr_injective.comp Sum.inr_injective)
    (by
      change _ = (prepPre (pQ g)).prog.map (fun x : (ι ⊕ CIdx g) × Op (ι ⊕ Fin k) =>
        ((Sum.inl x.1 : WLab g), x.2)) ++
        (progG g ++ progW).map (fun x : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k) =>
          ((Sum.inr x.1 : WLab g), x.2))
      have h : (progG g ++ progW).map (fun x : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k) =>
          ((Sum.inr x.1 : WLab g), x.2)) = (progG g).map (fun x => (Sum.inr x.1, x.2)) ++
            (univ : Finset ι).toList.map fun q => (Sum.inr (Sum.inr q), .wait (Sum.inl q)) := by
        rw [List.map_append, progW, List.map_map]
        rfl
      exact (List.append_assoc _ _ _).trans (congrArg _ h.symm))
    (fun x hx i e => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        exact Sum.inl_ne_inr e
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
        exact Sum.inl_ne_inr (Sum.inr_injective e))
    (fun i => ⟨Sum.inl (.inl i), List.mem_append_left _ (List.mem_map.2 ⟨(.inl i, .prep (.inl i)),
      List.mem_map.2 ⟨.inl i, mem_toList.2 (mem_univ _), rfl⟩, rfl⟩)⟩)
    fun _ => ⟨rfl, rfl⟩

/-- **A word of Hadamard, `T`, `T†` and controlled-NOT gates as a consumer of magic states.** The
register starts in `|0…0⟩` and is the output. The magic qubits are the ancillas of the gates `T` and
`T†`. The output needs no correction. -/
noncomputable def wordConsumer : Consumer (TIdx g) ι where
  A := withWaits (pcircO g) (tQ g)
  M := MagicIn.ofWaits (pcircO g) (tQ_injective g)
    (prepPre_pf (circO g) (pQ g) (mem_tQ_or_pQ g))
  o := Sum.inl
  oinj := Sum.inl_injective
  regs := (pcircO_regs g).preCat (waitPre (tQ g))
  sep _ _ := Sum.inl_ne_inr
  plain _ _ := ⟨rfl, rfl⟩
  cor _ := 0

/-- The amplitude of the outcome `b` of a location of `wordConsumer`. -/
noncomputable def amp :
    TIdx g ⊕ WLab g → Bool → ℂ :=
  Sum.elim (fun _ b => if b then 0 else 1) (Sum.elim (fun _ b => if b then 0 else 1)
    (Sum.elim (fun p b => (g p.1).cf p.2 b) fun _ b => if b then 0 else 1))

omit [Fintype ι] [DecidableEq ι] in
theorem sum_amp (l : TIdx g ⊕ WLab g) : ∑ b, ‖amp g l b‖ ^ 2 = 1 := by
  rcases l with r | x | p | q
  · simp [amp]
  · simp [amp]
  · exact sum_norm_cf _ _
  · simp [amp]

/-- The state of the ancillas after the branch `m`. -/
noncomputable def anc (m : (wordConsumer g).A.C.L → Bool) : Fin k → F2 → ℂ :=
  (List.finRange k).foldl (fun ν i => (g i).upd i (m (.inr (.inr (.inl (i, 1))))) ν) (nu0 g)

/-- The state of the register after the word. -/
noncomputable def wordState : (ι → F2) → ℂ :=
  (List.finRange k).foldl (fun φ i => (g i).mat *ᵥ φ) (Pi.single 0 1)

/-- The program of `wordConsumer`. -/
noncomputable def wprog : List ((TIdx g ⊕ WLab g) × Op (ι ⊕ Fin k)) :=
  (univ : Finset (TIdx g)).toList.map (fun r => (Sum.inl r, .wait (tQ g r))) ++
    ((univ : Finset (ι ⊕ CIdx g)).toList.map (fun x => (Sum.inr (Sum.inl x), .prep (pQ g x))) ++
      ((progG g).map (fun x => (Sum.inr (Sum.inr x.1), x.2)) ++
        (univ : Finset ι).toList.map fun q => (Sum.inr (Sum.inr (Sum.inr q)), .wait (Sum.inl q))))

theorem prog_wordConsumer : (wordConsumer g).A.C.prog = wprog g := by
  have h1 : (progG g ++ progW).map (fun x : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k) =>
      ((Sum.inr (Sum.inr x.1) : TIdx g ⊕ WLab g), x.2)) =
        (progG g).map (fun x => (Sum.inr (Sum.inr x.1), x.2)) ++
          (univ : Finset ι).toList.map fun q =>
            (Sum.inr (Sum.inr (Sum.inr q)), .wait (Sum.inl q)) := by
    rw [List.map_append, progW, List.map_map]
    rfl
  refine congrArg₂ (· ++ ·) (List.map_map (l := (univ : Finset (TIdx g)).toList)) ?_
  refine (List.map_append (l₂ := (progG g ++ progW).map _)).trans ?_
  refine congrArg₂ (· ++ ·) ?_ ((List.map_map (l := progG g ++ progW)).trans h1)
  exact (congrArg _ (List.map_map (l := (univ : Finset (ι ⊕ CIdx g)).toList))).trans List.map_map

theorem foldl_wprog (r m : TIdx g ⊕ WLab g → Bool)
    (hr : ∀ i, (g i).isT → r (.inr (.inr (.inl (i, 1)))) = m (.inr (.inr (.inl (i, 1))))) (c : ℂ) :
    skprod (fun _ => false)
        (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (hadL g)))
        (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (phL g (r ∘ Sum.inr ∘ Sum.inr))))
        (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (dgL g))) 0 (wprog g) m *ᵥ
          (c • psi0 g (Pi.single 0 1)) =
      (c * ∏ l, amp g l (m l)) • MagicRealize.pst (wordState g) (anc g m) := by
  have hz : ∀ x, ZeroAt (psi0 g (Pi.single 0 1)) (pQ g x) := fun x τ hτ => by
    have h := zeroAt_phiT g x τ hτ
    rw [phiT_tQ g] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (inv_ne_zero tPhase_ne_zero))
  have h1 := foldl_trivial (fun _ => false) (fun _ => false) (fun _ => false) (m ∘ Sum.inl)
    (psi0 g (Pi.single 0 1)) ((univ : Finset (TIdx g)).toList.map fun r => (r,
      .wait (tQ g r))) (fun x hx => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      exact skraus_wait_mulVec _ _ _ _) c
  have h2 := fun c => foldl_trivial (fun _ => false) (fun _ => false) (fun _ => false)
    (m ∘ Sum.inr ∘ Sum.inl) (psi0 g (Pi.single 0 1))
    ((univ : Finset (ι ⊕ CIdx g)).toList.map fun x => (x, .prep (pQ g x))) (fun x hx => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      exact skraus_prep_mulVec _ _ (hz r)) c
  have h3 := fun c => foldl_gadgets g (r ∘ Sum.inr ∘ Sum.inr) (m ∘ Sum.inr ∘ Sum.inr) hr
    (List.finRange k) c (Pi.single 0 1) (nu0 g) (List.nodup_finRange k) (fun i _ hT => by simp [nu0,
      hT])
  have h4 := fun c => foldl_trivial (hadL g) (phL g (r ∘ Sum.inr ∘ Sum.inr)) (dgL g)
    (m ∘ Sum.inr ∘ Sum.inr) (MagicRealize.pst (wordState g) (anc g m)) progW (fun x hx => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      exact skraus_wait_mulVec _ _ _ _) c
  have h5 := fun v => foldl_progG g (r ∘ Sum.inr ∘ Sum.inr) (m ∘ Sum.inr ∘ Sum.inr) v
  have h6 : ∀ {P : Type} [Fintype P] (f : P → ℂ),
      ((univ : Finset P).toList.map f).prod = ∏ x, f x :=
    fun f => Finset.prod_map_toList _ f
  rw [progW] at h4
  simp only [List.foldl_map, List.map_map, Function.comp_def, h6] at h1 h2 h4
  rw [skprod_mulVec, wprog]
  simp only [List.foldl_append, List.foldl_map]
  refine (congrArg (fun v => List.foldl _ (List.foldl _ (List.foldl _ v _) _) _) h1).trans ?_
  refine (congrArg (fun v => List.foldl _ (List.foldl _ v _) _) (h2 _)).trans ?_
  refine (congrArg (fun v => List.foldl _ v _) ((h5 _).trans (h3 _))).trans ?_
  refine (h4 _).trans (congrArg (· • _) ?_)
  rw [← Fin.prod_univ_def]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, amp, Sum.elim_inl, Sum.elim_inr,
    Function.comp_def, mul_assoc]

/-- **A branch of the word on perfect magic states**: the register is in the state of the word,
whatever the outcomes. -/
theorem branch_word (κ m : (wordConsumer g).A.C.L → Bool)
    (hκ : ∀ i, (g i).isT → κ (.inr (.inr (.inl (i, 1)))) = m (.inr (.inr (.inl (i, 1))))) :
    skprod (wordConsumer g).A.C.basis ((wordConsumer g).A.had κ) ((wordConsumer g).A.ph κ)
        (wordConsumer g).A.C.dg 0 (wordConsumer g).A.C.prog m *ᵥ phiT (tQ g) =
      ((tPhase⁻¹) ^ Fintype.card (TIdx g) * ∏ l, amp g l (m l)) •
        MagicRealize.pst (wordState g) (anc g m) := by
  have hφ : phiT (tQ g) = (tPhase⁻¹) ^ Fintype.card (TIdx g) • psi0 g (Pi.single 0 1) :=
      funext (phiT_tQ g)
  have hb : (wordConsumer g).A.C.basis = fun _ => false := funext fun l => by
    rcases l with _ | _ | _ | _ <;> rfl
  rw [hb, prog_wordConsumer]
  exact (congrArg _ hφ).trans (foldl_wprog g κ m hκ _)

theorem norm_anc (m : (wordConsumer g).A.C.L → Bool) (i : Fin k) :
    ∑ a, ‖anc g m i a‖ ^ 2 = 1 :=
  foldl_upd_norm g (m ∘ Sum.inr ∘ Sum.inr) _ _ (norm_nu0 g) i

theorem norm_tPhase : ‖tPhase‖ = 1 := by
  rw [tPhase, Complex.norm_exp]
  simp

/-- An operator on the register, on a product state. -/
theorem dot_pst (c : ℂ) (φ : (ι → F2) → ℂ) (ν : Fin k → F2 → ℂ) (hν : ∀ i, ∑ a, ‖ν i a‖ ^ 2 = 1)
    (N : Matrix (ι → F2) (ι → F2) ℂ) :
    star (c • MagicRealize.pst φ ν) ⬝ᵥ
        (DistillTower.liftM Sum.inl N *ᵥ (c • MagicRealize.pst φ ν)) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * (star φ ⬝ᵥ (N *ᵥ φ)) := by
  have e : (DistillTower.liftM Sum.inl N : Matrix (ι ⊕ Fin k → F2) (ι ⊕ Fin k → F2) ℂ) =
      MagicRealize.liftR N := by
    ext s t
    have h : F2.EqOffRange (Sum.inl : ι → ι ⊕ Fin k) s t ↔
        (fun i => s (Sum.inr i)) = fun i => t (Sum.inr i) :=
      ⟨fun h => funext fun i => h _ fun _ => Sum.inl_ne_inr, fun h x hx => by
        rcases x with j | i
        · exact absurd rfl (hx j)
        · exact congrFun h i⟩
    simp only [DistillTower.liftM, MagicRealize.liftR, Matrix.of_apply, h, Function.comp_def]
  have h1 : ∏ i, ∑ a, ((starRingEnd ℂ) (ν i a) * ν i a) = 1 := prod_eq_one fun i _ => by
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, hν i,
      Complex.ofReal_one]
  rw [e, Matrix.mulVec_smul, liftR_mulVec_pst, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow]
  congr 1
  simp only [dotProduct, Pi.star_apply]
  rw [sum_sumArrow]
  refine sum_congr rfl fun u _ => ?_
  simp only [MagicRealize.pst, Sum.elim_inl, Sum.elim_inr, star_mul', star_prod, Complex.star_def]
  have h2 : ∀ v : Fin k → F2, ((starRingEnd ℂ) (φ u) * ∏ i, (starRingEnd ℂ) (ν i (v i))) *
      ((N *ᵥ φ) u * ∏ i, ν i (v i)) = (starRingEnd ℂ) (φ u) * (N *ᵥ φ) u *
        ∏ i, ((starRingEnd ℂ) (ν i (v i)) * ν i (v i)) := fun v => by
    rw [prod_mul_distrib]
    ring
  have h3 : ∑ v : Fin k → F2, ∏ i, ((starRingEnd ℂ) (ν i (v i)) * ν i (v i)) = 1 :=
    (Fintype.prod_sum fun i a => (starRingEnd ℂ) (ν i a) * ν i a).symm.trans h1
  calc _ = ∑ v : Fin k → F2, (starRingEnd ℂ) (φ u) * (N *ᵥ φ) u *
        ∏ i, ((starRingEnd ℂ) (ν i (v i)) * ν i (v i)) :=
        sum_congr rfl fun v _ => h2 v
    _ = _ := by rw [← mul_sum, h3, mul_one]

/-- The probability of the record `s` of the word on perfect magic states. -/
noncomputable def recWeight (s : (wordConsumer g).A.C.L → Bool) : ℝ :=
  ∑ m, if qrec (wordConsumer g).A.C.basis 0 (wordConsumer g).A.C.prog m = s then
    ∏ l, ‖amp g l (m l)‖ ^ 2 else 0

theorem recWeight_nonneg (s : (wordConsumer g).A.C.L → Bool) : 0 ≤ recWeight g s :=
  sum_nonneg fun m _ => by
    split_ifs
    · exact prod_nonneg fun l _ => sq_nonneg _
    · exact le_rfl

theorem sum_recWeight : ∑ s, recWeight g s = 1 := by
  unfold recWeight
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  refine (Fintype.prod_sum fun l b => ‖amp g l b‖ ^ 2).symm.trans ?_
  exact prod_eq_one fun l _ => sum_amp g l

/-- **The output of a word on perfect magic states**, on every record: the state of the word, times
the probability of the record. -/
theorem ideal_word (a a' : ι → Bool) (s : (wordConsumer g).A.C.L → Bool) :
    (wordConsumer g).ideal a a' s = (recWeight g s : ℂ) *
      (star (wordState g) ⬝ᵥ (pmat (toF a) (toF a') *ᵥ wordState g)) := by
  have h := sum_outValI_pure (wordConsumer g).A.C (wordConsumer g).A.had (wordConsumer g).A.ph
    (fun κ => if κ = s then 1 else 0) 0 (opI (wordConsumer g).o a a')
    (phiT (tQ g)) (embed_sigmaT (tQ_injective g))
  have h1 : (wordConsumer g).ideal a a' s = ∑ κ, (if κ = s then (1 : ℂ) else 0) *
      (reflag (wordConsumer g).A.C ((wordConsumer g).A.had κ) ((wordConsumer g).A.ph κ)
        fun _ => ()).outValI (embed (tQ g) sigmaT) 0 (opI (wordConsumer g).o a a') κ := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rfl
  refine h1.trans (h.trans ?_)
  rw [recWeight, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  split_ifs with hs
  · rw [one_mul, branch_word g _ m fun i hi => ?_]
    · have h2 : pmat4 (opI (wordConsumer g).o a a') =
          (DistillTower.liftM Sum.inl (pmat (toF a) (toF a')) : Matrix (ι ⊕ Fin k → F2) _ ℂ) := by
        refine (pmat4_inl (o := (id : ι → ι)) Function.injective_id a a').trans ?_
        have h3 : ∀ a : ι → Bool, Function.extend id a (fun _ => false) = a := fun a =>
          funext fun q => Function.injective_id.extend_apply a _ q
        simp [pmat4, opI, h3]
      rw [h2]
      refine (dot_pst _ _ _ (norm_anc g m) _).trans ?_
      rw [norm_mul, norm_pow, norm_inv, norm_tPhase, inv_one, one_pow, one_mul, norm_prod,
        prod_pow]
    · refine qrec_meas _ m (.inr (.inr (.inl (i, 1)))) (.inr i) _ 0 (wordConsumer g).A.C.nodup ?_
      refine List.mem_append_right _ (List.mem_map.2 ⟨(.inr (.inl (i, 1)), .meas (.inr i)),
        List.mem_append_right _ (List.mem_map.2 ⟨(.inl (i, 1), .meas (.inr i)),
          List.mem_append_left _ (List.mem_map.2 ⟨(i, 1), List.mem_product.2
            ⟨List.mem_finRange i, List.mem_finRange 1⟩, ?_⟩), rfl⟩), rfl⟩)
      revert hi
      cases g i with
      | t j => exact fun _ => rfl
      | tdg j => exact fun _ => rfl
      | had j => exact fun h => absurd h Bool.false_ne_true
      | cx c u h => exact fun h => absurd h Bool.false_ne_true
  · simp

/-- **A factory for the output of a Clifford + `T` circuit.** Take the level `k` of the tower over
the word `g`, with a factory `F` for every magic state. If the locations that fail contain no
malignant set, the corrected output is a mixture of the vectors `P_e U |0…0⟩`, `U` the matrix of the
word. The error `e` is zero at the output `q` unless there is a fault next to it. -/
theorem word_out (F : Fac) (n : ℕ) {Φ : Finset (((wordConsumer g).distilled F).tower n).C.L}
    {E : (((wordConsumer g).distilled F).tower n).C.L → Fault} (hF : ∀ s, s ∉ Φ → E s = 0)
    (hm : ∀ S ∈ malSet (wordConsumer g).A (wordConsumer g).M F,
      ¬ S ⊆ ((wordConsumer g).distilled F).fail n Φ) :
    ∃ (c : (TIdx g × F.L → Bool) × ((wordConsumer g).A.C.L → Bool) → ℝ)
      (e : (TIdx g × F.L → Bool) × ((wordConsumer g).A.C.L → Bool) → (ι → Bool) × (ι → Bool)),
      (∀ x, 0 ≤ c x) ∧ ∑ x, c x = 1 ∧
      (∀ x q, ¬ ((wordConsumer g).distilled F).hit q n Φ →
        (e x).1 q = false ∧ (e x).2 q = false) ∧
      ∀ a a' : ι → Bool,
        ∑ r, (((wordConsumer g).distilled F).tower n).physVal sigmaT E a a' r =
          (∑ x, (c x : ℂ) * F2.sign ℂ (F2.ofBool (sgnI (e x) a a'))) *
            (star (wordState g) ⬝ᵥ (pmat (toF a) (toF a') *ᵥ wordState g)) := by
  obtain ⟨c, e, h1, h2, h3, h4⟩ := (wordConsumer g).distilled_out F n hF hm
  refine ⟨fun x => c x.1 * recWeight g x.2, fun x => e x.1 x.2,
    fun x => mul_nonneg (h1 _) (recWeight_nonneg g _), ?_, fun x => h3 x.1 x.2, fun a a' => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, sum_recWeight, mul_one, h2]
  · rw [h4, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun mf _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    have h5 : e mf s + (wordConsumer g).cor s = e mf s := add_zero _
    rw [h5, ideal_word, Complex.ofReal_mul]
    ring

/-- **The size of the factory of a word** of `k` gates with `r` rounds of distillation and `n`
levels: at most `462 ^ n (20 · 15 ^ r k + 4 k + 2 |ι|)` locations. -/
theorem card_word_le (r n : ℕ) :
    Fintype.card (((wordConsumer g).distilled (Fac.depth r)).tower n).C.L ≤
      462 ^ n * locB r k (Fintype.card ι) :=
  (Nat.le_add_right _ _).trans ((InjCircuit.card_tower_le _ n).trans
    (Nat.mul_le_mul_left _ (card_compW_ccirc_le g r)))

end Word

end CDist

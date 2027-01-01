/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.KitLaw
import FTQCLean.FT.Threshold.AGP.Grid.Plant

/-!
# The placed circuits with magic states and feed-forward on the square grid

A placed circuit with arriving magic states and bases chosen on earlier outcomes is here a circuit
over the gate alphabet `Kit.magicAlphabet` on the sites of the square grid: an arriving state is
prepared at the site and the time of its arrival, and the classical controller chooses the bases of
the measurements (`AGP.Grid.kitU`). Its locations are in time steps if a basis depends only on
outcomes of earlier time steps (`AGP.Grid.kitU_onGridInTime`). For every pattern of Pauli faults,
each a completely positive map on the systems of its location, its outcome distribution is the
Born rule of the placed circuit with the magic states as its input
(`AGP.Grid.out_faultRealU`).

## Main definitions

* `AGP.Grid.kitU`: **the placed circuit over the alphabet with magic states.**
* `AGP.Grid.faultRealU`: the realization of a pattern of Pauli faults.

## Main statements

* `AGP.Grid.kitU_onGridInTime`: it is a circuit on the square grid in time steps.
* `AGP.Grid.out_faultRealU`: the outcome distribution of a pattern of Pauli faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.2, 14.1, Sections 12.3, 13.2, 13.4 and 15.2.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk wend WPre wpost Fault kraus kprod qrec qupd flipOf)
open HilbertStrip HilbertMB HilbertMB.Kit MInj

section KitU

variable {Out Out₀ : Type} (C : CSSTower.Circuit Out₀) (σ : C.L → Sch) (μ : C.Q → Option Bool)
  (bas : (C.L → Bool) → C.L → Bool) (ro : (C.L → Bool) → Out)

/-- **A placed circuit with magic states and feed-forward over the gate alphabet**
`Kit.magicAlphabet`: its locations in their order on the systems `seat`, all in `|0⟩` at the start;
the qubit `q` is prepared in the magic state `μ q`, if any; the bases `bas` are chosen on the
record, which is the classical memory and is read out by `ro`. -/
noncomputable def kitU (hw : Walk σ (fun _ => none) C.prog) (h2 : 2 ≤ C.prog.length) :
    KSpec magicAlphabet Out where
  n := C.prog.length - 2
  B := C.Q × Fin (C.prog.length + 1)
  M := C.L → Bool
  neB := (kitOf C σ hw h2).neB
  circ :=
    { prog :=
        { sh := fun j => ⟨shOf (C.basis (C.prog[j.val]'(lt_length h2 j)).1)
            (mvOf (σ (C.prog[j.val]'(lt_length h2 j)).1)) (C.prog[j.val]'(lt_length h2 j)).2,
            labOf μ _ _ _⟩
          pos := fun j => sysOf (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j))
          sel := fun j r => ctlOf (xor (bas r (C.prog[j.val]'(lt_length h2 j)).1)
            (C.basis (C.prog[j.val]'(lt_length h2 j)).1)) _ _ _
          upd := fun j r v => updOf _ (C.prog[j.val]'(lt_length h2 j)).1 _ _ v r }
      input := Pi.single 0 1
      input_norm := by simp [dotProduct, Pi.single_apply]
      m0 := 0
      read := fun r _ => ro r }

variable {C σ μ bas ro} {hw : Walk σ (fun _ => none) C.prog} {h2 : 2 ≤ C.prog.length}

/-- **The systems of a location**: those of its qubits, before and after it. -/
theorem mem_blk_kitU (j : Fin (C.prog.length - 2 + 2)) (x : C.Q × Fin (C.prog.length + 1)) :
    x ∈ (kitU C σ μ bas ro hw h2).circ.prog.blk j ↔
      ∃ q ∈ (C.prog[j.val]'(lt_length h2 j)).2.supp,
        x = seat σ C.prog j q ∨ x = seat σ C.prog (j + 1) q :=
  mem_sysOf (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j)) x

/-- The choices of the controller do not depend on a record of another location on which the basis
does not depend. -/
theorem sel_upd {i j : Fin (C.prog.length - 2 + 2)}
    (h : ∀ r r' : C.L → Bool, (∀ l, l ≠ (C.prog[i.val]'(lt_length h2 i)).1 → r l = r' l) →
      bas r (C.prog[j.val]'(lt_length h2 j)).1 = bas r' (C.prog[j.val]'(lt_length h2 j)).1)
    (r : C.L → Bool) (v : magicAlphabet.Ov ((kitU C σ μ bas ro hw h2).circ.prog.sh i)) :
    (kitU C σ μ bas ro hw h2).circ.prog.sel j ((kitU C σ μ bas ro hw h2).circ.prog.upd i r v) =
      (kitU C σ μ bas ro hw h2).circ.prog.sel j r :=
  congrArg (fun b => ctlOf (xor b _) _ _ _) (h _ _ fun _ hl => updOf_of_ne hl _ _ _ _ _)

/-- **The order of the locations is that of a schedule**, if the basis of a location depends only on
outcomes of earlier time steps. -/
theorem isSched_kitU {rk : C.L → ℕ} (hc : CSSInput.CausalB (arrC C σ) bas rk)
    (hτ : ∀ r r' l, (∀ l', (σ l').2.1 < (σ l).2.1 → r l' = r' l') → bas r l = bas r' l) :
    (kitU C σ μ bas ro hw h2).circ.prog.IsSched id (timeOf σ h2) := by
  have key : ∀ i j : Fin (C.prog.length - 2 + 2), timeOf σ h2 j ≤ timeOf σ h2 i →
      ∀ r r' : C.L → Bool, (∀ l, l ≠ (C.prog[i.val]'(lt_length h2 i)).1 → r l = r' l) →
        bas r (C.prog[j.val]'(lt_length h2 j)).1 = bas r' (C.prog[j.val]'(lt_length h2 j)).1 :=
    fun i j hij r r' h => hτ _ _ _ fun l hl => h l fun hl' => by
      subst hl'
      exact absurd hl (Nat.not_lt.mpr hij)
  have hs : ∀ i j : Fin (C.prog.length - 2 + 2), i < j →
      rk (C.prog[i.val]'(lt_length h2 i)).1 ≤ rk (C.prog[j.val]'(lt_length h2 j)).1 :=
    fun i j hij => List.pairwise_iff_getElem.mp (List.pairwise_map.mp hc.sorted) i.val j.val _ _ hij
  refine fun i j hij h => ⟨?_, sel_upd (key i j h), sel_upd fun r r' hr => hc.bas _ _ _ fun l hl =>
    hr l ?_, fun r v w => updOf_comm (label_ne (h2 := h2) hij) v w r⟩
  · rw [Finset.image_id, Finset.image_id]
    exact disjoint_blk (hw := hw) mem_blk_kitU hij h
  · rintro rfl
    exact absurd hl (Nat.not_lt.mpr (hs i j hij))

/-- **A placed circuit with magic states and feed-forward is a circuit on the square grid in time
steps** (Gottesman, Definition 10.1, Section 15.2.2), if the basis of a location depends only on
outcomes of earlier time steps. -/
theorem kitU_onGridInTime (ha : Apart σ) {rk : C.L → ℕ}
    (hc : CSSInput.CausalB (arrC C σ) bas rk)
    (hτ : ∀ r r' l, (∀ l', (σ l').2.1 < (σ l).2.1 → r l' = r' l') → bas r l = bas r' l) :
    (kitU C σ μ bas ro hw h2).OnGridInTime := by
  obtain ⟨site, h3, h4, -⟩ := exists_site_of_blk (hw := hw) (h2 := h2) mem_blk_kitU ha
  exact ⟨site, timeOf σ h2, isSched_kitU hc hτ, isFull_of_blk (hw := hw) mem_blk_kitU, h3, h4⟩

/-! ### The realization of a pattern of Pauli faults -/

variable (μ bas hw h2) in
/-- The Kraus operators of a location without fault, on the record `r`. -/
noncomputable def gOp (j : Fin (C.prog.length - 2 + 2)) (r : C.L → Bool)
    (k : (shOf (C.basis (C.prog[j.val]'(lt_length h2 j)).1)
      (mvOf (σ (C.prog[j.val]'(lt_length h2 j)).1)) (C.prog[j.val]'(lt_length h2 j)).2).O) :
    Matrix (C.Q × Fin (C.prog.length + 1) → F2) (C.Q × Fin (C.prog.length + 1) → F2) ℂ :=
  Kit.lift (sysOf (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j)))
    (CSSSh.gateM _ (labOf μ _ _ _) (ctlOf (xor (bas r (C.prog[j.val]'(lt_length h2 j)).1)
      (C.basis (C.prog[j.val]'(lt_length h2 j)).1)) _ _ _) k)

open Classical in
variable (μ bas hw h2) in
/-- The flip of the recorded bit of a location with the fault `f`, whose basis is found from its
Kraus operators `g`. -/
noncomputable def flipU (f : Fault) (j : Fin (C.prog.length - 2 + 2))
    (g : (shOf (C.basis (C.prog[j.val]'(lt_length h2 j)).1)
      (mvOf (σ (C.prog[j.val]'(lt_length h2 j)).1)) (C.prog[j.val]'(lt_length h2 j)).2).O →
        Matrix (C.Q × Fin (C.prog.length + 1) → F2) (C.Q × Fin (C.prog.length + 1) → F2) ℂ) :
    Bool :=
  flipOf (decide (∃ r, bas r (C.prog[j.val]'(lt_length h2 j)).1 = true ∧
    gOp μ bas hw h2 j r = g)) f

/-- **The Kraus operators of a measurement determine its basis.** -/
theorem flipO_flipU (f : Fault) (j : Fin (C.prog.length - 2 + 2)) (r : C.L → Bool) :
    flipO (C.basis (C.prog[j.val]'(lt_length h2 j)).1)
      (flipU μ bas hw h2 f j (gOp μ bas hw h2 j r))
      (mvOf (σ (C.prog[j.val]'(lt_length h2 j)).1)) (C.prog[j.val]'(lt_length h2 j)).2 =
    flipO (C.basis (C.prog[j.val]'(lt_length h2 j)).1)
      (flipOf (bas r (C.prog[j.val]'(lt_length h2 j)).1) f)
      (mvOf (σ (C.prog[j.val]'(lt_length h2 j)).1)) (C.prog[j.val]'(lt_length h2 j)).2 := by
  by_cases hop : ∃ q, (C.prog[j.val]'(lt_length h2 j)).2 = .meas q
  · refine congrArg (fun b => flipO _ (flipOf b f) _ _) ?_
    have h1 : (∃ r', bas r' (C.prog[j.val]'(lt_length h2 j)).1 = true ∧
        gOp μ bas hw h2 j r' = gOp μ bas hw h2 j r) ↔
          bas r (C.prog[j.val]'(lt_length h2 j)).1 = true := by
      refine ⟨fun ⟨r', h3, h4⟩ => ?_, fun h => ⟨r, h, rfl⟩⟩
      have h5 := CSSSh.gateM_inj _ _ (funext fun k => lift_injective _ (congrFun h4 k))
      rw [← h3]
      exact (by decide : ∀ a b c : Bool, xor a c = xor b c → b = a) _ _ _ (ctlOf_inj hop h5)
    rw [Bool.decide_congr h1, Bool.decide_eq_true]
  · have h1 := fun q hq => hop ⟨q, hq⟩
    rw [flipO_of_not_meas h1, flipO_of_not_meas h1]

variable (hw h2) in
/-- The Kraus operators `g` of a location followed by the Pauli operator of the fault `f`. -/
noncomputable def fOp (f : Fault) (j : Fin (C.prog.length - 2 + 2))
    (g : (shOf (C.basis (C.prog[j.val]'(lt_length h2 j)).1)
      (mvOf (σ (C.prog[j.val]'(lt_length h2 j)).1)) (C.prog[j.val]'(lt_length h2 j)).2).O →
        Matrix (C.Q × Fin (C.prog.length + 1) → F2) (C.Q × Fin (C.prog.length + 1) → F2) ℂ)
    (k : (shOf (C.basis (C.prog[j.val]'(lt_length h2 j)).1)
      (mvOf (σ (C.prog[j.val]'(lt_length h2 j)).1)) (C.prog[j.val]'(lt_length h2 j)).2).O) :
    Matrix (C.Q × Fin (C.prog.length + 1) → F2) (C.Q × Fin (C.prog.length + 1) → F2) ℂ :=
  faultPm (seat σ C.prog (j.val + 1)) (C.prog[j.val]'(lt_length h2 j)).2 f * g k

/-- The Kraus operators of a location with a fault form an instrument. -/
theorem sum_fOp (f : Fault) (j : Fin (C.prog.length - 2 + 2)) (r : C.L → Bool) :
    ∑ k, (fOp h2 f j (gOp μ bas hw h2 j r) k)ᴴ * fOp h2 f j (gOp μ bas hw h2 j r) k = 1 := by
  have hne : Nonempty (C.Q × Fin (C.prog.length + 1)) := (kitOf C σ hw h2).neB
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    (isProj_lift (sysOf (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j)))
      (CSSSh.gateM_proj _ (labOf μ _ _ _) (ctlOf (xor (bas r
        (C.prog[j.val]'(lt_length h2 j)).1) (C.basis (C.prog[j.val]'(lt_length h2 j)).1))
          _ _ _))).tp
  rw [fOp, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (faultPm _ _ _)ᴴ,
    conjTranspose_faultPm_mul_self, Matrix.one_mul]
  rfl

/-- **A location on the sites is the location on the qubits**, with its fault. -/
theorem fOp_mul_isoM (f : Fault) (j : Fin (C.prog.length - 2 + 2)) (r : C.L → Bool)
    (hcx : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false)
    (hb : ∀ r l op, (l, op) ∈ C.prog → (∀ q, op ≠ .meas q) → (∀ q, op = .prep q → μ q = none) →
      bas r l = C.basis l)
    (k : (shOf (C.basis (C.prog[j.val]'(lt_length h2 j)).1)
      (mvOf (σ (C.prog[j.val]'(lt_length h2 j)).1)) (C.prog[j.val]'(lt_length h2 j)).2).O) :
    fOp h2 f j (gOp μ bas hw h2 j r) k * isoM (seat σ C.prog j) = isoM (seat σ C.prog (j + 1)) *
      locF μ (bas r (C.prog[j.val]'(lt_length h2 j)).1) (C.prog[j.val]'(lt_length h2 j)).2 f
        ((shOf _ _ _).bit k) := by
  have ht := List.getElem_mem (lt_length h2 j)
  rw [fOp, Matrix.mul_assoc]
  refine (congrArg _ (lift_gateM_mul_isoM (seat_injective j.val) (fun a c h h6 =>
    hcx _ a c h (by rw [← h6]; exact ht)) (hb _ _ _ ht) (nextSeat hw (lt_length h2 j)) k)).trans ?_
  rw [← Matrix.mul_assoc, faultPm_mul_isoM (seat_injective _), Matrix.mul_assoc]
  rfl

theorem sum_fOp_kronecker {R : Type} [Fintype R] [DecidableEq R] (f : Fault)
    (j : Fin (C.prog.length - 2 + 2)) (r : C.L → Bool) :
    ∑ k, (fOp h2 f j (gOp μ bas hw h2 j r) k ⊗ₖ (1 : Matrix R R ℂ))ᴴ *
      (fOp h2 f j (gOp μ bas hw h2 j r) k ⊗ₖ (1 : Matrix R R ℂ)) = 1 :=
  (KFam.idealOn_extOne ⟨_, fOp h2 f j (gOp μ bas hw h2 j r)⟩).isTP (sum_fOp f j r)

/-- A location with a fault acts on its systems only. -/
theorem isSupportedOn_fOp (f : Fault) (j : Fin (C.prog.length - 2 + 2)) (r : C.L → Bool)
    (k : (shOf (C.basis (C.prog[j.val]'(lt_length h2 j)).1)
      (mvOf (σ (C.prog[j.val]'(lt_length h2 j)).1)) (C.prog[j.val]'(lt_length h2 j)).2).O) :
    Matrix.IsSupportedOn (X := fun _ : C.Q × Fin (C.prog.length + 1) => F2)
      (fOp h2 f j (gOp μ bas hw h2 j r) k)
      (univ.map (sysOf (seat_injective j.val) (C.basis (C.prog[j.val]'(lt_length h2 j)).1) _ _
        (nextSeat hw (lt_length h2 j)))) :=
  (isSupportedOn_faultPm (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j)) _).mul
    (isSupportedOn_lift _ _)

theorem isBlockLocal_fOp (f : Fault) (j : Fin (C.prog.length - 2 + 2)) (r : C.L → Bool)
    (k : (shOf (C.basis (C.prog[j.val]'(lt_length h2 j)).1)
      (mvOf (σ (C.prog[j.val]'(lt_length h2 j)).1)) (C.prog[j.val]'(lt_length h2 j)).2).O) :
    IsBlockLocal (fOp h2 f j (gOp μ bas hw h2 j r) k ⊗ₖ
      (1 : Matrix (C.Q × Fin (C.prog.length + 1) → Unit) (C.Q × Fin (C.prog.length + 1) → Unit) ℂ))
      ((kitU C σ μ bas ro hw h2).circ.prog.blk j) :=
  isBlockLocal_kronecker (isSupportedOn_fOp f j r k) (Matrix.isSupportedOn_one _)

/-- **A location without fault is an ideal location.** -/
theorem idealCM_fOp {R : Type} [Fintype R] [DecidableEq R] {f : Fault} (hf : f = 0)
    (j : Fin (C.prog.length - 2 + 2)) (r : C.L → Bool) :
    IdealCM ⟨_, gOp μ bas hw h2 j r⟩ (KFam.extOne (R := R) ⟨_, fOp h2 f j (gOp μ bas hw h2 j r)⟩)
      (flipO _ (flipU μ bas hw h2 f j (gOp μ bas hw h2 j r)) _ _) := by
  have h : fOp h2 f j (gOp μ bas hw h2 j r) = gOp μ bas hw h2 j r := by
    funext k
    rw [fOp, hf, faultPm_zero (seat_injective _), Matrix.one_mul]
  rw [flipO_flipU, h, hf, show ∀ b, flipOf b 0 = false by rintro (_ | _) <;> rfl, flipO_false]
  exact idealCM_extOne _

variable (μ bas ro hw h2) in
/-- **A pattern of Pauli faults as a realization of the noisy circuit on the grid**: after every
location the Pauli operator of its fault acts on its systems, and a measured bit may be flipped;
there is no environment. -/
noncomputable def faultRealU (F : C.L → Fault) (Φ : Finset (Fin (C.prog.length - 2 + 2)))
    (hF : ∀ j ∉ Φ, F (C.prog[j.val]'(lt_length h2 j)).1 = 0) :
    (kitU C σ μ bas ro hw h2).circ.cm.ViewLocalRealization (kitU C σ μ bas ro hw h2).circ.blk Unit
      Φ where
  env := 1
  env_psd := PosSemidef.one
  env_trace := by simp
  I := (kitU C σ μ bas ro hw h2).circ.cm.O
  op j g k := fOp h2 (F (C.prog[j.val]'(lt_length h2 j)).1) j g k ⊗ₖ 1
  outc j g k := flipO _ (flipU μ bas hw h2 (F (C.prog[j.val]'(lt_length h2 j)).1) j g) _ _ k
  tp j r := sum_fOp_kronecker (hw := hw) (F (C.prog[j.val]'(lt_length h2 j)).1) j r
  ideal j hj r := idealCM_fOp (hF j hj) j r
  loc_local j r k := isBlockLocal_fOp (ro := ro) _ j r k

variable {F : C.L → Fault} {Φ : Finset (Fin (C.prog.length - 2 + 2))}
  {hF : ∀ j ∉ Φ, F (C.prog[j.val]'(lt_length h2 j)).1 = 0}

/-- **The outcome distribution of a pattern of Pauli faults on the grid**, by the Born rule: that of
the placed circuit with these faults, the magic states as its input, and the bases chosen on the
record. -/
theorem out_faultRealU [DecidableEq Out] {rk : C.L → ℕ}
    (hc : CSSInput.CausalB (arrC C σ) bas rk)
    (hcx : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false)
    (hb : ∀ r l op, (l, op) ∈ C.prog → (∀ q, op ≠ .meas q) → (∀ q, op = .prep q → μ q = none) →
      bas r l = C.basis l)
    (hμ : ∀ q, (μ q).isSome = true →
      ∃ l, (l, CSSTower.Op.prep q) ∈ C.prog ∧ (σ l).1.isSome = true)
    (ha : ∀ r l q, (l, CSSTower.Op.prep q) ∈ C.prog → (σ l).1.isSome = true → bas r l = false)
    (o : Out) :
    (faultRealU μ bas ro hw h2 F Φ hF).toViewRealization.out o =
      ∑ r, if ro r = o then CSSInput.recDistI (CSSInput.rebase (arrC C σ) (bas r))
        (vecMulVec (magSt μ) (star (magSt μ))) F r else 0 := by
  have hn : C.prog.length - 2 + 2 = C.prog.length := by omega
  refine (out_eq_sum_paths (faultRealU μ bas ro hw h2 F Φ hF) (rd := ro) rfl rfl rfl rfl
    (lab := fun j => (C.prog[j.val]'(lt_length h2 j)).1)
    (r := fun t ω => (arun μ bas F (C.prog.take t) ω).1)
    (W := fun t ω => isoM (seat σ C.prog t) *ᵥ (arun μ bas F (C.prog.take t) ω).2)
    (C.length_prog.symm.trans hn.symm) (fun _ => rfl)
    (fun ω => isoM_mulVec_zero (seat_injective 0)) (fun j ω m => ?_) o).trans ?_
  · have ht : j.val < C.prog.length := lt_length h2 j
    have h5 : C.prog.take (j.val + 1) = C.prog.take j.val ++ [C.prog[j.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht]
      rfl
    simp only [h5, arun_snoc, Function.update_self, arun_update (notMem_take ht)]
    generalize arun μ bas F (C.prog.take j.val) ω = s
    have h6 := sum_location (E := fOp h2 (F (C.prog[j.val]'ht).1) j (gOp μ bas hw h2 j s.1))
      (G := locF μ (bas s.1 (C.prog[j.val]'ht).1) (C.prog[j.val]'ht).2 (F (C.prog[j.val]'ht).1))
      (fOp_mul_isoM _ j s.1 hcx hb) (fun h => by rw [locF, locM_true h, Matrix.mul_zero])
      (flipOf (bas s.1 (C.prog[j.val]'ht).1) (F (C.prog[j.val]'ht).1)) (C.prog[j.val]'ht).1 s.1 m
      s.2
    have h7 : ∀ k o o', o = o' →
        (if updOf _ (C.prog[j.val]'ht).1 _ _ ((shOf (C.basis (C.prog[j.val]'ht).1)
            (mvOf (σ (C.prog[j.val]'ht).1)) (C.prog[j.val]'ht).2).vis o) s.1 = m then
          (fOp h2 (F (C.prog[j.val]'ht).1) j (gOp μ bas hw h2 j s.1) k ⊗ₖ
            (1 : Matrix (C.Q × Fin (C.prog.length + 1) → Unit) _ ℂ)) *
            pureSt (isoM (seat σ C.prog j) *ᵥ s.2) *
              (fOp h2 (F (C.prog[j.val]'ht).1) j (gOp μ bas hw h2 j s.1) k ⊗ₖ 1)ᴴ else 0) =
        if updOf _ (C.prog[j.val]'ht).1 _ _ ((shOf (C.basis (C.prog[j.val]'ht).1)
            (mvOf (σ (C.prog[j.val]'ht).1)) (C.prog[j.val]'ht).2).vis o') s.1 = m then
          (fOp h2 (F (C.prog[j.val]'ht).1) j (gOp μ bas hw h2 j s.1) k ⊗ₖ
            (1 : Matrix (C.Q × Fin (C.prog.length + 1) → Unit) _ ℂ)) *
            pureSt (isoM (seat σ C.prog j) *ᵥ s.2) *
              (fOp h2 (F (C.prog[j.val]'ht).1) j (gOp μ bas hw h2 j s.1) k ⊗ₖ 1)ᴴ else 0 := by
      rintro k o _ rfl
      rfl
    have h8 := fun k => h7 k _ _ (congrFun (flipO_flipU (μ := μ) (bas := bas) (hw := hw) (h2 := h2)
      (F (C.prog[j.val]'ht).1) j s.1) k)
    exact (Finset.sum_congr rfl fun k _ => h8 k).trans h6
  · have h1 : ∀ r, CSSInput.recDistI (CSSInput.rebase (arrC C σ) (bas r))
        (vecMulVec (magSt μ) (star (magSt μ))) F r = ∑ ω, if r = CSSInput.rs (C := arrC C σ) bas F ω
          then ∑ x, ‖(kprod (bas r) F (arrC C σ).prog ω *ᵥ magSt μ) x‖ ^ 2 else 0 := by
      intro r
      rw [CSSInput.recDistI, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      refine (apply_ite (fun M : Matrix (C.Q → F2) (C.Q → F2) ℂ => (Matrix.trace M).re)
        _ _ _).trans ?_
      refine (if_congr (CSSInput.qrec_eq_iff hc F ω r) ?_ (by simp))
      exact re_trace_mul_vecMulVec_mul_conjTranspose _ _
    change (∑ ω, if ro (arun μ bas F (C.prog.take (C.prog.length - 2 + 2)) ω).1 = o then
      ∑ x, ‖(isoM (seat σ C.prog (C.prog.length - 2 + 2)) *ᵥ
        (arun μ bas F (C.prog.take (C.prog.length - 2 + 2)) ω).2) x‖ ^ 2 else 0) = _
    simp only [hn, List.take_length, arun_prog hw hμ (fun r l q h h' _ => ha r l q h h') hc,
      sum_norm_isoM (seat_injective _), h1]
    have h2 : ∀ r, (if ro r = o then ∑ ω, if r = CSSInput.rs (C := arrC C σ) bas F ω then
        ∑ x, ‖(kprod (bas r) F (arrC C σ).prog ω *ᵥ magSt μ) x‖ ^ 2 else 0 else 0) =
        ∑ ω, if r = CSSInput.rs (C := arrC C σ) bas F ω then (if ro r = o then
          ∑ x, ‖(kprod (bas r) F (arrC C σ).prog ω *ᵥ magSt μ) x‖ ^ 2 else 0) else 0 := by
      intro r
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => by rw [Finset.sum_ite_eq', ite_eq_left (mem_univ _)]

end KitU

end Grid

end AGP

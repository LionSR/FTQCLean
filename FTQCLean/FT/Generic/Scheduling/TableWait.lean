/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.OfTable
import FTQCLean.FT.Generic.Scheduling.Schedule
import FTQCLean.FT.Generic.Scheduling.Wait

/-!
# The gadget table of lists of locations in time steps (Definitions 10.1, 10.5)

`Kit.ofTable` reads the gadgets of a code, given by lists of locations on qubits, as a gadget table.
In the basic model of Gottesman, Definition 10.1, an idle qubit has a wait location in every time
step. This file runs the lists in time steps, with a wait location on every idle register of qubits
(`KitWait.fill`), and reads the result as a gadget table. If the lists satisfy the GPP, the GCP, the
ECRP and the ECCP and waiting registers do not spread errors, the table is fault tolerant.

The error correction and all gadgets take the same number of steps: one more than a bound on the
lengths of the lists, so in the last step all registers wait.

## Main definitions

* `Kit.ofTableW`: the gadget table of lists of locations with wait locations.
* `KitMeas.waitLen`: the bound on the number of locations on one block.

## Main statements

* `Kit.ofTableW_isFTFOn`: it is fault tolerant for faults on registers of qubits.
* `Kit.ofTableW_fragLocal`: the magic state is prepared at most once in a gadget.
* `Kit.ofTableW_inTimeSteps`: **the gadgets run in time steps with every register in a location**
  (`Kit.InTimeSteps`).
* `Kit.recSize_ofTableW_le`: the size of the extended rectangles.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.5, 10.10, 10.11, 10.13–10.18; Section 15.3.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip MemEC SteaneKit KitCode KitWait

namespace KitMeas

/-! ### Wait locations in the program of a list -/

section Program

variable {u : Prop} {Rd V Bc Mm : Type} {rdL : F2 → Rd} {n : ℕ} {P : List (MLoc V Bc)}
  {hP : Fits u P} {hn : P.length = n + 2} {rd : Mm → ℕ → F2} {wr : (ℕ → F2) → Mm} {θ : Bc → F2}
  {N : ℕ}

/-- The choice at a wait location is the Pauli operator `X^0 Z^0`. -/
theorem selOf_idle {l : ℕ} {k : MLoc V Bc} (hk : ∃ a, k = .idle a) (h : InjOK u (opOf l k))
    (m m' : (Bc → F2) × (ℕ → F2)) : selOf (opOf l k) h m = selOf (opOf l k) h m' := by
  obtain ⟨a, rfl⟩ := hk
  rfl

/-- A wait location does not change the record. -/
theorem updOf_idle {l : ℕ} {k : MLoc V Bc} (hk : ∃ a, k = .idle a) (h : InjOK u (opOf l k))
    (m : (Bc → F2) × (ℕ → F2)) (v) : (updOf (opOf l k) h m v).2 = m.2 := by
  obtain ⟨a, rfl⟩ := hk
  rfl

/-- A location changes the record only at its number. -/
theorem updOf_snd_eq_zero {l : ℕ} {k : MLoc V Bc} (h : InjOK u (opOf l k))
    (m : (Bc → F2) × (ℕ → F2)) (v) (hl : l < N) (hm : ∀ i, N ≤ i → m.2 i = 0) (i : ℕ)
    (hi : N ≤ i) : (updOf (opOf l k) h m v).2 i = 0 := by
  cases k with
  | meas a => exact (Function.update_of_ne (by omega) _ _).trans (hm i hi)
  | _ => exact hm i hi

/-- The choices of the controller at a wait location of a list do not depend on the memory. -/
theorem mprog_sel_idle {j : Fin (n + 2)} (hj : ∃ a, getL P hn j = .idle a) (θ' : Bc → F2)
    (m m' : Mm) : (mprog rdL hP hn rd wr θ).sel j m = (mprog rdL hP hn rd wr θ').sel j m' :=
  selOf_idle hj _ _ _

/-- A wait location of a list writes the record that it reads. -/
theorem mprog_upd_idle {j : Fin (n + 2)} (hj : ∃ a, getL P hn j = .idle a) (h0 : j.val ≠ 0)
    (m : Mm) (v) : (mprog rdL hP hn rd wr θ).upd j m v = wr (rd m) := by
  refine congrArg wr ((updOf_idle hj _ _ _).trans ?_)
  exact ite_eq_right h0

/-- The record of a memory into which a record has been written. -/
theorem rd_wr_rd (hs : Stores rd wr N) (m : Mm) : rd (wr (rd m)) = rd m := hs.1 _ (hs.2 m)

/-- The choices of the controller depend only on the record. -/
theorem mprog_sel_wr (hs : Stores rd wr N) (i : Fin (n + 2)) (m : Mm) :
    (mprog rdL hP hn rd wr θ).sel i (wr (rd m)) = (mprog rdL hP hn rd wr θ).sel i m := by
  change selOf _ _ (θ, clr i.val (rd _)) = selOf _ _ (θ, clr i.val _)
  rw [rd_wr_rd hs]

/-- The memory after a location depends only on the record before it. -/
theorem mprog_upd_wr (hs : Stores rd wr N) (i : Fin (n + 2)) (m : Mm) (v) :
    (mprog rdL hP hn rd wr θ).upd i (wr (rd m)) v = (mprog rdL hP hn rd wr θ).upd i m v := by
  change wr (updOf _ _ (0, clr i.val (rd _)) v).2 = wr (updOf _ _ (0, clr i.val _) v).2
  rw [rd_wr_rd hs]

/-- A wait location before a location does not change the memory after it. -/
theorem mprog_upd_upd_idle (hs : Stores rd wr N) {i : Fin (n + 2)}
    (hi : ∃ a, getL P hn i = .idle a) (h0 : i.val ≠ 0) (j : Fin (n + 2)) (m : Mm) (v w) :
    (mprog rdL hP hn rd wr θ).upd j ((mprog rdL hP hn rd wr θ).upd i m v) w =
      (mprog rdL hP hn rd wr θ).upd j m w := by
  rw [mprog_upd_idle hi h0, mprog_upd_wr hs]

/-- The memory after a location is a record written into the memory. -/
theorem mprog_wr_upd (hs : Stores rd wr N) (hN : n + 2 ≤ N) (i : Fin (n + 2)) (m : Mm) (v) :
    wr (rd ((mprog rdL hP hn rd wr θ).upd i m v)) = (mprog rdL hP hn rd wr θ).upd i m v := by
  refine congrArg wr (hs.1 _ (updOf_snd_eq_zero _ _ _ (i.isLt.trans_le hN) fun i' hi => ?_))
  change clr i.val (rd m) i' = 0
  rw [clr]
  split_ifs
  · rfl
  · exact hs.2 m i' hi

/-- **A location of a list and a later wait location on other qubits can be exchanged.** -/
theorem mprog_comm (hs : Stores rd wr N) (hN : n + 2 ≤ N) {i j : Fin (n + 2)} (hij : i < j)
    (hj : ∃ a, getL P hn j = .idle a) :
    (∀ m v, (mprog rdL hP hn rd wr θ).sel j ((mprog rdL hP hn rd wr θ).upd i m v) =
      (mprog rdL hP hn rd wr θ).sel j m) ∧
    (∀ m w, (mprog rdL hP hn rd wr θ).sel i ((mprog rdL hP hn rd wr θ).upd j m w) =
      (mprog rdL hP hn rd wr θ).sel i m) ∧
    ∀ m v w, (mprog rdL hP hn rd wr θ).upd j ((mprog rdL hP hn rd wr θ).upd i m v) w =
      (mprog rdL hP hn rd wr θ).upd i ((mprog rdL hP hn rd wr θ).upd j m w) v := by
  have h0 : j.val ≠ 0 := ((Nat.zero_le _).trans_lt hij).ne'
  refine ⟨fun m v => mprog_sel_idle hj θ _ _, fun m w => ?_, fun m v w => ?_⟩
  · rw [mprog_upd_idle hj h0]
    exact mprog_sel_wr hs i m
  · rw [mprog_upd_idle hj h0, mprog_upd_idle hj h0, mprog_wr_upd hs hN]
    exact (mprog_upd_wr hs i m v).symm

end Program

/-! ### Lists with wait locations -/

section Fill

variable {u : Prop} {V Bc C : Type} [DecidableEq V] [DecidableEq C] [Fintype C] {p : V → C}
  {rep : C → V} {D : ℕ} {P : List (MLoc V Bc)}

/-- The locations of a list with wait locations are shapes of the alphabet. -/
theorem fits_fill (hP : Fits u P) : Fits u (fill p rep D P) := fun k hk => by
  rcases mem_fill hk with ⟨a, rfl⟩ | ⟨k₀, h, rfl⟩
  · exact ⟨trivial, fun a h => nomatch h⟩
  · exact ⟨MLoc.ok_renum (hP k₀ h).1, fun a h' => (hP k₀ h).2 a (MLoc.renum_eq_prepT h')⟩

/-- A list with wait locations in at least two time steps has at least two locations. -/
theorem two_le_length_fill [Nonempty C] (P : List (MLoc V Bc)) (hD : 2 ≤ D) :
    2 ≤ (fill p rep D P).length := hD.trans (le_length_fill D P)

/-- The time step of a location of a list with wait locations. -/
noncomputable def timeOf (p : V → C) (rep : C → V) (D : ℕ) (P : List (MLoc V Bc)) {n : ℕ}
    (hn : (fill p rep D P).length = n + 2) (i : Fin (n + 2)) : ℕ :=
  ((fillT p rep D P)[i.val]'(by
    rw [← List.length_map (f := Prod.snd)]
    exact i.isLt.trans_eq hn.symm)).1

variable {n : ℕ} (hn : (fill p rep D P).length = n + 2)

/-- A location of a list with wait locations and its time step. -/
theorem mk_timeOf_mem (i : Fin (n + 2)) :
    (timeOf p rep D P hn i, getL (fill p rep D P) hn i) ∈ fillT p rep D P := by
  have h : i.val < (fillT p rep D P).length := by
    rw [← List.length_map (f := Prod.snd)]
    exact i.isLt.trans_eq hn.symm
  have e : getL (fill p rep D P) hn i = ((fillT p rep D P)[i.val]'h).2 := List.getElem_map _
  rw [e]
  exact List.getElem_mem h

/-- **Two locations that are not in the order of the list in time** are in the same time step, the
later one is a wait location, and they act on different registers. -/
theorem of_timeOf_le (hrep : ∀ c, p (rep c) = c) {i j : Fin (n + 2)} (hij : i < j)
    (h : timeOf p rep D P hn j ≤ timeOf p rep D P hn i) :
    (∃ a, getL (fill p rep D P) hn j = .idle a) ∧
      Disjoint ((getL (fill p rep D P) hn i).wires.image p)
        ((getL (fill p rep D P) hn j).wires.image p) := by
  have hl : ∀ i : Fin (n + 2), i.val < (fillT p rep D P).length := fun i => by
    rw [← List.length_map (f := Prod.snd)]
    exact i.isLt.trans_eq hn.symm
  have e : ∀ i, getL (fill p rep D P) hn i = ((fillT p rep D P)[i.val]'(hl i)).2 :=
    fun i => List.getElem_map _
  rw [e, e]
  exact ((List.pairwise_iff_getElem.1 (pairwise_fillT hrep D P) i j (hl i) (hl j)
    hij).resolve_left (not_lt.2 h)).2

/-- The time steps of the locations of a list are less than the number of the time steps. -/
theorem timeOf_lt (i : Fin (n + 2)) : timeOf p rep D P hn i < D :=
  have h := fst_lt_of_mem_fillT (mk_timeOf_mem hn i)
  h

/-- The time steps of the locations of a list are in order. -/
theorem timeOf_mono (hrep : ∀ c, p (rep c) = c) : Monotone (timeOf p rep D P hn) :=
  fun i j hij => by
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · have hl : ∀ i : Fin (n + 2), i.val < (fillT p rep D P).length := fun i => by
        rw [← List.length_map (f := Prod.snd)]
        exact i.isLt.trans_eq hn.symm
      exact (List.pairwise_iff_getElem.1 (pairwise_fillT hrep D P) i j (hl i) (hl j) hij).elim
        le_of_lt fun h => h.1.le

/-- Every register is in a location of every time step. -/
theorem exists_timeOf (hrep : ∀ c, p (rep c) = c) (c : C) {q : ℕ} (hq : q < D) :
    ∃ i, timeOf p rep D P hn i = q ∧ c ∈ (getL (fill p rep D P) hn i).wires.image p := by
  obtain ⟨x, hx, h1, h2⟩ := exists_mem_fillT hrep P c hq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have h : i < n + 2 := by rwa [← hn, fill, List.length_map]
  refine ⟨⟨i, h⟩, h1, ?_⟩
  have e : getL (fill p rep D P) hn ⟨i, h⟩ = ((fillT p rep D P)[i]'hi).2 := List.getElem_map _
  rwa [e]

omit [DecidableEq C] [Fintype C] in
/-- The systems of a location of the program of a list. -/
theorem blk_mprog {Rd Mm : Type} {rdL : F2 → Rd} (hP : Fits u P) {n : ℕ} (hn : P.length = n + 2)
    {rd : Mm → ℕ → F2} {wr : (ℕ → F2) → Mm} {θ : Bc → F2} (i : Fin (n + 2)) :
    (mprog rdL hP hn rd wr θ).blk i = (getL P hn i).wires :=
  (map_posOf _ (injOK_getL hP hn i) (cxNe_getL hP hn i)).trans (supp_opOf _ _)

/-- **In the last step of a list with wait locations there are only wait locations** if it has more
time steps than the list has locations. The first location of the list is not in this step. -/
theorem idle_of_last_le [Nonempty C] (hrep : ∀ c, p (rep c) = c) (hD : 2 ≤ D)
    (hP : P.length < D) {i : Fin (n + 2)}
    (h : timeOf p rep D P hn (Fin.last _) ≤ timeOf p rep D P hn i) :
    (∃ a, getL (fill p rep D P) hn i = .idle a) ∧ i.val ≠ 0 := by
  let c := Classical.arbitrary C
  obtain ⟨j, hj, -⟩ := exists_timeOf hn hrep c (Nat.sub_one_lt (by omega : D ≠ 0))
  obtain ⟨j', hj', -⟩ := exists_timeOf hn hrep c (by omega : 0 < D)
  have h1 := timeOf_mono hn hrep (Fin.le_last j)
  refine ⟨idle_of_mem_fillT (mk_timeOf_mem hn i) (by simp only; omega), fun h0 => ?_⟩
  have h2 := timeOf_mono hn hrep (show i ≤ j' from Fin.le_def.2 (by omega))
  omega

/-- **The program of a list with wait locations has a valid schedule** (Gottesman,
Definition 10.1). -/
theorem mprog_isSched {Rd Mm : Type} {rdL : F2 → Rd} (hP : Fits u (fill p rep D P))
    {rd : Mm → ℕ → F2} {wr : (ℕ → F2) → Mm} {θ : Bc → F2} {N : ℕ} (hs : Stores rd wr N)
    (hN : n + 2 ≤ N) (hrep : ∀ c, p (rep c) = c) :
    (mprog rdL hP hn rd wr θ).IsSched p (timeOf p rep D P hn) := fun i j hij h => by
  obtain ⟨h1, h2⟩ := of_timeOf_le hn hrep hij h
  refine ⟨?_, mprog_comm hs hN hij h1⟩
  rw [blk_mprog, blk_mprog]
  exact h2

end Fill

/-- **The bound on the number of locations on one block** of a list of at most `L` locations in
`L + 1` time steps, for a block of `n` registers. -/
def waitLen (L n : ℕ) : ℕ := (L + 1) * n

/-! ### Waiting registers of one block -/

section Unit

variable {V Lb Rq C : Type} [Fintype V] [DecidableEq V] [Fintype Lb] [DecidableEq Lb] [Fintype Rq]
  [DecidableEq Rq] {Cq : BlockCode (V → F2) Lb Rq} {pass : ℕ → Rq → Prop} [DecidableEq C]
  {p : V → C}

/-- **Waiting registers of one block do not spread errors** if those of several blocks do not. -/
theorem outs1_of_waits {t : ℕ} (hw : ∀ {B : Type} [Fintype B] [DecidableEq B] (r : B → ℕ)
      (Q : Finset C), (∀ b, r b + #Q ≤ t) → ∀ ρ : B → Rq, (∀ b, pass (r b) (ρ b)) →
        ∀ M : Matrix (B × V → F2) (B × V → F2) ℂ, Matrix.IsSupportedOn (X := fun _ : B × V => F2) M
          (univ.filter fun v => p v.2 ∈ Q) →
            M * encCol Cq ρ ∈ outs Cq pass (fun b => r b + #Q) {1})
    {r : ℕ} {Q : Finset C} (hr : r + #Q ≤ t) {ρ : Rq} (hρ : pass r ρ)
    {M : Matrix (V → F2) (V → F2) ℂ}
    (hM : Matrix.IsSupportedOn (X := fun _ : V => F2) M (univ.filter fun v => p v ∈ Q)) :
    M * enc1 Cq ρ ∈ outs1 Cq pass (r + #Q) {1} := by
  let g : V ≃ Unit × V := (Equiv.punitProd V).symm
  let eV : (V → F2) ≃ (Unit × V → F2) := Equiv.arrowCongr g (Equiv.refl F2)
  let eL : Lb ≃ (Unit → Lb) := (Equiv.funUnique Unit Lb).symm
  have key : ∀ ρ : Unit → Rq, (encCol Cq ρ).submatrix eV eL = enc1 Cq (ρ ()) := fun ρ => by
    ext q l
    change star (∏ b : Unit, _) = _
    rw [Fintype.prod_unique]
    rfl
  have h := hw (fun _ : Unit => r) Q (fun _ => hr) (fun _ => ρ) (fun _ => hρ)
    (M.submatrix eV.symm eV.symm) (by
      refine (hM.submatrix_equiv g).mono fun v hv => ?_
      obtain ⟨a, ha, rfl⟩ := mem_map.1 hv
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩)
  have h1 : ∀ T ∈ outs Cq pass (fun _ : Unit => r + #Q) {1},
      T.submatrix eV eL ∈ outs1 Cq pass (r + #Q) {1} := fun T hT => by
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨ρ', hρ', _, rfl, rfl⟩ := hT
      rw [Matrix.mul_one, key]
      exact Submodule.subset_span ⟨ρ' (), hρ' (), 1, rfl, (Matrix.mul_one _).symm⟩
    | zero => exact zero_mem _
    | add T T' _ _ h h' => exact add_mem h h'
    | smul c T _ h => exact Submodule.smul_mem _ c h
  have h2 := h1 _ h
  rwa [← Matrix.submatrix_mul_equiv _ _ _ eV, key, submatrix_submatrix, Equiv.symm_comp_self,
    submatrix_id_id] at h2

end Unit

end KitMeas

namespace Kit

open KitMeas

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {V Rq : Type}
  [Fintype V] [DecidableEq V] [Fintype Rq] [DecidableEq Rq] {t : ℕ} {u : Prop} {Rd : Type}
  (rdL : F2 → Rd) (Cq : BlockCode (V → F2) Lb' Rq) (rdW : (V → Rd) → A'.Rd)
  (hrd : ∀ l s σ, Cq.D (l, s) σ ≠ 0 → rdW (rdL ∘ σ) = A'.rdL l) {L : ℕ} (hL1 : 1 ≤ L)
  {ecP : List (MLoc V Empty)} (hec : Fits u ecP)
  {sh : ∀ σ : A'.Sh, List (MLoc (Fin (A'.ar σ) × V) (Fin 2))} (hsh : ∀ σ, Fits u (sh σ))
  (par : ∀ σ, A'.P σ → Fin 2 → F2) (lab : ∀ σ, (ℕ → F2) → A'.O σ) (h0 : ∀ σ, 0 < A'.ar σ)
  (amax : ℕ) (har : ∀ σ, A'.ar σ ≤ amax) {C : Type} [Fintype C] [DecidableEq C] [Nonempty C]
  (p : V → C) (rep : C → V)

/-- **The gadget table given by lists of locations in time steps, with a wait location on every idle
register** (Gottesman, Definitions 10.1, 10.5): `p` gives the register of a qubit, `rep c` is the
qubit of the wait locations of the register `c`, and the lists `ecP` and `sh σ` run in `L + 1` time
steps. The other data are those of `Kit.ofTable`. -/
noncomputable def ofTableW :
    Kit A' (alph u rdL) V (Fin (amax * waitLen L (Fintype.card C)) → F2) Rq :=
  ofTable rdL Cq rdW hrd (amax * waitLen L (Fintype.card C)) (ecP := fill p rep (L + 1) ecP)
    (fits_fill hec) (two_le_length_fill ecP (Nat.succ_le_succ hL1))
    (sh := fun σ => fill (Prod.map id p) (Prod.map id rep) (L + 1) (sh σ))
    (fun σ => fits_fill (hsh σ))
    (fun σ => haveI : Nonempty (Fin (A'.ar σ)) := ⟨⟨0, h0 σ⟩⟩
      two_le_length_fill (sh σ) (Nat.succ_le_succ hL1))
    (fun σ => (length_fill_le _ _).trans (by
      rw [Fintype.card_prod, Fintype.card_fin, waitLen, Nat.mul_left_comm]
      exact Nat.mul_le_mul_right _ (har σ)))
    par (fun σ r => lab σ fun i => r (num (Prod.map id p) (Prod.map id rep) (sh σ) i)) h0 amax har

/-! ### Fault tolerance -/

variable {pass : ℕ → Rq → Prop} [∀ r x, Decidable (pass r x)]
  (hf : ∀ r, Cq.filt r = diagonal fun x => if pass r x then 1 else 0)
  (hm : ∀ r r' x, r ≤ r' → pass r x → pass r' x) {fr : A'.Sh → Bool}

variable {p rep}

include hf hm in
/-- **The gadget table given by lists of locations in time steps is fault tolerant for faults on
registers** (Gottesman, Definition 10.5), the gadgets of the fragile shapes being correct without
faults, if waiting registers do not spread errors, the list `ecP` satisfies the ECRP and the ECCP
and the lists `sh σ` satisfy the GPP and the GCP: a fault acts on the registers `p` of the qubits of
its location. -/
theorem ofTableW_isFTFOn [Inhabited Lb'] (hrep : ∀ c, p (rep c) = c) (ha : 1 ≤ amax)
    (hw : ∀ {B : Type} [Fintype B] [DecidableEq B] (r : B → ℕ) (Q : Finset C),
      (∀ b, r b + #Q ≤ t) → ∀ ρ : B → Rq, (∀ b, pass (r b) (ρ b)) →
        ∀ M : Matrix (B × V → F2) (B × V → F2) ℂ, Matrix.IsSupportedOn (X := fun _ : B × V => F2) M
          (univ.filter fun v => p v.2 ∈ Q) →
            M * encCol Cq ρ ∈ outs Cq pass (fun b => r b + #Q) {1})
    (hL : ∀ σ, (sh σ).length ≤ L)
    (hg : ∀ (σ : A'.Sh) (q : A'.P σ) (r : Fin (A'.ar σ) → ℕ) (s : ℕ), (fr σ = true → s = 0) →
      ∑ b, r b + s ≤ t → ∀ ρ : Fin (A'.ar σ) → Rq, (∀ b, pass (r b) (ρ b)) → ∀ (r' : ℕ → F2)
        (M : Matrix (Fin (A'.ar σ) × V → F2) (Fin (A'.ar σ) × V → F2) ℂ),
          MRun (Prod.map id p) (par σ q) 0 (sh σ) s 0 r' M → M * encCol Cq ρ ∈
            outs Cq pass (fun _ => ∑ b, r b + s) {A'.gate σ q (lab σ r')})
    (heL : ecP.length ≤ L)
    (he : ∀ s ≤ t, ∀ (r' : ℕ → F2) (M : Matrix (V → F2) (V → F2) ℂ), MRun p 0 0 ecP s 0 r' M → ∀ ρ,
      M * enc1 Cq ρ ∈ outs1 Cq pass s Set.univ ∧
        ∀ r, r + s ≤ t → pass r ρ → M * enc1 Cq ρ ∈ outs1 Cq pass s {1}) :
    (ofTableW rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har p rep).IsFTFOn p t fr := by
  refine ofTable_isFTFOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf hm (fun σ q r s hT hs ρ hρ r' M h => ?_)
    ((length_fill_le _ _).trans (Nat.le_mul_of_pos_left _ ha)) fun s hs r' M h ρ => ?_
  · have : Nonempty (Fin (A'.ar σ)) := ⟨⟨0, h0 σ⟩⟩
    obtain ⟨s₁, s₂, M₁, M₂, F, h1, h2, h3, h4, rfl⟩ := fill_run (fun c => Prod.ext rfl (hrep c.2))
      ((hL σ).trans (Nat.le_succ L)) h
    have h5 : #(F.image Prod.snd) ≤ s₂ := card_image_le.trans h3
    have h6 := mul_mem_outs Cq (hg σ q r s₁ (fun h => by
      have := hT h
      omega) (by omega) ρ hρ _ M₁ h2) fun ρ' hρ' => hw (fun _ => ∑ b, r b + s₁) (F.image Prod.snd)
        (fun _ => by omega) ρ' hρ' M₂ (h4.mono fun v hv => mem_filter.2 ⟨mem_univ _,
          mem_image_of_mem Prod.snd (mem_filter.1 hv).2⟩)
    refine outs_mono Cq (fun _ x => hm _ _ x (by omega)) ?_ h6
    rintro _ ⟨_, rfl, K, hK, rfl⟩
    rwa [Matrix.one_mul]
  · obtain ⟨s₁, s₂, M₁, M₂, F, h1, h2, h3, h4, rfl⟩ := fill_run hrep
      (heL.trans (Nat.le_succ L)) h
    have key : ∀ 𝓛 : Set (Matrix Lb' Lb' ℂ), M₁ * enc1 Cq ρ ∈ outs1 Cq pass s₁ 𝓛 →
        M₂ * M₁ * enc1 Cq ρ ∈ outs1 Cq pass s 𝓛 := fun 𝓛 h' => by
      rw [Matrix.mul_assoc]
      generalize M₁ * enc1 Cq ρ = T at h'
      induction h' using Submodule.span_induction with
      | mem T hT =>
        obtain ⟨ρ', hρ', K, hK, rfl⟩ := hT
        have h5 := outs1_of_waits hw (r := s₁) (Q := F) (by omega) hρ' h4
        rw [← Matrix.mul_assoc]
        generalize M₂ * enc1 Cq ρ' = T' at h5
        induction h5 using Submodule.span_induction with
        | mem T' hT' =>
          obtain ⟨ρ'', hρ'', _, rfl, rfl⟩ := hT'
          rw [Matrix.mul_one]
          exact Submodule.subset_span ⟨ρ'', hm _ _ _ (by omega) hρ'', K, hK, rfl⟩
        | zero =>
          rw [Matrix.zero_mul]
          exact zero_mem _
        | add T T' _ _ h h' =>
          rw [Matrix.add_mul]
          exact add_mem h h'
        | smul c T _ h =>
          rw [Matrix.smul_mul]
          exact Submodule.smul_mem _ c h
      | zero =>
        rw [Matrix.mul_zero]
        exact zero_mem _
      | add T T' _ _ h h' =>
        rw [Matrix.mul_add]
        exact add_mem h h'
      | smul c T _ h =>
        rw [Matrix.mul_smul]
        exact Submodule.smul_mem _ c h
    have h5 := he s₁ (by omega) _ M₁ h2 ρ
    exact ⟨key _ h5.1, fun r hr hρ => key _ (h5.2 r (by omega) hρ)⟩

/-- **The magic state is prepared at most once in a gadget**, and only in the gadgets of the fragile
shapes (Gottesman, Sections 13.3, 13.5). -/
theorem ofTableW_fragLocal (he : ∀ a, .prepT a ∉ ecP)
    (hs : ∀ σ, fr σ = false → ∀ a, .prepT a ∉ sh σ)
    (h1 : ∀ σ {i j : ℕ} {a b : Fin (A'.ar σ) × V}, (sh σ)[i]? = some (.prepT a) →
      (sh σ)[j]? = some (.prepT b) → i = j) :
    (ofTableW rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har p rep).FragLocal fr isInj := by
  refine ofTable_fragLocal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun a h => ?_) (fun σ hσ a h => ?_)
    fun σ => unique_prepT_fill (h1 σ)
  · rcases mem_fill h with ⟨b, hb⟩ | ⟨k, hk, hb⟩
    · exact nomatch hb
    · exact he a (MLoc.renum_eq_prepT hb.symm ▸ hk)
  · rcases mem_fill h with ⟨b, hb⟩ | ⟨k, hk, hb⟩
    · exact nomatch hb
    · exact hs σ hσ a (MLoc.renum_eq_prepT hb.symm ▸ hk)

/-- A gadget has at least as many locations as time steps. -/
theorem succ_le_ng_ofTableW (σ : A'.Sh) :
    L + 1 ≤ (ofTableW rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har p rep).ng σ + 2 := by
  have : Nonempty (Fin (A'.ar σ)) := ⟨⟨0, h0 σ⟩⟩
  exact (le_length_fill _ _).trans (le_tsub_add (b := (fill (Prod.map id p) (Prod.map id rep)
    (L + 1) (sh σ)).length))

/-- **The size of the extended rectangles** of the table. -/
theorem recSize_ofTableW_le (hC : t < amax * waitLen L (Fintype.card C)) :
    (ofTableW rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har p rep).recSize t ≤
      3 * (amax * waitLen L (Fintype.card C)) := by
  have h1 : (fill p rep (L + 1) ecP).length ≤ waitLen L (Fintype.card C) := length_fill_le _ _
  have h2 := two_le_length_fill (p := p) (rep := rep) ecP (Nat.succ_le_succ hL1)
  change max (2 * amax * ((fill p rep (L + 1) ecP).length - 2 + 2) +
    amax * waitLen L (Fintype.card C)) (t + 1) ≤ _
  rw [Nat.sub_add_cancel h2]
  refine max_le ?_ (by omega)
  have h3 := Nat.mul_le_mul_left (2 * amax) h1
  linarith

/-! ### Time steps -/

/-- **The gadgets given by lists of locations run in time steps with every register in a location**
(Gottesman, Definition 10.1). -/
theorem ofTableW_inTimeSteps (hrep : ∀ c, p (rep c) = c) (ha : 1 ≤ amax)
    (hL : ∀ σ, (sh σ).length ≤ L) :
    (ofTableW rdL Cq rdW hrd hL1 hec hsh par lab h0 amax har p rep).InTimeSteps p := by
  have hD : 2 ≤ L + 1 := Nat.succ_le_succ hL1
  have hrep' : ∀ σ (c : Fin (A'.ar σ) × C), Prod.map id p (Prod.map id rep c) = c := fun σ c =>
    Prod.ext rfl (hrep c.2)
  have he := two_le_length_fill (p := p) (rep := rep) ecP hD
  have hg : ∀ σ, 2 ≤ (fill (Prod.map id p) (Prod.map id rep) (L + 1) (sh σ)).length := fun σ =>
    have : Nonempty (Fin (A'.ar σ)) := ⟨⟨0, h0 σ⟩⟩
    two_le_length_fill (sh σ) hD
  have hle : ∀ σ, (fill (Prod.map id p) (Prod.map id rep) (L + 1) (sh σ)).length ≤
      amax * waitLen L (Fintype.card C) := fun σ => (length_fill_le _ _).trans (by
    rw [Fintype.card_prod, Fintype.card_fin, waitLen, Nat.mul_left_comm]
    exact Nat.mul_le_mul_right _ (har σ))
  refine ⟨L + 1, timeOf p rep (L + 1) ecP (length_eq_sub_add he), fun σ =>
    timeOf (Prod.map id p) (Prod.map id rep) (L + 1) (sh σ) (length_eq_sub_add (hg σ)),
    ⟨timeOf_lt (length_eq_sub_add he), ?_, fun c q hq => ?_⟩, fun σ =>
      ⟨timeOf_lt (length_eq_sub_add (hg σ)), fun q => ?_, fun x q hq => ?_,
        fun i _ hi q q' m => ?_⟩⟩
  · exact mprog_isSched _ (fits_fill hec) (stores_block _) ((length_eq_sub_add he).symm.trans_le
      ((length_fill_le _ _).trans (Nat.le_mul_of_pos_left _ ha))) hrep
  · obtain ⟨i, hi, h⟩ := exists_timeOf (length_eq_sub_add he) hrep (p c) hq
    refine ⟨i, hi, ?_⟩
    rwa [← blk_mprog (fits_fill hec) (length_eq_sub_add he) i] at h
  · exact mprog_isSched _ (fits_fill (hsh σ)) (stores_blocks (h0 σ) _)
      ((length_eq_sub_add (hg σ)).symm.trans_le (hle σ)) (hrep' σ)
  · obtain ⟨i, hi, h⟩ := exists_timeOf (length_eq_sub_add (hg σ)) (hrep' σ) (Prod.map id p x) hq
    refine ⟨i, hi, ?_⟩
    rwa [← blk_mprog (rdL := rdL) (Mm := Fin (A'.ar σ) → Fin 0 → F2) (rd := fun _ => 0)
      (wr := fun _ _ i => i.elim0) (θ := 0) (fits_fill (hsh σ)) (length_eq_sub_add (hg σ)) i] at h
  · have : Nonempty (Fin (A'.ar σ)) := ⟨⟨0, h0 σ⟩⟩
    obtain ⟨h1, h2⟩ := idle_of_last_le (length_eq_sub_add (hg σ)) (hrep' σ) hD
      (Nat.lt_succ_of_le (hL σ)) hi
    have hs := stores_blocks (h0 σ) (amax * waitLen L (Fintype.card C))
    have h3 := mprog_sel_idle (rdL := rdL) (hP := fits_fill (hsh σ))
      (rd := fun m : Fin (A'.ar σ) → Fin (amax * waitLen L (Fintype.card C)) → F2 =>
        F2.ext0 (n := _) (m ⟨0, h0 σ⟩)) (wr := fun x _ => wrN _ x) (θ := par σ q) h1 (par σ q')
    have h4 := mprog_upd_upd_idle (rdL := rdL) (hP := fits_fill (hsh σ)) (θ := par σ q) hs h1 h2
      (Fin.last _) m
    exact ⟨h3 m, fun v => ⟨rfl, fun w => congrArg (fun m : Fin (A'.ar σ) → Fin (amax * waitLen L
      (Fintype.card C)) → F2 => A'.vis σ (lab σ fun i => F2.ext0 (n := _) (m ⟨0, h0 σ⟩)
        (num (Prod.map id p) (Prod.map id rep) (sh σ) i))) (h4 v w)⟩⟩

end Kit

end HilbertMB

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.PathSum
import FTQCLean.FT.Threshold.AGP.Grid.Kit
import FTQCLean.FT.Threshold.Noise.RealizedIn
import FTQCLean.FT.Tower.CSS.Circuits.BornBridge

/-!
# The placed circuits with Pauli faults as noisy circuits on the square grid

The thresholds of the placed circuits (`AGP.Grid.grid_threshold_ge`) are statements about the noisy
circuits `CSSTower.noisy`, whose faults are Pauli operators and whose outcomes are sampled from the
classical model of the CSS circuits. This file proves that these are the noisy quantum circuits on
the grid. The circuit `AGP.Grid.kitOf` over the gate alphabet, with every fault a completely
positive map on the systems of its location (`CMCircuit.noisyViewAny`), has for every pattern of
Pauli faults the outcome distribution of the sampling model (`AGP.Grid.out_faultReal`), by the
Born rule for the state of the systems.

## Main definitions

* `AGP.Grid.faultReal`: the realization of a pattern of Pauli faults.
* `AGP.Grid.locEquiv`: the labels of the locations as their numbers.

## Main statements

* `AGP.Grid.out_faultReal`: its outcome distribution is the Born rule of the circuit.
* `AGP.Grid.realizedAlong_kitOf`: **the noisy placed circuit is realized in the noisy circuit on
  the grid**, location by location.
* `AGP.Grid.lev_onGridInTime`, `AGP.Grid.lev_onLines`: **every level of the simulation is a noisy
  circuit on the square grid, or on two of its rows, in time steps.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.2, 14.1, Sections 12.3 and 15.2.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk wend WPre wpost Fault kraus kprod qrec qupd flipOf PrepFirst)
open HilbertStrip HilbertMB HilbertMB.Kit MInj

/-! ### A location with its fault -/

/-- **A location without fault is an ideal location.** -/
theorem idealCM_faultOp {Q B R : Type} [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype R]
    [DecidableEq R] {κ κ' : Q → B} (hκ : Function.Injective κ) (β mv : Bool) (op : CSSTower.Op Q)
    (h : NextSeat κ κ' mv op) {f : Fault} (hf : f = 0) :
    IdealCM ⟨_, fun k => Kit.lift (sysOf hκ β mv op h) ((shOf β mv op).gate k)⟩
      (KFam.extOne (R := R) ⟨_, faultOp hκ β mv op h f⟩) (flipO β (flipOf β f) mv op) := by
  subst hf
  rw [show flipOf β 0 = false by cases β <;> rfl, flipO_false,
    show faultOp hκ β mv op h 0 = _ from funext (faultOp_zero hκ β mv op h)]
  exact idealCM_extOne _

/-- **A location acts on the state of the systems as on the state of its qubits**, summed over its
outcomes with the record `m` after it: if its Kraus operators `E k` act on the places of the qubits
as the operators `G b` on the qubits, `b` the bit of the outcome, a pure state of the qubits becomes
the mixture over `b` of the states after `G b`. -/
theorem sum_location {Q B L : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]
    [Fintype L] [DecidableEq L] {κ κ' : Q → B} {β mv : Bool} {op : CSSTower.Op Q}
    {E : (shOf β mv op).O → Matrix (B → F2) (B → F2) ℂ} {G : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    (hE : ∀ k, E k * isoM κ = isoM κ' * G ((shOf β mv op).bit k))
    (hG : (∀ q, op ≠ .prep q ∧ op ≠ .meas q) → G true = 0) (c : Bool) (l : L) (r m : L → Bool)
    (v : (Q → F2) → ℂ) :
    (∑ k, if updOf β l mv op ((shOf β mv op).vis (flipO β c mv op k)) r = m then
      (E k ⊗ₖ (1 : Matrix (B → Unit) (B → Unit) ℂ)) * pureSt (isoM κ *ᵥ v) *
        (E k ⊗ₖ (1 : Matrix (B → Unit) (B → Unit) ℂ))ᴴ else 0) =
      ∑ b, if qupd l op (b + c) r = m then pureSt (isoM κ' *ᵥ (G b *ᵥ v)) else 0 := by
  rw [← sum_outcomes β mv op _ fun h => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [updOf_flipO, conj_pureSt, mulVec_mulVec, hE, ← mulVec_mulVec]
  · simp [hG h, pureSt]

/-! ### The realization of a pattern of Pauli faults -/

section Law

variable {Out : Type} {C : CSSTower.Circuit Out} {σ : C.L → Sch}
  {hw : Walk σ (fun _ => none) C.prog} {h2 : 2 ≤ C.prog.length}

variable (hw h2) in
/-- **The Kraus operators of a location of the circuit on the grid** with the Pauli faults `F`. -/
noncomputable def kOp (F : C.L → Fault) (j : Fin (C.prog.length - 2 + 2))
    (k : ((kitOf C σ hw h2).circ.cm).O j) :
    Matrix (C.Q × Fin (C.prog.length + 1) → F2) (C.Q × Fin (C.prog.length + 1) → F2) ℂ :=
  faultOp (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j))
    (F (C.prog[j.val]'(lt_length h2 j)).1) k

variable (hw h2) in
/-- **A pattern of Pauli faults as a realization of the noisy circuit on the grid**: after every
location the Pauli operator of its fault acts on its systems, and a measured bit may be flipped;
there is no environment. -/
noncomputable def faultReal (F : C.L → Fault) (Φ : Finset (Fin (C.prog.length - 2 + 2)))
    (hF : ∀ j ∉ Φ, F (C.prog[j.val]'(lt_length h2 j)).1 = 0) :
    (kitOf C σ hw h2).circ.cm.ViewLocalRealization (kitOf C σ hw h2).circ.blk Unit Φ where
  env := 1
  env_psd := PosSemidef.one
  env_trace := by simp
  I := (kitOf C σ hw h2).circ.cm.O
  op j _ k := kOp hw h2 F j k ⊗ₖ 1
  outc j _ k := flipO _ (flipOf _ (F (C.prog[j.val]'(lt_length h2 j)).1)) _ _ k
  tp j _ := (KFam.idealOn_extOne ⟨_, kOp hw h2 F j⟩).isTP
    (sum_faultOp (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j)) _)
  ideal j hj _ := idealCM_faultOp (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j))
    (hF j hj)
  loc_local j _ k := isBlockLocal_kronecker
    (isSupportedOn_faultOp (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j)) _ k)
    (Matrix.isSupportedOn_one _)

variable {F : C.L → Fault} {Φ : Finset (Fin (C.prog.length - 2 + 2))}
  {hF : ∀ j ∉ Φ, F (C.prog[j.val]'(lt_length h2 j)).1 = 0}

variable (σ F) in
/-- The state of the systems in the branch `ω` after `t` locations, not normalized. -/
noncomputable def branchV (t : ℕ) (ω : C.L → Bool) :
    (C.Q × Fin (C.prog.length + 1) → F2) → ℂ :=
  isoM (seat σ C.prog t) *ᵥ (kprod C.basis F (C.prog.take t) ω *ᵥ Pi.single 0 1)

/-- The state `|0…0⟩` of the qubits on their places. -/
theorem isoM_mulVec_zero {Q B : Type} [Fintype Q] [DecidableEq Q] [Fintype B]
    {κ : Q → B} (hκ : Function.Injective κ) :
    isoM κ *ᵥ (Pi.single 0 1 : (Q → F2) → ℂ) = Pi.single 0 1 := by
  have h0 : ext κ (0 : Q → F2) = 0 := by
    funext z
    by_cases hz : z ∈ Set.range κ
    · obtain ⟨q, rfl⟩ := hz
      exact congrFun (ext_comp hκ 0) q
    · exact ext_off _ hz
  funext x
  simp [Matrix.mulVec_single, isoM, h0, Pi.single_apply]

/-- The norm of a state of the qubits on their places. -/
theorem sum_norm_isoM {Q B : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]
    {κ : Q → B} (hκ : Function.Injective κ) (v : (Q → F2) → ℂ) :
    ∑ x, ‖(isoM κ *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  have h : ∀ {T : Type} [Fintype T] (w : T → ℂ), ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro T _ w
    simp [dotProduct, Complex.conj_mul']
  have h1 : ((∑ x, ‖(isoM κ *ᵥ v) x‖ ^ 2 : ℝ) : ℂ) = (∑ x, ‖v x‖ ^ 2 : ℝ) := by
    rw [h, h, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, isoM_iso hκ, one_mulVec]
  exact_mod_cast h1

omit σ hw h2 in
/-- A location is not among the earlier ones. -/
theorem notMem_take {t : ℕ} (ht : t < C.prog.length) :
    (C.prog[t]).1 ∉ (C.prog.take t).map Prod.fst := by
  have h5 := C.nodup
  rw [← List.take_append_drop t C.prog, List.drop_eq_getElem_cons ht, List.map_append,
    List.nodup_append] at h5
  exact fun h6 => h5.2.2 _ h6 _ (List.mem_cons_self ..) rfl

/-- **The outcome distribution of a pattern of Pauli faults on the grid is the Born rule of the
circuit with these faults.** -/
theorem out_faultReal [DecidableEq Out]
    (hcx : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false) :
    (faultReal hw h2 F Φ hF).toViewRealization.out = C.bornLaw F := by
  funext o
  have hn : C.prog.length - 2 + 2 = C.prog.length := by omega
  refine (out_eq_sum_paths (faultReal hw h2 F Φ hF) (rd := C.readout) rfl rfl rfl rfl
    (lab := fun j => (C.prog[j.val]'(lt_length h2 j)).1)
    (r := fun t ω => qrec C.basis F (C.prog.take t) ω) (W := branchV σ F)
    (C.length_prog.symm.trans hn.symm) (fun _ => rfl)
    (fun ω => (congrArg _ (one_mulVec _)).trans (isoM_mulVec_zero (seat_injective 0)))
    (fun j ω m => ?_) o).trans ?_
  · have ht : j.val < C.prog.length := lt_length h2 j
    have h5 : C.prog.take (j.val + 1) = C.prog.take j.val ++ [C.prog[j.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht]
      rfl
    simp only [branchV, h5, CSSTower.qrec_snoc, CSSTower.kprod_snoc, Function.update_self,
      CSSTower.qrec_update _ _ (notMem_take ht), CSSTower.kprod_update _ _ (notMem_take ht),
      ← mulVec_mulVec]
    exact sum_location (fun k => faultOp_mul_isoM (seat_injective j.val) (fun a c h h6 =>
      hcx _ a c h (by rw [← h6]; exact List.getElem_mem ht)) (nextSeat hw ht) _ k)
      (fun h => by rw [kraus, baseKraus_true h, Matrix.mul_zero]) _ _ _ m _
  · change (∑ ω, if C.readout (qrec C.basis F (C.prog.take (C.prog.length - 2 + 2)) ω) = o then
      ∑ x, ‖branchV σ F (C.prog.length - 2 + 2) ω x‖ ^ 2 else 0) = _
    rw [hn, CSSTower.Circuit.bornLaw, Finset.sum_filter, List.take_length]
    refine Finset.sum_congr rfl fun ω _ => ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [branchV, List.take_length, sum_norm_isoM (seat_injective _), CSSTower.Circuit.branchProb]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Complex.normSq_eq_norm_sq, Matrix.mulVec_single, CSSTower.Circuit.krausOf]
    simp

end Law

/-! ### The noisy circuits -/

/-- **In a circuit with a walk every `CNOT` and every measurement acts on prepared qubits.** -/
theorem prepFirst_of_walk {Q L : Type} [DecidableEq Q] {σ : L → Sch} :
    ∀ (P : List (L × CSSTower.Op Q)) (s : Q → QSt) (S : Set Q), Walk σ s P →
      (∀ q t p, s q = live t p → q ∈ S) → PrepFirst S P
  | [], _, _, _, _ => trivial
  | (l, .prep q) :: P, s, S, h, hS => prepFirst_of_walk P _ (insert q S) h.2 fun q' t p hq' => by
      by_cases h1 : q' = q
      · exact Or.inl h1
      · exact Or.inr (hS q' t p (by simpa [wpost, h1] using hq'))
  | (l, .wait q) :: P, s, S, h, hS => prepFirst_of_walk P _ _ h.2 fun q' t p hq' => by
      by_cases h1 : q' = q
      · exact h1 ▸ hS q _ _ h.1
      · exact hS q' t p (by simpa [wpost, h1] using hq')
  | (l, .meas q) :: P, s, S, h, hS =>
      ⟨hS q _ _ h.1.2, prepFirst_of_walk P _ _ h.2 fun q' t p hq' => by
        by_cases h1 : q' = q
        · subst h1
          simp [wpost] at hq'
        · exact hS q' t p (by simpa [wpost, h1] using hq')⟩
  | (l, .cnot a c hac) :: P, s, S, h, hS =>
      ⟨hS a _ _ h.1.2.1, hS c _ _ h.1.2.2, prepFirst_of_walk P _ _ h.2 fun q' t p hq' => by
        by_cases h1 : q' = c
        · exact h1 ▸ hS c _ _ h.1.2.2
        · by_cases h3 : q' = a
          · exact h3 ▸ hS a _ _ h.1.2.1
          · exact hS q' t p (by simpa [wpost, h1, h3] using hq')⟩

section Noisy

variable {Out : Type} {C : CSSTower.Circuit Out} {σ : C.L → Sch}

/-- **The labels of the locations as their numbers.** -/
def locEquiv (h2 : 2 ≤ C.prog.length) : C.L ≃ Fin (C.prog.length - 2 + 2) :=
  (C.nodup.getEquivOfForallMemList _ C.complete).symm.trans
    (finCongr (by rw [List.length_map]; omega))

theorem locEquiv_apply (h2 : 2 ≤ C.prog.length) (j : Fin (C.prog.length - 2 + 2)) :
    locEquiv h2 (C.prog[j.val]'(lt_length h2 j)).1 = j := by
  rw [← Equiv.eq_symm_apply]
  simp [locEquiv]

variable [Fintype Out] [DecidableEq Out] {hw : Walk σ (fun _ => none) C.prog}
  {h2 : 2 ≤ C.prog.length}

/-- **The noisy placed circuit is realized in the noisy circuit on the grid**, with the locations
in their order: a pattern of Pauli faults has the outcome distribution of a realization with
completely positive maps on the systems of the same locations. -/
theorem realizedAlong_kitOf
    (hcx : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false) :
    (CSSTower.noisy C).RealizedAlong
      ((kitOf C σ hw h2).circ.cm.noisyViewAny (kitOf C σ hw h2).circ.blk)
      (locEquiv h2).toEmbedding ∅ := by
  rintro Φ ⟨F, hF⟩
  have hF' : ∀ j ∉ Φ.map (locEquiv h2).toEmbedding,
      F (C.prog[j.val]'(lt_length h2 j)).1 = 0 := fun j hj =>
    hF _ fun h => hj (mem_map.mpr ⟨_, h, locEquiv_apply h2 j⟩)
  exact ⟨_, ⟨Unit, faultReal hw h2 F _ hF'⟩, subset_union_right,
    (out_faultReal (hF := hF') hcx).trans
      (C.bornLaw_eq_lawOf (prepFirst_of_walk _ _ _ hw fun _ _ _ h => by simp at h) F)⟩

/-- The circuit on the grid has the ideal outcome distribution of the placed circuit. -/
theorem ideal_kitOf
    (hcx : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false) :
    (kitOf C σ hw h2).circ.cm.ideal = (CSSTower.noisy C).ideal := by
  have h := (faultReal hw h2 (0 : C.L → Fault) ∅ fun _ _ => rfl).toViewRealization
    |>.out_eq_ideal_of_empty
  exact h.symm.trans <| (out_faultReal hcx).trans <|
    C.bornLaw_zero (prepFirst_of_walk _ _ _ hw fun _ _ _ h => by simp at h)

end Noisy

/-! ### The levels of the simulation -/

section Levels

variable {Out : Type} {tw : Bool} {C : CSSTower.Circuit Out}

/-- A gadget has a location. -/
theorem gadE_ne_nil {Q : Type} : ∀ (tw b : Bool) (g : Option (Fin 4) × Bool) (op : CSSTower.Op Q),
    gadE tw b g op ≠ []
  | tw, b, g, .prep _ => (by decide +kernel : ∀ tw b d, prepG tw b d ≠ []) tw b _
  | tw, b, _, .meas _ => (by decide +kernel : ∀ tw b, measL tw b ≠ []) tw b
  | tw, _, g, .cnot _ _ _ => (by decide +kernel : ∀ tw d u, cnotL tw d u ≠ []) tw _ g.2
  | tw, _, g, .wait _ => (by decide +kernel : ∀ tw d u, goL tw d u ≠ []) tw g.1 g.2

/-- **The simulation has at least as many locations as the circuit.** -/
theorem card_le_ft (g : C.L → Option (Fin 4) × Bool) :
    Fintype.card C.L ≤ Fintype.card (ft C g tw).L := by
  have h1 : ∀ j, 0 < (gadAt C.prog C.basis g tw j).length := by
    intro j
    obtain ⟨⟨l, op⟩, hx, rfl⟩ := List.mem_map.mp (C.complete j)
    rw [List.length_pos_iff, gadAt, Compile.lookup_eq_of_mem C.nodup hx]
    exact gadE_ne_nil _ _ _ _
  exact Fintype.card_le_of_injective (β := (ft C g tw).L) (fun j => Sum.inr ⟨j, ⟨0, h1 j⟩⟩)
    fun j j' h => (Sigma.mk.inj (Sum.inr.inj h)).1

variable {x : (C : CSSTower.Circuit Out) × (C.L → Sch)}

theorem two_le_length_lev (h2 : 2 ≤ x.1.prog.length) : ∀ k, 2 ≤ (lev tw x k).1.prog.length
  | 0 => h2
  | k + 1 => by
    have h3 := two_le_length_lev h2 k
    rw [CSSTower.Circuit.length_prog] at h3 ⊢
    exact h3.trans (card_le_ft _)

variable [Fintype Out] [DecidableEq Out]

/-- **Every level of the simulation is a noisy circuit on the square grid in time steps**
(Gottesman, Definition 10.1, Section 15.2.2): for a placed circuit with at least two
locations, the level `k` is a circuit over the gate alphabet of the CSS circuits and the exchange of
two qubits, with gates between neighbours, a location on every system in use in every time step and
one system in use at every site at a time. Its locations are those of the level `k`, a pattern of
Pauli faults is a pattern of completely positive maps on the systems of the same locations with the
same outcome distribution, and the ideal circuits have the same outcome distribution. -/
theorem lev_onGridInTime (h : Placed tw x.1 x.2) (h2 : 2 ≤ x.1.prog.length) (k : ℕ) :
    ∃ (s : KSpec cssAlphabet Out) (e : (lev tw x k).1.L ≃ Fin (s.n + 2)), s.OnGridInTime ∧
      (CSSTower.noisy (lev tw x k).1).RealizedAlong (s.circ.cm.noisyViewAny s.circ.blk)
        e.toEmbedding ∅ ∧
      s.circ.cm.ideal = (CSSTower.noisy (lev tw x k).1).ideal :=
  have h3 := h.lev k
  ⟨kitOf _ _ h3.1.2.1 (two_le_length_lev h2 k), locEquiv (two_le_length_lev h2 k),
    kitOf_onGridInTime h3.1.2.2.1, realizedAlong_kitOf h3.1.1, ideal_kitOf h3.1.1⟩

/-- **Every level of the simulation on two lines is a noisy circuit on two rows of the square grid
in time steps** (Gottesman, Section 15.2.2): the statement `AGP.Grid.lev_onGridInTime` with
the sites of all locations in the rows `0` and `1`. -/
theorem lev_onLines (h : Placed true x.1 x.2) (h2 : 2 ≤ x.1.prog.length) (k : ℕ) :
    ∃ (s : KSpec cssAlphabet Out) (e : (lev true x k).1.L ≃ Fin (s.n + 2))
      (site : s.B → ℕ × ℕ) (τ : Fin (s.n + 2) → ℕ),
      s.circ.prog.IsSched id τ ∧ s.circ.prog.IsFull τ ∧
      (∀ x y q, s.circ.prog.InUse τ x q → s.circ.prog.InUse τ y q → site x = site y → x = y) ∧
      (∀ i c c', c ≠ c' →
        Geometry.GridAdj (site (s.circ.prog.pos i c)) (site (s.circ.prog.pos i c'))) ∧
      (∀ i c, (site (s.circ.prog.pos i c)).2 < 2) ∧
      (CSSTower.noisy (lev true x k).1).RealizedAlong (s.circ.cm.noisyViewAny s.circ.blk)
        e.toEmbedding ∅ ∧
      s.circ.cm.ideal = (CSSTower.noisy (lev true x k).1).ideal := by
  have h3 := h.lev k
  have h4 := two_le_length_lev (tw := true) h2 k
  obtain ⟨site, h5, h6, h7⟩ := exists_site_of_blk (hw := h3.1.2.1) (h2 := h4) mem_blk_kitOf
    h3.1.2.2.1
  exact ⟨kitOf _ _ h3.1.2.1 h4, locEquiv h4, site, timeOf _ h4, isSched_kitOf,
    isFull_of_blk (hw := h3.1.2.1) mem_blk_kitOf, h5, h6,
    fun i c => h7 (h3.1.2.2.2 rfl) i _ (mem_map_of_mem _ (mem_univ c)), realizedAlong_kitOf h3.1.1,
    ideal_kitOf h3.1.1⟩

end Levels

end Grid

end AGP

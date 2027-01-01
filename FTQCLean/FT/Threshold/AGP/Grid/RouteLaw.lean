/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.RouteCirc

/-!
# The routed circuit has the outcome distribution of the circuit

The routed circuit `AGP.Grid.routeC` of a universal circuit has the locations of the circuit, and
between them rests and moves, which do nothing without faults. So its outcome distribution is that
of the circuit (`AGP.Grid.bornLaw_route`). A Pauli fault at the arrival of an input state acts as a
Pauli operator on this state (`AGP.Grid.physLaw_route`): faults that are confined to the arrivals
change the input of the circuit only.

## Main statements

* `AGP.Grid.run_skip`: the records of a program with inserted rests.
* `AGP.Grid.physLaw_route`: **the outcome distribution of the routed circuit with faults at the
  arrivals** is that of the circuit on the input state with these Pauli operators.
* `AGP.Grid.bornLaw_route`: **the routed circuit has the outcome distribution of the circuit.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2, 13.4 and 15.2.2.
-/

open Finset Matrix

namespace AGP

namespace Grid

open CSSTower (Sch Fault PF PSt run step toF pmat)

/-! ### Runs of programs with rests -/

section Runs

variable {Q L L' : Type} [DecidableEq Q] [DecidableEq L] [DecidableEq L']

/-- Rests record nothing, and add to every qubit a flip that depends on the faults only. -/
theorem run_wait : ∀ {P : List (L × CSSTower.Op Q)}, (∀ x ∈ P, ∃ q, x.2 = .wait q) →
    ∀ (β : L → Bool) (F : L → PF) (ω : L → Bool) (s : PSt Q L),
      run β P F ω s = ⟨s.v + (run 0 P F 0 0).v, s.r⟩
  | [], _, _, _, _, s => by
    change s = ⟨s.v + 0, s.r⟩
    rw [add_zero]
  | (l, op) :: P, h, β, F, ω, s => by
    obtain ⟨q, hq⟩ := h _ List.mem_cons_self
    obtain rfl : op = .wait q := hq
    have ih := run_wait fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [CSSTower.run_cons, CSSTower.run_cons, ih, ih 0 F 0 (step _ _ _ _ _ _)]
    simp only [step, PSt.mk.injEq, and_true]
    rw [← add_assoc]
    congr 1
    funext q'
    by_cases hq : q' = q
    · subst hq
      simp
    · simp [Function.update_of_ne hq]

/-- The flip of a qubit whose rests have no fault is zero. -/
theorem run_wait_eq_zero {q : Q} : ∀ {P : List (L × CSSTower.Op Q)} (β : L → Bool) (F : L → PF)
    (ω : L → Bool) (s : PSt Q L), (∀ x ∈ P, ∃ q, x.2 = .wait q) →
    (∀ x ∈ P, q ∈ x.2.supp → F x.1 = 0) → (run β P F ω s).v q = s.v q
  | [], _, _, _, _, _, _ => rfl
  | (l, op) :: P, β, F, ω, s, h, hF => by
    obtain ⟨q₀, hq⟩ := h _ List.mem_cons_self
    obtain rfl : op = .wait q₀ := hq
    rw [CSSTower.run_cons, run_wait_eq_zero β F ω _ (fun x hx => h x (List.mem_cons_of_mem _ hx))
      fun x hx => hF x (List.mem_cons_of_mem _ hx)]
    by_cases hq : q = q₀
    · subst hq
      have h1 : F l = 0 := hF _ List.mem_cons_self (by simp [CSSTower.Op.supp])
      simp [step, h1]
    · simp [step, Function.update_of_ne hq]

/-- **The records of a program with inserted rests**: `m` gives the location of the program `P`
that a location carries out, and `lab` the place of a location of `P`. -/
theorem run_skip {m : L' → Option L} {lab : L → L'} (hm : ∀ i l, m i = some l ↔ lab l = i)
    {b' : L' → Bool} {b : L → Bool} {F : L' → PF} {ω : L' → Bool} :
    ∀ (P : List (L' × CSSTower.Op Q)) (s' : PSt Q L') (s : PSt Q L),
      (∀ x ∈ P, F x.1 = 0 ∧ (m x.1 = none → ∃ q, x.2 = .wait q) ∧
        ∀ l, m x.1 = some l → b' x.1 = b l) →
      s'.v = s.v → (∀ l, s'.r (lab l) = s.r l) →
      ∀ l, (run b' P F ω s').r (lab l) =
        (run b (P.filterMap fun x => (m x.1).map fun l => (l, x.2)) 0 (ω ∘ lab) s).r l
  | [], _, _, _, _, h => h
  | (i, op) :: P, s', s, hP, hv, hr => by
    obtain ⟨hF, h1, h2⟩ := hP _ List.mem_cons_self
    simp only at hF h1 h2
    have hP' := fun x hx => hP x (List.mem_cons_of_mem (i, op) hx)
    rw [CSSTower.run_cons, List.filterMap_cons]
    simp only [hF]
    cases hi : m i with
    | none =>
      obtain ⟨q, rfl⟩ := h1 hi
      refine run_skip hm P _ _ hP' ?_ hr
      simp [step, hv]
    | some l =>
      obtain rfl : lab l = i := (hm i l).mp hi
      have hinj : ∀ l', lab l' = lab l ↔ l' = l := fun l' =>
        ⟨fun h => Option.some_injective _ (((hm _ l').mpr h).symm.trans hi), fun h => h ▸ rfl⟩
      simp only [Option.map_some, CSSTower.run_cons, Pi.zero_apply, Function.comp_apply]
      rw [h2 l hi]
      refine run_skip hm P _ _ hP' ?_ ?_
      · cases op <;> cases b l <;> simp [step, hv]
      · intro l'
        cases op with
        | meas q =>
          cases b l with
          | true => simpa [step] using hr l'
          | false =>
            by_cases hl : l' = l
            · subst hl
              simp [step, hv]
            · simp [step, Function.update_of_ne hl, Function.update_of_ne ((hinj l').not.mpr hl),
                hr l']
        | cnot a c hac => cases b l <;> simpa [step] using hr l'
        | _ => simpa [step] using hr l'

end Runs

/-! ### The records of the routed circuit -/

section Law

variable {Out : Type} {V : BS5Tower.UCirc Out}

/-- The locations that carry out the same operation are equal, and every operation is carried
out. -/
theorem exists_lab (V : BS5Tower.UCirc Out) :
    ∃ lab : V.C.L → (routeX V).1.L, ∀ i l, mainL V i = some l ↔ lab l = i := by
  have h1 : (ents V).filterMap (fun x => x.2.2.1) = V.C.prog.map Prod.fst := by
    have h2 : (births (L := V.C.L) (col V) ((qbs V).filter (isIn V))).filterMap
        (fun x => x.2.2.1) = [] := List.filterMap_eq_nil_iff.mpr fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      rfl
    have h3 := congrArg (List.map Prod.fst) (ent_route (e := col V) (U := qbs V) (τ := clock V)
      V.rk V.C.prog 1 (isIn V)).2
    rw [ents, List.filterMap_append, h2, List.nil_append, ← h3, List.map_filterMap]
    refine congrArg (List.filterMap · _) (funext fun x => ?_)
    simp only [carry, Option.map_map]
    exact Option.map_id'.symm
  have h2 : ∀ i j l, mainL V i = some l → mainL V j = some l → i = j := by
    have h3 := V.C.nodup
    rw [← h1, List.Nodup, List.pairwise_filterMap] at h3
    intro i j l hi hj
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact List.pairwise_iff_get.mp h3 i j hlt l hi l hj rfl
    · exact List.pairwise_iff_get.mp h3 j i hlt l hj l hi rfl
  have h3 : ∀ l, ∃ i, mainL V i = some l := fun l => by
    have h4 := V.C.complete l
    rw [← h1, List.mem_filterMap] at h4
    obtain ⟨x, hx, h5⟩ := h4
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨i, h5⟩
  choose lab hlab using h3
  exact ⟨lab, fun i l => ⟨fun h => h2 _ _ l (hlab l) h, fun h => h ▸ hlab l⟩⟩

theorem readL_eq {lab : V.C.L → (routeX V).1.L} (hm : ∀ i l, mainL V i = some l ↔ lab l = i)
    (r : (routeX V).1.L → Bool) : readL V r = r ∘ lab := by
  funext l
  have h : (∃ i, mainL V i = some l ∧ r i = true) ↔ r (lab l) = true :=
    ⟨fun ⟨i, h1, h2⟩ => (hm i l).mp h1 ▸ h2, fun h => ⟨_, (hm _ l).mpr rfl, h⟩⟩
  simp only [readL, h, Function.comp_apply]
  exact Bool.decide_eq_true

variable (V) in
/-- The bases of the routed circuit on a record of the circuit. -/
noncomputable def baseR (κ : V.C.L → Bool) (i : (routeX V).1.L) : Bool :=
  (mainL V i).elim false (V.bas κ)

/-- **The program of the physical routed circuit**: rests of the input qubits, where they arrive,
and then a program with inserted rests that carries out the circuit. -/
theorem exists_split (V : BS5Tower.UCirc Out) :
    ∃ B R : List (Fin (ents V).length × CSSTower.Op V.C.Q),
      (arrC (routeX V).1 (routeX V).2).prog = B ++ R ∧
      (∀ x ∈ B, ∃ q, x.2 = .wait q ∧ (x.1, .prep q) ∈ (routeX V).1.prog ∧
        arrives (routeS V x.1).1 (.prep q : CSSTower.Op V.C.Q) = true) ∧
      (∀ x ∈ R, (mainL V x.1 = none → ∃ q, x.2 = .wait q) ∧
        arrives ((ents V).get x.1).1.1 ((ents V).get x.1).2.1 = false) ∧
      R.filterMap (fun x => (mainL V x.1).map fun l => (l, x.2)) = V.C.prog := by
  obtain ⟨P, hP⟩ : ∃ P : List (Fin (ents V).length × CSSTower.Op V.C.Q),
      P = (List.finRange (ents V).length).map
        fun i => (i, unp ((ents V).get i).1.1 ((ents V).get i).2.1) := ⟨_, rfl⟩
  have hP0 : (arrC (routeX V).1 (routeX V).2).prog = P := hP ▸ List.map_map ..
  set n := (births (L := V.C.L) (col V) ((qbs V).filter (isIn V))).length with hn
  have h1 : P.map (fun x => (ents V).get x.1) = ents V := by
    rw [hP, List.map_map]
    exact (map_get_finRange (ents V) id).trans (List.map_id _)
  have h2 : ∀ x ∈ P, x.2 = unp ((ents V).get x.1).1.1 ((ents V).get x.1).2.1 := fun x hx => by
    rw [hP] at hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    rfl
  have hB : (P.take n).map (fun x => (ents V).get x.1) =
      births (col V) ((qbs V).filter (isIn V)) := by
    refine List.map_take.trans ((congrArg (List.take n) h1).trans ?_)
    rw [ents, hn, List.take_left]
  have hR : (P.drop n).map (fun x => (ents V).get x.1) =
      route (col V) (qbs V) (clock V) V.rk 1 (isIn V) V.C.prog := by
    refine List.map_drop.trans ((congrArg (List.drop n) h1).trans ?_)
    rw [ents, hn, List.drop_left]
  refine ⟨P.take n, P.drop n, hP0.trans (List.take_append_drop n P).symm, fun x hx => ?_,
    fun x hx => ?_, ?_⟩
  · have h3 : (ents V).get x.1 ∈ births (L := V.C.L) (col V) ((qbs V).filter (isIn V)) :=
      hB ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨q, -, h4⟩ := List.mem_map.mp h3
    have h5 := h2 x (List.mem_of_mem_take hx)
    rw [← h4] at h5
    refine ⟨q, h5, List.mem_map.mpr ⟨x.1, List.mem_finRange _, ?_⟩, ?_⟩
    · exact congrArg (Prod.mk x.1) (congrArg (fun e : REnt V.C.Q V.C.L => e.2.1) h4.symm)
    · change arrives ((ents V).get x.1).1.1 (.prep q : CSSTower.Op V.C.Q) = true
      rw [← h4]
      rfl
  · have h3 : (ents V).get x.1 ∈ route (col V) (qbs V) (clock V) V.rk 1 (isIn V) V.C.prog :=
      hR ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
    have h5 := h2 x (List.mem_of_mem_drop hx)
    obtain ⟨y, -, -, h6⟩ := (ent_route V.rk V.C.prog 1 (isIn V)).1 _ h3
    rcases h6 with ⟨h6, q, h7⟩ | ⟨h6, h7, h8⟩
    · rw [h7] at h5 ⊢
      exact ⟨fun _ => ⟨q, h5⟩, rfl⟩
    · refine ⟨fun h => absurd (h.symm.trans h6) (by simp), ?_⟩
      rw [h7]
      exact h8
  · have h3 := (ent_route (e := col V) (U := qbs V) (τ := clock V) V.rk V.C.prog 1 (isIn V)).2
    rw [← hR, List.filterMap_map] at h3
    refine Eq.trans (List.filterMap_congr rfl fun x hx => ?_) h3
    rw [h2 x (List.mem_of_mem_drop hx)]
    rfl

/-- **Faults at the arrivals only**: they are zero everywhere else. -/
def AtArr (V : BS5Tower.UCirc Out) (F : (routeX V).1.L → Fault) : Prop :=
  ∀ i, arrives ((ents V).get i).1.1 ((ents V).get i).2.1 = false → F i = 0

/-- **The records of the routed circuit with faults at the arrivals** are those of the circuit
from the point that these faults flip. -/
theorem exists_grecord_route {lab : V.C.L → (routeX V).1.L}
    (hm : ∀ i l, mainL V i = some l ↔ lab l = i) {F : (routeX V).1.L → Fault} (hF : AtArr V F) :
    ∃ a b : V.C.Q → Bool, (∀ q, (∀ i, (i, CSSTower.Op.prep q) ∈ (routeX V).1.prog →
        arrives (routeS V i).1 (.prep q : CSSTower.Op V.C.Q) = true → F i = 0) →
          a q = false ∧ b q = false) ∧
      ∀ (κ : V.C.L → Bool) (u v : V.C.Q → Bool) (ω : (routeX V).1.L → Bool),
        CSSInput.grecord (BS5Tower.reb (arrC (routeX V).1 (routeX V).2) (baseR V κ) (readL V)) u v
            F ω ∘ lab =
          CSSInput.grecord (CSSInput.rebase V.C (V.bas κ)) (u + a) (v + b) 0
            (ω ∘ lab) := by
  obtain ⟨B, R, hBR, hB, hR, hRP⟩ := exists_split V
  have hB' : ∀ x ∈ B, ∃ q, x.2 = .wait q := fun x hx => (hB x hx).imp fun q h => h.1
  have key : ∀ (b' : (routeX V).1.L → Bool) (b : V.C.L → Bool) (φ : (routeX V).1.L → PF),
      (∀ x ∈ R, φ x.1 = 0) → (∀ i l, mainL V i = some l → b' i = b l) →
      ∀ (u : V.C.Q → Bool) (ω : (routeX V).1.L → Bool) (l : V.C.L),
        (run b' (arrC (routeX V).1 (routeX V).2).prog φ ω ⟨u, 0⟩).r (lab l) =
          (run b V.C.prog 0 (ω ∘ lab) ⟨u + (run 0 B φ 0 0).v, 0⟩).r l :=
    fun b' b φ hφ hb u ω l => by
      have h1 := run_skip hm (b' := b') (b := b) (F := φ) (ω := ω) R
        ⟨u + (run 0 B φ 0 0).v, 0⟩ ⟨u + (run 0 B φ 0 0).v, 0⟩
        (fun x hx => ⟨hφ x hx, (hR x hx).1, hb x.1⟩) rfl (fun _ => rfl) l
      rw [hRP] at h1
      rw [hBR, CSSTower.run_append, run_wait hB']
      exact h1
  refine ⟨(run 0 B (fun i => (F i).1) 0 0).v, (run 0 B (fun i => (F i).2) 0 0).v, fun q hq => ?_,
    fun κ u v ω => funext fun l => ?_⟩
  · have h1 : ∀ x ∈ B, q ∈ x.2.supp → F x.1 = 0 := fun x hx hqx => by
      obtain ⟨q', h2, h3, h4⟩ := hB x hx
      rw [h2] at hqx
      obtain rfl : q = q' := List.mem_singleton.mp hqx
      exact hq _ h3 h4
    exact ⟨run_wait_eq_zero _ _ _ _ hB' fun x hx hqx => by rw [h1 x hx hqx]; rfl,
      run_wait_eq_zero _ _ _ _ hB' fun x hx hqx => by rw [h1 x hx hqx]; rfl⟩
  · have hFR : ∀ x ∈ R, F x.1 = 0 := fun x hx => hF x.1 (hR x hx).2
    have hbas : baseR V κ (lab l) = V.bas κ l := by
      change (mainL V (lab l)).elim false (V.bas κ) = _
      rw [(hm _ l).mpr rfl]
      rfl
    have hbas' : ∀ i l, mainL V i = some l → baseR V κ i = V.bas κ l := fun i l h => by
      change (mainL V i).elim false (V.bas κ) = _
      rw [h]
      rfl
    change (if baseR V κ (lab l) then _ else _) = if V.bas κ l then _ else _
    rw [hbas]
    split_ifs
    · exact key (fun i => !baseR V κ i) (fun l => !V.bas κ l) (fun i => (F i).2)
        (fun x hx => by rw [hFR x hx]; rfl) (fun i l h => by rw [hbas' i l h]) v ω l
    · exact key (baseR V κ) (V.bas κ) (fun i => (F i).1) (fun x hx => by rw [hFR x hx]; rfl)
        hbas' u ω l

/-! ### The outcome distribution -/

/-- **The Born rule for the routed circuit with faults at the arrivals**, for bases on a fixed
record. -/
theorem bornLawI_route {lab : V.C.L → (routeX V).1.L}
    (hm : ∀ i l, mainL V i = some l ↔ lab l = i) {F : (routeX V).1.L → Fault} {a b : V.C.Q → Bool}
    {κ : V.C.L → Bool} (h : ∀ (u v : V.C.Q → Bool) (ω : (routeX V).1.L → Bool),
      CSSInput.grecord (BS5Tower.reb (arrC (routeX V).1 (routeX V).2) (baseR V κ) (readL V)) u v
          F ω ∘ lab =
        CSSInput.grecord (CSSInput.rebase V.C (V.bas κ)) (u + a) (v + b) 0 (ω ∘ lab))
    (ρ : Matrix (V.C.Q → F2) (V.C.Q → F2) ℂ) :
    CSSInput.bornLawI (BS5Tower.reb (arrC (routeX V).1 (routeX V).2) (baseR V κ) (readL V)) ρ F
        κ =
      CSSInput.recDistI (CSSInput.rebase V.C (V.bas κ))
        (pmat (toF a) (toF b) * ρ * (pmat (toF a) (toF b))ᴴ) 0 κ := by
  set C' := BS5Tower.reb (arrC (routeX V).1 (routeX V).2) (baseR V κ) (readL V) with hC'
  set C₀ : CSSTower.Circuit (V.C.L → Bool) := BS5Tower.reb V.C (V.bas κ) id with hC₀
  have hinj : Function.Injective lab := fun l l' hl => Option.some_injective _
    (((hm _ l).mpr hl).symm.trans ((hm _ l').mpr rfl))
  have h1 : CSSInput.recDistI (CSSInput.rebase V.C (V.bas κ))
      (pmat (toF a) (toF b) * ρ * (pmat (toF a) (toF b))ᴴ) 0 κ =
      CSSInput.bornLawI C₀ (pmat (toF a) (toF b) * ρ * (pmat (toF a) (toF b))ᴴ) 0 κ := by
    exact ((Finset.sum_ite_eq' Finset.univ κ _).trans (ite_eq_left (mem_univ _))).symm
  rw [h1, CSSInput.bornLawI_eq_wtr, CSSInput.bornLawI_eq_wtr]
  congr 1
  have h2 : ∀ u v, CSSInput.wtr C' F (fun r => if C'.readout r = κ then 1 else 0)
      (CSSTower.ppoB u v) = CSSInput.wtr C₀ 0 (fun r => if C₀.readout r = κ then 1 else 0)
        (CSSTower.ppoB (u + a) (v + b)) := fun u v => by
    rw [CSSInput.wtr_ppoB, CSSInput.wtr_ppoB]
    refine (BS5Tower.lawOf_eq_avg (fun ω => C'.readout (CSSInput.grecord C' u v F ω)) κ).symm.trans
      (Eq.trans ?_ (BS5Tower.lawOf_eq_avg
        (fun ω => C₀.readout (CSSInput.grecord C₀ (u + a) (v + b) 0 ω)) κ))
    congr 1
    have h3 : (fun ω => C'.readout (CSSInput.grecord C' u v F ω)) = fun ω =>
        (fun ω => C₀.readout (CSSInput.grecord C₀ (u + a) (v + b) 0 ω)) (ω ∘ lab) := by
      funext ω
      exact (readL_eq hm _).trans (h u v ω)
    let π : ((routeX V).1.L → Bool) →+ (V.C.L → Bool) :=
      { toFun := fun ω => ω ∘ lab
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hπ : Function.Surjective π := fun ω =>
      ⟨Function.extend lab ω 0, funext fun l => hinj.extend_apply ω 0 l⟩
    have h4 := CSSTower.lawOf_comp_add π hπ 0
      (fun ω => C₀.readout (CSSInput.grecord C₀ (u + a) (v + b) 0 ω))
    simp only [add_zero] at h4
    rw [h3]
    exact congrFun h4 κ
  have h3 : ∀ σ : Matrix (V.C.Q → F2) (V.C.Q → F2) ℂ,
      CSSInput.wtr C' F (fun r => if C'.readout r = κ then 1 else 0) σ =
        CSSInput.wtr C₀ 0 (fun r => if C₀.readout r = κ then 1 else 0)
          (pmat (toF a) (toF b) * σ * (pmat (toF a) (toF b))ᴴ) := fun σ => by
    have e1 : pmat (toF a) (toF b) * σ * (pmat (toF a) (toF b))ᴴ =
        ∑ p : (V.C.Q → Bool) × (V.C.Q → Bool), CSSInput.ppCoef σ p.1 p.2 •
          CSSTower.ppoB (p.1 + a) (p.2 + b) := by
      conv_lhs => rw [← CSSInput.sum_ppCoef_smul σ]
      rw [Fintype.sum_prod_type]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        CSSTower.pmat_conj_ppoB]
    have e2 : σ = ∑ p : (V.C.Q → Bool) × (V.C.Q → Bool), CSSInput.ppCoef σ p.1 p.2 •
        CSSTower.ppoB p.1 p.2 := by
      rw [Fintype.sum_prod_type, CSSInput.sum_ppCoef_smul]
    rw [e1, CSSInput.wtr_sum]
    conv_lhs => rw [e2]
    refine (CSSInput.wtr_sum C' F _ Finset.univ _ _).trans (sum_congr rfl fun p _ => ?_)
    rw [h2]
  exact h3 ρ

variable [DecidableEq Out]

/-- **Faults at the arrivals act on the input state** (Gottesman, Sections 13.2 and 13.4): the
outcome distribution of the routed circuit with Pauli faults at the arrivals of the input states is
that of the circuit on the input state with Pauli operators on the qubits whose arrival is
faulty. -/
theorem physLaw_route (h : Plain V) (tw : Bool) {F : (routeX V).1.L → Fault} (hF : AtArr V F) :
    ∃ a b : V.C.Q → Bool, (∀ q, (∀ i, (i, CSSTower.Op.prep q) ∈ (routeX V).1.prog →
        arrives (routeS V i).1 (.prep q : CSSTower.Op V.C.Q) = true → F i = 0) →
          a q = false ∧ b q = false) ∧
      ∀ o, (gl tw (freeR V) (causalB_route V) V.hρ 0).physLaw F o =
        ∑ κ, if V.C.readout κ = o then CSSInput.recDistI (CSSInput.rebase V.C (V.bas κ))
          (pmat (toF a) (toF b) * V.ρ * (pmat (toF a) (toF b))ᴴ) 0 κ else 0 := by
  obtain ⟨lab, hm⟩ := exists_lab V
  obtain ⟨a, b, hab, hrec⟩ := exists_grecord_route hm hF
  refine ⟨a, b, hab, fun o => ?_⟩
  refine (physLaw_gl_zero (tw := tw) (hc := causalB_route V) (hρ := V.hρ) free_routeC
    (routeB_eq h) F o).trans ?_
  let D (κ : V.C.L → Bool) (r : (routeX V).1.L → Bool) : ℝ := CSSInput.recDistI
    (BS5Tower.reb (arrC (routeX V).1 (routeX V).2) (baseR V κ) (readL V)) V.ρ F r
  have e1 : ∀ r : (routeX V).1.L → Bool, (if V.C.readout (readL V r) = o then D (readL V r) r
      else 0) = ∑ κ, if readL V r = κ then (if V.C.readout κ = o then D κ r else 0) else 0 :=
    fun r => by rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]
  refine (sum_congr rfl fun r _ => e1 r).trans (sum_comm.trans (sum_congr rfl fun κ _ => ?_))
  rw [← bornLawI_route hm (hrec κ) V.ρ, CSSInput.bornLawI]
  split_ifs with ho
  · rfl
  · simp

/-- **The routed circuit has the outcome distribution of the circuit** by the Born rule. -/
theorem bornLaw_route (h : Plain V) :
    (univ (causalB_route V) V.hρ).bornLaw = V.bornLaw := by
  funext o
  obtain ⟨a, b, hab, h1⟩ := physLaw_route h false (F := 0) fun _ _ => rfl
  obtain rfl : a = 0 := funext fun q => (hab q fun _ _ _ => rfl).1
  obtain rfl : b = 0 := funext fun q => (hab q fun _ _ _ => rfl).2
  refine (congrFun (ideal_gl_zero (tw := false) free_routeC (routeB_eq h)) o).symm.trans
    ((h1 o).trans ?_)
  have h2 : pmat (toF (0 : V.C.Q → Bool)) (toF (0 : V.C.Q → Bool)) = 1 := by
    ext s t
    simp [CSSTower.pmat_apply, Matrix.one_apply]
  simp only [h2, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rfl

end Law

end Grid

end AGP

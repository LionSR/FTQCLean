/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.InputBorn
import FTQCSkel.FT.Hamiltonian.PreFill

/-!
# Pauli faults before the preparation of a qubit

A Pauli fault at a prewait of `QHam.pfill D σ T` acts on a qubit before every location on it.
In the Heisenberg picture of the Born rule (`STower.Circuit.fourier_recDist`) the evolution of
the identity with a character of the records of `D`, pulled back to time `0`, acts only on the
qubits that are prepared initially (`STower.sback_fixP`), and a plain wait with a Pauli fault
on a qubit on which the evolved operator acts trivially changes nothing. So Pauli faults at the
prewaits do not change the distribution of the records of `D` (`QHam.recDist_pfill`), on any
input whose qubits outside `T` are prepared before use (`QHam.recDistI_pfill`).

The reordering: the program with its prewaits is the program `prewaits ++ D` sorted by the time
steps (`QHam.pprog_eq_sortP`), and sorting along a schedule does not change the Heisenberg
evolution (`QHam.pmatO_sback_sortP`).

## Main statements

* `QHam.pprog_eq_sortP`, `QHam.isSched_pall_append`: the reordering.
* `QHam.sback_pall`: the prewaits leave an operator trivial on their qubits unchanged.
* `QHam.recDist_pfill`, `QHam.bornLaw_pfill`: Pauli faults at the prewaits do not change the
  records of `D`, nor the outcome distribution.
* `QHam.recDistI_pfill`, `QHam.bornLawI_pfill`: the same on an input density matrix.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308), the proof of Theorem 15.5 (p. 309) and the qubits prepared late
(p. 312, L15808, where their waits are error-free); Lemma 14.5 for the Pauli-fault form of the
records.
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower MTower

section Prog

variable {L Q : Type} [Fintype L] [Fintype Q] [DecidableEq Q]

/-- **All the prewaits**, step after step. -/
noncomputable def pall (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q) :
    List ((L ⊕ PCell P τ T) × CSSTower.Op Q) :=
  (List.range (wsteps τ)).flatMap (pwaits P τ T)

/-- The locations of a program with the labels `Sum.inl l`. -/
def pinl {C : Type} (P : List (L × CSSTower.Op Q)) : List ((L ⊕ C) × CSSTower.Op Q) :=
  P.map fun x => (Sum.inl x.1, x.2)

/-- The prewaits of the step `j` have the time step `j`. -/
theorem ptime_of_mem_pwaits {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} {T : Set Q} {j : ℕ}
    {e : (L ⊕ PCell P τ T) × CSSTower.Op Q} (he : e ∈ pwaits P τ T j) :
    ptime P τ T e.1 = j :=
  ptime_of_mem_player (List.mem_append_left _ he)

/-- The prewaits: a plain wait on every prewait cell. -/
theorem mem_pall {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} {T : Set Q}
    {e : (L ⊕ PCell P τ T) × CSSTower.Op Q} :
    e ∈ pall P τ T ↔ ∃ c : PCell P τ T, e = (Sum.inr c, CSSTower.Op.wait c.val.2) := by
  simp only [pall, pwaits, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨j, -, c, -, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c.val.1, c.val.1.isLt, c, rfl, rfl⟩

/-- **The program with its prewaits is the program after all the prewaits, sorted by the time
steps.** -/
theorem pprog_eq_sortP (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q) :
    pprog P τ T = sortP (ptime P τ T) (wsteps τ) (pall P τ T ++ pinl P) := by
  rw [pprog, sortP]
  refine List.flatMap_congr fun j hj => ?_
  have hnil : ∀ i, i ≠ j → (pwaits P τ T i).filter (fun y => ptime P τ T y.1 = j) = [] :=
    fun i hij => List.filter_eq_nil_iff.mpr fun e he => by simp [ptime_of_mem_pwaits he, hij]
  obtain ⟨R1, R2, hR⟩ := List.append_of_mem hj
  have hlt := List.pairwise_lt_range (n := wsteps τ)
  rw [hR, List.pairwise_append, List.pairwise_cons] at hlt
  rw [List.filter_append, pall, List.filter_flatMap, hR, List.flatMap_append, List.flatMap_cons,
    List.flatMap_eq_nil_iff.mpr fun i hi => hnil i (by
      have := hlt.2.2 i hi j List.mem_cons_self; omega),
    List.flatMap_eq_nil_iff.mpr fun i hi => hnil i (by have := hlt.2.1.1 i hi; omega),
    List.filter_eq_self.mpr fun e he => by simp [ptime_of_mem_pwaits he]]
  simp only [player, pinl, List.filter_map, Function.comp_def, ptime_inl, List.nil_append,
    List.append_nil]
  rfl

/-- The time steps are a schedule of the program after all the prewaits. -/
theorem isSched_pall_append {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ)
    (T : Set Q) : IsSched (pall P τ T ++ pinl P) (ptime P τ T) := by
  rw [IsSched, List.pairwise_append]
  refine ⟨?_, List.pairwise_map.mpr hτ, fun x hx y hy hd => ?_⟩
  · rw [pall, List.pairwise_flatMap]
    refine ⟨fun j _ => ((pairwise_disjoint_player hτ T j).sublist
      (List.sublist_append_left _ _)).imp fun h h' => absurd h h', ?_⟩
    refine List.pairwise_lt_range.imp fun {i j} hij x hx y hy _ => ?_
    rw [ptime_of_mem_pwaits hx, ptime_of_mem_pwaits hy]
    exact hij
  · obtain ⟨c, rfl⟩ := mem_pall.mp hx
    obtain ⟨y, hyP, rfl⟩ := List.mem_map.mp hy
    simp only [opSupp, Finset.disjoint_singleton_left, not_not] at hd
    exact c.property.2 y hyP hd

omit [Fintype L] in
/-- **The Heisenberg evolution along relabelled locations** is the evolution along the
locations with the flags and faults read at `Sum.inl`. -/
theorem sback_pinl {C : Type} (β had ph dg a : L ⊕ C → Bool) (G : L ⊕ C → Fault)
    (P : List (L × CSSTower.Op Q)) (W : PW Q) :
    sback β had ph dg a G (pinl P) W =
      sback (fun l => β (.inl l)) (fun l => had (.inl l)) (fun l => ph (.inl l))
        (fun l => dg (.inl l)) (fun l => a (.inl l)) (fun l => G (.inl l)) P W := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    simp only [pinl, List.map_cons, sback_cons] at ih ⊢
    rw [ih]

/-- **The prewaits leave an operator trivial on their qubits unchanged**: plain waits with any
Pauli faults pass an evolved Pauli operator that acts trivially on their qubits, with no sign. -/
theorem sback_pall (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q)
    (β had ph dg a : L ⊕ PCell P τ T → Bool) (hβ : ∀ c, β (.inr c) = false)
    (hh : ∀ c, had (.inr c) = false) (hp : ∀ c, ph (.inr c) = false)
    (ha : ∀ c, a (.inr c) = false) (G : L ⊕ PCell P τ T → Fault) (w : PV Q)
    (hw : ∀ q ∉ T, w.2.1 q = false ∧ w.2.2 q = false) :
    sback β had ph dg a G (pall P τ T) (some w) = some w := by
  suffices h : ∀ l : List ((L ⊕ PCell P τ T) × CSSTower.Op Q), (∀ e ∈ l, e ∈ pall P τ T) →
      sback β had ph dg a G l (some w) = some w from h _ fun _ he => he
  intro l hl
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [sback_cons, ih fun e' he' => hl e' (List.mem_cons_of_mem _ he'), Option.bind_some]
    obtain ⟨c, rfl⟩ := mem_pall.mp (hl e List.mem_cons_self)
    dsimp only
    rw [hβ, hh, hp, ha, sstep_wait_false]
    obtain ⟨h1, h2⟩ := hw c.val.2 c.property.1
    have e : wsgn c.val.2 (G (.inr c)) w = wsgn c.val.2 (G (.inr c)) (0, 0, 0) :=
      wsgn_congr _ h1 h2
    rw [e]
    simp [wsgn, fsgn, addPh, sgn4]

/-- **The Heisenberg evolution of the program with its prewaits** is, as a matrix, the
evolution along the program followed by the evolution along all the prewaits. -/
theorem pmatO_sback_pprog {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ)
    (hP : (P.map Prod.fst).Nodup) (T : Set Q) (β had ph dg a : L ⊕ PCell P τ T → Bool)
    (G : L ⊕ PCell P τ T → Fault) (W : PW Q) :
    pmatO (sback β had ph dg a G (pprog P τ T) W) =
      pmatO (sback β had ph dg a G (pall P τ T)
        (sback (fun l => β (.inl l)) (fun l => had (.inl l)) (fun l => ph (.inl l))
          (fun l => dg (.inl l)) (fun l => a (.inl l)) (fun l => G (.inl l)) P W)) := by
  have hN : ∀ y ∈ pall P τ T ++ pinl P, ptime P τ T y.1 < wsteps τ :=
    fun y _ => ptime_lt _ _ _ _
  have hnd : ((pall P τ T ++ pinl P).map Prod.fst).Nodup := by
    have h := pprog_nodup P τ T hP
    rw [pprog_eq_sortP] at h
    exact ((sortP_perm _ hN).map _).nodup_iff.mp h
  rw [pprog_eq_sortP, pmatO_sback_sortP β had ph dg a G _ (isSched_pall_append hτ T) hN hnd,
    sback_append, sback_pinl]

end Prog

variable {Out : Type}

/-- **The Heisenberg evolution of the circuit with its prewaits** with a character `a` of the
records of `D`: the evolution of `D` with the faults of its locations, if the locations of `D`
act on prepared qubits and the qubits prepared initially are excluded. -/
theorem pmatO_sback_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (hσ : IsSched D.prog σ) {S : Set D.Q} (hST : S ⊆ T) (hD : PrepFirstH D.gates S D.prog)
    (a : D.L → Bool) (G : (pfill D σ T).L → Fault) :
    pmatO (sback (pfill D σ T).basis (pfill D σ T).had (pfill D σ T).ph (pfill D σ T).dg
        (Sum.elim a fun _ => false) G (pfill D σ T).prog (some (0, 0, 0))) =
      pmatO (sback D.basis D.had D.ph D.dg a (fun l => G (Sum.inl l)) D.prog
        (some (0, 0, 0))) := by
  have e := pmatO_sback_pprog hσ D.nodup T (Sum.elim D.basis fun _ => false)
    (Sum.elim D.had fun _ => false) (Sum.elim D.ph fun _ => false)
    (Sum.elim D.dg fun _ => false) (Sum.elim a fun _ => false) G (some (0, 0, 0))
  simp only [Sum.elim_inl] at e
  refine e.trans ?_
  cases hW : sback D.basis D.had D.ph D.dg a (fun l => G (Sum.inl l)) D.prog (some (0, 0, 0))
    with
  | none => exact congrArg pmatO (sback_none _ _ _ _ _ _ _)
  | some w =>
    refine congrArg pmatO (sback_pall D.prog σ T _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) G w fun q hq => ?_)
    exact (sback_fixP D.basis D.had D.ph D.dg a _ D.prog S univ
      (fun q _ => Finset.mem_coe.mpr (Finset.mem_univ q)) hD).2 w hW q fun h => hq (hST h)

/-- **Pauli faults at the prewaits do not change the records of `D`**: for every Pauli fault
pattern `G` of the circuit with its prewaits, the distribution of the records of the locations
of `D` is that of `D` with the faults of `G` at its locations, if the locations of `D` act on
prepared qubits and the qubits prepared initially are excluded. -/
theorem recDist_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (hσ : IsSched D.prog σ) {S : Set D.Q} (hST : S ⊆ T) (hD : PrepFirstH D.gates S D.prog)
    (G : (pfill D σ T).L → Fault) (r : D.L → Bool) :
    ∑ ρ : (pfill D σ T).L → Bool,
      (if (fun l => ρ (Sum.inl l)) = r then (pfill D σ T).recDist G ρ else 0) =
        D.recDist (fun l => G (Sum.inl l)) r := by
  suffices h : (fun r : D.L → Bool => ∑ ρ : (pfill D σ T).L → Bool,
      if (fun l => ρ (Sum.inl l)) = r then (pfill D σ T).recDist G ρ else 0) =
        D.recDist (fun l => G (Sum.inl l)) from congrFun h r
  refine eq_of_fhat_eq fun a => Complex.ofReal_injective ?_
  have hm : fhat (fun r : D.L → Bool => ∑ ρ : (pfill D σ T).L → Bool,
      if (fun l => ρ (Sum.inl l)) = r then (pfill D σ T).recDist G ρ else 0) a =
        fhat ((pfill D σ T).recDist G) (Sum.elim a fun _ => false) := fhat_marg _ a
  rw [hm]
  refine ((pfill D σ T).fourier_recDist G (Sum.elim a fun _ => false)).trans
    (Eq.trans ?_ (D.fourier_recDist _ a).symm)
  exact congrArg (fun M => M 0 0) (pmatO_sback_pfill D σ T hσ hST hD a G)

/-- **Pauli faults at the prewaits do not change the outcome distribution.** -/
theorem bornLaw_pfill [DecidableEq Out] (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (hσ : IsSched D.prog σ) {S : Set D.Q} (hST : S ⊆ T) (hD : PrepFirstH D.gates S D.prog)
    (G : (pfill D σ T).L → Fault) :
    (pfill D σ T).bornLaw G = D.bornLaw fun l => G (Sum.inl l) := by
  have hrec := recDist_pfill D σ T hσ hST hD G
  funext x
  simp only [STower.Circuit.bornLaw, ← hrec]
  have h : ∀ r : D.L → Bool, (if D.readout r = x then ∑ ρ : (pfill D σ T).L → Bool,
      (if (fun l => ρ (Sum.inl l)) = r then (pfill D σ T).recDist G ρ else 0) else 0) =
        ∑ ρ : (pfill D σ T).L → Bool, if (fun l => ρ (Sum.inl l)) = r then
          (if D.readout (fun l => ρ (Sum.inl l)) = x then (pfill D σ T).recDist G ρ else 0)
          else 0 := by
    intro r
    split_ifs with hr
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      split_ifs with h1 h2 <;> simp_all
    · refine (Finset.sum_eq_zero fun ρ _ => ?_).symm
      split_ifs with h1 h2 <;> simp_all
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

/-- **Pauli faults at the prewaits do not change the records of `D`, on any input**: as
`QHam.recDist_pfill`, from the input density matrix `ρ`. -/
theorem recDistI_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (hσ : IsSched D.prog σ) {S : Set D.Q} (hST : S ⊆ T) (hD : PrepFirstH D.gates S D.prog)
    (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (G : (pfill D σ T).L → Fault) (r : D.L → Bool) :
    ∑ ρ' : (pfill D σ T).L → Bool,
      (if (fun l => ρ' (Sum.inl l)) = r then recDistI (pfill D σ T) ρ G ρ' else 0) =
        recDistI D ρ (fun l => G (Sum.inl l)) r := by
  suffices h : (fun r : D.L → Bool => ∑ ρ' : (pfill D σ T).L → Bool,
      if (fun l => ρ' (Sum.inl l)) = r then recDistI (pfill D σ T) ρ G ρ' else 0) =
        recDistI D ρ (fun l => G (Sum.inl l)) from congrFun h r
  refine eq_of_fhat_eq fun a => ?_
  have hm : fhat (fun r : D.L → Bool => ∑ ρ' : (pfill D σ T).L → Bool,
      if (fun l => ρ' (Sum.inl l)) = r then recDistI (pfill D σ T) ρ G ρ' else 0) a =
        fhat (recDistI (pfill D σ T) ρ G) (Sum.elim a fun _ => false) := fhat_marg _ a
  rw [hm]
  refine (fourier_recDistI (pfill D σ T) ρ G _).trans
    (Eq.trans ?_ (fourier_recDistI D ρ _ a).symm)
  exact congrArg (fun M : Matrix (D.Q → F2) (D.Q → F2) ℂ => (trace (ρ * M)).re)
    (pmatO_sback_pfill D σ T hσ hST hD a G)

/-- **Pauli faults at the prewaits do not change the outcome distribution, on any input.** -/
theorem bornLawI_pfill [DecidableEq Out] (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (hσ : IsSched D.prog σ) {S : Set D.Q} (hST : S ⊆ T) (hD : PrepFirstH D.gates S D.prog)
    (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (G : (pfill D σ T).L → Fault) :
    bornLawI (pfill D σ T) ρ G = bornLawI D ρ fun l => G (Sum.inl l) := by
  have hrec := recDistI_pfill D σ T hσ hST hD ρ G
  funext x
  simp only [bornLawI, ← hrec]
  have h : ∀ r : D.L → Bool, (if D.readout r = x then ∑ ρ' : (pfill D σ T).L → Bool,
      (if (fun l => ρ' (Sum.inl l)) = r then recDistI (pfill D σ T) ρ G ρ' else 0) else 0) =
        ∑ ρ' : (pfill D σ T).L → Bool, if (fun l => ρ' (Sum.inl l)) = r then
          (if D.readout (fun l => ρ' (Sum.inl l)) = x then recDistI (pfill D σ T) ρ G ρ' else 0)
          else 0 := by
    intro r
    split_ifs with hr
    · refine Finset.sum_congr rfl fun ρ' _ => ?_
      split_ifs with h1 h2 <;> simp_all
    · refine (Finset.sum_eq_zero fun ρ' _ => ?_).symm
      split_ifs with h1 h2 <;> simp_all
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

end QHam

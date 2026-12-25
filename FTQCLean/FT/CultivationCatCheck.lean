/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.CultivationColor

/-!
# Cultivation checks measured with a cat state

A transversal check `M = ⨂ᵢ hᵢ` is measured with a cat state `|0⋯0⟩ + |1⋯1⟩` (Shor): cat qubit
`i` controls `hᵢ` on data qubit `i`, and the parity of the cat qubits in the `X` basis is the
outcome. The cat state spans a two-dimensional space, so the circuit is described exactly by the
pair of data operators applied in its two branches (`Cultivation.branchOp`); measuring the
parity with outcome `o` applies `½ (U₀ + (-1)^o U₁)` to the data (`Cultivation.catKraus`).
Without faults `U₀ = 1` and `U₁ = M`, so the circuit is the check (`Cultivation.catKraus_ideal`).

Faults are data faults (arbitrary operators between the gates), flips of cat qubits (an `X`
fault on cat qubit `i` makes `hᵢ` act in the other branch), and flips of the outcome (a `Z`
fault, or a wrong parity, changes `o`). Whatever the order of the gates, the operator of a
faulty circuit lies in the check span of the set `S ∪ F` of the sites of the data faults and of
the flipped cat qubits (`Cultivation.catKraus_mem_checkSpan`): a flipped cat qubit costs one
site, unlike a hook fault of a single-ancilla circuit. Hence the fault-distance theorem of
`FTQCLean.FT.CultivationCheck` applies to runs of faulty cat-state check circuits followed by a
fault-free check with outcome `+1` (`Cultivation.cat_run_postselect`), and to color codes
(`Cultivation.colorCode_cat_postselect`).

Source: P. W. Shor, *Fault-tolerant quantum computation*, FOCS 1996; C. Gidney, N. Shutty and
C. Jones, arXiv:2409.17595 (2024).

## Main definitions

* `Cultivation.partProd`: the product of the `hᵢ` over a set of sites.
* `Cultivation.CatStep`: a gate (possibly with its cat qubit flipped) or a data fault.
* `Cultivation.branchOp`, `Cultivation.catKraus`: the branch operators and the Kraus operator.

## Main statements

* `Cultivation.catKraus_ideal`: the fault-free circuit measures the check.
* `Cultivation.catKraus_mem_checkSpan`: faulty circuits stay in the check span.
* `Cultivation.cat_run_postselect`, `Cultivation.colorCode_cat_postselect`: fault distance.
-/

open Matrix

namespace Cultivation

variable {ι : Type*} {X : ι → Type*}

/-! ### Cat-state check circuits -/

/-- A step of a cat-state check circuit: the gate controlled by cat qubit `j` (`flip`: the cat
qubit was flipped, so `hⱼ` acts in the other branch), or a data fault. -/
inductive CatStep (X : ι → Type*)
  | gate (j : ι) (flip : Bool)
  | fault (A : Matrix (∀ i, X i) (∀ i, X i) ℂ)

variable [DecidableEq ι]

/-- The sites whose gate acts in branch `b`. -/
def branchSites (b : Bool) : List (CatStep X) → Finset ι
  | [] => ∅
  | .gate j flip :: c => if b = !flip then insert j (branchSites b c) else branchSites b c
  | .fault _ :: c => branchSites b c

/-- The sites of the gates of the circuit, in order. -/
def gateSites : List (CatStep X) → List ι
  | [] => []
  | .gate j _ :: c => j :: gateSites c
  | .fault _ :: c => gateSites c

theorem mem_branchSites_iff {b : Bool} {j : ι} :
    ∀ {c : List (CatStep X)}, j ∈ branchSites b c ↔ CatStep.gate j (!b) ∈ c
  | [] => by simp [branchSites]
  | .gate k flip :: c => by
    rw [branchSites, List.mem_cons]
    by_cases hb : b = !flip
    · subst hb
      rw [ite_eq_left rfl, Finset.mem_insert, mem_branchSites_iff]
      simp
    · rw [ite_eq_right hb, mem_branchSites_iff]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · cases h
          simp at hb
        · exact h
  | .fault _ :: c => by
    rw [branchSites, mem_branchSites_iff, List.mem_cons]
    simp

omit [DecidableEq ι] in
theorem mem_gateSites_iff {j : ι} :
    ∀ {c : List (CatStep X)}, j ∈ gateSites c ↔ ∃ b, CatStep.gate j b ∈ c
  | [] => by simp [gateSites]
  | .gate k flip :: c => by
    rw [gateSites, List.mem_cons, mem_gateSites_iff]
    constructor
    · rintro (rfl | ⟨b, hb⟩)
      · exact ⟨flip, List.mem_cons_self⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb⟩
    · rintro ⟨b, hb⟩
      rcases List.mem_cons.1 hb with hb | hb
      · cases hb
        exact Or.inl rfl
      · exact Or.inr ⟨b, hb⟩
  | .fault _ :: c => by
    rw [gateSites, mem_gateSites_iff]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, List.mem_cons_of_mem _ hb⟩
    · rintro ⟨b, hb⟩
      rcases List.mem_cons.1 hb with hb | hb
      · cases hb
      · exact ⟨b, hb⟩

omit [DecidableEq ι] in
theorem gate_unique {j : ι} {b b' : Bool} :
    ∀ {c : List (CatStep X)}, (gateSites c).Nodup → CatStep.gate j b ∈ c →
      CatStep.gate j b' ∈ c → b = b'
  | [], _, hb, _ => by simp at hb
  | .gate k flip :: c, hnd, hb, hb' => by
    rw [gateSites, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hb with h1 | h1 <;> rcases List.mem_cons.1 hb' with h2 | h2
    · cases h1
      cases h2
      rfl
    · cases h1
      exact absurd (mem_gateSites_iff.2 ⟨b', h2⟩) hnd.1
    · cases h2
      exact absurd (mem_gateSites_iff.2 ⟨b, h1⟩) hnd.1
    · exact gate_unique hnd.2 h1 h2
  | .fault _ :: c, hnd, hb, hb' => by
    rw [gateSites] at hnd
    rcases List.mem_cons.1 hb with hb | hb
    · cases hb
    rcases List.mem_cons.1 hb' with hb' | hb'
    · cases hb'
    exact gate_unique hnd hb hb'

/-- The circuit is complete: every site carries exactly one gate. -/
def IsComplete (c : List (CatStep X)) : Prop :=
  (gateSites c).Nodup ∧ ∀ i, i ∈ gateSites c

/-- The flipped cat qubits. -/
def flipped (c : List (CatStep X)) : Finset ι := branchSites false c

theorem mem_flipped_iff {c : List (CatStep X)} {j : ι} :
    j ∈ flipped c ↔ CatStep.gate j true ∈ c :=
  mem_branchSites_iff

theorem branchSites_true_eq_compl [Fintype ι] {c : List (CatStep X)} (hc : IsComplete c) :
    branchSites true c = (flipped c)ᶜ := by
  ext j
  rw [Finset.mem_compl, mem_flipped_iff, mem_branchSites_iff]
  obtain ⟨b, hb⟩ := mem_gateSites_iff.1 (hc.2 j)
  constructor
  · intro h1 h2
    exact Bool.false_ne_true (gate_unique hc.1 h1 h2)
  · intro h2
    cases b
    · exact hb
    · exact absurd hb h2

theorem branchSites_subset_gateSites {b : Bool} {c : List (CatStep X)} {j : ι}
    (hj : j ∈ branchSites b c) : j ∈ gateSites c :=
  mem_gateSites_iff.2 ⟨_, mem_branchSites_iff.1 hj⟩

/-- The fault-free circuit with gates on the sites `l`, in order. -/
def idealCircuit (l : List ι) : List (CatStep X) := l.map fun j => .gate j false

omit [DecidableEq ι] in
theorem idealCircuit_isComplete {l : List ι} (hl : l.Nodup) (hu : ∀ i, i ∈ l) :
    IsComplete (idealCircuit (X := X) l) := by
  have hg : ∀ l : List ι, gateSites (idealCircuit (X := X) l) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [idealCircuit, List.map_cons, gateSites, ← idealCircuit, ih]
  rw [IsComplete, hg]
  exact ⟨hl, hu⟩

variable [Fintype ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

omit [∀ i, DecidableEq (X i)] in
theorem checkSpan_mono {M : Matrix (∀ i, X i) (∀ i, X i) ℂ} {S T : Finset ι} (hST : S ⊆ T) :
    checkSpan M S ≤ checkSpan M T :=
  Submodule.span_mono fun _ ⟨A, hA, hB⟩ => ⟨A, hA.mono hST, hB⟩

/-! ### Partial products -/

/-- The product of the factors `hᵢ`, `i ∈ G`, of a transversal operator. -/
noncomputable def partProd (h : ∀ i, Matrix (X i) (X i) ℂ) (G : Finset ι) :
    Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  piKronecker fun i => if i ∈ G then h i else 1

variable {h : ∀ i, Matrix (X i) (X i) ℂ}

omit [∀ i, Fintype (X i)] in
theorem partProd_empty : partProd h ∅ = 1 := by
  simp [partProd]

omit [∀ i, Fintype (X i)] in
theorem partProd_univ : partProd h Finset.univ = piKronecker h := by
  simp [partProd]

theorem partProd_mul_single {G : Finset ι} {j : ι} (hj : j ∉ G) :
    partProd h G * partProd h {j} = partProd h (insert j G) := by
  rw [partProd, partProd, partProd, piKronecker_mul]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp [hj]
  · by_cases hiG : i ∈ G <;> simp [hi, hiG]

theorem partProd_compl (hsq : ∀ i, h i * h i = 1) (G : Finset ι) :
    partProd h Gᶜ = partProd h G * piKronecker h := by
  rw [partProd, partProd, piKronecker_mul]
  congr 1
  funext i
  by_cases hi : i ∈ G
  · rw [ite_eq_right (Finset.notMem_compl.2 hi), ite_eq_left hi, hsq]
  · rw [ite_eq_left (Finset.mem_compl.2 hi), ite_eq_right hi, Matrix.one_mul]

theorem isTransversalCheck_partProd (hh : ∀ i, (h i)ᴴ = h i) (hsq : ∀ i, h i * h i = 1)
    (G : Finset ι) : IsTransversalCheck (partProd h G) := by
  refine isTransversalCheck_piKron _ (fun i => ?_) (fun i => ?_)
  · by_cases hi : i ∈ G
    · rw [ite_eq_left hi, hh]
    · rw [ite_eq_right hi, conjTranspose_one]
  · by_cases hi : i ∈ G
    · rw [ite_eq_left hi, hsq]
    · rw [ite_eq_right hi, Matrix.one_mul]

omit [∀ i, Fintype (X i)] in
theorem isSupportedOn_partProd (G : Finset ι) : ManyBody.IsSupportedOn (partProd h G) G := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [partProd, piKronecker_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv, one_apply_ne hne])
  · rw [partProd, piKronecker_apply, piKronecker_apply]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ G
    · simp [hv, h1 v hv, h2 v hv]
    · simp only [hv, ite_false]
      rw [h3 v hv, h4 v hv, Matrix.one_apply_eq, Matrix.one_apply_eq]

/-! ### Branch operators -/

/-- The operator of a step in the branch `b` of the cat state (`true`: `|1⋯1⟩`). -/
noncomputable def CatStep.op (h : ∀ i, Matrix (X i) (X i) ℂ) (b : Bool) :
    CatStep X → Matrix (∀ i, X i) (∀ i, X i) ℂ
  | .gate j flip => if b = !flip then partProd h {j} else 1
  | .fault A => A

/-- The data operator of the branch `b`, in time order: the first step acts first. -/
noncomputable def branchOp (h : ∀ i, Matrix (X i) (X i) ℂ) (b : Bool) :
    List (CatStep X) → Matrix (∀ i, X i) (∀ i, X i) ℂ
  | [] => 1
  | s :: c => branchOp h b c * s.op h b

/-- The Kraus operator of the circuit for the parity outcome `o` (`true`: `+1`):
`½ (U₀ ± U₁)`. -/
noncomputable def catKraus (h : ∀ i, Matrix (X i) (X i) ℂ) (c : List (CatStep X)) (o : Bool) :
    Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  (1 / 2 : ℂ) • (branchOp h false c + (if o then (1 : ℂ) else -1) • branchOp h true c)

/-- All data faults of the circuit are supported on `S`. -/
def CatFaultsOn (S : Finset ι) (c : List (CatStep X)) : Prop :=
  ∀ A, CatStep.fault A ∈ c → ManyBody.IsSupportedOn A S

/-- **The branch operators**: with distinct gate sites and data faults on `S`, the operator of
branch `b` is an operator on `S` times the product of the `hᵢ` of the gates acting in the
branch. -/
theorem branchOp_eq (hh : ∀ i, (h i)ᴴ = h i) (hsq : ∀ i, h i * h i = 1) {S : Finset ι}
    (b : Bool) :
    ∀ {c : List (CatStep X)}, (gateSites c).Nodup → CatFaultsOn S c →
      ∃ A : Matrix (∀ i, X i) (∀ i, X i) ℂ, ManyBody.IsSupportedOn A S ∧
        branchOp h b c = A * partProd h (branchSites b c)
  | [], _, _ => ⟨1, ManyBody.isSupportedOn_one S, by simp [branchOp, branchSites, partProd_empty]⟩
  | .gate j flip :: c, hnd, hf => by
    rw [gateSites, List.nodup_cons] at hnd
    obtain ⟨A, hA, hc⟩ := branchOp_eq hh hsq b hnd.2 fun A' hA' =>
      hf A' (List.mem_cons_of_mem _ hA')
    refine ⟨A, hA, ?_⟩
    rw [branchOp, hc, branchSites, CatStep.op]
    split_ifs with hb
    · rw [Matrix.mul_assoc, partProd_mul_single fun hj => hnd.1
        (branchSites_subset_gateSites hj)]
    · rw [Matrix.mul_one]
  | .fault B :: c, hnd, hf => by
    rw [gateSites] at hnd
    obtain ⟨A, hA, hc⟩ := branchOp_eq hh hsq b hnd fun A' hA' =>
      hf A' (List.mem_cons_of_mem _ hA')
    have hB := hf B List.mem_cons_self
    have hP := isTransversalCheck_partProd hh hsq (branchSites b c)
    refine ⟨A * (partProd h (branchSites b c) * B * partProd h (branchSites b c)),
      hA.mul (hP.conj_supp S B hB), ?_⟩
    rw [branchOp, hc, branchSites, CatStep.op]
    simp only [Matrix.mul_assoc, hP.sq, Matrix.mul_one]

/-! ### Faulty circuits stay in the check span -/

/-- **Faulty cat-state circuits stay in the check span**: for a complete circuit whose data
faults are supported on `S`, the Kraus operator of either outcome lies in the check span of
`S ∪ F`, `F` the set of flipped cat qubits. -/
theorem catKraus_mem_checkSpan (hh : ∀ i, (h i)ᴴ = h i) (hsq : ∀ i, h i * h i = 1)
    {S : Finset ι} {c : List (CatStep X)} (hc : IsComplete c) (hf : CatFaultsOn S c)
    (o : Bool) : catKraus h c o ∈ checkSpan (piKronecker h) (S ∪ flipped c) := by
  obtain ⟨A₀, hA₀, h₀⟩ := branchOp_eq hh hsq false hc.1 hf
  obtain ⟨A₁, hA₁, h₁⟩ := branchOp_eq hh hsq true hc.1 hf
  have hF := isSupportedOn_partProd (h := h) (flipped c)
  have hS := hA₀.mono (Finset.subset_union_left (s₂ := flipped c))
  have hF' := hF.mono (Finset.subset_union_right (s₁ := S))
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_))
  · rw [h₀]
    exact mem_checkSpan_of_isSupportedOn (hS.mul hF')
  · rw [h₁, branchSites_true_eq_compl hc, partProd_compl hsq, ← Matrix.mul_assoc]
    exact mul_mem_checkSpan_of_isSupportedOn
      ((hA₁.mono (Finset.subset_union_left (s₂ := flipped c))).mul hF')

/-! ### The fault-free circuit -/

theorem branchOp_false_idealCircuit :
    ∀ l : List ι, branchOp h false (idealCircuit (X := X) l) = 1
  | [] => rfl
  | j :: l => by
    rw [idealCircuit, List.map_cons, branchOp, ← idealCircuit, branchOp_false_idealCircuit l,
      CatStep.op]
    simp

theorem branchOp_true_idealCircuit :
    ∀ l : List ι, l.Nodup → branchOp h true (idealCircuit (X := X) l) = partProd h l.toFinset
  | [], _ => by simp [idealCircuit, branchOp, partProd_empty]
  | j :: l, hl => by
    rw [List.nodup_cons] at hl
    rw [idealCircuit, List.map_cons, branchOp, ← idealCircuit,
      branchOp_true_idealCircuit l hl.2, CatStep.op, ite_eq_left (show true = !false from rfl),
      partProd_mul_single (List.mem_toFinset.not.2 hl.1), List.toFinset_cons]

/-- **The fault-free circuit measures the check**: with gates on every site once, the Kraus
operators are the projections onto the `±1` eigenspaces of `M = ⨂ᵢ hᵢ`. -/
theorem catKraus_ideal {l : List ι} (hl : l.Nodup) (hu : ∀ i, i ∈ l) (o : Bool) :
    catKraus h (idealCircuit (X := X) l) o =
      if o then GaugeFixing.proj (piKronecker h) else GaugeFixing.projNeg (piKronecker h) := by
  have hl' : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.2 (hu i)
  rw [catKraus, branchOp_false_idealCircuit, branchOp_true_idealCircuit l hl, hl',
    partProd_univ]
  cases o
  · simp [GaugeFixing.projNeg, sub_eq_add_neg]
  · simp [GaugeFixing.proj]

/-! ### Fault distance -/

/-- A faulty cat-state check circuit with its parity outcome, as a step of a run. -/
noncomputable def catStep (h : ∀ i, Matrix (X i) (X i) ℂ) (c : List (CatStep X)) (o : Bool) :
    Step X :=
  .fault (catKraus h c o)

/-- Faulty cat-state circuits whose data faults and flipped cat qubits lie in `T` give runs with
faults in the check span of `T`. -/
theorem catSteps_faultsIn (hh : ∀ i, (h i)ᴴ = h i) (hsq : ∀ i, h i * h i = 1) {T : Finset ι}
    {l : List (List (CatStep X) × Bool)}
    (hl : ∀ p ∈ l, IsComplete p.1 ∧ ∃ S, S ∪ flipped p.1 ⊆ T ∧ CatFaultsOn S p.1) :
    FaultsIn (piKronecker h) T (l.map fun p => catStep h p.1 p.2) := by
  intro A hA
  obtain ⟨p, hp, hpA⟩ := List.mem_map.1 hA
  cases hpA
  obtain ⟨hc, S, hST, hf⟩ := hl p hp
  exact checkSpan_mono hST (catKraus_mem_checkSpan hh hsq hc hf p.2)

/-- **Fault distance of cat-state checks**: a sequence of faulty cat-state check circuits
(complete, with data faults on `Sₖ` and flipped cat qubits `Fₖ`), followed by a fault-free
check with outcome `+1`, acts on a code state as the check projection, up to a scalar, when
`|⋃ₖ (Sₖ ∪ Fₖ)| < d`. -/
theorem cat_run_postselect {Q : Submodule ℂ ((∀ i, X i) → ℂ)} {d : ℕ}
    (hh : ∀ i, (h i)ᴴ = h i) (hsq : ∀ i, h i * h i = 1)
    (hMQ : ∀ ψ ∈ Q, piKronecker h *ᵥ ψ ∈ Q) (hQ : QCode.DistGE Q d) {T : Finset ι}
    (hT : T.card < d) {l : List (List (CatStep X) × Bool)}
    (hl : ∀ p ∈ l, IsComplete p.1 ∧ ∃ S, S ∪ flipped p.1 ⊆ T ∧ CatFaultsOn S p.1)
    {ψ : (∀ i, X i) → ℂ} (hψ : ψ ∈ Q) :
    ∃ c : ℂ, ∀ φ ∈ Q, star φ ⬝ᵥ
        (run (piKronecker h) (l.map (fun p => catStep h p.1 p.2) ++ [.check true]) *ᵥ ψ) =
      c * (star φ ⬝ᵥ (GaugeFixing.proj (piKronecker h) *ᵥ ψ)) :=
  run_postselect (isTransversalCheck_piKron h hh hsq) hMQ hQ hT (catSteps_faultsIn hh hsq hl) hψ

end Cultivation

/-! ### Color codes -/

namespace Cultivation

open ColorCode2D

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Cultivation with cat-state checks**: in a self-dual doubly even color code with one
logical qubit and distance at least `d`, a sequence of faulty cat-state `H_XY^{⊗ n}` check
circuits whose data faults and flipped cat qubits lie in a set of fewer than `d` sites,
followed by a check with outcome `+1`, leaves the encoded magic state on the code space. -/
theorem colorCode_cat_postselect (C : CSSCode ι) {d : ℕ} (hSD : C.IsSelfDual)
    (hDE : C.IsDoublyEven) (hn : Odd (Fintype.card ι)) (hk : C.toStabCode.numLogical = 1)
    (hd : C.toStabCode.DistGE d) {T : Finset ι} (hT : T.card < d)
    {l : List (List (CatStep fun _ : ι => F2) × Bool)}
    (hl : ∀ p ∈ l, IsComplete p.1 ∧ ∃ S, S ∪ flipped p.1 ⊆ T ∧ CatFaultsOn S p.1)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ C.toStabCode.codeSpace) :
    ∃ c : ℂ, ∀ φ ∈ C.toStabCode.codeSpace, star φ ⬝ᵥ
        (run (hxyN ι) (l.map (fun p => catStep (fun _ => hxy) p.1 p.2) ++ [.check true]) *ᵥ
          ψ) = c * (star φ ⬝ᵥ magic C) :=
  colorCode_run_postselect C hSD hDE hn hk hd hT
    (catSteps_faultsIn (fun _ => hxy_conjTranspose) (fun _ => hxy_mul_self) hl) hψ

/-- **Cat-state cultivation in the `[[17, 1, 5]]` color code**: faulty cat-state checks whose
data faults and flipped cat qubits together touch at most four qubits, followed by a check with
outcome `+1`, leave the encoded `|0̄⟩ + ω^{17} |1̄⟩` on the code space. -/
theorem tri17_cat_postselect {T : Finset (Fin 17)} (hT : T.card < 5)
    {l : List (List (CatStep fun _ : Fin 17 => F2) × Bool)}
    (hl : ∀ p ∈ l, IsComplete p.1 ∧ ∃ S, S ∪ flipped p.1 ⊆ T ∧ CatFaultsOn S p.1)
    {ψ : (Fin 17 → F2) → ℂ} (hψ : ψ ∈ tri17.toStabCode.codeSpace) :
    ∃ c : ℂ, ∀ φ ∈ tri17.toStabCode.codeSpace, star φ ⬝ᵥ
        (run (hxyN (Fin 17))
          (l.map (fun p => catStep (fun _ => hxy) p.1 p.2) ++ [.check true]) *ᵥ ψ) =
        c * (star φ ⬝ᵥ magic tri17.toCSSCode) :=
  colorCode_cat_postselect tri17.toCSSCode tri17.isSelfDual tri17_isDoublyEven
    (by rw [Fintype.card_fin]; decide) tri17_numLogical
    (StabCode.le_distance_iff.1 (by rw [← ColorComplex2D.toStabCode, tri17_distance]; rfl))
    hT hl hψ

end Cultivation

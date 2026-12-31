/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.NishimoriLine
import FTQCLean.FT.Counting.ToricSpacetimeWitness
import FTQCLean.FT.Noise.AdversarialExamples

/-!
# The decoding of the toric code as a model of statistical mechanics

Independent phase flips of rate `p` hit the edges of the `L × L` torus. The star checks show the
endpoints of the set of flipped edges, and a correction succeeds when it lies in the homology class
of the error. This file expresses the conditional probabilities of the four classes, given the
syndrome, by partition functions of models of classical statistical mechanics.

**Perfect syndromes.** Let `E` be any set of edges with the observed syndrome, for instance the
actual error, and let `ℓ_w` be the closed curves with the winding `w`. Then the conditional
probability of the class of `E + ℓ_w` is `Z(E + ℓ_w) / ∑ w', Z(E + ℓ_w')`
(`posterior_eq_rbimPartition_ratio`), where `Z(e)` is the partition function of the
**random-bond Ising model** `Toric.rbimPartition`: a spin on every face, a bond of sign `(-1)^{e}`
across every edge, and the inverse temperature `β` with `e^{-2 β} = p / (1 - p)`, the Nishimori
line. The curve `ℓ_w` changes the signs of the bonds along a closed curve, which changes the
boundary conditions of the spins.

**Faulty syndromes.** In each of `T + 1` rounds the data edges flip with rate `p` and every star
outcome is wrong with rate `q`; a perfect measurement closes the experiment
(`Toric.Spacetime.History`). The faults are edges of the three-dimensional graph. With the same
notation, the conditional probability of a class given the whole record is again
`Z(E + ℓ_w) / ∑ w', Z(E + ℓ_w')` (`posterior_eq_gaugePartition_ratio`), and `Z` is now the
partition function of the **random-plaquette gauge model** in three dimensions
(`gaugePartition`): the spins sit on the edges of the dual lattice, and every possible fault is
dual to a plaquette, whose term is the product of its four spins with the sign `(-1)^{e}`. The
couplings are `Kp` with `e^{-2 Kp} = p / (1 - p)` on the plaquettes of data faults and `Kq` with
`e^{-2 Kq} = q / (1 - q)` on those of measurement faults. The model has a local `ℤ₂` gauge symmetry,
one generator for every site of the dual lattice (`plaquetteHom_eq_zero_iff`,
`card_ker_plaquetteHom`).

In both cases the class probabilities are exact multiples of `Z` (`cosetProb_eq_rbimPartition` in
`FTQCLean.Codes.Quantum.ToricHamiltonian`, `cosetProb_eq_gaugePartition`), and the probability of
success of the maximum-likelihood decoder is the average over the random signs of the largest of
the four ratios (`succProb_eq_sum_rbimPartition`, `succProb_eq_sum_gaugePartition`). So the error
rates at which optimal decoding works are determined by the behaviour of these models on the
Nishimori line.

**Scope.** These are identities for every finite size and all rates strictly between `0` and `1`.
Nothing is proved here about phase transitions of the two models. The noise is the
phenomenological one of the source; the planar surface code with perfect syndromes is
`surfaceCode_posterior_logical_eq`, and with faulty syndromes only the torus is treated.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 17.3.5 (perfect syndrome measurements and the random-bond Ising model; the fault-tolerant
case) and Section 17.2.3 (the phenomenological model, eq. (17.11)); the identities are those of
E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*,
J. Math. Phys. 43 (2002).

## Main definitions

* `Toric.Spacetime.plaquetteHom`: the boundary of a set of plaquettes of the space-time lattice.
* `Toric.Spacetime.gaugePartition`: the partition function of the gauge model.
* `Toric.Spacetime.firstRoundLoops`: the representatives of the homology classes.

## Main statements

* `Toric.posterior_eq_rbimPartition_ratio`, `Toric.succProb_eq_sum_rbimPartition`
* `Toric.Spacetime.mem_range_plaquetteHom_iff`: the closed histories without a logical error are
  the boundaries of sets of plaquettes.
* `Toric.Spacetime.cosetProb_eq_gaugePartition`,
  `Toric.Spacetime.posterior_eq_gaugePartition_ratio`,
  `Toric.Spacetime.succProb_eq_sum_gaugePartition`
* `Toric.Spacetime.plaquetteHom_eq_zero_iff`, `Toric.Spacetime.card_ker_plaquetteHom`
-/

open Finset Matrix

namespace Toric

variable {L T : ℕ}

/-! ### Perfect syndromes: the random-bond Ising model -/

/-- The distribution of the phase flips is that of independent faults on the edges. -/
theorem errorProb_eq_faultWeight (p : ℝ) :
    errorProb (L := L) p = fun x => faultWeight (fun _ => p) (F2.support x) :=
  funext fun e => (Nishimori.faultWeight_support _ e).symm

private theorem sub_eq_add (a b : Edge L → F2) : a - b = a + b := by
  rw [sub_eq_add_neg, show -b = b from funext fun _ => F2.neg_eq _]

private theorem existsUnique_loops (hL : 2 ≤ L) (base : Site L) {n : Edge L → F2}
    (hn : boundary n = 0) : ∃! w, n - loops base w ∈ (toricCode L hL).C_Z := by
  refine ⟨winding base n, ?_, fun w hw => ?_⟩
  · change n - loops base (winding base n) ∈ _
    rw [sub_eq_add]
    exact homologous_loops hL base base hn
  · simp only [sub_eq_add] at hw
    have h := ((correction_iff hL base _ _).1 hw).2
    rw [h, winding_loops]

private theorem boundary_eq_iff (u v : Edge L → F2) :
    boundary u = boundary v ↔ u - v ∈ (LinearMap.ker (boundary (L := L))).toAddSubgroup := by
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_ker, map_sub, sub_eq_zero]

private theorem loops_add_mem (hL : 2 ≤ L) (base : Site L) (w : F2 × F2) (s : Edge L → F2)
    (hs : s ∈ (toricCode L hL).C_Z.toAddSubgroup) :
    loops base w + s ∈ (LinearMap.ker (boundary (L := L))).toAddSubgroup := by
  obtain ⟨a, rfl⟩ := (mem_zStabilizers_iff hL s).1 hs
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_ker, map_add, boundary_loops,
    boundary_faceBoundary hL, add_zero]

private theorem rbim_const_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < Real.sqrt (p * (1 - p)) ^ (2 * L ^ 2) / 2 := by
  have : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  positivity

/-- **Perfect syndrome measurements: the posterior probability of a homology class is a ratio of
partition functions of the random-bond Ising model.** Let every edge of the `L × L` torus suffer a
phase flip independently with rate `0 < p < 1`, and let `E` be a set of edges with the observed
syndrome. Given this syndrome, the correction `E + ℓ_w`, with `ℓ_w` the closed curves of winding `w`
through `base`, is right up to a stabilizer with the conditional probability
`Z(E + ℓ_w) / ∑ w', Z(E + ℓ_w')`. Here `Z(e)` is the partition function with a spin on every face
and bonds of sign `(-1)^{e}` at the inverse temperature `β` with `e^{-2 β} = p / (1 - p)`
(Gottesman, Section 17.3.5, the case of perfect syndrome measurements). -/
theorem posterior_eq_rbimPartition_ratio (hL : 2 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (base : Site L) (E : Edge L → F2) (w : F2 × F2) :
    CosetDecoding.synSuccProb (toricCode L hL).C_Z.toAddSubgroup boundary (errorProb p)
        (fun _ => E + loops base w) (boundary E) /
      CosetDecoding.synProb boundary (errorProb p) (boundary E) =
    rbimPartition (nishimoriBeta p) (E + loops base w) /
      ∑ w', rbimPartition (nishimoriBeta p) (E + loops base w') :=
  CosetDecoding.posterior_eq_ratio boundary_eq_iff (fun _ hn => existsUnique_loops hL base hn)
    (loops_add_mem hL base) (rbim_const_pos hp0 hp1).ne' (cosetProb_eq_rbimPartition hL hp0 hp1) E w

theorem gauge_rbimPartition_pos (β : ℝ) (e : Edge L → F2) : 0 < rbimPartition β e :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- **The probability of success of maximum-likelihood decoding is a disorder average.** It is the
average over the error `E`, which gives the signs of the bonds, of the largest of the four ratios
`Z(E + ℓ_w) / ∑ w', Z(E + ℓ_w')` of partition functions of the random-bond Ising model. -/
theorem succProb_eq_sum_rbimPartition (hL : 2 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (base : Site L) {Q : (Site L → F2) → Edge L → F2}
    (hQ : CosetDecoding.IsMaxLikelihood (toricCode L hL).C_Z.toAddSubgroup boundary
      (errorProb p) Q) :
    CosetDecoding.succProb (toricCode L hL).C_Z.toAddSubgroup boundary (errorProb p) Q =
      ∑ E, errorProb p E * ((⨆ w, rbimPartition (nishimoriBeta p) (E + loops base w)) /
        ∑ w, rbimPartition (nishimoriBeta p) (E + loops base w)) :=
  CosetDecoding.succProb_eq_sum_of_isMaxLikelihood boundary_eq_iff
    (fun _ hn => existsUnique_loops hL base hn) (loops_add_mem hL base) (rbim_const_pos hp0 hp1)
    (cosetProb_eq_rbimPartition hL hp0 hp1) (gauge_rbimPartition_pos _) hQ

/-! ### Differences in time -/

namespace Spacetime

section TimeDiff

variable {M : Type*} [AddCommGroup M]

/-- The time derivative of a family on the intervals between `T + 1` consecutive times, modulo
two: at every time, the sum of the values on the intervals after and before it. -/
def timeDiff (b : Fin T → M) (t : Fin (T + 1)) : M :=
  Fin.snoc (α := fun _ => M) b 0 t + Fin.cons (α := fun _ => M) 0 b t

theorem timeDiff_add (b b' : Fin T → M) : timeDiff (b + b') = timeDiff b + timeDiff b' := by
  funext t
  have h1 : (Fin.snoc (α := fun _ => M) (b + b') 0 : Fin (T + 1) → M) t =
      Fin.snoc (α := fun _ => M) b 0 t + Fin.snoc (α := fun _ => M) b' 0 t := by
    cases t using Fin.lastCases <;> simp
  have h2 : (Fin.cons (α := fun _ => M) 0 (b + b') : Fin (T + 1) → M) t =
      Fin.cons (α := fun _ => M) 0 b t + Fin.cons (α := fun _ => M) 0 b' t := by
    cases t using Fin.cases <;> simp
  simp only [timeDiff, Pi.add_apply, h1, h2]
  abel

theorem timeDiff_zero : timeDiff (0 : Fin T → M) = 0 := by
  funext t
  have h1 : (Fin.snoc (α := fun _ => M) (0 : Fin T → M) 0 : Fin (T + 1) → M) t = 0 := by
    cases t using Fin.lastCases <;> simp
  have h2 : (Fin.cons (α := fun _ => M) 0 (0 : Fin T → M) : Fin (T + 1) → M) t = 0 := by
    cases t using Fin.cases <;> simp
  rw [timeDiff, h1, h2, add_zero]
  rfl

variable (hM : ∀ x : M, x + x = 0)
include hM

theorem sum_timeDiff (b : Fin T → M) : ∑ t, timeDiff b t = 0 := by
  simp only [timeDiff, sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun t => Fin.snoc (α := fun _ => M) b 0 t),
    Fin.sum_univ_succ (fun t => Fin.cons (α := fun _ => M) 0 b t)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, add_zero, zero_add]
  exact hM _

theorem timeDiff_injective : Function.Injective (timeDiff : (Fin T → M) → Fin (T + 1) → M) := by
  have h0 : ∀ b : Fin T → M, timeDiff b = 0 → b = 0 := by
    intro b hb
    have key : ∀ t : Fin (T + 1), (Fin.cons (α := fun _ => M) 0 b : Fin (T + 1) → M) t = 0 := by
      intro t
      induction t using Fin.induction with
      | zero => rfl
      | succ s ih =>
        have h := congrFun hb s.castSucc
        rw [timeDiff, ih, Fin.snoc_castSucc, add_zero] at h
        rwa [Fin.cons_succ]
    funext s
    simpa using key s.succ
  intro b b' h
  have h1 := h0 (b + b') (by rw [timeDiff_add, h]; exact funext fun t => hM _)
  have h2 : b + b' + b' = b' := by rw [h1, zero_add]
  rwa [add_assoc, show b' + b' = 0 from funext fun t => hM _, add_zero] at h2

/-- A family on the times is a time derivative exactly when its total vanishes. -/
theorem exists_timeDiff_iff (x : Fin (T + 1) → M) :
    (∃ b : Fin T → M, timeDiff b = x) ↔ ∑ t, x t = 0 := by
  refine ⟨fun ⟨b, hb⟩ => hb ▸ sum_timeDiff hM b, fun hx => ?_⟩
  refine ⟨fun t => Fin.partialSum x t.castSucc.succ, funext fun t => ?_⟩
  have h1 : (Fin.snoc (α := fun _ => M) (fun t : Fin T => Fin.partialSum x t.castSucc.succ) 0 :
      Fin (T + 1) → M) t = Fin.partialSum x t.succ := by
    cases t using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.partialSum, List.take_of_length_le (by simp), List.sum_ofFn, hx]
    | cast t => rw [Fin.snoc_castSucc]
  have h2 : (Fin.cons (α := fun _ => M) 0 (fun t : Fin T => Fin.partialSum x t.castSucc.succ) :
      Fin (T + 1) → M) t = Fin.partialSum x t.castSucc := by
    cases t using Fin.cases with
    | zero => simp
    | succ t => rw [Fin.cons_succ, Fin.succ_castSucc]
  rw [timeDiff, h1, h2, Fin.partialSum_succ, add_right_comm, hM, zero_add]

end TimeDiff

private theorem f2_vec2_self {α β : Type*} (x : α → β → F2) : x + x = 0 :=
  funext fun a => F2.vec_add_self (x a)

/-! ### Boundaries of sets of plaquettes of the three-dimensional lattice -/

/-- The history of the word `e` of fault bits. -/
def ofWord (e : Location L T → F2) : History L T :=
  ⟨fun t q => e (.inl (t, q)), fun t v => e (.inr (t, v))⟩

@[simp] theorem faultVector_ofWord (e : Location L T → F2) : faultVector (ofWord e) = e := by
  funext i
  cases i <;> rfl

theorem ofSet_eq_ofWord (F : Finset (Location L T)) : ofSet F = ofWord (F2.indicator F) := rfl

private theorem faceBoundary_zero : faceBoundary (0 : Site L → F2) = 0 := by
  rw [faceBoundary_eq_zero_iff]
  exact Or.inl rfl

/-- **The boundary of a set of plaquettes of the three-dimensional lattice.** The set consists of
the horizontal plaquettes `a t f`, the face `f` at time `t`, and of the vertical plaquettes `b t q`,
the edge `q` between the times `t` and `t + 1`. A vertical plaquette is bounded by the two copies of
its edge and by the two temporal edges at the endpoints. There is no vertical plaquette after the
last round, since the closing measurement is perfect. -/
def plaquetteHom (L T : ℕ) :
    (Fin (T + 1) → Site L → F2) × (Fin T → Edge L → F2) →+ (Location L (T + 1) → F2) where
  toFun g := Sum.elim (fun x => (faceBoundary (g.1 x.1) + timeDiff g.2 x.1) x.2)
    fun x => boundary (Fin.snoc (α := fun _ => Edge L → F2) g.2 0 x.1) x.2
  map_zero' := by
    funext x
    rcases x with ⟨t, q⟩ | ⟨t, v⟩
    · simp [timeDiff_zero, faceBoundary_zero]
    · cases t using Fin.lastCases <;> simp
  map_add' g g' := by
    funext x
    rcases x with ⟨t, q⟩ | ⟨t, v⟩
    · simp only [Sum.elim_inl, Pi.add_apply, Prod.fst_add, Prod.snd_add, faceBoundary_add,
        timeDiff_add]
      abel
    · cases t using Fin.lastCases <;> simp

theorem plaquetteHom_inl (g : (Fin (T + 1) → Site L → F2) × (Fin T → Edge L → F2)) (t : Fin (T + 1))
    (q : Edge L) : plaquetteHom L T g (.inl (t, q)) =
      g.1 t (edgeFaces q).1 + g.1 t (edgeFaces q).2 + timeDiff g.2 t q := by
  rw [← faceBoundary_apply]
  rfl

theorem plaquetteHom_inr (g : (Fin (T + 1) → Site L → F2) × (Fin T → Edge L → F2)) (t : Fin (T + 1))
    (v : Site L) : plaquetteHom L T g (.inr (t, v)) =
      boundary (Fin.snoc (α := fun _ => Edge L → F2) g.2 0 t) v := rfl

theorem ofWord_plaquetteHom (g : (Fin (T + 1) → Site L → F2) × (Fin T → Edge L → F2)) :
    ofWord (plaquetteHom L T g) = ⟨fun t => faceBoundary (g.1 t) + timeDiff g.2 t,
      fun t => boundary (Fin.snoc (α := fun _ => Edge L → F2) g.2 0 t)⟩ := rfl

theorem chainBoundary_eq_timeDiff (f : History L T) (t : Fin (T + 1)) :
    chainBoundary f t =
      boundary (Fin.snoc (α := fun _ => Edge L → F2) f.data 0 t) + timeDiff f.readout t :=
  add_assoc _ _ _

/-- The parities of the readouts of a vertical filling are the time derivative of its corners. -/
private theorem timeDiff_boundary_snoc (b : Fin T → Edge L → F2) (t : Fin (T + 2)) :
    timeDiff (fun s => boundary (Fin.snoc (α := fun _ => Edge L → F2) b 0 s)) t =
      boundary (Fin.snoc (α := fun _ => Edge L → F2) (timeDiff b) 0 t) := by
  cases t using Fin.lastCases with
  | last =>
    rw [timeDiff, Fin.snoc_last, Fin.snoc_last, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last,
      map_zero, add_zero]
  | cast t =>
    rw [timeDiff, Fin.snoc_castSucc, Fin.snoc_castSucc, timeDiff, map_add]
    congr 1
    cases t using Fin.cases with
    | zero => simp
    | succ t => rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]

/-- **The closed histories without a logical error are the boundaries of sets of plaquettes.** -/
theorem mem_range_plaquetteHom_iff (hL : 2 ≤ L) (e : Location L (T + 1) → F2) :
    e ∈ (plaquetteHom L T).range ↔
      chainBoundary (ofWord e) = 0 ∧ project (ofWord e) ∈ (toricCode L hL).C_Z := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [ofWord_plaquetteHom]
    constructor
    · funext t
      rw [chainBoundary_eq_timeDiff, timeDiff_boundary_snoc, ← map_add]
      cases t using Fin.lastCases with
      | last => simp
      | cast t =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, add_assoc, F2.vec_add_self, add_zero,
          boundary_faceBoundary hL]
        rfl
    · rw [project, sum_add_distrib, sum_timeDiff F2.vec_add_self, add_zero]
      exact (toricCode L hL).C_Z.sum_mem fun t _ => (mem_zStabilizers_iff hL _).2 ⟨_, rfl⟩
  · rintro ⟨hc, hp⟩
    obtain ⟨a₀, ha₀⟩ := (mem_zStabilizers_iff hL _).1 hp
    let a : Fin (T + 1) → Site L → F2 := fun t => if t = 0 then a₀ else 0
    have hsum : ∑ t, faceBoundary (a t) = faceBoundary a₀ := by
      rw [sum_eq_single 0 (fun t _ ht => ?_) fun h => absurd (mem_univ _) h]
      · simp [a]
      · simp [a, ht, faceBoundary_zero]
    obtain ⟨b, hb⟩ := (exists_timeDiff_iff F2.vec_add_self
      fun t => (ofWord e).data t + faceBoundary (a t)).2 <| by
        rw [sum_add_distrib, hsum, ha₀]
        exact F2.vec_add_self _
    have hdata : ∀ t, faceBoundary (a t) + timeDiff b t = (ofWord e).data t := fun t => by
      rw [hb, add_left_comm, F2.vec_add_self, add_zero]
    have hread : (fun s => boundary (Fin.snoc (α := fun _ => Edge L → F2) b 0 s)) =
        (ofWord e).readout := by
      refine timeDiff_injective F2.vec_add_self (funext fun t => ?_)
      rw [timeDiff_boundary_snoc]
      have ht := congrFun hc t
      rw [chainBoundary_eq_timeDiff] at ht
      have h1 : boundary (Fin.snoc (α := fun _ => Edge L → F2) (timeDiff b) 0 t) =
          boundary (Fin.snoc (α := fun _ => Edge L → F2) (ofWord e).data 0 t) := by
        cases t using Fin.lastCases with
        | last => simp
        | cast t =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← hdata, map_add, boundary_faceBoundary hL,
            zero_add]
      rw [h1]
      calc _ = boundary (Fin.snoc (α := fun _ => Edge L → F2) (ofWord e).data 0 t) +
            (boundary (Fin.snoc (α := fun _ => Edge L → F2) (ofWord e).data 0 t) +
              timeDiff (ofWord e).readout t) := by rw [ht]; exact (add_zero _).symm
        _ = _ := by rw [← add_assoc, F2.vec_add_self, zero_add]
    refine ⟨(a, b), funext fun x => ?_⟩
    rcases x with ⟨t, q⟩ | ⟨t, v⟩
    · exact congrFun (hdata t) q
    · exact congrFun (congrFun hread t) v

/-! ### The gauge model -/

/-- **The random-plaquette gauge model on the lattice dual to the three-dimensional graph.** The
spins `(-1)^{a t f}` sit on the dual edges in the direction of time, which cross the faces `f` at
the times `t`, and the spins `(-1)^{b t q}` on the dual edges in space, which cross the vertical
plaquettes. Every edge of the graph, a possible fault, is dual to a plaquette of the dual lattice,
and its term is the product of the four spins around this plaquette with the sign `(-1)^{e}` of the
fault bit: strength `Kp` for the data faults and `Kq` for the faults of syndrome bits. -/
noncomputable def gaugePartition (Kp Kq : ℝ) (e : Location L (T + 1) → F2) : ℝ :=
  ∑ g : (Fin (T + 1) → Site L → F2) × (Fin T → Edge L → F2),
    Real.exp (Kp * ∑ t, ∑ q, (-1 : ℝ) ^ (e (.inl (t, q)) +
        (g.1 t (edgeFaces q).1 + g.1 t (edgeFaces q).2 + timeDiff g.2 t q)).val +
      Kq * ∑ t, ∑ v, (-1 : ℝ) ^ (e (.inr (t, v)) +
        boundary (Fin.snoc (α := fun _ => Edge L → F2) g.2 0 t) v).val)

theorem gaugePartition_eq_signedPartition (Kp Kq : ℝ) (e : Location L (T + 1) → F2) :
    gaugePartition Kp Kq e =
      Nishimori.signedPartition (Sum.elim (fun _ => Kp) fun _ => Kq) (plaquetteHom L T) e := by
  unfold gaugePartition Nishimori.signedPartition
  refine sum_congr rfl fun g _ => congrArg Real.exp ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_sum, Pi.add_apply, plaquetteHom_inl,
    plaquetteHom_inr]

theorem gaugePartition_pos (Kp Kq : ℝ) (e : Location L (T + 1) → F2) :
    0 < gaugePartition Kp Kq e :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- A closed history that winds around the torus in the first round. -/
def firstRoundLoops (base : Site L) (w : F2 × F2) : Location L (T + 1) → F2 :=
  Sum.elim (fun x => if x.1 = 0 then loops base w x.2 else 0) fun _ => 0

private theorem data_firstRoundLoops (base : Site L) (w : F2 × F2) (t : Fin (T + 1)) :
    (ofWord (firstRoundLoops base w)).data t = if t = 0 then loops base w else 0 := by
  funext q
  simp only [ofWord, firstRoundLoops, Sum.elim_inl]
  split_ifs <;> rfl

theorem project_firstRoundLoops (base : Site L) (w : F2 × F2) :
    project (ofWord (firstRoundLoops (T := T) base w)) = loops base w := by
  simp only [project, data_firstRoundLoops]
  rw [sum_ite_eq']
  exact ite_eq_left (mem_univ _)

theorem chainBoundary_firstRoundLoops (base : Site L) (w : F2 × F2) :
    chainBoundary (ofWord (firstRoundLoops (T := T) base w)) = 0 := by
  funext t
  have h1 : (ofWord (firstRoundLoops (T := T) base w)).readout = 0 := rfl
  rw [chainBoundary_eq_timeDiff, h1, timeDiff_zero, Pi.zero_apply, add_zero]
  cases t using Fin.lastCases with
  | last => simp
  | cast t =>
    rw [Fin.snoc_castSucc, data_firstRoundLoops]
    split_ifs
    · rw [boundary_loops]
    · rw [map_zero]

/-- The differences of the star record as a homomorphism on fault words. -/
private def detectorHom (hL : 2 ≤ L) :
    (Location L T → F2) →+ (Fin (T + 1) → Site L → F2) where
  toFun e := chainBoundary (ofWord e)
  map_zero' := by
    funext t v
    rw [← checkMatrix_mulVec hL, faultVector_ofWord, mulVec_zero]
    rfl
  map_add' e e' := by
    funext t v
    simp only [Pi.add_apply, ← checkMatrix_mulVec hL, faultVector_ofWord, mulVec_add]

private theorem project_add (e e' : Location L T → F2) :
    project (ofWord (e + e')) = project (ofWord e) + project (ofWord e') := by
  funext q
  simp only [project, ofWord, Pi.add_apply, Finset.sum_apply, sum_add_distrib]

private theorem word_sub (e e' : Location L T → F2) : e - e' = e + e' := by
  rw [sub_eq_add_neg, show -e' = e' from funext fun _ => F2.neg_eq _]

private theorem detector_eq_iff (hL : 2 ≤ L) (e e' : Location L T → F2) :
    chainBoundary (ofWord e) = chainBoundary (ofWord e') ↔ e - e' ∈ (detectorHom hL).ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  rfl

private theorem existsUnique_firstRoundLoops (hL : 2 ≤ L) (base : Site L)
    (n : Location L (T + 1) → F2) (hn : n ∈ (detectorHom hL).ker) :
    ∃! w, n - firstRoundLoops base w ∈ (plaquetteHom L T).range := by
  have hc : chainBoundary (ofWord n) = 0 := hn
  have hb : boundary (project (ofWord n)) = 0 := by
    rw [← sum_chainBoundary, hc]
    simp
  have key : ∀ w, n - firstRoundLoops base w ∈ (plaquetteHom L T).range ↔
      project (ofWord n) - loops base w ∈ (toricCode L hL).C_Z := fun w => by
    rw [mem_range_plaquetteHom_iff hL, word_sub, project_add, project_firstRoundLoops, sub_eq_add]
    refine and_iff_right ?_
    have h := map_add (detectorHom hL) n (firstRoundLoops base w)
    change chainBoundary _ = chainBoundary _ + chainBoundary _ at h
    rw [h, hc, chainBoundary_firstRoundLoops, add_zero]
  simpa only [key] using existsUnique_loops hL base hb

private theorem firstRoundLoops_add_mem (hL : 2 ≤ L) (base : Site L) (w : F2 × F2)
    (s : Location L (T + 1) → F2) (hs : s ∈ (plaquetteHom L T).range) :
    firstRoundLoops base w + s ∈ (detectorHom hL).ker := by
  refine (detectorHom hL).ker.add_mem ?_ ?_
  · exact chainBoundary_firstRoundLoops base w
  · exact ((mem_range_plaquetteHom_iff hL s).1 hs).1

/-- The rates of the phenomenological model: `p` for every data edge and `q` for every syndrome
bit. -/
abbrev phenomRate (L T : ℕ) (p q : ℝ) : Location L T → ℝ := Sum.elim (fun _ => p) fun _ => q

private theorem phenomRate_pos {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (l : Location L T) :
    0 < phenomRate L T p q l := by
  rcases l with _ | _
  exacts [hp0, hq0]

private theorem phenomRate_lt_one {p q : ℝ} (hp1 : p < 1) (hq1 : q < 1) (l : Location L T) :
    phenomRate L T p q l < 1 := by
  rcases l with _ | _
  exacts [hp1, hq1]

private theorem cosetProb_eq_gaugePartition' {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (e : Location L (T + 1) → F2) :
    CosetDecoding.cosetProb (plaquetteHom L T).range
        (fun x => faultWeight (phenomRate L (T + 1) p q) (F2.support x)) e =
      (∏ l, Real.sqrt (phenomRate L (T + 1) p q l * (1 - phenomRate L (T + 1) p q l))) /
        Nat.card (plaquetteHom L T).ker * gaugePartition (nishimoriBeta p) (nishimoriBeta q) e := by
  rw [Nishimori.cosetProb_range_eq_signedPartition (phenomRate_pos hp0 hq0)
    (phenomRate_lt_one hp1 hq1), gaugePartition_eq_signedPartition]
  congr 2
  funext l
  rcases l with _ | _ <;> rfl

/-- The probability of an event of a random set of faults as a sum over indicator words. -/
theorem eventProb_ofSet {w : Finset (Location L T) → ℝ} (R : (Location L T → F2) → Prop)
    [DecidablePred R] :
    eventProb w (fun F => R (F2.indicator F)) = ∑ e, if R e then w (F2.support e) else 0 := by
  classical
  rw [AdversarialExamples.eventProb_eq_sum_ite]
  refine Fintype.sum_equiv ⟨F2.indicator, F2.support, F2.support_indicator,
    F2.indicator_support⟩ _ _ fun F => ?_
  simp only [Equiv.coe_fn_mk, F2.support_indicator]

/-- **Faulty syndrome measurements: the posterior probability of a homology class is a ratio of
partition functions of the random-plaquette gauge model.** In each of `T + 1` rounds every data edge
flips with rate `p` and every syndrome bit is wrong with rate `q`, independently, and a perfect
measurement closes the experiment. Let `E` be a set of faults with the observed record. Given this
record, the total data error of the actual faults `F` agrees with that of `E` and `ℓ_w` up to a
stabilizer with the conditional probability `Z(E + ℓ_w) / ∑ w', Z(E + ℓ_w')`. Here `Z(e)` is the
partition function `gaugePartition` with the signs `(-1)^{e}` on the plaquettes and the couplings
`Kp`, `Kq` with `e^{-2 Kp} = p / (1 - p)` and `e^{-2 Kq} = q / (1 - q)`
(Gottesman, Section 17.3.5, the fault-tolerant case). -/
theorem posterior_eq_gaugePartition_ratio (hL : 2 ≤ L) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (base : Site L) (E : Finset (Location L (T + 1))) (w : F2 × F2) :
    eventProb (faultWeight (phenomRate L (T + 1) p q)) (fun F =>
        chainBoundary (ofSet F) = chainBoundary (ofSet E) ∧
          project (ofSet F) + project (ofSet E) + loops base w ∈ (toricCode L hL).C_Z) /
      eventProb (faultWeight (phenomRate L (T + 1) p q)) (fun F =>
        chainBoundary (ofSet F) = chainBoundary (ofSet E)) =
    gaugePartition (nishimoriBeta p) (nishimoriBeta q)
        (F2.indicator E + firstRoundLoops base w) /
      ∑ w', gaugePartition (nishimoriBeta p) (nishimoriBeta q)
        (F2.indicator E + firstRoundLoops base w') := by
  classical
  have key := CosetDecoding.posterior_eq_ratio (detector_eq_iff hL)
    (existsUnique_firstRoundLoops hL base) (firstRoundLoops_add_mem hL base)
    (Nishimori.const_pos (phenomRate_pos hp0 hq0) (phenomRate_lt_one hp1 hq1)
      (plaquetteHom L T)).ne' (cosetProb_eq_gaugePartition' hp0 hp1 hq0 hq1) (F2.indicator E) w
  rw [← key, CosetDecoding.synSuccProb, CosetDecoding.synProb]
  simp only [ofSet_eq_ofWord]
  rw [eventProb_ofSet fun e => chainBoundary (ofWord e) = chainBoundary (ofWord (F2.indicator E)),
    eventProb_ofSet fun e => chainBoundary (ofWord e) = chainBoundary (ofWord (F2.indicator E)) ∧
      project (ofWord e) + project (ofWord (F2.indicator E)) + loops base w ∈
        (toricCode L hL).C_Z]
  have hiff : ∀ e, (chainBoundary (ofWord e) = chainBoundary (ofWord (F2.indicator E)) ∧
      project (ofWord e) + project (ofWord (F2.indicator E)) + loops base w ∈
        (toricCode L hL).C_Z) ↔
      (chainBoundary (ofWord e) = chainBoundary (ofWord (F2.indicator E)) ∧
        e - (F2.indicator E + firstRoundLoops base w) ∈ (plaquetteHom L T).range) := by
    refine fun e => and_congr_right fun he => ?_
    rw [mem_range_plaquetteHom_iff hL, word_sub, project_add, project_add,
      project_firstRoundLoops, add_assoc (project (ofWord e))]
    refine (and_iff_right ?_).symm
    have h1 := map_add (detectorHom hL) e (F2.indicator E + firstRoundLoops base w)
    have h2 := map_add (detectorHom hL) (F2.indicator E) (firstRoundLoops base w)
    change chainBoundary _ = chainBoundary _ + chainBoundary _ at h1 h2
    rw [h1, h2, chainBoundary_firstRoundLoops, add_zero, he, f2_vec2_self]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hiff e).1 h1) h2
    · exact absurd ((hiff e).2 h2) h1
    · rfl
  · exact sum_congr rfl fun e _ => by congr

/-- **The probability of success of maximum-likelihood decoding with faulty syndromes is a disorder
average of the gauge model.** A decoder assigns to every record `d` of the differences of the star
measurements a set of faults `Q d`, given by its indicator word. For a most likely choice, the
probability that the correction is right up to a stabilizer is the average over the random signs `E`
of the largest of the four ratios `Z(E + ℓ_w) / ∑ w', Z(E + ℓ_w')`. -/
theorem succProb_eq_sum_gaugePartition (hL : 2 ≤ L) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (base : Site L)
    {Q : (Fin (T + 2) → Site L → F2) → Location L (T + 1) → F2}
    (hQ : CosetDecoding.IsMaxLikelihood (plaquetteHom L T).range
      (fun e => chainBoundary (ofWord e))
      (fun e => faultWeight (phenomRate L (T + 1) p q) (F2.support e)) Q) :
    CosetDecoding.succProb (plaquetteHom L T).range (fun e => chainBoundary (ofWord e))
        (fun e => faultWeight (phenomRate L (T + 1) p q) (F2.support e)) Q =
      ∑ E, faultWeight (phenomRate L (T + 1) p q) (F2.support E) *
        ((⨆ w, gaugePartition (nishimoriBeta p) (nishimoriBeta q) (E + firstRoundLoops base w)) /
          ∑ w, gaugePartition (nishimoriBeta p) (nishimoriBeta q) (E + firstRoundLoops base w)) :=
  CosetDecoding.succProb_eq_sum_of_isMaxLikelihood (detector_eq_iff hL)
    (existsUnique_firstRoundLoops hL base) (firstRoundLoops_add_mem hL base)
    (Nishimori.const_pos (phenomRate_pos hp0 hq0) (phenomRate_lt_one hp1 hq1) (plaquetteHom L T))
    (cosetProb_eq_gaugePartition' hp0 hp1 hq0 hq1) (gaugePartition_pos _ _) hQ

/-! ### The local gauge symmetry -/

/-- **The gauge transformations.** A set of plaquettes has no boundary exactly when it is the
boundary of a set `k` of cubes, up to the whole horizontal plane of the first round (`c = 1`). In
the dual lattice, `k` is a set of sites, and the transformation flips the spins of all the edges at
these sites. -/
theorem plaquetteHom_eq_zero_iff (hL : 2 ≤ L)
    (g : (Fin (T + 1) → Site L → F2) × (Fin T → Edge L → F2)) :
    plaquetteHom L T g = 0 ↔ ∃ (k : Fin T → Site L → F2) (c : F2),
      g.1 = (fun t => timeDiff k t + if t = 0 then Function.const (Site L) c else 0) ∧
        g.2 = fun t => faceBoundary (k t) := by
  have hconst : ∀ c : F2, faceBoundary (Function.const (Site L) c) = 0 := fun c => by
    rw [faceBoundary_eq_zero_iff]
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  have hdiff : ∀ (k : Fin T → Site L → F2) t,
      timeDiff (fun t => faceBoundary (k t)) t = faceBoundary (timeDiff k t) := by
    intro k t
    rw [timeDiff, timeDiff, faceBoundary_add]
    congr 1
    · cases t using Fin.lastCases <;> simp [faceBoundary_zero]
    · cases t using Fin.cases <;> simp [faceBoundary_zero]
  constructor
  · intro h
    have h1 : ∀ t, faceBoundary (g.1 t) = timeDiff g.2 t := fun t => by
      have h2 : faceBoundary (g.1 t) + timeDiff g.2 t = 0 :=
        funext fun q => congrFun h (.inl (t, q))
      calc _ = faceBoundary (g.1 t) + timeDiff g.2 t + timeDiff g.2 t := by
            rw [add_assoc, F2.vec_add_self, add_zero]
        _ = _ := by rw [h2, zero_add]
    have hhom : ∀ s : Finset (Fin (T + 1)), faceBoundary (∑ t ∈ s, g.1 t) =
        ∑ t ∈ s, faceBoundary (g.1 t) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp [faceBoundary_zero]
      | insert t s ht ih => rw [sum_insert ht, sum_insert ht, faceBoundary_add, ih]
    have hs : faceBoundary (∑ t, g.1 t) = 0 := by
      rw [hhom, sum_congr rfl fun t _ => h1 t]
      exact sum_timeDiff F2.vec_add_self g.2
    obtain ⟨c, hc⟩ : ∃ c : F2, ∑ t, g.1 t = Function.const (Site L) c := by
      rcases (faceBoundary_eq_zero_iff _).1 hs with h0 | h0
      exacts [⟨0, h0⟩, ⟨1, h0⟩]
    obtain ⟨k, hk⟩ := (exists_timeDiff_iff F2.vec_add_self
      fun t => g.1 t + if t = 0 then Function.const (Site L) c else 0).2 <| by
        rw [sum_add_distrib, hc, sum_ite_eq' univ 0 fun _ => Function.const (Site L) c]
        simp only [mem_univ, ↓reduceIte]
        exact F2.vec_add_self _
    refine ⟨k, c, funext fun t => ?_, ?_⟩
    · rw [hk, add_assoc, F2.vec_add_self, add_zero]
    · refine timeDiff_injective F2.vec_add_self (funext fun t => ?_)
      rw [hdiff, hk, faceBoundary_add, ← h1]
      split_ifs
      · rw [hconst, add_zero]
      · rw [faceBoundary_zero, add_zero]
  · rintro ⟨k, c, h1, h2⟩
    have h3 : ∀ t, faceBoundary (g.1 t) = timeDiff g.2 t := fun t => by
      rw [h1, h2, hdiff, faceBoundary_add]
      split_ifs
      · rw [hconst, add_zero]
      · rw [faceBoundary_zero, add_zero]
    have h4 : ∀ t, boundary (Fin.snoc (α := fun _ => Edge L → F2) g.2 0 t) = 0 := fun t => by
      cases t using Fin.lastCases with
      | last => simp
      | cast t => rw [Fin.snoc_castSucc, h2, boundary_faceBoundary hL]
    funext x
    rcases x with ⟨t, q⟩ | ⟨t, v⟩
    · change (faceBoundary (g.1 t) + timeDiff g.2 t) q = 0
      rw [h3, F2.vec_add_self]
      rfl
    · exact congrFun (h4 t) v

/-- The gauge group has `2 ^ (L² T + 1)` elements. -/
theorem card_ker_plaquetteHom (hL : 2 ≤ L) :
    Nat.card (plaquetteHom L T).ker = 2 ^ (L ^ 2 * T + 1) := by
  let φ : (Fin T → Site L → F2) × F2 → (plaquetteHom L T).ker := fun x =>
    ⟨(fun t => timeDiff x.1 t + if t = 0 then Function.const (Site L) x.2 else 0,
        fun t => faceBoundary (x.1 t)),
      (plaquetteHom_eq_zero_iff hL _).2 ⟨x.1, x.2, rfl, rfl⟩⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨k, c⟩ ⟨k', c'⟩ h
      have h1 : (fun t => timeDiff k t + if t = 0 then Function.const (Site L) c else 0) =
          fun t => timeDiff k' t + if t = 0 then Function.const (Site L) c' else 0 :=
        congrArg (fun z => z.val.1) h
      have h2 := congrArg (fun z : Fin (T + 1) → Site L → F2 => ∑ t, z t) h1
      simp only [sum_add_distrib, sum_timeDiff F2.vec_add_self, zero_add, sum_ite_eq', mem_univ,
        ↓reduceIte] at h2
      have hc : c = c' := congrFun h2 (⟨0, by omega⟩, ⟨0, by omega⟩)
      subst hc
      have h3 : timeDiff k = timeDiff k' := funext fun t => add_right_cancel (congrFun h1 t)
      rw [timeDiff_injective F2.vec_add_self h3]
    · rintro ⟨g, hg⟩
      obtain ⟨k, c, h1, h2⟩ := (plaquetteHom_eq_zero_iff hL g).1 hg
      exact ⟨(k, c), Subtype.ext (Prod.ext h1.symm h2.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

/-- **The probability of a class of fault histories is a partition function of the gauge model.**
In `T + 1` noisy rounds on the `L × L` torus, the histories with the same record of detectors as `e`
and the same homology class have together the probability
`(p (1 - p)) ^ (L² (T + 1)) √(q (1 - q)) ^ (L² (T + 1)) / 2 ^ (L² T + 1) · Z(e)`. -/
theorem cosetProb_eq_gaugePartition (hL : 2 ≤ L) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (e : Location L (T + 1) → F2) :
    CosetDecoding.cosetProb (plaquetteHom L T).range
        (fun x => faultWeight (phenomRate L (T + 1) p q) (F2.support x)) e =
      (p * (1 - p)) ^ (L ^ 2 * (T + 1)) * Real.sqrt (q * (1 - q)) ^ (L ^ 2 * (T + 1)) /
        2 ^ (L ^ 2 * T + 1) * gaugePartition (nishimoriBeta p) (nishimoriBeta q) e := by
  rw [cosetProb_eq_gaugePartition' hp0 hp1 hq0 hq1, card_ker_plaquetteHom hL]
  congr 2
  · rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_prod,
      Fintype.card_sum, Fintype.card_fin]
    congr 1
    · rw [show (T + 1) * (L * L + L * L) = 2 * (L ^ 2 * (T + 1)) by ring, pow_mul,
        Real.sq_sqrt (mul_pos hp0 (sub_pos.2 hp1)).le]
    · congr 1
      ring
  · push_cast
    rfl

end Spacetime

end Toric

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistGramRed

/-!
# The leaf Pauli of a pair of Pauli-instrument runs

Iterating the coherent level reduction (`QHam.exists_gram_redW`) down to the level `0`, where
the reduced faults sit on the input waits of the raw magic states and the waits attributed to
them, gives Lemma 15.7 in operator form for Pauli-instrument runs with leaf bad sets: the
decoded Gram form of the two runs is one constant times the ideal level-`0` effect `gR`
between `P ψ` and `P' φ`, where `P` and `P'` are the explicit leaf Paulis of the two runs
(`QHam.leafP`). The twisted support and the twisted covariance of `QHam.gram_eq_of_twist`
follow with these leaf Paulis, the covariance for every raw frame (not only off the common bad
leaves).

## Main statements

* `QHam.exists_gram_leaf`: the Gram form of a pair of leaf-faulty Pauli-instrument runs is a
  constant times `⟨P ψ, gR_κ P' φ⟩`.
* `QHam.exists_twistSupp_pinst`: a leaf Pauli with twisted support.
* `QHam.exists_twist_pinst`: leaf Paulis of a pair of runs with twisted support and twisted
  covariance off the common bad leaves.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5 and Theorem 14.6 (level reduction), Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-! ### Fault runs from a clear register in closed form -/

section Closed

variable {L Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The product of the location operators along a program** on the register `s`: the
operator `N l (s l)` of every location `l` of the program, the last one first. -/
noncomputable def nprod (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (P : List (L × CSSTower.Op Q)) (s : L → Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  P.foldl (fun K y => N y.1 (s y.1) * K) 1

/-- The product of the location operators along a program extended by one location. -/
theorem nprod_snoc (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) (P : List (L × CSSTower.Op Q))
    (x : L × CSSTower.Op Q) (s : L → Bool) :
    nprod N (P ++ [x]) s = N x.1 (s x.1) * nprod N P s := by
  simp [nprod, List.foldl_append]

/-- The product of the location operators along a program ignores the cells outside it. -/
theorem nprod_update [DecidableEq L] (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    {P : List (L × CSSTower.Op Q)} {l : L} (hl : l ∉ P.map Prod.fst) (s : L → Bool) (c : Bool) :
    nprod N P (Function.update s l c) = nprod N P s :=
  foldl_congr_mem (fun x hx _ => by rw [Function.update_of_ne (ne_of_not_mem_fst hl hx)]) 1

/-- **A fault run from a clear register in closed form**: the amplitude of the configuration
`p` is that of the product of the location operators on the register `p.1` applied to the
input, provided the register is clear outside the program. -/
theorem runF_cfgOf_apply [Fintype L] [DecidableEq L] (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (x : (Q → F2) → ℂ) :
    ∀ P : List (L × CSSTower.Op Q), (P.map Prod.fst).Nodup → ∀ p : Cfg L Q,
      QRead.runF (QRead.cfgOf x) P N p =
        if ∀ l, l ∉ P.map Prod.fst → p.1 l = false then (nprod N P p.1 *ᵥ x) p.2 else 0 := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ p
    simp only [QRead.runF, List.foldl_nil, QRead.cfgOf, List.map_nil, List.not_mem_nil,
      not_false_eq_true, forall_const, nprod, one_mulVec]
    by_cases hs : ∀ l, p.1 l = false
    · have h0 : p.1 = 0 := funext hs
      simp [h0, hs]
    · have h0 : p.1 ≠ 0 := fun h => hs fun l => by rw [h]; rfl
      simp [h0, hs]
  | append_singleton P x ih =>
    intro hnd p
    have hnd' : (P.map Prod.fst).Nodup := by
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).1
    have hx : x.1 ∉ P.map Prod.fst := by
      rw [List.map_append] at hnd
      intro h
      exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    rw [QRead.runF_snoc, slotC]
    simp only [ih hnd']
    have hcond : (∀ l, l ∉ P.map Prod.fst → Function.update p.1 x.1 false l = false) ↔
        ∀ l, l ∉ (P ++ [x]).map Prod.fst → p.1 l = false := by
      constructor
      · intro h l hl
        have hne : l ≠ x.1 := fun e => hl (by simp [e])
        have := h l (fun h' => hl (by simp [h']))
        rwa [Function.update_of_ne hne] at this
      · intro h l hl
        by_cases e : l = x.1
        · rw [e, Function.update_self]
        · rw [Function.update_of_ne e]
          exact h l (by simp [hl, e])
    by_cases hc : ∀ l, l ∉ (P ++ [x]).map Prod.fst → p.1 l = false
    · simp only [ite_eq_left hc, ite_eq_left (hcond.mpr hc), nprod_update N hx, nprod_snoc,
        ← mulVec_mulVec]
      rfl
    · simp only [ite_eq_right hc, ite_eq_right (mt hcond.mp hc), mul_zero, sum_const_zero]

/-- An operator commuting with every location operator commutes with their product. -/
theorem commute_nprod {N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ} {M : Matrix (Q → F2) (Q → F2) ℂ}
    {P : List (L × CSSTower.Op Q)} (h : ∀ x ∈ P, ∀ t, Commute M (N x.1 t)) (s : L → Bool) :
    Commute M (nprod N P s) := by
  induction P using List.reverseRecOn with
  | nil => exact Commute.one_right M
  | append_singleton P x ih =>
    rw [nprod_snoc]
    exact (h x (by simp) _).mul_right (ih fun y hy => h y (by simp [hy]))

/-- The product of the location operators vanishes with a vanishing factor. -/
theorem nprod_eq_zero {N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ} {P : List (L × CSSTower.Op Q)}
    {s : L → Bool} {x : L × CSSTower.Op Q} (hx : x ∈ P) (h : N x.1 (s x.1) = 0) :
    nprod N P s = 0 := by
  induction P using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton P y ih =>
    rw [nprod_snoc]
    rcases List.mem_append.mp hx with hx | hx
    · rw [ih hx, mul_zero]
    · rw [List.mem_singleton.mp hx] at h
      rw [h, zero_mul]

/-- **Pulling Pauli operators out of a product of location operators.** Let the operator of
every location `l ∈ Φ` be `κ_l` times the operator `N₀` at the outcome shifted by `δ_l`,
followed by the Pauli operator `X^{a_l} Z^{b_l}`, which commutes with the operators `N₀` of the
earlier locations, and let the other locations have the operators `N₀`. Then the product of the
operators along the program is one constant times the product of the operators `N₀` on the
shifted register, followed by `X^a Z^b` with `a`, `b` the sums over the locations in `Φ`. -/
theorem exists_nprod_pull [DecidableEq L] {N N₀ : L → Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {Φ : Finset L} {δ : L → Bool} {κ : L → ℂ} {a b : L → Q → F2}
    (h1 : ∀ l ∉ Φ, N l = N₀ l)
    (h2 : ∀ l ∈ Φ, ∀ t, N l t = κ l • (N₀ l (xor t (δ l)) * pmat (a l) (b l))) :
    ∀ P : List (L × CSSTower.Op Q),
      P.Pairwise (fun x y => y.1 ∈ Φ → ∀ t, Commute (pmat (a y.1) (b y.1)) (N₀ x.1 t)) →
      ∃ c : ℂ, ∀ s : L → Bool, nprod N P s = c • (nprod N₀ P
        (fun l => xor (s l) (if l ∈ Φ then δ l else false)) *
          pmat (P.map fun x => if x.1 ∈ Φ then a x.1 else 0).sum
            (P.map fun x => if x.1 ∈ Φ then b x.1 else 0).sum) := by
  intro P
  induction P using List.reverseRecOn with
  | nil => exact fun _ => ⟨1, fun s => by simp [nprod, pmat_zero_zero]⟩
  | append_singleton P y ih =>
    intro hP
    rw [List.pairwise_append] at hP
    obtain ⟨c, hc⟩ := ih hP.1
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    by_cases hy : y.1 ∈ Φ
    · refine ⟨κ y.1 * c * sg (b y.1 ⬝ᵥ (P.map fun x => if x.1 ∈ Φ then a x.1 else 0).sum),
        fun s => ?_⟩
      have hcomm := commute_nprod (N := N₀) (P := P)
        (fun x hx t => hP.2.2 x hx y (List.mem_singleton_self y) hy t)
        (fun l => xor (s l) (if l ∈ Φ then δ l else false))
      rw [nprod_snoc, nprod_snoc, h2 _ hy, hc, ite_eq_left hy, ite_eq_left hy, ite_eq_left hy]
      rw [smul_mul_smul_comm, mul_assoc, ← mul_assoc (pmat _ _), hcomm.eq, mul_assoc,
        pmat_mul_pmat, mul_smul_comm, mul_smul_comm, smul_smul, ← mul_assoc, add_comm (a y.1),
        add_comm (b y.1)]
    · refine ⟨c, fun s => ?_⟩
      rw [nprod_snoc, nprod_snoc, h1 _ hy, hc, ite_eq_right hy, ite_eq_right hy, ite_eq_right hy,
        add_zero, add_zero, Bool.xor_false, mul_smul_comm, ← mul_assoc]

omit [Fintype Q] [DecidableEq Q] in
/-- The record read from the register ignores the cells of the locations other than
measurements. -/
theorem regRec_congr [DecidableEq L] {P : List (L × CSSTower.Op Q)} {s s' : L → Bool}
    (h : ∀ x ∈ P, (∀ q, x.2 ≠ .meas q) ∨ s x.1 = s' x.1) : regRec P s = regRec P s' :=
  foldl_congr_mem (fun x hx r => by
    rcases h x hx with h | h
    · cases hop : x.2 with
      | meas q => exact absurd hop (h q)
      | _ => simp [qupd]
    · rw [h]) 0

variable {Out : Type}

/-- The ideal location operators along the program are the ideal Kraus operator. -/
theorem nprod_idealM (D : STower.Circuit Out) (s : D.L → Bool) :
    nprod (idealM D) D.prog s = D.krausOf 0 s :=
  foldl_congr_mem (fun x hx _ => by rw [idealM_eq D hx]; rfl) 1

/-- **The ideal run from a clear register**: its amplitude at `p` is that of the ideal Kraus
operator of the branch `p.1` applied to the input. -/
theorem runF_idealM_apply (D : STower.Circuit Out) (x : (D.Q → F2) → ℂ) (p : Cfg D.L D.Q) :
    QRead.runF (QRead.cfgOf x) D.prog (idealM D) p = (D.krausOf 0 p.1 *ᵥ x) p.2 := by
  rw [runF_cfgOf_apply _ x D.prog D.nodup, ite_eq_left fun l hl => absurd (D.complete l) hl,
    nprod_idealM]

/-- **A pulled run as a shifted ideal run**: if the product of the location operators `N` on
the register `s` is `c` times the ideal product on the register shifted by `w`, followed by
`U`, then the run with `N` from `x` is `c` times the ideal run from `U x` on the shifted
register. -/
theorem runF_pull (D : STower.Circuit Out) {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    {c : ℂ} {w : D.L → Bool} {U : Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (h : ∀ s, nprod N D.prog s = c • (nprod (idealM D) D.prog (fun l => xor (s l) (w l)) * U))
    (x : (D.Q → F2) → ℂ) (p : Cfg D.L D.Q) :
    QRead.runF (QRead.cfgOf x) D.prog N p =
      c * QRead.runF (QRead.cfgOf (U *ᵥ x)) D.prog (idealM D)
        (fun l => xor (p.1 l) (w l), p.2) := by
  rw [runF_cfgOf_apply _ x D.prog D.nodup, runF_cfgOf_apply _ _ D.prog D.nodup,
    ite_eq_left fun l hl => absurd (D.complete l) hl,
    ite_eq_left fun l hl => absurd (D.complete l) hl, h, smul_mulVec, ← mulVec_mulVec]
  rfl

/-- **The Gram form of two pulled runs**: for two families of location operators whose products
are constants times shifted ideal products followed by `U` and `U'`, the shifts lying on
locations that are not measurements and whose ideal operator at the outcome `1` vanishes, the
decoded Gram form of their runs from `x` and `x'` is one constant times that of the ideal runs
from `U x` and `U' x'`. -/
theorem exists_gramQ_pull [DecidableEq Out] (D : STower.Circuit Out)
    {N N' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} {c c' : ℂ} {w w' : D.L → Bool}
    {U U' : Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (h : ∀ s, nprod N D.prog s = c • (nprod (idealM D) D.prog (fun l => xor (s l) (w l)) * U))
    (h' : ∀ s,
      nprod N' D.prog s = c' • (nprod (idealM D) D.prog (fun l => xor (s l) (w' l)) * U'))
    (hw : ∀ l, w l = true → idealM D l true = 0 ∧ ∀ q, opOf D l ≠ .meas q)
    (hw' : ∀ l, w' l = true → idealM D l true = 0 ∧ ∀ q, opOf D l ≠ .meas q) :
    ∃ k : ℂ, ∀ (x x' : (D.Q → F2) → ℂ) (o : Out),
      gramQ (readQ D) (QRead.runF (QRead.cfgOf x) D.prog N)
          (QRead.runF (QRead.cfgOf x') D.prog N') o =
        k * gramQ (readQ D) (QRead.runF (QRead.cfgOf (U *ᵥ x)) D.prog (idealM D))
          (QRead.runF (QRead.cfgOf (U' *ᵥ x')) D.prog (idealM D)) o := by
  have hz : ∀ (y : (D.Q → F2) → ℂ) (p : Cfg D.L D.Q) (l : D.L), p.1 l = true →
      idealM D l true = 0 → QRead.runF (QRead.cfgOf y) D.prog (idealM D) p = 0 := by
    intro y p l hl h0
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
    rw [runF_cfgOf_apply _ y D.prog D.nodup, nprod_eq_zero hx (by rw [hl]; exact h0)]
    simp
  by_cases hww : w = w'
  · subst hww
    refine ⟨star c * c', fun x x' o => ?_⟩
    have hinv : Function.Involutive fun s : D.L → Bool => fun l => xor (s l) (w l) :=
      fun s => funext fun l => by simp
    have hr : ∀ s : D.L → Bool, regRec D.prog (fun l => xor (s l) (w l)) = regRec D.prog s :=
      fun s => regRec_congr fun y hy => by
        cases hwl : w y.1
        · exact Or.inr (by simp)
        · exact Or.inl fun q hq => (hw y.1 hwl).2 q ((opOf_eq' D hy).trans hq)
    rw [gramQ_eq_sum_ite, gramQ_eq_sum_ite, mul_sum,
      ← ((hinv.toPerm _).prodCongr (Equiv.refl _)).sum_comp]
    refine sum_congr rfl fun p _ => ?_
    simp only [Equiv.prodCongr_apply, Function.Involutive.coe_toPerm, Equiv.coe_refl,
      Prod.map_fst, Prod.map_snd, id, readQ, hr, runF_pull D h, runF_pull D h', star_mul,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    by_cases ho : D.readout (regRec D.prog p.1) = o
    · simp only [ho, ite_true]
      ring
    · simp [ho]
  · refine ⟨0, fun x x' o => ?_⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hww
    have h0 : idealM D l true = 0 := by
      cases hwl : w l
      · exact (hw' l (by simpa [hwl] using hl.symm)).1
      · exact (hw l hwl).1
    rw [zero_mul, gramQ_eq_sum_ite]
    refine sum_eq_zero fun p _ => ?_
    rw [runF_pull D h, runF_pull D h']
    by_cases hp : xor (p.1 l) (w l) = true
    · rw [hz _ _ l hp h0]
      simp
    · have hp' : xor (p.1 l) (w' l) = true := by
        revert hp hl
        generalize p.1 l = a
        generalize w l = b
        generalize w' l = b'
        cases a <;> cases b <;> cases b' <;> simp
      rw [hz (U' *ᵥ x') _ l hp' h0]
      simp

/-- **The Born rule for the ideal run from any input**: the decoded Gram norm of the ideal run
from `x` is the ideal outcome distribution on `x`. -/
theorem gramQ_idealM [DecidableEq Out] (D : STower.Circuit Out) (x : (D.Q → F2) → ℂ) (o : Out) :
    gramQ (readQ D) (QRead.runF (QRead.cfgOf x) D.prog (idealM D))
        (QRead.runF (QRead.cfgOf x) D.prog (idealM D)) o =
      ((bornLawI D (vecMulVec x (star x)) 0 o : ℝ) : ℂ) := by
  have hR m : D.qrecord 0 m = regRec D.prog m := (regRec_eq_qrec_zero D D.prog m).symm
  have hB : bornLawI D (vecMulVec x (star x)) 0 o = ∑ m, if D.readout (regRec D.prog m) = o
      then ∑ s, ‖(D.krausOf 0 m *ᵥ x) s‖ ^ 2 else 0 := by
    simp only [bornLawI, recDistI_pure, hR, ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_eq_single (regRec D.prog m) (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
    simp
  rw [hB, gramQ_eq_sum_ite, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun s _ => ?_
  by_cases h : D.readout (regRec D.prog s) = o <;>
    simp [h, readQ, runF_idealM_apply, Complex.conj_mul']

/-- **Polarization for matrices**: the sesquilinear form of a complex matrix is a combination of
its quadratic form at four vectors. -/
theorem polar_star_dotProduct_mulVec {n : Type} [Fintype n] (G : Matrix n n ℂ) (ψ φ : n → ℂ) :
    4 * (star ψ ⬝ᵥ (G *ᵥ φ)) = star (ψ + φ) ⬝ᵥ (G *ᵥ (ψ + φ)) - star (ψ - φ) ⬝ᵥ (G *ᵥ (ψ - φ)) -
      Complex.I * (star (ψ + Complex.I • φ) ⬝ᵥ (G *ᵥ (ψ + Complex.I • φ))) +
      Complex.I * (star (ψ - Complex.I • φ) ⬝ᵥ (G *ᵥ (ψ - Complex.I • φ))) := by
  simp only [star_add, star_sub, star_smul, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- A complex square matrix is determined by its quadratic form. -/
theorem ext_of_star_dotProduct_mulVec_self {n : Type} [Fintype n] {G G' : Matrix n n ℂ}
    (h : ∀ v, star v ⬝ᵥ (G *ᵥ v) = star v ⬝ᵥ (G' *ᵥ v)) : G = G' :=
  ext_of_star_dotProduct_mulVec fun ψ φ => by
    have h4 := polar_star_dotProduct_mulVec G ψ φ
    rw [h, h, h, h, ← polar_star_dotProduct_mulVec] at h4
    exact mul_left_cancel₀ four_ne_zero h4

end Closed

/-! ### Pauli instruments on waits attributed to first waits -/

section Fill

variable {Out : Type}

/-- **The first location on a qubit precedes the others on it**: in a scheduled program, a
location acting on `q` is the first wait `s` on `q` or comes strictly later. -/
theorem eq_or_lt_of_firstOn {L Q : Type} [DecidableEq Q] {P : List (L × CSSTower.Op Q)}
    {τ : L → ℕ} (hτ : IsSched P τ) {q : Q} {s : L} (hF : FirstOn q s P)
    {x : L × CSSTower.Op Q} (hx : x ∈ P) (hq : q ∈ opSupp x.2) :
    x = (s, .wait q) ∨ τ s < τ x.1 := by
  obtain ⟨P1, P2, rfl, h1⟩ := hF
  rcases List.mem_append.mp hx with hx | hx
  · exact absurd ((mem_opSupp_iff_mem_supp _ _).mp hq) (h1 x hx)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inl rfl
  · refine Or.inr (((List.pairwise_cons.mp (List.pairwise_append.mp hτ).2.1).1 x hx) ?_)
    exact Finset.not_disjoint_iff.mpr ⟨q, by simp [opSupp], hq⟩

/-- The ideal operator of a wait vanishes at the outcome `1`. -/
theorem idealM_true_of_wait (D : STower.Circuit Out) {l : D.L} {q : D.Q}
    (hop : opOf D l = .wait q) : idealM D l true = 0 := by
  unfold idealM idealK
  rw [hop]
  cases D.had l <;> cases D.ph l <;> simp [skraus, hkraus, baseH, baseKraus]

/-- The ideal operator of a plain wait is a scalar. -/
theorem idealM_plainWait (D : STower.Circuit Out) {l : D.L} {q : D.Q}
    (hop : opOf D l = .wait q) (hh : D.had l = false) (hp : D.ph l = false) (t : Bool) :
    idealM D l t = if t then 0 else 1 := by
  unfold idealM idealK
  rw [hop, hh, hp]
  cases t <;> simp [skraus, hkraus, baseH, baseKraus, faultX_zero, faultZ_zero, pmat_zero_zero]

/-- **A Pauli instrument at a plain wait** is its sign times the ideal wait at the shifted
outcome followed by the Pauli operator of its fault. -/
theorem pinstOp_plainWait (D : STower.Circuit Out) {l : D.L} {q : D.Q}
    (hop : opOf D l = .wait q) (hh : D.had l = false) (hp : D.ph l = false)
    (g : Fault × Bool × Bool) (t : Bool) :
    pinstOp D l g t = (if g.2.2 && g.2.1 then (-1 : ℂ) else 1) • (idealM D l (xor t g.2.1) *
      pmat (toF (faultX (opOf D l) g.1)) (toF (faultZ (opOf D l) g.1))) := by
  rw [idealM_plainWait D hop hh hp]
  obtain ⟨f, e, d⟩ := g
  unfold pinstOp
  rw [skraus_eq_pmat_mul, hop, hh, hp]
  cases t <;> cases e <;> cases d <;> simp [skraus, hkraus, baseH, baseKraus, faultX_zero,
    faultZ_zero, pmat_zero_zero]

variable {C : STower.Circuit Out} {τ : C.L → ℕ} {R : Type} {ι : R → C.Q} {wl : R → C.L}

/-- **A location of the filled circuit attributed to a first wait is a plain wait on its
qubit.** -/
theorem attr_firstWait {r : R} (hfirst : FirstOn (ι r) (wl r) C.prog)
    (hwl : C.had (wl r) = false ∧ C.ph (wl r) = false) {l : (wfill C τ).L}
    (hl : wattr C.prog τ l = wl r) :
    opOf (wfill C τ) l = .wait (ι r) ∧ (wfill C τ).had l = false ∧ (wfill C τ).ph l = false := by
  have hmem : (wl r, CSSTower.Op.wait (ι r)) ∈ C.prog := by
    obtain ⟨P1, P2, h, -⟩ := hfirst
    rw [h]
    simp
  have hop : opOf C (wl r) = .wait (ι r) := opOf_eq' C hmem
  rcases l with l | c
  · rw [wattr_inl] at hl
    subst hl
    exact ⟨opOf_eq' (wfill C τ) (x := (Sum.inl (wl r), .wait (ι r)))
      (mem_wprog.mpr (Or.inl ⟨_, hmem, rfl⟩)), hwl.1, hwl.2⟩
  · obtain ⟨x, hx, hx1, hq, -, -⟩ := isPrev_wattr C.prog τ c
    rw [hl] at hx1
    have hx2 : x.2 = .wait (ι r) := (opOf_eq' C hx).symm.trans (hx1 ▸ hop)
    rw [hx2] at hq
    have hc : c.val.2 = ι r := by simpa [opSupp] using hq
    refine ⟨?_, rfl, rfl⟩
    rw [← hc]
    exact opOf_eq' (wfill C τ) (x := (Sum.inr c, .wait c.val.2))
      (mem_wprog.mpr (Or.inr ⟨c, rfl⟩))

/-- **The Pauli operator of a fault at a wait attributed to a first wait commutes with the ideal
operators of the earlier locations** of the filled circuit: those acting on the same qubit are
the first wait and waits attributed to it. -/
theorem commute_pinst_fill (hτ : IsSched C.prog τ) (hfirst : ∀ r, FirstOn (ι r) (wl r) C.prog)
    (hwl : ∀ r, C.had (wl r) = false ∧ C.ph (wl r) = false)
    {x y : (wfill C τ).L × CSSTower.Op C.Q} (hx : x ∈ (wfill C τ).prog)
    (hy : y ∈ (wfill C τ).prog) (hle : wtime C.prog τ x.1 ≤ wtime C.prog τ y.1) {r : R}
    (hr : wattr C.prog τ y.1 = wl r) (f : Fault) (t : Bool) :
    Commute (pmat (toF (faultX (opOf (wfill C τ) y.1) f)) (toF (faultZ (opOf (wfill C τ) y.1) f)))
      (idealM (wfill C τ) x.1 t) := by
  obtain ⟨hopy, -, -⟩ := attr_firstWait (τ := τ) (hfirst r) (hwl r) hr
  have hL := isLocalMat_pmat (toF_faultX_mem_supF (opOf (wfill C τ) y.1) f)
    (toF_faultZ_mem_supF (opOf (wfill C τ) y.1) f)
  have hN : IsLocalMat (opSupp x.2) (idealM (wfill C τ) x.1 t) := by
    rw [idealM_eq _ hx]
    exact isLocalMat_skraus _ _ _ _ _ _
  by_cases hd : Disjoint (opSupp (opOf (wfill C τ) y.1)) (opSupp x.2)
  · exact IsLocalMat.commute hL hN hd
  have hq : ι r ∈ opSupp x.2 := by
    by_contra hn
    exact hd (by rw [hopy]; exact Finset.disjoint_singleton_left.mpr hn)
  suffices h : ∃ q, opOf (wfill C τ) x.1 = .wait q ∧ (wfill C τ).had x.1 = false ∧
      (wfill C τ).ph x.1 = false by
    obtain ⟨q, h1, h2, h3⟩ := h
    rw [idealM_plainWait _ h1 h2 h3]
    cases t <;> simp
  rcases mem_wprog.mp hx with ⟨x₀, hx₀, rfl⟩ | ⟨c', rfl⟩
  · rcases eq_or_lt_of_firstOn hτ (hfirst r) hx₀ hq with h | h
    · have hx₁ : wattr C.prog τ (Sum.inl x₀.1) = wl r := by rw [h]; rfl
      obtain ⟨h1, h2, h3⟩ := attr_firstWait (τ := τ) (hfirst r) (hwl r) hx₁
      exact ⟨_, h1, h2, h3⟩
    exfalso
    rcases mem_wprog.mp hy with ⟨y₀, hy₀, rfl⟩ | ⟨c, rfl⟩
    · rw [wattr_inl] at hr
      simp only [wtime, Sum.elim_inl, hr] at hle
      omega
    · obtain ⟨-, -, -, -, -, hmax⟩ := isPrev_wattr C.prog τ c
      rw [hr] at hmax
      have hc : c.val.2 = ι r := CSSTower.Op.wait.inj ((opOf_eq' (wfill C τ) hy).symm.trans
        (attr_firstWait (τ := τ) (hfirst r) (hwl r) hr).1)
      simp only [wtime, Sum.elim_inl, Sum.elim_inr] at hle
      have hne : τ x₀.1 ≠ c.val.1 := fun he => c.property.2 ⟨x₀, hx₀, he, hc ▸ hq⟩
      have := hmax x₀ hx₀ (hc ▸ hq) (lt_of_le_of_ne hle hne)
      omega
  · exact ⟨c'.val.2, opOf_eq' _ hx, rfl, rfl⟩

/-- **Pauli instruments on waits attributed to first waits, pulled out**: the product of the
location operators is one constant times the ideal product on the register shifted by the
outcome shifts of the instruments, followed by the product of the Pauli operators of their
faults. -/
theorem exists_nprod_pinst_fill (hτ : IsSched C.prog τ)
    (hfirst : ∀ r, FirstOn (ι r) (wl r) C.prog)
    (hwl : ∀ r, C.had (wl r) = false ∧ C.ph (wl r) = false) {Φ : Finset (wfill C τ).L}
    (hΦ : ∀ l ∈ Φ, ∃ r, wattr C.prog τ l = wl r) (g : (wfill C τ).L → Fault × Bool × Bool) :
    ∃ c : ℂ, ∀ s, nprod (pinstM (wfill C τ) Φ g) (wfill C τ).prog s =
      c • (nprod (idealM (wfill C τ)) (wfill C τ).prog
        (fun l => xor (s l) (if l ∈ Φ then (g l).2.1 else false)) *
        pmat ((wfill C τ).prog.map fun x =>
            if x.1 ∈ Φ then toF (faultX (opOf (wfill C τ) x.1) (g x.1).1) else 0).sum
          ((wfill C τ).prog.map fun x =>
            if x.1 ∈ Φ then toF (faultZ (opOf (wfill C τ) x.1) (g x.1).1) else 0).sum) := by
  refine exists_nprod_pull (N := pinstM (wfill C τ) Φ g) (N₀ := idealM (wfill C τ))
    (δ := fun l => (g l).2.1) (κ := fun l => if (g l).2.2 && (g l).2.1 then (-1 : ℂ) else 1)
    (a := fun l => toF (faultX (opOf (wfill C τ) l) (g l).1))
    (b := fun l => toF (faultZ (opOf (wfill C τ) l) (g l).1))
    (fun l hl => ite_eq_right hl) (fun l hl t => ?_) _ ?_
  · obtain ⟨r, hr⟩ := hΦ l hl
    obtain ⟨h1, h2, h3⟩ := attr_firstWait (τ := τ) (hfirst r) (hwl r) hr
    exact (congrFun (ite_eq_left hl) t).trans (pinstOp_plainWait _ h1 h2 h3 (g l) t)
  · refine (sorted_wprog C.prog τ).imp_of_mem fun hx hy hle hyΦ t => ?_
    obtain ⟨r, hr⟩ := hΦ _ hyΦ
    exact commute_pinst_fill hτ hfirst hwl hx hy hle hr _ t

/-- A sum along the program of a circuit is the sum over its locations. -/
theorem sum_map_prog (D : STower.Circuit Out) {M : Type} [AddCommMonoid M] (f : D.L → M) :
    (D.prog.map fun x => f x.1).sum = ∑ l, f l := by
  have h : D.prog.map (fun x => f x.1) = (D.prog.map Prod.fst).map f := by
    rw [List.map_map]
    rfl
  rw [h, ← List.sum_toFinset f D.nodup]
  exact Finset.sum_congr (Finset.eq_univ_of_forall fun l => List.mem_toFinset.mpr (D.complete l))
    fun _ _ => rfl

/-- **The Pauli operators of the instruments, moved to the first waits**: summed over the
locations of `Φ`, waits attributed to first waits, the `X` (or `Z`) parts of the faults of the
instruments are, on the qubit of the first wait `wl r`, the part of the fault moved to `wl r`
from the waits attributed to it, and vanish on the other qubits. The part is read by `π` and
placed by `F`, as `faultX` places the bit `f.1.1.1` (or `faultZ` the bit `f.2.1.1`). -/
theorem sum_fault_fill (π : Fault →+ Bool) (F : CSSTower.Op C.Q → Fault → C.Q → Bool)
    (hF : ∀ q f, F (.wait q) f = Pi.single q (π f))
    (hemb : ∀ (q q' : C.Q) f, π (emb (.wait q) q' f) = π f)
    {Φ : Finset (C.L ⊕ WCell C.prog τ)} (g : C.L ⊕ WCell C.prog τ → Fault × Bool × Bool)
    (hp : ∀ l, π (pinstF Φ g l) = if l ∈ Φ then π (g l).1 else false)
    (op : C.L ⊕ WCell C.prog τ → CSSTower.Op C.Q)
    (hop : ∀ l ∈ Φ, ∀ r, wattr C.prog τ l = wl r → op l = .wait (ι r))
    (hfirst : ∀ r, FirstOn (ι r) (wl r) C.prog)
    (hι : Function.Injective ι) (hwlinj : Function.Injective wl)
    (hΦ : ∀ l ∈ Φ, ∃ r, wattr C.prog τ l = wl r) :
    ∑ l, (if l ∈ Φ then toF (F (op l) (g l).1) else 0) =
      ext ι (fun r => toF (F (opOf C (wl r)) (wfault (pinstF Φ g) (opOf C) (wl r))) (ι r)) := by
  have hopr : ∀ r, opOf C (wl r) = .wait (ι r) := fun r => by
    obtain ⟨P1, P2, h, -⟩ := hfirst r
    exact opOf_eq' C (x := (wl r, .wait (ι r))) (by rw [h]; simp)
  have hterm : ∀ l r, (if l ∈ Φ then toF (F (op l) (g l).1) else 0) (ι r) =
      if l ∈ Φ ∧ wattr C.prog τ l = wl r then bf (π (g l).1) else 0 := by
    intro l r
    by_cases hlΦ : l ∈ Φ
    · obtain ⟨r', hr'⟩ := hΦ l hlΦ
      rw [ite_eq_left hlΦ, hop l hlΦ r' hr', hF, CSSTower.toF_single, Pi.single_apply, hr']
      by_cases h : r' = r
      · subst h
        simp [hlΦ]
      · simp [hlΦ, hι.ne (Ne.symm h), hwlinj.ne h]
    · simp [hlΦ]
  refine (eq_ext_comp hι fun z hz => ?_).trans (congrArg (ext ι) (funext fun r => ?_))
  · rw [Finset.sum_apply]
    refine sum_eq_zero fun l _ => ?_
    by_cases hlΦ : l ∈ Φ
    · obtain ⟨r, hr⟩ := hΦ l hlΦ
      rw [ite_eq_left hlΦ, hop l hlΦ r hr, hF, CSSTower.toF_single, Pi.single_apply,
        ite_eq_right fun h => hz ⟨r, h.symm⟩]
    · rw [ite_eq_right hlΦ]
      rfl
  · rw [Function.comp_apply, Finset.sum_apply, Finset.sum_congr rfl fun l _ => hterm l r,
      Fintype.sum_sum_type, hopr r, hF, CSSTower.toF_single, Pi.single_eq_same, wfault, map_add,
      map_sum, bf_add, QRead.bf_sum, hopr r]
    simp only [hemb, hp, wattr_inl]
    congr 1
    · refine (Fintype.sum_eq_single (wl r) fun l hl => ?_).trans ?_
      · simp [hl]
      · by_cases h : Sum.inl (wl r) ∈ Φ <;> simp [h]
    · rw [Finset.sum_filter]
      refine sum_congr rfl fun c _ => ?_
      by_cases h : Sum.inr c ∈ Φ <;> by_cases h' : wprev C.prog τ c = wl r <;> simp [h, h', wattr]

end Fill

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] {A : FCircuit Out} {M : MagicIn A Rm}
  {F : Fac}

/-- **The ideal Gram form of the level `0`**: the decoded Gram form of two ideal runs of the
slice `κ'` of the level `0` (with its waits) is the sesquilinear form of `gR_κ`. -/
theorem gram_ideal_zero (κ' κ : (compW A M F).C.L → Bool) (ψ φ : (Rm × F.Lv → F2) → ℂ) :
    gramQ (readQ ((lvn A M F 0).slice κ'))
        (runW A M F 0 (idealM ((lvn A M F 0).slice κ')) ψ)
        (runW A M F 0 (idealM ((lvn A M F 0).slice κ')) φ) κ =
      star ψ ⬝ᵥ (gR A M F κ' κ *ᵥ φ) := by
  refine (gram_eq_gBW A M F κ' 0 _ _ ψ φ κ).trans
    (congrArg (fun G => star ψ ⬝ᵥ (G *ᵥ φ)) (ext_of_star_dotProduct_mulVec_self fun v => ?_))
  set x := isoM (jlevelW (compMagic A M F) 0).ι *ᵥ v
  have hR : star v ⬝ᵥ (gR A M F κ' κ *ᵥ v) = star x ⬝ᵥ (gE ((lv0 A M F).slice κ') κ *ᵥ x) := by
    rw [gR, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    rfl
  obtain ⟨G₀, hG₀, hb⟩ := bornLawI_wfill ((lv0 A M F).slice κ')
    (seqTime (jlevel0 (compMagic A M F)).B) (isSched_seqTime _) (vecMulVec x (star x)) 0
  have h0 : G₀ = 0 := funext fun l => hG₀ l fun _ _ => rfl
  subst h0
  have e1 := gram_eq_gBW A M F κ' 0 (idealM ((lvn A M F 0).slice κ'))
    (idealM ((lvn A M F 0).slice κ')) v v κ
  have e2 := gramQ_idealM ((lvn A M F 0).slice κ') x κ
  have e3 : bornLawI ((lvn A M F 0).slice κ') (vecMulVec x (star x)) 0 κ =
      bornLawI (wfill ((lv0 A M F).slice κ') (seqTime (jlevel0 (compMagic A M F)).B))
        (vecMulVec x (star x)) 0 κ := rfl
  have e4 : bornLawI ((lv0 A M F).slice κ') (vecMulVec x (star x)) 0 κ =
      recDistI ((lv0 A M F).slice κ') (vecMulVec x (star x)) 0 κ := by
    rw [bornLawI]
    exact (Fintype.sum_eq_single κ fun r hr => ite_eq_right hr).trans (ite_eq_left rfl)
  have e5 := (congrArg (fun t : ℝ => (t : ℂ))
    (e3.trans ((congrFun hb κ).symm.trans e4))).trans
      (hR.trans (dot_gE ((lv0 A M F).slice κ') x κ)).symm
  exact (e1.symm.trans e2).trans e5

/-- **The level `0`**: Pauli instruments on fault paths of the level `0` with its waits, all
attributed to input waits of raw magic states, act as the leaf Paulis on the raw input. The
decoded Gram form of the two runs is one constant times `⟨P ψ, gR_κ P' φ⟩`. -/
theorem exists_gram_zero (κ' : (compW A M F).C.L → Bool)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) 0).B.L}
    (hΦ : jbadToW (compMagic A M F) 0 Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) 0 Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) 0).B.L → Fault × Bool × Bool) :
    ∃ c : ℂ, ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
      gramQ (readQ ((lvn A M F 0).slice κ'))
          (runW A M F 0 (pinstM ((lvn A M F 0).slice κ') Φ g) ψ)
          (runW A M F 0 (pinstM ((lvn A M F 0).slice κ') Φ' g') φ) κ =
        c * (star (pmat (leafP A M F κ' 0 Φ g).1 (leafP A M F κ' 0 Φ g).2 *ᵥ ψ) ⬝ᵥ
          (gR A M F κ' κ *ᵥ
            (pmat (leafP A M F κ' 0 Φ' g').1 (leafP A M F κ' 0 Φ' g').2 *ᵥ φ))) := by
  have hatt : ∀ {Ψ : Finset ((lvn A M F 0).slice κ').L},
      jbadToW (compMagic A M F) 0 Ψ ⊆ leafW A M F → ∀ l ∈ Ψ, ∃ r,
        wattr ((lv0 A M F).slice κ').prog (seqTime (jlevel0 (compMagic A M F)).B) l =
          (compMagic A M F).wl r := by
    intro Ψ hΨ l hl
    have h : wattr ((lv0 A M F).slice κ').prog (seqTime (jlevel0 (compMagic A M F)).B) l ∈
        jbadToW (compMagic A M F) 0 Ψ := mem_image_of_mem _ hl
    obtain ⟨r, -, hr⟩ := mem_image.mp (hΨ h)
    exact ⟨r, hr.symm⟩
  have hop : ∀ {Ψ : Finset ((lvn A M F 0).slice κ').L},
      jbadToW (compMagic A M F) 0 Ψ ⊆ leafW A M F → ∀ l ∈ Ψ, ∀ r,
        wattr ((lv0 A M F).slice κ').prog (seqTime (jlevel0 (compMagic A M F)).B) l =
          (compMagic A M F).wl r →
        opOf ((lvn A M F 0).slice κ') l = .wait ((compMagic A M F).ι r) :=
    fun _ _ _ r hr => (attr_firstWait (C := (lv0 A M F).slice κ')
      (τ := seqTime (jlevel0 (compMagic A M F)).B) ((compMagic A M F).first r)
      ((compMagic A M F).wlf κ' r) hr).1
  have hw : ∀ {Ψ : Finset ((lvn A M F 0).slice κ').L},
      jbadToW (compMagic A M F) 0 Ψ ⊆ leafW A M F →
      ∀ (h : ((lvn A M F 0).slice κ').L → Fault × Bool × Bool) l,
        (if l ∈ Ψ then (h l).2.1 else false) = true →
        idealM ((lvn A M F 0).slice κ') l true = 0 ∧
          ∀ q, opOf ((lvn A M F 0).slice κ') l ≠ .meas q := by
    intro Ψ hΨ h l hl
    by_cases hlΨ : l ∈ Ψ
    · obtain ⟨r, hr⟩ := hatt hΨ l hlΨ
      have h1 := hop hΨ l hlΨ r hr
      refine ⟨idealM_true_of_wait _ h1, fun q hq => ?_⟩
      have h2 := h1.symm.trans hq
      cases h2
    · rw [ite_eq_right hlΨ] at hl
      cases hl
  let πX : Fault →+ Bool :=
    { toFun := fun f => f.1.1.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let πZ : Fault →+ Bool :=
    { toFun := fun f => f.2.1.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hX : ∀ {Ψ : Finset ((lvn A M F 0).slice κ').L},
      jbadToW (compMagic A M F) 0 Ψ ⊆ leafW A M F →
      ∀ (h : ((lvn A M F 0).slice κ').L → Fault × Bool × Bool),
        (((lvn A M F 0).slice κ').prog.map fun x => if x.1 ∈ Ψ then
          toF (faultX (opOf ((lvn A M F 0).slice κ') x.1) (h x.1).1) else 0).sum =
        ext (jlevelW (compMagic A M F) 0).ι (leafP A M F κ' 0 Ψ h).1 := fun {Ψ} hΨ h =>
    (sum_map_prog ((lvn A M F 0).slice κ') fun l => if l ∈ Ψ then
      toF (faultX (opOf ((lvn A M F 0).slice κ') l) (h l).1) else 0).trans
    (sum_fault_fill (C := (lv0 A M F).slice κ')
      (τ := seqTime (jlevel0 (compMagic A M F)).B) πX faultX (fun _ _ => rfl) (fun _ _ _ => rfl)
      h (fun l => by unfold pinstF; split_ifs <;> rfl) _ (hop hΨ) (compMagic A M F).first
      (compMagic A M F).inj (compMagic A M F).wlinj (hatt hΨ))
  have hZ : ∀ {Ψ : Finset ((lvn A M F 0).slice κ').L},
      jbadToW (compMagic A M F) 0 Ψ ⊆ leafW A M F →
      ∀ (h : ((lvn A M F 0).slice κ').L → Fault × Bool × Bool),
        (((lvn A M F 0).slice κ').prog.map fun x => if x.1 ∈ Ψ then
          toF (faultZ (opOf ((lvn A M F 0).slice κ') x.1) (h x.1).1) else 0).sum =
        ext (jlevelW (compMagic A M F) 0).ι (leafP A M F κ' 0 Ψ h).2 := fun {Ψ} hΨ h =>
    (sum_map_prog ((lvn A M F 0).slice κ') fun l => if l ∈ Ψ then
      toF (faultZ (opOf ((lvn A M F 0).slice κ') l) (h l).1) else 0).trans
    (sum_fault_fill (C := (lv0 A M F).slice κ')
      (τ := seqTime (jlevel0 (compMagic A M F)).B) πZ faultZ (fun _ _ => rfl) (fun _ _ _ => rfl)
      h (fun l => by unfold pinstF; split_ifs <;> rfl) _ (hop hΨ) (compMagic A M F).first
      (compMagic A M F).inj (compMagic A M F).wlinj (hatt hΨ))
  have hι : Function.Injective (jlevelW (compMagic A M F) 0).ι := (compMagic A M F).inj
  have hU : ∀ {Ψ : Finset ((lvn A M F 0).slice κ').L},
      jbadToW (compMagic A M F) 0 Ψ ⊆ leafW A M F →
      ∀ (h : ((lvn A M F 0).slice κ').L → Fault × Bool × Bool) ψ,
        pmat (((lvn A M F 0).slice κ').prog.map fun x => if x.1 ∈ Ψ then
            toF (faultX (opOf ((lvn A M F 0).slice κ') x.1) (h x.1).1) else 0).sum
          (((lvn A M F 0).slice κ').prog.map fun x => if x.1 ∈ Ψ then
            toF (faultZ (opOf ((lvn A M F 0).slice κ') x.1) (h x.1).1) else 0).sum *ᵥ
          (isoM (jlevelW (compMagic A M F) 0).ι *ᵥ ψ) =
        isoM (jlevelW (compMagic A M F) 0).ι *ᵥ
          (pmat (leafP A M F κ' 0 Ψ h).1 (leafP A M F κ' 0 Ψ h).2 *ᵥ ψ) := by
    intro Ψ hΨ h ψ
    rw [hX hΨ h, hZ hΨ h, mulVec_mulVec]
    exact (congrArg (· *ᵥ ψ) (pmat_ext_mul_isoM hι _ _)).trans (mulVec_mulVec _ _ _).symm
  obtain ⟨c, hc⟩ := exists_nprod_pinst_fill (C := (lv0 A M F).slice κ')
    (τ := seqTime (jlevel0 (compMagic A M F)).B) (isSched_seqTime _) (compMagic A M F).first
    ((compMagic A M F).wlf κ') (hatt hΦ) g
  obtain ⟨c', hc'⟩ := exists_nprod_pinst_fill (C := (lv0 A M F).slice κ')
    (τ := seqTime (jlevel0 (compMagic A M F)).B) (isSched_seqTime _) (compMagic A M F).first
    ((compMagic A M F).wlf κ') (hatt hΦ') g'
  obtain ⟨k, hk⟩ := exists_gramQ_pull ((lvn A M F 0).slice κ') hc hc' (hw hΦ g) (hw hΦ' g')
  refine ⟨k, fun ψ φ κ => (hk _ _ κ).trans ?_⟩
  have e := gram_ideal_zero κ' κ (pmat (leafP A M F κ' 0 Φ g).1 (leafP A M F κ' 0 Φ g).2 *ᵥ ψ)
    (pmat (leafP A M F κ' 0 Φ' g').1 (leafP A M F κ' 0 Φ' g').2 *ᵥ φ)
  unfold runW at e
  rw [← hU hΦ g ψ, ← hU hΦ' g' φ] at e
  exact congrArg (k * ·) e

/-- **Lemma 15.7 in operator form for leaf-faulty Pauli-instrument runs.** For Pauli
instruments `g` on `Φ` and `g'` on `Φ'` at the level `n`, whose level-`0` bad sets lie in the
input waits of the raw magic states, the decoded Gram form of their runs is one constant times
`⟨P ψ, gR_κ P' φ⟩`, with the leaf Paulis `P`, `P'` of the two runs. -/
theorem exists_gram_leaf (κ' : (compW A M F).C.L → Bool) :
    ∀ (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L},
      jbadToW (compMagic A M F) n Φ ⊆ leafW A M F →
      jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F →
      ∀ g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool,
      ∃ c : ℂ, ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
        gramQ (readQ ((lvn A M F n).slice κ'))
            (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ g) ψ)
            (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ' g') φ) κ =
          c * (star (pmat (leafP A M F κ' n Φ g).1 (leafP A M F κ' n Φ g).2 *ᵥ ψ) ⬝ᵥ
            (gR A M F κ' κ *ᵥ
              (pmat (leafP A M F κ' n Φ' g').1 (leafP A M F κ' n Φ' g').2 *ᵥ φ)))
  | 0, _, _, hΦ, hΦ', g, g' => exists_gram_zero κ' hΦ hΦ' g g'
  | n + 1, Φ, Φ', hΦ, hΦ', g, g' => by
    obtain ⟨j, hj⟩ := exists_gram_redW κ' n hΦ hΦ' g g'
    obtain ⟨c, hc⟩ := exists_gram_leaf κ' n hΦ hΦ' (redP A M F κ' n Φ g) (redP A M F κ' n Φ' g')
    exact ⟨j * c, fun ψ φ κ =>
      (hj ψ φ κ).trans ((congrArg (j * ·) (hc ψ φ κ)).trans (mul_assoc j c _).symm)⟩

/-- **The reduction to the level `0` keeps the bad set in the circuit**: the level-`0` bad set
of the reduced fault path is the bad set of the fault path of the level `n`. -/
theorem jbadToW_redPTo (κ' : (compW A M F).C.L → Bool) :
    ∀ (n : ℕ) (Φ : Finset (jlevelW (compMagic A M F) n).B.L)
      (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool),
      jbadToW (compMagic A M F) 0 (redPTo A M F κ' n Φ g).1 = jbadToW (compMagic A M F) n Φ
  | 0, _, _ => rfl
  | n + 1, _, _ => jbadToW_redPTo κ' n _ _

/-- The leaf Pauli of a fault path lives on its bad leaves. -/
theorem isLocalMat_leafP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (Φ : Finset (jlevelW (compMagic A M F) n).B.L)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    IsLocalMat (leafBad A M F n Φ) (pmat (leafP A M F κ' n Φ g).1 (leafP A M F κ' n Φ g).2) := by
  have h0 : ∀ r ∉ leafBad A M F n Φ, redFill (jlevel0 (compMagic A M F)).B
      (seqTime (jlevel0 (compMagic A M F)).B)
      (pinstF (redPTo A M F κ' n Φ g).1 (redPTo A M F κ' n Φ g).2) (Sum.inl r) = 0 := by
    intro r hr
    refine redFill_eq_zero _ _ _ fun x hx => pinstF_of_notMem _ fun hxΦ => hr ?_
    simp only [leafBad, mem_filter, mem_univ, true_and, ← jbadToW_redPTo κ' n Φ g]
    exact mem_image.mpr ⟨x, hxΦ, hx⟩
  refine isLocalMat_pmat (mem_supF.mpr fun r hr => ?_) (mem_supF.mpr fun r hr => ?_)
  · simp only [leafP, leafP0, h0 r hr, faultX_zero]
    rfl
  · simp only [leafP, leafP0, h0 r hr, faultZ_zero]
    rfl

/-- **A vanishing Gram norm kills the vector**: if `∑_{p ↦ o} |ξ_p|² = 0`, then `ξ` vanishes on
every configuration with the outcome `o`. -/
theorem eq_zero_of_gramQ_self {X R : Type} [Fintype X] [DecidableEq R] {f : X → R}
    {ξ : X → ℂ} {o : R} (h : gramQ f ξ ξ o = 0) {p : X} (hp : f p = o) : ξ p = 0 := by
  unfold gramQ at h
  exact star_mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun p _ =>
    star_mul_self_nonneg (ξ p)).mp h p (mem_filter.mpr ⟨mem_univ _, hp⟩))

/-- The ideal effect of a record annihilates a vector killed by every ideal Kraus operator of
that record. -/
theorem gE_mulVec_eq_zero (C : STower.Circuit Out) {r : C.L → Bool} {y : (C.Q → F2) → ℂ}
    (h : ∀ m, C.qrecord 0 m = r → C.krausOf 0 m *ᵥ y = 0) : gE C r *ᵥ y = 0 := by
  unfold gE
  rw [Matrix.sum_mulVec]
  refine sum_eq_zero fun m _ => ?_
  split_ifs with hm
  · rw [← mulVec_mulVec, h m hm, mulVec_zero]
  · exact zero_mulVec _

/-- **Covariance of the ideal level-`0` effect**: for a path of the slice `κ'` of the level `0`
from the raw frame `u`, with record flip `t`, conjugating `gR_κ` by `X^{u.1} Z^{u.2}` gives
`gR_{κ + t}`. -/
theorem gR_pmat (κ' : (compW A M F).C.L → Bool) {u : Fr (Rm × F.Lv)}
    {wf : Fr (compW A M F).C.Q} {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph ∅ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (a b : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool) :
    star (pmat u.1 u.2 *ᵥ a) ⬝ᵥ (gR A M F κ' κ *ᵥ (pmat u.1 u.2 *ᵥ b)) =
      star a ⬝ᵥ
        (gR A M F κ' (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) *ᵥ b) := by
  have h := gramW_pmat A M F κ' hpath 0 (Φ := ∅) (Φ' := ∅) (fun x hx => by
    simp only [jbadToW, union_self] at hx
    obtain ⟨⟩ := hx)
    (idealM_mem_frames _ _) (idealM_mem_frames _ _) a b κ
  rwa [gram_ideal_zero, gram_ideal_zero] at h

/-- **The leaf Pauli has twisted support**: the run with the Pauli instruments `g` on `Φ`
vanishes on the logical records that the ideal level-`0` circuit cannot produce from
`P ψ`, `P` the leaf Pauli. -/
theorem twistSupp_leafP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) (leafP A M F κ' n Φ g) := by
  obtain ⟨c, hc⟩ := exists_gram_leaf κ' n hΦ hΦ g g
  intro v κ hk p hp
  have hg : gR A M F κ' κ *ᵥ (pmat (leafP A M F κ' n Φ g).1 (leafP A M F κ' n Φ g).2 *ᵥ v) =
      0 := by
    unfold gR
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (congrArg _ (gE_mulVec_eq_zero _ hk)).trans (mulVec_zero _)
  have h0 := hc v v κ
  rw [hg, dotProduct_zero, mul_zero] at h0
  exact eq_zero_of_gramQ_self h0 hp

/-- **The leaf Paulis have twisted covariance**, off any set of raw qubits: the Gram form of
the runs from `X^{u.1} Z^{u.2} ψ` and `X^{u.1} Z^{u.2} φ` at `κ` is the Gram form at `κ + t`
times the commutation signs of `u` with the two leaf Paulis. -/
theorem twistCov_leafP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool)
    (T : Finset (Rm × F.Lv)) :
    TwistCov A M F κ' n T (pinstM ((lvn A M F n).slice κ') Φ g)
      (pinstM ((lvn A M F n).slice κ') Φ' g') (leafP A M F κ' n Φ g)
      (leafP A M F κ' n Φ' g') := by
  obtain ⟨c, hc⟩ := exists_gram_leaf κ' n hΦ hΦ' g g'
  intro u _ wf Fl hs ψ φ κ
  have hm : ∀ (v : Fr (Rm × F.Lv)) (x : (Rm × F.Lv → F2) → ℂ), pmat v.1 v.2 *ᵥ
      (pmat u.1 u.2 *ᵥ x) = sgnFr u v • (pmat u.1 u.2 *ᵥ (pmat v.1 v.2 *ᵥ x)) := fun v x => by
    rw [mulVec_mulVec, pmat_mul_pmat_comm, smul_mulVec, mulVec_mulVec]
  rw [hc, hc, hm, hm, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, gR_pmat κ' hs,
    sgnFr, star_sg, smul_eq_mul, smul_eq_mul]
  ring

/-- **A leaf Pauli with twisted support.** A Pauli-instrument run on a fault path whose
level-`0` bad set consists of leaves has twisted support with a Pauli frame on its bad leaves:
its decoded records from `ψ` are records of the ideal level-`0` circuit from `P ψ`. -/
theorem exists_twistSupp_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ P : Fr (Rm × F.Lv), IsLocalMat (leafBad A M F n Φ) (pmat P.1 P.2) ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) P :=
  ⟨leafP A M F κ' n Φ g, isLocalMat_leafP κ' n Φ g, twistSupp_leafP κ' n hΦ g⟩

/-- **Leaf Paulis of a pair of Pauli-instrument runs.** For Pauli instruments on two fault paths
whose level-`0` bad sets consist of leaves, there are Pauli frames `P` on the bad leaves of the
first and `P'` on those of the second such that both runs have twisted support with their
frame, and the pair has twisted covariance off the common bad leaves with these frames. -/
theorem exists_twist_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ P P' : Fr (Rm × F.Lv), IsLocalMat (leafBad A M F n Φ) (pmat P.1 P.2) ∧
      IsLocalMat (leafBad A M F n Φ') (pmat P'.1 P'.2) ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) P ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ' g') P' ∧
      TwistCov A M F κ' n (leafBad A M F n Φ ∩ leafBad A M F n Φ')
        (pinstM ((lvn A M F n).slice κ') Φ g) (pinstM ((lvn A M F n).slice κ') Φ' g') P P' :=
  ⟨leafP A M F κ' n Φ g, leafP A M F κ' n Φ' g', isLocalMat_leafP κ' n Φ g,
    isLocalMat_leafP κ' n Φ' g', twistSupp_leafP κ' n hΦ g, twistSupp_leafP κ' n hΦ' g',
    twistCov_leafP κ' n hΦ hΦ' g g' _⟩

end QHam

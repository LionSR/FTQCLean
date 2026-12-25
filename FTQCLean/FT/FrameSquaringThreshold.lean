/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FrameSquaringCircuit

/-!
# A threshold for Hamiltonian noise with an arbitrary bath under random Pauli frames

H. K. Ng and J. Preskill (arXiv:0810.4953, §II.3) ask to put the phase randomization of fault
paths "on a rigorous footing, and thereby to establish a much higher estimate of the accuracy
threshold for local noise". This file does so **in the twirled setting**, for the Clifford
circuits of `STower` and the Steane-code tower.

## The noise

After every location `x`, a unitary `N x` acts on the qubits of `x` and on a bath shared by all
locations (`FrameSquaringCircuit`). This is the location model of the tower and of Gottesman's
locally bounded noise. Each `N x` sits inside a fresh uniformly random Pauli frame.

## The error set across the circuit

* A **space-time site** is a pair `(x, q)` of a location and a qubit.
* `spaceTime`: the noise of every location acts on its own copy of the qubits, in circuit order,
  with the bath shared, as one operator `V`. Its fault paths `W Ω`, `Ω` a set of sites, are the
  hypothesis: they act on the sites of `Ω` only and are locally bounded with rate `ε`.
* `spaceTime_eq`, `coef_spaceTime`: the coefficient of `V` at a Pauli history `E` is the bath
  operator `K_E` whose `‖K_E ψ‖²` is the probability of `E` in the framed circuit. So the
  single-period bound `twirled_errorProb_le`, applied to `V`, bounds the probability of any
  pattern of space-time sites.
* A Pauli error after a location is a fault of that location (`TwirlS.pf_mul_skraus`); it is not
  propagated, because the fault model of the tower places Pauli faults after locations.

## Results

* `sum_weight_superset_le`: the history is non-identity at every location of `S` with
  probability at most `((9/2) ε²) ^ #S`. The factor `2` counts one of at most two qubits per
  location. The correlations through the bath are arbitrary.
* `frame_tower_statDist_le`, `frame_tower_threshold`: **with `(9/2) ε² < p_th = 1/327645`,
  every accuracy is reached on high enough levels of the tower.** The threshold for the amplitude
  rate is `ε < √(2 p_th / 9) ≈ 8.2 · 10⁻⁴`.

## Limits

* The frames are ideal, fresh at every location, and independent of the noise (necessary by
  Winick et al., arXiv:2212.07500). They are undone at once. Software frame tracking, where the
  frame is propagated and the outcomes flipped, is a remark only.
* Noise acts only after locations, on their qubits. Idle qubits are noisy at their wait
  locations.
* Clifford circuits only. Magic-state towers use other circuit classes, and the bridge
  `FrameSquaringCircuit` is not done for them.
-/

open Finset Matrix STower HTower CSSTower TwirlS
open scoped Matrix.Norms.L2Operator

namespace FrameSquaring

section SpaceTime

variable {Out : Type} (D : STower.Circuit Out) {B : Type} [Fintype B] [DecidableEq B]

/-- A label `e` of the qubits, placed on the copy `l` of the space-time sites `(l, q)`. -/
def emb (l : D.L) (e : (D.Q → F2) × (D.Q → F2)) : (D.L × D.Q → F2) × (D.L × D.Q → F2) :=
  (fun s => if s.1 = l then e.1 s.2 else 0, fun s => if s.1 = l then e.2 s.2 else 0)

/-- Pauli histories as Pauli labels of the space-time sites. -/
def histEquiv : (D.L → (D.Q → F2) × (D.Q → F2)) ≃ (D.L × D.Q → F2) × (D.L × D.Q → F2) where
  toFun E := (fun s => (E s.1).1 s.2, fun s => (E s.1).2 s.2)
  invFun X := fun l => (fun q => X.1 (l, q), fun q => X.2 (l, q))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The history `E` on the locations of `T`, identity elsewhere. -/
def histOn (T : Finset D.L) (E : D.L → (D.Q → F2) × (D.Q → F2)) :
    (D.L × D.Q → F2) × (D.L × D.Q → F2) :=
  histEquiv D fun l => if l ∈ T then E l else 0

/-- The noise of the location `l` acting on the copy `l` of the qubits and on the bath. -/
noncomputable def nCopy (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ) (l : D.L) :
    Matrix ((D.L × D.Q → F2) × B) ((D.L × D.Q → F2) × B) ℂ :=
  ∑ e : (D.Q → F2) × (D.Q → F2), pauli (emb D l e).1 (emb D l e).2 * lift (coef (N l) e.1 e.2)

/-- **The space-time noise operator** `V = N_T^{(T)} ⋯ N_1^{(1)}`: the noise of every location on
its own copy of the qubits, in the order of the circuit, with the bath shared. -/
noncomputable def spaceTime (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ) :
    Matrix ((D.L × D.Q → F2) × B) ((D.L × D.Q → F2) × B) ℂ :=
  (D.prog.map Prod.fst).foldl (fun M l => nCopy D N l * M) 1

theorem emb_add_histOn {T : Finset D.L} {l : D.L} (hl : l ∉ T)
    (E : D.L → (D.Q → F2) × (D.Q → F2)) :
    (emb D l (E l)).1 + (histOn D T E).1 = (histOn D (insert l T) E).1 ∧
      (emb D l (E l)).2 + (histOn D T E).2 = (histOn D (insert l T) E).2 := by
  constructor <;> funext s <;> by_cases hs : s.1 = l <;>
    simp [emb, histOn, histEquiv, hs, hl, mem_insert]

theorem ph_emb_histOn {T : Finset D.L} {l : D.L} (hl : l ∉ T)
    (e : (D.Q → F2) × (D.Q → F2)) (E : D.L → (D.Q → F2) × (D.Q → F2)) :
    ph (emb D l e).2 (histOn D T E).1 = 1 := by
  have h : (emb D l e).2 ⬝ᵥ (histOn D T E).1 = 0 := sum_eq_zero fun s _ => by
    by_cases hs : s.1 = l <;> simp [emb, histOn, histEquiv, hs, hl]
  simp [ph, h, PairPhases.sg]

theorem foldl_histOn (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (E : D.L → (D.Q → F2) × (D.Q → F2)) :
    ∀ (P : List D.L) (T : Finset D.L), P.Nodup → (∀ l ∈ P, l ∉ T) → ∀ K : Matrix B B ℂ,
      P.foldl (fun M l => pauli (emb D l (E l)).1 (emb D l (E l)).2 *
        lift (coef (N l) (E l).1 (E l).2) * M) (pauli (histOn D T E).1 (histOn D T E).2 * lift K) =
      pauli (histOn D (T ∪ P.toFinset) E).1 (histOn D (T ∪ P.toFinset) E).2 *
        lift (P.foldl (fun M l => coef (N l) (E l).1 (E l).2 * M) K) := by
  intro P
  induction P with
  | nil => intro T _ _ K; simp
  | cons l P ih =>
    intro T hP hT K
    have hl := hT l List.mem_cons_self
    simp only [List.foldl_cons]
    rw [pauli_mul_lift_mul, ph_emb_histOn D hl, one_smul, (emb_add_histOn D hl E).1,
      (emb_add_histOn D hl E).2, ih (insert l T) (List.nodup_cons.1 hP).2 (fun y hy hyT => by
        rcases mem_insert.1 hyT with h | h
        · exact (List.nodup_cons.1 hP).1 (h ▸ hy)
        · exact hT y (List.mem_cons_of_mem _ hy) h)]
    congr 3 <;> ext y <;> simp

/-- **The expansion of the space-time operator**: its coefficient at the history `E` is the bath
operator `K_E` of `FrameSquaringCircuit`. -/
theorem spaceTime_eq (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ) :
    spaceTime D N = ∑ E, pauli (histEquiv D E).1 (histEquiv D E).2 * lift (bathK D N E) := by
  let Φ : D.L → (D.Q → F2) × (D.Q → F2) → Matrix ((D.L × D.Q → F2) × B) ((D.L × D.Q → F2) × B) ℂ
      →+ Matrix ((D.L × D.Q → F2) × B) ((D.L × D.Q → F2) × B) ℂ :=
    fun l e => AddMonoidHom.mulLeft (pauli (emb D l e).1 (emb D l e).2 * lift (coef (N l) e.1 e.2))
  have h := foldl_sum_fun Φ (D.prog.map Prod.fst) D.nodup 1
  simp only [Φ, AddMonoidHom.coe_mulLeft, ← sum_mul] at h
  rw [spaceTime, show (fun M l => nCopy D N l * M) = fun M l => (∑ e, pauli (emb D l e).1
    (emb D l e).2 * lift (coef (N l) e.1 e.2)) * M from rfl, h,
    filter_true_of_mem fun E _ y hy => absurd (D.complete y) hy]
  refine sum_congr rfl fun E _ => ?_
  have h0 : (1 : Matrix ((D.L × D.Q → F2) × B) ((D.L × D.Q → F2) × B) ℂ) =
      pauli (histOn D ∅ E).1 (histOn D ∅ E).2 * lift 1 := by
    rw [← pauli_zero_mul_lift_one]; rfl
  rw [h0, foldl_histOn D N E _ ∅ D.nodup (fun _ _ => notMem_empty _), bathK, List.foldl_map]
  have hT : histOn D (∅ ∪ (D.prog.map Prod.fst).toFinset) E = histEquiv D E := by
    unfold histOn; congr 1; funext l; simp [D.complete l]
  rw [hT]

theorem coef_spaceTime (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (E : D.L → (D.Q → F2) × (D.Q → F2)) :
    coef (spaceTime D N) (histEquiv D E).1 (histEquiv D E).2 = bathK D N E := by
  rw [spaceTime_eq, coef_sum]
  simp only [coef_pauli_mul_lift]
  rw [sum_eq_single E (fun E' _ h => ite_eq_right_iff.2 fun h' => absurd ((histEquiv D).injective
    (Prod.ext h'.1 h'.2)) h) (by simp)]
  simp

theorem mem_opOf (l : D.L) : (l, opOf D l) ∈ D.prog := by
  have h := Classical.choose_spec (List.mem_map.1 (D.complete l))
  have e : (l, opOf D l) = Classical.choose (List.mem_map.1 (D.complete l)) := Prod.ext h.2.symm rfl
  rw [e]
  exact h.1

theorem supp_of_weight_ne {N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ}
    (hloc : ∀ x ∈ D.prog, ∀ e, ¬ Supp x.2 e → coef (N x.1) e.1 e.2 = 0) {ψ : B → ℂ}
    {E : D.L → (D.Q → F2) × (D.Q → F2)} (hw : weight D N ψ E ≠ 0) (l : D.L) :
    Supp (opOf D l) (E l) := by
  by_contra hs
  apply hw
  have h0 : bathK D N E = 0 := by
    unfold bathK
    exact foldl_mul_eq_zero (c := fun y : D.L × Op D.Q => coef (N y.1) (E y.1).1 (E y.1).2)
      (mem_opOf D l) (hloc _ (mem_opOf D l) _ hs) 1
  simp [weight, h0]

theorem exists_site {op : Op D.Q} {e : (D.Q → F2) × (D.Q → F2)} (hs : Supp op e) (he : e ≠ 0) :
    ∃ q ∈ op.supp.toFinset, ¬ (e.1 q = 0 ∧ e.2 q = 0) := by
  by_contra h0
  have h : ∀ q ∈ op.supp, e.1 q = 0 ∧ e.2 q = 0 := fun q hq => by
    by_contra hc
    exact h0 ⟨q, List.mem_toFinset.2 hq, hc⟩
  apply he
  ext q
  · by_cases hq : q ∈ op.supp
    · exact (h q hq).1
    · exact (hs q hq).1
  · by_cases hq : q ∈ op.supp
    · exact (h q hq).2
    · exact (hs q hq).2

omit [Fintype B] [DecidableEq B] in
theorem card_supp_le (op : Op D.Q) : #op.supp.toFinset ≤ 2 := by
  refine (List.toFinset_card_le _).trans ?_
  cases op <;> simp [Op.supp]

/-- **The framed noise is local stochastic with rate `(9/2) ε²` per location.** Let the
space-time operator `V = ∑_Ω W Ω` have fault paths `W Ω` that act on the space-time sites of `Ω`
only (they commute with the Paulis of the other sites) and are locally bounded with rate `ε`.
Then the Pauli history is non-identity at every location of `S` with probability at most
`((9/2) ε²) ^ #S`: a union bound over the at most `2 ^ #S` choices of one qubit per location,
and `twirled_errorProb_le` for each. -/
theorem sum_weight_superset_le (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (hloc : ∀ x ∈ D.prog, ∀ e, ¬ Supp x.2 e → coef (N x.1) e.1 e.2 = 0)
    (W : Finset (D.L × D.Q) → Matrix ((D.L × D.Q → F2) × B) ((D.L × D.Q → F2) × B) ℂ)
    (hWV : ∑ Ω, W Ω = spaceTime D N)
    (hW : ∀ Ω a, a ∉ Ω → (sysPaulis (B := B)).CommAt a (W Ω)) {ε : ℝ}
    (hlb : IsLocallyBounded W fun _ => ε) {ψ : B → ℂ} (hψ : ∑ b, ‖ψ b‖ ^ 2 = 1)
    (S : Finset D.L) :
    ∑ E with S ⊆ histPath D E, weight D N ψ E ≤ ((9 / 2) * ε ^ 2) ^ #S := by
  classical
  set sites : D.L → Finset D.Q := fun l => (opOf D l).supp.toFinset
  set Cs := S.pi sites
  have hw0 : ∀ E, 0 ≤ weight D N ψ E := fun E => sum_nonneg fun _ _ => by positivity
  let cond : (∀ a ∈ S, D.Q) → (D.L → (D.Q → F2) × (D.Q → F2)) → Prop :=
    fun c E => ∀ l (h : l ∈ S), ¬ ((E l).1 (c l h) = 0 ∧ (E l).2 (c l h) = 0)
  let S' : (∀ a ∈ S, D.Q) → Finset (D.L × D.Q) := fun c =>
    S.attach.image fun l => (l.val, c l.val l.prop)
  have hcard : ∀ c, #(S' c) = #S := fun c => by
    rw [card_image_of_injective _ fun a b h => Subtype.ext (Prod.ext_iff.1 h).1, card_attach]
  have step1 : ∑ E with S ⊆ histPath D E, weight D N ψ E ≤
      ∑ E, ∑ c ∈ Cs, if cond c E then weight D N ψ E else 0 := by
    rw [sum_filter]
    refine sum_le_sum fun E _ => ?_
    split_ifs with hS
    · by_cases hwE : weight D N ψ E = 0
      · rw [hwE]
        exact sum_nonneg fun _ _ => by split_ifs <;> simp
      have hex : ∀ l ∈ S, ∃ q ∈ sites l, ¬ ((E l).1 q = 0 ∧ (E l).2 q = 0) := fun l hl =>
        exists_site D (supp_of_weight_ne D hloc hwE l) (by
          have := hS hl
          simpa [histPath] using this)
      choose c hc using hex
      have hcC : c ∈ Cs := mem_pi.2 fun l hl => (hc l hl).1
      refine le_trans ?_ (single_le_sum (f := fun c => if cond c E then weight D N ψ E else 0)
        (fun _ _ => by split_ifs <;> simp [hw0]) hcC)
      have hcE : cond c E := fun l hl => (hc l hl).2
      simp [hcE]
    · exact sum_nonneg fun _ _ => by split_ifs <;> simp [hw0]
  have step2 : ∀ c, ∑ E, (if cond c E then weight D N ψ E else 0) ≤
      ((3 / 2) * ε) ^ (2 * #S) := fun c => by
    have h := twirled_errorProb_le (spaceTime D N) W hWV hW hlb hψ (S' c)
    rw [hcard, ← Fintype.sum_prod_type'] at h
    refine le_of_eq_of_le ?_ h
    rw [← (histEquiv D).sum_comp]
    refine sum_congr rfl fun E _ => ?_
    have hc : cond c E ↔ ∀ a ∈ S' c, ¬ ((histEquiv D E).1 a = 0 ∧ (histEquiv D E).2 a = 0) := by
      simp only [cond, S', mem_image, mem_attach, true_and, forall_exists_index, Subtype.forall]
      constructor
      · rintro h a l hl rfl
        exact h l hl
      · intro h l hl
        exact h _ l hl rfl
    rw [weight, ← coef_spaceTime]
    exact if_congr hc rfl rfl
  calc _ ≤ _ := step1
    _ = ∑ c ∈ Cs, ∑ E, (if cond c E then weight D N ψ E else 0) := sum_comm
    _ ≤ ∑ c ∈ Cs, ((3 / 2) * ε) ^ (2 * #S) := sum_le_sum fun c _ => step2 c
    _ = #Cs * ((3 / 2) * ε) ^ (2 * #S) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ #S * ((3 / 2) * ε) ^ (2 * #S) := by
        refine mul_le_mul_of_nonneg_right ?_ (by rw [pow_mul]; positivity)
        rw [card_pi]
        exact_mod_cast prod_le_pow_card _ _ _ fun l _ => card_supp_le D (opOf D l)
    _ = _ := by rw [pow_mul, ← mul_pow]; ring

end SpaceTime

section Corollary

open WaitReset

variable {Out : Type} [Fintype Out] [DecidableEq Out] {B : Type} [Fintype B] [DecidableEq B]

/-- **Hamiltonian noise with an arbitrary bath under random Pauli frames, on the Clifford tower.**
Let `C` be a Clifford circuit of `STower` (with `PrepFirstH`) and `l` a level of its tower.
After every location `x` of the level `l`, a unitary `N x` acts on the qubits of `x` and on a
shared bath started in `ψ`, inside a fresh uniformly random Pauli frame. Let the fault paths of
the space-time operator `spaceTime` be locally bounded with rate `ε`, with
`(9/2) ε² ≤ p_th = 1 / 327645`. Then the outcome distribution of the physical circuit is within
`T p_th ((9/2) ε² / p_th) ^ (2 ^ l)` of the ideal one. -/
theorem frame_tower_statDist_le (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (l : ℕ) (N : (towerS C l).L →
      Matrix (((towerS C l).Q → F2) × B) (((towerS C l).Q → F2) × B) ℂ)
    (hU : ∀ x, N x ∈ unitary _)
    (hloc : ∀ x ∈ (towerS C l).prog, ∀ e, ¬ Supp x.2 e → coef (N x.1) e.1 e.2 = 0)
    (W : Finset ((towerS C l).L × (towerS C l).Q) →
      Matrix (((towerS C l).L × (towerS C l).Q → F2) × B)
        (((towerS C l).L × (towerS C l).Q → F2) × B) ℂ)
    (hWV : ∑ Ω, W Ω = spaceTime (towerS C l) N)
    (hW : ∀ Ω a, a ∉ Ω → (sysPaulis (B := B)).CommAt a (W Ω)) {ε : ℝ}
    (hlb : IsLocallyBounded W fun _ => ε) {ψ : B → ℂ} (hψ : ∑ b, ‖ψ b‖ ^ 2 = 1)
    (hε : (9 / 2) * ε ^ 2 ≤ towerThreshold) :
    statDist (physLaw (towerS C l) N ψ) (snoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * ((9 / 2) * ε ^ 2 / towerThreshold) ^ (2 ^ l)) := by
  rw [physLaw_eq_out (towerS C l) N hU hloc hψ ((9 / 2) * ε ^ 2)
    (sum_weight_superset_le (towerS C l) N hloc W hWV hW hlb hψ)]
  exact towerS_born_statDist_le C hC (by positivity) hε l _ fun _ => le_rfl

/-- **The threshold for Hamiltonian noise under random Pauli frames.** If
`ε < √(2 p_th / 9) ≈ 8.2 · 10⁻⁴`, every accuracy `δ > 0` is reached by all high enough levels of
the tower, for every bath and every noise satisfying the hypotheses of
`frame_tower_statDist_le`.

Without frames the library's coherent threshold on the same tower
(`QCoh.wrongProbQ_le_of_cover`, `thresholdRate_cohS`) needs the amplitude rate below about
`1 / 10484640 ≈ 9.5 · 10⁻⁸`, of the order of the stochastic threshold `p_th ≈ 3.1 · 10⁻⁶`. The
frames raise the threshold for the amplitude to about `√p_th`, here by a factor of about `8600`.
-/
theorem frame_tower_threshold (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {ε : ℝ} (hε : (9 / 2) * ε ^ 2 < towerThreshold) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (N : (towerS C l).L →
      Matrix (((towerS C l).Q → F2) × B) (((towerS C l).Q → F2) × B) ℂ),
      (∀ x, N x ∈ unitary _) →
      (∀ x ∈ (towerS C l).prog, ∀ e, ¬ Supp x.2 e → coef (N x.1) e.1 e.2 = 0) →
      ∀ (W : Finset ((towerS C l).L × (towerS C l).Q) →
        Matrix (((towerS C l).L × (towerS C l).Q → F2) × B)
          (((towerS C l).L × (towerS C l).Q → F2) × B) ℂ),
      ∑ Ω, W Ω = spaceTime (towerS C l) N →
      (∀ Ω a, a ∉ Ω → (sysPaulis (B := B)).CommAt a (W Ω)) →
      IsLocallyBounded W (fun _ => ε) → ∀ ψ : B → ℂ, ∑ b, ‖ψ b‖ ^ 2 = 1 →
      statDist (physLaw (towerS C l) N ψ) (snoisy C).ideal ≤ δ := by
  obtain ⟨l₀, hl₀⟩ := exists_level_le 1 one_ne_zero (Nat.cast_nonneg (Fintype.card C.L))
    (thresholdRate_pos (by exact_mod_cast Nat.choose_pos (by norm_num : 2 ≤ 810)))
    (by positivity : 0 ≤ (9 / 2) * ε ^ 2) hε hδ
  refine ⟨l₀, fun l hl N hU hloc W hWV hW hlb ψ hψ => ?_⟩
  exact (frame_tower_statDist_le C hC l N hU hloc W hWV hW hlb hψ hε.le).trans
    (by simpa only [Nat.reduceAdd] using hl₀ l hl)

end Corollary

end FrameSquaring

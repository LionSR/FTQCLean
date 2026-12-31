/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CliffordDephasing

/-!
# Twirled noise channels on the Clifford towers: an amplitude damping threshold

The Born-rule semantics of the Clifford circuits of `FTQCLean.FT.Tower.PhaseCircuit` has Pauli
faults only. This file adds **general noise channels**: after every location `x` the noise channel
with the Kraus operators `N x a` (`a` in a finite index type) acts on the state, and the branch of
the noise operators `a` and of the outcomes `m` has the Born probability `‖K_{a,m} |0…0⟩‖²`
(`TwirlS.nkprod`, `STower.Circuit.nRecDist`, `STower.Circuit.nBornLaw`): the noise indices are
unrecorded outcomes, which is the Kraus representation of the whole noisy circuit.

**Pauli channels are mixtures of Pauli faults** (`STower.Circuit.nRecDist_eq`,
`STower.Circuit.nBornLaw_eq`): if the noise after every location `x` is the Pauli channel
`Y ↦ ∑_g w g P_g Y P_g†` on the qubits of `x` (the faults `g` not flipping a record), the record
distribution is the mixture `∑_G ∏_l w (G l) · recDist (F + G)` of the record distributions with
Pauli faults. The proof is the Schrödinger picture: summed over the noise operators of a location,
the conjugation by `N x a K` is the channel of the location, and the location is pulled out of the
sum over all branches one at a time (`TwirlS.nk_sum`).

**The Pauli twirl** (Gottesman, Section 13.5.2, p. 241, and Section 15.8.4, p. 318): for any
single-qubit channel with the Kraus operators `A_j = ∑_σ c j σ σ` (`TwirlS.kop`), conjugating by a
uniformly random Pauli gives the Pauli channel with the law `λ σ = ∑_j |c j σ|²`
(`TwirlS.twirl_channel`; the proof is the orthogonality of the Pauli characters,
`TwirlS.sum_csg`). Twirled noise on each qubit of a location (`TwirlS.tnoise`) is a Pauli fault
of the location with the product law `TwirlS.flaw` (`TwirlS.tnoise_skraus`), which is a
nontrivial fault with probability at most `2 (1 - λ I)` (`TwirlS.sum_flaw_ne_zero_le`).

**Amplitude damping** (Gottesman, Definition 1.5, p. 15): `A₀ = |0⟩⟨0| + √(1-γ) |1⟩⟨1|`,
`A₁ = √γ |0⟩⟨1|` (`TwirlS.adKraus`, entrywise), with the Pauli expansion `TwirlS.kop_adCoef`;
its twirl is `I, Z, X, XZ` with the probabilities `((1 ± √(1-γ))/2)², γ/4, γ/4`
(`TwirlS.tlaw_adCoef`), so `λ I ≥ 1 - γ` and twirled amplitude damping adds at most `2 γ` to the
rates.

## Main statements

* `STower.Circuit.nRecDist_eq`, `STower.Circuit.nBornLaw_eq`: Pauli noise channels are mixtures
  of Pauli faults.
* `TwirlS.twirl_channel`: the Pauli twirl of a single-qubit channel.
* `TwirlS.kop_adCoef`, `TwirlS.tlaw_adCoef`, `TwirlS.sum_tlaw_adCoef`, `TwirlS.tlaw_adCoef_id`:
  twirled amplitude damping.
* `STower.towerS_twirl_born_statDist_le`, `STower.towerS_twirl_born_threshold`: the threshold
  for the Clifford tower under any twirled single-qubit noise (identity with probability at least
  `1 - κ`) plus adversarial local stochastic Pauli noise of rate `p`: `p + 2 κ ≤ p_th`.
* `STower.towerS_ad_born_statDist_le`, `STower.towerS_ad_born_threshold`: **the twirled amplitude
  damping threshold** `p + 2 γ ≤ p_th = 1 / 327645` for the Clifford tower.
* `STower.phaseMinus_towerS_ad`: a concrete instance (non-vacuity).
* `ATower.adaptive_twirl_statDist_le`, `ATower.adaptive_ad_statDist_le`: the same for Clifford
  circuits with classical feed-forward (the tower `ATower.level`).

## Restrictions

* The noise is **Pauli-twirled**: the twirl is assumed perfect (Gottesman remarks on p. 318 that
  faults in the twirling may be non-stochastic). The threshold for untwirled (coherent,
  non-unital) amplitude damping on quantum circuits is not formalized: the faults of untwirled
  amplitude damping are not a stochastic Pauli noise, and the reduction of `nRecDist` to Pauli
  faults uses that the noise is a Pauli channel.
* The noise acts on the qubits of every location (after it); idle qubits are noisy only at the
  wait locations of the circuit.
* The circuits have fresh preparations. Section 15.4.3 (p. 294) uses amplitude damping as a
  **cooling** process to replace the preparations of a computation with unitary control only;
  that use is formalized for bit circuits (`WaitReset.ad_threshold`) and not for quantum
  circuits here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 1.3 (Definition 1.5, amplitude damping), 13.5 (twirling), 15.4.3
(other error models: amplitude damping), and the Born-rule Clifford towers of
`FTQCLean.FT.Tower.PhaseThreshold` and `FTQCLean.FT.Tower.AdaptiveThreshold`.
-/

open Matrix Finset

namespace TwirlS

open CSSTower HTower STower

/-! ### Sums over functions on the locations, split at one location -/

section Split

variable {L ι M : Type} [Fintype L] [DecidableEq L] [Fintype ι]

/-- **A sum over the functions `a`, at the diagonal `b = a x`**, of a function invariant in the
coordinate `x`: `|ι| ∑_a f a (a x) = ∑_b ∑_a f a b`. -/
theorem card_smul_sum_diag [AddCommMonoid M] (x : L) (f : (L → ι) → ι → M)
    (hf : ∀ a b c, f (Function.update a x c) b = f a b) :
    Fintype.card ι • ∑ a, f a (a x) = ∑ b, ∑ a, f a b := by
  classical
  have hfib : ∀ b c : ι, ∑ a ∈ univ.filter (fun a : L → ι => a x = c), f a b =
      ∑ a ∈ univ.filter (fun a : L → ι => a x = b), f a b := by
    intro b c
    refine Finset.sum_nbij' (fun a => Function.update a x b) (fun a => Function.update a x c)
      ?_ ?_ ?_ ?_ ?_
    · intro a _
      simp
    · intro a _
      simp
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      rw [Function.update_idem, ← ha, Function.update_eq_self]
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      rw [Function.update_idem, ← ha, Function.update_eq_self]
    · intro a _
      exact (hf a b b).symm
  have hb : ∀ b, ∑ a, f a b = Fintype.card ι • ∑ a ∈ univ.filter (fun a : L → ι => a x = b),
      f a b := by
    intro b
    rw [← Finset.sum_fiberwise univ (fun a : L → ι => a x) (fun a => f a b)]
    simp_rw [hfib b]
    rw [Finset.sum_const, Finset.card_univ]
  simp_rw [hb]
  rw [← Finset.smul_sum]
  congr 1
  rw [← Finset.sum_fiberwise univ (fun a : L → ι => a x) (fun a => f a (a x))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
  simp only [mem_filter, mem_univ, true_and] at ha
  rw [ha]

variable {Γ : Type} [Fintype Γ] {n : Type} [Fintype n]

/-- **A product measure, split at one location**: for a function `Z` of the faults invariant in
the coordinate `x`, and a conjugation `Y ↦ K g * Y * (K g)ᴴ` chosen by the fault at `x`,
`∑_G ∏_l w (G l) · (K (G x) Z(G) K (G x)ᴴ) = ∑_g w_x g · K g (∑_G ∏_l w (G l) Z(G)) (K g)ᴴ`,
if the law at `x` is normalized. -/
theorem sum_prod_weight_split (x : L) (w : L → Γ → ℂ) (hw1 : ∑ g, w x g = 1)
    (K : Γ → Matrix n n ℂ) (Z : (L → Γ) → Matrix n n ℂ)
    (hZ : ∀ G c, Z (Function.update G x c) = Z G) :
    ∑ G : L → Γ, (∏ l, w l (G l)) • (K (G x) * Z G * (K (G x))ᴴ) =
      ∑ g, w x g • (K g * (∑ G : L → Γ, (∏ l, w l (G l)) • Z G) * (K g)ᴴ) := by
  set R : (L → Γ) → ℂ := fun G => ∏ l ∈ univ.erase x, w l (G l) with hR
  have hprod : ∀ G : L → Γ, ∏ l, w l (G l) = w x (G x) * R G := fun G =>
    (Finset.mul_prod_erase univ (fun l => w l (G l)) (mem_univ x)).symm
  have hRu : ∀ G c, R (Function.update G x c) = R G := by
    intro G c
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hne : Nonempty Γ := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  have hc : (Fintype.card Γ : ℂ) ≠ 0 := by
    have : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr hne
    exact_mod_cast this.ne'
  have hKs : ∀ (g : Γ) (c : ℂ) (Y : Matrix n n ℂ),
      K g * (c • Y) * (K g)ᴴ = c • (K g * Y * (K g)ᴴ) := fun g c Y => by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  -- the left side
  have hL : Fintype.card Γ • ∑ G : L → Γ, (∏ l, w l (G l)) • (K (G x) * Z G * (K (G x))ᴴ) =
      ∑ g, w x g • (K g * (∑ G : L → Γ, R G • Z G) * (K g)ᴴ) := by
    have e := card_smul_sum_diag x (fun G b => (w x b * R G) • (K b * Z G * (K b)ᴴ))
      (fun G b c => by simp only [hRu, hZ])
    simp_rw [hprod]
    rw [e]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [hKs, smul_smul]
  -- the inner sum
  have hI : Fintype.card Γ • ∑ G : L → Γ, (∏ l, w l (G l)) • Z G = ∑ G : L → Γ, R G • Z G := by
    have e := card_smul_sum_diag x (fun G b => (w x b * R G) • Z G)
      (fun G b c => by simp only [hRu, hZ])
    simp_rw [hprod]
    rw [e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun G _ => ?_
    simp_rw [mul_comm (w x _) (R G), ← smul_smul]
    rw [← Finset.smul_sum, ← Finset.sum_smul, hw1, one_smul]
  have h1 : (Fintype.card Γ : ℂ) • ∑ G : L → Γ, (∏ l, w l (G l)) • (K (G x) * Z G * (K (G x))ᴴ) =
      (Fintype.card Γ : ℂ) • ∑ g, w x g • (K g * (∑ G : L → Γ, (∏ l, w l (G l)) • Z G) *
        (K g)ᴴ) := by
    rw [Nat.cast_smul_eq_nsmul, hL, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← hI, ← Nat.cast_smul_eq_nsmul ℂ, hKs, smul_comm]
  exact smul_right_injective _ hc h1

end Split

/-! ### A Pauli operator after a location is a Pauli fault of the location -/

section PauliFault

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The base operator of a location (its Kraus operator without the fault). -/
noncomputable def sbase (β h p d : Bool) : Op Q → Bool → Matrix (Q → F2) (Q → F2) ℂ
  | .wait q, m => if p then (if m then 0 else sgate d q) else baseH β h (.wait q) m
  | op, m => baseH β h op m

theorem skraus_eq (β h p d : Bool) (op : Op Q) (f : Fault) (m : Bool) :
    skraus β h p d op f m = pmat (toF (faultX op f)) (toF (faultZ op f)) * sbase β h p d op m := by
  cases op with
  | wait q => by_cases hp : p <;> simp [skraus, sbase, hp, hkraus]
  | _ => rfl

/-- **The product of two Pauli operators**: `X^a Z^b X^a' Z^b' = (-1)^(b · a') X^(a + a')
Z^(b + b')`. -/
theorem pmat_mul_pmat (a b a' b' : Q → F2) :
    pmat a b * pmat a' b' = F2.sign ℂ (b ⬝ᵥ a') • pmat (a + a') (b + b') := by
  ext u v
  rw [pmat_mul_apply, pmat_apply, Matrix.smul_apply, pmat_apply, smul_eq_mul]
  by_cases h : u + a = v + a'
  · have h' : u = v + (a + a') := by
      have e := congrArg (· + a) h
      simp only [add_assoc, F2.vec_add_self, add_zero] at e
      rw [e, add_comm a a']
    rw [ite_eq_left h, ite_eq_left h', ← F2.sign_add, ← F2.sign_add, h]
    congr 1
    simp only [dotProduct_add, add_dotProduct]
    ring
  · have h' : ¬ u = v + (a + a') := fun he => h (by
      rw [he, add_comm a a', ← add_assoc, add_assoc (v + a') a a, F2.vec_add_self, add_zero])
    rw [ite_eq_right h, ite_eq_right h']
    simp

/-- The Pauli operator of the fault `g` on the qubits of `op`. -/
noncomputable def pf (op : Op Q) (g : Fault) : Matrix (Q → F2) (Q → F2) ℂ :=
  pmat (toF (faultX op g)) (toF (faultZ op g))

theorem sg_conj_sandwich {n : Type} [Fintype n] (c : F2) (M Y : Matrix n n ℂ) :
    (F2.sign ℂ c • M) * Y * (F2.sign ℂ c • M)ᴴ = M * Y * Mᴴ := by
  rw [conjTranspose_smul, star_sg, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    F2.sign_mul_self, one_smul]

theorem pf_mul_skraus (β h p d : Bool) (op : Op Q) (f g : Fault) (m : Bool) :
    pf op g * skraus β h p d op f m =
      F2.sign ℂ (toF (faultZ op g) ⬝ᵥ toF (faultX op f)) • skraus β h p d op (f + g) m := by
  rw [skraus_eq, skraus_eq, pf, ← Matrix.mul_assoc, pmat_mul_pmat, Matrix.smul_mul,
    faultX_add, faultZ_add, toF_add, toF_add, add_comm (toF (faultX op g)),
    add_comm (toF (faultZ op g))]

/-- **A Pauli operator after a location, in a conjugation, is a Pauli fault of the location.** -/
theorem conj_pf_mul_skraus (β h p d : Bool) (op : Op Q) (f g : Fault) (m : Bool)
    (Y : Matrix (Q → F2) (Q → F2) ℂ) :
    (pf op g * skraus β h p d op f m) * Y * (pf op g * skraus β h p d op f m)ᴴ =
      skraus β h p d op (f + g) m * Y * (skraus β h p d op (f + g) m)ᴴ := by
  rw [pf_mul_skraus, sg_conj_sandwich]

end PauliFault

/-! ### The noisy Kraus operators of a program -/

section Noisy

variable {Q L ι : Type} [Fintype Q] [DecidableEq Q]

/-- **The Kraus operator of a noisy branch**: after the location `x` (with the outcome `m x.1`)
the noise operator `N x (a x.1)`. -/
noncomputable def nkprod (β had ph dg : L → Bool) (F : L → Fault)
    (N : L × Op Q → ι → Matrix (Q → F2) (Q → F2) ℂ) (P : List (L × Op Q)) (a : L → ι)
    (m : L → Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  P.foldl (fun M x => N x (a x.1) *
    skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (m x.1) * M) 1

theorem nkprod_snoc (β had ph dg : L → Bool) (F : L → Fault)
    (N : L × Op Q → ι → Matrix (Q → F2) (Q → F2) ℂ) (P : List (L × Op Q)) (x : L × Op Q)
    (a : L → ι) (m : L → Bool) :
    nkprod β had ph dg F N (P ++ [x]) a m = N x (a x.1) *
      skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (m x.1) *
        nkprod β had ph dg F N P a m := by
  simp [nkprod, List.foldl_append]

variable [DecidableEq L]

theorem nkprod_update (β had ph dg : L → Bool) (F : L → Fault)
    (N : L × Op Q → ι → Matrix (Q → F2) (Q → F2) ℂ) {P : List (L × Op Q)} {l : L}
    (hl : l ∉ P.map Prod.fst) (a : L → ι) (b : ι) (m : L → Bool) :
    nkprod β had ph dg F N P (Function.update a l b) m = nkprod β had ph dg F N P a m :=
  foldl_congr_mem (fun x hx _ => by rw [Function.update_of_ne (ne_of_not_mem_fst hl hx)]) 1

theorem skprod_update_fault (β had ph dg : L → Bool) (F G : L → Fault) {P : List (L × Op Q)}
    {l : L} (hl : l ∉ P.map Prod.fst) (c : Fault) (m : L → Bool) :
    skprod β had ph dg (F + Function.update G l c) P m = skprod β had ph dg (F + G) P m :=
  foldl_congr_mem (fun x hx _ => by
    rw [Pi.add_apply, Pi.add_apply, Function.update_of_ne (ne_of_not_mem_fst hl hx)]) 1

variable [Fintype L] [Fintype ι]

/-- **The noisy Kraus sum along a program is the mixture of the Pauli ones.** If after every
location `x` of the program the noise, summed over its operators, conjugates as the Pauli channel
`Y ↦ ∑_g w g P_g Y P_g†` (in the form: conjugation by `N x b K` summed over `b` is the mixture of
the conjugations by the Kraus operators of the location with the faults `F x.1 + g`), then the
sum over all noise branches of `K_a ρ K_a†` is the mixture over the fault patterns `G` of
`K_{F + G} ρ K_{F + G}†`, with the product weights `∏_l w l (G l)`. -/
theorem nk_sum (β had ph dg : L → Bool) (F : L → Fault)
    (N : L × Op Q → ι → Matrix (Q → F2) (Q → F2) ℂ) (w : L → Fault → ℂ)
    (hw1 : ∀ l, ∑ g, w l g = 1) (m : L → Bool) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ P : List (L × Op Q), (P.map Prod.fst).Nodup →
      (∀ x ∈ P, ∀ Y : Matrix (Q → F2) (Q → F2) ℂ,
        ∑ b, (N x b * skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (m x.1)) * Y *
          (N x b * skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (m x.1))ᴴ =
        ∑ g, w x.1 g • (skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1 + g) (m x.1) * Y *
          (skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1 + g) (m x.1))ᴴ)) →
      (Fintype.card ι : ℂ) ^ P.length • ∑ a : L → ι, nkprod β had ph dg F N P a m * ρ *
          (nkprod β had ph dg F N P a m)ᴴ =
        (Fintype.card ι : ℂ) ^ Fintype.card L • ∑ G : L → Fault, (∏ l, w l (G l)) •
          (skprod β had ph dg (F + G) P m * ρ * (skprod β had ph dg (F + G) P m)ᴴ) := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ _
    have hG : ∑ G : L → Fault, ∏ l, w l (G l) = 1 := by
      rw [← Fintype.prod_sum (fun l g => w l g)]
      simp [hw1]
    simp only [nkprod, skprod, List.foldl_nil, conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, List.length_nil, pow_zero, one_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun]
    rw [← Finset.sum_smul, hG, one_smul, ← Nat.cast_smul_eq_nsmul ℂ]
    push_cast
    rfl
  | append_singleton P x ih =>
    intro hP hN
    rw [List.map_append, List.nodup_append] at hP
    have hx : x.1 ∉ P.map Prod.fst := fun h => hP.2.2 x.1 h x.1 List.mem_cons_self rfl
    have ih := ih hP.1 fun y hy => hN y (List.mem_append_left _ hy)
    have hNx := hN x (List.mem_append_right _ List.mem_cons_self)
    set K : ι → Matrix (Q → F2) (Q → F2) ℂ := fun b =>
      N x b * skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (x.1 |> m) with hK
    -- the left side: pull the location `x` out of the sum over the noise branches
    have hL : (Fintype.card ι : ℂ) ^ (P ++ [x]).length • ∑ a : L → ι,
        nkprod β had ph dg F N (P ++ [x]) a m * ρ * (nkprod β had ph dg F N (P ++ [x]) a m)ᴴ =
        ∑ b, K b * ((Fintype.card ι : ℂ) ^ P.length • ∑ a : L → ι,
          nkprod β had ph dg F N P a m * ρ * (nkprod β had ph dg F N P a m)ᴴ) * (K b)ᴴ := by
      have e := card_smul_sum_diag x.1 (fun a b => K b * (nkprod β had ph dg F N P a m * ρ *
        (nkprod β had ph dg F N P a m)ᴴ) * (K b)ᴴ) (fun a b c => by
          simp only [nkprod_update β had ph dg F N hx])
      have e2 : ∀ a : L → ι, nkprod β had ph dg F N (P ++ [x]) a m * ρ *
          (nkprod β had ph dg F N (P ++ [x]) a m)ᴴ = K (a x.1) * (nkprod β had ph dg F N P a m *
            ρ * (nkprod β had ph dg F N P a m)ᴴ) * (K (a x.1))ᴴ := by
        intro a
        rw [nkprod_snoc, hK, conjTranspose_mul, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      simp_rw [e2]
      rw [List.length_append, List.length_singleton, pow_succ, mul_smul,
        Nat.cast_smul_eq_nsmul ℂ (Fintype.card ι), e, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    rw [hL, ih]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [← Finset.smul_sum, hNx]
    congr 1
    -- the right side: the location `x` with the fault `G x.1`
    have e3 : ∀ G : L → Fault, skprod β had ph dg (F + G) (P ++ [x]) m * ρ *
        (skprod β had ph dg (F + G) (P ++ [x]) m)ᴴ =
        skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1 + G x.1) (m x.1) *
          (skprod β had ph dg (F + G) P m * ρ * (skprod β had ph dg (F + G) P m)ᴴ) *
          (skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1 + G x.1) (m x.1))ᴴ := by
      intro G
      rw [skprod_snoc, conjTranspose_mul]
      simp only [Pi.add_apply, Matrix.mul_assoc]
    simp_rw [e3]
    exact (sum_prod_weight_split x.1 w (hw1 x.1)
      (fun g => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1 + g) (m x.1))
      (fun G => skprod β had ph dg (F + G) P m * ρ * (skprod β had ph dg (F + G) P m)ᴴ)
      fun G c => by simp only [skprod_update_fault β had ph dg F G hx]).symm

theorem sum_normSq_eq_trace (M : Matrix (Q → F2) (Q → F2) ℂ) :
    ((∑ u, Complex.normSq (M u 0) : ℝ) : ℂ) = (M * Matrix.single 0 0 1 * Mᴴ).trace := by
  rw [Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [Complex.mul_conj]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    · simp
    · intro c _
      simp [Ne.symm hb]
  · simp

omit [Fintype Q] [DecidableEq Q] [Fintype L] in
theorem qrec_congr_flip {β : L → Bool} {F F' : L → Fault} (P : List (L × Op Q))
    (h : ∀ l, flipOf (β l) (F' l) = flipOf (β l) (F l)) (m : L → Bool) :
    qrec β F' P m = qrec β F P m := by
  unfold qrec
  exact foldl_congr_mem (fun x _ r => by rw [h x.1]) 0

/-- A fault that flips no record. -/
def FlipFree (g : Fault) : Prop := g.1.2 = false ∧ g.2.2 = false

instance (g : Fault) : Decidable (FlipFree g) := inferInstanceAs (Decidable (_ ∧ _))

theorem flipOf_add_flipFree (β : Bool) (f g : Fault) (hg : FlipFree g) :
    flipOf β (f + g) = flipOf β f := by
  obtain ⟨h1, h2⟩ := hg
  cases β <;> simp [flipOf, h1, h2]

end Noisy

end TwirlS

namespace STower

open CSSTower HTower TwirlS

namespace Circuit

variable {Out : Type} (C : Circuit Out) {ι : Type} [Fintype ι]

/-- **The Born probability of a noisy branch**: the noise operators `a` and the outcomes `m`. -/
noncomputable def nBranchProb (F : C.L → Fault)
    (N : C.L × Op C.Q → ι → Matrix (C.Q → F2) (C.Q → F2) ℂ) (a : C.L → ι) (m : C.L → Bool) : ℝ :=
  ∑ u, Complex.normSq (nkprod C.basis C.had C.ph C.dg F N C.prog a m u 0)

/-- **The record distribution of the circuit with Pauli faults `F` and the noise channels `N`**
after every location: the noise operators are unrecorded outcomes. -/
noncomputable def nRecDist (F : C.L → Fault)
    (N : C.L × Op C.Q → ι → Matrix (C.Q → F2) (C.Q → F2) ℂ) (r : C.L → Bool) : ℝ :=
  ∑ m, if C.qrecord F m = r then ∑ a, C.nBranchProb F N a m else 0

/-- **The outcome distribution of the circuit with Pauli faults `F` and the noise channels `N`.** -/
noncomputable def nBornLaw [DecidableEq Out] (F : C.L → Fault)
    (N : C.L × Op C.Q → ι → Matrix (C.Q → F2) (C.Q → F2) ℂ) (x : Out) : ℝ :=
  ∑ r, if C.readout r = x then C.nRecDist F N r else 0

theorem length_prog : C.prog.length = Fintype.card C.L := by
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup C.nodup]
  congr 1
  ext l
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
  exact C.complete l

/-- The hypothesis that the noise after every location is the Pauli channel with the law `w`. -/
def IsPauliNoise (F : C.L → Fault) (N : C.L × Op C.Q → ι → Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (w : C.L → Fault → ℝ) : Prop :=
  ∀ x ∈ C.prog, ∀ (b : Bool) (Y : Matrix (C.Q → F2) (C.Q → F2) ℂ),
    ∑ a, (N x a * skraus (C.basis x.1) (C.had x.1) (C.ph x.1) (C.dg x.1) x.2 (F x.1) b) * Y *
        (N x a * skraus (C.basis x.1) (C.had x.1) (C.ph x.1) (C.dg x.1) x.2 (F x.1) b)ᴴ =
      ∑ g, (w x.1 g : ℂ) • (skraus (C.basis x.1) (C.had x.1) (C.ph x.1) (C.dg x.1) x.2
        (F x.1 + g) b * Y * (skraus (C.basis x.1) (C.had x.1) (C.ph x.1) (C.dg x.1) x.2
          (F x.1 + g) b)ᴴ)

/-- **Pauli noise channels are mixtures of Pauli faults**: if the noise after every location is
the Pauli channel with the law `w` (normalized, flipping no record), the record distribution of
the noisy circuit is the mixture over the fault patterns `G` of the record distributions with the
faults `F + G`, with the weights `∏_l w l (G l)`. -/
theorem nRecDist_eq [Nonempty ι] (F : C.L → Fault)
    (N : C.L × Op C.Q → ι → Matrix (C.Q → F2) (C.Q → F2) ℂ) (w : C.L → Fault → ℝ)
    (hw1 : ∀ l, ∑ g, w l g = 1) (hff : ∀ l g, w l g ≠ 0 → FlipFree g)
    (hN : C.IsPauliNoise F N w) :
    C.nRecDist F N = fun r => ∑ G : C.L → Fault, (∏ l, w l (G l)) * C.recDist (F + G) r := by
  have hb : ∀ m : C.L → Bool, ∑ a, C.nBranchProb F N a m =
      ∑ G : C.L → Fault, (∏ l, w l (G l)) * C.branchProb (F + G) m := by
    intro m
    have h := nk_sum C.basis C.had C.ph C.dg F N (fun l g => (w l g : ℂ))
      (fun l => by exact_mod_cast hw1 l) m (Matrix.single 0 0 1) C.prog C.nodup
      (fun x hx Y => hN x hx (m x.1) Y)
    rw [C.length_prog] at h
    have hc : (Fintype.card ι : ℂ) ^ Fintype.card C.L ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
    have h' := smul_right_injective _ hc h
    have e1 : ∀ a, (C.nBranchProb F N a m : ℂ) = (nkprod C.basis C.had C.ph C.dg F N C.prog a m *
        Matrix.single 0 0 1 * (nkprod C.basis C.had C.ph C.dg F N C.prog a m)ᴴ).trace :=
      fun a => sum_normSq_eq_trace _
    have e2 : ∀ G : C.L → Fault, (C.branchProb (F + G) m : ℂ) =
        (skprod C.basis C.had C.ph C.dg (F + G) C.prog m * Matrix.single 0 0 1 *
          (skprod C.basis C.had C.ph C.dg (F + G) C.prog m)ᴴ).trace :=
      fun G => sum_normSq_eq_trace _
    apply Complex.ofReal_injective
    push_cast
    simp_rw [e1, e2]
    rw [← Matrix.trace_sum, h', Matrix.trace_sum]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul]
  funext r
  unfold nRecDist recDist
  have e : ∀ m, (if C.qrecord F m = r then ∑ a, C.nBranchProb F N a m else 0) =
      ∑ G : C.L → Fault, if C.qrecord F m = r then
        (∏ l, w l (G l)) * C.branchProb (F + G) m else 0 := fun m => by
    rw [hb]
    split_ifs <;> simp
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hG : ∏ l, w l (G l) = 0
  · simp [hG]
  · have hff' : ∀ l, FlipFree (G l) := fun l => hff l (G l) fun h0 =>
      hG (Finset.prod_eq_zero (Finset.mem_univ l) h0)
    have hq : C.qrecord (F + G) m = C.qrecord F m :=
      qrec_congr_flip C.prog (fun l => flipOf_add_flipFree _ _ _ (hff' l)) m
    rw [hq]
    split_ifs <;> simp

/-- **The outcome distribution with Pauli noise channels is the mixture of the outcome
distributions with Pauli faults.** -/
theorem nBornLaw_eq [DecidableEq Out] [Nonempty ι] (F : C.L → Fault)
    (N : C.L × Op C.Q → ι → Matrix (C.Q → F2) (C.Q → F2) ℂ) (w : C.L → Fault → ℝ)
    (hw1 : ∀ l, ∑ g, w l g = 1) (hff : ∀ l g, w l g ≠ 0 → FlipFree g)
    (hN : C.IsPauliNoise F N w) :
    C.nBornLaw F N = fun x => ∑ G : C.L → Fault, (∏ l, w l (G l)) * C.bornLaw (F + G) x := by
  funext x
  unfold nBornLaw bornLaw
  rw [C.nRecDist_eq F N w hw1 hff hN]
  simp only
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

end Circuit

end STower

/-! ### The Pauli twirl of a single-qubit channel -/

namespace TwirlS

open CSSTower HTower STower

section Twirl

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The single-qubit Pauli operator `X^x Z^z` on the qubit `q`, for `σ = (x, z)`. -/
noncomputable def pq (q : Q) (σ : Bool × Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  pmat (toF (Pi.single q σ.1)) (toF (Pi.single q σ.2))

theorem toF_single_dot (q : Q) (b c : Bool) :
    toF (Pi.single q b) ⬝ᵥ toF (Pi.single q c) = F2.ofBool (b && c) := by
  rw [toF_single, toF_single, dotProduct, Finset.sum_eq_single q]
  · cases b <;> cases c <;> simp
  · intro r _ hr
    simp [Pi.single_eq_of_ne hr]
  · simp

/-- The commutation sign of the single-qubit Paulis `P` and `σ`. -/
def csg (P σ : Bool × Bool) : F2 := F2.ofBool (P.2 && σ.1) + F2.ofBool (σ.2 && P.1)

theorem pq_conj (q : Q) (P σ : Bool × Bool) :
    (pq q P)ᴴ * pq q σ * pq q P = F2.sign ℂ (csg P σ) • pq q σ := by
  have h := pmat_conj (toF (Pi.single q P.1)) (toF (Pi.single q P.2))
    (toF (Pi.single q σ.1)) (toF (Pi.single q σ.2)) 0
  rw [F2.sign_zero, one_smul, zero_add, toF_single_dot, toF_single_dot] at h
  exact h

/-- **The characters of the single-qubit Paulis are orthogonal.** -/
theorem sum_csg (σ τ : Bool × Bool) :
    ∑ P : Bool × Bool, F2.sign ℂ (csg P σ) * F2.sign ℂ (csg P τ) = if σ = τ then 4 else 0 := by
  obtain ⟨a, b⟩ := σ
  obtain ⟨c, d⟩ := τ
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, csg]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [show (1 : F2) + 1 = 0 from rfl] <;> norm_num

variable {J : Type} [Fintype J]

/-- The single-qubit Kraus operators `A j = ∑_σ c j σ σ` on the qubit `q`. -/
noncomputable def kop (q : Q) (c : J → Bool × Bool → ℂ) (j : J) : Matrix (Q → F2) (Q → F2) ℂ :=
  ∑ σ, c j σ • pq q σ

/-- **The Pauli twirl** of the channel with the Kraus operators `kop q c`: a uniformly random
Pauli `P` on the qubit `q`, the channel, and `P` undone; the Kraus operators are
`(1/2) P† A_j P`. -/
noncomputable def twirl (q : Q) (c : J → Bool × Bool → ℂ) (b : (Bool × Bool) × J) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  (1 / 2 : ℂ) • ((pq q b.1)ᴴ * kop q c b.2 * pq q b.1)

/-- **The Pauli law of the twirled channel**: `λ σ = ∑_j |c j σ|²`. -/
noncomputable def tlaw (c : J → Bool × Bool → ℂ) (σ : Bool × Bool) : ℝ :=
  ∑ j, Complex.normSq (c j σ)

theorem tlaw_nonneg (c : J → Bool × Bool → ℂ) (σ : Bool × Bool) : 0 ≤ tlaw c σ :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [Fintype J] in
theorem twirl_eq (q : Q) (c : J → Bool × Bool → ℂ) (b : (Bool × Bool) × J) :
    twirl q c b = ∑ σ, ((1 / 2 : ℂ) * (c b.2 σ * F2.sign ℂ (csg b.1 σ))) • pq q σ := by
  rw [twirl, kop, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, pq_conj, smul_smul, smul_smul, mul_assoc]

/-- **The Pauli twirl of a single-qubit channel is the Pauli channel of its Pauli law**:
`∑_{P, j} T_{P,j} Y T_{P,j}† = ∑_σ λ σ · σ Y σ†` with `λ σ = ∑_j |c j σ|²`. -/
theorem twirl_channel (q : Q) (c : J → Bool × Bool → ℂ) (Y : Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ b, twirl q c b * Y * (twirl q c b)ᴴ =
      ∑ σ, (tlaw c σ : ℂ) • (pq q σ * Y * (pq q σ)ᴴ) := by
  set f : (Bool × Bool) × J → Bool × Bool → Bool × Bool → ℂ := fun b σ τ =>
    (1 / 4 : ℂ) * (c b.2 σ * star (c b.2 τ)) * (F2.sign ℂ (csg b.1 σ) * F2.sign ℂ (csg b.1 τ))
      with hf
  have h1 : ∀ b, twirl q c b * Y * (twirl q c b)ᴴ =
      ∑ σ, ∑ τ, f b σ τ • (pq q σ * Y * (pq q τ)ᴴ) := by
    intro b
    rw [twirl_eq, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [hf, star_mul', star_sg]
    have : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [this]
    ring
  have h3 : ∀ σ τ, ∑ b, f b σ τ = if σ = τ then (tlaw c σ : ℂ) else 0 := by
    intro σ τ
    rw [Fintype.sum_prod_type]
    simp only [hf]
    have e : ∀ P : Bool × Bool, ∑ j, (1 / 4 : ℂ) * (c j σ * star (c j τ)) *
        (F2.sign ℂ (csg P σ) * F2.sign ℂ (csg P τ)) =
        (1 / 4 : ℂ) * (∑ j, c j σ * star (c j τ)) * (F2.sign ℂ (csg P σ) * F2.sign ℂ (csg P τ)) :=
          by
      intro P
      rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [e]
    rw [← Finset.mul_sum, sum_csg]
    split_ifs with h
    · subst h
      rw [tlaw]
      push_cast
      simp_rw [← Complex.mul_conj]
      rw [Complex.star_def]
      ring
    · simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h3, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp

end Twirl

/-! ### Twirled noise after every location -/

section Location

variable {Q : Type} [Fintype Q] [DecidableEq Q] {J : Type} [Fintype J] [DecidableEq J]

/-- The Pauli fault of a location with the Pauli `σ.1` on its first qubit and `σ.2` on its second
(no record flip). -/
def emb (σ : (Bool × Bool) × (Bool × Bool)) : Fault :=
  (((σ.1.1, σ.2.1), false), ((σ.1.2, σ.2.2), false))

theorem emb_injective : Function.Injective emb := by
  intro σ τ h
  simp only [emb, Prod.mk.injEq] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, ⟨h3, h4⟩, -⟩ := h
  exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)

/-- **The fault law of a location under twirled noise of Pauli law `t`**: independent Paulis of
law `t` on the (one or two) qubits of the location, no record flip. -/
noncomputable def flaw (t : Bool × Bool → ℝ) (g : Fault) : ℝ :=
  if FlipFree g then t (g.1.1.1, g.2.1.1) * t (g.1.1.2, g.2.1.2) else 0

theorem flaw_emb (t : Bool × Bool → ℝ) (σ : (Bool × Bool) × (Bool × Bool)) :
    flaw t (emb σ) = t σ.1 * t σ.2 := by
  simp [flaw, emb, FlipFree]

theorem flaw_eq_zero (t : Bool × Bool → ℝ) {g : Fault} (hg : g ∉ Set.range emb) :
    flaw t g = 0 := by
  rw [flaw, ite_eq_right_iff]
  intro hff
  exfalso
  obtain ⟨h1, h2⟩ := hff
  exact hg ⟨((g.1.1.1, g.2.1.1), (g.1.1.2, g.2.1.2)), by
    obtain ⟨⟨⟨a, b⟩, c⟩, ⟨⟨d, e⟩, f⟩⟩ := g
    simp only at h1 h2
    simp [emb, h1, h2]⟩

theorem sum_flaw_smul {M : Type} [AddCommMonoid M] [Module ℂ M] (t : Bool × Bool → ℝ)
    (Φ : Fault → M) :
    ∑ g, (flaw t g : ℂ) • Φ g = ∑ σ : (Bool × Bool) × (Bool × Bool),
      ((t σ.1 * t σ.2 : ℝ) : ℂ) • Φ (emb σ) :=
  (Fintype.sum_of_injective emb emb_injective _ _
    (fun g hg => by rw [flaw_eq_zero t hg, Complex.ofReal_zero, zero_smul])
    fun σ => by rw [flaw_emb]).symm

theorem sum_flaw (t : Bool × Bool → ℝ) (ht1 : ∑ σ, t σ = 1) : ∑ g, flaw t g = 1 := by
  have h := sum_flaw_smul t (fun _ => (1 : ℂ))
  simp only [smul_eq_mul, mul_one] at h
  apply Complex.ofReal_injective
  push_cast
  rw [h, Fintype.sum_prod_type]
  push_cast
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, ht1]
  simp

theorem flaw_nonneg {t : Bool × Bool → ℝ} (ht : ∀ σ, 0 ≤ t σ) (g : Fault) : 0 ≤ flaw t g := by
  unfold flaw
  split_ifs
  · exact mul_nonneg (ht _) (ht _)
  · exact le_rfl

/-- **The rate of the twirled noise**: a nontrivial fault has probability at most
`2 (1 - t (I))`. -/
theorem sum_flaw_ne_zero_le {t : Bool × Bool → ℝ} (ht : ∀ σ, 0 ≤ t σ) (ht1 : ∑ σ, t σ = 1) :
    ∑ g with g ≠ 0, flaw t g ≤ 2 * (1 - t (false, false)) := by
  rw [Finset.filter_ne' univ (0 : Fault), Finset.sum_erase_eq_sub (mem_univ _), sum_flaw t ht1]
  have h0 : flaw t 0 = t (false, false) * t (false, false) := by
    simp [flaw, FlipFree]
    rfl
  have hle : t (false, false) ≤ 1 := by
    rw [← ht1]
    exact Finset.single_le_sum (fun σ _ => ht σ) (mem_univ _)
  rw [h0]
  nlinarith [ht (false, false)]

/-- **The twirled noise of a location**: the Pauli twirl of the single-qubit channel `kop q c`
on every qubit `q` of the location (the second index is unused on the one-qubit locations). -/
noncomputable def tnoise (c : J → Bool × Bool → ℂ) :
    Op Q → ((Bool × Bool) × J) × ((Bool × Bool) × J) → Matrix (Q → F2) (Q → F2) ℂ
  | .cnot a t _, b => twirl a c b.1 * twirl t c b.2
  | .prep q, b => if b.2 = b.1 then twirl q c b.1 else 0
  | .meas q, b => if b.2 = b.1 then twirl q c b.1 else 0
  | .wait q, b => if b.2 = b.1 then twirl q c b.1 else 0

theorem one_qubit_channel (q : Q) (c : J → Bool × Bool → ℂ) (K Y : Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ b : ((Bool × Bool) × J) × ((Bool × Bool) × J),
        ((if b.2 = b.1 then twirl q c b.1 else 0) * K) * Y *
          ((if b.2 = b.1 then twirl q c b.1 else 0) * K)ᴴ =
      ∑ σ, (tlaw c σ : ℂ) • ((pq q σ * K) * Y * (pq q σ * K)ᴴ) := by
  rw [Fintype.sum_prod_type]
  have e : ∀ b1 : (Bool × Bool) × J, ∑ b2 : (Bool × Bool) × J,
      ((if b2 = b1 then twirl q c b1 else 0) * K) * Y *
        ((if b2 = b1 then twirl q c b1 else 0) * K)ᴴ =
      twirl q c b1 * (K * Y * Kᴴ) * (twirl q c b1)ᴴ := by
    intro b1
    rw [Finset.sum_eq_single b1]
    · rw [ite_eq_left rfl, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    · intro b2 _ hb
      rw [ite_eq_right hb]
      simp
    · simp
  simp_rw [e]
  rw [twirl_channel]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem pq_mul_pq (a t : Q) (h : a ≠ t) (σ : (Bool × Bool) × (Bool × Bool)) :
    pq a σ.1 * pq t σ.2 = F2.sign ℂ (toF (Pi.single a σ.1.2) ⬝ᵥ toF (Pi.single t σ.2.1)) •
      pf (.cnot a t h) (emb σ) := by
  rw [pq, pq, pmat_mul_pmat, pf]
  simp only [faultX, faultZ, emb, toF_add]

/-- **The twirled noise of a location is the Pauli channel of independent Paulis on its
qubits**, if the single-qubit Pauli law is normalized. -/
theorem tnoise_channel (c : J → Bool × Bool → ℂ) (ht1 : ∑ σ, tlaw c σ = 1) (op : Op Q)
    (K Y : Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ b, (tnoise c op b * K) * Y * (tnoise c op b * K)ᴴ =
      ∑ σ : (Bool × Bool) × (Bool × Bool), ((tlaw c σ.1 * tlaw c σ.2 : ℝ) : ℂ) •
        ((pf op (emb σ) * K) * Y * (pf op (emb σ) * K)ᴴ) := by
  have hone : ∀ q : Q, (∀ σ, pf op (emb σ) = pq q σ.1) →
      (∀ b, tnoise c op b = if b.2 = b.1 then twirl q c b.1 else 0) →
      ∑ b, (tnoise c op b * K) * Y * (tnoise c op b * K)ᴴ =
        ∑ σ : (Bool × Bool) × (Bool × Bool), ((tlaw c σ.1 * tlaw c σ.2 : ℝ) : ℂ) •
          ((pf op (emb σ) * K) * Y * (pf op (emb σ) * K)ᴴ) := by
    intro q hpf hN
    simp_rw [hN, hpf]
    rw [one_qubit_channel, Fintype.sum_prod_type (fun σ : (Bool × Bool) × (Bool × Bool) =>
      ((tlaw c σ.1 * tlaw c σ.2 : ℝ) : ℂ) • ((pq q σ.1 * K) * Y * (pq q σ.1 * K)ᴴ))]
    refine Finset.sum_congr rfl fun σ1 _ => ?_
    simp only
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum, ht1, mul_one]
  cases op with
  | prep q => exact hone q (fun σ => by simp [pf, emb, faultX, faultZ, pq]) fun b => rfl
  | meas q => exact hone q (fun σ => by simp [pf, emb, faultX, faultZ, pq]) fun b => rfl
  | wait q => exact hone q (fun σ => by simp [pf, emb, faultX, faultZ, pq]) fun b => rfl
  | cnot a t h =>
    rw [Fintype.sum_prod_type]
    have e : ∀ b1, ∑ b2, (tnoise c (.cnot a t h) (b1, b2) * K) * Y *
        (tnoise c (.cnot a t h) (b1, b2) * K)ᴴ = twirl a c b1 *
          (∑ σ2, (tlaw c σ2 : ℂ) • (pq t σ2 * (K * Y * Kᴴ) * (pq t σ2)ᴴ)) * (twirl a c b1)ᴴ := by
      intro b1
      rw [← twirl_channel, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      simp only [tnoise, conjTranspose_mul, Matrix.mul_assoc]
    refine (Finset.sum_congr rfl fun b1 _ => e b1).trans ?_
    rw [twirl_channel, Fintype.sum_prod_type (fun σ : (Bool × Bool) × (Bool × Bool) =>
      ((tlaw c σ.1 * tlaw c σ.2 : ℝ) : ℂ) • ((pf (.cnot a t h) (emb σ) * K) * Y *
        (pf (.cnot a t h) (emb σ) * K)ᴴ))]
    refine Finset.sum_congr rfl fun σ1 _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ2 _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have e2 : pq a σ1 * (pq t σ2 * (K * Y * Kᴴ) * (pq t σ2)ᴴ) * (pq a σ1)ᴴ =
        (pq a σ1 * pq t σ2 * K) * Y * (pq a σ1 * pq t σ2 * K)ᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have hp := pq_mul_pq a t h (σ1, σ2)
    simp only at hp
    rw [e2, hp, Matrix.smul_mul, sg_conj_sandwich]
    push_cast
    ring_nf

/-- **The twirled noise after a location is a Pauli fault of the location** with the law
`flaw (tlaw c)`. -/
theorem tnoise_skraus (c : J → Bool × Bool → ℂ) (ht1 : ∑ σ, tlaw c σ = 1) (β h p d : Bool)
    (op : Op Q) (f : Fault) (m : Bool) (Y : Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ b, (tnoise c op b * skraus β h p d op f m) * Y * (tnoise c op b * skraus β h p d op f m)ᴴ =
      ∑ g, (flaw (tlaw c) g : ℂ) • (skraus β h p d op (f + g) m * Y *
        (skraus β h p d op (f + g) m)ᴴ) := by
  rw [tnoise_channel c ht1, sum_flaw_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [conj_pf_mul_skraus]

end Location

end TwirlS

/-! ### Amplitude damping -/

namespace TwirlS

open CSSTower HTower STower

section AmplitudeDamping

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Amplitude damping** of strength `γ` on the qubit `q`, entrywise in the computational basis:
the Kraus operators `A₀ = |0⟩⟨0| + √(1 - γ) |1⟩⟨1|` and `A₁ = √γ |0⟩⟨1|` on `q` (the identity on
the other qubits). -/
noncomputable def adKraus (γ : ℝ) (q : Q) : Fin 2 → Matrix (Q → F2) (Q → F2) ℂ
  | 0 => fun u v => if u = v then (if v q = 0 then 1 else ((√(1 - γ) : ℝ) : ℂ)) else 0
  | 1 => fun u v => if v q = 1 ∧ u = v + Pi.single q 1 then ((√γ : ℝ) : ℂ) else 0

/-- The Pauli coefficients of amplitude damping: `A₀ = (1 + √(1-γ))/2 I + (1 - √(1-γ))/2 Z` and
`A₁ = √γ/2 (X - XZ)`. -/
noncomputable def adCoef (γ : ℝ) : Fin 2 → Bool × Bool → ℂ
  | 0, (false, false) => (((1 + √(1 - γ)) / 2 : ℝ) : ℂ)
  | 0, (false, true) => (((1 - √(1 - γ)) / 2 : ℝ) : ℂ)
  | 1, (true, false) => ((√γ / 2 : ℝ) : ℂ)
  | 1, (true, true) => ((-(√γ / 2) : ℝ) : ℂ)
  | _, _ => 0

/-- **The Pauli expansion of amplitude damping.** -/
theorem kop_adCoef (γ : ℝ) (q : Q) (j : Fin 2) : kop q (adCoef γ) j = adKraus γ q j := by
  ext u v
  rcases F2.eq_zero_or_eq_one (v q) with hv | hv <;>
  fin_cases j <;>
  simp [kop, adKraus, adCoef, pq, pmat_apply, Fintype.sum_prod_type, toF_single,
    single_dotProduct, hv, Matrix.sum_apply]
  all_goals split_ifs <;> ring

omit [Fintype Q] [DecidableEq Q] in
/-- **The Pauli law of twirled amplitude damping**: `I` with probability `((1 + √(1-γ))/2)²`,
`Z` with probability `((1 - √(1-γ))/2)²`, and `X`, `XZ` with probability `γ/4` each. -/
theorem tlaw_adCoef {γ : ℝ} (h0 : 0 ≤ γ) :
    tlaw (adCoef γ) (false, false) = ((1 + √(1 - γ)) / 2) ^ 2 ∧
      tlaw (adCoef γ) (false, true) = ((1 - √(1 - γ)) / 2) ^ 2 ∧
      tlaw (adCoef γ) (true, false) = γ / 4 ∧ tlaw (adCoef γ) (true, true) = γ / 4 := by
  have hs := Real.mul_self_sqrt h0
  simp only [tlaw, Fin.sum_univ_two, adCoef, Complex.normSq_ofReal, Complex.normSq_zero]
  refine ⟨by ring, by ring, by nlinarith, by nlinarith⟩

/-- Twirled amplitude damping is a probability law. -/
theorem sum_tlaw_adCoef {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : ∑ σ, tlaw (adCoef γ) σ = 1 := by
  obtain ⟨e1, e2, e3, e4⟩ := tlaw_adCoef h0
  have hs := Real.sq_sqrt (sub_nonneg.mpr h1)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e1, e2, e3, e4]
  nlinarith

/-- Twirled amplitude damping is the identity with probability at least `1 - γ`. -/
theorem tlaw_adCoef_id {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    1 - γ ≤ tlaw (adCoef γ) (false, false) := by
  rw [(tlaw_adCoef h0).1]
  have hs := Real.sq_sqrt (sub_nonneg.mpr h1)
  have hs0 := Real.sqrt_nonneg (1 - γ)
  have hs1 : √(1 - γ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  nlinarith

end AmplitudeDamping

end TwirlS

/-! ### The threshold under twirled noise -/

namespace STower

open CSSTower HTower WaitReset TwirlS

section Threshold

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]
  {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

/-- **The outcome distribution of the Clifford circuit `C` under any adversarial local stochastic
Pauli noise `ν` and, in addition, the Pauli-twirled single-qubit noise `kop q c` on every qubit
of every location**, after the location (the twirled noise is part of the quantum state: its
Kraus operators are unrecorded outcomes, `STower.Circuit.nBornLaw`). -/
noncomputable def twOut (C : Circuit Out) (c : J → Bool × Bool → ℂ) (ν : AdvNoise (snoisy C) I)
    (o : Out) : ℝ :=
  ∑ i, ν.w i * C.nBornLaw (ν.real i).val (fun x => tnoise c x.2) o

omit [Fintype Out] [DecidableEq Out] [Nonempty J] in
theorem isPauliNoise_tnoise (C : Circuit Out) (c : J → Bool × Bool → ℂ)
    (ht1 : ∑ σ, tlaw c σ = 1) (F : C.L → Fault) :
    C.IsPauliNoise F (fun x => tnoise c x.2) (fun _ => flaw (tlaw c)) :=
  fun x _ b Y => tnoise_skraus c ht1 _ _ _ _ x.2 (F x.1) b Y

/-- **Twirled single-qubit noise adds `2 κ` to the rates** of an adversarial local stochastic
Pauli noise, if the twirled noise is the identity with probability at least `1 - κ`. -/
theorem exists_advNoise_twirl (C : Circuit Out) (c : J → Bool × Bool → ℂ)
    (ht1 : ∑ σ, tlaw c σ = 1) {κ : ℝ} (hκ : 1 - κ ≤ tlaw c (false, false))
    (ν : AdvNoise (snoisy C) I) :
    ∃ ν' : AdvNoise (snoisy C) (I × (C.L → Fault)),
      (∀ l, ν'.rate l = ν.rate l + 2 * κ) ∧ ν'.out = twOut C c ν := by
  obtain ⟨ν', hrate, hw, hr⟩ := exists_advNoise_coins C ν (fun _ => flaw (tlaw c))
    (fun _ => flaw_nonneg (tlaw_nonneg c)) (fun _ => sum_flaw _ ht1) (fun _ g => g)
    (fun _ => 2 * κ) (fun _ => (sum_flaw_ne_zero_le (tlaw_nonneg c) ht1).trans (by linarith))
  refine ⟨ν', hrate, ?_⟩
  rw [advNoise_coins_out C ν _ (fun _ g => g) ν' hw hr]
  funext o
  unfold twOut
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.nBornLaw_eq _ _ _ (fun _ => sum_flaw _ ht1) (fun _ g hg => by
      by_contra h
      exact hg (by simp [flaw, h])) (isPauliNoise_tnoise C c ht1 _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [mul_assoc]

omit [DecidableEq J] [Nonempty J] in
theorem tlaw_id_le_one (c : J → Bool × Bool → ℂ) (ht1 : ∑ σ, tlaw c σ = 1) :
    tlaw c (false, false) ≤ 1 := by
  rw [← ht1]
  exact Finset.single_le_sum (fun σ _ => tlaw_nonneg c σ) (mem_univ _)

/-- **The threshold for the Clifford tower under twirled single-qubit noise** (Gottesman,
Section 15.4.3, for the Born-rule tower `STower.towerS`): the Pauli twirl of any single-qubit
channel which is the identity with probability at least `1 - κ`, on every qubit of every
location of the level `l` of the tower, together with any adversarial local stochastic Pauli
noise of rate `p`, gives an outcome distribution within `T p_th ((p + 2 κ) / p_th) ^ (2 ^ l)` of
the ideal one, if `p + 2 κ ≤ p_th = 1 / 327645`. -/
theorem towerS_twirl_born_statDist_le (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (c : J → Bool × Bool → ℂ) (ht1 : ∑ σ, tlaw c σ = 1) {p κ : ℝ} (hp0 : 0 ≤ p)
    (hκ : 1 - κ ≤ tlaw c (false, false)) (hth : p + 2 * κ ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (snoisy (towerS C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist (twOut (towerS C l) c ν) (snoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * ((p + 2 * κ) / towerThreshold) ^ (2 ^ l)) := by
  have hκ0 : 0 ≤ κ := by linarith [tlaw_id_le_one c ht1]
  obtain ⟨ν', hrate, hout⟩ := exists_advNoise_twirl (towerS C l) c ht1 hκ ν
  rw [← hout]
  exact towerS_born_statDist_le C hC (by linarith) hth l ν' fun L => by
    rw [hrate]
    exact add_le_add (hν L) le_rfl

/-- **Weak twirled noise is below threshold on the Clifford tower**: if `p + 2 κ < 1 / 327645`,
every accuracy `ε > 0` is reached by all high enough levels of the tower. -/
theorem towerS_twirl_born_threshold (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (c : J → Bool × Bool → ℂ) (ht1 : ∑ σ, tlaw c σ = 1) {p κ : ℝ} (hp0 : 0 ≤ p)
    (hκ : 1 - κ ≤ tlaw c (false, false)) (hth : p + 2 * κ < towerThreshold) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I] (ν : AdvNoise (snoisy (towerS C l)) I),
      (∀ L, ν.rate L ≤ p) → statDist (twOut (towerS C l) c ν) (snoisy C).ideal ≤ ε := by
  have hκ0 : 0 ≤ κ := by linarith [tlaw_id_le_one c ht1]
  obtain ⟨l₀, hl₀⟩ := exists_level_le 1 one_ne_zero (Nat.cast_nonneg (Fintype.card C.L))
    (thresholdRate_pos (by exact_mod_cast Nat.choose_pos (by norm_num : 2 ≤ 810)))
    (by linarith : 0 ≤ p + 2 * κ) hth hε
  refine ⟨l₀, fun l hl I _ ν hν => ?_⟩
  have h := towerS_twirl_born_statDist_le C hC c ht1 hp0 hκ hth.le l ν hν
  exact h.trans (by simpa only [Nat.reduceAdd] using hl₀ l hl)

/-- **The amplitude damping threshold for the Clifford tower** (Gottesman, Section 15.4.3,
p. 294, with the amplitude damping Pauli-twirled): twirled amplitude damping of strength `γ` on
every qubit of every location of the level `l` of the tower, together with any adversarial local
stochastic Pauli noise of rate `p`, gives an outcome distribution within
`T p_th ((p + 2 γ) / p_th) ^ (2 ^ l)` of the ideal one, if `p + 2 γ ≤ p_th = 1 / 327645`. -/
theorem towerS_ad_born_statDist_le (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hth : p + 2 * γ ≤ towerThreshold)
    (l : ℕ) (ν : AdvNoise (snoisy (towerS C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist (twOut (towerS C l) (adCoef γ) ν) (snoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * ((p + 2 * γ) / towerThreshold) ^ (2 ^ l)) :=
  towerS_twirl_born_statDist_le C hC _ (sum_tlaw_adCoef hγ0 hγ1) hp0 (tlaw_adCoef_id hγ0 hγ1)
    hth l ν hν

/-- **Weak twirled amplitude damping is below threshold on the Clifford tower**: if
`p + 2 γ < 1 / 327645`, every accuracy `ε > 0` is reached by all high enough levels. -/
theorem towerS_ad_born_threshold (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hth : p + 2 * γ < towerThreshold)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I] (ν : AdvNoise (snoisy (towerS C l)) I),
      (∀ L, ν.rate L ≤ p) → statDist (twOut (towerS C l) (adCoef γ) ν) (snoisy C).ideal ≤ ε :=
  towerS_twirl_born_threshold C hC _ (sum_tlaw_adCoef hγ0 hγ1) hp0 (tlaw_adCoef_id hγ0 hγ1)
    hth hε

end Threshold

end STower

namespace STower

open CSSTower HTower WaitReset TwirlS

section Example

variable {I : Type} [Fintype I]

/-- **A concrete instance**: the level-`l` tower of the `|−⟩` circuit `STower.phaseMinus` under
twirled amplitude damping of strength `γ = 10⁻⁶` and any adversarial Pauli noise of rate `10⁻⁶`
outputs `1` up to `5 p_th (3·10⁻⁶ / p_th) ^ (2 ^ l)`. -/
theorem phaseMinus_towerS_ad (l : ℕ) (ν : AdvNoise (snoisy (towerS phaseMinus l)) I)
    (hν : ∀ L, ν.rate L ≤ 1 / 1000000) :
    statDist (twOut (towerS phaseMinus l) (adCoef (1 / 1000000)) ν)
        (fun b => if b then 1 else 0) ≤
      5 * (towerThreshold * ((3 / 1000000) / towerThreshold) ^ (2 ^ l)) := by
  have h := towerS_ad_born_statDist_le phaseMinus prepFirstH_phaseMinus (p := 1 / 1000000)
    (γ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (by rw [towerThreshold_eq]; norm_num) l ν hν
  rw [phaseMinus_ideal, show Fintype.card phaseMinus.L = 5 from rfl,
    show (1 / 1000000 + 2 * (1 / 1000000) : ℝ) = 3 / 1000000 by norm_num] at h
  exact_mod_cast h

end Example

end STower

/-! ### Twirled noise with classical feed-forward -/

namespace ATower

open CSSTower HTower STower WaitReset TwirlS

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : ACircuit Out} {I : Type} [Fintype I]
  {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

/-- **The physical outcome distribution of a level of the feed-forward tower under twirled
noise**: any adversarial local stochastic Pauli noise `ν` and, in addition, the Pauli-twirled
single-qubit noise `kop q c` on every qubit of every location (in the Born rule, its Kraus
operators unrecorded); the controller decodes the logical record in time order. -/
noncomputable def twPhysLaw (lv : Level A) (c : J → Bool × Bool → ℂ) (ν : AdvNoise (snoisy lv.B) I)
    (o : Out) : ℝ :=
  ∑ i, ν.w i * ∑ ρ, if A.C.readout (lv.dec ρ) = o then
    (lv.slice (lv.dec ρ)).nRecDist (ν.real i).val (fun x => tnoise c x.2) ρ else 0

/-- **The threshold for Clifford circuits with classical feed-forward under twirled noise**: the
Pauli twirl of any single-qubit channel which is the identity with probability at least `1 - κ`,
on every qubit of every location of the level `l` of the feed-forward tower, together with any
adversarial local stochastic Pauli noise of rate `p`, gives a physical outcome distribution
within `|L| p_th ((p + 2 κ) / p_th) ^ (2 ^ l)` of the adaptive Born law, if
`p + 2 κ ≤ p_th = 1 / 327645`. -/
theorem adaptive_twirl_statDist_le (c : J → Bool × Bool → ℂ) (ht1 : ∑ σ, tlaw c σ = 1)
    {p κ : ℝ} (hp0 : 0 ≤ p) (hκ : 1 - κ ≤ tlaw c (false, false))
    (hth : p + 2 * κ ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (snoisy (level A l).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist (twPhysLaw (level A l) c ν) A.bornLaw ≤
      Fintype.card A.C.L * (towerThreshold * ((p + 2 * κ) / towerThreshold) ^ (2 ^ l)) := by
  have hκ0 : 0 ≤ κ := by linarith [tlaw_id_le_one c ht1]
  obtain ⟨ν', hrate, hw, hr⟩ := exists_advNoise_coins (level A l).B ν
    (fun _ => flaw (tlaw c)) (fun _ => flaw_nonneg (tlaw_nonneg c)) (fun _ => sum_flaw _ ht1)
    (fun _ g => g) (fun _ => 2 * κ)
    (fun _ => (sum_flaw_ne_zero_le (tlaw_nonneg c) ht1).trans (by linarith))
  have h := adaptive_statDist_le (A := A) (by linarith) hth l ν' fun L => by
    rw [hrate]
    exact add_le_add (hν L) le_rfl
  convert h using 2
  funext o
  simp only [twPhysLaw, Fintype.sum_prod_type, hw, hr, Level.physLaw]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hff : ∀ (l : (level A l).B.L) (g : Fault), flaw (tlaw c) g ≠ 0 → FlipFree g :=
    fun _ g hg => by
      by_contra h
      exact hg (by simp [flaw, h])
  simp_rw [fun κ' => (Level.slice (level A l) κ').nRecDist_eq (ν.real i).val _ _
    (fun _ => sum_flaw _ ht1) hff (isPauliNoise_tnoise _ c ht1 _)]
  simp_rw [Finset.mul_sum, mul_ite, mul_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  split_ifs
  · refine Finset.sum_congr rfl fun G _ => ?_
    ring
  · simp

omit [DecidableEq J] [Nonempty J] in
/-- **The amplitude damping threshold for Clifford circuits with classical feed-forward**
(Gottesman, Section 15.4.3, p. 294, with the amplitude damping Pauli-twirled): within
`|L| p_th ((p + 2 γ) / p_th) ^ (2 ^ l)` of the adaptive Born law if `p + 2 γ ≤ p_th`. -/
theorem adaptive_ad_statDist_le {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hth : p + 2 * γ ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (snoisy (level A l).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist (twPhysLaw (level A l) (adCoef γ) ν) A.bornLaw ≤
      Fintype.card A.C.L * (towerThreshold * ((p + 2 * γ) / towerThreshold) ^ (2 ^ l)) :=
  adaptive_twirl_statDist_le _ (sum_tlaw_adCoef hγ0 hγ1) hp0 (tlaw_adCoef_id hγ0 hγ1) hth l ν hν

end ATower

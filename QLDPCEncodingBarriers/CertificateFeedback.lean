module

public import QLDPCEncodingBarriers.Defs
public import QLDPCEncodingBarriers.SyndromeInverter
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false

/-!
# Pillar 4: Direct Richardson--Urbanke Gap & Cyclic-Feedback Collapse

Complete proofs of:
* `QLDPCEncodingBarriers.richardson_urbanke_gap` (Theorem VI.1)
* `QLDPCEncodingBarriers.cyclic_feedback_collapse` (Theorem VI.2)
-/
@[expose] public section
namespace QLDPCEncodingBarriers
open Matrix
noncomputable section

/-- Row-weight bound for `H.mulVec y` when `u` rows of `H` vanish on `y` and `u + g = m`. -/
private lemma wt_mulVec_le_gap {m n u g : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (hug : u + g = m) (rowEmb : Fin u ↪ Fin m) (y : Fin n → ZMod 2) :
    wt (H.mulVec y) ≤ g + (Finset.univ.filter fun i : Fin u => H.mulVec y (rowEmb i) ≠ 0).card := by
  classical
  let U : Finset (Fin m) := Finset.univ.map rowEmb
  let bad := Finset.univ.filter fun r : Fin m => H.mulVec y r ≠ 0
  have hsplit : bad.card = (bad ∩ Uᶜ).card + (bad ∩ U).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right disjoint_compl_left))]
    congr 1; ext r; by_cases hr : r ∈ U <;> simp [hr]
  have hcompl : (bad ∩ Uᶜ).card ≤ g := by
    calc (bad ∩ Uᶜ).card ≤ Uᶜ.card := Finset.card_le_card Finset.inter_subset_right
      _ = m - U.card := by simp [Finset.card_compl]
      _ = m - u := by simp [U]
      _ = g := by omega
  have hin : (Finset.univ.filter fun i : Fin u => H.mulVec y (rowEmb i) ≠ 0).card =
      (bad ∩ U).card := by
    refine Finset.card_bij (fun i _ => rowEmb i) ?_ ?_ ?_
    · intro i hi
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hi).2⟩, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
    · intro _ _ _ _ h; exact rowEmb.injective h
    · intro r hr
      rcases Finset.mem_map.mp (Finset.mem_inter.mp hr).2 with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).2⟩, rfl⟩
  change bad.card ≤ _
  omega

/-- Construct the lower-triangular extension vectors `y_i` recursively from `i = u-1` down to `0`. -/
private def buildY {m n u : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (rowEmb : Fin u ↪ Fin m) (pivEmb : Fin u ↪ Fin n) : Fin u → (Fin n → ZMod 2)
  | i =>
    Pi.single (pivEmb i) 1 +
      ∑ j ∈ (Finset.univ.filter (fun j : Fin u => i < j ∧ H (rowEmb j) (pivEmb i) ≠ 0)).attach,
        buildY H rowEmb pivEmb j.1
termination_by i => u - i.val
decreasing_by
  have hlt : i.val < j.1.val := (Finset.mem_filter.mp j.2).2.1
  have := j.1.isLt
  omega

private lemma buildY_eq {m n u : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (rowEmb : Fin u ↪ Fin m) (pivEmb : Fin u ↪ Fin n) (i : Fin u) :
    buildY H rowEmb pivEmb i =
      Pi.single (pivEmb i) 1 +
        ∑ j ∈ Finset.univ.filter (fun j : Fin u => i < j ∧ H (rowEmb j) (pivEmb i) ≠ 0),
          buildY H rowEmb pivEmb j := by
  rw [buildY]
  congr 1
  exact Finset.sum_attach _ (buildY H rowEmb pivEmb)

private lemma buildY_nonpiv {m n u : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (rowEmb : Fin u ↪ Fin m) (pivEmb : Fin u ↪ Fin n) (i : Fin u)
    {c : Fin n} (hc : ∀ a : Fin u, pivEmb a ≠ c) :
    buildY H rowEmb pivEmb i c = 0 := by
  rw [buildY_eq, Pi.add_apply, Pi.single_eq_of_ne (hc i).symm, zero_add, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have _hlt : i.val < j.val := (Finset.mem_filter.mp hj).2.1
  exact buildY_nonpiv H rowEmb pivEmb j hc
termination_by u - i.val
decreasing_by have := j.isLt; omega

private lemma buildY_syn {m n u : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (rowEmb : Fin u ↪ Fin m) (pivEmb : Fin u ↪ Fin n)
    (hdiag : ∀ i : Fin u, H (rowEmb i) (pivEmb i) = 1)
    (hlow : ∀ i j : Fin u, i < j → H (rowEmb i) (pivEmb j) = 0)
    (i r : Fin u) :
    H.mulVec (buildY H rowEmb pivEmb i) (rowEmb r) = if r = i then 1 else 0 := by
  rw [buildY_eq, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single_one,
    Matrix.mulVec_sum, Finset.sum_apply]
  have hrec : ∀ j ∈ Finset.univ.filter (fun j : Fin u => i < j ∧ H (rowEmb j) (pivEmb i) ≠ 0),
      H.mulVec (buildY H rowEmb pivEmb j) (rowEmb r) = if r = j then 1 else 0 := by
    intro j hj
    have _hlt : i.val < j.val := (Finset.mem_filter.mp hj).2.1
    exact buildY_syn H rowEmb pivEmb hdiag hlow j r
  rw [Finset.sum_congr rfl hrec]
  by_cases hri : r < i
  · have hne : r ≠ i := ne_of_lt hri
    have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin u => i < j ∧ H (rowEmb j) (pivEmb i) ≠ 0),
        (if r = j then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => ite_eq_right (ne_of_lt (lt_trans hri (Finset.mem_filter.mp hj).2.1))
    simp [hne, hlow r i hri, hsum0]
  · by_cases heq : r = i
    · subst heq
      have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin u => r < j ∧ H (rowEmb j) (pivEmb r) ≠ 0),
          (if r = j then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => ite_eq_right (ne_of_lt (Finset.mem_filter.mp hj).2.1)
      simp [hdiag r, hsum0]
    · have hgt : i < r := lt_of_le_of_ne (not_lt.mp hri) (Ne.symm heq)
      by_cases hH : H (rowEmb r) (pivEmb i) = 0
      · have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin u => i < j ∧ H (rowEmb j) (pivEmb i) ≠ 0),
            (if r = j then (1 : ZMod 2) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => ite_eq_right fun hrj => by
            subst hrj; exact (Finset.mem_filter.mp hj).2.2 hH
        simp [heq, hH, hsum0]
      · have hmem : r ∈ Finset.univ.filter (fun j : Fin u => i < j ∧ H (rowEmb j) (pivEmb i) ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hH⟩
        have hsum1 : ∑ j ∈ Finset.univ.filter (fun j : Fin u => i < j ∧ H (rowEmb j) (pivEmb i) ≠ 0),
            (if r = j then (1 : ZMod 2) else 0) = 1 := by
          simp [hmem]
        change H (rowEmb r) (pivEmb i) + _ = if r = i then 1 else 0
        rw [ite_eq_right heq, hsum1, zmod2_ne_zero_eq_one _ hH, zmod2_add_self]
termination_by u - i.val
decreasing_by have := j.isLt; omega

/-- Helper: descending from a heavy vector of the form `e_c + ∑_{i ∈ S} y_i` (`S.card ≤ D`). -/
private lemma ru_descent_from_yi {m n D u g : ℕ} {κ α : ℝ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (hcol : ∀ j, colWt H j ≤ D)
    (hκ : 0 < κ) (hαn : 1 ≤ α * (n : ℝ)) (hexp : WeaklyExpanding H κ (α * (n : ℝ)))
    (hug : u + g = m) (rowEmb : Fin u ↪ Fin m) (pivEmb : Fin u ↪ Fin n)
    (hdiag : ∀ i : Fin u, H (rowEmb i) (pivEmb i) = 1)
    (hlow : ∀ i j : Fin u, i < j → H (rowEmb i) (pivEmb j) = 0)
    (i : Fin u) (hheavy : α * (n : ℝ) < (wt (buildY H rowEmb pivEmb i) : ℝ)) :
    ∃ i' : Fin u,
      (α * (n : ℝ) - 1) / (D : ℝ) < (wt (buildY H rowEmb pivEmb i') : ℝ) ∧
      (wt (buildY H rowEmb pivEmb i') : ℝ) ≤ α * (n : ℝ) ∧
      buildY H rowEmb pivEmb i' ≠ 0 := by
  let S := Finset.univ.filter fun j : Fin u => i < j ∧ H (rowEmb j) (pivEmb i) ≠ 0
  have hwt_le : wt (buildY H rowEmb pivEmb i) ≤ 1 + ∑ j ∈ S, wt (buildY H rowEmb pivEmb j) := by
    rw [buildY_eq]
    calc wt (Pi.single (pivEmb i) 1 + ∑ j ∈ S, buildY H rowEmb pivEmb j)
        ≤ wt (Pi.single (pivEmb i) (1 : ZMod 2)) + wt (∑ j ∈ S, buildY H rowEmb pivEmb j) :=
          wt_add_le _ _
      _ ≤ 1 + ∑ j ∈ S, wt (buildY H rowEmb pivEmb j) := by
          rw [wt_pi_single _ (one_ne_zero : (1 : ZMod 2) ≠ 0)]
          exact Nat.add_le_add_left (wt_sum_le _ _) 1
  have hScard : S.card ≤ D := by
    calc S.card ≤ (Finset.univ.filter fun r : Fin m => H r (pivEmb i) ≠ 0).card := by
          refine Finset.card_le_card_of_injOn rowEmb ?_ ?_
          · intro j hj; simp [(Finset.mem_filter.mp hj).2.2]
          · intro _ _ _ _ h; exact rowEmb.injective h
      _ ≤ D := hcol (pivEmb i)
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty, add_zero] at hwt_le
    have : (wt (buildY H rowEmb pivEmb i) : ℝ) ≤ 1 := by exact_mod_cast hwt_le
    linarith
  obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S (fun j => wt (buildY H rowEmb pivEmb j)) hSne
  have hsum_le : ∑ k ∈ S, wt (buildY H rowEmb pivEmb k) ≤ D * wt (buildY H rowEmb pivEmb j) := by
    calc ∑ k ∈ S, wt (buildY H rowEmb pivEmb k)
        ≤ ∑ _k ∈ S, wt (buildY H rowEmb pivEmb j) := Finset.sum_le_sum hjmax
      _ = S.card * wt (buildY H rowEmb pivEmb j) := by simp
      _ ≤ D * wt (buildY H rowEmb pivEmb j) := Nat.mul_le_mul_right _ hScard
  have hDpos : (0 : ℝ) < D := by
    have : 1 ≤ D := Nat.one_le_of_lt (lt_of_lt_of_le (Finset.card_pos.mpr hSne) hScard)
    exact_mod_cast this
  have hlb_j : (α * (n : ℝ) - 1) / (D : ℝ) < (wt (buildY H rowEmb pivEmb j) : ℝ) := by
    have hnat : (wt (buildY H rowEmb pivEmb i) : ℝ) ≤
        1 + (D : ℝ) * (wt (buildY H rowEmb pivEmb j) : ℝ) := by
      exact_mod_cast hwt_le.trans (Nat.add_le_add_left hsum_le 1)
    rw [div_lt_iff₀ hDpos]; linarith
  by_cases hj_le : (wt (buildY H rowEmb pivEmb j) : ℝ) ≤ α * (n : ℝ)
  · refine ⟨j, hlb_j, hj_le, fun hz => ?_⟩
    rw [hz, wt_zero, Nat.cast_zero] at hlb_j
    have : 0 ≤ (α * (n : ℝ) - 1) / (D : ℝ) := div_nonneg (by linarith) (le_of_lt hDpos)
    linarith
  · have _hlt : i.val < j.val := (Finset.mem_filter.mp hjS).2.1
    exact ru_descent_from_yi H hcol hκ hαn hexp hug rowEmb pivEmb hdiag hlow j (not_le.mp hj_le)
termination_by u - i.val
decreasing_by have := j.isLt; omega

/-- **Direct Richardson--Urbanke Gap:** Every approximate lower triangulation of a small-set
    expanding check matrix has linear gap `g > κ·(α·n - 1) / max(D, 2) - 1`. -/
theorem richardson_urbanke_gap {m n D u g : ℕ} {κ α : ℝ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (hcol : ∀ j, colWt H j ≤ D)
    (hker : ∃ c : Fin n → ZMod 2, c ≠ 0 ∧ H.mulVec c = 0)
    (hκ : 0 < κ) (hαn : 1 ≤ α * (n : ℝ)) (hexp : WeaklyExpanding H κ (α * (n : ℝ)))
    (hug : u + g = m) (rowEmb : Fin u ↪ Fin m) (pivEmb : Fin u ↪ Fin n)
    (hdiag : ∀ i : Fin u, H (rowEmb i) (pivEmb i) = 1)
    (hlow : ∀ i j : Fin u, i < j → H (rowEmb i) (pivEmb j) = 0) :
    κ * (α * (n : ℝ) - 1) / (max D 2 : ℝ) - 1 < (g : ℝ) := by
  classical
  have hDpos : 1 ≤ D := by
    by_contra h0
    push Not at h0
    have hD0 : D = 0 := by omega
    have hnpos : 0 < n := by
      by_contra hn0; simp [Nat.eq_zero_of_not_pos hn0] at hαn; linarith
    let e0 : Fin n → ZMod 2 := Pi.single (M := fun _ => ZMod 2) ⟨0, hnpos⟩ 1
    have hne : e0 ≠ 0 := fun h => (one_ne_zero : (1 : ZMod 2) ≠ 0) (by
      have := congrFun h ⟨0, hnpos⟩; simp [e0] at this)
    have hwt1 : (wt e0 : ℝ) = 1 := by
      have hw : wt e0 = 1 := wt_pi_single _ (one_ne_zero : (1 : ZMod 2) ≠ 0)
      exact_mod_cast hw
    have hH0 : H = 0 := by
      ext r c
      by_contra hne'
      have hc : 1 ≤ colWt H c :=
        Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
      have := hcol c; omega
    have := hexp e0 hne (by linarith)
    rw [hH0, Matrix.zero_mulVec, wt_zero, Nat.cast_zero, hwt1, mul_one] at this
    linarith
  let P : Finset (Fin n) := Finset.univ.map pivEmb
  let J : Finset (Fin n) := Pᶜ
  let zvec : Fin n → (Fin n → ZMod 2) := fun j =>
    Pi.single j 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin u => H (rowEmb i) j ≠ 0),
      buildY H rowEmb pivEmb i
  have hz_syn : ∀ j r, H.mulVec (zvec j) (rowEmb r) = 0 := by
    intro j r
    simp only [zvec, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single_one,
      Matrix.mulVec_sum, Finset.sum_apply, buildY_syn H rowEmb pivEmb hdiag hlow]
    by_cases hH : H (rowEmb r) j = 0
    · have : ∑ i ∈ Finset.univ.filter (fun i : Fin u => H (rowEmb i) j ≠ 0),
          (if r = i then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => ite_eq_right fun hri => by
          subst hri; exact (Finset.mem_filter.mp hi).2 hH
      simp [hH, this]
    · have hmem : r ∈ Finset.univ.filter (fun i : Fin u => H (rowEmb i) j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩
      have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin u => H (rowEmb i) j ≠ 0),
          (if r = i then (1 : ZMod 2) else 0) = 1 := by simp [hmem]
      rw [hsum1]
      change H (rowEmb r) j + 1 = 0
      rw [zmod2_ne_zero_eq_one (H (rowEmb r) j) hH, zmod2_add_self]
  have hz_onJ : ∀ j ∈ J, ∀ j' ∈ J, zvec j j' = if j' = j then 1 else 0 := by
    intro j _ j' hj'
    have hnotp : ∀ a : Fin u, pivEmb a ≠ j' := fun a ha =>
      (Finset.mem_compl.mp hj') (ha ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a))
    simp only [zvec, Pi.add_apply, Finset.sum_apply,
      buildY_nonpiv H rowEmb pivEmb _ hnotp, Finset.sum_const_zero, add_zero, Pi.single_apply]
  have hmaxD : (0 : ℝ) < (max D 2 : ℝ) := by positivity
  -- Helper: any vector satisfying all U-rows has `wt (H * v) ≤ g`.
  have hgap_of_U : ∀ v : Fin n → ZMod 2,
      (∀ r : Fin u, H.mulVec v (rowEmb r) = 0) → (wt (H.mulVec v) : ℝ) ≤ (g : ℝ) := by
    intro v hv
    have := wt_mulVec_le_gap H hug rowEmb v
    have h0 : (Finset.univ.filter fun r : Fin u => H.mulVec v (rowEmb r) ≠ 0).card = 0 := by
      simp [hv]
    rw [h0, add_zero] at this
    exact_mod_cast this
  -- Uniqueness of U-extension: if `v` satisfies all U-rows and vanishes on `J`, then `v = 0`.
  have huniq : ∀ v : Fin n → ZMod 2,
      (∀ r : Fin u, H.mulVec v (rowEmb r) = 0) → (∀ j ∈ J, v j = 0) → v = 0 := by
    intro v hv hJ
    have hpiv_aux : ∀ k : ℕ, ∀ i : Fin u, i.val < k → v (pivEmb i) = 0 := by
      intro k
      induction k with
      | zero => intro i hi; omega
      | succ k ih =>
        intro i hi
        have h0 : ∑ c : Fin n, H (rowEmb i) c * v c = 0 := hv i
        rw [← Finset.sum_add_sum_compl P] at h0
        have hc0 : ∑ c ∈ Pᶜ, H (rowEmb i) c * v c = 0 :=
          Finset.sum_eq_zero fun c hc => by simp [hJ c hc]
        rw [hc0, add_zero] at h0
        have hP : ∑ a : Fin u, H (rowEmb i) (pivEmb a) * v (pivEmb a) = 0 := by
          simpa [P] using h0
        have hterm : ∀ a : Fin u, H (rowEmb i) (pivEmb a) * v (pivEmb a) =
            if a = i then v (pivEmb i) else 0 := by
          intro a
          by_cases hlt : a.val < i.val
          · rw [ih a (by omega)]; simp [ne_of_lt (show a < i from hlt)]
          · by_cases heq : a = i
            · subst heq; simp [hdiag a]
            · have hgt : i < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              simp [hlow i a hgt, heq]
        rw [Finset.sum_congr rfl (fun a _ => hterm a)] at hP
        simpa using hP
    ext c
    by_cases hc : c ∈ P
    · rcases Finset.mem_map.mp hc with ⟨a, _, rfl⟩
      exact hpiv_aux u a a.isLt
    · exact hJ c (Finset.mem_compl.mpr hc)
  rcases hker with ⟨c, hc_ne, hc_ker⟩
  have hc_wt : α * (n : ℝ) < (wt c : ℝ) := by
    by_contra hle
    have := hexp c hc_ne (not_lt.mp hle)
    rw [hc_ker, wt_zero, Nat.cast_zero] at this
    have hpos : (0 : ℝ) < (wt c : ℝ) := by
      have : 0 < wt c := Finset.card_pos.mpr (by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hc_ne; ext j
        have : j ∉ Finset.univ.filter (fun j => c j ≠ 0) := by simp [h]
        simpa using this)
      exact_mod_cast this
    linarith [mul_pos hκ hpos]
  let S_c : Finset (Fin n) := J.filter fun j => c j ≠ 0
  have hc_eq : c = ∑ j ∈ S_c, zvec j := by
    have hdiff_U : ∀ r : Fin u, H.mulVec (c + ∑ j ∈ S_c, zvec j) (rowEmb r) = 0 := by
      intro r
      rw [Matrix.mulVec_add, Pi.add_apply, hc_ker, Pi.zero_apply, zero_add,
        Matrix.mulVec_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ => hz_syn j r
    have hdiff_J : ∀ j' ∈ J, (c + ∑ j ∈ S_c, zvec j) j' = 0 := by
      intro j' hj'
      rw [Pi.add_apply, Finset.sum_apply,
        Finset.sum_congr rfl fun j hj => hz_onJ j (Finset.mem_filter.mp hj).1 j' hj']
      by_cases hcj : c j' = 0
      · simp [hcj]
      · simp [zmod2_ne_zero_eq_one _ hcj, hj', zmod2_add_self]
    have h0 := huniq _ hdiff_U hdiff_J
    ext j
    have := congrFun h0 j
    simp only [Pi.add_apply, Pi.zero_apply] at this
    have hadd := congrArg (· + (∑ k ∈ S_c, zvec k) j) this
    simp only [add_assoc, zmod2_add_self, add_zero, zero_add] at hadd
    exact hadd
  by_cases hcase : ∃ j ∈ S_c, α * (n : ℝ) < (wt (zvec j) : ℝ)
  · -- Case 2: descend from a heavy `z_j`.
    rcases hcase with ⟨j, _, hj_heavy⟩
    let Sj := Finset.univ.filter fun i : Fin u => H (rowEmb i) j ≠ 0
    have hwt_le : wt (zvec j) ≤ 1 + ∑ i ∈ Sj, wt (buildY H rowEmb pivEmb i) := by
      calc wt (zvec j) ≤ wt (Pi.single j (1 : ZMod 2)) + wt (∑ i ∈ Sj, buildY H rowEmb pivEmb i) :=
            wt_add_le _ _
        _ ≤ 1 + ∑ i ∈ Sj, wt (buildY H rowEmb pivEmb i) := by
            rw [wt_pi_single _ (one_ne_zero : (1 : ZMod 2) ≠ 0)]
            exact Nat.add_le_add_left (wt_sum_le _ _) 1
    have hScard : Sj.card ≤ D := by
      calc Sj.card ≤ (Finset.univ.filter fun r : Fin m => H r j ≠ 0).card := by
            refine Finset.card_le_card_of_injOn rowEmb ?_ ?_
            · intro i hi; simp [(Finset.mem_filter.mp hi).2]
            · intro _ _ _ _ h; exact rowEmb.injective h
        _ ≤ D := hcol j
    have hSne : Sj.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty, add_zero] at hwt_le
      have : (wt (zvec j) : ℝ) ≤ 1 := by exact_mod_cast hwt_le
      linarith
    obtain ⟨i0, hi0S, hi0max⟩ := Finset.exists_max_image Sj (fun i => wt (buildY H rowEmb pivEmb i)) hSne
    have hsum_le : ∑ i ∈ Sj, wt (buildY H rowEmb pivEmb i) ≤ D * wt (buildY H rowEmb pivEmb i0) := by
      calc ∑ i ∈ Sj, wt (buildY H rowEmb pivEmb i)
          ≤ ∑ _i ∈ Sj, wt (buildY H rowEmb pivEmb i0) := Finset.sum_le_sum hi0max
        _ = Sj.card * wt (buildY H rowEmb pivEmb i0) := by simp
        _ ≤ D * wt (buildY H rowEmb pivEmb i0) := Nat.mul_le_mul_right _ hScard
    have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
    have hlb0 : (α * (n : ℝ) - 1) / (D : ℝ) < (wt (buildY H rowEmb pivEmb i0) : ℝ) := by
      have hnat : (wt (zvec j) : ℝ) ≤ 1 + (D : ℝ) * (wt (buildY H rowEmb pivEmb i0) : ℝ) := by
        exact_mod_cast hwt_le.trans (Nat.add_le_add_left hsum_le 1)
      rw [div_lt_iff₀ hDR]; linarith
    have hex_i : ∃ i' : Fin u,
        (α * (n : ℝ) - 1) / (D : ℝ) < (wt (buildY H rowEmb pivEmb i') : ℝ) ∧
        (wt (buildY H rowEmb pivEmb i') : ℝ) ≤ α * (n : ℝ) ∧
        buildY H rowEmb pivEmb i' ≠ 0 := by
      by_cases hle0 : (wt (buildY H rowEmb pivEmb i0) : ℝ) ≤ α * (n : ℝ)
      · refine ⟨i0, hlb0, hle0, fun hz => ?_⟩
        rw [hz, wt_zero, Nat.cast_zero] at hlb0
        have : 0 ≤ (α * (n : ℝ) - 1) / (D : ℝ) := div_nonneg (by linarith) (le_of_lt hDR)
        linarith
      · exact ru_descent_from_yi H hcol hκ hαn hexp hug rowEmb pivEmb hdiag hlow i0 (not_le.mp hle0)
    rcases hex_i with ⟨i', hlb', hle', hne'⟩
    have hgap1 : wt (H.mulVec (buildY H rowEmb pivEmb i')) ≤ g + 1 := by
      have h := wt_mulVec_le_gap H hug rowEmb (buildY H rowEmb pivEmb i')
      have h1 : (Finset.univ.filter fun r : Fin u =>
          H.mulVec (buildY H rowEmb pivEmb i') (rowEmb r) ≠ 0).card ≤ 1 := by
        calc (Finset.univ.filter fun r : Fin u =>
              H.mulVec (buildY H rowEmb pivEmb i') (rowEmb r) ≠ 0).card
            ≤ ({i'} : Finset (Fin u)).card := by
              apply Finset.card_le_card; intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hr ⊢
              rw [buildY_syn H rowEmb pivEmb hdiag hlow] at hr
              by_contra hne; exact hr (ite_eq_right hne)
          _ = 1 := Finset.card_singleton _
      omega
    have hexp' : κ * (wt (buildY H rowEmb pivEmb i') : ℝ) ≤ (g : ℝ) + 1 :=
      (hexp _ hne' hle').trans (by exact_mod_cast hgap1)
    have hdiv_le : κ * (α * (n : ℝ) - 1) / (max D 2 : ℝ) ≤ κ * (α * (n : ℝ) - 1) / (D : ℝ) := by
      apply div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hκ) (by linarith)) hDR
      exact_mod_cast le_max_left D 2
    have hstrict : κ * (α * (n : ℝ) - 1) / (D : ℝ) < κ * (wt (buildY H rowEmb pivEmb i') : ℝ) := by
      rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left hlb' hκ
    linarith
  · -- Case 1: all `z_j` have weight `≤ α * n`.
    push Not at hcase
    have hfound : ∃ v : Fin n → ZMod 2,
        (∀ r : Fin u, H.mulVec v (rowEmb r) = 0) ∧
        α * (n : ℝ) / 2 < (wt v : ℝ) ∧ (wt v : ℝ) ≤ α * (n : ℝ) := by
      by_cases hmid : ∃ j ∈ S_c, α * (n : ℝ) / 2 < (wt (zvec j) : ℝ)
      · rcases hmid with ⟨j, hj, hjgt⟩
        exact ⟨zvec j, hz_syn j, hjgt, hcase j hj⟩
      · push Not at hmid
        -- Partial-sum induction on a list of elements of `S_c`.
        have hstep : ∀ (L : List (Fin n)), (∀ j ∈ L, j ∈ S_c) →
            α * (n : ℝ) / 2 < (wt ((L.map zvec).sum) : ℝ) →
            ∃ v : Fin n → ZMod 2,
              (∀ r : Fin u, H.mulVec v (rowEmb r) = 0) ∧
              α * (n : ℝ) / 2 < (wt v : ℝ) ∧ (wt v : ℝ) ≤ α * (n : ℝ) := by
          intro L
          induction L with
          | nil =>
            intro _ hgt; simp [wt_zero] at hgt; linarith
          | cons a rest ih =>
            intro hmem hgt
            by_cases hrest : α * (n : ℝ) / 2 < (wt ((rest.map zvec).sum) : ℝ)
            · exact ih (fun j hj => hmem j (List.mem_cons_of_mem _ hj)) hrest
            · push Not at hrest
              refine ⟨zvec a + (rest.map zvec).sum, ?_, ?_, ?_⟩
              · intro r
                rw [Matrix.mulVec_add, Pi.add_apply, hz_syn a r, zero_add]
                have hrest_syn : ∀ (M : List (Fin n)), (∀ j ∈ M, j ∈ S_c) →
                    H.mulVec ((M.map zvec).sum) (rowEmb r) = 0 := by
                  intro M
                  induction M with
                  | nil => intro _; simp
                  | cons b bs ihb =>
                    intro hM
                    simp only [List.map_cons, List.sum_cons, Matrix.mulVec_add, Pi.add_apply]
                    rw [hz_syn b r, zero_add]
                    exact ihb (fun j hj => hM j (List.mem_cons_of_mem b hj))
                exact hrest_syn rest (fun j hj => hmem j (List.mem_cons_of_mem a hj))
              · simpa [List.map_cons, List.sum_cons] using hgt
              · have hadd : (wt (zvec a + (rest.map zvec).sum) : ℝ) ≤
                    (wt (zvec a) : ℝ) + (wt ((rest.map zvec).sum) : ℝ) := by
                  exact_mod_cast wt_add_le _ _
                have ha_le : (wt (zvec a) : ℝ) ≤ α * (n : ℝ) / 2 :=
                  hmid a (hmem a (List.mem_cons_self ..))
                linarith
        apply hstep S_c.toList (fun j hj => Finset.mem_toList.mp hj)
        have hsum_eq : (S_c.toList.map zvec).sum = c := by
          rw [hc_eq]; simp
        rw [hsum_eq]; linarith
    rcases hfound with ⟨v, hv_U, hv_gt, hv_le⟩
    have hv_ne : v ≠ 0 := fun hz => by rw [hz, wt_zero, Nat.cast_zero] at hv_gt; linarith
    have hexp_v : κ * (wt v : ℝ) ≤ (g : ℝ) := (hexp v hv_ne hv_le).trans (hgap_of_U v hv_U)
    have hdiv_le : κ * (α * (n : ℝ) - 1) / (max D 2 : ℝ) ≤ κ * (α * (n : ℝ) / 2) := by
      rw [show κ * (α * (n : ℝ) / 2) = κ * (α * (n : ℝ)) / 2 by ring]
      calc κ * (α * (n : ℝ) - 1) / (max D 2 : ℝ)
          ≤ κ * (α * (n : ℝ) - 1) / 2 :=
            div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hκ) (by linarith)) (by norm_num)
              (by exact_mod_cast le_max_right D 2)
        _ ≤ κ * (α * (n : ℝ)) / 2 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hκ)
    have hstrict : κ * (α * (n : ℝ) / 2) < κ * (wt v : ℝ) :=
      mul_lt_mul_of_pos_left hv_gt hκ
    linarith

/-- **Theorem VI.2 (Cyclic-Feedback Collapse):** Every `w`-row-sparse invertible matrix over any field
    admits a cyclic-feedback inversion system of size `nnz B ≤ (w - 1) * N`. -/
theorem cyclic_feedback_collapse {K : Type*} [Field K] [DecidableEq K] {N w : ℕ}
    (P : Matrix (Fin N) (Fin N) K) (hP : IsUnit P.det) (hrow : ∀ i, rowWt P i ≤ w) :
    ∃ (σ : Equiv.Perm (Fin N)) (d : Fin N → K) (B : Matrix (Fin N) (Fin N) K),
      (∀ i, d i ≠ 0) ∧ (∀ i, rowWt B i ≤ w - 1) ∧ nnz B ≤ (w - 1) * N ∧
      (∀ x y : Fin N → K,
        P.mulVec y = x ↔ ∀ i, y (σ i) = d i * x i - B.mulVec (fun j => y (σ j)) i) := by
  have hdet_ne : Pᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hP.ne_zero
  have hex : ∃ σ : Equiv.Perm (Fin N), ∀ i : Fin N, P i (σ i) ≠ 0 := by
    by_contra h
    push Not at h
    apply hdet_ne
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rcases h σ with ⟨i, hi⟩
    have hprod : ∏ j : Fin N, Pᵀ (σ j) j = 0 := by
      have : ∏ j : Fin N, P j (σ j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      calc ∏ j : Fin N, Pᵀ (σ j) j = ∏ j : Fin N, P j (σ j) := by rfl
        _ = 0 := this
    rw [hprod, smul_zero]
  rcases hex with ⟨σ, hσ⟩
  let d : Fin N → K := fun i => (P i (σ i))⁻¹
  let B : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => if j = i then 0 else d i * P i (σ j)
  have hd_ne : ∀ i, d i ≠ 0 := fun i => inv_ne_zero (hσ i)
  have hBrow : ∀ i, rowWt B i ≤ w - 1 := by
    intro i
    let S_P := Finset.univ.filter fun j : Fin N => P i j ≠ 0
    have hmem_diag : σ i ∈ S_P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ i⟩
    have hsub : (Finset.univ.filter fun j : Fin N => B i j ≠ 0).card ≤ (S_P.erase (σ i)).card := by
      refine Finset.card_le_card_of_injOn σ ?_ σ.injective.injOn
      intro j hj
      have hBne : B i j ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      by_cases hji : j = i
      · exfalso; exact hBne (by show (if j = i then (0 : K) else d i * P i (σ j)) = 0; exact ite_eq_left hji)
      · have hprod : d i * P i (σ j) ≠ 0 := by
          rwa [show B i j = if j = i then (0 : K) else d i * P i (σ j) from rfl,
            ite_eq_right hji] at hBne
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun heq => hji (σ.injective heq),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hprod (by rw [h0, mul_zero])⟩⟩)
    calc rowWt B i ≤ (S_P.erase (σ i)).card := hsub
      _ = S_P.card - 1 := Finset.card_erase_of_mem hmem_diag
      _ ≤ w - 1 := Nat.sub_le_sub_right (hrow i) 1
  have hBnnz : nnz B ≤ (w - 1) * N := by
    rw [nnz_eq_sum_rowWt]
    calc ∑ i : Fin N, rowWt B i ≤ ∑ _i : Fin N, (w - 1) := Finset.sum_le_sum fun i _ => hBrow i
      _ = N * (w - 1) := by simp
      _ = (w - 1) * N := mul_comm _ _
  have heq_sys : ∀ x y : Fin N → K,
      P.mulVec y = x ↔ ∀ i, y (σ i) = d i * x i - B.mulVec (fun j => y (σ j)) i := by
    intro x y
    have hrow_eq : ∀ i, d i * (P.mulVec y i) = y (σ i) + B.mulVec (fun j => y (σ j)) i := by
      intro i
      change d i * (∑ j : Fin N, P i j * y j) =
        y (σ i) + ∑ j : Fin N, B i j * y (σ j)
      rw [← Equiv.sum_comp σ (fun j => P i j * y j), Finset.mul_sum]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag_t : d i * (P i (σ i) * y (σ i)) = y (σ i) := by
        rw [← mul_assoc, inv_mul_cancel₀ (hσ i), one_mul]
      rw [hdiag_t]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun j => B i j * y (σ j)) (Finset.mem_univ i)]
      simp only [B, Matrix.of_apply, ↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hj).1, mul_assoc]
    constructor
    · intro h i
      have hi := hrow_eq i
      rw [congrFun h i] at hi
      exact eq_sub_of_add_eq hi.symm
    · intro h
      ext i
      have hi := hrow_eq i
      have h' : y (σ i) + B.mulVec (fun j => y (σ j)) i = d i * x i := by
        rw [h i, sub_add_cancel]
      rw [h'] at hi
      exact mul_left_cancel₀ (hd_ne i) hi
  exact ⟨σ, d, B, hd_ne, hBrow, hBnnz, heq_sys⟩

end
end QLDPCEncodingBarriers
end

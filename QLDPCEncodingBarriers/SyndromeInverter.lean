module

public import QLDPCEncodingBarriers.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
set_option autoImplicit false

/-!
# Pillar 1: Syndrome-Inverter Density & Coordinate-Projection No-Go

Complete proofs of:
* `QLDPCEncodingBarriers.syndrome_inverter_dense` (Theorem III.2)
* `QLDPCEncodingBarriers.syndrome_inverter_heavy_cols` (Theorem III.3)
* `QLDPCEncodingBarriers.no_coord_proj_left_inverse` (Theorem III.4)
-/
@[expose] public section
namespace QLDPCEncodingBarriers
open Matrix
noncomputable section

/-- Weight of the zero vector is `0`. -/
lemma wt_zero {K I : Type*} [Zero K] [DecidableEq K] [Fintype I] :
    wt (0 : I → K) = 0 := by
  simp [wt]

/-- Weight of a single basis vector `Pi.single i a` (`a ≠ 0`) is `1`. -/
lemma wt_pi_single {K I : Type*} [Zero K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (i : I) {a : K} (ha : a ≠ 0) : wt (@Pi.single I (fun _ => K) _ _ i a) = 1 := by
  unfold wt
  have h : (Finset.univ.filter fun j : I => (@Pi.single I (fun _ => K) _ _ i a) j ≠ 0) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = i
    · subst hj; simp [ha]
    · simp [hj]
  rw [h, Finset.card_singleton]

/-- Subadditivity of Hamming weight. -/
lemma wt_add_le {K I : Type*} [AddZeroClass K] [DecidableEq K] [Fintype I] (u v : I → K) :
    wt (u + v) ≤ wt u + wt v := by
  classical
  calc (Finset.univ.filter fun i => u i + v i ≠ 0).card
      ≤ ((Finset.univ.filter fun i => u i ≠ 0) ∪ (Finset.univ.filter fun i => v i ≠ 0)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_contra h
        push Not at h
        exact hi (by simp [h.1, h.2])
    _ ≤ wt u + wt v := Finset.card_union_le _ _

/-- Subadditivity of Hamming weight over a `Finset.sum`. -/
lemma wt_sum_le {K I α : Type*} [AddCommMonoid K] [DecidableEq K] [Fintype I]
    (s : Finset α) (f : α → I → K) :
    wt (∑ a ∈ s, f a) ≤ ∑ a ∈ s, wt (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (wt_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- `nnz` equals the sum of row weights. -/
lemma nnz_eq_sum_rowWt {K : Type*} [Zero K] [DecidableEq K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    nnz A = ∑ i : Fin m, rowWt A i := by
  unfold nnz rowWt wt
  let mkEmb (i : Fin m) : Fin n ↪ Fin m × Fin n :=
    ⟨fun j => (i, j), fun _ _ heq => congrArg Prod.snd heq⟩
  have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin m)))
    (t := fun i => (Finset.univ.filter fun j : Fin n => A i j ≠ 0).map (mkEmb i))
    (by
      intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, mkEmb] at hp₁ hp₂
      rcases hp₁ with ⟨j₁, _, rfl⟩
      rcases hp₂ with ⟨j₂, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm)
  calc (Finset.univ.filter fun p : Fin m × Fin n => A p.1 p.2 ≠ 0).card
      = (Finset.univ.biUnion fun i : Fin m =>
          (Finset.univ.filter fun j : Fin n => A i j ≠ 0).map (mkEmb i)).card := by
        congr 1; ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, mkEmb]
        exact ⟨fun hij => ⟨i, j, hij, rfl⟩, fun ⟨a, b, hab, heq⟩ => by
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hab⟩
    _ = ∑ i : Fin m, ((Finset.univ.filter fun j : Fin n => A i j ≠ 0).map (mkEmb i)).card := h
    _ = ∑ i : Fin m, (Finset.univ.filter fun j : Fin n => A i j ≠ 0).card := by
        simp [Finset.card_map]

/-- `nnz` equals the sum of column weights. -/
lemma nnz_eq_sum_colWt {K : Type*} [Zero K] [DecidableEq K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    nnz A = ∑ j : Fin n, colWt A j := by
  have h := nnz_eq_sum_rowWt Aᵀ
  have hnnz : nnz A = nnz Aᵀ := by
    unfold nnz
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
  rw [hnnz, h]; rfl

/-- Over `ZMod 2`, `x ≠ 0 → x = 1`. -/
lemma zmod2_ne_zero_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

/-- Over `ZMod 2`, `x + x = 0`. -/
lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-- Common setup for Lemma III.1: `P = 1 + R * H` projects onto `ker H`, `I₀` has card `≥ K`,
    and each `P e_i` has weight `≤ 1 + ∑_{c : H c i ≠ 0} colWt R c`. -/
private lemma syndrome_proj_setup {m N : ℕ}
    (H : Matrix (Fin m) (Fin N) (ZMod 2))
    (SX : Submodule (ZMod 2) (Fin N → ZMod 2))
    (_hSX : SX ≤ LinearMap.ker H.mulVecLin)
    (R : Matrix (Fin N) (Fin m) (ZMod 2)) (hR : H * R * H = H)
    [DecidablePred fun i : Fin N => (1 + R * H).mulVec (Pi.single i 1) ∉ SX] :
    let P : Matrix (Fin N) (Fin N) (ZMod 2) := 1 + R * H
    let I0 : Finset (Fin N) := Finset.univ.filter fun i => P.mulVec (Pi.single i 1) ∉ SX
    (∀ v, P.mulVec v ∈ LinearMap.ker H.mulVecLin) ∧
    (Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) - Module.finrank (ZMod 2) SX ≤ I0.card) ∧
    (∀ i : Fin N, wt (P.mulVec (Pi.single i 1)) ≤
      1 + ∑ c ∈ Finset.univ.filter (fun c : Fin m => H c i ≠ 0), colWt R c) := by
  intro P I0
  have hHP : H * P = 0 := by
    change H * (1 + R * H) = 0
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hR]
    ext a b; exact zmod2_add_self (H a b)
  have hmem : ∀ v, P.mulVec v ∈ LinearMap.ker H.mulVecLin := by
    intro v
    change H.mulVec (P.mulVec v) = 0
    rw [Matrix.mulVec_mulVec, hHP, Matrix.zero_mulVec]
  have hfix : ∀ v ∈ LinearMap.ker H.mulVecLin, P.mulVec v = v := by
    intro v hv
    change (1 + R * H).mulVec v = v
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      show H.mulVec v = 0 from hv, Matrix.mulVec_zero, add_zero]
  have hcard : Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) -
      Module.finrank (ZMod 2) SX ≤ I0.card := by
    classical
    let f : ↥(LinearMap.ker H.mulVecLin) →ₗ[ZMod 2] ((Fin N → ZMod 2) ⧸ SX) :=
      SX.mkQ.comp (LinearMap.ker H.mulVecLin).subtype
    have hker : Module.finrank (ZMod 2) (LinearMap.ker f) ≤ Module.finrank (ZMod 2) SX := by
      let g : ↥(LinearMap.ker f) →ₗ[ZMod 2] ↥SX :=
        { toFun := fun x => ⟨x.1.1, by
            have hx : SX.mkQ x.1.1 = 0 := x.2
            exact (Submodule.Quotient.mk_eq_zero SX).mp hx⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact LinearMap.finrank_le_finrank_of_injective (f := g) (fun x y h => by
        have hval : x.1.1 = y.1.1 := congrArg (fun z : ↥SX => z.1) h
        exact Subtype.ext (Subtype.ext hval))
    let qimg : Fin N → (Fin N → ZMod 2) ⧸ SX := fun i => SX.mkQ (P.mulVec (Pi.single i 1))
    let imgSet : Finset ((Fin N → ZMod 2) ⧸ SX) := I0.image qimg
    have hrange : LinearMap.range f ≤ Submodule.span (ZMod 2) (imgSet : Set _) := by
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      have hdecomp : v = ∑ i : Fin N, v i • P.mulVec (Pi.single i 1) := by
        calc v = P.mulVec v := (hfix v hv).symm
          _ = P.mulVec (∑ i : Fin N, v i • Pi.single i (1 : ZMod 2)) := by
              congr 1; ext j; simp [Pi.single_apply]
          _ = ∑ i : Fin N, v i • P.mulVec (Pi.single i 1) := by
              simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
      change SX.mkQ v ∈ Submodule.span (ZMod 2) (imgSet : Set _)
      rw [hdecomp, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      by_cases hi : P.mulVec (Pi.single i 1) ∈ SX
      · rw [show SX.mkQ (P.mulVec (Pi.single i 1)) = 0 from
          (Submodule.Quotient.mk_eq_zero SX).mpr hi, smul_zero]
        exact Submodule.zero_mem _
      · have hi0 : i ∈ I0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        exact Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem qimg hi0)))
    have hrle : Module.finrank (ZMod 2) (LinearMap.range f) ≤ I0.card := by
      have h1 := finrank_span_le_card (R := ZMod 2) (imgSet : Set ((Fin N → ZMod 2) ⧸ SX))
      have h2 : (imgSet : Set ((Fin N → ZMod 2) ⧸ SX)).toFinset.card = imgSet.card := by simp
      exact (Submodule.finrank_mono hrange).trans
        (h1.trans ((le_of_eq h2).trans (Finset.card_image_le (f := qimg) (s := I0))))
    have hrr := LinearMap.finrank_range_add_finrank_ker f
    omega
  have hwt : ∀ i : Fin N, wt (P.mulVec (Pi.single i 1)) ≤
      1 + ∑ c ∈ Finset.univ.filter (fun c : Fin m => H c i ≠ 0), colWt R c := by
    intro i
    have hvec : P.mulVec (Pi.single i 1) =
        Pi.single i (1 : ZMod 2) +
          ∑ c ∈ Finset.univ.filter (fun c : Fin m => H c i ≠ 0), (fun r => R r c) := by
      ext r
      rw [show P.mulVec (Pi.single i 1) r =
        ((1 : Matrix (Fin N) (Fin N) (ZMod 2)) *ᵥ Pi.single i 1 + (R * H) *ᵥ Pi.single i 1) r by
        change ((1 + R * H) *ᵥ Pi.single i 1) r = _; rw [Matrix.add_mulVec]]
      rw [Matrix.one_mulVec, Pi.add_apply, Pi.add_apply, Finset.sum_apply]
      congr 1
      have hrhs : ((R * H) *ᵥ Pi.single i (1 : ZMod 2)) r = ∑ c : Fin m, R r c * H c i := by
        rw [Matrix.mulVec_single_one]; rfl
      rw [hrhs, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m => H c i ≠ 0)]
      have hzero : ∑ c ∈ Finset.univ.filter (fun c : Fin m => ¬ H c i ≠ 0), R r c * H c i = 0 :=
        Finset.sum_eq_zero fun c hc => by
          have h0 : H c i = 0 := by
            have := (Finset.mem_filter.mp hc).2; tauto
          rw [h0, mul_zero]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun c hc => by
        rw [zmod2_ne_zero_eq_one _ (Finset.mem_filter.mp hc).2, mul_one]
    rw [hvec]
    have hadd : wt (Pi.single i (1 : ZMod 2) +
          ∑ c ∈ Finset.univ.filter (fun c : Fin m => H c i ≠ 0), (fun r => R r c))
        ≤ wt (Pi.single i (1 : ZMod 2)) +
          wt (∑ c ∈ Finset.univ.filter (fun c : Fin m => H c i ≠ 0), (fun r => R r c)) := by
      unfold wt
      refine (Finset.card_le_card fun r hr => ?_).trans (Finset.card_union_le _ _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hr ⊢
      by_contra h
      push Not at h
      exact hr (by simp [Pi.add_apply, h.1, h.2])
    have hw1 : wt (Pi.single (M := fun _ => ZMod 2) i (1 : ZMod 2)) = 1 := by
      unfold wt
      have h : (Finset.univ.filter fun j : Fin N =>
          Pi.single (M := fun _ => ZMod 2) i (1 : ZMod 2) j ≠ 0) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [h, Finset.card_singleton]
    have hsum_wt : wt (∑ c ∈ Finset.univ.filter (fun c : Fin m => H c i ≠ 0), (fun r => R r c)) ≤
        ∑ c ∈ Finset.univ.filter (fun c : Fin m => H c i ≠ 0), colWt R c :=
      (wt_sum_le (Finset.univ.filter fun c : Fin m => H c i ≠ 0) (fun c r => R r c)).trans_eq
        (Finset.sum_congr rfl fun _ _ => rfl)
    omega
  exact ⟨hmem, hcard, hwt⟩

/-- **Theorem III.2:** Syndrome inverters of sparse checks are dense. -/
theorem syndrome_inverter_dense {m N : ℕ}
    (H : Matrix (Fin m) (Fin N) (ZMod 2))
    (SX : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hSX : SX ≤ LinearMap.ker H.mulVecLin) (w d : ℕ)
    (hrow : ∀ c, rowWt H c ≤ w)
    (hdist : ∀ x ∈ LinearMap.ker H.mulVecLin, x ∉ SX → d ≤ wt x)
    (R : Matrix (Fin N) (Fin m) (ZMod 2)) (hR : H * R * H = H) :
    (Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) -
      Module.finrank (ZMod 2) SX) * (d - 1) ≤ w * nnz R := by
  classical
  let P : Matrix (Fin N) (Fin N) (ZMod 2) := 1 + R * H
  let _ : DecidablePred fun i : Fin N => (1 + R * H).mulVec (Pi.single i 1) ∉ SX :=
    Classical.decPred _
  let I0 : Finset (Fin N) := Finset.univ.filter fun i => P.mulVec (Pi.single i 1) ∉ SX
  obtain ⟨hmem, hcard, hwt⟩ := syndrome_proj_setup H SX hSX R hR
  calc (Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) - Module.finrank (ZMod 2) SX) * (d - 1)
      ≤ I0.card * (d - 1) := Nat.mul_le_mul_right _ hcard
    _ = ∑ _i ∈ I0, (d - 1) := by simp
    _ ≤ ∑ i ∈ I0, (wt (P.mulVec (Pi.single i 1)) - 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hnot : P.mulVec (Pi.single i 1) ∉ SX := (Finset.mem_filter.mp hi).2
        exact Nat.sub_le_sub_right (hdist _ (hmem _) hnot) 1
    _ ≤ ∑ i ∈ I0, ∑ c ∈ Finset.univ.filter (fun c : Fin m => H c i ≠ 0), colWt R c := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Nat.sub_le_iff_le_add'.mpr (hwt i)
    _ = ∑ i ∈ I0, ∑ c : Fin m, (if H c i ≠ 0 then colWt R c else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
    _ = ∑ c : Fin m, ∑ i ∈ I0, (if H c i ≠ 0 then colWt R c else 0) := Finset.sum_comm
    _ = ∑ c : Fin m, (I0.filter fun i => H c i ≠ 0).card * colWt R c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ c : Fin m, w * colWt R c := by
        refine Finset.sum_le_sum fun c _ => Nat.mul_le_mul_right _ ?_
        calc (I0.filter fun i => H c i ≠ 0).card
            ≤ (Finset.univ.filter fun i : Fin N => H c i ≠ 0).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
          _ ≤ w := hrow c
    _ = w * ∑ c : Fin m, colWt R c := (Finset.mul_sum _ _ _).symm
    _ = w * nnz R := by rw [nnz_eq_sum_colWt]

/-- **Theorem III.3:** Column-weight concentration of syndrome inverters. -/
theorem syndrome_inverter_heavy_cols {m N : ℕ}
    (H : Matrix (Fin m) (Fin N) (ZMod 2))
    (SX : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hSX : SX ≤ LinearMap.ker H.mulVecLin) (w q d : ℕ)
    (hrow : ∀ c, rowWt H c ≤ w) (hcol : ∀ i, colWt H i ≤ q) (hq : 1 ≤ q) (hd : 2 ≤ d)
    (hdist : ∀ x ∈ LinearMap.ker H.mulVecLin, x ∉ SX → d ≤ wt x)
    (R : Matrix (Fin N) (Fin m) (ZMod 2)) (hR : H * R * H = H) :
    Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) - Module.finrank (ZMod 2) SX ≤
      w * (Finset.univ.filter fun c : Fin m => (d - 1 + q - 1) / q ≤ colWt R c).card := by
  classical
  let P : Matrix (Fin N) (Fin N) (ZMod 2) := 1 + R * H
  let _ : DecidablePred fun i : Fin N => (1 + R * H).mulVec (Pi.single i 1) ∉ SX :=
    Classical.decPred _
  let I0 : Finset (Fin N) := Finset.univ.filter fun i => P.mulVec (Pi.single i 1) ∉ SX
  let t : ℕ := (d - 1 + q - 1) / q
  let Heavy : Finset (Fin m) := Finset.univ.filter fun c => t ≤ colWt R c
  let U : Finset (Fin N) := Heavy.biUnion fun c => Finset.univ.filter fun i => H c i ≠ 0
  obtain ⟨hmem, hcard, hwt⟩ := syndrome_proj_setup H SX hSX R hR
  have hqt : 1 + q * (t - 1) < d := by
    have ht_pos : 1 ≤ t := by
      show 1 ≤ (d - 1 + q - 1) / q
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    have hmul : q * (t - 1) < d - 1 := by
      have hdiv : t * q ≤ d - 1 + q - 1 := Nat.div_mul_le_self (d - 1 + q - 1) q
      have hstep : (t - 1) * q + q = t * q := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht_pos]
      rw [mul_comm q (t - 1)]
      omega
    omega
  have hsub : I0 ⊆ U := by
    intro i hi
    by_contra hiU
    have hnot : P.mulVec (Pi.single i 1) ∉ SX := (Finset.mem_filter.mp hi).2
    have hlow : d ≤ wt (P.mulVec (Pi.single i 1)) := hdist _ (hmem _) hnot
    have hup : wt (P.mulVec (Pi.single i 1)) ≤ 1 + q * (t - 1) := by
      calc wt (P.mulVec (Pi.single i 1))
          ≤ 1 + ∑ c ∈ Finset.univ.filter (fun c : Fin m => H c i ≠ 0), colWt R c := hwt i
        _ ≤ 1 + ∑ _c ∈ Finset.univ.filter (fun c : Fin m => H c i ≠ 0), (t - 1) := by
            gcongr with c hc
            have hci : H c i ≠ 0 := (Finset.mem_filter.mp hc).2
            have hcH : c ∉ Heavy := fun hmemH =>
              hiU (Finset.mem_biUnion.mpr ⟨c, hmemH, by simp [hci]⟩)
            have : colWt R c < t := by simpa [Heavy] using hcH
            omega
        _ = 1 + (Finset.univ.filter (fun c : Fin m => H c i ≠ 0)).card * (t - 1) := by simp
        _ ≤ 1 + q * (t - 1) := by
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hcol i)) 1
    omega
  calc Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) - Module.finrank (ZMod 2) SX
      ≤ I0.card := hcard
    _ ≤ U.card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ Heavy, (Finset.univ.filter fun i : Fin N => H c i ≠ 0).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Heavy, w := Finset.sum_le_sum fun c _ => hrow c
    _ = Heavy.card * w := by simp
    _ = w * Heavy.card := mul_comm _ _

/-- **CSS Dual Factorization Thm. 2:** Non-existence of coordinate-projection left-inverses. -/
theorem no_coord_proj_left_inverse {mX mZ N rX k : ℕ}
    (HX : Matrix (Fin mX) (Fin N) (ZMod 2)) (HZ : Matrix (Fin mZ) (Fin N) (ZMod 2))
    (ES : Matrix (Fin N) (Fin rX) (ZMod 2)) (EL : Matrix (Fin N) (Fin k) (ZMod 2))
    (hES : LinearMap.range ES.mulVecLin = LinearMap.range HXᵀ.mulVecLin)
    (hEL : ∀ j, HZ.mulVec (fun i => EL i j) = 0)
    (dZ : ℕ) (hdZ_def : ∀ z, HX.mulVec z = 0 → z ∉ LinearMap.range HZᵀ.mulVecLin → dZ ≤ wt z) :
    (∀ (DS : Matrix (Fin rX) (Fin N) (ZMod 2)) (DL : Matrix (Fin k) (Fin N) (ZMod 2)),
      DS * ES = 1 → DS * EL = 0 → DL * ES = 0 → DL * EL = 1 →
      ∀ u : Fin k → ZMod 2, u ≠ 0 →
        let z := DLᵀ.mulVec u
        HX.mulVec z = 0 ∧ z ∉ LinearMap.range HZᵀ.mulVecLin ∧ dZ ≤ wt z) ∧
    (1 ≤ k → 2 ≤ dZ →
      ∀ J : Fin (rX + k) ↪ Fin N, projMat J * Matrix.of (fun (i : Fin N) (j : Fin (rX + k)) =>
        Fin.addCases (motive := fun _ => ZMod 2) (fun a => ES i a) (fun b => EL i b) j) ≠ 1) := by
  have hpart1 : ∀ (DS : Matrix (Fin rX) (Fin N) (ZMod 2)) (DL : Matrix (Fin k) (Fin N) (ZMod 2)),
      DS * ES = 1 → DS * EL = 0 → DL * ES = 0 → DL * EL = 1 →
      ∀ u : Fin k → ZMod 2, u ≠ 0 →
        let z := DLᵀ.mulVec u
        HX.mulVec z = 0 ∧ z ∉ LinearMap.range HZᵀ.mulVecLin ∧ dZ ≤ wt z := by
    intro DS DL _ _ hDL_ES hDL_EL u hu
    dsimp only
    have hker : HX.mulVec (DLᵀ.mulVec u) = 0 := by
      ext r
      have hrow_in : HX r ∈ LinearMap.range HXᵀ.mulVecLin := by
        refine ⟨Pi.single r 1, ?_⟩
        ext i; simp
      rw [← hES] at hrow_in
      rcases hrow_in with ⟨v, hv⟩
      change dotProduct (HX r) (DLᵀ.mulVec u) = 0
      rw [show HX r = ES.mulVec v from hv.symm]
      calc dotProduct (ES.mulVec v) (DLᵀ.mulVec u)
          = dotProduct (DL.mulVec (ES.mulVec v)) u := by
            simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm]
            exact Finset.sum_comm
        _ = dotProduct ((DL * ES).mulVec v) u := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hDL_ES, Matrix.zero_mulVec, zero_dotProduct]
    have hnot : DLᵀ.mulVec u ∉ LinearMap.range HZᵀ.mulVecLin := by
      rintro ⟨w, hw⟩
      have hHZ_EL : HZ * EL = 0 := by
        ext a b
        have := congrFun (hEL b) a
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
      have h1 : ELᵀ.mulVec (DLᵀ.mulVec u) = u := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hDL_EL,
          Matrix.transpose_one, Matrix.one_mulVec]
      have h2 : ELᵀ.mulVec (HZᵀ.mulVec w) = 0 := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hHZ_EL,
          Matrix.transpose_zero, Matrix.zero_mulVec]
      change HZᵀ.mulVec w = DLᵀ.mulVec u at hw
      exact hu (by rw [← h1, ← hw, h2])
    exact ⟨hker, hnot, hdZ_def _ hker hnot⟩
  refine ⟨hpart1, ?_⟩
  intro hk hdZ J hinv
  let DS : Matrix (Fin rX) (Fin N) (ZMod 2) :=
    Matrix.of fun i j => projMat J (Fin.castAdd k i) j
  let DL : Matrix (Fin k) (Fin N) (ZMod 2) :=
    Matrix.of fun i j => projMat J (Fin.natAdd rX i) j
  have hentry : ∀ (p q : Fin (rX + k)),
      (projMat J * Matrix.of (fun (i : Fin N) (j : Fin (rX + k)) =>
        Fin.addCases (motive := fun _ => ZMod 2) (fun a => ES i a) (fun b => EL i b) j)) p q =
        (1 : Matrix (Fin (rX + k)) (Fin (rX + k)) (ZMod 2)) p q :=
    fun p q => congrFun (congrFun hinv p) q
  have h1 : DS * ES = 1 := by
    ext i j
    have := hentry (Fin.castAdd k i) (Fin.castAdd k j)
    simpa [DS, Matrix.mul_apply, Matrix.one_apply] using this
  have h2 : DS * EL = 0 := by
    ext i j
    have := hentry (Fin.castAdd k i) (Fin.natAdd rX j)
    have hne : Fin.castAdd k i ≠ Fin.natAdd rX j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simpa [DS, Matrix.mul_apply, Matrix.one_apply, hne] using this
  have h3 : DL * ES = 0 := by
    ext i j
    have := hentry (Fin.natAdd rX i) (Fin.castAdd k j)
    have hne : Fin.natAdd rX i ≠ Fin.castAdd k j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simpa [DL, Matrix.mul_apply, Matrix.one_apply, hne] using this
  have h4 : DL * EL = 1 := by
    ext i j
    have := hentry (Fin.natAdd rX i) (Fin.natAdd rX j)
    simpa [DL, Matrix.mul_apply, Matrix.one_apply] using this
  let i0 : Fin k := ⟨0, hk⟩
  let u : Fin k → ZMod 2 := Pi.single i0 1
  have hu : u ≠ 0 := fun h => (one_ne_zero : (1 : ZMod 2) ≠ 0) (by
    have h0 := congrFun h i0
    simp only [u, Pi.zero_apply, Pi.single_eq_same] at h0
    exact h0)
  have hlb := (hpart1 DS DL h1 h2 h3 h4 u hu).2.2
  have hz : DLᵀ.mulVec u = Pi.single (M := fun _ => ZMod 2) (J (Fin.natAdd rX i0)) (1 : ZMod 2) := by
    ext j
    change ∑ a : Fin k, projMat J (Fin.natAdd rX a) j * Pi.single (M := fun _ => ZMod 2) i0 (1 : ZMod 2) a = _
    simp [projMat, Pi.single_apply]
  have hw1 : wt (Pi.single (M := fun _ => ZMod 2) (J (Fin.natAdd rX i0)) (1 : ZMod 2)) = 1 := by
    unfold wt
    have h : (Finset.univ.filter fun j : Fin N =>
        Pi.single (M := fun _ => ZMod 2) (J (Fin.natAdd rX i0)) (1 : ZMod 2) j ≠ 0) = {J (Fin.natAdd rX i0)} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hj : j = J (Fin.natAdd rX i0)
      · subst hj; simp
      · simp [hj]
    rw [h, Finset.card_singleton]
  rw [hz, hw1] at hlb
  omega

end
end QLDPCEncodingBarriers
end

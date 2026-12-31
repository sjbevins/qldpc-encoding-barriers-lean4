module

public import QLDPCEncodingBarriers.Defs
public import QLDPCEncodingBarriers.SyndromeInverter
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.TensorProduct.Basic
set_option autoImplicit false

/-!
# Pillar 3: Cancellation Lemma & Accumulate Layer Barrier

Complete proofs of:
* `QLDPCEncodingBarriers.cancellation_lemma` (Lemma V.1)
* `QLDPCEncodingBarriers.accumulate_layer_bound` (Theorem V.5)
-/
@[expose] public section
namespace QLDPCEncodingBarriers
open Matrix TensorProduct
noncomputable section

/-! ## Extension by Zero & Cancellation Lemma -/

private lemma extZero_apply_eq {b n : ℕ} (e : Fin b ↪ Fin n) (y : Fin b → ZMod 2) (i : Fin b) :
    extZero e y (e i) = y i :=
  e.injective.extend_apply y 0 i

private lemma extZero_apply_not_mem {b n : ℕ} (e : Fin b ↪ Fin n) (y : Fin b → ZMod 2)
    {j : Fin n} (hj : j ∉ Set.range e) : extZero e y j = 0 :=
  Function.extend_apply' y (0 : Fin n → ZMod 2) j hj

private lemma wt_extZero {b n : ℕ} (e : Fin b ↪ Fin n) (y : Fin b → ZMod 2) :
    wt (extZero e y) = wt y := by
  unfold wt
  refine Finset.card_bij (fun j hj => Classical.choose (show j ∈ Set.range e by
    by_contra hn; exact (Finset.mem_filter.mp hj).2 (extZero_apply_not_mem e y hn))) ?_ ?_ ?_
  · intro j hj
    have hspec := Classical.choose_spec (show j ∈ Set.range e by
      by_contra hn; exact (Finset.mem_filter.mp hj).2 (extZero_apply_not_mem e y hn))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← extZero_apply_eq e y, hspec]
    exact (Finset.mem_filter.mp hj).2
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Classical.choose_spec (show j₁ ∈ Set.range e by
      by_contra hn; exact (Finset.mem_filter.mp hj₁).2 (extZero_apply_not_mem e y hn))
    have h2 := Classical.choose_spec (show j₂ ∈ Set.range e by
      by_contra hn; exact (Finset.mem_filter.mp hj₂).2 (extZero_apply_not_mem e y hn))
    rw [← h1, heq, h2]
  · intro i hi
    refine ⟨e i, by simp [extZero_apply_eq, (Finset.mem_filter.mp hi).2], ?_⟩
    exact e.injective (Classical.choose_spec (show e i ∈ Set.range e from ⟨i, rfl⟩))

private lemma mulVec_extZero {m n b : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : Fin b ↪ Fin n) (y : Fin b → ZMod 2) :
    A.mulVec (extZero e y) = (A.submatrix id e).mulVec y := by
  ext r
  change ∑ j : Fin n, A r j * extZero e y j = ∑ i : Fin b, A r (e i) * y i
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [extZero_apply_eq]
  · intro j _ hj
    have : j ∉ Set.range e := by
      rintro ⟨i, rfl⟩; exact hj (Finset.mem_map_of_mem e (Finset.mem_univ i))
    simp [extZero_apply_not_mem e y this]

/-- Generalized-index version of `WeaklyExpanding`. -/
private def WeakExpGen {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β (ZMod 2)) (κ σ : ℝ) : Prop :=
  ∀ x : β → ZMod 2, x ≠ 0 → (wt x : ℝ) ≤ σ → κ * (wt x : ℝ) ≤ (wt (A.mulVec x) : ℝ)

/-- **Cancellation Lemma (Lemma V.1).** -/
theorem cancellation_lemma {m n b : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (κ σ : ℝ) (hA : WeaklyExpanding A κ σ)
    (e : Fin b ↪ Fin n) (F : Matrix (Fin m) (Fin b) (ZMod 2))
    (T : Matrix (Fin b) (Fin b) (ZMod 2)) (hT : IsUnit T.det)
    (hM : A.submatrix id e = F * T) (y : Fin b → ZMod 2) (hy : y ≠ 0) :
    σ < (wt (T⁻¹.mulVec y) : ℝ) ∨ κ * (wt (T⁻¹.mulVec y) : ℝ) ≤ (wt (F.mulVec y) : ℝ) := by
  let x := extZero e (T⁻¹.mulVec y)
  have hx_wt : wt x = wt (T⁻¹.mulVec y) := wt_extZero e _
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hy
    have hinv0 : T⁻¹.mulVec y = 0 := by
      ext i; have := congrFun hx0 (e i); simpa [x, extZero_apply_eq] using this
    calc y = (T * T⁻¹).mulVec y := by rw [Matrix.mul_nonsing_inv T hT, Matrix.one_mulVec]
      _ = T.mulVec (T⁻¹.mulVec y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hinv0, Matrix.mulVec_zero]
  have hAx : A.mulVec x = F.mulVec y := by
    rw [mulVec_extZero, hM, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv T hT, Matrix.mul_one]
  by_cases hle : (wt (T⁻¹.mulVec y) : ℝ) ≤ σ
  · right
    have := hA x hx_ne (by simpa [hx_wt] using hle)
    simpa [hx_wt, hAx] using this
  · left; exact not_le.mp hle

/-! ## Monomial Algebras & Frobenius Witnesses (Lemma V.3) -/

private def bwt {R : Type} [CommRing R] [Algebra (ZMod 2) R] (S : MonomialAlg R) (a : R) : ℕ :=
  letI := S.fin; letI := S.dec
  (S.basis.repr a).support.card

private lemma bwt_eq_wt {R : Type} [CommRing R] [Algebra (ZMod 2) R] (S : MonomialAlg R) (a : R) :
    letI := S.fin; letI := S.dec
    bwt S a = wt (fun i => S.basis.repr a i) := by
  let := S.fin; let := S.dec
  unfold bwt wt; congr 1; ext i; simp [Finsupp.mem_support_iff]

private lemma bwt_add_le {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (S : MonomialAlg R) (a b : R) : bwt S (a + b) ≤ bwt S a + bwt S b := by
  let := S.fin; let := S.dec
  rw [bwt_eq_wt, bwt_eq_wt, bwt_eq_wt]
  have : (fun i => S.basis.repr (a + b) i) =
      (fun i => S.basis.repr a i) + (fun i => S.basis.repr b i) := by ext i; simp
  rw [this]; exact wt_add_le _ _

private lemma bwt_sum_le {R α : Type} [CommRing R] [Algebra (ZMod 2) R]
    (S : MonomialAlg R) (s : Finset α) (f : α → R) :
    bwt S (∑ a ∈ s, f a) ≤ ∑ a ∈ s, bwt S (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let := S.fin; let := S.dec
    simp [bwt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (bwt_add_le S _ _).trans (Nat.add_le_add_left ih _)

private lemma bwt_basis_le_one {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (S : MonomialAlg R) (i : S.ι) : bwt S (S.basis i) ≤ 1 := by
  let := S.fin; let := S.dec
  rw [bwt_eq_wt]
  have heq : (fun j => S.basis.repr (S.basis i) j) = Pi.single i 1 := by
    ext j; rw [S.basis.repr_self]; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [heq, wt_pi_single i one_ne_zero]

private lemma bwt_one_le {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (S : MonomialAlg R) : bwt S 1 ≤ 1 := by
  rcases S.one_mem with ⟨i, hi⟩; rw [← hi]; exact bwt_basis_le_one S i

private lemma repr_sum_support {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (S : MonomialAlg R) (x : R) :
    letI := S.fin; letI := S.dec
    x = ∑ i ∈ (S.basis.repr x).support, S.basis i := by
  let := S.fin; let := S.dec
  have h1 : x = ∑ i ∈ (S.basis.repr x).support, S.basis.repr x i • S.basis i := by
    conv_lhs => rw [← S.basis.sum_repr x]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      change S.basis.repr x i • S.basis i = 0
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]).symm
  exact h1.trans (Finset.sum_congr rfl fun i hi => by
    rw [zmod2_ne_zero_eq_one _ (Finsupp.mem_support_iff.mp hi), one_smul])

private lemma repr_sum_smul_support {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (S : MonomialAlg R) (x : R) :
    letI := S.fin; letI := S.dec
    x = ∑ i ∈ (S.basis.repr x).support, S.basis.repr x i • S.basis i := by
  let := S.fin; let := S.dec
  conv_lhs => rw [← S.basis.sum_repr x]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    change S.basis.repr x i • S.basis i = 0
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]).symm

private lemma finsupp_sum_apply_eq {α β R : Type*} [AddCommMonoid R]
    (s : Finset α) (f : α → β →₀ R) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b :=
  map_sum (Finsupp.applyAddHom b) f s

private lemma bwt_mul_le {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (S : MonomialAlg R) (x y : R) : bwt S (x * y) ≤ bwt S x * bwt S y := by
  let := S.fin; let := S.dec
  have hx := repr_sum_support S x
  have hy := repr_sum_support S y
  conv_lhs => rw [hx, hy, Finset.sum_mul]
  calc bwt S (∑ i ∈ (S.basis.repr x).support, S.basis i * ∑ j ∈ (S.basis.repr y).support, S.basis j)
      ≤ ∑ i ∈ (S.basis.repr x).support, bwt S (S.basis i * ∑ j ∈ (S.basis.repr y).support, S.basis j) :=
        bwt_sum_le S _ _
    _ ≤ ∑ i ∈ (S.basis.repr x).support, ∑ j ∈ (S.basis.repr y).support, bwt S (S.basis i * S.basis j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]; exact bwt_sum_le S _ _
    _ ≤ ∑ _i ∈ (S.basis.repr x).support, ∑ _j ∈ (S.basis.repr y).support, 1 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rcases S.mul_mem i j with h0 | ⟨k, hk⟩
        · rw [h0]; simp [bwt]
        · rw [hk]; exact bwt_basis_le_one S k
    _ = bwt S x * bwt S y := by simp [bwt]

private lemma add_sq_char2 {R : Type} [CommRing R] [Algebra (ZMod 2) R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : R) = 0 := by
    have h : algebraMap (ZMod 2) R (2 : ZMod 2) = 2 := map_ofNat (algebraMap (ZMod 2) R) 2
    rw [show (2 : ZMod 2) = 0 by decide, map_zero] at h
    exact h.symm
  calc (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2]; ring

private lemma sum_pow_two_pow_char2 {R α : Type} [CommRing R] [Algebra (ZMod 2) R]
    (s : Finset α) (f : α → R) (t : ℕ) :
    (∑ a ∈ s, f a) ^ (2 ^ t) = ∑ a ∈ s, (f a) ^ (2 ^ t) := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_mul, ih]
    clear ih
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ihs =>
      rw [Finset.sum_insert ha, add_sq_char2, ihs, Finset.sum_insert ha]
      simp_rw [← pow_mul]

private lemma basis_pow_mem {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (S : MonomialAlg R) (i : S.ι) (n : ℕ) :
    S.basis i ^ n = 0 ∨ ∃ k : S.ι, S.basis i ^ n = S.basis k := by
  induction n with
  | zero =>
    right; rcases S.one_mem with ⟨k, hk⟩; exact ⟨k, by rw [pow_zero, hk]⟩
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h0 | ⟨k, hk⟩
    · left; simp [h0]
    · rw [hk]; exact S.mul_mem k i

private lemma bwt_frob_le {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (S : MonomialAlg R) (a : R) (t : ℕ) : bwt S (a ^ (2 ^ t)) ≤ bwt S a := by
  let := S.fin; let := S.dec
  have ha := repr_sum_support S a
  conv_lhs => rw [ha, sum_pow_two_pow_char2]
  calc bwt S (∑ i ∈ (S.basis.repr a).support, S.basis i ^ (2 ^ t))
      ≤ ∑ i ∈ (S.basis.repr a).support, bwt S (S.basis i ^ (2 ^ t)) := bwt_sum_le S _ _
    _ ≤ ∑ _i ∈ (S.basis.repr a).support, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases basis_pow_mem S i (2 ^ t) with h0 | ⟨k, hk⟩
        · rw [h0]; simp [bwt]
        · rw [hk]; exact bwt_basis_le_one S k
    _ = bwt S a := by simp [bwt]

private lemma frob_witness_step {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (S : MonomialAlg R) (f : R) (t : ℕ) :
    let g := fun s => f ^ (2 ^ s - 1)
    bwt S (g t * f) ≤ bwt S f ∧ (1 ≤ t → bwt S (g t) ≤ bwt S f * bwt S (g (t - 1))) := by
  intro g
  constructor
  · have heq : g t * f = f ^ (2 ^ t) := by
      dsimp only [g]; rw [← pow_succ]; congr 1
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; omega
    rw [heq]; exact bwt_frob_le S f t
  · intro ht
    have heq : g t = f ^ (2 ^ (t - 1)) * g (t - 1) := by
      dsimp only [g]; rw [← pow_add]; congr 1
      have h1 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
      have h2 : 2 ^ t = 2 ^ (t - 1) + 2 ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega]
        rw [pow_succ]; omega
      omega
    rw [heq]
    exact (bwt_mul_le S _ _).trans (Nat.mul_le_mul_right _ (bwt_frob_le S f (t - 1)))

/-- Construct the tensor-product monomial algebra `S₁ ⊗ S₂`. -/
private def tensorMonomialAlg {R₁ R₂ : Type}
    [CommRing R₁] [Algebra (ZMod 2) R₁] [CommRing R₂] [Algebra (ZMod 2) R₂]
    (S₁ : MonomialAlg R₁) (S₂ : MonomialAlg R₂) : MonomialAlg (R₁ ⊗[ZMod 2] R₂) :=
  letI := S₁.fin; letI := S₁.dec; letI := S₂.fin; letI := S₂.dec
  { ι := S₁.ι × S₂.ι
    fin := inferInstance
    dec := inferInstance
    basis := S₁.basis.tensorProduct S₂.basis
    one_mem := by
      rcases S₁.one_mem with ⟨i₁, h1⟩; rcases S₂.one_mem with ⟨i₂, h2⟩
      exact ⟨(i₁, i₂), by simp [Module.Basis.tensorProduct_apply, h1, h2, Algebra.TensorProduct.one_def]⟩
    mul_mem := by
      rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Module.Basis.tensorProduct_apply, Algebra.TensorProduct.tmul_mul_tmul]
      rcases S₁.mul_mem i₁ j₁ with h1 | ⟨k₁, h1⟩
      · left; simp [h1]
      · rcases S₂.mul_mem i₂ j₂ with h2 | ⟨k₂, h2⟩
        · left; simp [h2]
        · right; exact ⟨(k₁, k₂), by simp [h1, h2]⟩ }

private lemma tensorMonomialAlg_basis_apply {R₁ R₂ : Type}
    [CommRing R₁] [Algebra (ZMod 2) R₁] [CommRing R₂] [Algebra (ZMod 2) R₂]
    (S₁ : MonomialAlg R₁) (S₂ : MonomialAlg R₂) (p : S₁.ι × S₂.ι) :
    (tensorMonomialAlg S₁ S₂).basis p = S₁.basis p.1 ⊗ₜ[ZMod 2] S₂.basis p.2 := by
  let := S₁.fin; let := S₁.dec; let := S₂.fin; let := S₂.dec
  exact Module.Basis.tensorProduct_apply S₁.basis S₂.basis p.1 p.2

/-- Lemma V.4: For any mixed-type commutative-monomial block on a weakly `(κ, σ)`-expanding
    matrix with `σ ≥ max 1 (w^3 / κ^2)`, `κ ≤ 1` and every inverse column has weight `≤ 1 / κ`. -/
private lemma sparse_last_inverse_block {α β : Type}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β (ZMod 2)) (col : α ↪ β)
    {κ σ : ℝ} {w : ℕ} (hw : 1 ≤ w) (hκ : 0 < κ) (hσ : max 1 ((w : ℝ) ^ 3 / κ ^ 2) ≤ σ)
    (hA : ∀ x : β → ZMod 2, (∀ j, j ∉ Set.range col → x j = 0) →
      x ≠ 0 → (wt x : ℝ) ≤ σ → κ * (wt x : ℝ) ≤ (wt (A.mulVec x) : ℝ))
    (hT : IsCommMonomialMat (A.submatrix id col) w)
    (hne_α : Nonempty α) :
    κ ≤ 1 ∧ ∀ i : α, ∃ v : α → ZMod 2,
      (A.submatrix id col).mulVec v = Pi.single i 1 ∧ (wt v : ℝ) ≤ 1 / κ := by
  let M : Matrix α α (ZMod 2) := A.submatrix id col
  rcases hT with ⟨γ, hfinγ, hdecγ, blk, hblk0, hblocks⟩
  let := hfinγ; let := hdecγ
  -- Prove per-block statement: for every nonempty block `b`, `κ ≤ 1` and `|T_b⁻¹ e_i| ≤ 1/κ`.
  have hper_blk : ∀ b : γ, Nonempty {r : α // blk r = b} →
      κ ≤ 1 ∧ ∀ (r : {r : α // blk r = b}),
        ∃ v : {r : α // blk r = b} → ZMod 2,
          (M.toSquareBlock blk b).mulVec v = Pi.single r 1 ∧ (wt v : ℝ) ≤ 1 / κ := by
    intro b hneb
    let Tb := M.toSquareBlock blk b
    rcases hblocks b hneb with
      ⟨R₁, R₂, hcr1, ha1, hcr2, ha2, S₁, S₂, f, φ, ψ, hI, hII, hwf, hrep⟩
    let := hcr1; let := ha1; let := hcr2; let := ha2
    let := S₁.fin; let := S₁.dec; let := S₂.fin; let := S₂.dec
    let S := tensorMonomialAlg S₁ S₂
    let B := S.basis
    let : Fintype S.ι := S.fin
    let : DecidableEq S.ι := S.dec
    -- Embedding of elements `y : R₁ ⊗ R₂` into `β → ZMod 2` via `ψ` and `col`.
    let emb : (R₁ ⊗[ZMod 2] R₂) → (β → ZMod 2) := fun y =>
      Function.extend (fun c : {r : α // blk r = b} => col c.1) (fun c => B.repr y (ψ c))
        (0 : β → ZMod 2)
    have hemb_inj : Function.Injective (fun c : {r : α // blk r = b} => col c.1) :=
      fun _ _ h => Subtype.ext (col.injective h)
    have hemb_apply : ∀ y (c : {r : α // blk r = b}), emb y (col c.1) = B.repr y (ψ c) :=
      fun y c => hemb_inj.extend_apply (fun c => B.repr y (ψ c)) (0 : β → ZMod 2) c
    have hemb_wt : ∀ y, wt (emb y) = bwt S y := by
      intro y; unfold wt bwt
      refine Finset.card_bij (fun j hj => ψ (Classical.choose (show j ∈ Set.range _ by
        by_contra hn; exact (Finset.mem_filter.mp hj).2 (Function.extend_apply' _ _ _ hn)))) ?_ ?_ ?_
      · intro j hj
        have hspec := Classical.choose_spec (show j ∈ Set.range (fun c : {r : α // blk r = b} => col c.1) by
          by_contra hn; exact (Finset.mem_filter.mp hj).2 (Function.extend_apply' _ _ _ hn))
        have hval := (Finset.mem_filter.mp hj).2
        rw [← hspec, hemb_apply] at hval
        exact Finsupp.mem_support_iff.mpr hval
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Classical.choose_spec (show j₁ ∈ Set.range (fun c : {r : α // blk r = b} => col c.1) by
          by_contra hn; exact (Finset.mem_filter.mp hj₁).2 (Function.extend_apply' _ _ _ hn))
        have h2 := Classical.choose_spec (show j₂ ∈ Set.range (fun c : {r : α // blk r = b} => col c.1) by
          by_contra hn; exact (Finset.mem_filter.mp hj₂).2 (Function.extend_apply' _ _ _ hn))
        rw [← h1, ψ.injective heq, h2]
      · intro p hp
        refine ⟨col (ψ.symm p).1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hemb_apply,
            ψ.apply_symm_apply p]
          convert Finsupp.mem_support_iff.mp hp
        · have hc : Classical.choose (show col (ψ.symm p).1 ∈
              Set.range (fun c : {r : α // blk r = b} => col c.1) from ⟨ψ.symm p, rfl⟩) =
              ψ.symm p := hemb_inj (Classical.choose_spec
                (show col (ψ.symm p).1 ∈ Set.range (fun c : {r : α // blk r = b} => col c.1) from
                  ⟨ψ.symm p, rfl⟩))
          rw [hc]; exact ψ.apply_symm_apply p
    have hemb_A_wt : ∀ y, wt (A.mulVec (emb y)) = bwt S ((f : R₁ ⊗[ZMod 2] R₂) * y) := by
      intro y
      have hcoord : ∀ r : α, A.mulVec (emb y) r =
          if h : blk r = b then B.repr ((f : R₁ ⊗[ZMod 2] R₂) * y) (φ ⟨r, h⟩) else 0 := by
        intro r
        change ∑ j : β, A r j * emb y j = _
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.map ⟨fun c : {r : α // blk r = b} => col c.1, hemb_inj⟩))]
        · rw [Finset.sum_map]
          have hsum_eq : ∑ c : {r : α // blk r = b}, A r (col c.1) * B.repr y (ψ c) =
              if h : blk r = b then B.repr ((f : R₁ ⊗[ZMod 2] R₂) * y) (φ ⟨r, h⟩) else 0 := by
            by_cases hr : blk r = b
            · rw [dite_eq_left hr]
              have hy_exp : y = ∑ c : {r : α // blk r = b}, B.repr y (ψ c) • B (ψ c) :=
                (B.sum_repr y).symm.trans (Equiv.sum_comp ψ (fun p => B.repr y p • B p)).symm
              conv_rhs => rw [hy_exp, Finset.mul_sum, map_sum]
              rw [show (∑ x : {r : α // blk r = b}, B.repr ((f : R₁ ⊗[ZMod 2] R₂) * (B.repr y (ψ x) • B (ψ x)))) (φ ⟨r, hr⟩) =
                ∑ x : {r : α // blk r = b}, B.repr ((f : R₁ ⊗[ZMod 2] R₂) * (B.repr y (ψ x) • B (ψ x))) (φ ⟨r, hr⟩) from
                finsupp_sum_apply_eq Finset.univ _ (φ ⟨r, hr⟩)]
              refine Finset.sum_congr rfl fun c _ => ?_
              have hr' := hrep ⟨r, hr⟩ c
              change A r (col c.1) = _ at hr'
              rw [hr', mul_smul_comm, map_smul]
              change _ = B.repr y (ψ c) * _
              exact mul_comm _ _
            · rw [dite_eq_right hr]
              exact Finset.sum_eq_zero fun c _ => by
                have := hblk0 r c.1 (by rw [c.2]; exact hr)
                change A r (col c.1) = 0 at this; simp [this]
          convert hsum_eq using 1
          refine Finset.sum_congr rfl fun c _ => ?_
          change A r (col c.1) * emb y (col c.1) = A r (col c.1) * B.repr y (ψ c)
          rw [hemb_apply]
        · intro j _ hj
          have hn : j ∉ Set.range (fun c : {r : α // blk r = b} => col c.1) := by
            rintro ⟨c, rfl⟩; exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ c))
          simp [emb, Function.extend_apply' _ _ _ hn]
      unfold wt bwt
      refine Finset.card_bij (fun r hr => φ ⟨r, by
        by_contra hnb; have := hcoord r; rw [dite_eq_right hnb] at this
        exact (Finset.mem_filter.mp hr).2 this⟩) ?_ ?_ ?_
      · intro r hr
        have hbr : blk r = b := by
          by_contra hnb; have := hcoord r; rw [dite_eq_right hnb] at this
          exact (Finset.mem_filter.mp hr).2 this
        have := (Finset.mem_filter.mp hr).2
        rw [hcoord r, dite_eq_left hbr] at this
        exact Finsupp.mem_support_iff.mpr this
      · intro r₁ _ r₂ _ heq
        exact congrArg Subtype.val (φ.injective heq)
      · intro p hp
        refine ⟨(φ.symm p).1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcoord,
            dite_eq_left (φ.symm p).2, φ.apply_symm_apply p]
          convert Finsupp.mem_support_iff.mp hp
        · exact φ.apply_symm_apply p
    have hemb_ne : ∀ y, y ≠ 0 → emb y ≠ 0 := fun y hy h0 => by
      apply hy; apply B.repr.injective; ext p
      have hc := congrFun h0 (col (ψ.symm p).1)
      rw [hemb_apply, show ψ (ψ.symm p) = p from ψ.apply_symm_apply p] at hc
      exact hc
    -- Nonempty `S₁.ι`, `S₂.ι` and `1 ≠ 0` in `R₁`, `R₂`, `R₁ ⊗ R₂`.
    rcases hneb with ⟨r0⟩
    have h1_ne : (1 : R₁ ⊗[ZMod 2] R₂) ≠ 0 := by
      intro h0
      have := B.ne_zero (φ r0)
      rw [show (B (φ r0) : R₁ ⊗[ZMod 2] R₂) = 1 * B (φ r0) by simp, h0, zero_mul] at this
      exact this rfl
    rcases S₁.one_mem with ⟨i1, hi1⟩
    rcases S₂.one_mem with ⟨i2, hi2⟩
    have h1_R1 : (1 : R₁) ≠ 0 := fun h0 => h1_ne (by simp [Algebra.TensorProduct.one_def, h0])
    have h1_R2 : (1 : R₂) ≠ 0 := fun h0 => h1_ne (by simp [Algebra.TensorProduct.one_def, h0])
    have : Nontrivial (R₁ ⊗[ZMod 2] R₂) := ⟨⟨1, 0, h1_ne⟩⟩
    have : Nontrivial R₁ := ⟨⟨1, 0, h1_R1⟩⟩
    have : Nontrivial R₂ := ⟨⟨1, 0, h1_R2⟩⟩
    have hbw_1 : bwt S 1 = 1 := by
      have : bwt S 1 ≠ 0 := fun h0 => h1_ne (B.repr.injective (by
        ext p
        have he := Finset.card_eq_zero.mp h0
        rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
        by_contra hne; exact absurd (Finsupp.mem_support_iff.mpr hne) (by rw [he]; simp)))
      exact Nat.le_antisymm (bwt_one_le S) (Nat.pos_of_ne_zero this)
    have hemb_supp : ∀ y j, j ∉ Set.range col → emb y j = 0 := fun y j hj =>
      Function.extend_apply' _ _ _ (fun ⟨c, hc⟩ => hj ⟨c.1, hc⟩)
    -- Step 0: `κ ≤ |f| ≤ w`, so `w / κ ≥ 1` and `w^2 / κ ≤ w^3 / κ^2 ≤ σ`.
    have hκ_le_w : κ ≤ (w : ℝ) := by
      have h1 := hA (emb 1) (hemb_supp 1) (hemb_ne 1 h1_ne) (by
        rw [hemb_wt, hbw_1, Nat.cast_one]; exact (le_max_left _ _).trans hσ)
      rw [hemb_wt, hbw_1, Nat.cast_one, mul_one, hemb_A_wt, mul_one] at h1
      exact h1.trans (by exact_mod_cast hwf)
    have hwk_ge1 : 1 ≤ (w : ℝ) / κ := (one_le_div hκ).mpr hκ_le_w
    have hw2_le : (w : ℝ) ^ 2 / κ ≤ (w : ℝ) ^ 3 / κ ^ 2 := by
      calc (w : ℝ) ^ 2 / κ = ((w : ℝ) ^ 2 / κ) * 1 := by ring
        _ ≤ ((w : ℝ) ^ 2 / κ) * ((w : ℝ) / κ) := mul_le_mul_of_nonneg_left hwk_ge1 (by positivity)
        _ = (w : ℝ) ^ 3 / κ ^ 2 := by ring
    have hσ_w2 : (w : ℝ) ^ 2 / κ ≤ σ := hw2_le.trans ((le_max_right _ _).trans hσ)
    have hσ_w3 : (w : ℝ) ^ 3 / κ ^ 2 ≤ σ := (le_max_right _ _).trans hσ
    -- Step 1: `|g_t| ≤ w / κ` for all `t`.
    let g : ℕ → R₁ ⊗[ZMod 2] R₂ := fun t => (f : R₁ ⊗[ZMod 2] R₂) ^ (2 ^ t - 1)
    have hg_ne : ∀ t, g t ≠ 0 := fun t => (f.isUnit.pow _).ne_zero
    have hg_le : ∀ t, (bwt S (g t) : ℝ) ≤ (w : ℝ) / κ := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t iht =>
        by_cases ht0 : t = 0
        · subst ht0; show (bwt S ((f : R₁ ⊗[ZMod 2] R₂) ^ 0) : ℝ) ≤ (w : ℝ) / κ
          rw [pow_zero, hbw_1, Nat.cast_one]; exact hwk_ge1
        · by_contra hgt; push Not at hgt
          have hprev := iht (t - 1) (by omega)
          have hstep : (bwt S (g t) : ℝ) ≤ (w : ℝ) * (bwt S (g (t - 1)) : ℝ) := by
            exact_mod_cast (frob_witness_step S (f : R₁ ⊗[ZMod 2] R₂) t).2 (by omega) |>.trans
              (Nat.mul_le_mul_right _ hwf)
          have hwt_le : (wt (emb (g t)) : ℝ) ≤ σ := by
            rw [hemb_wt]
            calc (bwt S (g t) : ℝ) ≤ (w : ℝ) * ((w : ℝ) / κ) :=
                  hstep.trans (mul_le_mul_of_nonneg_left hprev (Nat.cast_nonneg w))
              _ = (w : ℝ) ^ 2 / κ := by ring
              _ ≤ σ := hσ_w2
          have hexp := hA (emb (g t)) (hemb_supp _) (hemb_ne _ (hg_ne t)) hwt_le
          rw [hemb_wt, hemb_A_wt] at hexp
          have hAz : (bwt S ((f : R₁ ⊗[ZMod 2] R₂) * g t) : ℝ) ≤ (w : ℝ) := by
            rw [mul_comm]
            exact_mod_cast (frob_witness_step S (f : R₁ ⊗[ZMod 2] R₂) t).1.trans hwf
          have hκp : (w : ℝ) < κ * (bwt S (g t) : ℝ) := by rwa [div_lt_iff₀ hκ, mul_comm] at hgt
          linarith
    -- Step 2: Construct `π : R₁ ⊗ R₂ →ₐ R₂` via `Fr^{t₀}` on `S₁` (Lemma V.3(ii)).
    rcases hI with ⟨t₀, ht₀⟩
    rcases hII with ⟨perm, hperm⟩
    have hε_val : ∀ a : R₁, ∃ c : ZMod 2, a ^ (2 ^ t₀) = algebraMap (ZMod 2) R₁ c := by
      classical
      intro a
      rw [repr_sum_support S₁ a, sum_pow_two_pow_char2]
      refine ⟨∑ i ∈ (S₁.basis.repr a).support, if S₁.basis i ^ (2 ^ t₀) = 1 then 1 else 0, ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases ht₀ i with h0 | h1
      · rw [h0, ite_eq_right (fun h : (0 : R₁) = 1 => h1_R1 h.symm), map_zero]
      · rw [h1, ite_eq_left rfl, map_one]
    have hε_uniq : ∀ a : R₁, ∀ c₁ c₂ : ZMod 2,
        algebraMap (ZMod 2) R₁ c₁ = a ^ (2 ^ t₀) →
        algebraMap (ZMod 2) R₁ c₂ = a ^ (2 ^ t₀) → c₁ = c₂ := by
      intro a c₁ c₂ h1 h2
      have heq : algebraMap (ZMod 2) R₁ c₁ = algebraMap (ZMod 2) R₁ c₂ := h1.trans h2.symm
      fin_cases c₁ <;> fin_cases c₂
      · rfl
      · exfalso; change algebraMap (ZMod 2) R₁ 0 = algebraMap (ZMod 2) R₁ 1 at heq
        rw [map_zero, map_one] at heq; exact h1_R1 heq.symm
      · exfalso; change algebraMap (ZMod 2) R₁ 1 = algebraMap (ZMod 2) R₁ 0 at heq
        rw [map_zero, map_one] at heq; exact h1_R1 heq
      · rfl
    let ε_fn : R₁ → ZMod 2 := fun a => Classical.choose (hε_val a)
    have hε_spec : ∀ a : R₁, a ^ (2 ^ t₀) = algebraMap (ZMod 2) R₁ (ε_fn a) :=
      fun a => Classical.choose_spec (hε_val a)
    let ε : R₁ →ₐ[ZMod 2] ZMod 2 :=
      { toFun := ε_fn
        map_one' := hε_uniq 1 _ 1 (hε_spec 1).symm (by simp)
        map_mul' := fun a b => hε_uniq (a * b) _ _ (hε_spec (a * b)).symm (by
          rw [mul_pow, hε_spec a, hε_spec b, ← map_mul])
        map_zero' := hε_uniq 0 _ 0 (hε_spec 0).symm (by simp)
        map_add' := fun a b => hε_uniq (a + b) _ _ (hε_spec (a + b)).symm (by
          have hadd : ∀ t (u v : R₁), (u + v) ^ (2 ^ t) = u ^ (2 ^ t) + v ^ (2 ^ t) := by
            intro t; induction t with
            | zero => simp
            | succ t ih =>
              intro u v; rw [pow_succ, pow_mul, ih, add_sq_char2, ← pow_mul, ← pow_mul, ← pow_succ]
          rw [hadd, hε_spec a, hε_spec b, ← map_add])
        commutes' := fun c => hε_uniq _ _ c (hε_spec _).symm (by
          fin_cases c
          · change algebraMap (ZMod 2) R₁ 0 = (algebraMap (ZMod 2) R₁ 0) ^ (2 ^ t₀)
            rw [map_zero, zero_pow (pow_ne_zero t₀ (by decide : 2 ≠ 0))]
          · change algebraMap (ZMod 2) R₁ 1 = (algebraMap (ZMod 2) R₁ 1) ^ (2 ^ t₀)
            rw [map_one, one_pow]) }
    let π : R₁ ⊗[ZMod 2] R₂ →ₐ[ZMod 2] R₂ :=
      Algebra.TensorProduct.lift ((Algebra.ofId (ZMod 2) R₂).comp ε) (AlgHom.id (ZMod 2) R₂)
        (fun _ _ => Commute.all _ _)
    let r : ℕ := orderOf perm
    have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (orderOf_pos perm))
    let t : ℕ := max t₀ 1 * r
    have ht_ge : t₀ ≤ t := le_trans (le_max_left t₀ 1) (Nat.le_mul_of_pos_right _ hr_pos)
    have hpow_perm : ∀ k (j : S₂.ι), S₂.basis j ^ (2 ^ k) = S₂.basis ((perm ^ k) j) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        intro j
        rw [pow_succ, pow_mul, ih, hperm, pow_succ', Equiv.Perm.mul_apply]
    have hpow_r : ∀ a : R₂, a ^ (2 ^ t) = a := by
      intro a
      conv_lhs => rw [repr_sum_support S₂ a, sum_pow_two_pow_char2]
      conv_rhs => rw [repr_sum_support S₂ a]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpow_perm, show perm ^ t = (perm ^ r) ^ max t₀ 1 by rw [← pow_mul, mul_comm],
        pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]
    have hfrob_eq_pi : ∀ z : R₁ ⊗[ZMod 2] R₂, z ^ (2 ^ t) = (1 : R₁) ⊗ₜ[ZMod 2] π z := by
      have hadd_p : ∀ u v : R₁ ⊗[ZMod 2] R₂,
          (u + v) ^ (2 ^ t) = u ^ (2 ^ t) + v ^ (2 ^ t) := by
        intro u v; clear hpow_r
        induction t with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_mul, ih, add_sq_char2, ← pow_mul, ← pow_mul, ← pow_succ]
      intro z
      refine TensorProduct.inductionOn (motive := fun z => z ^ (2 ^ t) = (1 : R₁) ⊗ₜ[ZMod 2] π z) z
        ?_ ?_
      · intro a₁ a₂
        rw [Algebra.TensorProduct.tmul_pow]
        have h1 : a₁ ^ (2 ^ t) = algebraMap (ZMod 2) R₁ (ε a₁) := by
          have : a₁ ^ (2 ^ t) = (a₁ ^ (2 ^ t₀)) ^ (2 ^ (t - t₀)) := by
            rw [← pow_mul, ← pow_add, show t₀ + (t - t₀) = t by omega]
          rw [this, show a₁ ^ (2 ^ t₀) = algebraMap (ZMod 2) R₁ (ε a₁) from hε_spec a₁]
          have hc_cases : ε a₁ = 0 ∨ ε a₁ = 1 := by
            by_cases h0 : ε a₁ = 0
            · exact Or.inl h0
            · exact Or.inr (zmod2_ne_zero_eq_one _ h0)
          rcases hc_cases with hc | hc
          · rw [hc, map_zero, zero_pow (pow_ne_zero (t - t₀) (by decide : 2 ≠ 0))]
          · rw [hc, map_one, one_pow]
        rw [h1, hpow_r a₂]
        rw [Algebra.TensorProduct.lift_tmul]
        change (algebraMap (ZMod 2) R₁ (ε a₁)) ⊗ₜ[ZMod 2] a₂ =
          (1 : R₁) ⊗ₜ[ZMod 2] (algebraMap (ZMod 2) R₂ (ε a₁) * a₂)
        have hce : ε a₁ = 0 ∨ ε a₁ = 1 := by
          by_cases h0 : ε a₁ = 0
          · exact Or.inl h0
          · exact Or.inr (zmod2_ne_zero_eq_one _ h0)
        rcases hce with hce | hce
        · rw [hce, map_zero, map_zero, zero_mul, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
        · rw [hce, map_one, map_one, one_mul]
      · intro u v hu hv; rw [hadd_p, hu, hv, map_add, TensorProduct.tmul_add]
    have hbwt_pi_le : ∀ z : R₁ ⊗[ZMod 2] R₂, bwt S₂ (π z) ≤ bwt S z := by
      intro z
      have hsupp : (S₂.basis.repr (π z)).support ⊆ (B.repr z).support.image Prod.snd := by
        have hz := repr_sum_support S z
        intro j hj
        have hne := Finsupp.mem_support_iff.mp hj
        rw [hz, map_sum, map_sum, finsupp_sum_apply_eq] at hne
        obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have hp_eq : π (B p) = ε (S₁.basis p.1) • S₂.basis p.2 := by
          rw [show B p = S₁.basis p.1 ⊗ₜ[ZMod 2] S₂.basis p.2 from
            tensorMonomialAlg_basis_apply S₁ S₂ p]
          rw [Algebra.TensorProduct.lift_tmul]
          change algebraMap (ZMod 2) R₂ (ε (S₁.basis p.1)) * S₂.basis p.2 = _
          rw [← Algebra.smul_def]
        rw [hp_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, S₂.basis.repr_self,
          Finsupp.single_apply] at hpne
        by_cases hpj : p.2 = j
        · exact Finset.mem_image.mpr ⟨p, hp, hpj⟩
        · rw [ite_eq_right hpj, mul_zero] at hpne; exact absurd rfl hpne
      exact (Finset.card_le_card hsupp).trans Finset.card_image_le
    have hbwt_tmul1 : ∀ y : R₂, bwt S ((1 : R₁) ⊗ₜ[ZMod 2] y) = bwt S₂ y := by
      classical
      intro y; unfold bwt
      have hB_tmul : ∀ j : S₂.ι, (1 : R₁) ⊗ₜ[ZMod 2] S₂.basis j = B (i1, j) := fun j => by
        rw [tensorMonomialAlg_basis_apply S₁ S₂ (i1, j), hi1]
      have hrepr_single : ∀ j : S₂.ι, B.repr (B (i1, j)) = Finsupp.single (i1, j) (1 : ZMod 2) :=
        fun j => B.repr_self (i1, j)
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        have hy := repr_sum_smul_support S₂ y
        have hne := Finsupp.mem_support_iff.mp hp
        rw [hy, TensorProduct.tmul_sum, map_sum] at hne
        rw [finsupp_sum_apply_eq] at hne
        obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [TensorProduct.tmul_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, hB_tmul j] at hjne
        have hsj : B.repr (B (i1, j)) p = if (i1, j) = p then 1 else 0 := by
          rw [hrepr_single j]; exact Finsupp.single_apply
        rw [hsj] at hjne
        by_cases heq : (i1, j) = p
        · have : p.2 = j := (congrArg Prod.snd heq).symm; rwa [this]
        · rw [ite_eq_right heq, mul_zero] at hjne; exact absurd rfl hjne
      · intro p₁ hp₁ p₂ hp₂ heq
        have hfst : ∀ p ∈ (B.repr ((1 : R₁) ⊗ₜ[ZMod 2] y)).support, p.1 = i1 := by
          intro p hp
          have hy := repr_sum_smul_support S₂ y
          have hne := Finsupp.mem_support_iff.mp hp
          rw [hy, TensorProduct.tmul_sum, map_sum] at hne
          rw [finsupp_sum_apply_eq] at hne
          obtain ⟨j, _, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [TensorProduct.tmul_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, hB_tmul j] at hjne
          have hsj : B.repr (B (i1, j)) p = if (i1, j) = p then 1 else 0 := by
            rw [hrepr_single j]; exact Finsupp.single_apply
          rw [hsj] at hjne
          by_cases h1 : (i1, j) = p
          · exact (congrArg Prod.fst h1).symm
          · rw [ite_eq_right h1, mul_zero] at hjne; exact absurd rfl hjne
        exact Prod.ext ((hfst p₁ hp₁).trans (hfst p₂ hp₂).symm) heq
      · intro j hj
        refine ⟨(i1, j), ?_, rfl⟩
        have hy := repr_sum_smul_support S₂ y
        apply Finsupp.mem_support_iff.mpr
        rw [hy, TensorProduct.tmul_sum, map_sum]
        rw [show (∑ k ∈ (S₂.basis.repr y).support,
          B.repr ((1 : R₁) ⊗ₜ[ZMod 2] (S₂.basis.repr y k • S₂.basis k))) (i1, j) =
          ∑ k ∈ (S₂.basis.repr y).support,
            B.repr ((1 : R₁) ⊗ₜ[ZMod 2] (S₂.basis.repr y k • S₂.basis k)) (i1, j) from
          finsupp_sum_apply_eq _ _ (i1, j)]
        have hterm : ∑ k ∈ (S₂.basis.repr y).support,
            B.repr ((1 : R₁) ⊗ₜ[ZMod 2] (S₂.basis.repr y k • S₂.basis k)) (i1, j) =
            S₂.basis.repr y j := by
          rw [Finset.sum_eq_single j]
          · rw [TensorProduct.tmul_smul, map_smul, Finsupp.coe_smul, hB_tmul j, hrepr_single j]
            change S₂.basis.repr y j * (Finsupp.single (i1, j) (1 : ZMod 2)) (i1, j) = _
            rw [Finsupp.single_eq_same, mul_one]
          · intro k _ hkj
            rw [TensorProduct.tmul_smul, map_smul, Finsupp.coe_smul, hB_tmul k, hrepr_single k]
            change S₂.basis.repr y k * (Finsupp.single (i1, k) (1 : ZMod 2)) (i1, j) = 0
            rw [Finsupp.single_eq_of_ne (show (i1, j) ≠ (i1, k) from fun h =>
              hkj (congrArg Prod.snd h).symm), mul_zero]
          · intro hnj; exact absurd hj hnj
        rw [hterm]; exact Finsupp.mem_support_iff.mp hj
    let fbar_u : R₂ˣ := Units.map π.toMonoidHom f
    let fbar : R₂ := fbar_u
    have hgtf : g t * (f : R₁ ⊗[ZMod 2] R₂) = (1 : R₁) ⊗ₜ[ZMod 2] fbar := by
      have : g t * (f : R₁ ⊗[ZMod 2] R₂) = (f : R₁ ⊗[ZMod 2] R₂) ^ (2 ^ t) := by
        dsimp only [g]; rw [← pow_succ]; congr 1
        have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; omega
      rw [this, hfrob_eq_pi]
      rfl
    have hpi_gt : π (g t) = 1 := by
      have h1 := congrArg π hgtf
      rw [map_mul, show π ((1 : R₁) ⊗ₜ[ZMod 2] fbar) = fbar by simp [π]] at h1
      have : π (g t) * fbar = 1 * fbar := by simpa [fbar, fbar_u] using h1
      exact fbar_u.isUnit.mul_right_cancel this
    have hfinv_eq : (↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) = g t * ((1 : R₁) ⊗ₜ[ZMod 2] (↑fbar_u⁻¹ : R₂)) := by
      have := congrArg (· * ((↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) * ((1 : R₁) ⊗ₜ[ZMod 2] (↑fbar_u⁻¹ : R₂)))) hgtf
      have hlhs : g t * (f : R₁ ⊗[ZMod 2] R₂) *
          ((↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) * ((1 : R₁) ⊗ₜ[ZMod 2] (↑fbar_u⁻¹ : R₂))) =
          g t * ((1 : R₁) ⊗ₜ[ZMod 2] (↑fbar_u⁻¹ : R₂)) := by
        rw [mul_assoc (g t), ← mul_assoc (f : R₁ ⊗[ZMod 2] R₂), Units.mul_inv, one_mul]
      have hrhs : ((1 : R₁) ⊗ₜ[ZMod 2] fbar) *
          ((↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) * ((1 : R₁) ⊗ₜ[ZMod 2] (↑fbar_u⁻¹ : R₂))) =
          (↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) := by
        calc ((1 : R₁) ⊗ₜ[ZMod 2] fbar) *
              ((↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) * ((1 : R₁) ⊗ₜ[ZMod 2] (↑fbar_u⁻¹ : R₂)))
            = (((1 : R₁) ⊗ₜ[ZMod 2] fbar) * ((1 : R₁) ⊗ₜ[ZMod 2] (↑fbar_u⁻¹ : R₂))) *
              (↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) := by ring
          _ = ((1 : R₁) ⊗ₜ[ZMod 2] (fbar * (↑fbar_u⁻¹ : R₂))) * (↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          _ = (↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) := by
              rw [Units.mul_inv, ← Algebra.TensorProduct.one_def, one_mul]
      exact ((hlhs.symm.trans this).trans hrhs).symm
    let gbar : ℕ → R₂ := fun s => fbar ^ (2 ^ s - 1)
    have hgbar_le : ∀ s, (bwt S₂ (gbar s) : ℝ) ≤ (w : ℝ) / κ := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ihs =>
        by_cases hs0 : s = 0
        · subst hs0; show (bwt S₂ (fbar ^ 0) : ℝ) ≤ (w : ℝ) / κ
          rw [pow_zero]
          have : (bwt S₂ 1 : ℝ) ≤ 1 := by exact_mod_cast bwt_one_le S₂
          linarith
        · by_contra hgt; push Not at hgt
          have hprev := ihs (s - 1) (by omega)
          have hfb_w : bwt S₂ fbar ≤ w := (hbwt_pi_le _).trans hwf
          have hstep : (bwt S₂ (gbar s) : ℝ) ≤ (w : ℝ) * (bwt S₂ (gbar (s - 1)) : ℝ) := by
            exact_mod_cast (frob_witness_step S₂ fbar s).2 (by omega) |>.trans
              (Nat.mul_le_mul_right _ hfb_w)
          let zs := g t * ((1 : R₁) ⊗ₜ[ZMod 2] gbar s)
          have hzs_ne : zs ≠ 0 := by
            have hu1 : IsUnit (g t) := f.isUnit.pow _
            have hu2 : IsUnit ((1 : R₁) ⊗ₜ[ZMod 2] gbar s) :=
              IsUnit.map (Algebra.TensorProduct.includeRight (R := ZMod 2) (A := R₁) (B := R₂)).toMonoidHom
                (fbar_u.isUnit.pow _)
            exact (hu1.mul hu2).ne_zero
          have hzs_lo : (bwt S₂ (gbar s) : ℝ) ≤ (bwt S zs : ℝ) := by
            have h1 : bwt S₂ (gbar s) = bwt S₂ (π zs) := by
              simp [zs, map_mul, hpi_gt, one_mul, π]
            rw [h1]; exact_mod_cast hbwt_pi_le _
          have hzs_hi : (bwt S zs : ℝ) ≤ ((w : ℝ) / κ) * (bwt S₂ (gbar s) : ℝ) := by
            have hmul : (bwt S zs : ℝ) ≤ (bwt S (g t) : ℝ) * (bwt S₂ (gbar s) : ℝ) := by
              exact_mod_cast (bwt_mul_le S _ _).trans (by rw [hbwt_tmul1])
            exact hmul.trans (mul_le_mul_of_nonneg_right (hg_le t) (Nat.cast_nonneg _))
          have hwt_le : (wt (emb zs) : ℝ) ≤ σ := by
            rw [hemb_wt]
            calc (bwt S zs : ℝ) ≤ ((w : ℝ) / κ) * ((w : ℝ) * ((w : ℝ) / κ)) :=
                  hzs_hi.trans (mul_le_mul_of_nonneg_left
                    (hstep.trans (mul_le_mul_of_nonneg_left hprev (Nat.cast_nonneg w)))
                    (by positivity))
              _ = (w : ℝ) ^ 3 / κ ^ 2 := by ring
              _ ≤ σ := hσ_w3
          have hexp := hA (emb zs) (hemb_supp _) (hemb_ne _ hzs_ne) hwt_le
          rw [hemb_wt, hemb_A_wt] at hexp
          have hAz : (bwt S ((f : R₁ ⊗[ZMod 2] R₂) * zs) : ℝ) ≤ (w : ℝ) := by
            have hmul : (f : R₁ ⊗[ZMod 2] R₂) * zs =
                (1 : R₁) ⊗ₜ[ZMod 2] (gbar s * fbar) := by
              calc (f : R₁ ⊗[ZMod 2] R₂) * (g t * ((1 : R₁) ⊗ₜ[ZMod 2] gbar s))
                  = (g t * (f : R₁ ⊗[ZMod 2] R₂)) * ((1 : R₁) ⊗ₜ[ZMod 2] gbar s) := by ring
                _ = ((1 : R₁) ⊗ₜ[ZMod 2] fbar) * ((1 : R₁) ⊗ₜ[ZMod 2] gbar s) := by rw [hgtf]
                _ = (1 : R₁) ⊗ₜ[ZMod 2] (gbar s * fbar) := by
                    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm]
            rw [hmul, hbwt_tmul1]
            exact_mod_cast (frob_witness_step S₂ fbar s).1.trans hfb_w
          have hκp : (w : ℝ) < κ * (bwt S₂ (gbar s) : ℝ) := by rwa [div_lt_iff₀ hκ, mul_comm] at hgt
          linarith [mul_le_mul_of_nonneg_left hzs_lo (le_of_lt hκ)]
    -- Extract `|fbar⁻¹| ≤ w / κ` from `r ≥ 1`, hence `|f⁻¹| ≤ (w / κ)^2 ≤ w^3 / κ^2 ≤ σ`.
    have hfbar_inv_le : (bwt S₂ (↑fbar_u⁻¹ : R₂) : ℝ) ≤ (w : ℝ) / κ := by
      have hpow1 : fbar ^ (2 ^ r - 1) = 1 := by
        have h1 := hpow_perm r
        have hfr : fbar ^ (2 ^ r) = fbar := by
          conv_lhs => rw [repr_sum_support S₂ fbar, sum_pow_two_pow_char2]
          conv_rhs => rw [repr_sum_support S₂ fbar]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hpow_perm, pow_orderOf_eq_one, Equiv.Perm.one_apply]
        have : fbar ^ (2 ^ r - 1) * fbar = 1 * fbar := by
          rw [← pow_succ, show 2 ^ r - 1 + 1 = 2 ^ r by have := Nat.one_le_two_pow (n := r); omega,
            hfr, one_mul]
        exact fbar_u.isUnit.mul_right_cancel this
      have hinv_frob : (↑fbar_u⁻¹ : R₂) = gbar (r - 1) ^ 2 := by
        have h2 : gbar (r - 1) ^ 2 * fbar = 1 := by
          dsimp only [gbar]; rw [← pow_mul, ← pow_succ]; rw [← hpow1]; congr 1
          have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
          have h2r : 2 ^ r = 2 ^ (r - 1) * 2 := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega]; rw [pow_succ]
          omega
        exact fbar_u.isUnit.mul_left_cancel (by
          rw [Units.mul_inv, ← h2, mul_comm])
      rw [hinv_frob]
      have : bwt S₂ (gbar (r - 1) ^ 2) ≤ bwt S₂ (gbar (r - 1)) := by
        simpa using bwt_frob_le S₂ (gbar (r - 1)) 1
      exact (Nat.cast_le.mpr this).trans (hgbar_le (r - 1))
    have hfinv_le_σ : (bwt S (↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) : ℝ) ≤ σ := by
      rw [hfinv_eq]
      have hmul : (bwt S (g t * ((1 : R₁) ⊗ₜ[ZMod 2] (↑fbar_u⁻¹ : R₂))) : ℝ) ≤
          (bwt S (g t) : ℝ) * (bwt S₂ (↑fbar_u⁻¹ : R₂) : ℝ) := by
        exact_mod_cast (bwt_mul_le S _ _).trans (by rw [hbwt_tmul1])
      have h1 : (bwt S (g t) : ℝ) ≤ (w : ℝ) / κ := hg_le t
      have h2 : (bwt S₂ (↑fbar_u⁻¹ : R₂) : ℝ) ≤ (w : ℝ) / κ := hfbar_inv_le
      calc (bwt S (g t * ((1 : R₁) ⊗ₜ[ZMod 2] (↑fbar_u⁻¹ : R₂))) : ℝ)
          ≤ ((w : ℝ) / κ) * ((w : ℝ) / κ) :=
            hmul.trans (mul_le_mul h1 h2 (Nat.cast_nonneg _)
              (div_nonneg (Nat.cast_nonneg w) (le_of_lt hκ)))
        _ = (w : ℝ) ^ 2 / κ ^ 2 := by ring
        _ ≤ (w : ℝ) ^ 3 / κ ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact pow_le_pow_right₀ (by exact_mod_cast hw) (by omega)
        _ ≤ σ := hσ_w3
    -- Step 3: Dichotomy on `f⁻¹` gives `κ * |f⁻¹| ≤ 1`, hence `κ ≤ 1` and `|f⁻¹| ≤ 1 / κ`.
    have hfinv_dich := hA (emb (↑f⁻¹ : R₁ ⊗[ZMod 2] R₂)) (hemb_supp _)
      (hemb_ne _ f⁻¹.isUnit.ne_zero) (by rwa [hemb_wt])
    rw [hemb_wt, hemb_A_wt, f.mul_inv, hbw_1, Nat.cast_one] at hfinv_dich
    have hfinv_ge1 : (1 : ℝ) ≤ (bwt S (↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) : ℝ) := by
      by_contra hlt; push Not at hlt
      have h0 : bwt S (↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hlt)
      apply f⁻¹.isUnit.ne_zero; apply B.repr.injective; ext p
      have he := Finset.card_eq_zero.mp h0
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne; exact absurd (Finsupp.mem_support_iff.mpr hne) (by rw [he]; simp)
    have hκ_le1 : κ ≤ 1 := by nlinarith
    have hfinv_le : (bwt S (↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) : ℝ) ≤ 1 / κ :=
      (le_div_iff₀ hκ).mpr (by linarith)
    refine ⟨hκ_le1, fun r => ?_⟩
    let y : R₁ ⊗[ZMod 2] R₂ := (↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) * B (φ r)
    let v : {x : α // blk x = b} → ZMod 2 := fun c => B.repr y (ψ c)
    refine ⟨v, ?_, ?_⟩
    · ext r'
      change ∑ c : {x : α // blk x = b}, Tb r' c * B.repr y (ψ c) =
        Pi.single (M := fun _ => ZMod 2) r (1 : ZMod 2) r'
      have hy_exp : y = ∑ c : {x : α // blk x = b}, B.repr y (ψ c) • B (ψ c) :=
        (B.sum_repr y).symm.trans (Equiv.sum_comp ψ (fun p => B.repr y p • B p)).symm
      calc ∑ c : {x : α // blk x = b}, Tb r' c * B.repr y (ψ c)
          = B.repr ((f : R₁ ⊗[ZMod 2] R₂) * y) (φ r') := by
            conv_rhs => rw [hy_exp, Finset.mul_sum, map_sum]
            rw [show (∑ x : {x : α // blk x = b}, B.repr ((f : R₁ ⊗[ZMod 2] R₂) * (B.repr y (ψ x) • B (ψ x)))) (φ r') =
              ∑ x : {x : α // blk x = b}, B.repr ((f : R₁ ⊗[ZMod 2] R₂) * (B.repr y (ψ x) • B (ψ x))) (φ r') from
              finsupp_sum_apply_eq Finset.univ _ (φ r')]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [show Tb r' c = B.repr ((f : R₁ ⊗[ZMod 2] R₂) * B (ψ c)) (φ r') from hrep r' c,
              mul_smul_comm, map_smul]
            change _ = B.repr y (ψ c) * _
            ring
        _ = B.repr (B (φ r)) (φ r') := by simp [y, ← mul_assoc]
        _ = Pi.single (M := fun _ => ZMod 2) r (1 : ZMod 2) r' := by
            rw [show B.repr (B (φ r)) = Finsupp.single (φ r) (1 : ZMod 2) from B.repr_self (φ r)]
            by_cases hrr : r' = r
            · subst hrr
              change (Finsupp.single (φ r') (1 : ZMod 2)) (φ r') =
                Pi.single (M := fun _ => ZMod 2) r' (1 : ZMod 2) r'
              rw [Finsupp.single_eq_same, Pi.single_eq_same]
            · change (Finsupp.single (φ r) (1 : ZMod 2)) (φ r') =
                Pi.single (M := fun _ => ZMod 2) r (1 : ZMod 2) r'
              rw [Finsupp.single_eq_of_ne (show φ r' ≠ φ r from fun h => hrr (φ.injective h)),
                Pi.single_eq_of_ne hrr]
    · have hv_wt : wt v = bwt S y := by
        unfold wt bwt
        refine Finset.card_bij (fun c _ => ψ c)
          (fun c hc => Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hc).2)
          (fun _ _ _ _ h => ψ.injective h)
          (fun p hp => ⟨ψ.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            show B.repr y (ψ (ψ.symm p)) ≠ 0
            rw [ψ.apply_symm_apply p]; exact Finsupp.mem_support_iff.mp hp⟩,
            ψ.apply_symm_apply p⟩)
      rw [hv_wt]
      have hy_wt : bwt S y ≤ bwt S (↑f⁻¹ : R₁ ⊗[ZMod 2] R₂) :=
        (bwt_mul_le S _ _).trans (by simpa using Nat.mul_le_mul_left _ (bwt_basis_le_one S (φ r)))
      exact (Nat.cast_le.mpr hy_wt).trans hfinv_le
  -- Combine all blocks into `M⁻¹`.
  rcases hne_α with ⟨a0⟩
  have hκ1 : κ ≤ 1 := (hper_blk (blk a0) ⟨⟨a0, rfl⟩⟩).1
  have hcol_inv : ∀ i : α, ∃ v : α → ZMod 2, M.mulVec v = Pi.single i 1 ∧ (wt v : ℝ) ≤ 1 / κ := by
    intro i
    obtain ⟨v, hv_eq, hv_wt⟩ := (hper_blk (blk i) ⟨⟨i, rfl⟩⟩).2 ⟨i, rfl⟩
    let vext : α → ZMod 2 := fun c => if h : blk c = blk i then v ⟨c, h⟩ else 0
    have hMv : M.mulVec vext = Pi.single i 1 := by
      ext r
      change ∑ c : α, M r c * vext c = Pi.single (M := fun _ => ZMod 2) i (1 : ZMod 2) r
      by_cases hr : blk r = blk i
      · have hsum : ∑ c : α, M r c * vext c =
            (M.toSquareBlock blk (blk i)).mulVec v ⟨r, hr⟩ := by
          change _ = ∑ c : {x : α // blk x = blk i}, M r c.1 * v c
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun c : α => blk c = blk i))]
          · refine Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
              (fun c hc => by simp [vext, (Finset.mem_filter.mp hc).2])
          · intro c _ hc
            have : blk c ≠ blk i := by simpa using hc
            simp [vext, this]
        rw [hsum, hv_eq, Pi.single_apply, Pi.single_apply]
        by_cases hri : r = i
        · subst hri; simp
        · simp [hri, show (⟨r, hr⟩ : {x : α // blk x = blk i}) ≠ ⟨i, rfl⟩ from
            fun h => hri (congrArg Subtype.val h)]
      · rw [Pi.single_eq_of_ne (fun h => hr (by subst h; rfl))]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : blk c = blk i
        · have : M r c = 0 := hblk0 r c (by rw [hc]; exact hr)
          simp [this]
        · simp [vext, hc]
    have hw_eq : wt vext = wt v := by
      unfold wt
      refine Finset.card_bij (fun c hc => ⟨c, by
        by_contra hnc; exact (Finset.mem_filter.mp hc).2 (by simp [vext, hnc])⟩)
        (fun c hc => by
          have hnc : blk c = blk i := by
            by_contra h; exact (Finset.mem_filter.mp hc).2 (by simp [vext, h])
          have := (Finset.mem_filter.mp hc).2; simp [vext, hnc] at this; simp [this])
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun c hc => ⟨c.1, by simp [vext, c.2, (Finset.mem_filter.mp hc).2], rfl⟩)
    exact ⟨vext, hMv, by rw [hw_eq]; exact hv_wt⟩
  exact ⟨hκ1, hcol_inv⟩

/-- Generalized extension by zero along an injection `e : α ↪ β`. -/
private def extZeroGen {α β : Type} (e : α ↪ β) (y : α → ZMod 2) : β → ZMod 2 :=
  Function.extend e y (0 : β → ZMod 2)

private lemma wt_extZeroGen {α β : Type} [Fintype α] [Fintype β]
    (e : α ↪ β) (y : α → ZMod 2) : wt (extZeroGen e y) = wt y := by
  unfold wt
  refine Finset.card_bij (fun j hj => Classical.choose (show j ∈ Set.range e by
    by_contra hn; exact (Finset.mem_filter.mp hj).2 (Function.extend_apply' y (0 : β → ZMod 2) j hn))) ?_ ?_ ?_
  · intro j hj
    have hspec := Classical.choose_spec (show j ∈ Set.range e by
      by_contra hn; exact (Finset.mem_filter.mp hj).2 (Function.extend_apply' y (0 : β → ZMod 2) j hn))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := (Finset.mem_filter.mp hj).2
    rw [← hspec, show extZeroGen e y (e _) = y _ from e.injective.extend_apply y (0 : β → ZMod 2) _] at this
    exact this
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Classical.choose_spec (show j₁ ∈ Set.range e by
      by_contra hn; exact (Finset.mem_filter.mp hj₁).2 (Function.extend_apply' y (0 : β → ZMod 2) j₁ hn))
    have h2 := Classical.choose_spec (show j₂ ∈ Set.range e by
      by_contra hn; exact (Finset.mem_filter.mp hj₂).2 (Function.extend_apply' y (0 : β → ZMod 2) j₂ hn))
    rw [← h1, heq, h2]
  · intro i hi
    refine ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      show extZeroGen e y (e i) ≠ 0
      rw [extZeroGen, e.injective.extend_apply]
      exact (Finset.mem_filter.mp hi).2⟩, ?_⟩
    exact e.injective (Classical.choose_spec (show e i ∈ Set.range e from ⟨i, rfl⟩))

private lemma mulVec_extZeroGen {γ α β : Type} [Fintype α] [Fintype β]
    (A : Matrix γ β (ZMod 2)) (e : α ↪ β) (y : α → ZMod 2) :
    A.mulVec (extZeroGen e y) = (A.submatrix id e).mulVec y := by
  ext r
  change ∑ j : β, A r j * extZeroGen e y j = ∑ i : α, A r (e i) * y i
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => by simp [extZeroGen, e.injective.extend_apply]
  · intro j _ hj
    have hnr : j ∉ Set.range e := fun ⟨i, hi⟩ => hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    rw [extZeroGen, Function.extend_apply' y (0 : β → ZMod 2) j hnr, Pi.zero_apply, mul_zero]

/-- Generalized-index Accumulate Theorem (Theorem V.5). -/
private lemma accumulate_gen {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {h D w : ℕ} {κ σ : ℝ}
    (A : Matrix α β (ZMod 2))
    (hcard : Fintype.card α < Fintype.card β)
    (hD : ∀ j, wt (fun i => A i j) ≤ D) (hw : 1 ≤ w)
    (hκ : 0 < κ) (hσ : 1 ≤ σ) (hA : WeakExpGen A κ σ)
    (col : α ↪ β) (lay : α → Fin h)
    (hlow : ∀ r c, lay r < lay c → A r (col c) = 0)
    (hblock : ∀ l : Fin h, IsCommMonomialMat ((A.submatrix id col).toSquareBlock lay l) w) :
    σ < ((w : ℝ) ^ 3 / κ ^ 2) * (1 + (D : ℝ) / κ) ^ h := by
  by_contra hge; push Not at hge
  have hne_α : Nonempty α := by
    by_contra hemp
    have hα0 : Fintype.card α = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hemp)
    obtain ⟨b0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card β)
    let e0 : β → ZMod 2 := Pi.single (M := fun _ => ZMod 2) b0 1
    have := hA e0 (fun h0 => (one_ne_zero : (1 : ZMod 2) ≠ 0) (by
      have := congrFun h0 b0; simp [e0] at this))
      (by simpa [e0, wt_pi_single _ (one_ne_zero : (1 : ZMod 2) ≠ 0)] using hσ)
    have hwt0 : wt (A.mulVec e0) = 0 := by
      have : IsEmpty α := Fintype.card_eq_zero_iff.mp hα0; simp [wt]
    rw [hwt0, Nat.cast_zero, wt_pi_single _ (one_ne_zero : (1 : ZMod 2) ≠ 0), Nat.cast_one, mul_one] at this
    linarith
  have hh_pos : 1 ≤ h := by
    rcases hne_α with ⟨a0⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (lay a0).isLt)
  -- Prove `κ ≤ w` directly from a unit element in the highest nonempty layer `l_max`.
  have hκ_le_w : κ ≤ (w : ℝ) := by
    obtain ⟨a_max, _, ha_max⟩ := Finset.exists_max_image (Finset.univ : Finset α) (fun a => (lay a).val)
      (Finset.univ_nonempty_iff.mpr hne_α)
    set lm := lay a_max
    have htop_zero : ∀ r : α, lay r ≠ lm → ∀ c : {x : α // lay x = lm}, A r (col c.1) = 0 := by
      intro r hr c
      have hle : (lay r).val ≤ lm.val := ha_max r (Finset.mem_univ r)
      have hlt : lay r < lay c.1 := by
        rw [c.2]; exact lt_of_le_of_ne hle (fun he => hr (he ▸ rfl))
      exact hlow r c.1 hlt
    rcases hblock lm with ⟨γ, hfinγ, hdecγ, blk, hblk0, hblocks⟩
    let blk_m : γ := blk ⟨a_max, rfl⟩
    let bm := blk_m
    rcases hblocks bm ⟨⟨⟨a_max, rfl⟩, rfl⟩⟩ with
      ⟨R₁, R₂, hcr1, ha1, hcr2, ha2, S₁, S₂, f, φ, ψ, _, _, hwf, hrep⟩
    let : Fintype γ := hfinγ
    let : DecidableEq γ := hdecγ
    let : CommRing R₁ := hcr1
    let : Algebra (ZMod 2) R₁ := ha1
    let : CommRing R₂ := hcr2
    let : Algebra (ZMod 2) R₂ := ha2
    let : Fintype S₁.ι := S₁.fin
    let : DecidableEq S₁.ι := S₁.dec
    let : Fintype S₂.ι := S₂.fin
    let : DecidableEq S₂.ι := S₂.dec
    let S := tensorMonomialAlg S₁ S₂
    let B := S.basis
    rcases S₁.one_mem with ⟨i1, hi1⟩; rcases S₂.one_mem with ⟨i2, hi2⟩
    let c0 : {x : α // lay x = lm} := (ψ.symm (i1, i2)).1
    have hB1 : B (ψ (ψ.symm (i1, i2))) = 1 := by
      rw [ψ.apply_symm_apply (i1, i2), tensorMonomialAlg_basis_apply S₁ S₂ (i1, i2), hi1, hi2]
      exact Algebra.TensorProduct.one_def.symm
    let ec : β → ZMod 2 := Pi.single (M := fun _ => ZMod 2) (col c0.1) 1
    have hwt_ec : wt (A.mulVec ec) ≤ w := by
      let embR : α → S₁.ι × S₂.ι := fun r =>
        if hr : ∃ h1 : lay r = lm, blk ⟨r, h1⟩ = bm then φ ⟨⟨r, hr.1⟩, hr.2⟩ else (i1, i2)
      have hembR : ∀ r (h1 : lay r = lm) (h2 : blk ⟨r, h1⟩ = bm), embR r = φ ⟨⟨r, h1⟩, h2⟩ :=
        fun r h1 h2 => dite_eq_left ⟨h1, h2⟩
      have hcard_le : wt (A.mulVec ec) ≤ (B.repr (f : R₁ ⊗[ZMod 2] R₂)).support.card := by
        unfold wt
        refine Finset.card_le_card_of_injOn embR ?_ ?_
        · intro r hr
          have hne0 : A r (col c0.1) ≠ 0 := by
            have := (Finset.mem_filter.mp hr).2; simpa [ec, Matrix.mulVec_single_one] using this
          have hrl : lay r = lm := by by_contra h; exact hne0 (htop_zero r h c0)
          have hrb : blk ⟨r, hrl⟩ = bm := by
            by_contra h
            have := hblk0 ⟨r, hrl⟩ ⟨c0.1, c0.2⟩ (by rw [(ψ.symm (i1, i2)).2]; exact h)
            exact hne0 this
          rw [hembR r hrl hrb]
          have hr' : A r (col c0.1) = B.repr (f : R₁ ⊗[ZMod 2] R₂) (φ ⟨⟨r, hrl⟩, hrb⟩) := by
            have h0 := hrep ⟨⟨r, hrl⟩, hrb⟩ (ψ.symm (i1, i2))
            rw [show (S₁.basis.tensorProduct S₂.basis) (ψ (ψ.symm (i1, i2))) = 1 from hB1,
              mul_one] at h0
            exact h0
          exact Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (hr' ▸ hne0))
        · intro r₁ hr₁ r₂ hr₂ heq
          have hne1 : A r₁ (col c0.1) ≠ 0 := by
            simpa [ec, Matrix.mulVec_single_one] using (Finset.mem_filter.mp hr₁).2
          have hne2 : A r₂ (col c0.1) ≠ 0 := by
            simpa [ec, Matrix.mulVec_single_one] using (Finset.mem_filter.mp hr₂).2
          have hrl1 : lay r₁ = lm := by by_contra h; exact hne1 (htop_zero r₁ h c0)
          have hrl2 : lay r₂ = lm := by by_contra h; exact hne2 (htop_zero r₂ h c0)
          have hrb1 : blk ⟨r₁, hrl1⟩ = bm := by
            by_contra h; exact hne1 (hblk0 ⟨r₁, hrl1⟩ c0 (by rw [(ψ.symm (i1, i2)).2]; exact h))
          have hrb2 : blk ⟨r₂, hrl2⟩ = bm := by
            by_contra h; exact hne2 (hblk0 ⟨r₂, hrl2⟩ c0 (by rw [(ψ.symm (i1, i2)).2]; exact h))
          rw [hembR r₁ hrl1 hrb1, hembR r₂ hrl2 hrb2] at heq
          exact congrArg (fun x => x.1.1) (φ.injective heq)
      exact hcard_le.trans hwf
    have h1 := hA ec (fun h0 => (one_ne_zero : (1 : ZMod 2) ≠ 0) (by
      have := congrFun h0 (col c0.1); simp [ec] at this))
      (by simpa [ec, wt_pi_single _ (one_ne_zero : (1 : ZMod 2) ≠ 0)] using hσ)
    rw [wt_pi_single _ (one_ne_zero : (1 : ZMod 2) ≠ 0), Nat.cast_one, mul_one] at h1
    exact h1.trans (Nat.cast_le.mpr hwt_ec)
  have hlam_ge1 : (1 : ℝ) ≤ (w : ℝ) ^ 3 / κ ^ 2 := by
    rw [one_le_div (by positivity)]
    have hwr : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have hsq : κ ^ 2 ≤ (w : ℝ) ^ 2 := by nlinarith
    have hcube : (w : ℝ) ^ 2 ≤ (w : ℝ) ^ 3 := by nlinarith
    exact hsq.trans hcube
  have hstep_pos : (0 : ℝ) < 1 + (D : ℝ) / κ := by positivity
  -- Downward induction peeling `j` top layers (`k = h - j` remaining layers).
  have hdown : ∀ j : ℕ, j ≤ h →
      let k := h - j
      WeakExpGen (A.submatrix Subtype.val Subtype.val :
        Matrix {r : α // (lay r).val < k}
          {c : β // ∀ r : α, k ≤ (lay r).val → col r ≠ c} (ZMod 2))
        κ (σ / (1 + (D : ℝ) / κ) ^ j) ∧
      (∀ l : Fin h, k ≤ l.val → ∀ r : {x : α // lay x = l},
        ∃ v : {x : α // lay x = l} → ZMod 2,
          ((A.submatrix id col).toSquareBlock lay l).mulVec v = Pi.single r 1 ∧
          (wt v : ℝ) ≤ 1 / κ) ∧
      (∀ l : Fin h, k ≤ l.val → Nonempty {x : α // lay x = l} → κ ≤ 1) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨?_, fun l hl _ => absurd hl (not_le_of_gt l.isLt),
        fun l hl _ => absurd hl (not_le_of_gt l.isLt)⟩
      intro x hx hwt
      let eβ : {c : β // ∀ r : α, h ≤ (lay r).val → col r ≠ c} ≃ β :=
        { toFun := Subtype.val
          invFun := fun c => ⟨c, fun r hr => absurd hr (not_le_of_gt (lay r).isLt)⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      let eα : {r : α // (lay r).val < h} ≃ α :=
        { toFun := Subtype.val
          invFun := fun r => ⟨r, (lay r).isLt⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hne' : (x ∘ eβ.symm) ≠ 0 := fun h0 => hx (by ext c; exact congrFun h0 c.1)
      have hwt' : wt (x ∘ eβ.symm) = wt x := by
        unfold wt; exact Finset.card_bij (fun b _ => eβ.symm b)
          (fun b hb => by simpa using hb) (fun _ _ _ _ he => eβ.symm.injective he)
          (fun a ha => ⟨eβ a, by simpa using ha, rfl⟩)
      have hres := hA (x ∘ eβ.symm) hne' (by simpa [hwt'] using hwt)
      have hAeq : wt (A.mulVec (x ∘ eβ.symm)) =
          wt ((A.submatrix Subtype.val Subtype.val :
            Matrix {r : α // (lay r).val < h} {c : β // ∀ r : α, h ≤ (lay r).val → col r ≠ c} (ZMod 2)).mulVec x) := by
        unfold wt; refine Finset.card_bij (fun r _ => eα.symm r) ?_ (fun _ _ _ _ he => eα.symm.injective he) ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          have heq : (A.submatrix Subtype.val Subtype.val :
              Matrix {r : α // (lay r).val < h} {c : β // ∀ r : α, h ≤ (lay r).val → col r ≠ c} (ZMod 2)).mulVec x (eα.symm r) =
              A.mulVec (x ∘ eβ.symm) r := by
            change ∑ c : {c : β // ∀ r' : α, h ≤ (lay r').val → col r' ≠ c}, A r c.1 * x c =
              ∑ c : β, A r c * x (eβ.symm c)
            exact Equiv.sum_comp eβ (fun c => A r c * x (eβ.symm c))
          rw [heq]; exact hr
        · intro r hr
          refine ⟨eα r, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          have heq : (A.submatrix Subtype.val Subtype.val :
              Matrix {r : α // (lay r).val < h} {c : β // ∀ r : α, h ≤ (lay r).val → col r ≠ c} (ZMod 2)).mulVec x r =
              A.mulVec (x ∘ eβ.symm) (eα r) := by
            change ∑ c : {c : β // ∀ r' : α, h ≤ (lay r').val → col r' ≠ c}, A r.1 c.1 * x c =
              ∑ c : β, A r.1 c * x (eβ.symm c)
            exact Equiv.sum_comp eβ (fun c => A r.1 c * x (eβ.symm c))
          rw [← heq]; exact hr
      rw [hwt', hAeq] at hres; simpa using hres
    | succ j ih =>
      obtain ⟨hAj, hinvj, hκj⟩ := ih (by omega)
      set k := h - j
      set k' := h - (j + 1)
      have hk_succ : k = k' + 1 := by omega
      let l : Fin h := ⟨k', by omega⟩
      have hσk : max 1 ((w : ℝ) ^ 3 / κ ^ 2) ≤ σ / (1 + (D : ℝ) / κ) ^ j := by
        rw [max_eq_right hlam_ge1, le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith [div_nonneg (Nat.cast_nonneg D) (le_of_lt hκ)])
            (by omega)) (by positivity)).trans hge
      let αl := {x : α // lay x = l}
      let αk := {r : α // (lay r).val < k}
      let βk := {c : β // ∀ r : α, k ≤ (lay r).val → col r ≠ c}
      let coll : αl ↪ βk :=
        ⟨fun r => ⟨col r.1, fun r' hr' heq => by
            have hrr := col.injective heq
            have hrl : (lay r').val = k' := by
              rw [hrr, show lay r.1 = l from r.2]
            change k ≤ (lay r').val at hr'
            omega⟩,
          fun _ _ heq => Subtype.ext (col.injective (congrArg Subtype.val heq))⟩
      let Al : Matrix αl βk (ZMod 2) := A.submatrix Subtype.val Subtype.val
      have hAl_exp : ∀ x : βk → ZMod 2, (∀ c, c ∉ Set.range coll → x c = 0) →
          x ≠ 0 → (wt x : ℝ) ≤ σ / (1 + (D : ℝ) / κ) ^ j →
          κ * (wt x : ℝ) ≤ (wt (Al.mulVec x) : ℝ) := by
        intro x hxsupp hxne hwt
        have hres := hAj x hxne hwt
        have hwt_eq : wt (Al.mulVec x) =
            wt ((A.submatrix Subtype.val Subtype.val : Matrix αk βk (ZMod 2)).mulVec x) := by
          unfold wt
          refine Finset.card_bij (fun r _ => (⟨r.1, by
            have hrl : (lay r.1).val = k' := by rw [r.2]
            omega⟩ : αk))
            (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ _ _ he => Subtype.ext (congrArg (fun z : αk => z.1) he)) ?_
          intro r hr
          have hrl : lay r.1 = l := by
            by_contra hne_l
            have hlt : lay r.1 < l := lt_of_le_of_ne (Fin.mk_le_mk.mpr (by have := r.2; omega))
              (fun he => hne_l (Fin.ext (congrArg Fin.val he)))
            have h0 : (A.submatrix Subtype.val Subtype.val : Matrix αk βk (ZMod 2)).mulVec x r = 0 := by
              change ∑ c : βk, A r.1 c.1 * x c = 0
              refine Finset.sum_eq_zero fun c _ => ?_
              by_cases hmem : c ∈ Set.range coll
              · rcases hmem with ⟨a, rfl⟩
                have hz : A r.1 (col a.1) = 0 := hlow r.1 a.1 (a.2.symm ▸ hlt)
                change A r.1 (col a.1) * x (coll a) = 0
                rw [hz, zero_mul]
              · simp [hxsupp c hmem]
            exact (Finset.mem_filter.mp hr).2 h0
          exact ⟨⟨r.1, hrl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩,
            Subtype.ext rfl⟩
        rwa [← hwt_eq] at hres
      have hAl_mat : Al.submatrix id coll = (A.submatrix id col).toSquareBlock lay l := rfl
      have hinv_l : ∀ r : αl, ∃ v : αl → ZMod 2,
          ((A.submatrix id col).toSquareBlock lay l).mulVec v = Pi.single r 1 ∧ (wt v : ℝ) ≤ 1 / κ :=
        fun r => (sparse_last_inverse_block Al coll hw hκ hσk hAl_exp (hAl_mat ▸ hblock l) ⟨r⟩).2 r
      have hκ_l : Nonempty αl → κ ≤ 1 := fun hnel =>
        (sparse_last_inverse_block Al coll hw hκ hσk hAl_exp (hAl_mat ▸ hblock l) hnel).1
      -- Peeling step (Theorem V.5).
      have hAk'_exp : WeakExpGen
          (A.submatrix Subtype.val Subtype.val :
            Matrix {r : α // (lay r).val < k'}
              {c : β // ∀ r : α, k' ≤ (lay r).val → col r ≠ c} (ZMod 2))
          κ (σ / (1 + (D : ℝ) / κ) ^ (j + 1)) := by
        intro x hxne hwt
        let x0 : βk → ZMod 2 := fun c =>
          if hc : ∀ r : α, k' ≤ (lay r).val → col r ≠ c.1 then x ⟨c.1, hc⟩ else 0
        let s : αl → ZMod 2 := fun r => Al.mulVec x0 r
        have hs_wt : wt s ≤ D * wt x := by
          let Sx := Finset.univ.filter fun c : {c : β // ∀ r : α, k' ≤ (lay r).val → col r ≠ c} => x c ≠ 0
          let embK : {c : β // ∀ r : α, k' ≤ (lay r).val → col r ≠ c} ↪ βk :=
            ⟨fun c => ⟨c.1, fun r' hr' => c.2 r' (by omega)⟩,
              fun _ _ he => Subtype.ext (congrArg (fun z : βk => z.1) he)⟩
          have hs_eq : s = ∑ c ∈ Sx, (fun r : αl => A r.1 c.1) := by
            ext r; change ∑ c : βk, A r.1 c.1 * x0 c = _
            rw [Finset.sum_apply, ← Finset.sum_subset (Finset.subset_univ (Sx.map embK))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun c hc => ?_
              have hval : x0 (embK c) = x c := dite_eq_left c.2
              rw [hval, zmod2_ne_zero_eq_one (x c) (Finset.mem_filter.mp hc).2, mul_one]
              rfl
            · intro c _ hc
              by_cases hcond : ∀ r' : α, k' ≤ (lay r').val → col r' ≠ c.1
              · have h0 : x ⟨c.1, hcond⟩ = 0 := by
                  by_contra hnz
                  exact hc (Finset.mem_map.mpr ⟨⟨c.1, hcond⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩, Subtype.ext rfl⟩)
                rw [show x0 c = x ⟨c.1, hcond⟩ from dite_eq_left hcond, h0, mul_zero]
              · rw [show x0 c = 0 from dite_eq_right hcond, mul_zero]
          rw [hs_eq]
          calc wt (∑ c ∈ Sx, (fun r : αl => A r.1 c.1))
              ≤ ∑ c ∈ Sx, wt (fun r : αl => A r.1 c.1) := wt_sum_le _ _
            _ ≤ ∑ c ∈ Sx, wt (fun r : α => A r c.1) :=
                Finset.sum_le_sum fun c _ =>
                  Finset.card_le_card_of_injOn Subtype.val
                    (fun r hr => by simp [(Finset.mem_filter.mp hr).2])
                    (fun _ _ _ _ h => Subtype.ext h)
            _ ≤ ∑ _c ∈ Sx, D := Finset.sum_le_sum fun c _ => hD c.1
            _ = D * wt x := by simp [Sx, wt, mul_comm]
        let u : αl → ZMod 2 :=
          ∑ r ∈ Finset.univ.filter (fun r : αl => s r ≠ 0), Classical.choose (hinv_l r)
        have hTu : ((A.submatrix id col).toSquareBlock lay l).mulVec u = s := by
          ext r; simp only [u, Matrix.mulVec_sum, Finset.sum_apply]
          have hterm : ∀ a ∈ Finset.univ.filter (fun a : αl => s a ≠ 0),
              ((A.submatrix id col).toSquareBlock lay l).mulVec (Classical.choose (hinv_l a)) r =
              if r = a then 1 else 0 :=
            fun a _ => by rw [(Classical.choose_spec (hinv_l a)).1, Pi.single_apply]
          rw [Finset.sum_congr rfl hterm]
          by_cases hsr : s r = 0
          · simp [hsr]
          · simp [zmod2_ne_zero_eq_one (s r) hsr]
        have hu_wt : (wt u : ℝ) ≤ (D : ℝ) / κ * (wt x : ℝ) := by
          calc (wt u : ℝ)
              ≤ ∑ r ∈ Finset.univ.filter (fun r : αl => s r ≠ 0),
                  (wt (Classical.choose (hinv_l r)) : ℝ) := by exact_mod_cast wt_sum_le _ _
            _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : αl => s r ≠ 0), (1 / κ) :=
                Finset.sum_le_sum fun r _ => (Classical.choose_spec (hinv_l r)).2
            _ = (wt s : ℝ) * (1 / κ) := by simp [wt]
            _ ≤ ((D : ℝ) * (wt x : ℝ)) * (1 / κ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hs_wt) (by positivity)
            _ = (D : ℝ) / κ * (wt x : ℝ) := by ring
        let x' : βk → ZMod 2 := x0 + extZeroGen coll u
        have hdisj_u : ∀ c : βk, (∀ r : α, k' ≤ (lay r).val → col r ≠ c.1) →
            extZeroGen coll u c = 0 := fun c hc =>
          Function.extend_apply' u (0 : βk → ZMod 2) c fun ⟨a, ha⟩ => by
            have hrl : (lay a.1).val = k' := by rw [a.2]
            exact hc a.1 (le_of_eq hrl.symm) (congrArg Subtype.val ha)
        have hx'_wt : (wt x' : ℝ) ≤ (1 + (D : ℝ) / κ) * (wt x : ℝ) := by
          have hx0_wt : wt x0 = wt x := by
            unfold wt
            refine Finset.card_bij (fun c hc =>
              (⟨c.1, by
                by_contra hnc
                have hx0z : x0 c = 0 := by simp [x0, hnc]
                exact (Finset.mem_filter.mp hc).2 hx0z⟩ :
                {c : β // ∀ r : α, k' ≤ (lay r).val → col r ≠ c}))
              (fun c hc => by
                have hnc : ∀ r : α, k' ≤ (lay r).val → col r ≠ c.1 := by
                  by_contra h; exact (Finset.mem_filter.mp hc).2 (by simp [x0, h])
                have hnz : x0 c ≠ 0 := (Finset.mem_filter.mp hc).2
                rw [show x0 c = x ⟨c.1, hnc⟩ from dite_eq_left hnc] at hnz
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
              (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : {c : β // ∀ r : α, k' ≤ (lay r).val → col r ≠ c} => z.1) h))
              (fun c hc => ⟨⟨c.1, fun r hr => c.2 r (by omega)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  show x0 ⟨c.1, fun r hr => c.2 r (by omega)⟩ ≠ 0
                  rw [show x0 ⟨c.1, fun r hr => c.2 r (by omega)⟩ = x c from dite_eq_left c.2]
                  exact (Finset.mem_filter.mp hc).2⟩, rfl⟩)
          have hadd : (wt x' : ℝ) ≤ (wt x0 : ℝ) + (wt u : ℝ) := by
            exact_mod_cast (wt_add_le x0 (extZeroGen coll u)).trans (by rw [wt_extZeroGen])
          rw [hx0_wt] at hadd; linarith
        have hx'_ne : x' ≠ 0 := by
          intro h0; apply hxne; ext c
          let ck : βk := ⟨c.1, fun r hr => c.2 r (by omega)⟩
          have hc0 : x' ck = 0 := congrFun h0 ck
          change x0 ck + extZeroGen coll u ck = 0 at hc0
          rw [show x0 ck = x c from dite_eq_left c.2, hdisj_u ck c.2, add_zero] at hc0
          exact hc0
        have hx'_le : (wt x' : ℝ) ≤ σ / (1 + (D : ℝ) / κ) ^ j := by
          calc (wt x' : ℝ) ≤ (1 + (D : ℝ) / κ) * (wt x : ℝ) := hx'_wt
            _ ≤ (1 + (D : ℝ) / κ) * (σ / (1 + (D : ℝ) / κ) ^ (j + 1)) :=
                mul_le_mul_of_nonneg_left hwt (le_of_lt hstep_pos)
            _ = σ / (1 + (D : ℝ) / κ) ^ j := by rw [pow_succ]; field_simp
        have hres := hAj x' hx'_ne hx'_le
        have hrow_eq : ∀ r : αk, (hr : (lay r.1).val < k') →
            (A.submatrix Subtype.val Subtype.val : Matrix αk βk (ZMod 2)).mulVec x' r =
            (A.submatrix Subtype.val Subtype.val :
              Matrix {r : α // (lay r).val < k'}
                {c : β // ∀ r : α, k' ≤ (lay r).val → col r ≠ c} (ZMod 2)).mulVec x ⟨r.1, hr⟩ := by
          intro r hr
          change ∑ c : βk, A r.1 c.1 * (x0 c + extZeroGen coll u c) = _
          simp_rw [mul_add, Finset.sum_add_distrib]
          have h0u : ∑ c : βk, A r.1 c.1 * extZeroGen coll u c = 0 := by
            have hm := congrFun (mulVec_extZeroGen (A.submatrix (fun _ : Unit => r.1) Subtype.val) coll u) ()
            change ∑ c : βk, A r.1 c.1 * extZeroGen coll u c =
              ∑ a : αl, A r.1 (col a.1) * u a at hm
            rw [hm]
            exact Finset.sum_eq_zero fun a _ => by
              have := hlow r.1 a.1 (by rw [a.2]; exact Fin.mk_lt_mk.mpr hr); simp [this]
          let embK : {c : β // ∀ r' : α, k' ≤ (lay r').val → col r' ≠ c} ↪ βk :=
            ⟨fun c => ⟨c.1, fun r' hr' => c.2 r' (by omega)⟩,
              fun _ _ he => Subtype.ext (congrArg (fun z : βk => z.1) he)⟩
          rw [h0u, add_zero, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embK))]
          · rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun c _ => by
              change A r.1 c.1 * x0 (embK c) = A r.1 c.1 * x c
              rw [show x0 (embK c) = x c from dite_eq_left c.2]
          · intro c _ hc
            have hn : ¬ ∀ r' : α, k' ≤ (lay r').val → col r' ≠ c.1 := fun hcond =>
              hc (Finset.mem_map.mpr ⟨⟨c.1, hcond⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            simp [x0, hn]
        have hwt_eq : wt ((A.submatrix Subtype.val Subtype.val : Matrix αk βk (ZMod 2)).mulVec x') =
            wt ((A.submatrix Subtype.val Subtype.val :
              Matrix {r : α // (lay r).val < k'}
                {c : β // ∀ r : α, k' ≤ (lay r).val → col r ≠ c} (ZMod 2)).mulVec x) := by
          have hvan_l : ∀ r : αk, ¬ (lay r.1).val < k' →
              (A.submatrix Subtype.val Subtype.val : Matrix αk βk (ZMod 2)).mulVec x' r = 0 := by
            intro r hge_r
            have hrl : lay r.1 = l := Fin.ext (by
              change (lay r.1).val = k'; have := r.2; omega)
            have hm := congrFun (mulVec_extZeroGen Al coll u) ⟨r.1, hrl⟩
            have hadd : (A.submatrix Subtype.val Subtype.val : Matrix αk βk (ZMod 2)).mulVec x' r =
                Al.mulVec x0 ⟨r.1, hrl⟩ + Al.mulVec (extZeroGen coll u) ⟨r.1, hrl⟩ := by
              change ∑ c : βk, A r.1 c.1 * (x0 c + extZeroGen coll u c) =
                (∑ c : βk, A r.1 c.1 * x0 c) + ∑ c : βk, A r.1 c.1 * extZeroGen coll u c
              simp_rw [mul_add, Finset.sum_add_distrib]
            rw [hadd, hm, hAl_mat, hTu]; exact zmod2_add_self _
          unfold wt
          refine Finset.card_bij (fun r hr => (⟨r.1, by
            by_contra hge_r; exact (Finset.mem_filter.mp hr).2 (hvan_l r hge_r)⟩ :
            {r : α // (lay r).val < k'}))
            (fun r hr => by
              have hlt_r : (lay r.1).val < k' := by
                by_contra hge_r; exact (Finset.mem_filter.mp hr).2 (hvan_l r hge_r)
              have hnz := (Finset.mem_filter.mp hr).2
              rw [hrow_eq r hlt_r] at hnz
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
            (fun _ _ _ _ he => Subtype.ext (congrArg (fun z : {r : α // (lay r).val < k'} => z.1) he))
            (fun r hr => ⟨⟨r.1, by have := r.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hrow_eq ⟨r.1, by have := r.2; omega⟩ r.2]
                exact (Finset.mem_filter.mp hr).2⟩, Subtype.ext rfl⟩)
        have hx_le_x' : (wt x : ℝ) ≤ (wt x' : ℝ) := by
          let embK : {c : β // ∀ r' : α, k' ≤ (lay r').val → col r' ≠ c} → βk :=
            fun c => ⟨c.1, fun r' hr' => c.2 r' (by omega)⟩
          exact_mod_cast Finset.card_le_card_of_injOn embK
            (fun c hc => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change x0 (embK c) + extZeroGen coll u (embK c) ≠ 0
              rw [show x0 (embK c) = x c from dite_eq_left c.2, hdisj_u (embK c) c.2, add_zero]
              exact (Finset.mem_filter.mp hc).2⟩))
            (fun _ _ _ _ he => Subtype.ext (congrArg (fun z : βk => z.1) he))
        rw [hwt_eq] at hres
        exact (mul_le_mul_of_nonneg_left hx_le_x' (le_of_lt hκ)).trans hres
      refine ⟨hAk'_exp, ?_, ?_⟩
      · intro l' hl' r
        by_cases heq : l' = l
        · subst heq; exact hinv_l r
        · exact hinvj l' (by
            have : l'.val ≠ k' := fun hv => heq (Fin.ext hv); omega) r
      · intro l' hl' hnel'
        by_cases heq : l' = l
        · subst heq; exact hκ_l hnel'
        · exact hκj l' (by
            have : l'.val ≠ k' := fun hv => heq (Fin.ext hv); omega) hnel'
  obtain ⟨_, hall_inv, hall_κ⟩ := hdown h le_rfl
  rw [Nat.sub_self] at hall_inv hall_κ
  rcases hne_α with ⟨a0⟩
  have hD_pos : 1 ≤ D := by
    by_contra h0; push Not at h0
    have hD0 : D = 0 := by omega
    obtain ⟨b0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card β)
    let e0 : β → ZMod 2 := Pi.single (M := fun _ => ZMod 2) b0 1
    have hwt0 : wt (A.mulVec e0) = 0 := by
      have : ∀ r : α, A r b0 = 0 := fun r => by
        by_contra hne'
        have hc : 1 ≤ wt (fun i : α => A i b0) :=
          Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
        have := hD b0; omega
      have hzero : A.mulVec e0 = 0 := by ext r; rw [Matrix.mulVec_single_one]; exact this r
      rw [hzero, wt_zero]
    have hres := hA e0 (fun h0' => (one_ne_zero : (1 : ZMod 2) ≠ 0) (by
      have := congrFun h0' b0; simp [e0] at this))
      (by simpa [e0, wt_pi_single _ (one_ne_zero : (1 : ZMod 2) ≠ 0)] using hσ)
    rw [hwt0, Nat.cast_zero, wt_pi_single _ (one_ne_zero : (1 : ZMod 2) ≠ 0), Nat.cast_one, mul_one] at hres
    linarith
  have hκ_le1 : κ ≤ 1 := hall_κ (lay a0) (Nat.zero_le _) ⟨⟨a0, rfl⟩⟩
  -- Forward substitution (Theorem V.5) + dichotomy (Lemma V.1).
  let M : Matrix α α (ZMod 2) := A.submatrix id col
  have hM_col_le : ∀ r0 : α, ∃ v : α → ZMod 2, M.mulVec v = Pi.single r0 1 ∧ (wt v : ℝ) ≤ 1 / κ := by
    intro r0
    let buildV : ∀ (ℓ : ℕ), ℓ ≤ h → (α → ZMod 2) := fun ℓ _hℓ =>
      Nat.rec (0 : α → ZMod 2) (fun m vm =>
        if hm : m < h then
          let lm : Fin h := ⟨m, hm⟩
          let rhs : {x : α // lay x = lm} → ZMod 2 := fun r =>
            Pi.single (M := fun _ => ZMod 2) r0 (1 : ZMod 2) r.1 + M.mulVec vm r.1
          let um : {x : α // lay x = lm} → ZMod 2 :=
            ∑ r ∈ Finset.univ.filter (fun r => rhs r ≠ 0),
              Classical.choose (hall_inv lm (Nat.zero_le _) r)
          fun c => if hc : lay c = lm then um ⟨c, hc⟩ else vm c
        else vm) ℓ
    have hbuild_spec : ∀ ℓ (hℓ : ℓ ≤ h),
        (∀ c : α, ℓ ≤ (lay c).val → buildV ℓ hℓ c = 0) ∧
        (∀ r : α, (lay r).val < ℓ → M.mulVec (buildV ℓ hℓ) r =
          Pi.single (M := fun _ => ZMod 2) r0 (1 : ZMod 2) r) ∧
        (wt (buildV ℓ hℓ) : ℝ) ≤
          (1 / κ) * (((1 + (D : ℝ) / κ) ^ ℓ - 1) / ((D : ℝ) / κ)) := by
      intro ℓ hℓ
      induction ℓ with
      | zero => refine ⟨fun _ _ => rfl, fun r hr => absurd hr (by omega), by simp [buildV, wt_zero]⟩
      | succ m ih =>
        obtain ⟨hvan, hsat, hwtm⟩ := ih (by omega)
        have hm : m < h := by omega
        let lm : Fin h := ⟨m, hm⟩
        let vm := buildV m (by omega)
        let rhs : {x : α // lay x = lm} → ZMod 2 := fun r =>
          Pi.single (M := fun _ => ZMod 2) r0 (1 : ZMod 2) r.1 + M.mulVec vm r.1
        let um : {x : α // lay x = lm} → ZMod 2 :=
          ∑ r ∈ Finset.univ.filter (fun r => rhs r ≠ 0),
            Classical.choose (hall_inv lm (Nat.zero_le _) r)
        have hstep_eq : buildV (m + 1) hℓ =
            fun c => if hc : lay c = lm then um ⟨c, hc⟩ else vm c := by
          change (if hm' : m < h then _ else _) = _; rw [dite_eq_left hm]
        have hstep_add : ∀ r : α, M.mulVec (buildV (m + 1) hℓ) r =
            M.mulVec vm r + ∑ c : {x : α // lay x = lm}, M r c.1 * um c := by
          intro r
          rw [hstep_eq]
          change ∑ c : α, M r c * (if hc : lay c = lm then um ⟨c, hc⟩ else vm c) =
            (∑ c : α, M r c * vm c) + ∑ c : {x : α // lay x = lm}, M r c.1 * um c
          have hdiff : ∀ c : α,
              M r c * (if hc : lay c = lm then um ⟨c, hc⟩ else vm c) =
              M r c * vm c + if hc : lay c = lm then M r c * um ⟨c, hc⟩ else 0 := by
            intro c; by_cases hc : lay c = lm
            · rw [dite_eq_left hc, dite_eq_left hc, show vm c = 0 from hvan c (by rw [hc]),
                mul_zero, zero_add]
            · rw [dite_eq_right hc, dite_eq_right hc, add_zero]
          simp_rw [hdiff, Finset.sum_add_distrib]
          congr 1
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun c : α => lay c = lm))]
          · exact Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
              (fun c hc => by simp [(Finset.mem_filter.mp hc).2])
          · intro c _ hc; simp [show lay c ≠ lm by simpa using hc]
        refine ⟨?_, ?_, ?_⟩
        · intro c hc
          rw [hstep_eq]
          dsimp only
          rw [dite_eq_right (fun he : lay c = lm => by
            have hv : (lay c).val = m := by rw [he]
            omega)]
          exact hvan c (by omega)
        · intro r hr
          rw [hstep_add r]
          by_cases hrm : (lay r).val < m
          · have h0 : ∑ c : {x : α // lay x = lm}, M r c.1 * um c = 0 :=
              Finset.sum_eq_zero fun c _ => by
                have := hlow r c.1 (by rw [c.2]; exact Fin.mk_lt_mk.mpr hrm)
                change A r (col c.1) = 0 at this; simp [M, this]
            rw [h0, add_zero]; exact hsat r hrm
          · have hrl : lay r = lm := Fin.ext (by change (lay r).val = m; omega)
            have hTu : ∑ c : {x : α // lay x = lm}, M r c.1 * um c = rhs ⟨r, hrl⟩ := by
              change ((A.submatrix id col).toSquareBlock lay lm).mulVec um ⟨r, hrl⟩ = rhs ⟨r, hrl⟩
              simp only [um, Matrix.mulVec_sum, Finset.sum_apply]
              have hterm : ∀ a ∈ Finset.univ.filter (fun a : {x : α // lay x = lm} => rhs a ≠ 0),
                  ((A.submatrix id col).toSquareBlock lay lm).mulVec
                    (Classical.choose (hall_inv lm (Nat.zero_le _) a)) ⟨r, hrl⟩ =
                  if (⟨r, hrl⟩ : {x : α // lay x = lm}) = a then 1 else 0 :=
                fun a _ => by rw [(Classical.choose_spec (hall_inv lm (Nat.zero_le _) a)).1, Pi.single_apply]
              rw [Finset.sum_congr rfl hterm]
              by_cases hsr : rhs ⟨r, hrl⟩ = 0
              · simp [hsr]
              · simp [zmod2_ne_zero_eq_one _ hsr]
            rw [hTu]; dsimp only [rhs]
            rw [add_comm (Pi.single r0 1 r), ← add_assoc, zmod2_add_self, zero_add]
        · have hstep_wt : wt (buildV (m + 1) hℓ) ≤ wt vm + wt um := by
            rw [hstep_eq]
            let : DecidablePred fun c : α => vm c ≠ 0 := Classical.decPred _
            let : DecidablePred fun c : {x : α // lay x = lm} => um c ≠ 0 := Classical.decPred _
            let s_vm : Finset α := Finset.univ.filter fun c : α => vm c ≠ 0
            let s_um : Finset {x : α // lay x = lm} := Finset.univ.filter fun c => um c ≠ 0
            have hcard_vm : s_vm.card = wt vm := by unfold wt; congr 1; ext c; simp [s_vm]
            have hcard_um : s_um.card = wt um := by unfold wt; congr 1; ext c; simp [s_um]
            rw [← hcard_vm, ← hcard_um]
            refine (Finset.card_le_card (t := s_vm ∪ s_um.image Subtype.val) ?_).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
            intro c hc
            have hne := (Finset.mem_filter.mp hc).2
            dsimp only at hne
            by_cases hcm : lay c = lm
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨c, hcm⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
              rwa [dite_eq_left hcm] at hne
            · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              rwa [dite_eq_right hcm] at hne
          have hum_wt : (wt um : ℝ) ≤ (1 / κ) * (1 + (D : ℝ) * (wt vm : ℝ)) := by
            calc (wt um : ℝ) ≤ ∑ r ∈ Finset.univ.filter (fun r => rhs r ≠ 0),
                    (wt (Classical.choose (hall_inv lm (Nat.zero_le _) r)) : ℝ) := by
                  exact_mod_cast wt_sum_le _ _
              _ ≤ ∑ _r ∈ Finset.univ.filter (fun r => rhs r ≠ 0), (1 / κ) :=
                  Finset.sum_le_sum fun r _ => (Classical.choose_spec (hall_inv lm (Nat.zero_le _) r)).2
              _ = (wt rhs : ℝ) * (1 / κ) := by simp [wt]
              _ ≤ (1 + (D : ℝ) * (wt vm : ℝ)) * (1 / κ) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  have hrhs : wt rhs ≤ 1 + D * wt vm := by
                    calc wt rhs ≤ wt (fun r : {x : α // lay x = lm} =>
                            Pi.single (M := fun _ => ZMod 2) r0 (1 : ZMod 2) r.1) +
                          wt (fun r : {x : α // lay x = lm} => M.mulVec vm r.1) := wt_add_le _ _
                      _ ≤ 1 + D * wt vm := by
                          refine Nat.add_le_add ?_ ?_
                          · calc _ ≤ wt (Pi.single (M := fun _ => ZMod 2) r0 (1 : ZMod 2)) :=
                                  Finset.card_le_card_of_injOn Subtype.val
                                    (fun r hr => Finset.mem_coe.mpr (Finset.mem_filter.mpr
                                      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩))
                                    (fun _ _ _ _ h => Subtype.ext h)
                              _ = 1 := wt_pi_single r0 (one_ne_zero : (1 : ZMod 2) ≠ 0)
                          · let Sv := Finset.univ.filter fun c : α => vm c ≠ 0
                            have hmv : (fun r : {x : α // lay x = lm} => M.mulVec vm r.1) =
                                ∑ c ∈ Sv, (fun r => M r.1 c) := by
                              ext r; change ∑ c : α, M r.1 c * vm c = _
                              rw [Finset.sum_apply, ← Finset.sum_subset (Finset.subset_univ Sv)]
                              · exact Finset.sum_congr rfl fun c hc => by
                                  simp [zmod2_ne_zero_eq_one _ (Finset.mem_filter.mp hc).2]
                              · intro c _ hc; simp [show vm c = 0 by simpa [Sv] using hc]
                            rw [hmv]
                            calc wt (∑ c ∈ Sv, (fun r : {x : α // lay x = lm} => M r.1 c))
                                ≤ ∑ c ∈ Sv, wt (fun r : {x : α // lay x = lm} => M r.1 c) := wt_sum_le _ _
                              _ ≤ ∑ c ∈ Sv, wt (fun r : α => A r (col c)) :=
                                  Finset.sum_le_sum fun c _ =>
                                    Finset.card_le_card_of_injOn Subtype.val
                                      (fun r hr => Finset.mem_coe.mpr (Finset.mem_filter.mpr
                                        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩))
                                      (fun _ _ _ _ h => Subtype.ext h)
                              _ ≤ ∑ _c ∈ Sv, D := Finset.sum_le_sum fun c _ => hD (col c)
                              _ = D * wt vm := by simp [Sv, wt, mul_comm]
                  exact_mod_cast hrhs
              _ = (1 / κ) * (1 + (D : ℝ) * (wt vm : ℝ)) := by ring
          have hwt_r : (wt (buildV (m + 1) hℓ) : ℝ) ≤ (wt vm : ℝ) + (wt um : ℝ) := by
            exact_mod_cast hstep_wt
          have hDk_pos : (0 : ℝ) < (D : ℝ) / κ := div_pos (by exact_mod_cast hD_pos) hκ
          have hstep_rhs : (1 / κ) * (1 + (D : ℝ) * (wt vm : ℝ)) =
              1 / κ + (D : ℝ) / κ * (wt vm : ℝ) := by ring
          calc (wt (buildV (m + 1) hℓ) : ℝ)
              ≤ (wt vm : ℝ) + (1 / κ) + ((D : ℝ) / κ) * (wt vm : ℝ) := by
                linarith [hwt_r, hum_wt, hstep_rhs]
            _ = (1 + (D : ℝ) / κ) * (wt vm : ℝ) + (1 / κ) := by ring
            _ ≤ (1 + (D : ℝ) / κ) *
                ((1 / κ) * (((1 + (D : ℝ) / κ) ^ m - 1) / ((D : ℝ) / κ))) + (1 / κ) := by
                have := mul_le_mul_of_nonneg_left hwtm (le_of_lt hstep_pos)
                linarith
            _ = (1 / κ) * (((1 + (D : ℝ) / κ) ^ (m + 1) - 1) / ((D : ℝ) / κ)) := by
                rw [pow_succ]; field_simp [ne_of_gt hDk_pos]; ring
    obtain ⟨_, hsat, hwt_v⟩ := hbuild_spec h le_rfl
    let v := buildV h le_rfl
    have hMv : M.mulVec v = Pi.single r0 1 := by ext r; exact hsat r (lay r).isLt
    have hv_le_σ : (wt v : ℝ) ≤ σ := by
      have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      have h1w2 : (1 : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith
      have h1w3 : (1 : ℝ) ≤ (w : ℝ) ^ 3 := by nlinarith
      have h1k : 1 / κ ≤ (w : ℝ) ^ 3 / κ ^ 2 := by
        rw [div_le_div_iff₀ hκ (by positivity)]; nlinarith [hκ_le1, h1w3]
      have hDk_ge1 : (1 : ℝ) ≤ (D : ℝ) / κ := by
        rw [one_le_div hκ]; linarith [show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD_pos]
      have hgeom_le : (((1 + (D : ℝ) / κ) ^ h - 1) / ((D : ℝ) / κ)) ≤ (1 + (D : ℝ) / κ) ^ h := by
        have h1 : (((1 + (D : ℝ) / κ) ^ h - 1) / ((D : ℝ) / κ)) ≤ (1 + (D : ℝ) / κ) ^ h - 1 :=
          div_le_self (sub_nonneg.mpr (one_le_pow₀ (by linarith))) hDk_ge1
        linarith
      exact hwt_v.trans ((mul_le_mul h1k hgeom_le
        (div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (by linarith))
        (by positivity)).trans hge)
    have hve_ne : extZeroGen col v ≠ 0 := fun h0 => by
      have hv0 : v = 0 := by
        ext c; have := congrFun h0 (col c); simpa [extZeroGen, col.injective.extend_apply] using this
      rw [hv0, Matrix.mulVec_zero] at hMv
      exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using (congrFun hMv r0).symm)
    have hexp_v := hA (extZeroGen col v) hve_ne (by rwa [wt_extZeroGen])
    rw [wt_extZeroGen, mulVec_extZeroGen, hMv, wt_pi_single _ one_ne_zero, Nat.cast_one] at hexp_v
    exact ⟨v, hMv, (le_div_iff₀ hκ).mpr (by linarith)⟩
  -- Codeword step (Theorem V.5): pick `b0 ∉ range col` and construct a nonzero codeword of weight `≤ 1 + D / κ ≤ σ`.
  have hex_b0 : ∃ b0 : β, b0 ∉ Set.range col := by
    by_contra h; push Not at h
    have := Fintype.card_le_of_surjective col h; omega
  rcases hex_b0 with ⟨b0, hb0⟩
  let S0 := Finset.univ.filter fun r : α => A r b0 ≠ 0
  let v0 : α → ZMod 2 := ∑ r ∈ S0, Classical.choose (hM_col_le r)
  have hMv0 : M.mulVec v0 = fun r => A r b0 := by
    ext r; simp only [v0, Matrix.mulVec_sum, Finset.sum_apply]
    have hterm : ∀ a ∈ S0, M.mulVec (Classical.choose (hM_col_le a)) r = if r = a then 1 else 0 :=
      fun a _ => by rw [(Classical.choose_spec (hM_col_le a)).1, Pi.single_apply]
    rw [Finset.sum_congr rfl hterm]
    by_cases hAr : A r b0 = 0
    · simp [S0, hAr]
    · simp [S0, zmod2_ne_zero_eq_one (A r b0) hAr]
  let c0 : β → ZMod 2 := Pi.single (M := fun _ => ZMod 2) b0 1 + extZeroGen col v0
  have hc0_ne : c0 ≠ 0 := fun h0 => by
    have := congrFun h0 b0
    simp [c0, extZeroGen, Function.extend_apply' v0 (0 : β → ZMod 2) b0 hb0] at this
  have hc0_ker : A.mulVec c0 = 0 := by
    ext r
    have hadd : A.mulVec c0 r = A.mulVec (Pi.single (M := fun _ => ZMod 2) b0 1) r +
        A.mulVec (extZeroGen col v0) r := by
      simp [c0, Matrix.mulVec_add]
    rw [hadd, Matrix.mulVec_single_one, mulVec_extZeroGen, hMv0]
    exact zmod2_add_self _
  have hc0_wt : (wt c0 : ℝ) ≤ 1 + (D : ℝ) / κ := by
    have hv0_wt : (wt v0 : ℝ) ≤ (D : ℝ) / κ := by
      calc (wt v0 : ℝ) ≤ ∑ r ∈ S0, (wt (Classical.choose (hM_col_le r)) : ℝ) := by
            exact_mod_cast wt_sum_le _ _
        _ ≤ ∑ _r ∈ S0, (1 / κ) := Finset.sum_le_sum fun r _ => (Classical.choose_spec (hM_col_le r)).2
        _ = (S0.card : ℝ) * (1 / κ) := by simp
        _ ≤ (D : ℝ) * (1 / κ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hD b0) (by positivity)
        _ = (D : ℝ) / κ := by ring
    have hadd : (wt c0 : ℝ) ≤ 1 + (wt v0 : ℝ) := by
      have h1 := wt_add_le (Pi.single (M := fun _ => ZMod 2) b0 1) (extZeroGen col v0)
      rw [wt_pi_single _ (one_ne_zero : (1 : ZMod 2) ≠ 0), wt_extZeroGen] at h1
      exact_mod_cast h1
    linarith
  have hc0_le_σ : (wt c0 : ℝ) ≤ σ := by
    have hpow1 : 1 + (D : ℝ) / κ ≤ (1 + (D : ℝ) / κ) ^ h := by
      simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + (D : ℝ) / κ by
        linarith [div_nonneg (Nat.cast_nonneg D) (le_of_lt hκ)]) hh_pos
    calc (wt c0 : ℝ) ≤ 1 + (D : ℝ) / κ := hc0_wt
      _ ≤ 1 * (1 + (D : ℝ) / κ) ^ h := by linarith
      _ ≤ ((w : ℝ) ^ 3 / κ ^ 2) * (1 + (D : ℝ) / κ) ^ h :=
          mul_le_mul_of_nonneg_right hlam_ge1 (by positivity)
      _ ≤ σ := hge
  have hcontra := hA c0 hc0_ne hc0_le_σ
  rw [hc0_ker, wt_zero, Nat.cast_zero] at hcontra
  have hc0_pos : (0 : ℝ) < (wt c0 : ℝ) := by
    have hb0_mem : c0 b0 ≠ 0 := by
      simp [c0, extZeroGen, Function.extend_apply' v0 (0 : β → ZMod 2) b0 hb0]
    have : 0 < wt c0 := Finset.card_pos.mpr ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0_mem⟩⟩
    exact_mod_cast this
  linarith [mul_pos hκ hc0_pos]

/-- **Accumulate Theorem (Layer Bound):** `σ < (w³ / κ²) · (1 + D / κ)^h`. -/
theorem accumulate_layer_bound {m n h D w : ℕ} {κ σ : ℝ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hmn : m < n) (hD : ∀ j, colWt A j ≤ D) (hw : 1 ≤ w)
    (hκ : 0 < κ) (hσ : 1 ≤ σ) (hA : WeaklyExpanding A κ σ)
    (col : Fin m ↪ Fin n) (lay : Fin m → Fin h)
    (hlow : ∀ r c, lay r < lay c → A r (col c) = 0)
    (hblock : ∀ l : Fin h, IsCommMonomialMat ((A.submatrix id col).toSquareBlock lay l) w) :
    σ < ((w : ℝ) ^ 3 / κ ^ 2) * (1 + (D : ℝ) / κ) ^ h :=
  accumulate_gen A (by simpa using hmn) hD hw hκ hσ hA col lay hlow hblock

end
end QLDPCEncodingBarriers
end

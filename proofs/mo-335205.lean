import OMAStatements.S_mo_335205

-- A square presentation of size m is possible exactly when A can be
-- completed to an invertible matrix by adjoining m rows and m columns.
-- The opposite corner of the inverse supplies the new relations.
-- Related comparison-map idea: @PianothShaveck, LTS notes 2400794 and 2401322.

open Matrix OMA.S_mo_335205

namespace Completion335205

lemma all_ok {α : Type} (s : Finset α) (p : α → Bool) :
    allChecked s p = true ↔ ∀ i ∈ s, p i = true := by
  simp [allChecked, Finset.filter_eq_empty_iff]

lemma power_eq (x y : R) (e : ℤ) : (x * y).coeff e = atPower x y e := by
  simp only [AddMonoidAlgebra.mul_def, Finsupp.sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, atPower]

lemma checked {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι R) :
    checkProduct X Y = true ↔ X * Y = 1 := by
  simp only [checkProduct, all_ok, Finset.mem_univ, forall_true_left, decide_eq_true_eq]
  have eqn (i j : ι) (e : ℤ) :
      ((X * Y) i j).coeff e = ∑ k, atPower (X i k) (Y k j) e := by
    rw [Matrix.mul_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun k _ => power_eq _ _ _
  have unit (i j : ι) (e : ℤ) :
      ((1 : Matrix ι ι R) i j).coeff e = if i = j ∧ e = 0 then 1 else 0 := by
    rw [Matrix.one_apply]
    by_cases hij : i = j
    · rw [if_pos hij]
      change (Finsupp.single 0 (1 : ℤ)) e = _
      simp [hij, Finsupp.single_apply, eq_comm]
    · simp [hij]
  constructor
  · intro h
    ext i j e
    rw [eqn, unit]
    by_cases he : e ∈ insert (0 : ℤ) (Finset.univ.biUnion fun k => exps (X i k) (Y k j))
    · exact h i j e he
    have ne : e ≠ 0 := fun h0 => he (by simp [h0])
    rw [if_neg (fun z => ne z.2)]
    refine Finset.sum_eq_zero fun k hk => ?_
    unfold atPower
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => if_neg ?_
    intro hab
    exact he (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨k, hk, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, hab⟩⟩⟩))
  · intro h i j e _
    rw [← eqn, h, unit]

variable {M : Type} [AddCommGroup M] [Module R M] {n m : ℕ}
  {A : Mat n n} {B : Mat m m}

lemma blocks {P C : Mat n m} {D Q : Mat m n} {K : Mat m m} {H : Mat n n} :
    fromBlocks A P D K * fromBlocks H C Q B = 1 ↔
    A * H + P * Q = 1 ∧ A * C + P * B = 0 ∧ D * H + K * Q = 0 ∧ D * C + K * B = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]

lemma sound (ha : Presents M A) {P C : Mat n m} {D Q : Mat m n}
    {K : Mat m m} {H : Mat n n}
    (h : fromBlocks A P D K * fromBlocks H C Q B = 1) : Presents M B := by
  obtain ⟨ainj, f, fs, fe⟩ := ha
  obtain ⟨h1, h2, _, h4⟩ := blocks.mp h
  have rev := mul_eq_one_comm.mp h
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at rev
  obtain ⟨_, _, h5, h6⟩ := rev
  have van (x : Vec n) : f (A *ᵥ x) = 0 := (fe _).2 ⟨x, rfl⟩
  have rel (y : Vec m) : A *ᵥ C *ᵥ y + P *ᵥ B *ᵥ y = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, h2, zero_mulVec]
  constructor
  · intro u v huv
    have hc : C *ᵥ u = C *ᵥ v := ainj (by
      apply add_right_cancel (b := P *ᵥ B *ᵥ v)
      rw [← huv, rel, huv, rel])
    have recov (z : Vec m) : D *ᵥ C *ᵥ z + K *ᵥ B *ᵥ z = z := by
      rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, h4, one_mulVec]
    exact (recov u).symm.trans (by rw [hc, huv, recov])
  · refine ⟨f.comp (toLin' P), ?_, ?_⟩
    · intro z
      obtain ⟨x, rfl⟩ := fs z
      refine ⟨Q *ᵥ x, ?_⟩
      change f (P *ᵥ Q *ᵥ x) = f x
      have hx : A *ᵥ H *ᵥ x + P *ᵥ Q *ᵥ x = x := by
        rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, h1, one_mulVec]
      simpa only [map_add, van, zero_add] using congrArg f hx
    · intro x
      change f (P *ᵥ x) = 0 ↔ _
      rw [fe]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨K *ᵥ x - D *ᵥ y, ?_⟩
        have hv : Q *ᵥ A *ᵥ y + B *ᵥ D *ᵥ y = 0 := by
          rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, h5, zero_mulVec]
        rw [hy] at hv
        rw [mulVec_sub, ← neg_eq_of_add_eq_zero_right hv, sub_neg_eq_add, add_comm,
          mulVec_mulVec, mulVec_mulVec, ← add_mulVec, h6, one_mulVec]
      · rintro ⟨y, rfl⟩
        exact ⟨-(C *ᵥ y), by rw [mulVec_neg, neg_eq_of_add_eq_zero_right (rel y)]⟩

lemma liftMap {d : ℕ} (f : Vec n →ₗ[R] M) (hf : Function.Surjective f)
    (g : Vec d →ₗ[R] M) : ∃ P : Mat n d, ∀ v, f (P *ᵥ v) = g v := by
  obtain ⟨p, hp⟩ := Module.projective_lifting_property f g hf
  obtain ⟨P, rfl⟩ := (Matrix.toLin' : Mat n d ≃ₗ[R] (Vec d →ₗ[R] Vec n)).surjective p
  exact ⟨P, fun v => LinearMap.congr_fun hp v⟩

lemma factor {d : ℕ} (f : Vec n →ₗ[R] M)
    (fe : ∀ x, f x = 0 ↔ ∃ y, A *ᵥ y = x)
    (T : Mat n d) (ht : ∀ v, f (T *ᵥ v) = 0) : ∃ U : Mat n d, A * U = T := by
  let g := (toLin' T).codRestrict (toLin' A).range
    (fun v => (fe _).mp (ht v))
  obtain ⟨U, hu⟩ := liftMap (toLin' A).rangeRestrict
    (toLin' A).surjective_rangeRestrict g
  refine ⟨U, Matrix.mulVec_injective (funext fun v => ?_)⟩
  rw [← mulVec_mulVec]
  exact congrArg Subtype.val (hu v)

lemma cancelMat {d : ℕ} (hi : Function.Injective A.mulVec)
    {X Y : Mat n d} (h : A * X = A * Y) : X = Y := by
  apply Matrix.mulVec_injective
  funext v
  apply hi
  rw [mulVec_mulVec, mulVec_mulVec, h]

lemma complete (ha : Presents M A) (hb : Presents M B) :
    ∃ t : Trial n, test A t = some ⟨m, B⟩ := by
  obtain ⟨_, f, fs, fe⟩ := ha
  obtain ⟨bi, g, gs, ge⟩ := hb
  obtain ⟨P, hp⟩ := liftMap f fs g
  obtain ⟨Q, hq⟩ := liftMap g gs f
  obtain ⟨H, hh⟩ := factor f fe (1 - P * Q) (by
    intro v
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, map_sub, hp, hq, sub_self])
  obtain ⟨C, hc⟩ := factor f fe (-(P * B)) (by
    intro v
    rw [neg_mulVec, ← mulVec_mulVec, map_neg, hp, (ge _).mpr ⟨v, rfl⟩, neg_zero])
  obtain ⟨D, hd⟩ := factor g ge (-(Q * A)) (by
    intro v
    rw [neg_mulVec, ← mulVec_mulVec, map_neg, hq, (fe _).mpr ⟨v, rfl⟩, neg_zero])
  obtain ⟨K, hk⟩ := factor g ge (1 - Q * P) (by
    intro v
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, map_sub, hq, hp, sub_self])
  refine ⟨⟨m, P, D, K, H, C, Q, B⟩, ?_⟩
  have inv : fromBlocks A P D K * fromBlocks H C Q B = 1 := by
    refine blocks.mpr ⟨by rw [hh, sub_add_cancel], by rw [hc, neg_add_cancel], ?_, ?_⟩
    · apply cancelMat bi
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc B K, hd, hk,
        Matrix.neg_mul, Matrix.mul_assoc, hh, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_zero]
      abel
    · apply cancelMat bi
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc B K, hd, hk,
        Matrix.neg_mul, Matrix.mul_assoc, hc, Matrix.mul_neg, neg_neg,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_one]
      abel
  simp only [test, checked, inv, if_true]

lemma valid (ha : Presents M A) (k : ℕ) : Presents M (search A k).2 := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [search]
    cases (codes n).decode k with
    | none => exact ih
    | some t =>
      obtain ⟨d, P, D, K, H, C, Q, B⟩ := t
      change Presents M (offer (search A k) (if checkProduct (fromBlocks A P D K)
        (fromBlocks H C Q B) then some ⟨d, B⟩ else none)).2
      by_cases h : checkProduct (fromBlocks A P D K) (fromBlocks H C Q B) = true
      · rw [if_pos h]
        simp only [offer]
        by_cases smaller : d < (search A k).1
        · rw [if_pos smaller]
          exact sound ha ((checked _ _).mp h)
        · rw [if_neg smaller]
          exact ih
      · rw [if_neg h]
        exact ih

lemma improves (A : Mat n n) : Antitone (fun k => (search A k).1) := by
  apply antitone_nat_of_succ_le
  intro k
  simp only [search]
  cases ((codes n).decode k).bind (test A) with
  | none => exact le_rfl
  | some v =>
    simp only [offer]
    split
    · exact le_of_lt (by assumption)
    · exact le_rfl

lemma reaches (ha : Presents M A) (hb : Presents M B) :
    ∃ k, (search A k).1 ≤ m := by
  obtain ⟨t, ht⟩ := complete ha hb
  refine ⟨(codes n).encode t + 1, ?_⟩
  rw [search, (codes n).encodek, Option.bind_some, ht]
  simp only [offer]
  split
  · exact le_rfl
  · exact le_of_not_gt (by assumption)

end Completion335205

open Completion335205

theorem OMA.solution : type_of% @OMA.S_mo_335205.main := by
  intro M _ _ n A ha
  refine ⟨valid ha, improves A, ?_⟩
  classical
  have ex : ∃ m, ∃ B : Mat m m, Presents M B := ⟨n, A, ha⟩
  obtain ⟨B, hb⟩ := Nat.find_spec ex
  obtain ⟨N, hn⟩ := reaches ha hb
  refine ⟨N, fun k hk m T ht => ?_⟩
  exact (improves A hk).trans (hn.trans (Nat.find_min' ex ⟨T, ht⟩))

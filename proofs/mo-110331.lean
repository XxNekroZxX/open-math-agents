import OMAStatements.S_mo_110331

open OMA.S_mo_110331

namespace Cayley110331

variable {G X R : Type} [Group G] [DecidableEq G] [DecidableEq X]
  [Fintype R] (s : X → G) (r : R → Word X)

lemma zero_sphere : (0 : Chain G R) ∈ spheres s r := by
  constructor
  · simp [Supported]
  · ext
    simp [boundary]

variable [Fintype X]

lemma strict_fails : ¬ EventuallySpheres s r (· > ·) := by
  rintro ⟨n, hn⟩
  have h := zero_sphere s r
  have hz : (0 : Chain G R) ∈ region s r ((n : ℝ) + 1) (· > ·) := by
    rw [hn _ (by linarith)]
    exact h
  have bad := hz.2 0 h
  simp [h.2, mass] at bad

lemma mass_nonneg {D I : Type} [Fintype I] (x : Chain D I) : 0 ≤ mass x := by
  exact finsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma filling_iff : Stabilizes s r ↔ LinearFilling s r := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, fun x hx => ?_⟩
    by_cases h : x ∈ spheres s r
    · refine ⟨-x, ⟨?_, ?_⟩, ?_⟩
      · simpa [Supported] using h.1
      · have he : boundary s r (-x) = -boundary s r x := by
          ext a b
          simp [boundary, neg_mul, Finset.sum_neg_distrib, finsum_neg_distrib]
        rw [he, h.2, neg_zero]
      · simp [h.2, mass]
    · by_contra! hbad
      apply h
      rw [← hn (↑(n + 1 : ℕ)) (by simp)]
      exact Or.inl ⟨hx, fun y hy => hbad y hy⟩
  · rintro ⟨L, hL⟩
    refine ⟨L, fun k hk => Set.Subset.antisymm ?_ Set.subset_union_right⟩
    rintro x (hx | hx)
    · obtain ⟨y, hy, h⟩ := hL x hx.1
      exact False.elim ((not_lt_of_ge (h.trans
        (mul_le_mul_of_nonneg_right hk.le (mass_nonneg _)))) (hx.2 y hy))
    · exact hx

-- The presentation with relators a and aab kills both generators.
-- Its boundary is the shear (u,v) ↦ (u+2v,v).
abbrev gen : Bool → Unit := fun _ => ()
def rel : Bool → Word Bool
  | false => [(false, true)]
  | true => [(false, true), (false, true), (true, true)]

lemma presented : Presents gen rel := by
  refine ⟨fun g => ⟨[], Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _, ?_⟩
  intro H _ t ht
  have ha : t false = 1 := by simpa [readWord, rel] using ht false
  have hb : t true = 1 := by simpa [readWord, rel, ha] using ht true
  refine ⟨1, ?_⟩
  intro b
  cases b <;> simp [ha, hb]

lemma hyp : Hyperbolic gen := by
  refine ⟨fun _ _ => 0, 0, fun g h => ⟨⟨[], Subsingleton.elim _ _, rfl⟩,
    fun _ _ => Nat.zero_le _⟩, ?_⟩
  intros
  simp

abbrev Diagram := Chain Unit Bool

def pair (u v : ℤ) : Diagram := fun _ b => if b then v else u

lemma shear (x : Diagram) :
    boundary gen rel x = pair (x () false + 2 * x () true) (x () true) := by
  funext g b
  cases g
  cases b <;> simp [boundary, finsum_eq_sum_of_fintype,
    gen, rel, fox, pair]
  ring

lemma area (x : Diagram) :
    mass x = |(x () false : ℝ)| + |(x () true : ℝ)| := by
  simp [mass, finsum_eq_sum_of_fintype, add_comm]

lemma sphere_iff (x : Diagram) : x ∈ spheres gen rel ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ zero_sphere gen rel⟩
  have he := h.2
  rw [shear] at he
  have hv : x () true = 0 := congrFun (congrFun he ()) true
  have hu : x () false + 2 * x () true = 0 := congrFun (congrFun he ()) false
  funext g b
  cases g
  cases b <;> simp_all

lemma criterion (x : Diagram) (k : ℝ) (test : ℝ → ℝ → Prop) :
    x ∈ region gen rel k test ↔ test (mass x) (k * mass (boundary gen rel x)) := by
  constructor
  · intro h
    simpa using h.2 0 (zero_sphere gen rel)
  · intro h
    refine ⟨Set.toFinite _, fun y hy => ?_⟩
    rwa [(sphere_iff y).mp hy, add_zero]

-- Areas 6 and 5 exceed boundary lengths 2 and 3, respectively.
-- Their sum has area 1 and boundary length 3.
lemma obstruction (C : Set Diagram)
    (lo : region gen rel 1 (· > ·) ⊆ C)
    (hi : C ⊆ region gen rel 1 (· ≥ ·)) : ¬ Generated C := by
  rintro ⟨F, _, _, hF⟩
  have h₁ : pair (-4) 2 ∈ C := by
    apply lo
    rw [criterion, shear, area, area]
    norm_num [pair]
  have h₂ : pair 4 (-1) ∈ C := by
    apply lo
    rw [criterion, shear, area, area]
    norm_num [pair]
  have h : pair (-4) 2 + pair 4 (-1) ∈ C := by
    rw [hF] at h₁ h₂ ⊢
    exact Submodule.add_mem _ h₁ h₂
  have bad := hi h
  rw [criterion, shear, area, area] at bad
  norm_num [pair] at bad

lemma relax : region gen rel 1 (· > ·) ⊆ region gen rel 1 (· ≥ ·) :=
  fun _ h => ⟨h.1, fun y hy => (h.2 y hy).le⟩

lemma include_spheres (k : ℝ) : spheres gen rel ⊆ region gen rel k (· ≥ ·) := by
  intro x hx
  rw [criterion, hx.2]
  simpa [mass] using mass_nonneg x

lemma estimate (x : Diagram) : mass x ≤ 3 * mass (boundary gen rel x) := by
  rw [shear, area, area]
  simp only [pair, Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  generalize (x () false : ℝ) = a
  generalize (x () true : ℝ) = b
  have ht := abs_sub (a + 2 * b) (2 * b)
  rw [add_sub_cancel_right, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
  linarith [abs_nonneg (a + 2 * b)]

lemma eventual : EventuallySpheres gen rel (· ≥ ·) := by
  refine ⟨3, fun k hk => Set.Subset.antisymm ?_ (include_spheres k)⟩
  intro x hx
  rw [criterion] at hx
  norm_num at hk
  by_contra bad
  have pos : 0 < mass (boundary gen rel x) := by
    rw [shear, area]
    simp [pair]
    by_contra! h
    have hv : (x () true : ℝ) = 0 := abs_nonpos_iff.mp (by
      linarith [abs_nonneg ((x () false : ℝ) + 2 * (x () true : ℝ))])
    simp [hv] at h
    apply bad
    rw [sphere_iff]
    funext g b
    cases g
    cases b <;> simp_all
  exact (not_lt_of_ge (hx.trans (estimate x))) (mul_lt_mul_of_pos_right hk pos)

end Cayley110331

open Cayley110331

theorem OMA.solution : type_of% @OMA.S_mo_110331.main := by
  constructor
  · intro G X R _ _ _ _ _ s r _ _
    exact ⟨strict_fails s r, filling_iff s r⟩
  · exact ⟨Unit, Bool, Bool, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, gen, rel, presented, hyp,
      obstruction _ (Set.Subset.refl _) relax,
      obstruction _ Set.subset_union_left (Set.union_subset relax (include_spheres 1)),
      obstruction _ relax (Set.Subset.refl _), eventual⟩

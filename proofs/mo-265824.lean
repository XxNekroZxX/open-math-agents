import OMAStatements.S_mo_265824

/-!
# Transfer of extensions and their normal subgroups

The usual pullback model for a centerless kernel handles morphisms over
arbitrary base maps. For a simple nonabelian kernel a normal subgroup
is reconstructed from its projection and one bit. We use this description
also for inverse images, without assuming the base map is surjective.
-/

open OMA.S_mo_265824

namespace OMA.P_mo_265824

universe u

variable {G H O Q R E F : Type u} [Group G] [Group H] [Group O]
  [Group Q] [Group R] [Group E] [Group F]
  {p : MulAut G →* O} {q : MulAut H →* O} {a : Q →* O} {b : R →* O}

lemma inner (S : GroupExtension G E Q) (k : G) :
    S.conjAct (S.inl k) = MulAut.conj k := by
  apply MulEquiv.ext
  intro x
  apply S.inl_injective
  rw [S.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]

lemma kill (hp : Presents p) (k : G) : p (MulAut.conj k) = 1 := by
  rw [← MonoidHom.mem_ker, hp.2]
  exact ⟨k, rfl⟩

lemma descend (hp : Presents p) (S : GroupExtension G E Q) :
    ∃ c, Induces p S c := by
  have h : S.rightHom.ker ≤ (p.comp S.conjAct).ker := by
    rw [← S.range_inl_eq_ker_rightHom]
    rintro _ ⟨k, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, inner, kill hp]
  refine ⟨S.rightHom.liftOfSurjective S.rightHom_surjective ⟨p.comp S.conjAct, h⟩, ?_⟩
  intro x
  exact (S.rightHom.liftOfRightInverse_comp_apply (Function.surjInv S.rightHom_surjective)
    (Function.rightInverse_surjInv S.rightHom_surjective) ⟨p.comp S.conjAct, h⟩ x).symm

lemma faithful [IsSimpleGroup G] (hn : ¬ IsMulCommutative G) :
    Function.Injective (MulAut.conj : G →* MulAut G) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases (MulAut.conj : G →* MulAut G).normal_ker.eq_bot_or_eq_top with h | h
  · exact h
  exfalso
  apply hn
  apply Subgroup.center_eq_top_iff.mp
  apply top_unique
  intro x _
  have hx : MulAut.conj x = 1 := MonoidHom.mem_ker.mp (by rw [h]; trivial)
  exact Subgroup.mem_center_iff.mpr fun y =>
    (mul_inv_eq_iff_eq_mul.mp (show x * y * x⁻¹ = y from DFunLike.congr_fun hx y)).symm

lemma ab_inner (h : IsMulCommutative G) (k : G) :
    MulAut.conj k = 1 := by
  have hk : k ∈ Subgroup.center G := by rw [Subgroup.center_eq_top_iff.mpr h]; trivial
  apply MulEquiv.ext
  intro x
  exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp hk x).symm

lemma split_model (hp : Presents p) (hc : IsMulCommutative G) (c : Q →* O) :
    ∃ (X : Type u) (_ : Group X) (S : GroupExtension G X Q), Induces p S c := by
  have inj : Function.Injective p := by
    rw [← MonoidHom.ker_eq_bot_iff, hp.2, Subgroup.eq_bot_iff_forall]
    rintro _ ⟨k, rfl⟩
    exact ab_inner hc k
  let e := MulEquiv.ofBijective p ⟨inj, hp.1⟩
  let φ := e.symm.toMonoidHom.comp c
  let S := SemidirectProduct.toGroupExtension φ
  obtain ⟨d, hd⟩ := descend hp S
  have he : d = c := by
    apply MonoidHom.ext
    intro x
    let y : SemidirectProduct G Q φ := SemidirectProduct.inr x
    have hact : S.conjAct y = φ x := by
      apply MulEquiv.ext
      intro k
      apply S.inl_injective
      rw [S.inl_conjAct_comm]
      have hx := SemidirectProduct.inl_aut (φ := φ) x k
      rw [map_inv] at hx
      exact hx.symm
    have hy : S.rightHom y = x := rfl
    rw [← show S.rightHom y = x from hy, ← hd, hact, hy]
    exact e.apply_symm_apply (c x)
  exact ⟨_, inferInstance, S, he ▸ hd⟩

/-- Pull back Aut along the prescribed outer action. -/
lemma full_model (hp : Presents p)
    (hi : Function.Injective (MulAut.conj : G →* MulAut G)) (c : Q →* O) :
    ∃ (X : Type u) (_ : Group X) (S : GroupExtension G X Q), Induces p S c := by
  let P := (p.comp (MonoidHom.fst (MulAut G) Q)).eqLocus
    (c.comp (MonoidHom.snd (MulAut G) Q))
  let j : G →* P := ((MulAut.conj : G →* MulAut G).prod (1 : G →* Q)).codRestrict P
    (fun k => show p (MulAut.conj k) = c 1 by rw [kill hp, map_one])
  let r := (MonoidHom.snd (MulAut G) Q).comp P.subtype
  have hj : Function.Injective j := fun _ _ h =>
    hi (congrArg (fun z : P => z.val.1) h)
  have hr : Function.Surjective r := by
    intro x
    obtain ⟨t, ht⟩ := hp.1 (c x)
    exact ⟨⟨(t, x), ht⟩, rfl⟩
  have hker : j.range = r.ker := by
    apply le_antisymm
    · rintro _ ⟨k, rfl⟩
      exact MonoidHom.mem_ker.mpr rfl
    · intro z hz
      have h2 : z.val.2 = 1 := hz
      have h1 : p z.val.1 = c z.val.2 := z.property
      rw [h2, map_one, ← MonoidHom.mem_ker, hp.2] at h1
      obtain ⟨k, hk⟩ := h1
      exact ⟨k, Subtype.ext (Prod.ext hk h2.symm)⟩
  let S : GroupExtension G P Q := ⟨j, r, hj, hker, hr⟩
  refine ⟨P, inferInstance, S, ?_⟩
  intro z
  have hz : S.conjAct z = z.val.1 := by
    apply MulEquiv.ext
    intro k
    apply hi
    have h := congrArg (fun w : P => w.val.1)
      (S.inl_conjAct_comm (e := z) (n := k))
    change MulAut.conj (S.conjAct z k) = z.val.1 * MulAut.conj k * z.val.1⁻¹ at h
    rw [h]
    apply MulEquiv.ext
    intro x
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv,
      MulAut.apply_inv_self]
  rw [hz]
  exact z.property

lemma transfer [IsSimpleGroup H] (hp : Presents p) (hq : Presents q) : Transfer p q := by
  intro B X _ _ S
  obtain ⟨c, hc⟩ := descend hp S
  have ex : ∃ (Y : Type u) (_ : Group Y) (T : GroupExtension H Y B), Induces q T c := by
    by_cases h : IsMulCommutative H
    · exact split_model hq h c
    · exact full_model hq (faithful h) c
  obtain ⟨Y, i, T, ht⟩ := ex
  exact ⟨c, Y, i, T, hc, ht⟩

/-- Realize any compatible pair of a quotient element and an automorphism. -/
lemma lift_pair (hp : Presents p) {S : GroupExtension G E Q} (hs : Induces p S a)
    (z : Q) (t : MulAut G) (ht : p t = a z) :
    ∃ x, S.rightHom x = z ∧ S.conjAct x = t := by
  obtain ⟨x, rfl⟩ := S.rightHom_surjective z
  have hk : t * (S.conjAct x)⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ht, hs, mul_inv_cancel]
  rw [hp.2] at hk
  obtain ⟨k, hk⟩ := hk
  exact ⟨S.inl k * x, by rw [map_mul, S.rightHom_inl, one_mul],
    by rw [map_mul, inner, hk, inv_mul_cancel_right]⟩

lemma joint [IsSimpleGroup G] (hn : ¬ IsMulCommutative G)
    (S : GroupExtension G E Q) {x y : E}
    (h : S.rightHom x = S.rightHom y) (k : S.conjAct x = S.conjAct y) : x = y := by
  have hr : x * y⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨z, hz⟩ := hr
  have hz1 : z = 1 := by
    apply faithful hn
    rw [map_one, ← inner S z, hz, map_mul, map_inv, k, mul_inv_cancel]
  rw [hz1, map_one] at hz
  exact mul_inv_eq_one.mp hz.symm

lemma equivariant {S : GroupExtension G E Q} {T : GroupExtension G F R}
    {f : Q →* R} {g : E →* F} (hg : Over S T f g) (x : E) :
    T.conjAct (g x) = S.conjAct x := by
  apply MulEquiv.ext
  intro k
  apply T.inl_injective
  rw [T.inl_conjAct_comm, ← hg.1 (S.conjAct x k), S.inl_conjAct_comm,
    map_mul, map_mul, map_inv, hg.1]

lemma rigid_of_nonab [IsSimpleGroup G] (hp : Presents p) (hn : ¬ IsMulCommutative G) :
    Rigid p := by
  intro B C X Y _ _ _ _ S T c d hs ht f
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g, hg⟩
    apply MonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := S.rightHom_surjective z
    rw [MonoidHom.comp_apply, ← hg.2, ← ht, equivariant hg, hs]
  · intro h
    have hex (x : X) : ∃ y, T.rightHom y = f (S.rightHom x) ∧ T.conjAct y = S.conjAct x := by
      apply lift_pair hp ht
      rw [hs, ← h, MonoidHom.comp_apply]
    let v := fun x => (hex x).choose
    have vr (x) : T.rightHom (v x) = f (S.rightHom x) := (hex x).choose_spec.1
    have va (x) : T.conjAct (v x) = S.conjAct x := (hex x).choose_spec.2
    let g : X →* Y :=
      { toFun := v
        map_one' := joint hn T (by rw [vr, map_one, map_one, map_one])
          (by rw [va, map_one, map_one])
        map_mul' := fun x y => joint hn T (by rw [vr, map_mul, map_mul, map_mul, vr, vr])
          (by rw [va, map_mul, map_mul, va, va]) }
    refine ⟨g, ?_, vr⟩
    intro k
    change v (S.inl k) = T.inl k
    exact joint hn T (by rw [vr, S.rightHom_inl, map_one, T.rightHom_inl])
      (by rw [va, inner, inner])
  · intro g h hg hh
    exact MonoidHom.ext fun x => joint hn T ((hg.2 x).trans (hh.2 x).symm)
      ((equivariant hg x).trans (equivariant hh x).symm)

/-- In the abelian case the shear of the split extension over G fixes
the kernel and the base but is not the identity. -/
lemma rigid_iff [IsSimpleGroup G] (hp : Presents p) :
    Rigid p ↔ ¬ IsMulCommutative G := by
  refine ⟨?_, rigid_of_nonab hp⟩
  intro hr hc
  let j := (MonoidHom.id G).prod (1 : G →* G)
  let r := MonoidHom.snd G G
  have hj : Function.Injective j := fun _ _ h => congrArg Prod.fst h
  have hk : j.range = r.ker := by
    apply le_antisymm
    · rintro _ ⟨k, rfl⟩
      exact MonoidHom.mem_ker.mpr rfl
    · rintro ⟨x,y⟩ hy
      have h : y = 1 := hy
      exact ⟨x, Prod.ext rfl h.symm⟩
  let S : GroupExtension G (G × G) G := ⟨j, r, hj, hk, fun x => ⟨(1,x), rfl⟩⟩
  let shear : G × G →* G × G :=
    { toFun := fun z => (z.1 * z.2, z.2)
      map_one' := Prod.ext (one_mul 1) rfl
      map_mul' := by
        rintro ⟨x,y⟩ ⟨z,w⟩
        refine Prod.ext ?_ rfl
        change x * z * (y * w) = x * y * (z * w)
        have h : y ∈ Subgroup.center G := by rw [Subgroup.center_eq_top_iff.mpr hc]; trivial
        rw [← mul_assoc, mul_assoc x z, Subgroup.mem_center_iff.mp h z, mul_assoc, mul_assoc, mul_assoc] }
  obtain ⟨c, hs⟩ := descend hp S
  have he := (hr G G _ _ S S c c hs hs (MonoidHom.id G)).2 shear (MonoidHom.id _)
    ⟨fun k => Prod.ext (mul_one k) rfl, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact hx ((one_mul x).symm.trans (congrArg Prod.fst (DFunLike.congr_fun he (1,x))))

/-- If N misses the kernel, its commutators with that kernel vanish. -/
lemma dichotomy [IsSimpleGroup G] (S : GroupExtension G E Q) (N : Normals E) :
    S.inl.range ≤ N.val ∨ N.val ≤ S.conjAct.ker := by
  rcases (N.property.comap S.inl).eq_bot_or_eq_top with h | h
  · right
    intro x hx
    rw [MonoidHom.mem_ker]
    apply MulEquiv.ext
    intro k
    change S.conjAct x k = k
    apply mul_inv_eq_one.mp
    change S.conjAct x k * k⁻¹ ∈ (⊥ : Subgroup G)
    rw [← h, Subgroup.mem_comap, map_mul, map_inv, S.inl_conjAct_comm,
      mul_assoc, mul_assoc, ← mul_assoc (S.inl k)]
    exact N.val.mul_mem hx (N.property.conj_mem x⁻¹ (N.val.inv_mem hx) (S.inl k))
  · left
    rintro _ ⟨k, rfl⟩
    show k ∈ N.val.comap S.inl
    rw [h]
    trivial

lemma membership [IsSimpleGroup G] (hn : ¬ IsMulCommutative G)
    (S : GroupExtension G E Q) (N : Normals E) (x : E) :
    x ∈ N.val ↔ S.rightHom x ∈ N.val.map S.rightHom ∧
      (S.inl.range ≤ N.val ∨ S.conjAct x = 1) := by
  constructor
  · intro hx
    exact ⟨⟨x, hx, rfl⟩, (dichotomy S N).imp_right (fun h => h hx)⟩
  · rintro ⟨⟨y, hy, he⟩, hu⟩
    by_cases ht : S.inl.range ≤ N.val
    · have hm : x * y⁻¹ ∈ S.inl.range := by
        rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul,
          map_inv, he, mul_inv_cancel]
      simpa only [inv_mul_cancel_right] using N.val.mul_mem (ht hm) hy
    · have h1 : S.conjAct y = 1 := (dichotomy S N).resolve_left ht hy
      exact joint hn S he (h1.trans (hu.resolve_left ht).symm) ▸ hy

lemma order_test [IsSimpleGroup G] (hn : ¬ IsMulCommutative G)
    (S : GroupExtension G E Q) (N M : Normals E) :
    N ≤ M ↔ N.val.map S.rightHom ≤ M.val.map S.rightHom ∧
      (S.inl.range ≤ N.val → S.inl.range ≤ M.val) := by
  constructor
  · intro h
    exact ⟨Subgroup.map_mono h, fun he => le_trans he h⟩
  · rintro ⟨h,k⟩ x hx
    obtain ⟨hi, hj⟩ := (membership hn S N x).mp hx
    exact (membership hn S M x).mpr ⟨h hi, hj.imp_left k⟩

lemma partner [IsSimpleGroup G] [IsSimpleGroup H] (hh : ¬ IsMulCommutative H)
    (hq : Presents q) {S : GroupExtension G E Q} {T : GroupExtension H F Q}
    (hs : Induces p S a) (ht : Induces q T a) (N : Normals E) :
    ∃ M, Correspond S T N M := by
  let L := N.val.map S.rightHom
  let D := L.comap T.rightHom
  have hd : D.Normal := (N.property.map S.rightHom S.rightHom_surjective).comap T.rightHom
  by_cases hk : S.inl.range ≤ N.val
  · refine ⟨⟨D,hd⟩, le_antisymm ?_ ?_, iff_of_true hk ?_⟩
    · intro x hx
      obtain ⟨y, rfl⟩ := T.rightHom_surjective x
      exact ⟨y,hx,rfl⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact hy
    · rintro _ ⟨k,rfl⟩
      show T.rightHom (T.inl k) ∈ L
      rw [T.rightHom_inl]
      exact L.one_mem
  · let M := D ⊓ T.conjAct.ker
    refine ⟨⟨M, inferInstanceAs (D ⊓ T.conjAct.ker).Normal⟩,
      le_antisymm ?_ ?_, iff_of_false hk ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      have hx1 : S.conjAct x = 1 := (dichotomy S N).resolve_left hk hx
      obtain ⟨y,hy,hy1⟩ := lift_pair hq ht (S.rightHom x) 1
        (by rw [← hs, hx1, map_one, map_one])
      refine ⟨y, ⟨?_, hy1⟩, hy⟩
      show T.rightHom y ∈ L
      rw [hy]
      exact ⟨x,hx,rfl⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact hy.1
    · intro he
      obtain ⟨k,hk1⟩ := exists_ne (1 : H)
      have ht1 : T.conjAct (T.inl k) = 1 := (he (show T.inl k ∈ T.inl.range from ⟨k,rfl⟩)).2
      exact hk1 (faithful hh (by rw [← inner T k, ht1, map_one]))

lemma same_order [IsSimpleGroup G] [IsSimpleGroup H]
    (hg : ¬ IsMulCommutative G) (hh : ¬ IsMulCommutative H)
    {S : GroupExtension G E Q} {T : GroupExtension H F Q}
    {N N' : Normals E} {M M' : Normals F} (h : Correspond S T N M)
    (k : Correspond S T N' M') : M ≤ M' ↔ N ≤ N' := by
  rw [order_test hh T, order_test hg S, h.1, k.1, h.2, k.2]

lemma normal_iso [IsSimpleGroup G] [IsSimpleGroup H]
    (hg : ¬ IsMulCommutative G) (hh : ¬ IsMulCommutative H)
    (hp : Presents p) (hq : Presents q)
    {S : GroupExtension G E Q} {T : GroupExtension H F Q}
    (hs : Induces p S a) (ht : Induces q T a) :
    ∃! e : Normals E ≃o Normals F, ∀ N, Correspond S T N (e N) := by
  let f := fun N => (partner hh hq hs ht N).choose
  have hf (N) : Correspond S T N (f N) := (partner hh hq hs ht N).choose_spec
  have uniq {N : Normals E} {M M' : Normals F}
      (h : Correspond S T N M) (h' : Correspond S T N M') : M = M' :=
    le_antisymm ((same_order hg hh h h').mpr le_rfl)
      ((same_order hg hh h' h).mpr le_rfl)
  have inj : Function.Injective f := by
    intro N N' he
    exact le_antisymm ((same_order hg hh (hf N) (hf N')).mp he.le)
      ((same_order hg hh (hf N') (hf N)).mp he.ge)
  have sur : Function.Surjective f := by
    intro M
    obtain ⟨N, hn⟩ := partner hg hp ht hs M
    exact ⟨N,uniq (hf N) ⟨hn.1.symm, hn.2.symm⟩⟩
  let e : Normals E ≃o Normals F :=
    { toEquiv := Equiv.ofBijective f ⟨inj, sur⟩
      map_rel_iff' := fun {N N'} => same_order hg hh (hf N) (hf N') }
  refine ⟨e, hf, ?_⟩
  intro d hd
  exact DFunLike.ext _ _ fun N => uniq (hd N) (hf N)

/-- A map fixing the marked kernel fills every fiber over its base map. -/
lemma pull_image {S : GroupExtension G E Q} {T : GroupExtension G F R}
    {f : Q →* R} {g : E →* F} (hg : Over S T f g) (N : Normals F) :
    (pull g N).val.map S.rightHom = (N.val.map T.rightHom).comap f := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨g x,hx,hg.2 x⟩
  · intro z hz
    obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hz)
    obtain ⟨x,rfl⟩ := S.rightHom_surjective z
    have hk : y * (g x)⁻¹ ∈ T.inl.range := by
      rw [T.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, he,
        hg.2 x, mul_inv_cancel]
    obtain ⟨k,hk⟩ := hk
    refine ⟨S.inl k * x, ?_, by rw [map_mul, S.rightHom_inl, one_mul]⟩
    change g (S.inl k * x) ∈ N.val
    rw [map_mul, hg.1, hk, inv_mul_cancel_right]
    exact hy

lemma pull_kernel {S : GroupExtension G E Q} {T : GroupExtension G F R}
    {f : Q →* R} {g : E →* F} (hg : Over S T f g) (N : Normals F) :
    S.inl.range ≤ (pull g N).val ↔ T.inl.range ≤ N.val := by
  constructor
  · rintro h _ ⟨k, rfl⟩
    rw [← hg.1 k]
    exact h (show S.inl k ∈ S.inl.range from ⟨k,rfl⟩)
  · rintro h _ ⟨k, rfl⟩
    change g (S.inl k) ∈ N.val
    rw [hg.1]
    exact h ⟨k,rfl⟩

lemma natural [IsSimpleGroup G] [IsSimpleGroup H] (hp : Presents p) (hq : Presents q)
    (hg : ¬ IsMulCommutative G) (hh : ¬ IsMulCommutative H) : NaturalNormals p q := by
  intro B X Y _ _ _ S T c hs ht
  refine ⟨normal_iso hg hh hp hq hs ht, ?_⟩
  intro C U V _ _ _ S' T' f g h h1 h2 N M hNM
  constructor
  · rw [pull_image h1, pull_image h2, hNM.1]
  · rw [pull_kernel h1, pull_kernel h2, hNM.2]

end OMA.P_mo_265824

open OMA.P_mo_265824

theorem OMA.solution : type_of% @OMA.S_mo_265824.main := by
  intro G H O _ _ _ _ _ p q hp hq
  exact ⟨transfer hp hq, transfer hq hp, rigid_iff hp, rigid_iff hq, natural hp hq⟩

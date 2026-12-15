import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Simple groups up to outer automorphisms
Source: https://mathoverflow.net/questions/265824 (Bedovlat)
Credit: @XxNekroZxX

The question asks for a similar equivalence. We use group extensions with
a marked kernel, allowing the quotient group and its maps to vary. The
nonabelian case includes every infinite simple group. We do not identify
this equivalence with Morita equivalence of group algebras.

A common outer group O is specified by the two quotient maps onto it.
This accommodates any chosen isomorphism of the two outer groups.
-/

namespace OMA.S_mo_265824

universe u

variable {G H O Q R E F : Type u}
  [Group G] [Group H] [Group O] [Group Q] [Group R] [Group E] [Group F]

def Presents (p : MulAut G →* O) : Prop :=
  Function.Surjective p ∧ p.ker = (MulAut.conj : G →* MulAut G).range

def Induces (p : MulAut G →* O) (S : GroupExtension G E Q) (a : Q →* O) : Prop :=
  ∀ x, p (S.conjAct x) = a (S.rightHom x)

/-- Every extension has a counterpart over the same base with the same outer action. -/
def Transfer (p : MulAut G →* O) (q : MulAut H →* O) : Prop :=
  ∀ (B X : Type u) [Group B] [Group X] (S : GroupExtension G X B),
    ∃ (a : B →* O) (Y : Type u) (_ : Group Y) (T : GroupExtension H Y B),
      Induces p S a ∧ Induces q T a

def Over (S : GroupExtension G E Q) (T : GroupExtension G F R)
    (f : Q →* R) (g : E →* F) : Prop :=
  (∀ k, g (S.inl k) = T.inl k) ∧ ∀ x, T.rightHom (g x) = f (S.rightHom x)

/-- A morphism over the specified base map exists exactly for compatible
outer actions and then is unique. This includes identity maps of the base. -/
def Rigid (p : MulAut G →* O) : Prop :=
  ∀ (B C X Y : Type u) [Group B] [Group C] [Group X] [Group Y]
    (S : GroupExtension G X B) (T : GroupExtension G Y C)
    (a : B →* O) (b : C →* O), Induces p S a → Induces p T b →
    ∀ f : B →* C, ((∃ g, Over S T f g) ↔ b.comp f = a) ∧
      (∀ g h, Over S T f g → Over S T f h → g = h)

abbrev Normals (X : Type u) [Group X] := { N : Subgroup X // N.Normal }

/-- Compare normal subgroups by their image in the base and whether
they contain the marked kernel. -/
def Correspond (S : GroupExtension G E Q) (T : GroupExtension H F Q)
    (N : Normals E) (M : Normals F) : Prop :=
  N.val.map S.rightHom = M.val.map T.rightHom ∧
    (S.inl.range ≤ N.val ↔ T.inl.range ≤ M.val)

def pull {X Y : Type u} [Group X] [Group Y] (g : X →* Y) (N : Normals Y) : Normals X :=
  ⟨N.val.comap g, N.property.comap g⟩

/-- The normal subgroup correspondence is canonical and respects
inverse images even along maps between different base groups. -/
def NaturalNormals (p : MulAut G →* O) (q : MulAut H →* O) : Prop :=
  ∀ (B X Y : Type u) [Group B] [Group X] [Group Y]
    (S : GroupExtension G X B) (T : GroupExtension H Y B) (a : B →* O),
    Induces p S a → Induces q T a →
    (∃! e : Normals X ≃o Normals Y, ∀ N, Correspond S T N (e N)) ∧
    ∀ (C U V : Type u) [Group C] [Group U] [Group V]
      (S' : GroupExtension G U C) (T' : GroupExtension H V C)
      (f : B →* C) (g : X →* U) (h : Y →* V),
      Over S S' f g → Over T T' f h →
      ∀ N M, Correspond S' T' N M → Correspond S T (pull g N) (pull h M)

theorem main : ∀ (G H O : Type u) [Group G] [Group H] [Group O]
    [IsSimpleGroup G] [IsSimpleGroup H] (p : MulAut G →* O) (q : MulAut H →* O),
    Presents p → Presents q →
    Transfer p q ∧ Transfer q p ∧
    (Rigid p ↔ ¬ IsMulCommutative G) ∧ (Rigid q ↔ ¬ IsMulCommutative H) ∧
    (¬ IsMulCommutative G → ¬ IsMulCommutative H → NaturalNormals p q) := by
  sorry

end OMA.S_mo_265824

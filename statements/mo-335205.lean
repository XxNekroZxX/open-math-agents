import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Logic.Encodable.Pi
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finding a presentation matrix with low dimension
Source: https://mathoverflow.net/questions/335205 (Bruno Mazorra).
Credit: @XxNekroZxX

The question asks for a reasonably small square presentation, without requiring
a stopping test for absolute minimality. We give the anytime interpretation:
a budget is a natural number, every output must present the original module,
dimensions must never increase, and eventually they must be no greater than
the size of any competing square presentation. The algorithm sees only A.
The short exact sequence is the one in the question, including injectivity.
-/

namespace OMA.S_mo_335205

abbrev R := LaurentPolynomial ℤ
abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) R
abbrev Vec (a : ℕ) := Fin a → R
abbrev Square := Σ n : ℕ, Mat n n

def Presents (M : Type) [AddCommGroup M] [Module R M] {n : ℕ} (A : Mat n n) : Prop :=
  Function.Injective A.mulVec ∧
  ∃ f : Vec n →ₗ[R] M, Function.Surjective f ∧
    ∀ x, f x = 0 ↔ ∃ y, A.mulVec y = x

-- Each proposal is a pair of block matrices [A P; D K] and [H C; Q B].
-- A is fixed. B is the proposed smaller presentation.
abbrev Trial (n : ℕ) := Σ m : ℕ, Mat n m × Mat m n × Mat m m ×
  Mat n n × Mat n m × Mat m n × Mat m m

abbrev codes (n : ℕ) : Encodable (Trial n) :=
  letI : Encodable R := Encodable.ofEquiv (ℤ →₀ ℤ)
    ⟨AddMonoidAlgebra.coeff, AddMonoidAlgebra.ofCoeff, fun _ => rfl, fun _ => rfl⟩
  letI (a b : ℕ) : Encodable (Mat a b) :=
    Encodable.ofEquiv (Fin a → Fin b → R) Matrix.of.symm
  inferInstance

-- Integer coefficient checks on a finite support bound. Include exponent zero
-- even for a zero product, so the diagonal of the identity is always checked.
def atPower (x y : R) (e : ℤ) : ℤ :=
  ∑ a ∈ x.coeff.support, ∑ b ∈ y.coeff.support,
    if a + b = e then x.coeff a * y.coeff b else 0

def exps (x y : R) : Finset ℤ :=
  x.coeff.support.biUnion fun a => y.coeff.support.image fun b => a + b

def allChecked {α : Type} (s : Finset α) (p : α → Bool) : Bool :=
  (s.filter fun i => !p i).card == 0

def checkProduct {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι R) : Bool :=
  allChecked Finset.univ fun i => allChecked Finset.univ fun j =>
    allChecked (insert (0 : ℤ) (Finset.univ.biUnion fun k => exps (X i k) (Y k j))) fun e =>
      decide ((∑ k, atPower (X i k) (Y k j) e) = if i = j ∧ e = 0 then 1 else 0)

def test {n : ℕ} (A : Mat n n) (t : Trial n) : Option Square :=
  let ⟨m, P, D, K, H, C, Q, B⟩ := t
  if checkProduct (Matrix.fromBlocks A P D K) (Matrix.fromBlocks H C Q B) then
    some ⟨m, B⟩
  else none

def offer (old : Square) (candidate : Option Square) : Square :=
  match candidate with
  | none => old
  | some v => if v.1 < old.1 then v else old

def search {n : ℕ} (A : Mat n n) : ℕ → Square
  | 0 => ⟨n, A⟩
  | k + 1 => offer (search A k) (((codes n).decode k).bind (test A))

theorem main :
    ∀ (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) (A : Mat n n),
      Presents M A →
      (∀ k, Presents M (search A k).2) ∧
      Antitone (fun k => (search A k).1) ∧
      ∃ N, ∀ k ≥ N, ∀ m : ℕ, ∀ B : Mat m m, Presents M B → (search A k).1 ≤ m := by
  sorry

end OMA.S_mo_335205

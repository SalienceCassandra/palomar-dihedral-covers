module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Pair and triple observations in generalized dihedral groups

The index types I and J specify the rotation and reflection slots of a
tuple. Their cardinalities need not be finite. The additive parameter
group may have 2-torsion. A reflection with parameter v denotes r^v s.
-/

@[expose] public section
namespace DihedralObservation

/-- Generalized dihedral group over the additive group A. -/
inductive Dih (A : Type*) where
  | rot : A → Dih A
  | refln : A → Dih A

open Dih
variable {A I J : Type*} [AddCommGroup A]

/-- Multiply in the semidirect product, with the nontrivial element acting by negation. -/
def product : Dih A → Dih A → Dih A
  | rot a, rot b => rot (a + b)
  | rot a, refln b => refln (a + b)
  | refln a, rot b => refln (a - b)
  | refln a, refln b => rot (a - b)

/-- Rotations invert additively and reflections are involutions. -/
def inverse : Dih A → Dih A
  | rot a => rot (-a)
  | refln a => refln a

instance : Group (Dih A) where
  mul := product
  one := rot 0
  inv := inverse
  mul_assoc := by
    rintro (a|a) (b|b) (c|c) <;> simp only [(· * ·), product] <;> congr 1 <;> simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  one_mul := by
    rintro (a|a) <;> change product (rot (0 : A)) _ = _ <;> simp [product]
  mul_one := by
    rintro (a|a) <;> change product _ (rot (0 : A)) = _ <;> simp [product]
  inv_mul_cancel := by
    rintro (a|a) <;> change product (inverse _) _ = rot (0 : A) <;> simp [product, inverse]

/-- Assemble a tuple from its rotation slots and reflection slots. -/
def entry (u : I → A) (v : J → A) : I ⊕ J → Dih A
  | .inl i => rot (u i)
  | .inr j => refln (v j)

/-- Common conjugacy for every slot of the tuple, with one conjugator. -/
def Orbit (u : I → A) (v : J → A) (w : I → A) (z : J → A) : Prop :=
  ∃ g : Dih A, ∀ i, g * entry u v i * g⁻¹ = entry w z i

/-- Classes of all individual labels, pair products and inverse pair products.
The definition includes both orientations and coincident indices. -/
def Pairs (u : I → A) (v : J → A) (w : I → A) (z : J → A) : Prop :=
  (∀ i, IsConj (entry u v i) (entry w z i)) ∧
  (∀ i j, IsConj (entry u v i * entry u v j) (entry w z i * entry w z j)) ∧
  (∀ i j, IsConj (entry u v i * (entry u v j)⁻¹) (entry w z i * (entry w z j)⁻¹))

/-- Match one ordered triple consisting of a rotation and two reflections. -/
def Triple (u : I → A) (v : J → A) (w : I → A) (z : J → A)
    (i : I) (j k : J) : Prop :=
  IsConj (rot (u i) * refln (v j) * refln (v k))
         (rot (w i) * refln (z j) * refln (z k))

/-- All parameters change by the same element of 2A. -/
def Shift (v z : J → A) : Prop := ∃ t, ∀ j, z j = v j + t + t

variable {u w : I → A} {v z : J → A}

/-- The two data vectors have a common orientation, with the same sign. -/
theorem orbit_iff (u : I → A) (v : J → A) (w : I → A) (z : J → A) :
    Orbit u v w z ↔ (w = u ∧ Shift v z) ∨ (w = -u ∧ Shift (-v) z) := by sorry

/-- The pair fibre is precisely the union of the orbits of the original
tuple and the tuple with all its rotation parameters negated. -/
theorem pair_fiber (u : I → A) (v : J → A) (w : I → A) (z : J → A) :
    Pairs u v w z ↔ Orbit u v w z ∨ Orbit (-u) v w z := by sorry

/-- Pair data determine the signs of the two parts independently, up to
a common translation of the reflection parameters in 2A. -/
theorem pairs_iff (u : I → A) (v : J → A) (w : I → A) (z : J → A) :
    Pairs u v w z ↔ (w = u ∨ w = -u) ∧ (Shift v z ∨ Shift (-v) z) := by sorry

/-- Precise test for whether one mixed triple separates the two candidates. -/
theorem triple_separates_iff (u : I → A) (v : J → A) (i : I) (j k : J) :
    ¬ Triple u v (-u) v i j k ↔ u i ≠ -u i ∧ v j - v k ≠ -(v j - v k) := by sorry

/-- Any single triple satisfying the two tests suffices, given the pairs. -/
theorem one_triple {i : I} {j k : J}
    (hi : u i ≠ -u i) (hjk : v j - v k ≠ -(v j - v k)) :
    Orbit u v w z ↔ Pairs u v w z ∧ Triple u v w z i j k := by sorry

/-- The two candidate orbits are distinct exactly when a rotation
parameter and a difference of reflection parameters both survive doubling. -/
theorem two_orbits (u : I → A) (v : J → A) :
    ¬ Orbit u v (-u) v ↔
      (∃ i, u i ≠ -u i) ∧ (∃ j k, v j - v k ≠ -(v j - v k)) := by sorry

/-- A pair-indistinguishable tuple outside the original orbit exists
exactly under the two tests, even with empty index types and 2-torsion. -/
theorem ambiguity_iff (u : I → A) (v : J → A) :
    (∃ (w : I → A) (z : J → A), Pairs u v w z ∧ ¬ Orbit u v w z) ↔
      (∃ i, u i ≠ -u i) ∧ (∃ j k, v j - v k ≠ -(v j - v k)) := by sorry

/-- All triples of the indicated type with distinct indices suffice.
The result does not assume that the entries generate the group. -/
theorem triples_complete (u : I → A) (v : J → A) (w : I → A) (z : J → A) :
    Orbit u v w z ↔ Pairs u v w z ∧ ∀ i j k, j ≠ k → Triple u v w z i j k := by sorry

/-- For an arbitrary choice of at least one ordering of each distinct
pair of like-type slots, only the individual classes, the rotation
quotients and the reflection products in those orderings are needed. -/
theorem sparse_pairs_iff (u : I → A) (v : J → A) (w : I → A) (z : J → A)
    (R : I → I → Prop) (S : J → J → Prop)
    (hr : ∀ i j, i ≠ j → R i j ∨ R j i) (hs : ∀ j k, j ≠ k → S j k ∨ S k j) :
    Pairs u v w z ↔
      (∀ l, IsConj (entry u v l) (entry w z l)) ∧
      (∀ i j, R i j → IsConj (rot (u i) * (rot (u j))⁻¹) (rot (w i) * (rot (w j))⁻¹)) ∧
      (∀ j k, S j k → IsConj (refln (v j) * refln (v k)) (refln (z j) * refln (z k))) := by sorry

end DihedralObservation
end

@[expose] public section
namespace SquareWitness

/-- Encode a symmetry by the exponent of the quarter-turn and a reflection bit. -/
abbrev Sym := Fin 4 × Bool

/-- Product of two square symmetries in exponent coordinates. -/
def mul (x y : Sym) : Sym :=
  (if x.2 then x.1 - y.1 else x.1 + y.1, xor x.2 y.2)
/-- Inverse in exponent coordinates. -/
def inv (x : Sym) : Sym := (if x.2 then x.1 else -x.1, x.2)
/-- Identity of the square. -/
def one : Sym := (0,false)
/-- Positive quarter-turn r. -/
def turn : Sym := (1,false)
/-- Reflection s in the first coordinate axis. -/
def mirror : Sym := (0,true)
/-- Fourth label rs of the failing tuple. -/
def bad : Sym := (1,true)
/-- Fourth label r³s of the passing tuple. -/
def good : Sym := (3,true)
/-- All eight square symmetries, used to search for a conjugator. -/
def syms : List Sym := [one, turn, (2,false), (3,false), mirror, bad, (2,true), good]
/-- Test conjugacy by trying every possible conjugator. -/
def conjEq (u v : Sym) : Bool :=
  syms.any fun h => mul (mul h u) (inv h) == v
/-- Corresponding letters in the two tuples, followed by their inverses. -/
def letters : List (Sym × Sym) :=
  let w := [(one,one),(mirror,mirror),(turn,turn),(bad,good)]
  w ++ w.map (fun x => (inv x.1,inv x.2))
/-- Agreement in conjugacy class for each letter and every ordered two-letter word. -/
def sameTwo : Bool :=
  letters.all fun x => conjEq x.1 x.2 && letters.all fun y =>
    conjEq (mul x.1 y.1) (mul x.2 y.2)
/-- Evaluation of the ordered triple X₃ X₂ X₄. -/
def tri (g : Sym) : Sym := mul (mul turn mirror) g

/-- The two specified tuples agree through length two and differ on one triple. -/
theorem words :
    sameTwo = true ∧ tri bad = one ∧ tri good = (2,false) ∧
    conjEq (tri bad) (tri good) = false := by sorry

variable {K : Type} [CommRing K]
/-- Planar action of a square symmetry. -/
def act (g : Sym) (u v : K) : K × K :=
  let w := if g.2 then -v else v
  match g.1.val with
  | 0 => (u,w)
  | 1 => (-w,u)
  | 2 => (-u,-w)
  | _ => (w,-u)

/-- The six entries in the three column blocks of Bᵀx for tuples (1,s,r,g).
Subtract their squared norm from eight times that of x. -/
def planar (g : Sym) (a b c d e f : K) : K :=
  let v := act (inv turn) e f
  let w := act (inv mirror) c d
  let z := act (inv g) e f
  8*(a^2+b^2+c^2+d^2+e^2+f^2) -
    ((a+c+e)^2+(b+d+f)^2+(a+c+v.1)^2+(b+d+v.2)^2+
    (a+w.1+z.1)^2+(b+w.2+z.2)^2)

/-- Scalar character with signs x on r and y on s. -/
def scalar (x y a b c : K) : K :=
  8*(a^2+b^2+c^2)-((a+b+c)^2+(a+b+x*c)^2+(a+y*b+x*y*c)^2)


/-- Exact negative value of the shifted Gram form for the failing tuple. -/
theorem planar_failure : planar bad (5 : K) 1 5 0 2 4 = -3 := by sorry

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Uniform positive lower bound on the other planar form. -/
theorem planar_pass (a b c d e f : K) :
    a^2+b^2+c^2+d^2+e^2+f^2 ≤ planar good a b c d e f := by sorry

/-- Nonnegative shifted forms for the three nontrivial scalar characters. -/
theorem scalar_pass (a b c : K) :
    0 ≤ scalar (-1) 1 a b c ∧ 0 ≤ scalar 1 (-1) a b c ∧
    0 ≤ scalar (-1) (-1) a b c := by sorry

end SquareWitness
end

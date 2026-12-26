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

/-- The two data vectors have a common orientation, with the same sign. -/
theorem orbit_iff (u : I → A) (v : J → A) (w : I → A) (z : J → A) :
    Orbit u v w z ↔ (w = u ∧ Shift v z) ∨ (w = -u ∧ Shift (-v) z) := by
  constructor
  · rintro ⟨g, hg⟩
    cases g with
    | rot t =>
      left
      refine ⟨?_, t, ?_⟩
      · funext i
        have h := hg (.inl i)
        change rot (t + u i + -t) = rot (w i) at h
        rw [← rot.inj h]
        abel
      · intro j
        have h := hg (.inr j)
        change refln (t + v j - -t) = refln (z j) at h
        rw [← refln.inj h]
        abel
    | refln t =>
      right
      refine ⟨?_, t, ?_⟩
      · funext i
        have h := hg (.inl i)
        change rot (t - u i - t) = rot (w i) at h
        rw [← rot.inj h, Pi.neg_apply]
        abel
      · intro j
        have h := hg (.inr j)
        change refln (t - v j + t) = refln (z j) at h
        rw [← refln.inj h, Pi.neg_apply]
        abel
  · rintro (⟨rfl, t, ht⟩ | ⟨rfl, t, ht⟩)
    · refine ⟨rot t, ?_⟩
      rintro (i|j)
      · change rot (t + w i + -t) = rot (w i)
        congr 1
        abel
      · change refln (t + v j - -t) = refln (z j)
        rw [ht]
        congr 1
        abel
    · refine ⟨refln t, ?_⟩
      rintro (i|j)
      · change rot (t - u i - t) = rot (-u i)
        congr 1
        abel
      · change refln (t - v j + t) = refln (z j)
        rw [ht, Pi.neg_apply]
        congr 1
        abel

private theorem rot_iff (a b : A) : IsConj (rot a) (rot b) ↔ b = a ∨ b = -a := by
  rw [isConj_iff]
  constructor
  · rintro ⟨(t|t), ht⟩
    · change rot (t + a + -t) = rot b at ht
      left
      rw [← rot.inj ht]
      abel
    · change rot (t - a - t) = rot b at ht
      right
      rw [← rot.inj ht]
      abel
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · refine ⟨refln 0, ?_⟩
      change rot (0 - a - 0) = rot (-a)
      simp

private theorem refln_iff (a b : A) : IsConj (refln a) (refln b) ↔ ∃ t, b = a + t + t := by
  rw [isConj_iff]
  constructor
  · rintro ⟨(t|t), ht⟩
    · change refln (t + a - -t) = refln b at ht
      refine ⟨t, ?_⟩
      rw [← refln.inj ht]
      abel
    · change refln (t - a + t) = refln b at ht
      refine ⟨t - a, ?_⟩
      rw [← refln.inj ht]
      abel
  · rintro ⟨t,rfl⟩
    refine ⟨rot t, ?_⟩
    change refln (t + a - -t) = refln (a + t + t)
    congr 1
    abel

/-- With individual signs and all differences known up to sign, only one
common sign can remain. This argument uses no division by two. -/
private theorem common_sign {u w : I → A}
    (h₁ : ∀ i, w i = u i ∨ w i = -u i)
    (h₂ : ∀ i j, w i - w j = u i - u j ∨ w i - w j = -(u i - u j)) :
    w = u ∨ w = -u := by
  by_cases h : w = u
  · exact Or.inl h
  obtain ⟨i, hi⟩ := not_forall.mp (fun e => h (funext e))
  have ei := (h₁ i).resolve_left hi
  right
  funext j
  rw [Pi.neg_apply]
  rcases h₂ i j with h|h
  · rcases h₁ j with e|e
    · rw [e] at h
      exact False.elim (hi (sub_left_inj.mp h))
    · exact e
  · calc
      w j = w i - (w i - w j) := by abel
      _ = -u j := by rw [h, ei]; abel

private theorem reflection_sign {v z : J → A}
    (h₁ : ∀ j, ∃ t, z j = v j + t + t)
    (h₂ : ∀ j k, z j - z k = v j - v k ∨ z j - z k = -(v j - v k)) :
    Shift v z ∨ Shift (-v) z := by
  by_cases hJ : Nonempty J
  · obtain ⟨j₀⟩ := hJ
    obtain ⟨t, ht⟩ := h₁ j₀
    have hs : (fun j => z j - z j₀) = (fun j => v j - v j₀) ∨
        (fun j => z j - z j₀) = -(fun j => v j - v j₀) := by
      apply common_sign
      · exact fun j => h₂ j j₀
      · intro j k
        simp only [sub_sub_sub_cancel_right]
        exact h₂ j k
    rcases hs with h|h
    · left
      refine ⟨t, fun j => ?_⟩
      have e : z j - z j₀ = v j - v j₀ := congrFun h j
      calc
        z j = z j - z j₀ + z j₀ := by abel
        _ = _ := by rw [e, ht]; abel
    · right
      refine ⟨v j₀ + t, fun j => ?_⟩
      have e : z j - z j₀ = -(v j - v j₀) := congrFun h j
      calc
        z j = z j - z j₀ + z j₀ := by abel
        _ = _ := by rw [e, ht, Pi.neg_apply]; abel
  · exact Or.inl ⟨0, fun j => False.elim (hJ ⟨j⟩)⟩

variable {u w : I → A} {v z : J → A}

private theorem independent_of_pairs (h : Pairs u v w z) :
    (w = u ∨ w = -u) ∧ (Shift v z ∨ Shift (-v) z) := by
  constructor
  · apply common_sign
    · exact fun i => (rot_iff _ _).mp (h.1 (.inl i))
    · intro i j
      have t : w i + -w j = u i + -u j ∨ w i + -w j = -(u i + -u j) :=
        (rot_iff _ _).mp (h.2.2 (.inl i) (.inl j))
      simpa only [sub_eq_add_neg] using t
  · apply reflection_sign
    · exact fun j => (refln_iff _ _).mp (h.1 (.inr j))
    · exact fun j k => (rot_iff _ _).mp (h.2.1 (.inr j) (.inr k))

private theorem pairs_of_orbit (h : Orbit u v w z) : Pairs u v w z := by
  obtain ⟨g,hg⟩ := h
  refine ⟨fun i => isConj_iff.mpr ⟨g, hg i⟩, ?_, ?_⟩
  · intro i j
    refine isConj_iff.mpr ⟨g, ?_⟩
    rw [← hg i, ← hg j]
    simp [mul_assoc]
  · intro i j
    refine isConj_iff.mpr ⟨g, ?_⟩
    rw [← hg i, ← hg j]
    simp [mul_assoc]

private theorem flip_pairs (u : I → A) (v : J → A) : Pairs u v (-u) v := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i|j)
    · exact (rot_iff (u i) (-u i)).mpr (.inr rfl)
    · exact IsConj.refl _
  · rintro (i|j) (k|l)
    · apply (rot_iff (u i + u k) (-u i + -u k)).mpr
      right
      abel
    · exact (refln_iff (u i + v l) (-u i + v l)).mpr ⟨-u i, by abel⟩
    · exact (refln_iff (v j - u k) (v j - -u k)).mpr ⟨u k, by abel⟩
    · exact IsConj.refl _
  · rintro (i|j) (k|l)
    · apply (rot_iff (u i + -u k) (-u i + - -u k)).mpr
      right
      abel
    · exact (refln_iff (u i + v l) (-u i + v l)).mpr ⟨-u i, by abel⟩
    · exact (refln_iff (v j - -u k) (v j - - -u k)).mpr ⟨-u k, by abel⟩
    · exact IsConj.refl _

private theorem pairs_trans {u' : I → A} {v' : J → A} (h : Pairs u v u' v')
    (g : Pairs u' v' w z) : Pairs u v w z := by
  exact ⟨fun i => (h.1 i).trans (g.1 i),
    fun i j => (h.2.1 i j).trans (g.2.1 i j),
    fun i j => (h.2.2 i j).trans (g.2.2 i j)⟩

/-- The pair fibre is precisely the union of the orbits of the original
tuple and the tuple with all its rotation parameters negated. -/
theorem pair_fiber (u : I → A) (v : J → A) (w : I → A) (z : J → A) :
    Pairs u v w z ↔ Orbit u v w z ∨ Orbit (-u) v w z := by
  constructor
  · intro h
    rw [orbit_iff, orbit_iff, neg_neg]
    rcases independent_of_pairs h with ⟨hu|hu, hv|hv⟩
    · exact .inl (.inl ⟨hu, hv⟩)
    · exact .inr (.inr ⟨hu, hv⟩)
    · exact .inr (.inl ⟨hu, hv⟩)
    · exact .inl (.inr ⟨hu, hv⟩)
  · rintro (h|h)
    · exact pairs_of_orbit h
    · exact pairs_trans (flip_pairs u v) (pairs_of_orbit h)

/-- Pair data determine the signs of the two parts independently, up to
a common translation of the reflection parameters in 2A. -/
theorem pairs_iff (u : I → A) (v : J → A) (w : I → A) (z : J → A) :
    Pairs u v w z ↔ (w = u ∨ w = -u) ∧ (Shift v z ∨ Shift (-v) z) := by
  refine ⟨independent_of_pairs, ?_⟩
  rw [pair_fiber, orbit_iff, orbit_iff, neg_neg]
  rintro ⟨hu|hu, hv|hv⟩
  · exact .inl (.inl ⟨hu, hv⟩)
  · exact .inr (.inr ⟨hu, hv⟩)
  · exact .inr (.inl ⟨hu, hv⟩)
  · exact .inl (.inr ⟨hu, hv⟩)

private theorem triple_of_orbit (h : Orbit u v w z) (i : I) (j k : J) :
    Triple u v w z i j k := by
  obtain ⟨g,hg⟩ := h
  change IsConj (entry u v (.inl i) * entry u v (.inr j) * entry u v (.inr k))
      (entry w z (.inl i) * entry w z (.inr j) * entry w z (.inr k))
  refine isConj_iff.mpr ⟨g, ?_⟩
  rw [← hg (.inl i), ← hg (.inr j), ← hg (.inr k)]
  simp [mul_assoc]

/-- Precise test for whether one mixed triple separates the two candidates. -/
theorem triple_separates_iff (u : I → A) (v : J → A) (i : I) (j k : J) :
    ¬ Triple u v (-u) v i j k ↔ u i ≠ -u i ∧ v j - v k ≠ -(v j - v k) := by
  change ¬ IsConj (rot (u i + v j - v k)) (rot (-u i + v j - v k)) ↔ _
  rw [rot_iff]
  constructor
  · intro h
    constructor
    · intro e
      exact h (.inl (congrArg (fun a => a + v j - v k) e.symm))
    · intro e
      apply h
      right
      calc
        -u i + v j - v k = -u i + (v j - v k) := by abel
        _ = -u i + -(v j - v k) := by rw [← e]
        _ = _ := by abel
  · rintro ⟨hi, hjk⟩ (e|e)
    · exact hi (add_right_cancel (sub_left_inj.mp e)).symm
    · apply hjk
      apply add_left_cancel (a := -u i)
      calc
        -u i + (v j - v k) = -u i + v j - v k := by abel
        _ = _ := by rw [e]; abel

/-- Any single triple satisfying the two tests suffices, given the pairs. -/
theorem one_triple {i : I} {j k : J}
    (hi : u i ≠ -u i) (hjk : v j - v k ≠ -(v j - v k)) :
    Orbit u v w z ↔ Pairs u v w z ∧ Triple u v w z i j k := by
  constructor
  · exact fun h => ⟨pairs_of_orbit h, triple_of_orbit h i j k⟩
  · rintro ⟨p, t⟩
    rcases (pair_fiber u v w z).mp p with h|h
    · exact h
    · have hf := (triple_separates_iff u v i j k).mpr ⟨hi, hjk⟩
      exact False.elim (hf (IsConj.trans t (IsConj.symm (triple_of_orbit h i j k))))

/-- The two candidate orbits are distinct exactly when a rotation
parameter and a difference of reflection parameters both survive doubling. -/
theorem two_orbits (u : I → A) (v : J → A) :
    ¬ Orbit u v (-u) v ↔
      (∃ i, u i ≠ -u i) ∧ (∃ j k, v j - v k ≠ -(v j - v k)) := by
  constructor
  · intro h
    rw [orbit_iff] at h
    constructor
    · by_contra e
      apply h
      left
      refine ⟨?_, 0, fun j => by simp⟩
      funext i
      exact (not_not.mp (fun hi : u i ≠ -u i => e ⟨i, hi⟩)).symm
    · by_contra e
      apply h
      right
      refine ⟨rfl, ?_⟩
      by_cases hJ : Nonempty J
      · obtain ⟨k⟩ := hJ
        refine ⟨v k, fun j => ?_⟩
        have d : v j - v k = -(v j - v k) := not_not.mp (fun hd => e ⟨j, k, hd⟩)
        calc
          v j = (v j - v k) + v k := by abel
          _ = -(v j - v k) + v k := by rw [← d]
          _ = _ := by rw [Pi.neg_apply]; abel
      · exact ⟨0, fun j => False.elim (hJ ⟨j⟩)⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, k, hjk⟩⟩ h
    exact (triple_separates_iff u v i j k).mpr ⟨hi, hjk⟩ (triple_of_orbit h i j k)

/-- A pair-indistinguishable tuple outside the original orbit exists
exactly under the two tests, even with empty index types and 2-torsion. -/
theorem ambiguity_iff (u : I → A) (v : J → A) :
    (∃ (w : I → A) (z : J → A), Pairs u v w z ∧ ¬ Orbit u v w z) ↔
      (∃ i, u i ≠ -u i) ∧ (∃ j k, v j - v k ≠ -(v j - v k)) := by
  rw [← two_orbits]
  constructor
  · rintro ⟨w, z, h, hn⟩ ⟨g, hg⟩
    obtain ⟨f, hf⟩ := ((pair_fiber u v w z).mp h).resolve_left hn
    apply hn
    refine ⟨f * g, fun i => ?_⟩
    rw [← hf i, ← hg i]
    simp [mul_assoc]
  · exact fun h => ⟨-u, v, flip_pairs u v, h⟩

/-- All triples of the indicated type with distinct indices suffice.
The result does not assume that the entries generate the group. -/
theorem triples_complete (u : I → A) (v : J → A) (w : I → A) (z : J → A) :
    Orbit u v w z ↔ Pairs u v w z ∧ ∀ i j k, j ≠ k → Triple u v w z i j k := by
  constructor
  · exact fun h => ⟨pairs_of_orbit h, fun i j k _ => triple_of_orbit h i j k⟩
  · rintro ⟨p, t⟩
    by_contra h
    obtain ⟨⟨i, hi⟩, ⟨j, k, hjk⟩⟩ := (ambiguity_iff u v).mp ⟨w, z, p, h⟩
    have hne : j ≠ k := by
      rintro rfl
      exact hjk (by simp)
    exact h ((one_triple hi hjk).mpr ⟨p, t i j k hne⟩)

private theorem both_orientations {R : I → I → Prop}
    (hr : ∀ i j, i ≠ j → R i j ∨ R j i)
    (h : ∀ i j, R i j → w i - w j = u i - u j ∨ w i - w j = -(u i - u j)) :
    ∀ i j, w i - w j = u i - u j ∨ w i - w j = -(u i - u j) := by
  intro i j
  by_cases e : i = j
  · simp [e]
  rcases hr i j e with ij|ji
  · exact h i j ij
  · rcases h j i ji with d|d
    · left
      simpa only [neg_sub] using congrArg Neg.neg d
    · right
      simpa only [neg_sub] using congrArg Neg.neg d

/-- For an arbitrary choice of at least one ordering of each distinct
pair of like-type slots, only the individual classes, the rotation
quotients and the reflection products in those orderings are needed. -/
theorem sparse_pairs_iff (u : I → A) (v : J → A) (w : I → A) (z : J → A)
    (R : I → I → Prop) (S : J → J → Prop)
    (hr : ∀ i j, i ≠ j → R i j ∨ R j i) (hs : ∀ j k, j ≠ k → S j k ∨ S k j) :
    Pairs u v w z ↔
      (∀ l, IsConj (entry u v l) (entry w z l)) ∧
      (∀ i j, R i j → IsConj (rot (u i) * (rot (u j))⁻¹) (rot (w i) * (rot (w j))⁻¹)) ∧
      (∀ j k, S j k → IsConj (refln (v j) * refln (v k)) (refln (z j) * refln (z k))) := by
  constructor
  · exact fun h => ⟨h.1, fun i j _ => h.2.2 (.inl i) (.inl j),
      fun j k _ => h.2.1 (.inr j) (.inr k)⟩
  · rintro ⟨h, hu, hv⟩
    apply (pairs_iff u v w z).mpr
    constructor
    · apply common_sign
      · exact fun i => (rot_iff _ _).mp (h (.inl i))
      · apply both_orientations hr
        intro i j r
        have t : w i + -w j = u i + -u j ∨ w i + -w j = -(u i + -u j) :=
          (rot_iff _ _).mp (hu i j r)
        simpa only [sub_eq_add_neg] using t
    · apply reflection_sign
      · exact fun j => (refln_iff _ _).mp (h (.inr j))
      · apply both_orientations hs
        exact fun j k s => (rot_iff _ _).mp (hv j k s)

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

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- The two specified tuples agree through length two and differ on one triple. -/
theorem words :
    sameTwo = true ∧ tri bad = one ∧ tri good = (2,false) ∧
    conjEq (tri bad) (tri good) = false := by
  decide +kernel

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
theorem planar_failure : planar bad (5 : K) 1 5 0 2 4 = -3 := by
  change 8*((5:K)^2+1^2+5^2+0^2+2^2+4^2) -
    ((5+5+2)^2+(1+0+4)^2+(5+5+4)^2+(1+0+ -2)^2+(5+5+ - -4)^2+(1+ -0+2)^2) = -3
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Uniform positive lower bound on the other planar form. -/
theorem planar_pass (a b c d e f : K) :
    a^2+b^2+c^2+d^2+e^2+f^2 ≤ planar good a b c d e f := by
  change _ ≤ 8*(a^2+b^2+c^2+d^2+e^2+f^2) -
    ((a+c+e)^2+(b+d+f)^2+(a+c+f)^2+(b+d+ -e)^2+
    (a+c+ -f)^2+(b+ -d+ -e)^2)
  linarith only [sq_nonneg (a-c),sq_nonneg (a-e),sq_nonneg (c-e),
    sq_nonneg (b+e),sq_nonneg (b-d),sq_nonneg (b-f),sq_nonneg (d-f),
    sq_nonneg d, sq_nonneg f]

/-- Nonnegative shifted forms for the three nontrivial scalar characters. -/
theorem scalar_pass (a b c : K) :
    0 ≤ scalar (-1) 1 a b c ∧ 0 ≤ scalar 1 (-1) a b c ∧
    0 ≤ scalar (-1) (-1) a b c := by
  unfold scalar
  refine ⟨?_, ?_, ?_⟩
  · linarith only [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (b+c),
      sq_nonneg a,sq_nonneg b,sq_nonneg c]
  · linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),
      sq_nonneg a,sq_nonneg b,sq_nonneg c]
  · linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b+c),
      sq_nonneg a,sq_nonneg b,sq_nonneg c]

end SquareWitness

end

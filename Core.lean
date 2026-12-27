/-
Author dIHlHIb. Written and checked with AI. No human review.
All quantities are integers after clearing denominators. D is one unit.
-/
import Std

namespace Feedback

/-- One-step reachability with freely chosen ties. The disjuncts are
the two closed intervals obtained by choosing the bit +1 or -1. -/
theorem reachable (D E w a : Int) (he : 0 < E)
    (wl : -D-E ≤ w) (wh : w ≤ D+E)
    (al : -D ≤ a) (ah : a+2*E ≤ D) :
    ∃ v : Int, a ≤ v ∧ v ≤ a+2*E ∧
      ((w-2*D+E ≤ v ∧ v ≤ w-E) ∨ (w+E ≤ v ∧ v ≤ w+2*D-E)) := by
  by_cases h : a ≤ w-E
  · exact ⟨max a (w-2*D+E), by omega⟩
  · exact ⟨max a (w+E), by omega⟩

/-- For one delay, U1..U6 are the six deficits 1-u, G is 1-P,
A is e times F, and l counts indices t < j. All share a scale except l.
The conclusion is six times the bound on the mean deficit. -/
theorem six (E G A l U1 U2 U3 U4 U5 U6 : Int)
    (ha : 0 ≤ A) (he : A ≤ E) (hl : 0 ≤ l) (hh : l ≤ 6)
    (gap : l*A ≤ G)
    (h1 : U1 ≤ if 1 ≤ l then max (6*E) G else 0)
    (h2 : U2 ≤ if 2 ≤ l then max (6*E) G else 0)
    (h3 : U3 ≤ if 3 ≤ l then max (6*E) G else 0)
    (h4 : U4 ≤ if 4 ≤ l then max (6*E) G else 0)
    (h5 : U5 ≤ if 5 ≤ l then max (6*E) G else 0)
    (h6 : U6 ≤ if 6 ≤ l then max (6*E) G else 0) :
    U1+U2+U3+U4+U5+U6 ≤ 6*G + 36*(E-A) := by
  have cases : l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 ∨ l=5 ∨ l=6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst l <;>
    simp at h1 h2 h3 h4 h5 h6 gap <;> omega

/-- W is the sum of the six feedback values scaled by D².
C is the sum of the six corrections, scaled by D. Substitute 1+b
for the lower bound on P(0) before using this lemma. -/
theorem aggregate (D E M B C W : Int) (hm : 0 ≤ M) (hc : C ≤ 12*E)
    (lower : 6*((D+B)*D - 6*E*M - (2*E+5*B)*M) - (D+M)*C ≤ W)
    (upper : W ≤ 6*(D+E)*D - D*C) :
    (B-E)*D ≤ (10*E+5*B)*M := by
  have h := Int.mul_le_mul_of_nonneg_right hc hm
  rw [Int.mul_comm C M] at h
  simp only [Int.add_mul, Int.sub_mul, Int.mul_assoc, Int.mul_add] at lower upper h ⊢
  omega

/-- Combine the coefficient and aggregate inequalities. Dividing by
D² gives b(2-19e) ≤ e(2+26e). -/
theorem eliminate (D E M B : Int) (hd : 0 < D) (he : 0 < E)
    (small : 10*E ≤ D) (hb : 0 ≤ B)
    (mass : M*(2*D-4*E) ≤ 3*E*D)
    (block : (B-E)*D ≤ (10*E+5*B)*M) :
    B*(2*D-19*E) ≤ E*(2*D+26*E) := by
  have h := Int.mul_le_mul_of_nonneg_right block (show 0 ≤ 2*D-4*E by omega)
  have g := Int.mul_le_mul_of_nonneg_left mass (show 0 ≤ 10*E+5*B by omega)
  rw [Int.mul_assoc (B-E), Int.mul_comm D (2*D-4*E),
      ← Int.mul_assoc (B-E), Int.mul_assoc (10*E+5*B)] at h
  rw [← Int.mul_assoc (10*E+5*B) (3*E) D] at g
  have q := Int.le_of_mul_le_mul_right (Int.le_trans h g) hd
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add] at q ⊢
  simp only [Int.mul_left_comm B (2 : Int), Int.mul_left_comm B (4 : Int),
    Int.mul_left_comm B (19 : Int), Int.mul_left_comm E (2 : Int),
    Int.mul_left_comm E (4 : Int), Int.mul_left_comm E (26 : Int), Int.mul_assoc,
    Int.mul_left_comm E (3 : Int), Int.mul_left_comm B (3 : Int)] at q ⊢
  omega

end Feedback

import Std

/- Arithmetic only. Assumes all layers have size at most 15, and that no
   four equally spaced layers all have size 15. The geometric exclusions
   are external to this lemma. Indices are 0,...,7 in order. -/
namespace HeightProfiles
set_option maxHeartbeats 5000000

theorem classify (a b c d e f g h : Nat)
    (ha : a ≤ 15) (hb : b ≤ 15) (hc : c ≤ 15) (hd : d ≤ 15)
    (he : e ≤ 15) (hf : f ≤ 15) (hg : g ≤ 15) (hh : h ≤ 15)
    (total : a+b+c+d+e+f+g+h = 118)
    (p0 : a+b+c+d ≤ 59) (p1 : b+c+d+e ≤ 59)
    (p2 : c+d+e+f ≤ 59) (p3 : d+e+f+g ≤ 59) (p4 : e+f+g+h ≤ 59)
    (even : a+c+e+g ≤ 59) (odd : b+d+f+h ≤ 59) :
    (a=15 ∧ b=15 ∧ c=15 ∧ d=14 ∧ e=14 ∧ f=15 ∧ g=15 ∧ h=15) ∨
    (a=15 ∧ b=15 ∧ c=14 ∧ d=15 ∧ e=15 ∧ f=14 ∧ g=15 ∧ h=15) ∨
    (a=15 ∧ b=15 ∧ c=15 ∧ d=14 ∧ e=15 ∧ f=15 ∧ g=14 ∧ h=15) ∨
    (a=15 ∧ b=14 ∧ c=15 ∧ d=15 ∧ e=14 ∧ f=15 ∧ g=15 ∧ h=15) := by
  omega

#print axioms classify
end HeightProfiles

import Std

namespace SliceCounts

set_option maxHeartbeats 100000000

theorem eight (a b c d e f g h : Nat)
    (ha : a ≤ 16) (hb : b ≤ 16) (hc : c ≤ 16) (hd : d ≤ 16)
    (he : e ≤ 16) (hf : f ≤ 16) (hg : g ≤ 16) (hh : h ≤ 16)
    (hs : 121 ≤ a+b+c+d+e+f+g+h) :
    a = 16 ∨ b = 16 ∨ c = 16 ∨ d = 16 ∨ e = 16 ∨ f = 16 ∨ g = 16 ∨ h = 16 := by
  omega

theorem seven (a b c d e f g : Nat)
    (ha : a ≤ 13) (hb : b ≤ 13) (hc : c ≤ 13) (hd : d ≤ 13)
    (he : e ≤ 13) (hf : f ≤ 13) (hg : g ≤ 13)
    (hs : 89 ≤ a+b+c+d+e+f+g) :
    (a = 13 ∧ b = 13 ∧ c = 13) ∨ (b = 13 ∧ c = 13 ∧ d = 13) ∨
    (c = 13 ∧ d = 13 ∧ e = 13) ∨ (d = 13 ∧ e = 13 ∧ f = 13) ∨
    (e = 13 ∧ f = 13 ∧ g = 13) ∨ (a = 13 ∧ c = 13 ∧ e = 13) ∨
    (b = 13 ∧ d = 13 ∧ f = 13) ∨ (c = 13 ∧ e = 13 ∧ g = 13) ∨
    (a = 13 ∧ d = 13 ∧ g = 13) := by
  omega

#print axioms eight
#print axioms seven

structure Pt where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def onLine (p q r : Pt) : Prop :=
  (q.x-p.x)*(r.y-p.y) = (q.y-p.y)*(r.x-p.x) ∧
  (q.x-p.x)*(r.z-p.z) = (q.z-p.z)*(r.x-p.x) ∧
  (q.y-p.y)*(r.z-p.z) = (q.z-p.z)*(r.y-p.y)

theorem midpoint (p q r : Pt) (h : p.z < q.z) (hz : p.z + r.z = 2*q.z) :
    onLine p q r ↔ (p.x + r.x = 2*q.x ∧ p.y + r.y = 2*q.y) := by
  have dz : r.z-p.z = (q.z-p.z)*2 := by omega
  have nz : q.z-p.z ≠ 0 := by omega
  constructor
  · intro H
    obtain ⟨_, hx, hy⟩ := H
    rw [dz, ← Int.mul_assoc, Int.mul_comm (q.x-p.x), Int.mul_assoc] at hx
    rw [dz, ← Int.mul_assoc, Int.mul_comm (q.y-p.y), Int.mul_assoc] at hy
    have ex := Int.eq_of_mul_eq_mul_left nz hx
    have ey := Int.eq_of_mul_eq_mul_left nz hy
    omega
  · rintro ⟨hx, hy⟩
    have dx : r.x-p.x = (q.x-p.x)*2 := by omega
    have dy : r.y-p.y = (q.y-p.y)*2 := by omega
    unfold onLine
    rw [dx, dy, dz]
    exact ⟨by rw [Int.mul_left_comm], by rw [Int.mul_left_comm], by rw [Int.mul_left_comm]⟩

#print axioms midpoint

instance (p q r : Pt) : Decidable (onLine p q r) := by
  unfold onLine
  infer_instance

def inside (n : Nat) (p : Pt) : Prop :=
  0 ≤ p.x ∧ p.x < n ∧ 0 ≤ p.y ∧ p.y < n ∧ 0 ≤ p.z ∧ p.z < n

instance (n : Nat) (p : Pt) : Decidable (inside n p) := by
  unfold inside
  infer_instance

-- For each point, all pairs of points later in the list are checked.
def headOK : List Pt → Bool
  | [] => true
  | p :: ps => decide (ps.Pairwise (fun q r => ¬ onLine p q r))

def triples : List Pt → Bool
  | [] => true
  | p :: ps => decide (ps.Pairwise (fun q r => ¬ onLine p q r)) && triples ps

theorem step (p : Pt) (ps : List Pt) (h : headOK (p :: ps) = true)
    (t : triples ps = true) : triples (p :: ps) = true := by
  exact Bool.and_eq_true_iff.mpr ⟨h, t⟩

theorem sound (ps : List Pt) (ok : triples ps = true) :
    ∀ (i j k : Nat) (hi : i < ps.length) (hj : j < ps.length) (hk : k < ps.length),
      i < j → j < k → ¬ onLine ps[i] ps[j] ps[k] := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [triples, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro i j k hi hj hk ij jk
    cases k with
    | zero => omega
    | succ k =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.length_cons] at hi hj hk
        cases i with
        | zero =>
          exact (List.pairwise_iff_getElem.mp ok.1) j k (by omega) (by omega) (by omega)
        | succ i =>
          exact ih ok.2 i j k (by omega) (by omega) (by omega) (by omega) (by omega)

def Valid (n m : Nat) (ps : List Pt) : Prop :=
  ps.length = m ∧ ps.Nodup ∧ (∀ p ∈ ps, inside n p) ∧
  ∀ (i j k : Nat) (hi : i < ps.length) (hj : j < ps.length) (hk : k < ps.length),
    i < j → j < k → ¬ onLine ps[i] ps[j] ps[k]

#print axioms sound

def w7 : List Pt := [
  ⟨0,0,5⟩, ⟨0,1,2⟩, ⟨0,2,1⟩, ⟨0,3,3⟩, ⟨0,3,4⟩, ⟨0,4,3⟩,
  ⟨0,4,6⟩, ⟨0,5,0⟩, ⟨0,6,4⟩, ⟨1,0,0⟩, ⟨1,0,2⟩, ⟨1,1,4⟩,
  ⟨1,1,6⟩, ⟨1,2,0⟩, ⟨1,3,5⟩, ⟨1,3,6⟩, ⟨1,4,1⟩, ⟨1,5,3⟩,
  ⟨1,5,5⟩, ⟨1,6,1⟩, ⟨1,6,3⟩, ⟨2,0,2⟩, ⟨2,0,3⟩, ⟨2,1,4⟩,
  ⟨2,1,5⟩, ⟨2,2,0⟩, ⟨2,3,0⟩, ⟨2,4,1⟩, ⟨2,5,1⟩, ⟨2,5,5⟩,
  ⟨2,6,6⟩, ⟨3,0,1⟩, ⟨3,0,5⟩, ⟨3,1,0⟩, ⟨3,1,1⟩, ⟨3,2,4⟩,
  ⟨3,2,5⟩, ⟨3,3,6⟩, ⟨3,4,2⟩, ⟨3,4,6⟩, ⟨3,5,0⟩, ⟨3,5,2⟩,
  ⟨3,6,3⟩, ⟨3,6,4⟩, ⟨4,0,4⟩, ⟨4,1,2⟩, ⟨4,1,5⟩, ⟨4,2,1⟩,
  ⟨4,4,0⟩, ⟨4,4,4⟩, ⟨4,5,1⟩, ⟨4,5,6⟩, ⟨4,6,5⟩, ⟨4,6,6⟩,
  ⟨5,0,1⟩, ⟨5,0,4⟩, ⟨5,1,0⟩, ⟨5,1,6⟩, ⟨5,3,5⟩, ⟨5,4,0⟩,
  ⟨5,5,3⟩, ⟨5,6,1⟩, ⟨6,0,0⟩, ⟨6,0,3⟩, ⟨6,1,3⟩, ⟨6,2,4⟩,
  ⟨6,2,5⟩, ⟨6,3,0⟩, ⟨6,3,1⟩, ⟨6,4,2⟩, ⟨6,4,4⟩, ⟨6,5,2⟩,
  ⟨6,5,6⟩, ⟨6,6,5⟩]

theorem part7_0 : headOK (w7.drop 0) = true := by decide +kernel
theorem part7_1 : headOK (w7.drop 1) = true := by decide +kernel
theorem part7_2 : headOK (w7.drop 2) = true := by decide +kernel
theorem part7_3 : headOK (w7.drop 3) = true := by decide +kernel
theorem part7_4 : headOK (w7.drop 4) = true := by decide +kernel
theorem part7_5 : headOK (w7.drop 5) = true := by decide +kernel
theorem part7_6 : headOK (w7.drop 6) = true := by decide +kernel
theorem part7_7 : headOK (w7.drop 7) = true := by decide +kernel
theorem part7_8 : headOK (w7.drop 8) = true := by decide +kernel
theorem part7_9 : headOK (w7.drop 9) = true := by decide +kernel
theorem part7_10 : headOK (w7.drop 10) = true := by decide +kernel
theorem part7_11 : headOK (w7.drop 11) = true := by decide +kernel
theorem part7_12 : headOK (w7.drop 12) = true := by decide +kernel
theorem part7_13 : headOK (w7.drop 13) = true := by decide +kernel
theorem part7_14 : headOK (w7.drop 14) = true := by decide +kernel
theorem part7_15 : headOK (w7.drop 15) = true := by decide +kernel
theorem part7_16 : headOK (w7.drop 16) = true := by decide +kernel
theorem part7_17 : headOK (w7.drop 17) = true := by decide +kernel
theorem part7_18 : headOK (w7.drop 18) = true := by decide +kernel
theorem part7_19 : headOK (w7.drop 19) = true := by decide +kernel
theorem part7_20 : headOK (w7.drop 20) = true := by decide +kernel
theorem part7_21 : headOK (w7.drop 21) = true := by decide +kernel
theorem part7_22 : headOK (w7.drop 22) = true := by decide +kernel
theorem part7_23 : headOK (w7.drop 23) = true := by decide +kernel
theorem part7_24 : headOK (w7.drop 24) = true := by decide +kernel
theorem part7_25 : headOK (w7.drop 25) = true := by decide +kernel
theorem part7_26 : headOK (w7.drop 26) = true := by decide +kernel
theorem part7_27 : headOK (w7.drop 27) = true := by decide +kernel
theorem part7_28 : headOK (w7.drop 28) = true := by decide +kernel
theorem part7_29 : headOK (w7.drop 29) = true := by decide +kernel
theorem part7_30 : headOK (w7.drop 30) = true := by decide +kernel
theorem part7_31 : headOK (w7.drop 31) = true := by decide +kernel
theorem part7_32 : headOK (w7.drop 32) = true := by decide +kernel
theorem part7_33 : headOK (w7.drop 33) = true := by decide +kernel
theorem part7_34 : headOK (w7.drop 34) = true := by decide +kernel
theorem part7_35 : headOK (w7.drop 35) = true := by decide +kernel
theorem part7_36 : headOK (w7.drop 36) = true := by decide +kernel
theorem part7_37 : headOK (w7.drop 37) = true := by decide +kernel
theorem part7_38 : headOK (w7.drop 38) = true := by decide +kernel
theorem part7_39 : headOK (w7.drop 39) = true := by decide +kernel
theorem part7_40 : headOK (w7.drop 40) = true := by decide +kernel
theorem part7_41 : headOK (w7.drop 41) = true := by decide +kernel
theorem part7_42 : headOK (w7.drop 42) = true := by decide +kernel
theorem part7_43 : headOK (w7.drop 43) = true := by decide +kernel
theorem part7_44 : headOK (w7.drop 44) = true := by decide +kernel
theorem part7_45 : headOK (w7.drop 45) = true := by decide +kernel
theorem part7_46 : headOK (w7.drop 46) = true := by decide +kernel
theorem part7_47 : headOK (w7.drop 47) = true := by decide +kernel
theorem part7_48 : headOK (w7.drop 48) = true := by decide +kernel
theorem part7_49 : headOK (w7.drop 49) = true := by decide +kernel
theorem part7_50 : headOK (w7.drop 50) = true := by decide +kernel
theorem part7_51 : headOK (w7.drop 51) = true := by decide +kernel
theorem part7_52 : headOK (w7.drop 52) = true := by decide +kernel
theorem part7_53 : headOK (w7.drop 53) = true := by decide +kernel
theorem part7_54 : headOK (w7.drop 54) = true := by decide +kernel
theorem part7_55 : headOK (w7.drop 55) = true := by decide +kernel
theorem part7_56 : headOK (w7.drop 56) = true := by decide +kernel
theorem part7_57 : headOK (w7.drop 57) = true := by decide +kernel
theorem part7_58 : headOK (w7.drop 58) = true := by decide +kernel
theorem part7_59 : headOK (w7.drop 59) = true := by decide +kernel
theorem part7_60 : headOK (w7.drop 60) = true := by decide +kernel
theorem part7_61 : headOK (w7.drop 61) = true := by decide +kernel
theorem part7_62 : headOK (w7.drop 62) = true := by decide +kernel
theorem part7_63 : headOK (w7.drop 63) = true := by decide +kernel
theorem part7_64 : headOK (w7.drop 64) = true := by decide +kernel
theorem part7_65 : headOK (w7.drop 65) = true := by decide +kernel
theorem part7_66 : headOK (w7.drop 66) = true := by decide +kernel
theorem part7_67 : headOK (w7.drop 67) = true := by decide +kernel
theorem part7_68 : headOK (w7.drop 68) = true := by decide +kernel
theorem part7_69 : headOK (w7.drop 69) = true := by decide +kernel
theorem part7_70 : headOK (w7.drop 70) = true := by decide +kernel
theorem part7_71 : headOK (w7.drop 71) = true := by decide +kernel
theorem part7_72 : headOK (w7.drop 72) = true := by decide +kernel
theorem part7_73 : headOK (w7.drop 73) = true := by decide +kernel

theorem witness7 : Valid 7 74 w7 := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, sound _ ?_⟩
  unfold w7
  refine step _ _ part7_0 ?_
  refine step _ _ part7_1 ?_
  refine step _ _ part7_2 ?_
  refine step _ _ part7_3 ?_
  refine step _ _ part7_4 ?_
  refine step _ _ part7_5 ?_
  refine step _ _ part7_6 ?_
  refine step _ _ part7_7 ?_
  refine step _ _ part7_8 ?_
  refine step _ _ part7_9 ?_
  refine step _ _ part7_10 ?_
  refine step _ _ part7_11 ?_
  refine step _ _ part7_12 ?_
  refine step _ _ part7_13 ?_
  refine step _ _ part7_14 ?_
  refine step _ _ part7_15 ?_
  refine step _ _ part7_16 ?_
  refine step _ _ part7_17 ?_
  refine step _ _ part7_18 ?_
  refine step _ _ part7_19 ?_
  refine step _ _ part7_20 ?_
  refine step _ _ part7_21 ?_
  refine step _ _ part7_22 ?_
  refine step _ _ part7_23 ?_
  refine step _ _ part7_24 ?_
  refine step _ _ part7_25 ?_
  refine step _ _ part7_26 ?_
  refine step _ _ part7_27 ?_
  refine step _ _ part7_28 ?_
  refine step _ _ part7_29 ?_
  refine step _ _ part7_30 ?_
  refine step _ _ part7_31 ?_
  refine step _ _ part7_32 ?_
  refine step _ _ part7_33 ?_
  refine step _ _ part7_34 ?_
  refine step _ _ part7_35 ?_
  refine step _ _ part7_36 ?_
  refine step _ _ part7_37 ?_
  refine step _ _ part7_38 ?_
  refine step _ _ part7_39 ?_
  refine step _ _ part7_40 ?_
  refine step _ _ part7_41 ?_
  refine step _ _ part7_42 ?_
  refine step _ _ part7_43 ?_
  refine step _ _ part7_44 ?_
  refine step _ _ part7_45 ?_
  refine step _ _ part7_46 ?_
  refine step _ _ part7_47 ?_
  refine step _ _ part7_48 ?_
  refine step _ _ part7_49 ?_
  refine step _ _ part7_50 ?_
  refine step _ _ part7_51 ?_
  refine step _ _ part7_52 ?_
  refine step _ _ part7_53 ?_
  refine step _ _ part7_54 ?_
  refine step _ _ part7_55 ?_
  refine step _ _ part7_56 ?_
  refine step _ _ part7_57 ?_
  refine step _ _ part7_58 ?_
  refine step _ _ part7_59 ?_
  refine step _ _ part7_60 ?_
  refine step _ _ part7_61 ?_
  refine step _ _ part7_62 ?_
  refine step _ _ part7_63 ?_
  refine step _ _ part7_64 ?_
  refine step _ _ part7_65 ?_
  refine step _ _ part7_66 ?_
  refine step _ _ part7_67 ?_
  refine step _ _ part7_68 ?_
  refine step _ _ part7_69 ?_
  refine step _ _ part7_70 ?_
  refine step _ _ part7_71 ?_
  refine step _ _ part7_72 ?_
  refine step _ _ part7_73 ?_
  rfl

#print axioms witness7

def w8 : List Pt := [
  ⟨0,0,4⟩, ⟨0,0,6⟩, ⟨0,1,2⟩, ⟨0,1,7⟩, ⟨0,2,2⟩, ⟨0,2,4⟩,
  ⟨0,3,5⟩, ⟨0,4,1⟩, ⟨0,4,3⟩, ⟨0,5,0⟩, ⟨0,5,6⟩, ⟨0,6,3⟩,
  ⟨0,6,5⟩, ⟨1,0,2⟩, ⟨1,0,7⟩, ⟨1,1,1⟩, ⟨1,1,5⟩, ⟨1,2,1⟩,
  ⟨1,2,4⟩, ⟨1,3,0⟩, ⟨1,3,6⟩, ⟨1,4,7⟩, ⟨1,5,0⟩, ⟨1,5,2⟩,
  ⟨1,6,4⟩, ⟨1,7,3⟩, ⟨1,7,5⟩, ⟨2,0,2⟩, ⟨2,0,4⟩, ⟨2,1,1⟩,
  ⟨2,1,4⟩, ⟨2,2,7⟩, ⟨2,4,7⟩, ⟨2,5,1⟩, ⟨2,6,0⟩, ⟨2,6,2⟩,
  ⟨2,7,0⟩, ⟨2,7,6⟩, ⟨3,0,5⟩, ⟨3,1,0⟩, ⟨3,1,6⟩, ⟨3,4,5⟩,
  ⟨3,4,6⟩, ⟨3,5,7⟩, ⟨3,6,7⟩, ⟨3,7,1⟩, ⟨3,7,3⟩, ⟨4,0,1⟩,
  ⟨4,0,3⟩, ⟨4,1,7⟩, ⟨4,2,7⟩, ⟨4,3,5⟩, ⟨4,3,6⟩, ⟨4,6,0⟩,
  ⟨4,6,6⟩, ⟨4,7,5⟩, ⟨5,0,0⟩, ⟨5,0,6⟩, ⟨5,1,0⟩, ⟨5,1,2⟩,
  ⟨5,2,1⟩, ⟨5,3,7⟩, ⟨5,5,7⟩, ⟨5,6,1⟩, ⟨5,6,4⟩, ⟨5,7,2⟩,
  ⟨5,7,4⟩, ⟨6,0,3⟩, ⟨6,0,5⟩, ⟨6,1,4⟩, ⟨6,2,0⟩, ⟨6,2,2⟩,
  ⟨6,3,7⟩, ⟨6,4,0⟩, ⟨6,4,6⟩, ⟨6,5,1⟩, ⟨6,5,4⟩, ⟨6,6,1⟩,
  ⟨6,6,5⟩, ⟨6,7,2⟩, ⟨6,7,7⟩, ⟨7,1,3⟩, ⟨7,1,5⟩, ⟨7,2,0⟩,
  ⟨7,2,6⟩, ⟨7,3,1⟩, ⟨7,3,3⟩, ⟨7,4,5⟩, ⟨7,5,2⟩, ⟨7,5,4⟩,
  ⟨7,6,2⟩, ⟨7,6,7⟩, ⟨7,7,4⟩, ⟨7,7,6⟩]

theorem part8_0 : headOK (w8.drop 0) = true := by decide +kernel
theorem part8_1 : headOK (w8.drop 1) = true := by decide +kernel
theorem part8_2 : headOK (w8.drop 2) = true := by decide +kernel
theorem part8_3 : headOK (w8.drop 3) = true := by decide +kernel
theorem part8_4 : headOK (w8.drop 4) = true := by decide +kernel
theorem part8_5 : headOK (w8.drop 5) = true := by decide +kernel
theorem part8_6 : headOK (w8.drop 6) = true := by decide +kernel
theorem part8_7 : headOK (w8.drop 7) = true := by decide +kernel
theorem part8_8 : headOK (w8.drop 8) = true := by decide +kernel
theorem part8_9 : headOK (w8.drop 9) = true := by decide +kernel
theorem part8_10 : headOK (w8.drop 10) = true := by decide +kernel
theorem part8_11 : headOK (w8.drop 11) = true := by decide +kernel
theorem part8_12 : headOK (w8.drop 12) = true := by decide +kernel
theorem part8_13 : headOK (w8.drop 13) = true := by decide +kernel
theorem part8_14 : headOK (w8.drop 14) = true := by decide +kernel
theorem part8_15 : headOK (w8.drop 15) = true := by decide +kernel
theorem part8_16 : headOK (w8.drop 16) = true := by decide +kernel
theorem part8_17 : headOK (w8.drop 17) = true := by decide +kernel
theorem part8_18 : headOK (w8.drop 18) = true := by decide +kernel
theorem part8_19 : headOK (w8.drop 19) = true := by decide +kernel
theorem part8_20 : headOK (w8.drop 20) = true := by decide +kernel
theorem part8_21 : headOK (w8.drop 21) = true := by decide +kernel
theorem part8_22 : headOK (w8.drop 22) = true := by decide +kernel
theorem part8_23 : headOK (w8.drop 23) = true := by decide +kernel
theorem part8_24 : headOK (w8.drop 24) = true := by decide +kernel
theorem part8_25 : headOK (w8.drop 25) = true := by decide +kernel
theorem part8_26 : headOK (w8.drop 26) = true := by decide +kernel
theorem part8_27 : headOK (w8.drop 27) = true := by decide +kernel
theorem part8_28 : headOK (w8.drop 28) = true := by decide +kernel
theorem part8_29 : headOK (w8.drop 29) = true := by decide +kernel
theorem part8_30 : headOK (w8.drop 30) = true := by decide +kernel
theorem part8_31 : headOK (w8.drop 31) = true := by decide +kernel
theorem part8_32 : headOK (w8.drop 32) = true := by decide +kernel
theorem part8_33 : headOK (w8.drop 33) = true := by decide +kernel
theorem part8_34 : headOK (w8.drop 34) = true := by decide +kernel
theorem part8_35 : headOK (w8.drop 35) = true := by decide +kernel
theorem part8_36 : headOK (w8.drop 36) = true := by decide +kernel
theorem part8_37 : headOK (w8.drop 37) = true := by decide +kernel
theorem part8_38 : headOK (w8.drop 38) = true := by decide +kernel
theorem part8_39 : headOK (w8.drop 39) = true := by decide +kernel
theorem part8_40 : headOK (w8.drop 40) = true := by decide +kernel
theorem part8_41 : headOK (w8.drop 41) = true := by decide +kernel
theorem part8_42 : headOK (w8.drop 42) = true := by decide +kernel
theorem part8_43 : headOK (w8.drop 43) = true := by decide +kernel
theorem part8_44 : headOK (w8.drop 44) = true := by decide +kernel
theorem part8_45 : headOK (w8.drop 45) = true := by decide +kernel
theorem part8_46 : headOK (w8.drop 46) = true := by decide +kernel
theorem part8_47 : headOK (w8.drop 47) = true := by decide +kernel
theorem part8_48 : headOK (w8.drop 48) = true := by decide +kernel
theorem part8_49 : headOK (w8.drop 49) = true := by decide +kernel
theorem part8_50 : headOK (w8.drop 50) = true := by decide +kernel
theorem part8_51 : headOK (w8.drop 51) = true := by decide +kernel
theorem part8_52 : headOK (w8.drop 52) = true := by decide +kernel
theorem part8_53 : headOK (w8.drop 53) = true := by decide +kernel
theorem part8_54 : headOK (w8.drop 54) = true := by decide +kernel
theorem part8_55 : headOK (w8.drop 55) = true := by decide +kernel
theorem part8_56 : headOK (w8.drop 56) = true := by decide +kernel
theorem part8_57 : headOK (w8.drop 57) = true := by decide +kernel
theorem part8_58 : headOK (w8.drop 58) = true := by decide +kernel
theorem part8_59 : headOK (w8.drop 59) = true := by decide +kernel
theorem part8_60 : headOK (w8.drop 60) = true := by decide +kernel
theorem part8_61 : headOK (w8.drop 61) = true := by decide +kernel
theorem part8_62 : headOK (w8.drop 62) = true := by decide +kernel
theorem part8_63 : headOK (w8.drop 63) = true := by decide +kernel
theorem part8_64 : headOK (w8.drop 64) = true := by decide +kernel
theorem part8_65 : headOK (w8.drop 65) = true := by decide +kernel
theorem part8_66 : headOK (w8.drop 66) = true := by decide +kernel
theorem part8_67 : headOK (w8.drop 67) = true := by decide +kernel
theorem part8_68 : headOK (w8.drop 68) = true := by decide +kernel
theorem part8_69 : headOK (w8.drop 69) = true := by decide +kernel
theorem part8_70 : headOK (w8.drop 70) = true := by decide +kernel
theorem part8_71 : headOK (w8.drop 71) = true := by decide +kernel
theorem part8_72 : headOK (w8.drop 72) = true := by decide +kernel
theorem part8_73 : headOK (w8.drop 73) = true := by decide +kernel
theorem part8_74 : headOK (w8.drop 74) = true := by decide +kernel
theorem part8_75 : headOK (w8.drop 75) = true := by decide +kernel
theorem part8_76 : headOK (w8.drop 76) = true := by decide +kernel
theorem part8_77 : headOK (w8.drop 77) = true := by decide +kernel
theorem part8_78 : headOK (w8.drop 78) = true := by decide +kernel
theorem part8_79 : headOK (w8.drop 79) = true := by decide +kernel
theorem part8_80 : headOK (w8.drop 80) = true := by decide +kernel
theorem part8_81 : headOK (w8.drop 81) = true := by decide +kernel
theorem part8_82 : headOK (w8.drop 82) = true := by decide +kernel
theorem part8_83 : headOK (w8.drop 83) = true := by decide +kernel
theorem part8_84 : headOK (w8.drop 84) = true := by decide +kernel
theorem part8_85 : headOK (w8.drop 85) = true := by decide +kernel
theorem part8_86 : headOK (w8.drop 86) = true := by decide +kernel
theorem part8_87 : headOK (w8.drop 87) = true := by decide +kernel
theorem part8_88 : headOK (w8.drop 88) = true := by decide +kernel
theorem part8_89 : headOK (w8.drop 89) = true := by decide +kernel
theorem part8_90 : headOK (w8.drop 90) = true := by decide +kernel
theorem part8_91 : headOK (w8.drop 91) = true := by decide +kernel
theorem part8_92 : headOK (w8.drop 92) = true := by decide +kernel
theorem part8_93 : headOK (w8.drop 93) = true := by decide +kernel

theorem witness8 : Valid 8 94 w8 := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, sound _ ?_⟩
  unfold w8
  refine step _ _ part8_0 ?_
  refine step _ _ part8_1 ?_
  refine step _ _ part8_2 ?_
  refine step _ _ part8_3 ?_
  refine step _ _ part8_4 ?_
  refine step _ _ part8_5 ?_
  refine step _ _ part8_6 ?_
  refine step _ _ part8_7 ?_
  refine step _ _ part8_8 ?_
  refine step _ _ part8_9 ?_
  refine step _ _ part8_10 ?_
  refine step _ _ part8_11 ?_
  refine step _ _ part8_12 ?_
  refine step _ _ part8_13 ?_
  refine step _ _ part8_14 ?_
  refine step _ _ part8_15 ?_
  refine step _ _ part8_16 ?_
  refine step _ _ part8_17 ?_
  refine step _ _ part8_18 ?_
  refine step _ _ part8_19 ?_
  refine step _ _ part8_20 ?_
  refine step _ _ part8_21 ?_
  refine step _ _ part8_22 ?_
  refine step _ _ part8_23 ?_
  refine step _ _ part8_24 ?_
  refine step _ _ part8_25 ?_
  refine step _ _ part8_26 ?_
  refine step _ _ part8_27 ?_
  refine step _ _ part8_28 ?_
  refine step _ _ part8_29 ?_
  refine step _ _ part8_30 ?_
  refine step _ _ part8_31 ?_
  refine step _ _ part8_32 ?_
  refine step _ _ part8_33 ?_
  refine step _ _ part8_34 ?_
  refine step _ _ part8_35 ?_
  refine step _ _ part8_36 ?_
  refine step _ _ part8_37 ?_
  refine step _ _ part8_38 ?_
  refine step _ _ part8_39 ?_
  refine step _ _ part8_40 ?_
  refine step _ _ part8_41 ?_
  refine step _ _ part8_42 ?_
  refine step _ _ part8_43 ?_
  refine step _ _ part8_44 ?_
  refine step _ _ part8_45 ?_
  refine step _ _ part8_46 ?_
  refine step _ _ part8_47 ?_
  refine step _ _ part8_48 ?_
  refine step _ _ part8_49 ?_
  refine step _ _ part8_50 ?_
  refine step _ _ part8_51 ?_
  refine step _ _ part8_52 ?_
  refine step _ _ part8_53 ?_
  refine step _ _ part8_54 ?_
  refine step _ _ part8_55 ?_
  refine step _ _ part8_56 ?_
  refine step _ _ part8_57 ?_
  refine step _ _ part8_58 ?_
  refine step _ _ part8_59 ?_
  refine step _ _ part8_60 ?_
  refine step _ _ part8_61 ?_
  refine step _ _ part8_62 ?_
  refine step _ _ part8_63 ?_
  refine step _ _ part8_64 ?_
  refine step _ _ part8_65 ?_
  refine step _ _ part8_66 ?_
  refine step _ _ part8_67 ?_
  refine step _ _ part8_68 ?_
  refine step _ _ part8_69 ?_
  refine step _ _ part8_70 ?_
  refine step _ _ part8_71 ?_
  refine step _ _ part8_72 ?_
  refine step _ _ part8_73 ?_
  refine step _ _ part8_74 ?_
  refine step _ _ part8_75 ?_
  refine step _ _ part8_76 ?_
  refine step _ _ part8_77 ?_
  refine step _ _ part8_78 ?_
  refine step _ _ part8_79 ?_
  refine step _ _ part8_80 ?_
  refine step _ _ part8_81 ?_
  refine step _ _ part8_82 ?_
  refine step _ _ part8_83 ?_
  refine step _ _ part8_84 ?_
  refine step _ _ part8_85 ?_
  refine step _ _ part8_86 ?_
  refine step _ _ part8_87 ?_
  refine step _ _ part8_88 ?_
  refine step _ _ part8_89 ?_
  refine step _ _ part8_90 ?_
  refine step _ _ part8_91 ?_
  refine step _ _ part8_92 ?_
  refine step _ _ part8_93 ?_
  rfl

#print axioms witness8


-- With no full slices, one entire half consists of 15-point slices.
theorem half119 (a b c d e f g h : Nat)
    (ha : a ≤ 15) (hb : b ≤ 15) (hc : c ≤ 15) (hd : d ≤ 15)
    (he : e ≤ 15) (hf : f ≤ 15) (hg : g ≤ 15) (hh : h ≤ 15)
    (hs : 119 ≤ a+b+c+d+e+f+g+h) :
    (a = 15 ∧ b = 15 ∧ c = 15 ∧ d = 15) ∨
    (e = 15 ∧ f = 15 ∧ g = 15 ∧ h = 15) := by omega

-- x,y are two actual losses, r the rest. a,b,c are lower estimates.
theorem tight119 (x y r a b c : Nat) (hx : a ≤ x) (hy : b ≤ y) (hr : c ≤ r)
    (hs : x+y+r ≤ 9) (lower : 8 ≤ a+b+c) :
    (a+b+c = 9 → x = a ∧ y = b) ∧ (x = a ∨ y = b) := by omega

-- One-dimensional condition for a secant through levels 0,1,3 and 0,2,3.
theorem ratio13 (p q r : Int) : (q-p)*3 = r-p ↔ r = 3*q-2*p := by omega
theorem ratio23 (p q r : Int) : (q-p)*3 = (r-p)*2 ↔ 2*r = 3*q-p := by omega

#print axioms half119
#print axioms tight119
#print axioms ratio13
#print axioms ratio23

theorem lower7 : ∃ ps, Valid 7 74 ps := ⟨w7, witness7⟩
theorem lower8 : ∃ ps, Valid 8 94 ps := ⟨w8, witness8⟩
#print axioms lower7
#print axioms lower8
end SliceCounts

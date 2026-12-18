import Std
set_option autoImplicit false
namespace A006622

def energy (d : List Int) := (d.map fun x => x*x).sum
def charge (d : List Int) := (d.map fun x => (8-x)*x).sum

theorem identityD (d : List Int) : charge d = 8*d.sum - energy d := by
  induction d with
  | nil => rfl
  | cons x xs ih =>
    unfold charge energy at *
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.sum_cons,Int.sub_mul,Int.mul_add]
    omega

theorem integral (x : Int) : 0 ≤ x*(x-1) := by
  by_cases h : x ≥ 1
  · exact Int.mul_nonneg (by omega) (by omega)
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem localD (x : Int) :
    0 ≤ x*x ∧ 0 ≤ x*x + x ∧ 3*x ≤ x*x + 2 := by
  have a := integral x
  have b := integral (-x)
  have c := integral (x-1)
  simp only [Int.sub_mul,Int.mul_sub,Int.neg_mul,Int.mul_neg,Int.one_mul,Int.mul_one] at a b c
  omega

/-- Two integer supporting lines, charging the complement at slopes 0 and -1. -/
theorem subsetD {u d : List Int} (h : u.Sublist d) :
    3*u.sum ≤ energy d + 2*(u.length : Int) ∧
    4*u.sum ≤ energy d + d.sum + 2*(u.length : Int) := by
  induction h with
  | slnil => decide
  | cons x _ ih =>
    have := localD x
    unfold energy at *
    simp only [List.map_cons,List.sum_cons]
    omega
  | cons_cons x _ ih =>
    have := localD x
    unfold energy at *
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- Kay A.3 by row weight 8..14, for m−1 other rows. -/
def kay (m r : Nat) : Int :=
  let v : List Int := if m = 12 then [52,57,60,66,67,70,74] else [56,61,65,71,73,76,80]
  v[r-8]?.getD 0

def required (m r : Nat) : Int := 7*(r : Int) - kay m r
def tens (rs : List Nat) := (rs.filter (· == 10)).length

theorem line (m r : Nat) (hm : m = 12 ∨ m = 13) (lo : 8 ≤ r) (hi : r ≤ 14) :
    2*(r : Int) + (if m = 12 then 2 else 1) * (if r == 10 then 1 else 0) ≤
      required m r + (if m = 12 then 12 else 16) := by
  have casesR : r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hm with rfl|rfl <;>
    rcases casesR with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem budget (m : Nat) (hm : m = 12 ∨ m = 13) (rs : List Nat)
    (bounds : ∀ r ∈ rs, 8 ≤ r ∧ r ≤ 14) :
    2*(rs.sum : Int) + (if m = 12 then 2 else 1) * (tens rs : Int) ≤
      (rs.map (required m)).sum + (if m = 12 then 12 else 16) * (rs.length : Int) := by
  induction rs with
  | nil => simp [tens]
  | cons r rs ih =>
    have b := bounds r (by simp)
    have l := line m r hm b.1 b.2
    have a := ih fun x hx => bounds x (by simp [hx])
    rcases hm with rfl|rfl <;> cases h : (r == 10) <;>
      simp [tens,h] at a l ⊢ <;> omega

/-- The selected positions are in original column order. No positivity
assumption is made on column deficits, even outside the selected block. -/
theorem deficitCut (m : Nat) (rs : List Nat) (d : List Int)
    (mode : (m = 12 ∧ rs.sum = 102 ∧ d.sum = 10) ∨
            (m = 13 ∧ rs.sum = 109 ∧ d.sum = 3))
    (size : rs.length = m) (bounds : ∀ r ∈ rs, 8 ≤ r ∧ r ≤ 14)
    (kayIncidence : (rs.map (required m)).sum ≤ charge d) :
    (∀ u : List Int, u.Sublist d → u.length = 7 →
       u.sum < (if m = 12 then 12 else 9)) ∧
    (2 ≤ tens rs → ∀ u : List Int, u.Sublist d → u.length = 6 →
       u.sum < (if m = 12 then 10 else 7)) := by
  have b := budget m (by omega) rs bounds
  rw [identityD] at kayIncidence
  constructor
  · intro u hs len
    have := subsetD hs
    rcases mode with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> simp at b ⊢ <;> omega
  · intro t u hs len
    have := subsetD hs
    rcases mode with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> simp at b ⊢ <;> omega
end A006622

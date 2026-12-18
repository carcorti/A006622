import Outside
set_option autoImplicit false
namespace A006622

-- Transpose the incidence count. Each of the 17 columns is a list of row indices.
def top := List.range 7
def hit (c : Row) (i : Nat) : Bool := c.contains i
def degree (c : Row) := (top.filter (hit c)).length
def score (cs : Rows) (p : Row) := (cs.filter fun c => p.all (hit c)).length

theorem floorSeven (W S r : Nat) (hw : W ≥ 151) (heads : 7*r ≤ S)
    (tail : W ≤ S + 9*r) (six : S ≤ 65 + r) :
    70 ≤ S ∧ 9 ≤ r := by omega

theorem collisions (cs : Rows) :
    4 * (cs.map degree).sum ≤
      ((pick 2 top).map (score cs)).sum + 10 * cs.length := by
  have b := (balance hit top cs).2
  unfold score
  unfold degree
  rw [doubleCount]
  simpa only [picked,mass,degree] using b

theorem capped (ps : Rows) (f : Row → Nat) (k : Nat) (h : ∀ p ∈ ps, f p ≤ k) :
    (ps.map f).sum ≤ k * ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have a := h p (by simp)
    have b := ih fun q hq => h q (by simp [hq])
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem anchor (cs : Rows) (n : cs.length = 17) (s : 70 ≤ (cs.map degree).sum)
    (bound : ∀ p ∈ pick 2 top, score cs p ≤ 7) :
    ∃ p ∈ pick 2 top, (score cs p = 6 ∨ score cs p = 7) ∧
      ∀ q ∈ pick 2 top, score cs q ≤ score cs p := by
  by_cases e : ∃ p ∈ pick 2 top, score cs p = 7
  · obtain ⟨p,hp,h⟩ := e
    exact ⟨p,hp,.inr h,fun q hq => h.symm ▸ bound q hq⟩
  have six : ∀ p ∈ pick 2 top, score cs p ≤ 6 := by
    intro p hp
    have := bound p hp
    have ne : score cs p ≠ 7 := fun he => e ⟨p,hp,he⟩
    omega
  by_cases u : ∃ p ∈ pick 2 top, score cs p = 6
  · obtain ⟨p,hp,h⟩ := u
    exact ⟨p,hp,.inl h,fun q hq => h.symm ▸ six q hq⟩
  have b := capped (pick 2 top) (score cs) 5 (by
    intro p hp
    have := six p hp
    have ne : score cs p ≠ 6 := fun he => u ⟨p,hp,he⟩
    omega)
  rw [show (pick 2 top).length = 21 by decide] at b
  have := collisions cs
  omega
end A006622

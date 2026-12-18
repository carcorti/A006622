import Std
set_option autoImplicit false
namespace A006622

/-- Selections preserve order and use positions without replacement. -/
def pick {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => ((pick k xs).map (x :: ·)) ++ pick (k+1) xs

theorem mem_pick {α : Type} {x y : List α} {n : Nat} :
    x ∈ pick n y ↔ x.Sublist y ∧ x.length = n := by
  induction y generalizing x n with
  | nil =>
    cases n <;> cases x <;> simp [pick]
  | cons a y ih =>
    cases n with
    | zero => cases x <;> simp [pick]
    | succ k =>
      rw [pick, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨z,h,rfl⟩|h)
        · obtain ⟨hs,hl⟩ := ih.mp h
          exact ⟨hs.cons_cons a, by simp [hl]⟩
        · exact ⟨(ih.mp h).1.cons a, (ih.mp h).2⟩
      · rintro ⟨hs,hl⟩
        cases hs with
        | cons _ h => exact Or.inr (ih.mpr ⟨h,hl⟩)
        | cons_cons _ h => exact Or.inl ⟨_,ih.mpr ⟨h,by simpa using hl⟩,rfl⟩

abbrev Row := List Nat
abbrev Rows := List Row
def common (t : Rows) : Nat :=
  match t with
  | [a,b,c] => (a.filter fun j => b.contains j && c.contains j).length
  | _ => 0

def cap (k : Nat) (r : Rows) := (pick 3 r).all fun t => decide (common t ≤ k)

theorem cap_iff {k : Nat} {r : Rows} :
    cap k r = true ↔ ∀ t : Rows, t.Sublist r → t.length = 3 → common t ≤ k := by
  simp [cap, List.all_eq_true, mem_pick]

theorem restrict {k : Nat} {x y : Rows} (h : cap k y = true) (s : x.Sublist y) :
    cap k x = true :=
  cap_iff.mpr fun t ht => cap_iff.mp h t (ht.trans s)

end A006622

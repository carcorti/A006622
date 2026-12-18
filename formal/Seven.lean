import Core622
set_option autoImplicit false
namespace A006622

-- Five rows each use five of the seven outside positions.
def blocks := pick 5 (List.range 7)
def invalid (t : Rows) := decide (3 ≤ common t)
set_option maxHeartbeats 8000000
theorem repeated :
    blocks.all (fun a => blocks.all fun b => invalid [a,a,b]) = true := by
  decide +kernel

theorem distinctFive :
    (pick 5 blocks).all (fun rs => !(cap 2 rs)) = true := by
  decide +kernel

theorem obstruction (rs : Rows) (h : rs.Sublist blocks) (len : rs.length = 5) :
    ∃ t : Rows, t.Sublist rs ∧ t.length = 3 ∧ common t ≥ 3 := by
  have b := List.all_eq_true.mp distinctFive rs (mem_pick.mpr ⟨h,len⟩)
  apply Classical.byContradiction
  intro hn
  have a : cap 2 rs = true := by
    apply cap_iff.mpr
    intro t ht hl
    have ne : ¬ common t ≥ 3 := fun e => hn ⟨t,ht,hl,e⟩
    omega
  simp [a] at b
end A006622

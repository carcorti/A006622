import Core622
set_option autoImplicit false
namespace A006622

-- Edges 01,02,03,04,12,13,14,23,24,34 in lexicographic order.
def edges := List.range 10
def stars : Rows := [[0,1,2,3],[0,4,5,6],[1,4,7,8],[2,5,7,9],[3,6,8,9]]
def comp (s : Row) := edges.filter fun e => !s.contains e
def cycles := (pick 5 edges).filter fun c =>
  stars.all fun s => (s.filter fun e => c.contains e).length == 2
def omitted : Row := [0,3,4,7,9]
def family : Rows := stars.map comp ++ cycles.filter fun c => c != omitted && c != comp omitted
def good (k : Nat) := (pick k family).filter (cap 1)

set_option maxHeartbeats 4000000
theorem shape : cycles.length = 12 ∧ omitted ∈ cycles ∧ comp omitted ∈ cycles ∧
    family.length = 15 ∧ family.Nodup ∧
    (∀ r ∈ family, r.Nodup ∧ ∀ j ∈ r, j < 10) := by decide +kernel
theorem five_count : (good 5).length = 13 := by decide +kernel
theorem positive : (good 5).all (fun r => !(cap 0 r)) = true := by decide +kernel
theorem six_empty : good 6 = [] := by decide +kernel
end A006622

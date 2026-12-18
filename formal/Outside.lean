import Five
set_option autoImplicit false
namespace A006622

abbrev Ext := Row → Nat → Bool
def fiber (f : Ext) (p : Row) := family.filter fun r => p.all (f r)
def shared (f : Ext) (t : Rows) (cols : Row) :=
  cols.filter fun j => t.all fun r => f r j
def Avoids (f : Ext) (cols : Row) :=
  ∀ t : Rows, t.Sublist family → t.length = 3 →
    common t + (shared f t cols).length ≤ 3

theorem covers {f : Ext} {p cols : Row} {t : Rows}
    (hp : p.Sublist cols) (ht : t.Sublist (fiber f p)) :
    p.Sublist (shared f t cols) := by
  let b := fun j => t.all fun r => f r j
  have E : p.filter b = p := List.filter_eq_self.mpr fun j hj =>
    List.all_eq_true.mpr fun r hr =>
      List.all_eq_true.mp (List.mem_filter.mp (ht.subset hr)).2 j hj
  have H := hp.filter b
  rw [E] at H
  exact H

theorem inside (f : Ext) (p : Row) : (fiber f p).Sublist family :=
  List.filter_sublist

theorem admissible {f : Ext} {cols p : Row} (h : Avoids f cols)
    (hp : p ∈ pick 2 cols) : cap 1 (fiber f p) = true := by
  obtain ⟨hs,hl⟩ := mem_pick.mp hp
  apply cap_iff.mpr
  intro t ht len
  have a := (covers hs ht).length_le
  have b := h t (ht.trans (inside f p)) len
  omega

theorem small {x : Rows} (s : x.Sublist family) (h : cap 1 x = true) :
    x.length ≤ 5 := by
  apply Classical.byContradiction
  intro hlen
  have a := List.take_sublist 6 x
  have b : x.take 6 ∈ good 6 := List.mem_filter.mpr
    ⟨mem_pick.mpr ⟨a.trans s, by simp; omega⟩, restrict h a⟩
  rw [six_empty] at b
  contradiction

theorem unique {f : Ext} {cols p q : Row} (h : Avoids f cols)
    (hp : p ∈ pick 2 cols) (hq : q ∈ pick 2 cols)
    (big : (fiber f p).length = 5) (eq : fiber f p = fiber f q) : p = q := by
  have goodp : fiber f p ∈ good 5 := List.mem_filter.mpr
    ⟨mem_pick.mpr ⟨inside f p,big⟩,admissible h hp⟩
  have pos := List.all_eq_true.mp positive _ goodp
  obtain ⟨sp,lp⟩ := mem_pick.mp hp
  obtain ⟨sq,lq⟩ := mem_pick.mp hq
  apply Classical.byContradiction
  intro ne
  have z : cap 0 (fiber f p) = true := by
    apply cap_iff.mpr
    intro t ht len
    have a := covers sp ht
    have b := covers sq (eq ▸ ht : t.Sublist (fiber f q))
    have c := h t (ht.trans (inside f p)) len
    have d := a.length_le
    by_cases zero : common t ≤ 0
    · exact zero
    · exact False.elim (ne ((a.eq_of_length (by omega)).trans
        (b.eq_of_length (by omega)).symm))
  simp [z] at pos

def bonus (f : Ext) (pairs : Rows) :=
  (pairs.map (fiber f)).filter fun x => x.length == 5

theorem distinct {f : Ext} {cols : Row} (h : Avoids f cols) (ps : Rows)
    (sub : ps ⊆ pick 2 cols) (nd : ps.Nodup) : (bonus f ps).Nodup := by
  induction ps with
  | nil => simp [bonus]
  | cons p ps ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    have i := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)) hd
    unfold bonus at *
    rw [List.map_cons,List.filter_cons]
    split
    · rename_i big
      apply List.nodup_cons.mpr
      refine ⟨?_,i⟩
      intro hx
      obtain ⟨q,hq,e⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
      have u := unique h (sub (by simp)) (sub (List.mem_cons_of_mem _ hq))
        (by simpa using big) e.symm
      exact hn (u ▸ hq)
    · exact i

theorem allowance {f : Ext} {cols : Row} (h : Avoids f cols)
    (nd : (pick 2 cols).Nodup) : (bonus f (pick 2 cols)).length ≤ 13 := by
  rw [← five_count]
  apply (distinct h _ (fun _ hx => hx) nd).length_le_of_subset
  intro x hx
  obtain ⟨hm,b⟩ := List.mem_filter.mp hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  exact List.mem_filter.mpr ⟨mem_pick.mpr ⟨inside f p,by simpa using b⟩,admissible h hp⟩

theorem upper (xs : List Rows) (h : ∀ x ∈ xs, x.length ≤ 5) :
    (xs.map List.length).sum ≤ 4 * xs.length +
      (xs.filter fun x => x.length == 5).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih fun y hy => h y (by simp [hy])
    rw [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons]
    split <;> simp_all only [beq_iff_eq,List.length_cons] <;> omega

theorem picked (f : Nat → Bool) (xs : Row) (k : Nat) :
    ((pick k xs).filter fun p => p.all f) = pick k (xs.filter f) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [pick]
  | cons a xs ih =>
    cases k with
    | zero => simp [pick]
    | succ k =>
      cases h : f a <;>
        simp [pick,List.filter_map,Function.comp_def,h,ih]

theorem addsum {α : Type} (l : List α) (a b : α → Nat) :
    (l.map fun x => a x + b x).sum = (l.map a).sum + (l.map b).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem ones {α : Type} (l : List α) (a : α → Bool) :
    (l.map fun x => if a x then 1 else 0).sum = (l.filter a).length := by
  induction l with
  | nil => simp
  | cons x _ ih => cases h : a x <;> simp [h,ih,Nat.add_comm]

theorem doubleCount (f : Ext) (rs ps : Rows) :
    (ps.map fun p => (rs.filter fun r => p.all (f r)).length).sum =
    (rs.map fun r => (ps.filter fun p => p.all (f r)).length).sum := by
  induction rs with
  | nil => induction ps <;> simp_all
  | cons r rs ih =>
    have e (p : Row) : ((r::rs).filter fun a => p.all (f a)).length =
        (if p.all (f r) then 1 else 0) + (rs.filter fun a => p.all (f a)).length := by
      cases h : p.all (f r) <;> simp [h,Nat.add_comm]
    simp only [e,List.map_cons,List.sum_cons]
    rw [addsum,ones,ih]

theorem incidence {f : Ext} {cols : Row} (h : Avoids f cols)
    (nd : (pick 2 cols).Nodup) :
    (family.map fun r => (pick 2 (cols.filter (f r))).length).sum ≤
      4 * (pick 2 cols).length + 13 := by
  have bound := upper ((pick 2 cols).map (fiber f)) (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact small (inside f p) (admissible h hp))
  have a := allowance h nd
  unfold bonus at a
  rw [List.length_map] at bound
  apply Nat.le_trans _ (Nat.add_le_add_left a (4 * (pick 2 cols).length))
  simpa only [List.map_map,Function.comp_def,fiber,doubleCount,picked] using bound

theorem single (x : Row) : (pick 1 x).length = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [pick,ih]

theorem tangent (x : Row) :
    x.length ≤ (pick 2 x).length + 1 ∧ 2*x.length ≤ (pick 2 x).length + 3 ∧
    3*x.length ≤ (pick 2 x).length + 6 ∧ 4*x.length ≤ (pick 2 x).length + 10 := by
  induction x with
  | nil => decide
  | cons a x ih =>
    simp only [pick,List.length_append,List.length_map,single,List.length_cons]
    rw [show 1+1 = 2 from rfl]
    omega

def mass (f : Ext) (cols : Row) (rs : Rows) :=
  (rs.map fun r => (cols.filter (f r)).length).sum

theorem balance (f : Ext) (cols : Row) (rs : Rows) :
    let total := (rs.map fun r => (pick 2 (cols.filter (f r))).length).sum
    3 * mass f cols rs ≤ total + 6 * rs.length ∧
    4 * mass f cols rs ≤ total + 10 * rs.length := by
  induction rs with
  | nil => simp [mass]
  | cons r rs ih =>
    have t := tangent (cols.filter (f r))
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem square (f : Ext) (h : Avoids f (List.range 6)) :
    mass f (List.range 6) family ≤ 54 := by
  have a := incidence h (by decide +kernel)
  have b := balance f (List.range 6) family
  rw [show (pick 2 (List.range 6)).length = 15 by decide] at a
  have c := shape.2.2.2.1
  omega

theorem rectangle (f : Ext) (h : Avoids f (List.range 7)) :
    mass f (List.range 7) family ≤ 61 := by
  have a := incidence h (by decide +kernel)
  have b := balance f (List.range 7) family
  rw [show (pick 2 (List.range 7)).length = 21 by decide] at a
  have c := shape.2.2.2.1
  omega
end A006622

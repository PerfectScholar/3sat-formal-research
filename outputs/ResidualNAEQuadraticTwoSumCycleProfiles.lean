import ResidualNAEQuadraticTwoSumChainProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle

open TernaryProfile (Spin)

set_option maxHeartbeats 1000000

def branch (ps : List Chain.Site) (s : Spin) : Menu :=
  (Chain.table (Chain.indexing ps.length) ps s).filterMap fun row =>
    if row.1.2 == s then row.2.map (row.1.1,·) else none

def menu (ps : List Chain.Site) : Menu := alphabet.flatMap (branch ps)

theorem menu_attained {ps : List Chain.Site} {u : Coord} {v : Int} (h : (u,v) ∈ menu ps) :
    ∃ s, Chain.Run s ps (u,s) v := by
  obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨⟨a,h⟩,w⟩,seen,eq⟩ := List.mem_filterMap.mp h
  by_cases same : h = s
  · subst h
    cases w with
    | none => simp at eq
    | some low =>
      simp only [beq_self_eq_true,ite_true,Option.map_some,Option.some.injEq] at eq
      have hu : a = u := congrArg Prod.fst eq
      have hv : low = v := congrArg Prod.snd eq
      subst a
      subst low
      exact ⟨s,Chain.table_attained (Chain.row_lookup seen)⟩
  · simp [same] at eq

theorem menu_dominates {ps : List Chain.Site} {u : Coord} {s : Spin} {v : Int}
    (h : Chain.Run s ps (u,s) v) :
    ∃ low, (u,low) ∈ menu ps ∧ low ≤ v := by
  obtain ⟨low,seen,price⟩ := Chain.table_dominates h le_rfl
  refine ⟨low,List.mem_flatMap.mpr ⟨s,Chain.alphabet_mem s,List.mem_filterMap.mpr
    ⟨((u,s),some low),Chain.lookup_some seen,by simp⟩⟩,price⟩

theorem menu_box {ps : List Chain.Site} {o : Offer} (h : o ∈ menu ps) : InBox ps.length o.1 := by
  obtain ⟨u,v⟩ := o
  obtain ⟨s,run⟩ := menu_attained h
  exact Chain.run_bound run

theorem menu_rows (ps : List Chain.Site) : (menu ps).length ≤ 9*(2*ps.length+1)^2 := by
  have one (s : Spin) : (branch ps s).length ≤ 3*(2*ps.length+1)^2 := by
    have cap := Chain.table_rows (Chain.indexing ps.length) ps s
    rw [Chain.indexing_size] at cap
    have pos : 0 < 3*(2*ps.length+1)^2 := by positivity
    exact (List.length_filterMap_le ..).trans (cap.trans (max_le (Nat.succ_le_of_lt pos) le_rfl))
  simp only [menu,alphabet,List.flatMap_cons,List.flatMap_nil,List.length_append,List.append_nil]
  have h₀ := one 0
  have h₁ := one 1
  have h₂ := one 2
  omega

abbrev BoundedMenu := Nat × Menu

def budget (ms : List BoundedMenu) : Nat := (ms.map Prod.fst).sum

def Valid (ms : List BoundedMenu) : Prop := ∀ m ∈ ms, ∀ o ∈ m.2, InBox m.1 o.1

private theorem valid_tail {m : BoundedMenu} {ms : List BoundedMenu} (h : Valid (m::ms)) :
    Valid ms := fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem select_bound {ms : List BoundedMenu} {u : Coord} {v : Int}
    (h : Select (ms.map Prod.snd) u v) (valid : Valid ms) : InBox (budget ms) u := by
  induction ms generalizing u v with
  | nil => cases h; simp [budget,InBox]
  | cons m ms ih =>
    cases h with
    | @cons _ _ o u v out rest =>
      exact box_add (valid m List.mem_cons_self o out) (ih rest (valid_tail valid))

private theorem sub_add_left (x y : Coord) : sub (add x y) x = y :=
  Prod.ext (by simp [add,sub]) (by simp [add,sub])

theorem table_dominates {n : Nat} {ms : List BoundedMenu} {u : Coord} {v : Int}
    (h : Select (ms.map Prod.snd) u v) (valid : Valid ms) (room : budget ms ≤ n) :
    ∃ low, TwoSum.lookup (TwoSum.table (grid n) (ms.map Prod.snd)) u = some low ∧ low ≤ v := by
  have inside : u ∈ grid n := by
    obtain ⟨a,b,c,d⟩ := select_bound h valid
    exact mem_grid.mpr ⟨by omega,by omega,by omega,by omega⟩
  induction ms generalizing u v with
  | nil => cases h; exact ⟨0,rfl,le_rfl⟩
  | cons m ms ih =>
    cases h with
    | @cons _ _ o u v seen rests =>
      have roomTail : budget ms ≤ n := by simp only [budget,List.map_cons,List.sum_cons] at room ⊢; omega
      obtain ⟨w,read,le⟩ := ih rests (valid_tail valid) roomTail (mem_grid.mpr (by
        obtain ⟨a,b,c,d⟩ := select_bound rests (valid_tail valid)
        exact ⟨by omega,by omega,by omega,by omega⟩))
      let row := TwoSum.prices (TwoSum.table (grid n) (ms.map Prod.snd)) m.2 (add o.1 u)
      have contains : o.2+w ∈ row := List.mem_filterMap.mpr ⟨o,seen,by simp [sub_add_left,read]⟩
      cases minEq : row.min? with
      | none => exact (List.not_mem_nil (List.min?_eq_none_iff.mp minEq ▸ contains)).elim
      | some low =>
        have displayed : (add o.1 u,some low) ∈ TwoSum.table (grid n) ((m::ms).map Prod.snd) := by
          rw [List.map_cons,TwoSum.table_cons]
          exact List.mem_map.mpr ⟨add o.1 u,inside,Prod.ext rfl minEq⟩
        have lower := (List.min?_eq_some_iff.mp minEq).2 _ contains
        exact ⟨low,TwoSum.table_row_lookup displayed,by omega⟩

#print axioms menu_attained
#print axioms menu_dominates
#print axioms menu_rows
#print axioms table_dominates

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle

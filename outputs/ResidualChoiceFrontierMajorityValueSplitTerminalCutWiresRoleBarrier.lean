import ResidualChoiceFrontierMajorityValueSplitTerminalCutWiresRoleExpansion

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires.RoleExpansion

open SignedSharing (Form Triple Distinct)
open Merge (Arc Walk connected connected_exact)
open Cslib.Logic.PL (Clause)

set_option maxHeartbeats 4000000 in
theorem shape_no_wire {r s : Triple} (left : Shape r) (right : Shape s) : wire r s = false := by
  apply Bool.eq_false_iff.mpr
  intro good
  obtain ⟨apart,z,one,two⟩ := (wire_exact ..).mp good
  have h := (tailOf_exact ..).mp one
  have k := (tailOf_exact ..).mp two
  cases left <;> cases right <;> simp only [lifted,tether,tag] at apart h k <;> omega

theorem transform_no_wires (q : Query) : wires (transform q).1 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e listed
  obtain ⟨r,hr,s,hs,good,_⟩ := wires_exact.mp listed
  have no := shape_no_wire (transform_shape hr) (transform_shape hs)
  rw [no] at good
  contradiction

theorem transform_ends_distinct {q : Query} {r : Triple} (used : r ∈ (transform q).1) :
    r.2.1 ≠ r.2.2 := by
  intro h
  have nd := transform_distinct q r used
  simp [h] at nd

theorem transform_all_subpairs_separate {q : Query} {r s : Triple} {x y : Nat}
    (hr : r ∈ (transform q).1) (hs : s ∈ (transform q).1) (apart : x ≠ y) :
    Pinned ([r,s],x,y) :=
  two_rows_no_wire_separate apart (transform_ends_distinct hr) (transform_ends_distinct hs)
    (shape_no_wire (transform_shape hr) (transform_shape hs))

theorem shape_only_one_master {r : Triple} {x y : Nat} (valid : Shape r) (different : x ≠ y)
    (hx : tag 0 x ∈ Pivot.rowNames r) (hy : tag 0 y ∈ Pivot.rowNames r) : False := by
  cases valid <;>
    simp only [lifted,tether,tag,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at hx hy <;>
    omega

theorem transform_select_none (q : Query) : select (transform q) = none := by
  let f := (transform q).1
  have clean : Ports.Closure.cleaned f = f := by
    apply List.filter_eq_self.mpr
    intro r used
    have nd := transform_distinct q r used
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at nd
    obtain ⟨first,second⟩ := not_or.mp nd.1
    simp [Ports.Closure.tautology,first,second]
  have unary : f.find? Ports.Closure.equalityRow = none := by
    apply List.find?_eq_none.mpr
    intro r used
    simp [Ports.Closure.equalityRow,transform_ends_distinct used]
  have pairs : first f = none := first_none.mpr (transform_no_wires q)
  simp [select,Ports.Closure.cleanStep,clean,unary,pairs,← show f = (transform q).1 from rfl]

theorem transform_core_fixed (q : Query) : core (transform q) = transform q := by
  have fixed : step (transform q) = transform q := by simp [step,transform_select_none]
  exact Function.iterate_fixed fixed _

theorem transform_anchor_empty {q : Query} (different : q.2.1 ≠ q.2.2) :
    Anchors.saturated (transform q) = [] := by
  apply Anchors.saturated_empty
  apply Anchors.advance_empty (fun _ h => transform_ends_distinct h)
  intro r hr both
  exact shape_only_one_master (transform_shape hr) different both.1 both.2

private theorem master_ne_reserved (x : Nat) {k : Nat} (low : 0 < k) (high : k < 16) : tag 0 x ≠ k := by
  unfold tag
  omega

private theorem dummy_used (q : Query) : tether 12 ∈ (transform q).1 := List.mem_cons_self

private theorem residual_unmarked (p : Query) (r : Triple)
    (a : r.1 ≠ r.2.1) (b : r.1 ≠ r.2.2)
    (u : Anchors.colour (p,[]) r.1 = none) (v : Anchors.colour (p,[]) r.2.1 = none)
    (w : Anchors.colour (p,[]) r.2.2 = none) :
    Anchors.rowResidual (p,[]) r = Anchors.rowCNF r := by
  have no : Anchors.implied (p,[]) r = false := by
    change (connected [] r.1 r.2.1 || connected [] r.1 r.2.2) = false
    simp [Bool.eq_false_iff,Anchors.empty_connected,a,b]
  rw [Anchors.rowResidual,ite_eq_right (by simp [no])]
  simp [Anchors.rowCNF,Anchors.clauseResidual,u,v,w]

theorem lifted_retains_clauses (q : Query) (r : Triple) :
    Anchors.rowResidual (transform q,[]) (lifted r) = Anchors.rowCNF (lifted r) := by
  have fresh (j x : Nat) (lo : 0 < j) (hi : j < 16) :
      Anchors.colour (transform q,[]) (tag j x) = none := by
    have off (orig : Nat) : tag 0 orig ≠ tag j x := by unfold tag; omega
    change (if connected [] (tag 0 q.2.1) (tag j x) then some true else
      if connected [] (tag 0 q.2.2) (tag j x) then some false else none) = none
    simp [Anchors.empty_connected,off]
  apply residual_unmarked
  · change tag 1 r.1 ≠ tag 2 r.2.1
    unfold tag
    omega
  · change tag 1 r.1 ≠ tag 3 r.2.2
    unfold tag
    omega
  · exact fresh 1 _ (by decide) (by decide)
  · exact fresh 2 _ (by decide) (by decide)
  · exact fresh 3 _ (by decide) (by decide)

theorem transform_wide_empty (q : Query) : Anchors.narrow (Anchors.compile (transform q,[])) = false := by
  let p := transform q
  let t := tether 12
  have unseen (k : Nat) (low : 0 < k) (high : k < 16) : Anchors.colour (p,[]) k = none := by
    change (if connected [] (tag 0 q.2.1) k then some true else
      if connected [] (tag 0 q.2.2) k then some false else none) = none
    simp [Anchors.empty_connected,master_ne_reserved _ low high]
  have untouched : Anchors.rowResidual (p,[]) t = Anchors.rowCNF t :=
    residual_unmarked p t (by decide) (by decide) (unseen 10 (by decide) (by decide))
      (unseen 11 (by decide) (by decide)) (unseen 12 (by decide) (by decide))
  let wide : Clause Nat := [(10,false),(11,true),(12,true)]
  have rowHas : wide ∈ Anchors.rowResidual (p,[]) t := by
    rw [untouched]
    exact List.mem_cons_self
  have listed : wide ∈ Anchors.compile (p,[]) :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,dummy_used q,rowHas⟩)
  apply Bool.eq_false_iff.mpr
  intro ready
  have tooShort := Anchors.narrow_exact.mp ready wide listed
  change 3 ≤ 2 at tooShort
  omega

theorem transform_declines {q : Query} (different : q.2.1 ≠ q.2.2) : decide (transform q) = none := by
  have splitPins : (transform q).2.1 ≠ (transform q).2.2 := by
    change tag 0 q.2.1 ≠ tag 0 q.2.2
    unfold tag
    omega
  simp only [decide,transform_core_fixed,Anchors.decide,transform_anchor_empty different,
    Anchors.empty_connected,ite_eq_right splitPins,transform_wide_empty,Bool.false_eq_true,ite_false]

theorem transform_row_count (q : Query) : (transform q).1.length = 40*q.1.length+1 := by
  have rows (f : Form) : (expanded f).length = 10*f.length := by
    induction f with
    | nil => rfl
    | cons r rs ih =>
      change (block r ++ expanded rs).length = 10 * (rs.length+1)
      rw [List.length_append,ih]
      simp [block,gadget,threeRows]
      omega
  have labels (f : Form) : (Pivot.names f).length = 3*f.length := by
    induction f with
    | nil => rfl
    | cons r rs ih =>
      change (Pivot.rowNames r ++ Pivot.names rs).length = 3*(rs.length+1)
      rw [List.length_append,ih]
      simp [Pivot.rowNames]
      omega
  simp [transform,labels,rows]
  omega

private theorem tether_used {q : Query} {z : Nat} (active : z ∈ Pivot.names (expanded q.1)) :
    tether z ∈ (transform q).1 :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem active))

private theorem transform_names {q : Query} {x : Nat} (used : x ∈ Pivot.names (transform q).1) :
    x = 10 ∨ x = 11 ∨ x = 12 ∨ x ∈ Pivot.names (expanded q.1) := by
  obtain ⟨r,hr,seen⟩ := List.mem_flatMap.mp used
  rcases List.mem_cons.mp hr with rfl | hr
  · simp only [tether,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at seen
    tauto
  rcases List.mem_append.mp hr with source | tie
  · exact Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨r,source,seen⟩)))
  · obtain ⟨z,active,rfl⟩ := List.mem_map.mp tie
    simp only [tether,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with e | e | rfl
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inr active))

theorem transform_connected (q : Query) {x : Nat}
    (inside : x ∈ Ports.interiorNames (transform q).1 (transform q).2) :
    Walk (Ports.interiorGraph (transform q).1 (transform q).2) 10 x := by
  obtain ⟨source,noLeft,noRight⟩ := Ports.mem_interiorNames.mp inside
  by_cases same : (10 : Nat) = x
  · rw [← same]
    exact .refl
  have witness : ∃ z,tether z ∈ (transform q).1 ∧ x ∈ Pivot.rowNames (tether z) := by
    rcases transform_names source with h | rfl | rfl | inSource
    · exact (same h.symm).elim
    · exact ⟨12,dummy_used q,by simp [Pivot.rowNames,tether]⟩
    · exact ⟨12,dummy_used q,by simp [Pivot.rowNames,tether]⟩
    · exact ⟨x,tether_used inSource,by simp [Pivot.rowNames,tether]⟩
  obtain ⟨z,inForm,seen⟩ := witness
  have adjacency := Ports.primal_link inForm (x := 10) (y := x) (by simp [Pivot.rowNames,tether]) seen same
  have left : (10 : Nat) ≠ (transform q).2.1 :=
    (master_ne_reserved q.2.1 (by decide) (by decide)).symm
  have right : (10 : Nat) ≠ (transform q).2.2 :=
    (master_ne_reserved q.2.2 (by decide) (by decide)).symm
  exact Relation.ReflTransGen.single (adjacency.imp
    (fun h => Branch.mem_withoutVertex.mpr ⟨Branch.mem_withoutVertex.mpr ⟨h,left,noLeft⟩,right,noRight⟩)
    (fun h => Branch.mem_withoutVertex.mpr ⟨Branch.mem_withoutVertex.mpr ⟨h,noLeft,left⟩,noRight,right⟩))

theorem transform_one_part (q : Query) :
    Ports.parts (transform q).1 (transform q).2 =
      [Ports.interiorNames (transform q).1 (transform q).2] := by
  let p := transform q
  let names := Ports.interiorNames p.1 p.2
  let g := Ports.interiorGraph p.1 p.2
  have hub : 10 ∈ names := Ports.mem_interiorNames.mpr
    ⟨List.mem_flatMap.mpr ⟨tether 12,dummy_used q,by simp [tether,Pivot.rowNames]⟩,
      (master_ne_reserved _ (by decide) (by decide)).symm,
      (master_ne_reserved _ (by decide) (by decide)).symm⟩
  have floodAll (x : Nat) (hx : x ∈ names) : Ports.flood g names x = names := by
    apply List.filter_eq_self.mpr
    intro y hy
    exact (connected_exact ..).mpr
      ((walk_reverse (transform_connected q hx)).trans (transform_connected q hy))
  have unique (part : Ports.Names) (h : part ∈ Ports.parts p.1 p.2) : part = names := by
    obtain ⟨x,active,eq⟩ := Ports.parts_exact.mp h
    exact eq.symm.trans (floodAll x active)
  have occurs : names ∈ Ports.parts p.1 p.2 := Ports.parts_exact.mpr ⟨10,hub,floodAll 10 hub⟩
  have nd : (Ports.parts p.1 p.2).Nodup := List.nodup_dedup _
  change Ports.parts p.1 p.2 = [names]
  cases e : Ports.parts p.1 p.2 with
  | nil => rw [e] at occurs; exact (List.not_mem_nil occurs).elim
  | cons part rest =>
    have same := unique part (by rw [e]; exact List.mem_cons_self)
    subst part
    cases rest with
    | nil => rfl
    | cons another tail =>
      have same := unique another (by rw [e]; simp)
      subst another
      rw [e] at nd
      exact ((List.nodup_cons.mp nd).1 List.mem_cons_self).elim

theorem transform_full_body (q : Query) :
    Ports.body (transform q).1 (Ports.interiorNames (transform q).1 (transform q).2) = (transform q).1 := by
  apply List.filter_eq_self.mpr
  intro r used
  have interior : ∃ z ∈ Pivot.rowNames r,z ≠ (transform q).2.1 ∧ z ≠ (transform q).2.2 := by
    by_contra! no
    have a := no r.1 (by simp [Pivot.rowNames])
    have b := no r.2.1 (by simp [Pivot.rowNames])
    have c := no r.2.2 (by simp [Pivot.rowNames])
    have nd := transform_distinct q r used
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at nd
    omega
  obtain ⟨z,seen,off₁,off₂⟩ := interior
  exact (Ports.touches_exact ..).mpr ⟨z,seen,Ports.mem_interiorNames.mpr
    ⟨List.mem_flatMap.mpr ⟨r,used,seen⟩,off₁,off₂⟩⟩


end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires.RoleExpansion

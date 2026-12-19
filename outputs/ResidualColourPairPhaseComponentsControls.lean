import ResidualColourPairPhaseComponentDecision

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Controls

open Cslib.Logic.PL
open Erase (inspect erase)
open Realize (node)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

set_option maxHeartbeats 300000
set_option maxRecDepth 16000

def shift (i : Nat) (e : Edge) : Edge := (5*i+e.1,5*i+e.2)

def odd (i : Nat) : List Edge := [(0,1),(0,2),(1,2),(3,4)].map (shift i)

def supports (broken : Bool) (i : Nat) : List Edge :=
  ([(0,1),(0,2),(3,4),(1,3),(2,3)] ++ (if broken && i == 1 then [(1,4),(2,4)] else [])).map (shift i)

private def core (copies : Nat) : Graph :=
  (List.range (5*copies),(List.range copies).flatMap odd)

private def wires (copies : Nat) (broken : Bool) : List Edge :=
  (List.range copies).flatMap (supports broken)

def separated (copies : Nat) (broken : Bool) : Graph :=
  Realize.make (core copies) (wires copies broken)

def view (broken : Bool) : Erase.Pattern := inspect (separated 2 broken,0)

private theorem ordered (broken : Bool) : Realize.OrderedSupport (core 2) (wires 2 broken) := by
  have all : (wires 2 broken).all
      (fun e => decide (e.1 ∈ (core 2).1 ∧ e.2 ∈ (core 2).1 ∧ e.1 < e.2)) = true := by
    cases broken <;> decide +kernel
  exact fun e h => of_decide_eq_true (List.all_eq_true.mp all e h)

private theorem core_scoped : PairQuotient.ScopedEdges (core 2) := by
  have all : (core 2).2.all
      (fun e => decide (e.1 ∈ (core 2).1 ∧ e.2 ∈ (core 2).1)) = true := by decide +kernel
  exact fun e h => of_decide_eq_true (List.all_eq_true.mp all e h)

private theorem oddEdge (broken : Bool) (e : Edge) :
    e ∈ (erase (view broken)).2 ↔ e ∈ (core 2).2.map Realize.wire :=
  Realize.view_edges core_scoped

private theorem evenEdge (broken : Bool) (e : Edge) :
    e ∈ table (view broken) ↔ e ∈ (wires 2 broken).map Realize.wire :=
  Realize.view_table (ordered broken)

private def shownFrame (broken : Bool) : CNF Nat :=
  let es := (core 2).2.map Realize.wire
  let activeWires := ((wires 2 broken).map Realize.wire).filter
    (fun e => es.contains e || es.contains (e.2,e.1))
  es.map (row false) ++ activeWires.map (row true)

private theorem local_mem (broken : Bool) (vs : List Nat) (r : Clause Nat) :
    r ∈ localFrame (view broken,vs) ↔ r ∈ (shownFrame broken).filter (usesOnly vs) := by
  simp only [localFrame,frame,shownFrame,active,List.mem_filter,List.mem_append,List.mem_map,oddEdge,
    evenEdge,adjacent_iff,Bool.or_eq_true,List.contains_iff_mem]

private theorem local_eval (broken : Bool) (vs : List Nat) (z : Nat → Bool) :
    (localFrame (view broken,vs)).eval z = true ↔
      CNF.eval z ((shownFrame broken).filter (usesOnly vs)) = true := by
  simp only [CNF.eval_eq_true_iff,local_mem]

private def xpos (i : Fin 2) (role : Nat) : Nat := node (5*i.val+role)

private def layout (i : Fin 2) : List Nat :=
  [xpos i 0,xpos i 1,xpos i 2,xpos i 3,xpos i 4]

private theorem exterior (broken : Bool) : (erase (view broken)).1 = layout 0 ++ layout 1 := by
  let inside := (core 2).1.map node
  have filter : ((separated 2 broken).1.filter (Erase.kept (view broken))) =
      ((separated 2 broken).1.filter fun v => inside.contains v) := by
    apply List.filter_congr
    intro v hv
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem]
    have get := Realize.view_exterior (g := core 2) (support := wires 2 broken) (v := v)
    exact ⟨fun h => get.mp (Erase.erase_mem.mpr ⟨hv,h⟩),fun h => (Erase.erase_mem.mp (get.mpr h)).2⟩
  change ((separated 2 broken).1.filter (Erase.kept (view broken))) = _
  rw [filter]
  cases broken <;> decide +kernel

private def sample (a b : Bool) (v : Nat) : Bool :=
  v == node 0 || v == node 5 || v == node (if a then 3 else 4) || v == node (if b then 8 else 9)

theorem no_pivot_of_variation (q : Region) (z : Nat → Bool)
    (base : (localFrame q).eval z = true)
    (variation : ∀ x, ∃ other : Nat → Bool, (localFrame q).eval other = true ∧
      z x = other x ∧ ∃ v ∈ q.2,z v ≠ other v) : decideRegion q = none := by
  let o := build (localFrame q)
  have notDead : o.1 ≠ true := fun bad =>
    (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.conflict_exact
      (local_frame_width q)).mp bad ⟨_,base⟩
  have reject (x : Nat) : splits q o x ≠ true := by
    intro h
    obtain ⟨other,model,equal,v,used,different⟩ := variation x
    have same := congrArg (fun b => candidate o x b v) equal
    exact different ((candidate_agrees h base used).symm.trans (same.trans (candidate_agrees h model used)))
  have noRoot : pick q o = none := List.find?_eq_none.mpr (fun x _ => reject x)
  change (if o.1 then some false else (pick q o).map (twoTests q o)) = none
  rw [ite_eq_right notDead,noRoot]
  rfl

theorem whole_view_has_no_pivot : decideRegion (view false,(erase (view false)).1) = none := by
  have sampleValid (a b : Bool) :
      (localFrame (view false,(erase (view false)).1)).eval (sample a b) = true := by
    rw [exterior,local_eval]
    cases a <;> cases b <;> decide +kernel
  refine no_pivot_of_variation (view false,(erase (view false)).1) _ (sampleValid false false) ?_
  intro x
  by_cases name : x = node 3 ∨ x = node 4
  · refine ⟨sample false true,sampleValid false true,?_,node 8,?_,by decide +kernel⟩
    · rcases name with eq | eq <;> subst x <;> decide +kernel
    · change node 8 ∈ (erase (view false)).1
      rw [exterior]
      decide
  · refine ⟨sample true false,sampleValid true false,?_,node 3,?_,by decide +kernel⟩
    · have not3 : x ≠ node 3 := fun h => name (.inl h)
      have not4 : x ≠ node 4 := fun h => name (.inr h)
      simp [sample,beq_eq_false_iff_ne.mpr not3,beq_eq_false_iff_ne.mpr not4]
    · change node 3 ∈ (erase (view false)).1
      rw [exterior]
      decide

private def side (v : Nat) : Bool := decide (v < node 5)

private theorem side_on (i : Fin 2) {v : Nat} (h : v ∈ layout i) : side v = (i == 0) := by
  have all : (layout i).all (fun v => side v == (i == 0)) = true := by
    fin_cases i <;> decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp all v h)

private theorem side_edge (broken : Bool) {a b : Nat} (edge : Merge.Arc (joint (view broken)).2 a b) :
    side a = side b := by
  have same (e : Edge) (used : e ∈ (joint (view broken)).2) : side e.1 = side e.2 := by
    have all : (((core 2).2.map Realize.wire) ++ (wires 2 broken).map Realize.wire).all
        (fun e => side e.1 == side e.2) = true := by cases broken <;> decide +kernel
    obtain h | h := List.mem_append.mp used
    · exact beq_iff_eq.mp (List.all_eq_true.mp all e (List.mem_append_left _ ((oddEdge broken e).mp h)))
    · exact beq_iff_eq.mp (List.all_eq_true.mp all e (List.mem_append_right _ ((evenEdge broken e).mp h)))
  exact edge.elim (same (a,b)) (fun h => (same (b,a) h).symm)

private theorem from_root (broken : Bool) (i : Fin 2) {v : Nat} (h : v ∈ layout i) :
    Merge.Walk (joint (view broken)).2 (xpos i 0) v := by
  have direct {a b : Nat} (edge : (a,b) ∈ (core 2).2.map Realize.wire) :
      Merge.Arc (joint (view broken)).2 a b :=
    .inl (List.mem_append_left _ ((oddEdge broken _).mpr edge))
  have even {a b : Nat} (edge : (a,b) ∈ (wires 2 broken).map Realize.wire) :
      Merge.Arc (joint (view broken)).2 a b :=
    .inl (List.mem_append_right _ ((evenEdge broken _).mpr edge))
  have p1 : Merge.Walk (joint (view broken)).2 (xpos i 0) (xpos i 1) :=
    .single (direct (by fin_cases i <;> decide +kernel))
  have p2 : Merge.Walk (joint (view broken)).2 (xpos i 0) (xpos i 2) :=
    .single (direct (by fin_cases i <;> decide +kernel))
  have p3 := p1.tail (even (b := xpos i 3) (by cases broken <;> fin_cases i <;> decide +kernel))
  have p4 := p3.tail (direct (b := xpos i 4) (by fin_cases i <;> decide +kernel))
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact .refl
  · exact p1
  · exact p2
  · exact p3
  · exact p4

private theorem component_at (broken : Bool) (i : Fin 2) {x : Nat} (used : x ∈ layout i) :
    atVertex (view broken) x = layout i := by
  change ((erase (view broken)).1.filter (Merge.connected (joint (view broken)).2 x)) = _
  have reduced : (layout 0 ++ layout 1).filter (fun v => side v == (i == 0)) = layout i := by
    fin_cases i <;> decide +kernel
  rw [exterior,← reduced]
  apply List.filter_congr
  intro v live
  rw [Bool.eq_iff_iff,Merge.connected_exact,beq_iff_eq]
  constructor
  · intro path
    exact (Merge.walk_eq side (fun _ _ e => side_edge broken e) path).symm.trans (side_on i used)
  · intro same
    have path (j : Fin 2) (hj : v ∈ layout j) : Merge.Walk (joint (view broken)).2 x v := by
      have ij : i = j := by
        have test := same.symm.trans (side_on j hj)
        fin_cases i <;> fin_cases j <;> simp at test ⊢
      subst j
      exact (TerminalCut.walk_reverse (from_root broken i used)).trans (from_root broken i hj)
    exact (List.mem_append.mp live).elim (path 0) (path 1)

theorem component_layout (broken : Bool) : regions (view broken) = [layout 0,layout 1] := by
  unfold regions
  rw [exterior,List.map_append,
    List.map_congr_left (l := layout 0) (g := fun _ => layout 0) (fun _ h => component_at broken 0 h),
    List.map_congr_left (l := layout 1) (g := fun _ => layout 1) (fun _ h => component_at broken 1 h)]
  decide +kernel

theorem separate_components :
    (regions (view false)).map List.length = [5,5] ∧
      (regions (view true)).map List.length = [5,5] := by rw [component_layout,component_layout]; decide

private def constraints (i : Fin 2) : CNF Nat :=
  [row false (xpos i 0,xpos i 1), row false (xpos i 0,xpos i 2), row false (xpos i 1,xpos i 2),
    row false (xpos i 3,xpos i 4), row true (xpos i 0,xpos i 1), row true (xpos i 0,xpos i 2),
    row true (xpos i 3,xpos i 4)]

private theorem included (broken : Bool) (i : Fin 2) {r : Clause Nat} (used : r ∈ constraints i) :
    r ∈ localFrame (view broken,layout i) := by
  apply (local_mem broken (layout i) r).mpr
  have all : (constraints i).all (fun c => ((shownFrame broken).filter (usesOnly (layout i))).contains c) = true := by
    cases broken <;> fin_cases i <;> decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp all r used)

private theorem modes {broken : Bool} {i : Fin 2} {z : Nat → Bool}
    (valid : (localFrame (view broken,layout i)).eval z = true) :
    z (xpos i 0) = true ∧ z (xpos i 1) = false ∧ z (xpos i 2) = false ∧
      z (xpos i 4) = !z (xpos i 3) := by
  have every := (CNF.eval_eq_true_iff ..).mp valid
  have fits {r : Clause Nat} (used : r ∈ constraints i) : r.eval z = true :=
    every r (included broken i used)
  have d1 := (row_exact true (xpos i 0,xpos i 1) z).mp (fits (by simp [constraints]))
  have d2 := (row_exact true (xpos i 0,xpos i 2) z).mp (fits (by simp [constraints]))
  have c12 := (row_exact false (xpos i 1,xpos i 2) z).mp (fits (by simp [constraints]))
  have hd : z (xpos i 0) = true := by
    cases v : z (xpos i 0)
    · have a := d1.resolve_left (by simp [v])
      have b := d2.resolve_left (by simp [v])
      simp [a,b] at c12
    · rfl
  have hc : z (xpos i 1) = false :=
    ((row_exact false (xpos i 0,xpos i 1) z).mp (fits (by simp [constraints]))).resolve_left (by simp [hd])
  have he : z (xpos i 2) = false :=
    ((row_exact false (xpos i 0,xpos i 2) z).mp (fits (by simp [constraints]))).resolve_left (by simp [hd])
  have xyOn := (row_exact true (xpos i 3,xpos i 4) z).mp (fits (by simp [constraints]))
  have xyOff := (row_exact false (xpos i 3,xpos i 4) z).mp (fits (by simp [constraints]))
  refine ⟨hd,hc,he,?_⟩
  cases mark : z (xpos i 3)
  · simpa [mark] using xyOn
  · simpa [mark] using xyOff

private def member (i : Fin 2) (bit : Bool) (v : Nat) : Bool :=
  v == xpos i 0 || v == xpos i (if bit then 3 else 4)

private theorem member_values (i : Fin 2) (bit : Bool) :
    member i bit (xpos i 0) = true ∧ member i bit (xpos i 1) = false ∧ member i bit (xpos i 2) = false ∧
      member i bit (xpos i 3) = bit ∧ member i bit (xpos i 4) = !bit := by
  fin_cases i <;> cases bit <;> decide +kernel

private theorem agrees_with_mode {broken : Bool} {i : Fin 2} {z : Nat → Bool}
    (fit : (localFrame (view broken,layout i)).eval z = true) :
    ∀ v ∈ layout i,z v = member i (z (xpos i 3)) v := by
  obtain ⟨a,b,c,d⟩ := modes fit
  obtain ⟨t1,t2,t3,t4,t5⟩ := member_values i (z (xpos i 3))
  intro v used
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl
  · exact a.trans t1.symm
  · exact b.trans t2.symm
  · exact c.trans t3.symm
  · exact t4.symm
  · exact d.trans t5.symm

theorem regions_have_two_choices (broken : Bool) :
    ∀ r ∈ regions (view broken),AtMostTwo (view broken,r) := by
  intro r used
  rw [component_layout] at used
  have both (i : Fin 2) : AtMostTwo (view broken,layout i) := by
    refine ⟨member i false,member i true,fun z fit => ?_⟩
    have matchAll := agrees_with_mode fit
    cases h : z (xpos i 3)
    · exact .inl (by simpa only [h] using matchAll)
    · exact .inr (by simpa only [h] using matchAll)
  rcases List.mem_pair.mp used with rfl | rfl
  · exact both 0
  · exact both 1

private def shades (i : Fin 2) (v : Nat) : Bool := v == xpos i 2

theorem both_binary_modes (broken : Bool) (i : Fin 2) (bit : Bool) :
    (localFrame (view broken,layout i)).eval (member i bit) = true := by
  rw [local_eval]
  cases broken <;> fin_cases i <;> cases bit <;> decide +kernel

theorem positive_component (i : Fin 2) : LocalFeasible (view false,layout i) := by
  refine ⟨member i true,shades i,both_binary_modes false i true,?_⟩
  apply (Feedback.system_exact ..).mpr
  let off := localOff (layout i) (member i true)
  have inequalities : ((core 2).2.map Realize.wire).all
      (fun e => decide (e.1 ∈ off → e.2 ∈ off → shades i e.1 ≠ shades i e.2)) = true := by
    fin_cases i <;> decide +kernel
  have equalities : ((wires 2 false).map Realize.wire).all
      (fun e => decide (e.1 ∈ off → e.2 ∈ off → shades i e.1 = shades i e.2)) = true := by
    fin_cases i <;> decide +kernel
  exact ⟨fun e h => of_decide_eq_true (List.all_eq_true.mp inequalities e ((oddEdge false e).mp h)),
    fun e h => of_decide_eq_true (List.all_eq_true.mp equalities e ((evenEdge false e).mp h))⟩

theorem broken_component_infeasible : ¬ LocalFeasible (view true,layout 1) := by
  rintro ⟨z,d,fit,signs⟩
  have g := modes fit
  have base : xpos 1 1 ∈ localOff (layout 1) z ∧ xpos 1 2 ∈ localOff (layout 1) z := by
    constructor
    · exact List.mem_filter.mpr ⟨by decide,by simp [g.2.1]⟩
    · exact List.mem_filter.mpr ⟨by decide,by simp [g.2.2.1]⟩
  obtain ⟨odd,even⟩ := (Feedback.system_exact ..).mp signs
  have different := odd (xpos 1 1,xpos 1 2) ((oddEdge true _).mpr (by decide +kernel)) base.1 base.2
  cases phase : z (xpos 1 3)
  · have off : xpos 1 3 ∈ localOff (layout 1) z := List.mem_filter.mpr ⟨by decide,by simp [phase]⟩
    have c := even (xpos 1 1,xpos 1 3) ((evenEdge true _).mpr (by decide +kernel)) base.1 off
    have e := even (xpos 1 2,xpos 1 3) ((evenEdge true _).mpr (by decide +kernel)) base.2 off
    exact different (c.trans e.symm)
  · have off : xpos 1 4 ∈ localOff (layout 1) z := List.mem_filter.mpr
      ⟨by decide,by simp [g.2.2.2,phase]⟩
    have c := even (xpos 1 1,xpos 1 4) ((evenEdge true _).mpr (by decide +kernel)) base.1 off
    have e := even (xpos 1 2,xpos 1 4) ((evenEdge true _).mpr (by decide +kernel)) base.2 off
    exact different (c.trans e.symm)

theorem union_decided :
    attempt (separated 2 false,0) = some true ∧
      attempt (separated 2 true,0) = some false := by
  have s0 : shape (view false) = true := Realize.view_shape (ordered false)
  have s1 : shape (view true) = true := Realize.view_shape (ordered true)
  change (if shape (view false) then decideParts (view false) else none) = some true ∧
    (if shape (view true) then decideParts (view true) else none) = some false
  simp only [s0,s1,ite_true]
  constructor
  · obtain ⟨b,result⟩ := decide_parts_total (regions_have_two_choices false)
    have all (r : List Nat) (used : r ∈ regions (view false)) : LocalFeasible (view false,r) := by
      rw [component_layout] at used
      rcases List.mem_pair.mp used with rfl | rfl
      · exact positive_component 0
      · exact positive_component 1
    have fixed := (decide_parts_exact result).mpr all
    simpa only [fixed] using result
  · obtain ⟨b,result⟩ := decide_parts_total (regions_have_two_choices true)
    cases b with
    | false => exact result
    | true =>
      have inside : layout 1 ∈ regions (view true) := by rw [component_layout]; exact List.mem_pair.mpr (.inr rfl)
      exact (broken_component_infeasible ((decide_parts_exact result).mp rfl _ inside)).elim

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Controls

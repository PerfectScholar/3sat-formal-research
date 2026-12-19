import ResidualChoiceFrontierMajorityValueSplitSignedOrientationEvidence

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation

open Cslib.Logic.PL Cslib.Complexity

def even (x : Nat) : Nat := 2 * x

def move (t : Triple) : Triple := (even t.1,even t.2.1,even t.2.2)

def fan : Form := [(0,1,3),(0,5,7)]

def pool (f : CNF Nat) : List Nat := [1,3,5,7] ++ (visible (plant f)).map even

def guarded (f : CNF Nat) : Form := ((pool f).filter fun v => v != 0 && v != 2).map fun v => (v,0,2)

def instanceOf (f : CNF Nat) : Form := (fan ++ guarded f) ++ (plant f).map move

def reduce (f : CNF Nat) : Form := if EUThreeSAT.syntaxCheck f then instanceOf f else []

private theorem source_move (f : Form) (b : Nat → Bool) :
    Source (f.map move) b ↔ Source f (fun v => b (even v)) := by
  constructor
  · intro all r live
    exact all _ (List.mem_map_of_mem live)
  · intro all r live
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp live
    exact all t ht

private theorem instance_includes_core {f : CNF Nat} {b : Nat → Bool} (model : Source (instanceOf f) b) :
    Source (plant f) (fun v => b (even v)) :=
  (source_move (plant f) b).mp (fun _ live => model _ (List.mem_append_right _ live))

private theorem fixed_anchors_of_unsat {f : CNF Nat} (width : f.IsExactThreeDistinct)
    (unsat : ¬ f.NAESatisfiable) {b : Nat → Bool} (model : Source (instanceOf f) b) : b 0 = b 2 := by
  have core := instance_includes_core model
  cases a : b 0 <;> cases c : b 2 <;> try rfl
  · exact (unsat ((separated_source_iff width).mp ⟨_,core,a,c⟩)).elim
  · exact (unsat ((separated_source_iff width).mp ⟨_,complement_source core,by rw [show even 0 = 0 by rfl,a]; rfl,
      by rw [show even 1 = 2 by rfl,c]; rfl⟩)).elim

private def inPool (f : CNF Nat) (v : Nat) : Prop := v = 0 ∨ v = 2 ∨ v ∈ pool f

private theorem row_inPool {f : CNF Nat} {t : Triple} (used : t ∈ instanceOf f) :
    inPool f t.1 ∧ inPool f t.2.1 ∧ inPool f t.2.2 := by
  have lo : inPool f 0 := .inl rfl
  have hi : inPool f 2 := .inr (.inl rfl)
  have spare (v : Nat) (on : v ∈ [1,3,5,7]) : inPool f v :=
    .inr (.inr (List.mem_append_left _ on))
  rcases List.mem_append.mp used with start | core
  · rcases List.mem_append.mp start with fanRow | guard
    · simp only [fan,List.mem_cons,List.not_mem_nil,or_false] at fanRow
      rcases fanRow with rfl | rfl <;> exact ⟨lo,spare _ (by decide),spare _ (by decide)⟩
    · obtain ⟨v,present,rfl⟩ := List.mem_map.mp guard
      exact ⟨.inr (.inr (List.mem_filter.mp present).1),lo,hi⟩
  · obtain ⟨r,seen,rfl⟩ := List.mem_map.mp core
    have a (x : Nat) (h : x ∈ visible (plant f)) : inPool f (even x) :=
      .inr (.inr (List.mem_append_right _ (List.mem_map_of_mem h)))
    obtain ⟨x,y,z⟩ := source_row_seen seen
    exact ⟨a _ x,a _ y,a _ z⟩

private theorem control_inPool {f : CNF Nat} {v p : Nat} (used : (v,p) ∈ requests (instanceOf f)) :
    inPool f p := by
  obtain ⟨t,hit,demand⟩ := List.mem_flatMap.mp used
  have ⟨x,y,z⟩ := row_inPool hit
  simp only [rowRequests,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at demand
  rcases demand with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption

private theorem anchored_equal {f : CNF Nat} {b : Nat → Bool} (model : Source (instanceOf f) b)
    (same : b 0 = b 2) {v : Nat} (used : inPool f v) : b v = b 0 := by
  by_cases lo : v = 0
  · simp [lo]
  by_cases hi : v = 2
  · simpa only [hi] using same.symm
  have inNames : v ∈ pool f := (used.resolve_left lo).resolve_left hi
  have inside : (v,0,2) ∈ guarded f := List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨inNames,by simp [bne_iff_ne,lo,hi]⟩,rfl⟩
  have x : b v = b 0 ∨ b v = b 2 := model _ (List.mem_append_left _ (List.mem_append_right _ inside))
  exact x.elim id (fun h => h.trans same.symm)

private def extend (b : Nat → Bool) (turn : Bool) (v : Nat) : Bool :=
  if v % 2 = 0 then b (v / 2) else v == (if turn then 1 else 3)

private theorem extend_even (b : Nat → Bool) (turn : Bool) (v : Nat) : extend b turn (even v) = b v := by
  have h : even v % 2 = 0 := by unfold even; omega
  have d : even v / 2 = v := by unfold even; omega
  simp [extend,h,d]

private theorem extend_model {f : CNF Nat} {b : Nat → Bool} (core : Source (plant f) b)
    (lo : b 0 = false) (hi : b 1 = true) (turn : Bool) : Source (instanceOf f) (extend b turn) := by
  have e0 : extend b turn 0 = false := lo
  have e2 : extend b turn 2 = true := hi
  intro t hit
  rcases List.mem_append.mp hit with start | coreRow
  · rcases List.mem_append.mp start with fanRow | guard
    · simp only [fan,List.mem_cons,List.not_mem_nil,or_false] at fanRow
      rcases fanRow with rfl | rfl <;> cases turn <;> simp_all [rowHolds,extend]
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp guard
      change extend b turn v = extend b turn 0 ∨ extend b turn v = extend b turn 2
      rw [e0,e2]
      cases extend b turn v <;> simp
  · obtain ⟨r,seen,rfl⟩ := List.mem_map.mp coreRow
    simpa only [move,rowHolds,extend_even] using core r seen

private theorem fan_incompatible {f : CNF Nat} {b : Nat → Bool} (lo : b 0 = false)
    (choose : Nat → Bool) : ¬ Compatible (orient (instanceOf f) choose) (extend b (choose 0)) := by
  intro good
  let x := if choose 0 then 1 else 3
  let y := if choose 1 then 5 else 7
  have first : ((0,1,3),0) ∈ (instanceOf f).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr rfl
  have last : ((0,5,7),1) ∈ (instanceOf f).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr rfl
  have e₁ : (0,x) ∈ rowRequests (row (0,1,3) (choose 0)) := by
    cases h : choose 0 <;> simp [x,h,row,rowRequests]
  have e₂ : (0,y) ∈ rowRequests (row (0,5,7) (choose 1)) := by
    cases h : choose 1 <;> simp [y,h,row,rowRequests]
  have xVal : extend b (choose 0) x = true := by cases h : choose 0 <;> simp [x,h,extend]
  have yVal : extend b (choose 0) y = false := by
    cases h : choose 0 <;> cases k : choose 1 <;> simp [y,k,extend]
  have lost := good 0 x y (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem first,e₁⟩)
    (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem last,e₂⟩) lo
  rw [xVal,yVal] at lost
  contradiction

theorem instance_noOrder_iff {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    NoOrder (instanceOf f) ↔ f.NAESatisfiable := by
  classical
  constructor
  · intro cannot
    by_contra no
    have safe : Faithful (instanceOf f) := (faithful_iff_controls _).mpr (fun b model _ _ _ left right =>
      have anchors := fixed_anchors_of_unsat width no model
      (anchored_equal model anchors (control_inPool left)).trans (anchored_equal model anchors (control_inPool right)).symm)
    have same : orient (instanceOf f) (fun _ => false) = instanceOf f := by simp [orient,row,List.zipIdx_map_fst]
    exact cannot ⟨_,same.symm ▸ safe⟩
  · intro sat
    obtain ⟨b,model,lo,hi⟩ := (separated_source_iff width).mpr sat
    rintro ⟨choice,safe⟩
    have good := (orient_preserves (instanceOf f) choice _).mpr (extend_model model lo hi (choice 0))
    have lift := (safe _).mpr good
    exact fan_incompatible lo choice ((lift_exact ..).mp lift).2

theorem reduce_noOrder (f : CNF Nat) : NoOrder (reduce f) ↔ f ∈ NAEEUThreeSAT := by
  by_cases checked : EUThreeSAT.syntaxCheck f = true
  · have width := (EUThreeSAT.syntaxCheck_iff f).mp checked
    simp [reduce,checked,NAEEUThreeSAT,width,instance_noOrder_iff width]
  · have illegal : ¬ f.IsExactThreeDistinct := fun h => checked ((EUThreeSAT.syntaxCheck_iff f).mpr h)
    have empty : Faithful [] := (faithful_iff_controls []).mpr (by simp [AliasesAgree,requests])
    have known : ¬ NoOrder [] := fun no => no ⟨fun _ => false,empty⟩
    simp [reduce,checked,NAEEUThreeSAT,illegal,known]

theorem instance_distinct {f : CNF Nat} (width : f.IsExactThreeDistinct) : Distinct (instanceOf f) := by
  intro t used
  rcases List.mem_append.mp used with pre | core
  · rcases List.mem_append.mp pre with fanRow | extra
    · simp only [fan,List.mem_cons,List.not_mem_nil,or_false] at fanRow
      rcases fanRow with rfl | rfl <;> decide
    · obtain ⟨v,accepted,rfl⟩ := List.mem_map.mp extra
      have apart := (List.mem_filter.mp accepted).2
      simp only [Bool.and_eq_true,bne_iff_ne] at apart
      simp [List.nodup_cons,apart.1,apart.2]
  · obtain ⟨r,live,rfl⟩ := List.mem_map.mp core
    have apart := plant_distinct width r live
    have injective : Function.Injective even := fun _ _ => by unfold even; omega
    exact List.Nodup.map injective apart

theorem reduce_distinct (f : CNF Nat) : Distinct (reduce f) := by
  by_cases h : EUThreeSAT.syntaxCheck f = true
  · rw [reduce,ite_eq_left h]
    exact instance_distinct ((EUThreeSAT.syntaxCheck_iff f).mp h)
  · simp [reduce,h,Distinct]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Orientation

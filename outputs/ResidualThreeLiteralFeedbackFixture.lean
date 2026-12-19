import ResidualThreeLiteralFeedback
import ResidualSignedAffineFeedbackDistinct

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution.Fixture

open Cslib.Logic.PL Cslib.Complexity
open TernaryMixedRelation (Point pointOf modelTable groupRows)
open SignedPropagationSubstitution (signedValue)
open ThreeLiteralClosure (alphabet ordered closure)
open BoundedInputResolution (join opposite)

set_option maxRecDepth 2400
set_option maxHeartbeats 850000

def pattern (badCase : Bool) (i : Fin 8) : Point :=
  if !badCase && i.val == 7 then (false,false,false)
  else TernaryMixedRelation.points[i.val]?.getD (false,false,false)

def blocker (p : Point) : Cslib.Logic.PL.Clause Nat := [(0,!p.1),(1,!p.2.1),(2,!p.2.2)]

private def oriented (i : Fin 8) (p : Point) : Lit × Lit × Lit :=
  let x : Lit := (0,!p.1)
  let y : Lit := (1,!p.2.1)
  let z : Lit := (2,!p.2.2)
  if i.val % 3 = 0 then (x,y,z) else if i.val % 3 = 1 then (z,x,y) else (y,z,x)

private def left (b : Bool) (i : Fin 8) : Cslib.Logic.PL.Clause Nat :=
  let q := oriented i (pattern b i)
  [q.1,q.2.1,(3+i.val,true)]

private def right (b : Bool) (i : Fin 8) : Cslib.Logic.PL.Clause Nat :=
  let q := oriented i (pattern b i)
  [(3+i.val,false),q.2.1,q.2.2]

def source (b : Bool) : CNF Nat := (List.finRange 8).flatMap fun i => [left b i,right b i]

theorem same_support :
    (source false).map (List.map Prod.fst) = (source true).map (List.map Prod.fst) := rfl

theorem source_shape (b : Bool) : DistinctSupports.DistinctThree (source b) := by
  unfold DistinctSupports.DistinctThree
  cases b <;> decide +kernel

theorem prior_empty (b : Bool) : AffineFeedback.board (source b) = (true,[]) :=
  AffineFeedback.DistinctSupport.board_empty (source_shape b)

private theorem left_on (b : Bool) (i : Fin 8) : left b i ∈ source b :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_cons_self⟩

private theorem right_on (b : Bool) (i : Fin 8) : right b i ∈ source b :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem restored_blocker (b : Bool) (i : Fin 8) :
    ordered (alphabet (source b)) (blocker (pattern b i)) ∈ closure (source b) := by
  let ls := alphabet (source b)
  let l : Lit := (3+i.val,true)
  have a : ordered ls (left b i) ∈ closure (source b) :=
    ThreeLiteralClosure.original_in_closure (left_on b i) le_rfl
  have c : ordered ls (right b i) ∈ closure (source b) :=
    ThreeLiteralClosure.original_in_closure (right_on b i) le_rfl
  have p : l ∈ left b i := by simp [l,left]
  have q : opposite l ∈ right b i := by simp [opposite,l,right]
  have hp : l ∈ ordered ls (left b i) :=
    ThreeLiteralClosure.in_ordered.mpr ⟨ThreeLiteralClosure.alphabet_contains (left_on b i) p,p⟩
  have hq : opposite l ∈ ordered ls (right b i) :=
    ThreeLiteralClosure.in_ordered.mpr ⟨ThreeLiteralClosure.alphabet_contains (right_on b i) q,q⟩
  have joined : ordered ls (join (ordered ls (left b i)) (ordered ls (right b i)) l) =
      ordered ls (blocker (pattern b i)) := by
    dsimp only [ls,l]
    cases b <;> fin_cases i <;> decide +kernel
  have width : (ordered ls (blocker (pattern b i))).length ≤ 3 := by
    dsimp only [ls]
    cases b <;> fin_cases i <;> decide +kernel
  have derived := ThreeLiteralClosure.closure_has_join a c hp hq (joined.symm ▸ width)
  exact joined ▸ derived

private theorem blocker_group (b : Bool) (i : Fin 8) :
    ordered (alphabet (source b)) (blocker (pattern b i)) ∈ groupRows (closure (source b)) (0,1,2) := by
  refine TernaryMixedRelation.row_in_group.mpr ⟨restored_blocker b i,?_⟩
  cases b <;> fin_cases i <;> decide +kernel

private theorem listed_scope (b : Bool) : (0,1,2) ∈ TernaryMixedRelation.scopes (closure (source b)) := by
  obtain ⟨used,scope⟩ := TernaryMixedRelation.row_in_group.mp (blocker_group b 0)
  exact TernaryMixedRelation.scopes_mem.mpr ⟨by decide,_,used,scope⟩

private theorem covers_point {b : Bool} {p : Point} (needed : b = true ∨ p ≠ (true,true,true)) :
    ∃ i : Fin 8, pattern b i = p := by
  rcases p with ⟨x,y,z⟩
  cases b <;> cases x <;> cases y <;> cases z
  all_goals first
    | exact ⟨0,rfl⟩
    | exact ⟨1,rfl⟩
    | exact ⟨2,rfl⟩
    | exact ⟨3,rfl⟩
    | exact ⟨4,rfl⟩
    | exact ⟨5,rfl⟩
    | exact ⟨6,rfl⟩
    | exact ⟨7,rfl⟩
    | simp at needed

private theorem excluded {b : Bool} {a : Nat → Bool}
    (needed : b = true ∨ pointOf (0,1,2) a ≠ (true,true,true)) :
    (groupRows (closure (source b)) (0,1,2)).eval a ≠ true := by
  intro h
  obtain ⟨i,chosen⟩ := covers_point needed
  have kept := (CNF.eval_eq_true_iff ..).mp h _ (blocker_group b i)
  have scope : blocker (pattern b i) ⊆ alphabet (source b) := by
    cases b <;> fin_cases i <;> decide +kernel
  have hit := (ThreeLiteralClosure.ordered_eval scope a).mp kept
  rw [chosen] at hit
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [blocker,pointOf,Clause.eval_cons,Literal.eval,h0,h1,h2] at hit

private theorem good_group {a : Nat → Bool}
    (model : (groupRows (closure (source false)) (0,1,2)).eval a = true) :
    pointOf (0,1,2) a = (true,true,true) := by
  by_contra h
  exact excluded (Or.inr h) model

private theorem bad_table_empty : modelTable (closure (source true)) (0,1,2) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p _ h
  exact excluded (b := true) (Or.inl rfl) h

attribute [local irreducible] ThreeLiteralClosure.closure SignedQuotient.buildPlan

private theorem rejects_empty_table {g : CNF Nat}
    (listed : (0,1,2) ∈ TernaryMixedRelation.scopes g)
    (empty : modelTable g (0,1,2) = []) : (AffineFeedback.board g).1 = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let equations := (AffineFeedback.splitBoard g).2
  have got : (SignedAffineStamps.analyze equations).1 = true := yes
  obtain ⟨a,model⟩ := (SignedAffineStamps.analyze_live equations).mp got
  have accepts (b : Bool) : (⟨[0,1,2],b⟩ : AffineEquation Nat) ∈
      (AffineFeedback.splitBoard g).2 := by
    apply List.mem_flatMap.mpr
    refine ⟨AffineFeedback.byScope g (0,1,2),List.mem_map_of_mem listed,?_⟩
    change _ ∈ AffineFeedback.parityRows (0,1,2) (modelTable g (0,1,2))
    rw [empty]
    cases b <;> decide
  have low := model _ (accepts false)
  have high := model _ (accepts true)
  unfold AffineEquation.Holds at low high
  exact Bool.false_ne_true (low.symm.trans high)

theorem bad_affine_rejects : (checked (source true)).1 = false :=
  rejects_empty_table (g := closure (source true)) (listed_scope true) bad_table_empty

private def witness (v : Nat) : Bool :=
  if v < 3 then true
  else
    let i : Fin 8 := ⟨(v-3)%8,Nat.mod_lt _ (by decide)⟩
    let q := oriented i (pattern false i)
    !(q.1.2 || q.2.1.2)

private theorem good_sat : (source false).Satisfiable := ⟨witness,by decide +kernel⟩

private theorem good_relation (i : TernaryMixedRelation.Coordinate)
    (approved : (0,i,false) ∈ LocalRelations.tests)
    {a : Nat → Bool} (h : (checked (source false)).2.eval a = true) :
    a 0 = a (TernaryMixedRelation.nameAt (0,1,2) i) := by
  have localModel : (LocalRelations.board (closure (source false))).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r used =>
      (CNF.eval_eq_true_iff ..).mp h r (AffineFeedback.retains_old_board (closure (source false)) used)
  have law (v : Nat → Bool) (ok : (groupRows (closure (source false)) (0,1,2)).eval v = true) :
      v 0 = v (TernaryMixedRelation.nameAt (0,1,2) i) := by
    have values := good_group ok
    have x := congrArg Prod.fst values
    have y := congrArg (fun p : Point => p.2.1) values
    have z := congrArg (fun p : Point => p.2.2) values
    fin_cases i <;> simp_all [TernaryMixedRelation.nameAt,pointOf]
  exact LocalRelations.learned_relation (listed_scope false) approved
    (fun v ok => law v ok) localModel

private theorem touched :
    ∀ c ∈ source false,∃ l ∈ c,l.1 = 0 ∨ l.1 = 1 ∨ l.1 = 2 := by
  decide +kernel

attribute [local irreducible] checked AffineFeedback.board LocalRelations.normalFor UniformAutarky.step in
private theorem accepts_with_common_representative {f : CNF Nat} (sat : f.Satisfiable)
    (wide : ∀ r ∈ f,r.length ≤ 3)
    (meets : ∀ c ∈ f,∃ l ∈ c,l.1 = 0 ∨ l.1 = 1 ∨ l.1 = 2)
    (pairOne : ∀ a : Nat → Bool, (checked f).2.eval a = true → a 0 = a 1)
    (pairTwo : ∀ a : Nat → Bool, (checked f).2.eval a = true → a 0 = a 2) :
    attemptCNF f = some true := by
  let known := (checked f).2
  let st : State := (known,[])
  let sub := SignedQuotient.substitution st
  let g := HornPair.clean (SignedPropagationSubstitution.rewrite sub f)
  let reduced := UniformAutarky.step g true
  have live := checked_sound (f := f) (Classical.choose_spec sat)
  have knownSat : known.Satisfiable := ⟨Classical.choose sat,live.2⟩
  have two : TwoSAT.solve known = true := (TwoSAT.solve_eq_true_iff_mem _).mpr ⟨checked_width f,knownSat⟩
  have same (v : Nat) (apart : 0 ≠ v) (rel : SignedQuotient.Related known 0 v) :
      (sub 0).1 = (sub v).1 := by
    have key (x y : Nat) (different : x ≠ y) (forces : SignedQuotient.Related known x y) :
        x ∈ Projected.keys st := by
      apply List.mem_dedup.mpr
      apply List.mem_append_left _
      apply CNF.mem_distinctVars.mpr
      by_contra off
      obtain ⟨a,ok⟩ := knownSat
      obtain ⟨bit,law⟩ := forces
      let changeX := Function.update a x (!signedValue (a y) bit)
      have evalSame : known.eval changeX = known.eval a := CNF.eval_congr (by
        intro w hw
        have unequal : w ≠ x := fun equal => off (equal ▸ hw)
        exact Function.update_of_ne unequal _ _)
      have clash := law changeX (evalSame.trans ok)
      change Function.update a x (!signedValue (a y) bit) x =
        signedValue (Function.update a x (!signedValue (a y) bit) y) bit at clash
      rw [Function.update_self,Function.update_of_ne (Ne.symm different)] at clash
      exact (show ∀ b : Bool, (!b) ≠ b by decide) _ clash
    exact (SignedQuotient.class_exact (s := st) (x := 0) (y := v) (checked_width f) (key 0 v apart rel)
      (key v 0 (Ne.symm apart) (SignedQuotient.related_symm rel))).mpr rel
  have pair1 := same 1 (by decide) ⟨false,pairOne⟩
  have pair2 := same 2 (by decide) ⟨false,pairTwo⟩
  have bound : ∀ c ∈ g,c.length ≤ 3 := HornPair.clean_width _ 3
    (SignedPropagationSubstitution.rewrite_width sub _ 3 wide)
  have common : Hits g (sub 0).1 := by
    intro c hc _
    obtain ⟨raw,hr,rfl⟩ := List.mem_map.mp (show c ∈ HornPair.clean
      (SignedPropagationSubstitution.rewrite sub f) from hc)
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    obtain ⟨l,hl,which⟩ := meets r used
    apply List.mem_map.mpr
    refine ⟨SignedPropagationSubstitution.rename sub l,List.mem_dedup.mpr (List.mem_map_of_mem hl),?_⟩
    change (sub l.1).1 = (sub 0).1
    rcases which with h | h | h
    · rw [h]
    · rw [h,← pair1]
    · rw [h,← pair2]
  have sublist : reduced ⊆ g := (UniformAutarky.step_sublist g true).subset
  obtain ⟨ans,decided⟩ := Option.isSome_iff_exists.mp
    (complete_if_local_hits (f := reduced) (fun r used => bound r (sublist used)) (fun part listed =>
      ⟨(sub 0).1,fun r used wide => common r (sublist (scope_rows listed used)) wide⟩))
  have actual : attemptCNF f = some ans := by
    unfold attemptCNF AffineFeedback.use
    rw [ite_eq_left live.1,LocalRelations.useBoard]
    rw [ite_eq_left (show TwoSAT.solve (checked f).2 = true from two),LocalRelations.normalFor]
    change AutarkyEntry.staged g reduced = _
    simp only [AutarkyEntry.staged,decided]; rfl
  have yes := (attemptCNF_sound actual).mpr sat
  simpa only [yes] using actual

private theorem positive_attempt : attemptCNF (source false) = some true :=
  accepts_with_common_representative (f := source false) good_sat
    (fun r used => le_of_eq ((source_shape false).1 r used).1) touched
    (fun _ h => good_relation 1 (by decide) h) (fun _ h => good_relation 2 (by decide) h)

theorem actual_answers : attemptCNF (source false) = some true ∧ attemptCNF (source true) = some false := by
  refine ⟨positive_attempt,?_⟩
  simp [attemptCNF,AffineFeedback.use,bad_affine_rejects]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution.Fixture


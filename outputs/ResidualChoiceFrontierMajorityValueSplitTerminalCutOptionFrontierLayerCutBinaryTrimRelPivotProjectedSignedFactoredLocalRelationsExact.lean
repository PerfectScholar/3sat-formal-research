import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredLocalRelationsNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations

open Cslib.Logic.PL
open AffineScopedShortening (Scope labels order3 order3_perm)
open TernaryMixedRelation (Coordinate Point reads nameAt pointOf groupRows modelTable)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 950000

theorem point_of_lift {s : Scope} (hd : TernaryMixedRelation.distinct s = true) (p : Point) :
    pointOf s (TernaryMixedRelation.liftPoint s p) = p := by
  obtain ⟨xy,xz,yz⟩ := (TernaryMixedRelation.distinct_exact s).mp hd
  rcases p with ⟨x,y,z⟩
  simp [pointOf,TernaryMixedRelation.liftPoint,Ne.symm xy,Ne.symm xz,Ne.symm yz]

theorem occurs_iff {r : Row} {s : Scope} (hs : TernaryMixedRelation.scopeOf r = some s) {v : Nat} :
    v ∈ labels s ↔ v ∈ r.map Prod.fst := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩
  all_goals simp only [AffineScopedShortening.support,Option.some.injEq,reduceCtorEq] at hs
  rw [← hs,(order3_perm _).mem_iff]
  rfl

theorem scope_length {r : Row} {s : Scope} (hs : TernaryMixedRelation.scopeOf r = some s) : r.length = 3 := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩ <;>
    simp_all [AffineScopedShortening.support]

theorem scope_support {r : Row} {s : Scope} (hs : TernaryMixedRelation.scopeOf r = some s) :
    DistinctSupports.support r = (labels s).toFinset := by
  ext v
  simp only [DistinctSupports.support,List.mem_toFinset,occurs_iff hs]

theorem scope_of_triple {x y z : Nat}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    TernaryMixedRelation.distinct (order3 (x,y,z)) = true := by
  have base : (labels (x,y,z)).Nodup := by simp [labels,xy,xz,yz]
  have result := ((order3_perm (x,y,z)).nodup_iff).mpr base
  simpa [TernaryMixedRelation.distinct_exact,labels,List.nodup_cons,and_assoc] using result

theorem pair_names_distinct {s : Scope} (scopeDistinct : TernaryMixedRelation.distinct s = true)
    {e : Edge} (edge : e ∈ tests) : nameAt s e.1 ≠ nameAt s e.2.1 := by
  have named := (TernaryMixedRelation.distinct_exact s).mp scopeDistinct
  obtain ⟨i,j,b⟩ := e
  fin_cases i <;> fin_cases j <;> cases b <;> simp_all [tests,nameAt]

theorem name_in_scope (s : Scope) (i : Coordinate) : nameAt s i ∈ labels s := by
  fin_cases i <;> simp [nameAt,labels]

theorem learned_relation {f : CNF Nat} {s : Scope} {e : Edge}
    (present : s ∈ TernaryMixedRelation.scopes f) (edge : e ∈ tests)
    (law : ∀ a, (groupRows f s).eval a = true →
      a (nameAt s e.1) = signedValue (a (nameAt s e.2.1)) e.2.2)
    {a : Nat → Bool} (model : (board f).eval a = true) :
    a (nameAt s e.1) = signedValue (a (nameAt s e.2.1)) e.2.2 := by
  have good (p : Point) (hp : p ∈ modelTable f s) : fits p e = true := by
    have distinct := (TernaryMixedRelation.scopes_mem.mp present).1
    let b := TernaryMixedRelation.liftPoint s p
    have h : (groupRows f s).eval b = true := (TernaryMixedRelation.modelTable_exact _ distinct _).mp
      (by rw [point_of_lift distinct]; exact List.contains_iff_mem.mpr hp)
    apply beq_iff_eq.mpr
    have rel := law b h
    simpa only [TernaryMixedRelation.nameAt_read,b,point_of_lift distinct] using rel
  have verified : (emit s e).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (includes present edge good hr)
  exact (CommonQuotient.rows_eval ..).mp verified

theorem board_of_pair_extensions (f : CNF Nat) (a : Nat → Bool)
    (binary : (binaryRows f).eval a = true)
    (extensions : ∀ s ∈ TernaryMixedRelation.scopes f,∀ e ∈ tests,
      ∃ b : Nat → Bool, (groupRows f s).eval b = true ∧
        b (nameAt s e.1) = a (nameAt s e.1) ∧ b (nameAt s e.2.1) = a (nameAt s e.2.1)) :
    (board f).eval a = true := by
  rw [board,CNF.eval_append,Bool.and_eq_true]
  refine ⟨binary,(CNF.eval_flatMap_eq_true_iff ..).mpr ?_⟩
  intro s hs
  apply (CNF.eval_flatMap_eq_true_iff ..).mpr
  intro e he
  obtain ⟨edge,fit⟩ := List.mem_filter.mp he
  obtain ⟨b,h,x,y⟩ := extensions s hs e edge
  have valid := (TernaryMixedRelation.modelTable_exact _ (TernaryMixedRelation.scopes_mem.mp hs).1 b).mpr h
  have accepted := List.all_eq_true.mp fit _ (List.contains_iff_mem.mp valid)
  have relation : reads (pointOf s b) e.1 = signedValue (reads (pointOf s b) e.2.1) e.2.2 :=
    beq_iff_eq.mp accepted
  rw [← TernaryMixedRelation.nameAt_read,← TernaryMixedRelation.nameAt_read,x,y] at relation
  exact (CommonQuotient.rows_eval ..).mpr relation

theorem one_row_pair_extension {r : Row} (shape : (DistinctSupports.support r).card = 3)
    (a : Nat → Bool) (x y : Nat) :
    ∃ b : Nat → Bool,r.eval b = true ∧
      b x = a x ∧ b y = a y := by
  obtain ⟨l,hl,off⟩ := DenseObstruction.has_away (e := (x,y)) shape
  let b := Function.update a l.1 l.2
  exact ⟨b,(Clause.eval_eq_true_iff ..).mpr ⟨l,hl,Function.update_self ..⟩,
    Function.update_of_ne (Ne.symm off.1) _ _,Function.update_of_ne (Ne.symm off.2) _ _⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations


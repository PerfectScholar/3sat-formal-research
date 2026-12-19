import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredLocalRelationsExact
import ResidualSignedAffineStampsNative

/-! The existing ternary scope tables feed the affine and signed binary boards together. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback

open Cslib.Logic.PL Cslib.Complexity
open AffineScopedShortening (Scope labels)
open TernaryMixedRelation (Point parity pointOf)
open CanonicalResidual.PinSummary.ExteriorScope
open SignedPropagationSubstitution (signedValue)
open AutarkyEntry.LocalRelations (binaryRows)


set_option maxHeartbeats 1250000

def parityRows (s : Scope) (t : TernaryMixedRelation.Table) : XORSAT.System :=
  ([false,true].filter (TernaryMixedRelation.isParity t)).map fun b => ⟨labels s,b⟩

def summarize (s : Scope) (t : TernaryMixedRelation.Table) : CNF Nat × XORSAT.System :=
  (LocalRelations.render s t,parityRows s t)

def byScope (f : CNF Nat) (s : Scope) : CNF Nat × XORSAT.System :=
  summarize s (TernaryMixedRelation.modelTable f s)

def splitBoard (f : CNF Nat) : CNF Nat × XORSAT.System :=
  let parts := (TernaryMixedRelation.scopes f).map (byScope f)
  (binaryRows f ++ parts.flatMap Prod.fst,parts.flatMap Prod.snd)

theorem direct_eq (f : CNF Nat) : (splitBoard f).1 = LocalRelations.board f := by
  simp only [splitBoard,LocalRelations.board,LocalRelations.learned,List.flatMap_map,byScope,summarize]
  rfl

theorem parity_row_exact (s : Scope) (a : Nat → Bool) (b : Bool) :
    (⟨labels s,b⟩ : AffineEquation Nat).Holds a ↔ parity (pointOf s a) = b := by
  simp [AffineEquation.Holds,labels,parity,pointOf,Bool.add_eq_xor]

theorem byScope_holds {f : CNF Nat} {s : Scope} (live : TernaryMixedRelation.distinct s = true)
    {a : Nat → Bool} (model : f.eval a = true) : (byScope f s).2.Holds a := by
  have group : (TernaryMixedRelation.groupRows f s).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (TernaryMixedRelation.row_in_group.mp hr).1
  have point := (TernaryMixedRelation.modelTable_exact f live a).mpr group
  intro eq listed
  obtain ⟨b,test,rfl⟩ := List.mem_map.mp (show eq ∈ parityRows s (TernaryMixedRelation.modelTable f s) from listed)
  have known := (TernaryMixedRelation.isParity_exact _ _).mp (List.mem_filter.mp test).2
  exact (parity_row_exact ..).mpr (known _ point)

theorem split_holds {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (splitBoard f).2.Holds a := by
  intro e used
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp used
  obtain ⟨s,found,rfl⟩ := List.mem_map.mp hp
  exact byScope_holds (TernaryMixedRelation.scopes_mem.mp found).1 model e he

def collect (p : CNF Nat × XORSAT.System) : Bool × CNF Nat :=
  let analysis := SignedAffineStamps.analyze p.2
  (analysis.1,p.1 ++ SignedAffineStamps.forest analysis.2)

def board (f : CNF Nat) : Bool × CNF Nat := collect (splitBoard f)

theorem board_width (f : CNF Nat) : ∀ r ∈ (board f).2,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with left | right
  · exact LocalRelations.board_width f r (direct_eq f ▸ left)
  · exact SignedAffineStamps.forest_width _ r right

theorem board_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (board f).1 = true ∧ (board f).2.eval a = true := by
  have affine := split_holds model
  refine ⟨(SignedAffineStamps.analyze_live _).mpr ⟨a,affine⟩,?_⟩
  change ((splitBoard f).1 ++ SignedAffineStamps.forest (SignedAffineStamps.analyze (splitBoard f).2).2).eval a = true
  rw [CNF.eval_append,Bool.and_eq_true,direct_eq]
  exact ⟨LocalRelations.board_sound model,SignedAffineStamps.forest_sound affine⟩

theorem retains_old_board (f : CNF Nat) : LocalRelations.board f ⊆ (board f).2 := by
  intro r hr
  exact List.mem_append_left _ ((direct_eq f).symm ▸ hr)

private theorem lookup_absent {s : State} {v : Nat} (off : v ∉ Projected.keys s) :
    SignedQuotient.substitution s v = (v,false) := by
  have miss : (SignedQuotient.buildPlan s).find? (fun p => p.1 == v) = none := by
    apply List.find?_eq_none.mpr
    intro p hp
    obtain ⟨key,used,rfl⟩ := List.mem_map.mp hp
    intro hit
    have eq : key = v := beq_iff_eq.mp hit
    exact off (eq ▸ used)
  simp [SignedQuotient.substitution,ProjectionWidth.CommonQuotient.lookup,miss]

theorem normalFor_sat {f known : CNF Nat} (width : ∀ r ∈ known,r.length ≤ 2)
    (valid : ∀ a : Nat → Bool,f.eval a = true → known.eval a = true) :
    (LocalRelations.normalFor f known).Satisfiable ↔ f.Satisfiable := by
  let s : State := (known,[])
  have rewrites (a : Nat → Bool) : (LocalRelations.normalFor f known).eval a =
      f.eval (SignedPropagationSubstitution.restore (SignedQuotient.substitution s) a) := by
    rw [LocalRelations.normalFor,SignedQuotient.contract,HornPair.clean_eval,SignedPropagationSubstitution.rewrite_eval]
    rfl
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,(rewrites a).symm.trans ha⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,(rewrites a).trans ((CNF.eval_congr ?_).trans ha)⟩
    intro v _
    by_cases live : v ∈ Projected.keys s
    · exact (SignedQuotient.board_restores (s := s) width (valid a ha) live).symm
    · simp [SignedPropagationSubstitution.restore,lookup_absent live,signedValue]

def use (f : CNF Nat) (checked : Bool × CNF Nat) : Option Bool :=
  if checked.1 then LocalRelations.useBoard f checked.2 else some false

def attemptCNF (f : CNF Nat) : Option Bool := use f (board f)

theorem attemptCNF_sound {f : CNF Nat} {b : Bool} (out : attemptCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  cases live : (board f).1 with
  | false =>
    have no : ¬ f.Satisfiable := by
      rintro ⟨a,ha⟩
      exact Bool.false_ne_true (live.symm.trans (board_sound ha).1)
    have eq : false = b := Option.some.inj (by simpa [attemptCNF,use,live] using out)
    simp [← eq,no]
  | true =>
    cases th : TwoSAT.solve (board f).2 with
    | false =>
      have no : ¬ f.Satisfiable := by
        rintro ⟨a,ha⟩
        have ok := (TwoSAT.solve_eq_true_iff_mem _).mpr ⟨board_width f,⟨a,(board_sound ha).2⟩⟩
        exact Bool.false_ne_true (th.symm.trans ok)
      have eq : false = b := Option.some.inj (by simpa [attemptCNF,use,live,LocalRelations.useBoard,th] using out)
      simp [← eq,no]
    | true =>
      have next : AutarkyEntry.attemptCNF (LocalRelations.normalFor f (board f).2) = some b := by
        simpa [attemptCNF,use,live,LocalRelations.useBoard,th] using out
      exact (AutarkyEntry.attemptCNF_sound next).trans (normalFor_sat (board_width f)
        (fun _ h => (board_sound h).2))

def attempt (q : Query) : Option Bool := attemptCNF (SignedQuotient.reduce (UnitGround.prepare q))

theorem attempt_sound {q : Query} {b : Bool} (out : attempt q = some b) : b = true ↔ Pinned q :=
  (attemptCNF_sound out).trans
    ((SignedQuotient.reduce_sat (UnitGround.prepare_width q)).trans (UnitGround.prepare_exact q))

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (attempt q).elim (LocalRelations.solve limit cap q) some

attribute [local irreducible] attempt LocalRelations.solve in
theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool} (out : solve limit cap q = some b) :
    b = true ↔ Pinned q := by
  cases first : attempt q with
  | none => exact LocalRelations.solve_sound (by simpa only [solve,first,Option.elim_none] using out)
  | some x =>
    have eq := Option.some.inj (show some x = some b by simpa only [solve,first,Option.elim_some] using out)
    exact eq ▸ attempt_sound first

attribute [local irreducible] attempt LocalRelations.solve in
theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool} (old : LocalRelations.solve limit cap q = some b) :
    solve limit cap q = some b := by
  cases first : attempt q with
  | none => simpa only [solve,first,Option.elim_none] using old
  | some x =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_sound first).trans (LocalRelations.solve_sound old).symm)
    simp only [solve,first,Option.elim_some,eq]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback


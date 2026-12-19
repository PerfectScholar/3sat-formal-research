import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredDenseAutarky
import ResidualTernaryMixedGroupsNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations

open Cslib.Logic.PL Cslib.Complexity
open AffineScopedShortening (Scope)
open TernaryMixedRelation (Coordinate Point reads nameAt pointOf)
open SignedPropagationSubstitution (signedValue)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 1000000

abbrev Edge := Coordinate × Coordinate × Bool

def tests : List Edge :=
  [(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,2,false),(1,2,true)]

def fits (p : Point) (e : Edge) : Bool := reads p e.1 == signedValue (reads p e.2.1) e.2.2

def admitted (t : TernaryMixedRelation.Table) : List Edge := tests.filter fun e => t.all (fun p => fits p e)

def emit (s : Scope) (e : Edge) : CNF Nat := CommonQuotient.rows (nameAt s e.1) (nameAt s e.2.1) e.2.2

def render (s : Scope) (t : TernaryMixedRelation.Table) : CNF Nat := (admitted t).flatMap (emit s)

def learnedAt (f : CNF Nat) (s : Scope) : CNF Nat := render s (TernaryMixedRelation.modelTable f s)

theorem model_satisfies_at {f : CNF Nat} {s : Scope} (distinct : TernaryMixedRelation.distinct s = true)
    {a : Nat → Bool} (model : f.eval a = true) : (learnedAt f s).eval a = true := by
  have inGroup : (TernaryMixedRelation.groupRows f s).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (TernaryMixedRelation.row_in_group.mp hr).1
  have pointMem : pointOf s a ∈ TernaryMixedRelation.modelTable f s :=
    List.contains_iff_mem.mp ((TernaryMixedRelation.modelTable_exact f distinct a).mpr inGroup)
  apply (CNF.eval_flatMap_eq_true_iff ..).mpr
  intro e he
  have checked := List.all_eq_true.mp (List.mem_filter.mp he).2 _ pointMem
  simp only [emit,CommonQuotient.rows_eval,TernaryMixedRelation.nameAt_read]
  exact beq_iff_eq.mp checked

theorem includes_at {f : CNF Nat} {s : Scope} {e : Edge} (listed : e ∈ tests)
    (facts : ∀ p ∈ TernaryMixedRelation.modelTable f s,fits p e = true) :
    emit s e ⊆ learnedAt f s := fun _ hr =>
  List.mem_flatMap.mpr ⟨e,List.mem_filter.mpr ⟨listed,List.all_eq_true.mpr facts⟩,hr⟩

def binaryRows (f : CNF Nat) : CNF Nat := f.filter fun r => Decidable.decide (r.length ≤ 2)

def learned (f : CNF Nat) : CNF Nat := (TernaryMixedRelation.scopes f).flatMap (learnedAt f)

def board (f : CNF Nat) : CNF Nat := binaryRows f ++ learned f

theorem board_width (f : CNF Nat) : ∀ r ∈ board f,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with direct | derived
  · exact of_decide_eq_true (List.mem_filter.mp direct).2
  · obtain ⟨s,_,used⟩ := List.mem_flatMap.mp derived
    obtain ⟨e,_,formed⟩ := List.mem_flatMap.mp used
    simp only [emit,CommonQuotient.rows,List.mem_cons,List.not_mem_nil,or_false] at formed
    rcases formed with rfl | rfl <;> exact le_rfl

theorem board_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) : (board f).eval a = true := by
  rw [board,CNF.eval_append,Bool.and_eq_true]
  refine ⟨(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1,?_⟩
  apply (CNF.eval_flatMap_eq_true_iff ..).mpr
  intro s hs
  exact model_satisfies_at (TernaryMixedRelation.scopes_mem.mp hs).1 model

theorem includes {f : CNF Nat} {s : Scope} {e : Edge}
    (scopeUsed : s ∈ TernaryMixedRelation.scopes f) (listed : e ∈ tests)
    (facts : ∀ p ∈ TernaryMixedRelation.modelTable f s,fits p e = true) :
    emit s e ⊆ board f := fun _ hr =>
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,scopeUsed,includes_at listed facts hr⟩)

def context (f : CNF Nat) : State := (board f,[])

def normalFor (f known : CNF Nat) : CNF Nat := SignedQuotient.contract (SignedQuotient.buildPlan (known,[])) f

def normal (f : CNF Nat) : CNF Nat := normalFor f (board f)

theorem normal_eval (f : CNF Nat) (a : Nat → Bool) :
    (normal f).eval a = f.eval (SignedPropagationSubstitution.restore (SignedQuotient.substitution (context f)) a) := by
  rw [normal,normalFor,SignedQuotient.contract,HornPair.clean_eval,SignedPropagationSubstitution.rewrite_eval]
  rfl

theorem no_key {f : CNF Nat} {x : Nat} (off : x ∉ (board f).vars) :
    SignedQuotient.substitution (context f) x = (x,false) := by
  have outside : x ∉ Projected.keys (context f) := by
    simpa [context,Projected.keys,Pivot.names,List.mem_dedup,CNF.mem_distinctVars] using off
  have miss : ((SignedQuotient.buildPlan (context f)).find? (fun p => p.1 == x)) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨y,k⟩ hy
    obtain ⟨v,used,equal⟩ := List.mem_map.mp hy
    have eq : v = y := congrArg Prod.fst equal
    subst y
    intro hit
    have same : v = x := beq_iff_eq.mp hit
    exact outside (same ▸ used)
  simp [SignedQuotient.substitution,CommonQuotient.lookup,miss]

theorem restored_of_model {f : CNF Nat} {a : Nat → Bool} (ha : f.eval a = true) :
    SignedPropagationSubstitution.restore (SignedQuotient.substitution (context f)) a = a := by
  funext x
  by_cases occurs : x ∈ (board f).vars
  · have named : x ∈ Projected.keys (context f) := List.mem_dedup.mpr
      (List.mem_append_left _ (CNF.mem_distinctVars.mpr occurs))
    exact (SignedQuotient.board_restores (s := context f) (board_width f) (board_sound ha) named).symm
  · simp [SignedPropagationSubstitution.restore,no_key occurs,signedValue]

theorem normal_sat (f : CNF Nat) : (normal f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,(normal_eval f a).symm.trans ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,by rw [normal_eval,restored_of_model ha]; exact ha⟩

theorem board_rejects {f : CNF Nat} (h : TwoSAT.solve (board f) = false) : ¬ f.Satisfiable := by
  rintro ⟨a,ha⟩
  have yes := (TwoSAT.solve_eq_true_iff_mem _).mpr ⟨board_width f,⟨a,board_sound ha⟩⟩
  have clash := h.symm.trans yes
  exact Bool.noConfusion clash

def useBoard (f known : CNF Nat) : Option Bool :=
  if TwoSAT.solve known then AutarkyEntry.attemptCNF (normalFor f known) else some false

def attemptCNF (f : CNF Nat) : Option Bool := useBoard f (board f)

theorem attemptCNF_sound {f : CNF Nat} {b : Bool} (out : attemptCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : TwoSAT.solve (board f)
  · have no := board_rejects h
    have eq : false = b := Option.some.inj (by simpa [attemptCNF,useBoard,h] using out)
    simp [← eq,no]
  · have result : AutarkyEntry.attemptCNF (normal f) = some b := by
      simpa [attemptCNF,useBoard,h,normal] using out
    exact (AutarkyEntry.attemptCNF_sound result).trans (normal_sat f)

def attempt (q : Query) : Option Bool := attemptCNF (SignedQuotient.reduce (UnitGround.prepare q))

theorem attempt_sound {q : Query} {b : Bool} (out : attempt q = some b) : b = true ↔ Pinned q :=
  (attemptCNF_sound out).trans
    ((SignedQuotient.reduce_sat (UnitGround.prepare_width q)).trans (UnitGround.prepare_exact q))

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (attempt q).elim (AutarkyEntry.solve limit cap q) some

attribute [local irreducible] attempt AutarkyEntry.solve in
theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool} (out : solve limit cap q = some b) :
    b = true ↔ Pinned q := by
  cases first : attempt q with
  | none => exact AutarkyEntry.solve_sound (by simpa only [solve,first,Option.elim_none] using out)
  | some x =>
    have eq := Option.some.inj (show some x = some b by simpa only [solve,first,Option.elim_some] using out)
    exact eq ▸ attempt_sound first

attribute [local irreducible] attempt AutarkyEntry.solve in
theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool} (old : AutarkyEntry.solve limit cap q = some b) :
    solve limit cap q = some b := by
  cases first : attempt q with
  | none => simpa only [solve,first,Option.elim_none] using old
  | some x =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_sound first).trans (AutarkyEntry.solve_sound old).symm)
    simp only [solve,first,Option.elim_some,eq]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations


import ResidualSignedAffineFeedbackNative
import SupportBlindNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.DistinctSupport

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineScopedShortening (Scope labels)
open TernaryMixedRelation (Point parity pointOf liftPoint nameAt groupRows modelTable)
open DistinctSupports (DistinctThree)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 1100000

private theorem unique_group {f : CNF Nat} (shape : DistinctThree f) {s : Scope}
    {r q : Cslib.Logic.PL.Clause Nat} (first : r ∈ groupRows f s) (next : q ∈ groupRows f s) : r = q := by
  obtain ⟨hr,sr⟩ := TernaryMixedRelation.row_in_group.mp first
  obtain ⟨hq,sq⟩ := TernaryMixedRelation.row_in_group.mp next
  exact shape.2 r hr q hq ((LocalRelations.scope_support sr).trans (LocalRelations.scope_support sq).symm)

private theorem admit {f : CNF Nat} (shape : DistinctThree f) {s : Scope}
    (proper : TernaryMixedRelation.distinct s = true) {r : Cslib.Logic.PL.Clause Nat} (hr : r ∈ groupRows f s)
    {a : Nat → Bool} (model : r.eval a = true) : (modelTable f s).contains (pointOf s a) = true := by
  apply (TernaryMixedRelation.modelTable_exact f proper a).mpr
  exact (CNF.eval_eq_true_iff ..).mpr fun q hq => unique_group shape hr hq ▸ model

private theorem no_link {f : CNF Nat} (shape : DistinctThree f) {s : Scope}
    (proper : TernaryMixedRelation.distinct s = true) {r : Cslib.Logic.PL.Clause Nat} (hr : r ∈ groupRows f s) :
    LocalRelations.admitted (modelTable f s) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e offered valid
  let x := nameAt s e.1
  let y := nameAt s e.2.1
  have apart : x ≠ y := LocalRelations.pair_names_distinct proper offered
  let a (v : Nat) : Bool := if v = x then !signedValue false e.2.2 else false
  obtain ⟨b,holds,atX,atY⟩ := LocalRelations.one_row_pair_extension
    (shape.1 r (TernaryMixedRelation.row_in_group.mp hr).1).2 a x y
  have member := List.contains_iff_mem.mp (admit shape proper hr holds)
  have read := List.all_eq_true.mp valid _ member
  have eq : b x = signedValue (b y) e.2.2 := by
    have rel := beq_iff_eq.mp (show (TernaryMixedRelation.reads (pointOf s b) e.1 ==
      signedValue (TernaryMixedRelation.reads (pointOf s b) e.2.1) e.2.2) = true from read)
    simpa only [← TernaryMixedRelation.nameAt_read,x,y] using rel
  rw [atX,atY] at eq
  have yOff : y ≠ x := Ne.symm apart
  simp [a,yOff] at eq

private theorem point_with_bit {s : Scope} (proper : TernaryMixedRelation.distinct s = true)
    {v : Nat} (used : v ∈ labels s) (sign phase : Bool) :
    ∃ p : Point, parity p = phase ∧ liftPoint s p v = sign := by
  rcases s with ⟨u,w,z⟩
  obtain ⟨uw,uz,wz⟩ := (TernaryMixedRelation.distinct_exact _).mp proper
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · refine ⟨(sign,phase != sign,false),?_,by simp [liftPoint]⟩
    cases sign <;> cases phase <;> rfl
  · refine ⟨(phase != sign,sign,false),?_,by simp [liftPoint,Ne.symm uw]⟩
    cases sign <;> cases phase <;> rfl
  · refine ⟨(phase != sign,false,sign),?_,by simp [liftPoint,Ne.symm uz,Ne.symm wz]⟩
    cases sign <;> cases phase <;> rfl

private theorem no_parity {f : CNF Nat} (shape : DistinctThree f) {s : Scope}
    (proper : TernaryMixedRelation.distinct s = true) {r : Cslib.Logic.PL.Clause Nat} (hr : r ∈ groupRows f s) :
    parityRows s (modelTable f s) = [] := by
  obtain ⟨source,key⟩ := TernaryMixedRelation.row_in_group.mp hr
  have len := (shape.1 r source).1
  obtain ⟨l,used⟩ := List.exists_mem_of_ne_nil r (fun nil => by simp [nil] at len)
  have inLabels := (LocalRelations.occurs_iff key).mpr (List.mem_map_of_mem used)
  have fails (b : Bool) : TernaryMixedRelation.isParity (modelTable f s) b = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨p,hp,atLit⟩ := point_with_bit proper inLabels l.2 (!b)
    have ok : r.eval (liftPoint s p) = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,atLit⟩
    have table := admit shape proper hr ok
    rw [LocalRelations.point_of_lift proper] at table
    have law := (TernaryMixedRelation.isParity_exact _ _).mp yes p table
    exact (show ∀ b : Bool, (!b) ≠ b by decide) b (hp.symm.trans law)
  simp [parityRows,fails]

theorem scope_empty {f : CNF Nat} (shape : DistinctThree f) {s : Scope}
    (listed : s ∈ TernaryMixedRelation.scopes f) : byScope f s = ([],[]) := by
  obtain ⟨proper,r,hr,key⟩ := TernaryMixedRelation.scopes_mem.mp listed
  have used := TernaryMixedRelation.row_in_group.mpr ⟨hr,key⟩
  simp [byScope,summarize,LocalRelations.render,no_link shape proper used,no_parity shape proper used]

theorem split_empty {f : CNF Nat} (shape : DistinctThree f) : splitBoard f = ([],[]) := by
  have direct : LocalRelations.binaryRows f = [] := List.filter_eq_nil_iff.mpr (by
    intro r hr h
    have length := (shape.1 r hr).1
    have short : r.length ≤ 2 := of_decide_eq_true h
    omega)
  have none {α : Type} (select : CNF Nat × XORSAT.System → List α) (h : select ([],[]) = []) :
      ∀ list : List Scope,list ⊆ TernaryMixedRelation.scopes f →
        (list.map (byScope f)).flatMap select = [] := by
    intro list sub
    induction list with
    | nil => rfl
    | cons s rest ih =>
      rw [List.map_cons,List.flatMap_cons,scope_empty shape (sub List.mem_cons_self),h,
        ih (fun _ used => sub (List.mem_cons_of_mem _ used)),List.nil_append]
  exact Prod.ext
    (by simp only [splitBoard,direct,List.nil_append]; exact none Prod.fst rfl _ (fun _ h => h))
    (none Prod.snd rfl _ (fun _ h => h))

theorem board_empty {f : CNF Nat} (shape : DistinctThree f) : board f = (true,[]) := by
  rw [board,split_empty shape]
  rfl

def NoLearnedSAT : Set (CNF Nat) := {f | DistinctThree f ∧ splitBoard f = ([],[]) ∧ f.Satisfiable}

theorem noLearned_npHard : NPHard encCNF NoLearnedSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨SupportBlindReduction.reduceThreeSAT,SupportBlindReduction.reduceThreeSAT_poly,fun f => ?_⟩
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have same := SupportBlindReduction.reduceThreeSAT_correct f
  exact ⟨fun h => ⟨shape,split_empty shape,(same.mp h).2⟩,fun h => same.mpr ⟨h.1,h.2.2⟩⟩

abbrev NoLearnedInput := {f : CNF Nat // DistinctThree f ∧ splitBoard f = ([],[])}

def encNoLearned : NoLearnedInput ↪ List Bool :=
  (Function.Embedding.subtype (fun f : CNF Nat => DistinctThree f ∧ splitBoard f = ([],[]))).trans encCNF

theorem P_eq_NP_of_noLearned_solver (solver : NoLearnedInput → Bool)
    (time : ComputableInPolyTime solver encNoLearned encBool)
    (correct : ∀ f,solver f = true ↔ f.val.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let target (f : CNF Nat) : NoLearnedInput :=
    ⟨SupportBlindReduction.reduceThreeSAT f,SupportBlindReduction.reduceThreeSAT_shape f,
      split_empty (SupportBlindReduction.reduceThreeSAT_shape f)⟩
  have runtime : ComputableInPolyTime target encCNF encNoLearned :=
    SupportBlindReduction.reduceThreeSAT_poly.of_enc_eq (fun _ => rfl)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ target) (time.comp runtime) _ enc
  intro f
  refine (correct (target f)).trans ?_
  exact (and_iff_right (SupportBlindReduction.reduceThreeSAT_shape f)).symm.trans
    (SupportBlindReduction.reduceThreeSAT_correct f).symm

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.DistinctSupport


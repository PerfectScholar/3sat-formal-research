import ResidualAnchoredChainSource
import ResidualSeedDomainClauseClosureNative

/-! Decide the whole chain by one shared binary normalization, with no subset search. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open ImplicationCover (base base_width falsifiable falsifiable_exact)

set_option maxHeartbeats 850000

theorem stage_binary_of_equivalents {f : CNF Nat}
    (small : ∀ r ∈ f, ∃ s : Clause Nat,s.length ≤ 2 ∧ Equivalent (base f) r s) :
    narrow (stage f) = true := by
  by_cases input : narrow f
  · simp [stage,input]
  · apply (narrow_exact _).mpr
    intro r seen
    rw [stage,ite_eq_right input] at seen
    obtain ⟨s,used,retained⟩ := List.mem_filterMap.mp seen
    unfold reduceRow at retained
    split at retained
    · rename_i short
      exact (Option.some.inj retained) ▸ short
    · split at retained
      · rename_i canFail
        obtain ⟨t,width,equiv⟩ := small s used
        rw [← Option.some.inj retained]
        exact (minimum_length (base_width f) canFail equiv).trans width
      · contradiction

theorem stage_binary_iff (f : CNF Nat) :
    narrow (stage f) = true ↔
      ∀ r ∈ f, ∃ s : Clause Nat,s.length ≤ 2 ∧ Equivalent (base f) r s := by
  refine ⟨?_,stage_binary_of_equivalents⟩
  intro result r used
  by_cases small : r.length ≤ 2
  · exact ⟨r,small,fun _ _ => rfl⟩
  have input : ¬ narrow f := fun initial => small ((narrow_exact _).mp initial r used)
  let o := GuardImplicationTable.build (base f)
  cases test : falsifiable o r with
  | true =>
    have kept : minimum o r ∈ stage f := by
      rw [stage,ite_eq_right input]
      exact List.mem_filterMap.mpr ⟨r,used,by simp [reduceRow,small,o,test]⟩
    exact ⟨minimum o r,(narrow_exact _).mp result _ kept,minimum_equivalent (base_width f) r⟩
  | false =>
    refine ⟨[(0,false),(0,true)],by decide,fun a yes => ?_⟩
    have valid : r.eval a = true := by
      apply Bool.eq_true_of_not_eq_false
      intro absent
      have openClause := (falsifiable_exact (base_width f) r).mpr ⟨a,yes,absent⟩
      exact Bool.false_ne_true (test.symm.trans openClause)
    rw [valid]
    cases h : a 0 <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,h]

def resolveOnce (f : CNF Nat) : Option Bool :=
  let short := stage f
  if narrow short then some (TwoSAT.solve short) else none

theorem resolveOnce_exact {f : CNF Nat} {b : Bool} (hit : resolveOnce f = some b) :
    b = true ↔ f.Satisfiable := by
  change (if narrow (stage f) then some (TwoSAT.solve (stage f)) else none) = some b at hit
  split at hit
  · rename_i shape
    have test := Option.some.inj hit
    rw [← test,TwoSAT.solve_eq_true_iff,and_iff_right ((narrow_exact _).mp shape)]
    simp [CNF.Satisfiable,stage_model]
  · contradiction

theorem resolveOnce_poly : ComputableInPolyTime resolveOnce encCNF (encOption encBool) := by
  have ready : ComputableInPolyTime narrow encCNF encBool := computableInPolyTime_all_length_le 2
  exact (ready.ite ((optionSome encBool).comp TwoSAT.computableInPolyTime_solve) (const none)).comp stage_poly

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum

namespace CanonicalResidual.LinearTwoPinMinimum.AnchoredChain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover (base)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences (wideRows)
open SevenBinary (firstUnit firstUnit_poly unit_unique)

set_option maxHeartbeats 900000

def afterUnit (run : CNF Nat → Option Bool) (p : CNF Nat × Row) : Option Bool :=
  let g := p.1.restrictList p.2
  (firstUnit g).elim none (fun r => run (g.restrictList [r.headD (0,false)]))

def resolveAfterUnit : CNF Nat × Row → Option Bool := afterUnit ClauseMinimum.resolveOnce

private theorem restrict_unit_sat {f : CNF Nat} {l : Literal Nat} (used : [l] ∈ f) :
    (f.restrict l.1 l.2).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨Function.update a l.1 l.2,by rwa [← CNF.eval_restrict]⟩
  · rintro ⟨a,yes⟩
    have fixes : a l.1 = l.2 := by
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using (CNF.eval_eq_true_iff ..).mp yes [l] used
    have changeA : Function.update a l.1 l.2 = a := by rw [← fixes,Function.update_eq_self]
    exact ⟨a,by rwa [CNF.eval_restrict,changeA]⟩

theorem afterUnit_exact {run : CNF Nat → Option Bool}
    (correct : ∀ {g : CNF Nat} {b : Bool}, run g = some b → (b = true ↔ g.Satisfiable))
    {f : CNF Nat} {ps : Row} {b : Bool} (hit : afterUnit run (f,ps) = some b) :
    b = true ↔ (f.restrictList ps).Satisfiable := by
  let g := f.restrictList ps
  cases chosen : firstUnit g with
  | none => simp [afterUnit,g,chosen] at hit
  | some r =>
    have inside := List.mem_of_find?_eq_some chosen
    have one := List.find?_some (p := fun t : Row => t.length == 1) chosen
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp one)
    have h : run (g.restrict l.1 l.2) = some b := by
      simpa [afterUnit,g,chosen] using hit
    exact (correct h).trans (restrict_unit_sat inside)

theorem resolveAfterUnit_exact {f : CNF Nat} {ps : Row} {b : Bool}
    (hit : resolveAfterUnit (f,ps) = some b) : b = true ↔ (f.restrictList ps).Satisfiable :=
  afterUnit_exact (fun h => ClauseMinimum.resolveOnce_exact h) hit

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool

attribute [local irreducible] firstUnit ComputableInPolyTime in
theorem afterUnit_poly {run : CNF Nat → Option Bool}
    (time : ComputableInPolyTime run C (encOption B)) :
    ComputableInPolyTime (afterUnit run) (encPair C R) (encOption B) := by
  let head : ComputableInPolyTime (fun p : CNF Nat × Row => p.2.headD (0,false)) (encPair C R) L :=
    (headD (encA := L) (0,false)).comp (snd C R)
  let data : ComputableInPolyTime (fun p : CNF Nat × Row => (p.1,[p.2.headD (0,false)]))
      (encPair C R) (encPair C R) := (fst C R).prod (cons' head (const []))
  have follow : ComputableInPolyTime (fun p : CNF Nat × Row =>
      run (p.1.restrictList [p.2.headD (0,false)])) (encPair C R) (encOption B) :=
    time.comp (SemanticSupport.FloodClosure.restrictList_poly.comp data)
  have combined := optionElimWithInput
    (body := fun (g : CNF Nat) r => run (g.restrictList [r.headD (0,false)]))
    firstUnit_poly (const none) follow
  exact combined.comp SemanticSupport.FloodClosure.restrictList_poly

theorem resolveAfterUnit_poly : ComputableInPolyTime resolveAfterUnit (encPair C R) (encOption B) :=
  afterUnit_poly ClauseMinimum.resolveOnce_poly

theorem selection_reduces_once {n : Nat} {s : CNF Nat} (sub : s ⊆ wide n) :
    ClauseMinimum.narrow (ClauseMinimum.stage (binary n ++ s)) = true := by
  have baseEq : base (binary n ++ s) = binary n := by
    have keep : (binary n).filter (fun r => decide (r.length ≤ 2)) = binary n :=
      List.filter_eq_self.mpr (fun _ used => decide_eq_true (binary_width used).le)
    have drop : s.filter (fun r => decide (r.length ≤ 2)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r used
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (sub used)
      simp [payload_length]
    change ((binary n ++ s).filter (fun r => decide (r.length ≤ 2))) = _
    rw [List.filter_append,keep,drop,List.append_nil]
  apply ClauseMinimum.stage_binary_of_equivalents
  intro r used
  rcases List.mem_append.mp used with hr | hr
  · exact ⟨r,(binary_width hr).le,fun _ _ => rfl⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (sub hr)
    refine ⟨projected n i,?_,?_⟩
    · unfold projected
      split <;> simp_all
      split <;> simp
    · intro a model
      rw [baseEq] at model
      exact payload_eval (List.mem_range.mp hi) model

theorem selected_resolve_once {n : Nat} {s : CNF Nat} (sub : s ⊆ wide n) :
    ∃ b : Bool, ClauseMinimum.resolveOnce (binary n ++ s) = some b ∧
      (b = true ↔ ∃ k < n+2,payload n k ∉ s) := by
  let b := TwoSAT.solve (ClauseMinimum.stage (binary n ++ s))
  have yes : ClauseMinimum.resolveOnce (binary n ++ s) = some b := by
    simp [ClauseMinimum.resolveOnce,b,selection_reduces_once sub]
  exact ⟨b,yes,(ClauseMinimum.resolveOnce_exact yes).trans (selected_sat_iff_missing sub)⟩

theorem chain_decides_once (n : Nat) : resolveAfterUnit (input n,pairPins) = some false := by
  let g := (input n).restrictList pairPins
  have finds : firstUnit g = some [(2,true)] := by
    cases selected : firstUnit g with
    | none =>
      have denied := List.find?_eq_none.mp selected [(2,true)] (pinned_unit n)
      simp at denied
    | some r =>
      have present := List.mem_of_find?_eq_some selected
      have one := List.find?_some (p := fun t : Row => t.length == 1) selected
      obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp one)
      have same := unit_unique (input_linear n) present (pinned_unit n)
      subst l
      rfl
  have restrictEq : g.restrict 2 true = residual n := full_restrict n
  have no := residual_unsat n
  have decision : ClauseMinimum.resolveOnce (residual n) = some false := by
    obtain ⟨b,answer,_⟩ := selected_resolve_once ((fun _ h => h) : wide n ⊆ wide n)
    have unsat : b = false := Bool.eq_false_iff.mpr fun yes =>
      no ((ClauseMinimum.resolveOnce_exact answer).mp yes)
    simpa only [residual,unsat] using answer
  change ((firstUnit g).elim none
    (fun r => ClauseMinimum.resolveOnce (g.restrictList [r.headD (0,false)]))) = some false
  simpa [finds,CNF.restrictList_cons,CNF.restrictList_nil,restrictEq] using decision

theorem pairs_miss {n : Nat} (someEdge : 0 < n) :
    SevenBinary.Anchors.PairProbe.blocked (residual n) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have conflict := (SevenBinary.Anchors.PairProbe.blocked_exact (residual n)).mp yes
  rw [SevenBinary.Anchors.PairProbe.Conflicts,(residual_parts n).1,(residual_parts n).2] at conflict
  rcases conflict with baseNo | ⟨r,hr,s,hs,pairNo⟩
  · exact baseNo ⟨cut 0,binary_cut n 0⟩
  · apply pairNo
    apply short_subsets_open (s := [r,s])
    · intro t ht
      rcases List.mem_pair.mp ht with rfl | rfl <;> assumption
    · simp
      omega

end CanonicalResidual.LinearTwoPinMinimum.AnchoredChain

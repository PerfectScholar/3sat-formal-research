import ResidualAffineConditionedPackets
import ResidualTernaryAffineHullSaturationNative

namespace CanonicalResidual.PinSummary.ExteriorScope.AffinePairClosurePackets

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open GuardedCoreProjection (Projects)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffinePairPackets (Models)
open AffineConditionedPackets (System Source projectTo project_to_exact taut taut_exact raw_projection_exact)
open GuardComponents (Block Query)
open PrivatePivotBinaryInterface (raw blocks inside_kept)
open BinaryComponentInterface (inside)
open TwoNameComponentQuotient (Names)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover
  (pairs_mem)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull
  (namesFor pairSummary_complete pairSummary_preserves strengthen_contains)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
  (close close_refines close_exact close_dominates_one_pass close_greatest Stable plan summaries)

set_option maxHeartbeats 1600000
set_option maxRecDepth 15500

def check (s : Source) : Bool := s.2.all (taut s.1)

theorem check_exact (s : Source) :
    check s = true ↔ ∀ a : Assignment,s.1.Holds a → s.2.eval a = true := by
  simp only [check,List.all_eq_true,taut_exact,CNF.eval_eq_true_iff]
  constructor
  · exact fun every a base r used => every r used a base
  · exact fun all r used a base => all a base r used

def certify (s : Source) : Option System :=
  if check s then some s.1 else
    let enriched := close s
    if check (enriched,s.2) then some enriched else none

theorem certify_exact {s : Source} {F : System} (hit : certify s = some F) (a : Assignment) :
    F.Holds a ↔ s.1.Holds a ∧ s.2.eval a = true := by
  unfold certify at hit
  split at hit
  · rename_i yes
    obtain rfl := (Option.some.inj hit).symm
    exact ⟨fun on => ⟨on,(check_exact ..).mp yes a on⟩,And.left⟩
  · dsimp only at hit
    split at hit
    · rename_i yes
      obtain rfl := (Option.some.inj hit).symm
      exact ⟨fun on => ⟨close_refines s a on,(check_exact (close s,s.2)).mp yes a on⟩,
        fun ⟨on,rows⟩ => (close_exact s a rows).mpr on⟩
    · contradiction

theorem certify_recognizes (s : Source) :
    (certify s).isSome = true ↔ ∀ a : Assignment,(close s).Holds a → s.2.eval a = true := by
  rw [← check_exact (close s,s.2)]
  cases h : check s with
  | true =>
    have strengthened : check (close s,s.2) = true :=
      (check_exact ..).mpr (fun a on => (check_exact s).mp h a (close_refines s a on))
    simp [certify,h,strengthened]
  | false =>
    cases finalCheck : check (close s,s.2) <;> simp [certify,h,finalCheck]

theorem close_forces_pair {s : Source} {r t : Clause Nat} (hr : r ∈ s.2) (ht : t ∈ s.2)
    {e : AffineEquation Nat} (scope : e.vars ⊆ namesFor s)
    (law : ∀ a : Assignment,s.1.Holds a → r.eval a = true → t.eval a = true → e.Holds a)
    {a : Assignment} (on : (close s).Holds a) : e.Holds a := by
  have pair := strengthen_contains (close_dominates_one_pass s a on) hr ht
  exact ((pairSummary_complete (namesFor s) (s.1,(r,t)) e scope).mpr law) a pair

def HasAffineMate (s : Source) (r : Clause Nat) : Prop :=
  ∃ t ∈ s.2,∃ H : System,(∀ e ∈ H,e.vars ⊆ namesFor s) ∧
    ∀ a : Assignment,s.1.Holds a → (H.Holds a ↔ r.eval a = true ∧ t.eval a = true)

theorem joint_pairs_suffice (s : Source) (covered : ∀ r ∈ s.2,HasAffineMate s r) :
    (certify s).isSome = true := by
  apply (certify_recognizes s).mpr
  intro a base
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨t,ht,H,scope,equiv⟩ := covered r hr
  have on : H.Holds a := fun e he =>
    close_forces_pair hr ht (scope e he)
      (fun x board left right => ((equiv x board).mpr ⟨left,right⟩) e he) base
  exact ((equiv a (close_refines s a base)).mp on).1

def PairSpans (s : Source) : Prop :=
  ∀ r ∈ s.2,∀ t ∈ s.2,∀ a : Assignment,s.1.Holds a →
    ∃ x y z : Assignment,
      (∀ b ∈ [x,y,z],s.1.Holds b ∧ r.eval b = true ∧ t.eval b = true) ∧
      (fun v => x v + y v + z v) = a

theorem closed_eq_of_pair_spans {s : Source} (spans : PairSpans s) (a : Assignment) :
    (close s).Holds a ↔ s.1.Holds a := by
  have stable : Stable (plan s) s.1 := by
    intro b on e used
    obtain ⟨⟨r,t⟩,paired,he⟩ := List.mem_flatMap.mp used
    obtain ⟨hr,ht⟩ := pairs_mem.mp paired
    obtain ⟨x,y,z,witness,rfl⟩ := spans r hr t ht b on
    have each (a : Assignment) (ha : a ∈ [x,y,z]) : e.Holds a := by
      obtain ⟨outer,onR,onT⟩ := witness a ha
      exact pairSummary_preserves _ (s.1,(r,t)) outer onR onT e he
    have hx : AffineSystem.Holds [e] x := by simpa [AffineSystem.Holds] using each x (by simp)
    have hy : AffineSystem.Holds [e] y := by simpa [AffineSystem.Holds] using each y (by simp)
    have hz : AffineSystem.Holds [e] z := by simpa [AffineSystem.Holds] using each z (by simp)
    exact AffineWidthTwo.mix3 hx hy hz e List.mem_cons_self
  exact ⟨close_refines s a,close_greatest s s.1 (fun _ => id) stable a⟩

theorem certify_none_of_pair_spans {s : Source} (spans : PairSpans s)
    {a : Assignment} (on : s.1.Holds a) (bad : s.2.eval a = false) : certify s = none := by
  cases h : certify s with
  | none => rfl
  | some F =>
    have yes : (certify s).isSome = true := by simp [h]
    have passes := (certify_recognizes s).mp yes a ((closed_eq_of_pair_spans spans _).mpr on)
    exact Bool.noConfusion (bad.symm.trans passes)

def affine (b : Block) : Option System :=
  (certify (AffineCoordinatePackets.board (raw b),raw b)).map (projectTo (inside b))

theorem affine_exact {b : Block} {F : System} (hit : affine b = some F) (a : Assignment) :
    F.Holds a ↔ Projects (raw b) (inside b) a := by
  obtain ⟨G,build,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [project_to_exact]
  constructor
  · rintro ⟨w,on,agree⟩
    exact ⟨w,((certify_exact build w).mp on).2,agree⟩
  · rintro ⟨w,yes,agree⟩
    exact ⟨w,(certify_exact build w).mpr ⟨AffineCoordinatePackets.board_sound yes,yes⟩,agree⟩

theorem affine_ready {b : Block} (models : ∀ a : Assignment,
    (close (AffineCoordinatePackets.board (raw b),raw b)).Holds a → (raw b).eval a = true) :
    (affine b).isSome = true := by
  obtain ⟨F,h⟩ := Option.isSome_iff_exists.mp ((certify_recognizes _).mpr models)
  simp [affine,h]

def report (b : Block) : Option State :=
  ((affine b).map (fun F => ((F,[]) : State))).orElse (fun _ => AffineConditionedPackets.report b)

theorem report_exact {q : Query} {b : Block} {out : State} (used : b ∈ blocks q)
    (hit : report b = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧
    (∀ x,Models out x → ∃ a,GuardComponents.accepts b x a) ∧
    (∀ x a,GuardComponents.accepts b x a → Models out (blend q.2 x a)) := by
  cases h : affine b with
  | none => exact AffineConditionedPackets.report_exact used (by simpa [report,h] using hit)
  | some H =>
    have eq : (H,[]) = out := by simpa [report,h] using hit
    subst out
    have exact_ (x : Assignment) := (affine_exact h x).trans (raw_projection_exact used x)
    refine ⟨by simp,fun x good => (exact_ x).mp good.1,?_⟩
    intro x a onset
    refine ⟨(exact_ _).mpr ⟨a,?_⟩,by simp⟩
    exact (BinaryComponentInterface.accepts_inside_congr
      (fun v hv => by simp [blend,inside_kept used hv])).mpr onset

def prepare (q : Query) : Option State := AffinePairPackets.merge ((blocks q).map report)

theorem prepare_exact {q : Query} {out : State} (hit : prepare q = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧ (Satisfiable out ↔ q.1.Satisfiable) :=
  AffinePairPackets.merge_exact hit (fun _ used _ => report_exact used)

theorem prepare_affine {q : Query} (all : ∀ b ∈ blocks q,∃ G,report b = some (G,[])) :
    ∃ F,prepare q = some (F,[]) := by
  have taken : ((blocks q).map report).all Option.isSome = true := by
    simp only [List.all_eq_true,List.forall_mem_map]
    intro b used
    obtain ⟨_,got⟩ := all b used
    simp [got]
  let ys := (blocks q).map fun b => (report b).getD ([],[])
  have empty : ys.flatMap Prod.snd = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro v hv
    obtain ⟨b,used,rfl⟩ := List.mem_map.mp hv
    obtain ⟨F,h⟩ := all b used
    simp [h]
  refine ⟨(ys.flatMap Prod.fst).dedup,?_⟩
  simp only [prepare,AffinePairPackets.merge,taken,ite_true,List.map_map,Function.comp_def]
  change some ((ys.flatMap Prod.fst).dedup,(ys.flatMap Prod.snd).dedup) =
    some ((ys.flatMap Prod.fst).dedup,[])
  simp [empty]

def decideCut (q : Query) : Option Bool := (prepare q).bind AffinePairPackets.finish

theorem cut_exact {q : Query} {answer : Bool} (hit : decideCut q = some answer) :
    answer = true ↔ q.1.Satisfiable := by
  obtain ⟨out,built,decided⟩ := Option.bind_eq_some_iff.mp hit
  exact (AffinePairPackets.finish_exact decided).trans (prepare_exact built).2

theorem cut_affine_ready {q : Query} (all : ∀ b ∈ blocks q,∃ G,report b = some (G,[])) :
    (decideCut q).isSome = true := by
  obtain ⟨F,h⟩ := prepare_affine all
  simp [decideCut,h,AffinePairPackets.finish]

def locate (f : CNF Nat) : Option Bool :=
  (CoveredPairClosure.candidates f).findSome? (fun s => decideCut (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (locate f).orElse (fun _ => AffineConditionedPackets.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact AffineConditionedPackets.solve_with_exact (by simpa [solveWith,h] using hit)
  | some c =>
    obtain ⟨_,s,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have eq : c = b := by simpa [solveWith,h] using hit
    exact eq ▸ cut_exact ans

theorem solve_with_admits {cap : Nat} {f : CNF Nat} {s : Names} {b : Bool}
    (used : s ∈ CoveredPairClosure.candidates f) (got : decideCut (f,s) = some b) :
    solveWith cap f = some b := by
  cases h : locate f with
  | none =>
    have bad := (List.findSome?_eq_none_iff.mp h) s used
    rw [got] at bad
    contradiction
  | some c =>
    obtain ⟨_,t,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact ans).trans (cut_exact got).symm)
    simp [solveWith,h,same]

theorem extends_conditioned {cap : Nat} {f : CNF Nat} {b : Bool}
    (got : AffineConditionedPackets.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate f with
  | none => simpa [solveWith,h] using got
  | some c =>
    obtain ⟨_,t,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact ans).trans (AffineConditionedPackets.solve_with_exact got).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.AffinePairClosurePackets

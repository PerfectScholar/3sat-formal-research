import ResidualAffineImplicationPackets
import ResidualScopeGuardPrivateNative

namespace CanonicalResidual.PinSummary.ExteriorScope.RelativeBinaryClosurePackets

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open AffineConditionedPackets (System Source taut taut_exact)
open AffineClauseLearning (compatible compatible_exact)
open AffineClauseVolume (deny deny_exact Satisfiable)
open AffineRelativeBasis (holds_append)
open GuardedCoreProjection (Projects)
open GuardComponents (Block Query)
open PrivatePivotBinaryInterface (raw blocks inside_kept)
open BinaryComponentInterface (inside)
open TwoNameComponentQuotient (Names)
open AffineAbsorption (State)
open AffinePairPackets (Models)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover
  (pairs pairs_mem)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
  (scopeNames scopeNames_mem)

set_option maxHeartbeats 2350000
set_option maxRecDepth 18000

abbrev ClausePair := Clause Nat × Clause Nat
abbrev Plan := Source × CNF Nat

def pool (s : Source) : CNF Nat := BinaryCoreSummary.catalog (scopeNames s)

def plan (s : Source) : Plan := (s,pool s)

theorem pool_count (s : Source) :
    (pool s).length = 1 + 2 * (scopeNames s).length + 4 * (scopeNames s).length^2 :=
  BinaryCoreSummary.catalog_length _

def follows (G : System) (p : ClausePair) (c : Clause Nat) : Bool :=
  !compatible (deny c ++ G,p)

def PairForces (G : System) (p : ClausePair) (c : Clause Nat) : Prop :=
  ∀ a : Assignment,G.Holds a → p.1.eval a = true → p.2.eval a = true → c.eval a = true

theorem follows_exact (G : System) (p : ClausePair) (c : Clause Nat) :
    follows G p c = true ↔ PairForces G p c := by
  simp only [follows,Bool.not_eq_true',Bool.eq_false_iff,PairForces]
  constructor
  · intro no a base r t
    apply Bool.eq_true_of_not_eq_false
    intro off
    exact no ((compatible_exact _ p.1 p.2).mpr ⟨a,(holds_append ..).mpr ⟨(deny_exact ..).mpr off,base⟩,r,t⟩)
  · intro forces conflict
    obtain ⟨a,on,r,t⟩ := (compatible_exact _ p.1 p.2).mp conflict
    obtain ⟨bad,base⟩ := (holds_append ..).mp on
    exact Bool.noConfusion (((deny_exact ..).mp bad).symm.trans (forces a base r t))

def proposes (G : System) (qs : List ClausePair) (c : Clause Nat) : Bool :=
  taut G c || qs.any (fun p => follows G p c)

theorem proposes_exact (G : System) (qs : List ClausePair) (c : Clause Nat) :
    proposes G qs c = true ↔
      (∀ a : Assignment,G.Holds a → c.eval a = true) ∨ ∃ p ∈ qs,PairForces G p c := by
  simp only [proposes,Bool.or_eq_true_iff,List.any_eq_true,taut_exact,follows_exact]

def step (p : Plan) (old : CNF Nat) : CNF Nat :=
  let available := pairs (p.1.2 ++ old)
  p.2.filter (fun c => old.contains c || proposes p.1.1 available c)

theorem step_spec {p : Plan} {old : CNF Nat} {c : Clause Nat} :
    c ∈ step p old ↔ c ∈ p.2 ∧
      (c ∈ old ∨ (∀ a : Assignment,p.1.1.Holds a → c.eval a = true) ∨
        ∃ r ∈ p.1.2 ++ old,∃ t ∈ p.1.2 ++ old,PairForces p.1.1 (r,t) c) := by
  simp only [step,List.mem_filter,Bool.or_eq_true_iff,List.contains_iff_mem,proposes_exact]
  constructor
  · rintro ⟨ready,found | tautological | ⟨⟨r,t⟩,used,law⟩⟩
    · exact ⟨ready,.inl found⟩
    · exact ⟨ready,.inr (.inl tautological)⟩
    · obtain ⟨hr,ht⟩ := pairs_mem.mp used
      exact ⟨ready,.inr (.inr ⟨r,hr,t,ht,law⟩)⟩
  · rintro ⟨ready,found | tautological | ⟨r,hr,t,ht,law⟩⟩
    · exact ⟨ready,.inl found⟩
    · exact ⟨ready,.inr (.inl tautological)⟩
    · exact ⟨ready,.inr (.inr ⟨(r,t),pairs_mem.mpr ⟨hr,ht⟩,law⟩)⟩

theorem step_sublist (p : Plan) (old : CNF Nat) : (step p old).Sublist p.2 := List.filter_sublist

theorem step_keeps (p : Plan) {old : CNF Nat} (inside : old.Sublist p.2) :
    old.Sublist (step p old) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨old,inside,(List.filter_eq_self.mpr ?_).symm⟩
  intro c used
  exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr used))

theorem step_sound {p : Plan} {old : CNF Nat} {a : Assignment}
    (base : p.1.1.Holds a) (sat : p.1.2.eval a = true) (established : old.eval a = true) :
    (step p old).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  have all : (p.1.2 ++ old).eval a = true := by simp [CNF.eval_append,sat,established]
  rcases (step_spec.mp used).2 with prior | common | ⟨r,hr,t,ht,law⟩
  · exact (CNF.eval_eq_true_iff ..).mp established c prior
  · exact common a base
  · exact law a base ((CNF.eval_eq_true_iff ..).mp all r hr) ((CNF.eval_eq_true_iff ..).mp all t ht)

def rounds (s : Source) (n : Nat) : CNF Nat := (step (plan s))^[n] []

def close (s : Source) : CNF Nat := rounds s (pool s).length

theorem rounds_sublist (s : Source) (n : Nat) : (rounds s n).Sublist (pool s) := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    unfold rounds
    rw [Function.iterate_succ_apply']
    exact step_sublist ..

theorem rounds_sound {s : Source} {a : Assignment}
    (base : s.1.Holds a) (sat : s.2.eval a = true) (n : Nat) : (rounds s n).eval a = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold rounds
    rw [Function.iterate_succ_apply']
    exact step_sound base sat ih

theorem close_fixed (s : Source) : step (plan s) (close s) = close s := by
  have reaches (n : Nat) (old : CNF Nat) (inside : old.Sublist (pool s))
      (room : (pool s).length ≤ old.length+n) :
      step (plan s) ((step (plan s))^[n] old) = ((step (plan s))^[n] old) := by
    induction n generalizing old with
    | zero =>
      change step (plan s) old = old
      have keep := step_keeps (plan s) inside
      have bound : (step (plan s) old).length ≤ (pool s).length :=
        (step_sublist (plan s) old).length_le
      have grows := keep.length_le
      exact (keep.eq_of_length (by omega)).symm
    | succ n ih =>
      by_cases fixed : step (plan s) old = old
      · rwa [Function.iterate_fixed fixed]
      · have keep := step_keeps (plan s) inside
        have rise : old.length < (step (plan s) old).length :=
          Nat.lt_of_le_of_ne keep.length_le (fun same => fixed (keep.eq_of_length same).symm)
        rw [Function.iterate_succ_apply]
        exact ih _ (step_sublist ..) (by omega)
  exact reaches _ [] (List.nil_sublist _) (by simp)

theorem close_width (s : Source) : ∀ c ∈ close s,c.length ≤ 2 :=
  fun c hc => ((BinaryCoreSummary.catalog_spec _ c).mp ((rounds_sublist s _).subset hc)).1

theorem close_adds {s : Source} {c r t : Clause Nat} (ready : c ∈ pool s)
    (hr : r ∈ s.2 ++ close s) (ht : t ∈ s.2 ++ close s) (law : PairForces s.1 (r,t) c) :
    c ∈ close s := by
  rw [← close_fixed s]
  exact step_spec.mpr ⟨ready,.inr (.inr ⟨r,hr,t,ht,law⟩)⟩

theorem pool_of_source_subclause {s : Source} {c r : Clause Nat}
    (hr : r ∈ s.2) (width : c.length ≤ 2) (inside : c ⊆ r) : c ∈ pool s := by
  apply (BinaryCoreSummary.catalog_spec _ _).mpr
  refine ⟨width,fun l hl => (scopeNames_mem s l.1).mpr ?_⟩
  exact List.mem_append_right _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,inside hl⟩))

theorem first_round_pair {s : Source} {c r t : Clause Nat} (ready : c ∈ pool s)
    (hr : r ∈ s.2) (ht : t ∈ s.2) (law : PairForces s.1 (r,t) c) : c ∈ rounds s 1 := by
  change c ∈ step (plan s) []
  exact step_spec.mpr ⟨ready,.inr (.inr ⟨r,List.mem_append_left _ hr,t,List.mem_append_left _ ht,law⟩)⟩

theorem short_frame_in_first_round (s : Source) :
    AffineImplicationPackets.shortFrame s ⊆ rounds s 1 := by
  intro c used
  obtain ⟨width,r,hr,part,law⟩ := (AffineImplicationPackets.short_frame_exact s c).mp used
  exact first_round_pair (pool_of_source_subclause hr width part) hr hr
    (fun a base yes _ => (law a base).trans yes)

theorem eliminate_guard (G : System) (c : Clause Nat) (v : Nat) :
    PairForces G (c ++ [(v,false)],c ++ [(v,true)]) c := by
  intro a _ left right
  by_contra denied
  have sign (b : Bool) (yes : (c ++ [(v,b)]).eval a = true) : a v = b := by
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    rcases List.mem_append.mp hl with old | added
    · exact (denied ((Clause.eval_eq_true_iff ..).mpr ⟨l,old,hit⟩)).elim
    · obtain rfl := List.mem_singleton.mp added
      exact hit
  exact Bool.noConfusion ((sign false left).symm.trans (sign true right))

theorem guarded_binary_family_in_first_round {s : Source} {g : CNF Nat}
    (thin : ∀ c ∈ g,c.length ≤ 2)
    (guarded : ∀ c ∈ g,∃ v,c ++ [(v,false)] ∈ s.2 ∧ c ++ [(v,true)] ∈ s.2) :
    g ⊆ rounds s 1 := by
  intro c used
  obtain ⟨v,left,right⟩ := guarded c used
  exact first_round_pair (pool_of_source_subclause left (thin c used) (List.subset_append_left _ _))
    left right (eliminate_guard s.1 c v)

inductive Derivable (s : Source) : Clause Nat → Prop
  | original {c} (used : c ∈ s.2) : Derivable s c
  | board {c} (listed : c ∈ pool s)
      (law : ∀ a : Assignment,s.1.Holds a → c.eval a = true) : Derivable s c
  | pair {r t c} (listed : c ∈ pool s) (left : Derivable s r) (right : Derivable s t)
      (law : PairForces s.1 (r,t) c) : Derivable s c

theorem closure_complete {s : Source} {c : Clause Nat} (listed : c ∈ pool s)
    (derives : Derivable s c) : c ∈ close s := by
  induction derives with
  | original used =>
    exact close_adds listed (List.mem_append_left _ used) (List.mem_append_left _ used)
      (fun _ _ yes _ => yes)
  | board present law =>
    rw [← close_fixed s]
    exact step_spec.mpr ⟨present,.inr (.inl law)⟩
  | pair present left right law ihLeft ihRight =>
    have available (r : Clause Nat) (proof : Derivable s r)
        (ih : r ∈ pool s → r ∈ close s) : r ∈ s.2 ++ close s := by
      cases proof with
      | original used => exact List.mem_append_left _ used
      | board listed => exact List.mem_append_right _ (ih listed)
      | pair listed => exact List.mem_append_right _ (ih listed)
    exact close_adds present (available _ left ihLeft) (available _ right ihRight) law

theorem closure_characterized (s : Source) (c : Clause Nat) :
    c ∈ close s ↔ c ∈ pool s ∧ Derivable s c := by
  refine ⟨fun seen => ⟨(rounds_sublist s _).subset seen,?_⟩,fun ⟨ready,proof⟩ => closure_complete ready proof⟩
  have derive (n : Nat) {r : Clause Nat} (used : r ∈ rounds s n) : Derivable s r := by
    induction n generalizing r with
    | zero => exact (List.not_mem_nil used).elim
    | succ n ih =>
      have hit : r ∈ step (plan s) (rounds s n) := by
        simpa only [rounds,Function.iterate_succ_apply'] using used
      obtain ⟨ready,current | fromBoard | ⟨l,hl,t,ht,law⟩⟩ := step_spec.mp hit
      · exact ih current
      · exact .board ready fromBoard
      · have havePremise (k : Clause Nat) (member : k ∈ s.2 ++ rounds s n) : Derivable s k :=
          (List.mem_append.mp member).elim Derivable.original ih
        exact .pair ready (havePremise l hl) (havePremise t ht) law
  exact derive _ seen

def enrich (s : Source) : Source := (s.1,s.2 ++ close s)

theorem enrich_exact (s : Source) (a : Assignment) :
    (enrich s).1.Holds a ∧ (enrich s).2.eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true := by
  simp only [enrich,CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun ⟨base,model,_⟩ => ⟨base,model⟩,fun ⟨base,model⟩ => ⟨base,model,rounds_sound base model _⟩⟩

def certify (s : Source) : Option System := AffineImplicationPackets.certify (enrich s)

theorem certify_exact {s : Source} {G : System} (hit : certify s = some G) (a : Assignment) :
    G.Holds a ↔ s.1.Holds a ∧ s.2.eval a = true :=
  (AffineImplicationPackets.certify_exact hit a).trans (enrich_exact s a)

def affine (b : Block) : Option System :=
  (certify (AffineCoordinatePackets.board (raw b),raw b)).map (AffineConditionedPackets.projectTo (inside b))

theorem affine_exact {b : Block} {G : System} (hit : affine b = some G) (a : Assignment) :
    G.Holds a ↔ Projects (raw b) (inside b) a := by
  obtain ⟨F,build,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [AffineConditionedPackets.project_to_exact]
  constructor
  · rintro ⟨w,on,agree⟩
    exact ⟨w,((certify_exact build w).mp on).2,agree⟩
  · rintro ⟨w,yes,agree⟩
    exact ⟨w,(certify_exact build w).mpr ⟨AffineCoordinatePackets.board_sound yes,yes⟩,agree⟩

def report (b : Block) : Option State :=
  ((affine b).map (fun F => ((F,[]) : State))).orElse (fun _ => AffineImplicationPackets.report b)

theorem report_exact {q : Query} {b : Block} {out : State} (used : b ∈ blocks q)
    (hit : report b = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧
    (∀ x,Models out x → ∃ a,GuardComponents.accepts b x a) ∧
    (∀ x a,GuardComponents.accepts b x a → Models out (blend q.2 x a)) := by
  cases h : affine b with
  | none => exact AffineImplicationPackets.report_exact used (by simpa [report,h] using hit)
  | some H =>
    have eq : (H,[]) = out := by simpa [report,h] using hit
    subst out
    have exact_ (x : Assignment) := (affine_exact h x).trans (AffineConditionedPackets.raw_projection_exact used x)
    refine ⟨by simp,fun x good => (exact_ x).mp good.1,?_⟩
    intro x a onset
    refine ⟨(exact_ _).mpr ⟨a,?_⟩,by simp⟩
    exact (BinaryComponentInterface.accepts_inside_congr
      (fun v hv => by simp [blend,inside_kept used hv])).mpr onset

def prepare (q : Query) : Option State := AffinePairPackets.merge ((blocks q).map report)

theorem prepare_exact {q : Query} {out : State} (hit : prepare q = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧ (Satisfiable out ↔ q.1.Satisfiable) :=
  AffinePairPackets.merge_exact hit (fun _ used _ => report_exact used)

def decideCut (q : Query) : Option Bool := (prepare q).bind AffinePairPackets.finish

theorem cut_exact {q : Query} {answer : Bool} (hit : decideCut q = some answer) :
    answer = true ↔ q.1.Satisfiable := by
  obtain ⟨out,built,decided⟩ := Option.bind_eq_some_iff.mp hit
  exact (AffinePairPackets.finish_exact decided).trans (prepare_exact built).2

def locate (f : CNF Nat) : Option Bool :=
  (CoveredPairClosure.candidates f).findSome? (fun s => decideCut (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (locate f).orElse (fun _ => AffineImplicationPackets.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact AffineImplicationPackets.solve_with_exact (by simpa [solveWith,h] using hit)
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

theorem extends_implication_packets {cap : Nat} {f : CNF Nat} {b : Bool}
    (got : AffineImplicationPackets.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate f with
  | none => simpa [solveWith,h] using got
  | some c =>
    obtain ⟨_,t,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact ans).trans (AffineImplicationPackets.solve_with_exact got).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.RelativeBinaryClosurePackets

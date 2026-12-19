import ResidualAffinePairClosurePackets
import ResidualAffineDenialFusionNative

namespace CanonicalResidual.PinSummary.ExteriorScope.AffineImplicationPackets

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open AffineConditionedPackets (System Source)
open GuardedCoreProjection (Projects)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffinePairPackets (Models)
open GuardComponents (Block Query)
open PrivatePivotBinaryInterface (raw blocks inside_kept)
open BinaryComponentInterface (inside)
open TwoNameComponentQuotient (Names)
open AffineRelativeBasis (holds_append select select_exact)
open AffineDenialFusion (containsDenial containsDenial_exact)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
  (Plan Scoped Bounded plan initial budget scopeNames_mem initial_exact initial_bounded append_select_bounded
    compacted_length_le summaries advance advance_exact advance_monotone advance_bounded advance_length_lt
    advance_preserves)

set_option maxHeartbeats 2800000
set_option maxRecDepth 17300

def candidates (r : Clause Nat) : CNF Nat :=
  [] :: (r.map (fun l => [l]) ++ r.flatMap (fun l => r.map (fun m => [l,m])))

theorem candidates_count (r : Clause Nat) :
    (candidates r).length = 1 + r.length + r.length*r.length := by
  simp [candidates]
  omega

theorem candidates_exact (r c : Clause Nat) :
    c ∈ candidates r ↔ c.length ≤ 2 ∧ c ⊆ r := by
  rcases c with _ | ⟨l,_ | ⟨m,_ | ⟨n,rest⟩⟩⟩ <;>
    simp [candidates,List.mem_flatMap,List.cons_subset]

def shortFrame (s : Source) : CNF Nat :=
  s.2.flatMap fun r => (candidates r).filter (fun c => containsDenial (s.1,(c,r)))

theorem short_frame_exact (s : Source) (c : Clause Nat) :
    c ∈ shortFrame s ↔ c.length ≤ 2 ∧ ∃ r ∈ s.2,c ⊆ r ∧
      ∀ a : Assignment,s.1.Holds a → c.eval a = r.eval a := by
  simp only [shortFrame,List.mem_flatMap,List.mem_filter,candidates_exact,containsDenial_exact]
  constructor
  · rintro ⟨r,hr,⟨width,subset⟩,forces⟩
    refine ⟨width,r,hr,subset,fun a on => ?_⟩
    by_cases live : c.eval a = true
    · obtain ⟨l,hl,lit⟩ := (Clause.eval_eq_true_iff ..).mp live
      rw [live,(Clause.eval_eq_true_iff ..).mpr ⟨l,subset hl,lit⟩]
    · have no := Bool.eq_false_of_not_eq_true live
      exact no.trans (forces a on no).symm
  · rintro ⟨width,r,hr,subset,law⟩
    exact ⟨r,hr,⟨width,subset⟩,fun a on off => (law a on).symm.trans off⟩

theorem short_frame_width (s : Source) : ∀ r ∈ shortFrame s,r.length ≤ 2 :=
  fun r hr => ((short_frame_exact s r).mp hr).1

theorem short_frame_scope (s : Source) : (shortFrame s).vars ⊆ s.2.vars := by
  intro v hv
  obtain ⟨c,hc,b,used⟩ := CNF.mem_vars.mp hv
  obtain ⟨_,r,hr,subset,_⟩ := (short_frame_exact s c).mp hc
  exact CNF.mem_vars.mpr ⟨r,hr,b,subset used⟩

theorem short_frame_sound {s : Source} {a : Assignment} (on : s.1.Holds a) (sat : s.2.eval a = true) :
    (shortFrame s).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨_,r,hr,_,eq⟩ := (short_frame_exact s c).mp used
  exact (eq a on).trans ((CNF.eval_eq_true_iff ..).mp sat r hr)

theorem short_frame_mono (f : CNF Nat) {G H : System}
    (nested : ∀ a : Assignment,G.Holds a → H.Holds a) :
    shortFrame (H,f) ⊆ shortFrame (G,f) := by
  intro c used
  obtain ⟨w,r,hr,source,law⟩ := (short_frame_exact (H,f) c).mp used
  exact (short_frame_exact (G,f) c).mpr ⟨w,r,hr,source,fun a on => law a (nested a on)⟩

def graph (s : Source) : System := AffineRows.project (AffineFrameConsequences.hull (shortFrame s)) []

theorem graph_exact (s : Source) (a : Assignment) :
    (graph s).Holds a ↔ (AffineFrameConsequences.hull (shortFrame s)).Holds a := by
  rw [graph,AffineRows.project_exact]
  constructor
  · rintro ⟨b,agree,model⟩
    have eq : b = a := funext (fun v => agree v List.not_mem_nil)
    exact eq ▸ model
  · exact fun model => ⟨a,fun _ _ => rfl,model⟩

theorem graph_entails (s : Source) (e : AffineEquation Nat) (scope : e.vars ⊆ (shortFrame s).vars) :
    (∀ a : Assignment,(graph s).Holds a → e.Holds a) ↔
      ∀ a : Assignment,(shortFrame s).eval a = true → e.Holds a := by
  simp only [graph_exact]
  exact AffineFrameConsequences.hull_entails_exact (short_frame_width s) e scope

theorem graph_sound {s : Source} {a : Assignment} (on : s.1.Holds a) (sat : s.2.eval a = true) :
    (graph s).Holds a := (graph_exact s a).mpr
  (AffineFrameConsequences.hull_holds (short_frame_width s) (short_frame_sound on sat))

theorem graph_scope (s : Source) : Scoped s.2.vars (graph s) := by
  intro e he
  have normalized := AffineRows.project_board (AffineFrameConsequences.hull (shortFrame s)) [] e he
  refine ⟨normalized.nodup (XORSAT.nodup_labels _),?_⟩
  intro v hv
  obtain ⟨r,used,visible⟩ := XORSAT.mem_labels.mp (normalized.subset hv)
  exact short_frame_scope s (AffineFrameConsequences.hull_scope _ used visible)

theorem graph_mono (f : CNF Nat) {G H : System}
    (nested : ∀ a : Assignment,G.Holds a → H.Holds a) (a : Assignment) (on : (graph (G,f)).Holds a) :
    (graph (H,f)).Holds a := by
  apply (graph_exact ..).mpr
  intro e used
  obtain ⟨width,scope,entails⟩ :=
    (AffineFrameConsequences.hull_iff (short_frame_width (H,f)) e).mp used
  have subset := short_frame_mono f nested
  have bigger : e.vars ⊆ (shortFrame (G,f)).vars := by
    intro v hv
    obtain ⟨r,hr,b,tok⟩ := CNF.mem_vars.mp (scope hv)
    exact CNF.mem_vars.mpr ⟨r,subset hr,b,tok⟩
  exact (graph_entails (G,f) e bigger).mpr (fun b model =>
    entails b ((CNF.eval_eq_true_iff ..).mpr
      (fun r used => (CNF.eval_eq_true_iff ..).mp model r (subset used)))) a on

def feed (p : Plan) (G : System) : System :=
  select G (graph (G,p.2)) ++ G

theorem feed_exact (p : Plan) (G : System) (a : Assignment) :
    (feed p G).Holds a ↔ G.Holds a ∧ (graph (G,p.2)).Holds a := by
  rw [feed,holds_append]
  exact ⟨fun ⟨learned,base⟩ => ⟨base,(select_exact G _ a base).mp learned⟩,
    fun ⟨base,all⟩ => ⟨(select_exact G _ a base).mpr all,base⟩⟩

def step (p : Plan) (G : System) : System := advance p (feed p G)

theorem step_refines (p : Plan) (G : System) (a : Assignment) (on : (step p G).Holds a) :
    G.Holds a := (feed_exact p G a).mp ((advance_exact p (feed p G) a).mp on).1 |>.1

theorem step_preserves {p : Plan} {G : System} {a : Assignment}
    (on : G.Holds a) (sat : p.2.eval a = true) : (step p G).Holds a :=
  advance_preserves ((feed_exact p G a).mpr ⟨on,graph_sound on sat⟩) sat

theorem step_mono (p : Plan) {G H : System}
    (nested : ∀ a : Assignment,G.Holds a → H.Holds a) (a : Assignment) (on : (step p G).Holds a) :
    (step p H).Holds a := by
  apply advance_monotone p (a := a) _ on
  intro b board
  obtain ⟨original,delta⟩ := (feed_exact p G b).mp board
  exact (feed_exact p H b).mpr ⟨nested b original,graph_mono p.2 nested b delta⟩

theorem step_bounded {s : Source} {G : System} (fits : Bounded (plan s) G) :
    Bounded (plan s) (step (plan s) G) := by
  apply advance_bounded
  apply append_select_bounded fits
  intro e seen
  obtain ⟨distinct,scope⟩ := graph_scope (G,s.2) e seen
  refine ⟨distinct,fun v used => (scopeNames_mem s v).mpr ?_⟩
  exact List.mem_append_right _ (CNF.mem_distinctVars.mpr (scope used))

theorem step_length_lt {p : Plan} {G : System} (changed : step p G ≠ G) :
    G.length < (step p G).length := by
  by_cases same : feed p G = G
  · have different : advance p G ≠ G := by simpa [step,same] using changed
    simpa [step,same] using advance_length_lt different
  · have more : 0 < (select G (graph (G,p.2))).length :=
      List.length_pos_iff.mpr (fun h => same (by simp [feed,h]))
    have pair : (feed p G).length ≤ (step p G).length := by
      simp only [step,advance,List.length_append]
      omega
    simp only [feed,List.length_append] at pair
    omega

theorem rounds_bounded (s : Source) (k : Nat) :
    Bounded (plan s) ((step (plan s))^[k] (initial s.1)) := by
  induction k with
  | zero => exact initial_bounded s
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_bounded ih

def close (s : Source) : System := (step (plan s))^[budget s] (initial s.1)

theorem close_fixed (s : Source) : step (plan s) (close s) = close s := by
  have reaches {G : System} (fits : Bounded (plan s) G) (k : Nat)
      (size : (plan s).1.length + 1 ≤ G.length + k) :
      step (plan s) ((step (plan s))^[k] G) = ((step (plan s))^[k] G) := by
    induction k generalizing G with
    | zero =>
      change step (plan s) G = G
      by_contra different
      have rise := step_length_lt different
      have next := step_bounded fits
      have cap := compacted_length_le next.1 next.2
      omega
    | succ k ih =>
      by_cases done : step (plan s) G = G
      · rwa [Function.iterate_fixed done]
      · rw [Function.iterate_succ_apply]
        have rise := step_length_lt done
        exact ih (step_bounded fits) (by omega)
  exact reaches (initial_bounded s) (budget s) (by unfold budget; omega)

theorem close_refines (s : Source) (a : Assignment) (on : (close s).Holds a) : s.1.Holds a := by
  have prior (n : Nat) (h : ((step (plan s))^[n] (initial s.1)).Holds a) : (initial s.1).Holds a := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at h
      exact ih (step_refines _ _ _ h)
  exact (initial_exact s.1 a).mp (prior (budget s) on)

theorem close_exact (s : Source) (a : Assignment) (sat : s.2.eval a = true) :
    (close s).Holds a ↔ s.1.Holds a := by
  refine ⟨close_refines s a,fun init => ?_⟩
  have later (n : Nat) : ((step (plan s))^[n] (initial s.1)).Holds a := by
    induction n with
    | zero => exact (initial_exact s.1 a).mpr init
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_preserves ih sat
  exact later (budget s)

def Stable (s : Source) (G : System) : Prop :=
  ∀ a : Assignment,G.Holds a → (graph (G,s.2)).Holds a ∧ (summaries (plan s) G).Holds a

theorem close_stable (s : Source) : Stable s (close s) := by
  intro a base
  have onStep : (step (plan s) (close s)).Holds a := by rwa [close_fixed]
  obtain ⟨graphBoard,_⟩ := (advance_exact ..).mp onStep
  have lag : ∀ b : Assignment,(feed (plan s) (close s)).Holds b → (close s).Holds b :=
    fun b hb => ((feed_exact ..).mp hb).1
  have pairs := ((advance_exact (plan s) (close s) a).mp (advance_monotone _ lag onStep)).2
  exact ⟨((feed_exact ..).mp graphBoard).2,pairs⟩

theorem close_greatest (s : Source) (G : System)
    (base : ∀ a : Assignment,G.Holds a → s.1.Holds a) (stable : Stable s G)
    (a : Assignment) (on : G.Holds a) : (close s).Holds a := by
  have inside : ∀ b : Assignment,G.Holds b → (feed (plan s) G).Holds b :=
    fun b hb => (feed_exact ..).mpr ⟨hb,(stable b hb).1⟩
  have onStep (b : Assignment) (hb : G.Holds b) : (step (plan s) G).Holds b :=
    advance_monotone _ inside ((advance_exact ..).mpr ⟨hb,(stable b hb).2⟩)
  have every (n : Nat) (b : Assignment) (hb : G.Holds b) :
      ((step (plan s))^[n] (initial s.1)).Holds b := by
    induction n generalizing b with
    | zero => exact (initial_exact s.1 b).mpr (base b hb)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_mono _ ih b (onStep b hb)
  exact every (budget s) a on

theorem close_forces_graph {s : Source} {e : AffineEquation Nat}
    (scope : e.vars ⊆ (shortFrame s).vars)
    (law : ∀ a : Assignment,(shortFrame s).eval a = true → e.Holds a)
    {a : Assignment} (on : (close s).Holds a) : e.Holds a := by
  apply (graph_entails s e scope).mpr law a
  exact graph_mono s.2 (close_refines s) a ((close_stable s a on).1)

theorem close_dominates_pairs (s : Source) (a : Assignment) (on : (close s).Holds a) :
    (CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.close s).Holds a :=
  CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.close_greatest
    s (close s) (close_refines s) (fun b hb => (close_stable s b hb).2) a on

def certify (s : Source) : Option System :=
  if AffinePairClosurePackets.check s then some s.1 else
    let G := close s
    if AffinePairClosurePackets.check (G,s.2) then some G else none

theorem certify_exact {s : Source} {G : System} (hit : certify s = some G) (a : Assignment) :
    G.Holds a ↔ s.1.Holds a ∧ s.2.eval a = true := by
  unfold certify at hit
  split at hit
  · rename_i yes
    obtain rfl := (Option.some.inj hit).symm
    exact ⟨fun on => ⟨on,(AffinePairClosurePackets.check_exact s).mp yes a on⟩,And.left⟩
  · dsimp only at hit
    split at hit
    · rename_i yes
      obtain rfl := (Option.some.inj hit).symm
      exact ⟨fun on => ⟨close_refines s a on,(AffinePairClosurePackets.check_exact (close s,s.2)).mp yes a on⟩,
        fun ⟨on,rows⟩ => (close_exact s a rows).mpr on⟩
    · contradiction

theorem certify_recognizes (s : Source) :
    (certify s).isSome = true ↔ ∀ a : Assignment,(close s).Holds a → s.2.eval a = true := by
  rw [← AffinePairClosurePackets.check_exact (close s,s.2)]
  cases h : AffinePairClosurePackets.check s with
  | true =>
    have later : AffinePairClosurePackets.check (close s,s.2) = true :=
      (AffinePairClosurePackets.check_exact ..).mpr
        (fun a on => (AffinePairClosurePackets.check_exact s).mp h a (close_refines s a on))
    simp [certify,h,later]
  | false => cases later : AffinePairClosurePackets.check (close s,s.2) <;> simp [certify,h,later]

theorem certify_extends_pairs {s : Source} (yes : (AffinePairClosurePackets.certify s).isSome = true) :
    (certify s).isSome = true :=
  (certify_recognizes s).mpr (fun a on =>
    (AffinePairClosurePackets.certify_recognizes s).mp yes a (close_dominates_pairs s a on))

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
  ((affine b).map (fun F => ((F,[]) : State))).orElse (fun _ => AffinePairClosurePackets.report b)

theorem report_exact {q : Query} {b : Block} {out : State} (used : b ∈ blocks q)
    (hit : report b = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧
    (∀ x,Models out x → ∃ a,GuardComponents.accepts b x a) ∧
    (∀ x a,GuardComponents.accepts b x a → Models out (blend q.2 x a)) := by
  cases h : affine b with
  | none => exact AffinePairClosurePackets.report_exact used (by simpa [report,h] using hit)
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

theorem cut_affine_ready {q : Query} (all : ∀ b ∈ blocks q,∃ G,report b = some (G,[])) :
    (decideCut q).isSome = true := by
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
  have got : prepare q = some ((ys.flatMap Prod.fst).dedup,[]) := by
    simp only [prepare,AffinePairPackets.merge,taken,ite_true,List.map_map,Function.comp_def]
    change some ((ys.flatMap Prod.fst).dedup,(ys.flatMap Prod.snd).dedup) =
      some ((ys.flatMap Prod.fst).dedup,[])
    simp [empty]
  simp [decideCut,got,AffinePairPackets.finish]

def locate (f : CNF Nat) : Option Bool :=
  (CoveredPairClosure.candidates f).findSome? (fun s => decideCut (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (locate f).orElse (fun _ => AffinePairClosurePackets.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact AffinePairClosurePackets.solve_with_exact (by simpa [solveWith,h] using hit)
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

theorem extends_pairs {cap : Nat} {f : CNF Nat} {b : Bool}
    (got : AffinePairClosurePackets.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate f with
  | none => simpa [solveWith,h] using got
  | some c =>
    obtain ⟨_,t,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact ans).trans (AffinePairClosurePackets.solve_with_exact got).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.AffineImplicationPackets

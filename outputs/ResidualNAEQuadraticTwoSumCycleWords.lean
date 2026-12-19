import ResidualNAEQuadraticTwoSumCycleProfiles
import ResidualNAEQuadraticTwoSumChainEnergy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle

open TernaryProfile (Spin)

set_option maxHeartbeats 1250000

def closing (es : List Coupling) (l : Layout) (ps : List Key) : Int :=
  if 3 ≤ ps.length then
    ps.head?.elim 0 (fun p => ps.getLast?.elim 0 (Chain.edgeCorrection es l p))
  else 0

def site (es : List Coupling) (l : Layout) (endWeight : Int) (p : Key) (later : List Key) : Chain.Site :=
  if later.isEmpty then (l.1.contains p,penalty es p-rate l p p,endWeight)
  else Chain.site es l p later

def sites (es : List Coupling) (l : Layout) (endWeight : Int) (ps : List Key) : List Chain.Site :=
  (tails ps).map fun info => site es l endWeight info.1 info.2

theorem tails_cons (p : Key) (ps : List Key) : tails (p::ps) = (p,ps)::tails ps := by
  simp only [tails,List.zipIdx_cons',List.map_cons,List.map_map,Function.comp_def,List.drop_succ_cons,List.drop_zero]
  rfl

theorem sites_cons (es : List Coupling) (l : Layout) (w : Int) (p : Key) (ps : List Key) :
    sites es l w (p::ps) = site es l w p ps :: sites es l w ps := by simp only [sites,tails_cons,List.map_cons]

@[simp] theorem sites_length (es : List Coupling) (l : Layout) (w : Int) (ps : List Key) :
    (sites es l w ps).length = ps.length := by simp [sites,tails]

def evaluate (es : List Coupling) (l : Layout) (w : Int) (z : Key → Spin) (tail : Spin) :
    List Key → Chain.State × Int
  | [] => (((0,0),tail),0)
  | p::ps =>
    let r := evaluate es l w z tail ps
    let j := site es l w p ps
    ((add (Chain.delta j (z p)) r.1.1,z p),Chain.localCost j (z p) r.1.2+r.2)

theorem evaluate_head (es : List Coupling) (l : Layout) (w : Int) (z : Key → Spin)
    (tail : Spin) (ps : List Key) :
    (evaluate es l w z tail ps).1.2 = ps.head?.elim tail z := by cases ps <;> rfl

theorem evaluate_congr {es : List Coupling} {l : Layout} {w : Int} {ps : List Key}
    {x y : Key → Spin} (tail : Spin) (same : ∀ p ∈ ps, x p = y p) :
    evaluate es l w x tail ps = evaluate es l w y tail ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have head := same p List.mem_cons_self
    have rest := ih (fun q h => same q (List.mem_cons_of_mem _ h))
    simp only [evaluate,head,rest]

private theorem delta_site (es : List Coupling) (l : Layout) (w : Int) (z : Key → Spin)
    (p : Key) (ps : List Key) :
    Chain.delta (site es l w p ps) (z p) = lane l p (TernaryProfile.signed (z p)) := by
  cases ps <;> rfl

theorem evaluate_totals (es : List Coupling) (l : Layout) (w : Int) (z : Key → Spin)
    (tail : Spin) (ps : List Key) : (evaluate es l w z tail ps).1.1 = totals l z ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change add (Chain.delta (site es l w p ps) (z p)) (evaluate es l w z tail ps).1.1 = _
    rw [ih,delta_site]
    rfl

theorem evaluate_runs (es : List Coupling) (l : Layout) (w : Int) (z : Key → Spin) (tail : Spin)
    (ps : List Key) :
    Chain.Run tail (sites es l w ps) (evaluate es l w z tail ps).1 (evaluate es l w z tail ps).2 := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih => rw [sites_cons]; exact .cons (z p) ih

theorem run_realized {es : List Coupling} {l : Layout} {w : Int} {ps : List Key}
    {tail : Spin} {u : Chain.State} {v : Int}
    (nd : ps.Nodup) (r : Chain.Run tail (sites es l w ps) u v) :
    ∃ z, evaluate es l w z tail ps = (u,v) := by
  induction ps generalizing u v with
  | nil => change Chain.Run tail [] u v at r; cases r; exact ⟨fun _ => 0,rfl⟩
  | cons p ps ih =>
    rw [sites_cons] at r
    cases r with
    | @cons _ _ u v s h =>
      obtain ⟨fresh,clean⟩ := List.nodup_cons.mp nd
      obtain ⟨z,old⟩ := ih clean h
      let f (q : Key) : Spin := if q = p then s else z q
      have head : f p = s := by simp [f]
      have rest : evaluate es l w f tail ps = evaluate es l w z tail ps := by
        apply evaluate_congr
        intro q h
        have apart : q ≠ p := fun eq => fresh (eq ▸ h)
        simp [f,apart]
      exact ⟨f,by simp only [evaluate,head,rest,old]⟩

def value (es : List Coupling) (l : Layout) (ps : List Key) (z : Key → Spin) : Int :=
  (evaluate es l (closing es l ps) z (ps.head?.elim 0 z) ps).2

theorem value_congr {es : List Coupling} {l : Layout} {ps : List Key}
    {x y : Key → Spin} (same : ∀ p ∈ ps, x p = y p) : value es l ps x = value es l ps y := by
  have head : ps.head?.elim 0 x = ps.head?.elim 0 y := by
    cases ps with
    | nil => rfl
    | cons p ps => exact same p List.mem_cons_self
  unfold value
  rw [head,evaluate_congr _ same]

def offers (es : List Coupling) (l : Layout) (ps : List Key) : Menu :=
  menu (sites es l (closing es l ps) ps)

theorem offers_attained {es : List Coupling} {l : Layout} {ps : List Key}
    {u : Coord} {v : Int} (nd : ps.Nodup) (h : (u,v) ∈ offers es l ps) :
    ∃ z, totals l z ps = u ∧ value es l ps z = v := by
  obtain ⟨s,run⟩ := menu_attained h
  obtain ⟨z,eval⟩ := run_realized nd run
  have x : totals l z ps = u := by
    rw [← evaluate_totals es l (closing es l ps) z s,eval]
  cases ps with
  | nil => exact ⟨z,x,by simpa [value,evaluate] using congrArg Prod.snd eval⟩
  | cons p ps =>
    have head : z p = s := congrArg (fun a => a.1.2) eval
    exact ⟨z,x,by
      change (evaluate es l (closing es l (p::ps)) z (z p) (p::ps)).2 = v
      rw [head,eval]⟩

theorem offers_dominates (es : List Coupling) (l : Layout) (ps : List Key) (z : Key → Spin) :
    ∃ v, (totals l z ps,v) ∈ offers es l ps ∧ v ≤ value es l ps z := by
  let w := closing es l ps
  let s := ps.head?.elim 0 z
  have run := evaluate_runs es l w z s ps
  have head : (evaluate es l w z s ps).1.2 = s := by
    cases ps <;> rfl
  have key : (evaluate es l w z s ps).1 = (totals l z ps,s) :=
    Prod.ext (evaluate_totals ..) head
  rw [key] at run
  exact menu_dominates run

#print axioms evaluate_totals
#print axioms run_realized
#print axioms offers_attained
#print axioms offers_dominates

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle

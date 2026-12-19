import ResidualNAEQuadraticTwoSumChainProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain

open TernaryProfile (Spin)

set_option maxHeartbeats 1550000

def edgeCorrection (es : List Coupling) (l : Layout) (p q : Key) : Int :=
  2*(bias es p q-rate l p q)

def site (es : List Coupling) (l : Layout) (p : Key) (later : List Key) : Site :=
  (l.1.contains p,penalty es p-rate l p p,
    later.head?.elim 0 (edgeCorrection es l p))

def sites (es : List Coupling) (l : Layout) (ps : List Key) : List Site :=
  (tails ps).map fun info => site es l info.1 info.2

private theorem tails_cons (p : Key) (ps : List Key) : tails (p::ps) = (p,ps)::tails ps := by
  simp only [tails,List.zipIdx_cons',List.map_cons,List.map_map,Function.comp_def,List.drop_succ_cons,List.drop_zero]
  rfl

theorem sites_cons (es : List Coupling) (l : Layout) (p : Key) (ps : List Key) :
    sites es l (p::ps) = site es l p ps :: sites es l ps := by simp only [sites,tails_cons,List.map_cons]

@[simp] theorem sites_length (es : List Coupling) (l : Layout) (ps : List Key) :
    (sites es l ps).length = ps.length := by simp [sites,tails]

/-- The residual interaction at each site may involve its immediate successor. -/
def Fits (es : List Coupling) (l : Layout) (ps : List Key) : Prop :=
  ∀ k ∈ tails ps, ∀ q ∈ k.2.drop 1, bias es k.1 q = rate l k.1 q

def pathFit (es : List Coupling) (l : Layout) (ps : List Key) : Bool :=
  (tails ps).all (fun k => (k.2.drop 1).all (fun q => bias es k.1 q == rate l k.1 q))

theorem path_fit_iff (es : List Coupling) (l : Layout) (ps : List Key) :
    pathFit es l ps = true ↔ Fits es l ps := by
  simp [pathFit,Fits,List.all_eq_true,beq_iff_eq]

def evaluate (es : List Coupling) (l : Layout) (z : Key → Spin) (tail : Spin) :
    List Key → State × Int
  | [] => (((0,0),tail),0)
  | p::ps =>
    let r := evaluate es l z tail ps
    let j := site es l p ps
    ((add (delta j (z p)) r.1.1,z p),localCost j (z p) r.1.2+r.2)

private theorem evaluate_congr {es : List Coupling} {l : Layout} {ps : List Key}
    {x y : Key → Spin} (tail : Spin) (same : ∀ p ∈ ps, x p = y p) :
    evaluate es l x tail ps = evaluate es l y tail ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have head := same p List.mem_cons_self
    have rest := ih (fun q h => same q (List.mem_cons_of_mem _ h))
    simp only [evaluate,head,rest]

theorem evaluate_runs (es : List Coupling) (l : Layout) (z : Key → Spin) (tail : Spin) (ps : List Key) :
    Run tail (sites es l ps) (evaluate es l z tail ps).1 (evaluate es l z tail ps).2 := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih => rw [sites_cons]; exact .cons (z p) ih

theorem run_realized {es : List Coupling} {l : Layout} {ps : List Key} {tail : Spin} {u : State} {v : Int}
    (nd : ps.Nodup) (r : Run tail (sites es l ps) u v) : ∃ z, evaluate es l z tail ps = (u,v) := by
  induction ps generalizing u v with
  | nil => change Run tail [] u v at r; cases r; exact ⟨fun _ => 0,rfl⟩
  | cons p ps ih =>
    rw [sites_cons] at r
    cases r with
    | @cons _ _ u v s h =>
      obtain ⟨fresh,clean⟩ := List.nodup_cons.mp nd
      obtain ⟨z,old⟩ := ih clean h
      let f (q : Key) : Spin := if q = p then s else z q
      have head : f p = s := by simp [f]
      have rest : evaluate es l f tail ps = evaluate es l z tail ps := by
        apply evaluate_congr
        intro q h
        have apart : q ≠ p := fun eq => fresh (eq ▸ h)
        simp [f,apart]
      exact ⟨f,by simp only [evaluate,head,rest,old]⟩

private theorem pair_cons (f : Key → Key → Int) (p : Key) (ps : List Key) :
    pairSum f (p::ps) = (ps.map (f p)).sum+pairSum f ps := by
  simp [pairSum,pairs_cons,List.map_map,Function.comp_def]

private theorem core_add (l : Layout) (u v : Coord) :
    core l (add u v) = core l u+core l v+2*across l u v := by
  simp only [core,across,add]
  ring

private theorem across_site (l : Layout) (p q : Key) (x y : Int) :
    across l (lane l p x) (lane l q y) = rate l p q*x*y := by
  simp only [lane,rate,across]
  cases l.1.contains p <;> cases l.1.contains q <;> simp <;> ring

private theorem across_add (l : Layout) (p q r : Coord) :
    across l p (add q r) = across l p q + across l p r := by
  simp only [across,add]
  ring

private theorem totals_cons (l : Layout) (z : Key → Spin) (p : Key) (ps : List Key) :
    totals l z (p::ps) = add (lane l p (TernaryProfile.signed (z p))) (totals l z ps) := rfl

private theorem cross_sum (l : Layout) (z : Key → Spin) (p : Key) (ps : List Key) :
    across l (lane l p (TernaryProfile.signed (z p))) (totals l z ps) =
      (ps.map fun q => rate l p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)).sum := by
  induction ps with
  | nil => simp [totals,across]
  | cons q qs ih => rw [totals_cons,across_add,across_site,ih]; rfl

private theorem baseline_sum (l : Layout) (z : Key → Spin) (p : Key) (ps : List Key) :
    2*across l (lane l p (TernaryProfile.signed (z p))) (totals l z ps) =
      (ps.map fun q => 2*rate l p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)).sum := by
  rw [cross_sum]
  induction ps with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]; ring

private theorem evaluate_head (es : List Coupling) (l : Layout) (z : Key → Spin)
    (t : Spin) (ps : List Key) :
    (evaluate es l z t ps).1.2 = ps.head?.elim t z := by cases ps <;> rfl

theorem evaluate_totals (es : List Coupling) (l : Layout) (z : Key → Spin)
    (t : Spin) (ps : List Key) : (evaluate es l z t ps).1.1 = totals l z ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [evaluate,totals_cons,ih]; rfl

private theorem evaluate_row {es : List Coupling} {l : Layout} {ps : List Key}
    (fit : Fits es l ps) (z : Key → Spin) (t : Spin) :
    (evaluate es l z t ps).2 =
      diagonalCost es l z ps + pairSum (correction es l z) ps := by
  induction ps with
  | nil => simp [evaluate,diagonalCost,pairSum,pairs,tails]
  | cons p ps ih =>
    have more : Fits es l ps := fun k hk => fit k (by rw [tails_cons]; exact List.mem_cons_of_mem _ hk)
    have noOther (q : Key) (hq : q ∈ ps.drop 1) : correction es l z p q = 0 := by
      have eq := fit (p,ps) (by rw [tails_cons]; exact List.mem_cons_self) q hq
      simp [correction,eq]
    have step : localCost (site es l p ps) (z p) (ps.head?.elim t z) =
        (penalty es p-rate l p p)*(TernaryProfile.signed (z p))^2 +
          (ps.map (correction es l z p)).sum := by
      cases ps with
      | nil => simp [localCost,site]
      | cons q rest =>
        have zero : (rest.map (correction es l z p)).sum = 0 := by
          apply List.sum_eq_zero
          intro a ha
          obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
          exact noOther r (by simpa using hr)
        simp [localCost,site,edgeCorrection,correction,zero]
    simp only [evaluate,evaluate_head,step,ih more,pair_cons,diagonalCost,List.map_cons,List.sum_cons]
    ring

private theorem full_bonds (es : List Coupling) (l : Layout) (z : Key → Spin) (p : Key) (ps : List Key) :
    (ps.map (fun q => 2*rate l p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q))).sum +
      (ps.map (correction es l z p)).sum =
      (ps.map (fun q => 2*bias es p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q))).sum := by
  rw [← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left (fun _ _ => by unfold correction; ring))

theorem path_energy {es : List Coupling} {l : Layout} {ps : List Key}
    (fit : Fits es l ps) (z : Key → Spin) (t : Spin) :
    core l (evaluate es l z t ps).1.1 + (evaluate es l z t ps).2 =
      (ps.map (fun p => penalty es p*(TernaryProfile.signed (z p))^2)).sum +
        pairSum (fun p q => 2*bias es p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)) ps := by
  rw [evaluate_totals,evaluate_row fit]
  clear fit
  induction ps with
  | nil => simp [totals,core,across,diagonalCost,pairSum,pairs,tails]
  | cons p ps ih =>
    rw [totals_cons,core_add,baseline_sum,pair_cons,pair_cons]
    simp only [core,across_site,diagonalCost,List.map_cons,List.sum_cons] at ih ⊢
    have eq := full_bonds es l z p ps
    linarith only [ih,eq,show rate l p p*TernaryProfile.signed (z p)*TernaryProfile.signed (z p) +
       (penalty es p-rate l p p)*(TernaryProfile.signed (z p))^2 =
       penalty es p*(TernaryProfile.signed (z p))^2 by ring]

#print axioms path_fit_iff
#print axioms evaluate_runs
#print axioms run_realized
#print axioms path_energy

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Chain

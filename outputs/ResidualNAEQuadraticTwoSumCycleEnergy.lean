import ResidualNAEQuadraticTwoSumCycleWords

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle

open TernaryProfile (Spin)

set_option maxHeartbeats 1580000

def ComponentFits (es : List Coupling) (l : Layout) : List Key → Prop
  | [] => True
  | p::ps => Chain.Fits es l ps ∧ ∀ q ∈ (ps.drop 1).dropLast, bias es p q = rate l p q

def componentCheck (es : List Coupling) (l : Layout) : List Key → Bool
  | [] => true
  | p::ps => Chain.pathFit es l ps &&
      ((ps.drop 1).dropLast.all fun q => bias es p q == rate l p q)

theorem component_check_iff (es : List Coupling) (l : Layout) (ps : List Key) :
    componentCheck es l ps = true ↔ ComponentFits es l ps := by
  cases ps <;> simp [componentCheck,ComponentFits,Chain.path_fit_iff,List.all_eq_true,beq_iff_eq]

theorem pair_cons (f : Key → Key → Int) (p : Key) (ps : List Key) :
    pairSum f (p::ps) = (ps.map (f p)).sum+pairSum f ps := by
  simp [pairSum,pairs_cons,List.map_map,Function.comp_def]

theorem pair_append (f : Key → Key → Int) (xs ys : List Key) :
    pairSum f (xs++ys) = pairSum f xs + pairSum f ys +
      (xs.map fun x => (ys.map (f x)).sum).sum := by
  induction xs with
  | nil => simp [pairSum,pairs,tails]
  | cons p ps ih =>
    simp only [List.cons_append,pair_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    ring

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

private theorem baseline_sum (l : Layout) (z : Key → Spin) (p : Key) (ps : List Key) :
    2*across l (lane l p (TernaryProfile.signed (z p))) (totals l z ps) =
      (ps.map fun q => 2*rate l p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)).sum := by
  induction ps with
  | nil => simp [totals,across]
  | cons q ps ih =>
    rw [totals_cons,across_add,across_site,mul_add,ih]
    simp only [List.map_cons,List.sum_cons]
    ring

private theorem full_bonds (es : List Coupling) (l : Layout) (z : Key → Spin) (p : Key) (ps : List Key) :
    (ps.map (fun q => 2*rate l p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q))).sum +
      (ps.map (correction es l z p)).sum =
      (ps.map (fun q => 2*bias es p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q))).sum := by
  rw [← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left (fun _ _ => by unfold correction; ring))

theorem energy_parts (es : List Coupling) (l : Layout) (z : Key → Spin) (ps : List Key) :
    core l (totals l z ps) + (diagonalCost es l z ps + pairSum (correction es l z) ps) =
      (ps.map (fun p => penalty es p*(TernaryProfile.signed (z p))^2)).sum +
        pairSum (fun p q => 2*bias es p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)) ps := by
  induction ps with
  | nil => simp [totals,core,across,diagonalCost,pairSum,pairs,tails]
  | cons p ps ih =>
    rw [totals_cons,core_add,baseline_sum,pair_cons,pair_cons]
    simp only [core,across_site,diagonalCost,List.map_cons,List.sum_cons] at ih ⊢
    have eq := full_bonds es l z p ps
    linarith only [ih,eq,show rate l p p*TernaryProfile.signed (z p)*TernaryProfile.signed (z p) +
       (penalty es p-rate l p p)*(TernaryProfile.signed (z p))^2 =
       penalty es p*(TernaryProfile.signed (z p))^2 by ring]

private theorem path_part {es : List Coupling} {l : Layout} {ps : List Key}
    (fit : Chain.Fits es l ps) (z : Key → Spin) (t : Spin) :
    (Chain.evaluate es l z t ps).2 = diagonalCost es l z ps + pairSum (correction es l z) ps := by
  have path := Chain.path_energy fit z t
  rw [Chain.evaluate_totals] at path
  linarith only [path,energy_parts es l z ps]

private theorem end_effect (es : List Coupling) (l : Layout) (w : Int) (z : Key → Spin)
    (tail : Spin) (ps : List Key) :
    (evaluate es l w z tail ps).2 = (Chain.evaluate es l z tail ps).2 +
      ps.getLast?.elim 0 (fun q => w*TernaryProfile.signed (z q)*TernaryProfile.signed tail) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp [evaluate,Chain.evaluate,site,Chain.site,Chain.localCost]
    | cons q ps =>
      have head : (evaluate es l w z tail (q::ps)).1.2 = z q := rfl
      have chainHead : (Chain.evaluate es l z tail (q::ps)).1.2 = z q := rfl
      change Chain.localCost (site es l w p (q::ps)) (z p) (evaluate es l w z tail (q::ps)).1.2 +
        (evaluate es l w z tail (q::ps)).2 =
        Chain.localCost (Chain.site es l p (q::ps)) (z p) (Chain.evaluate es l z tail (q::ps)).1.2 +
        (Chain.evaluate es l z tail (q::ps)).2 + _
      rw [head,chainHead,ih,List.getLast?_cons_cons]
      simp only [site,List.isEmpty_cons,Bool.false_eq_true,ite_false]
      ring

private theorem other_sum {es : List Coupling} {l : Layout} {p : Key} {ps : List Key}
    (clear : ∀ q ∈ (ps.drop 1).dropLast, bias es p q = rate l p q) (z : Key → Spin) :
    (ps.map (correction es l z p)).sum =
      ps.head?.elim 0 (correction es l z p) +
      (p::ps).getLast?.elim 0
        (fun q => closing es l (p::ps)*TernaryProfile.signed (z q)*TernaryProfile.signed (z p)) := by
  cases ps with
  | nil => simp [closing]
  | cons a ps =>
    cases ps with
    | nil => simp [closing]
    | cons b ps =>
      let rs := b::ps
      let last := rs.getLast (by simp [rs])
      have cut : rs.dropLast++[last] = rs := List.dropLast_append_getLast _
      have eq : rs.getLast? = some last := List.getLast?_eq_some_getLast _
      have zero : (rs.dropLast.map (correction es l z p)).sum = 0 := by
        apply List.sum_eq_zero
        intro x h
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        have agree := clear q hq
        simp [correction,agree]
      have rest : (rs.map (correction es l z p)).sum = correction es l z p last := by
        calc
          _ = ((rs.dropLast++[last]).map (correction es l z p)).sum :=
            congrArg (fun qs => (qs.map (correction es l z p)).sum) cut.symm
          _ = _ := by simp only [List.map_append,List.sum_append,zero,List.map_cons,List.map_nil,
            List.sum_cons,List.sum_nil,add_zero,zero_add]
      change (correction es l z p a+(rs.map (correction es l z p)).sum) =
        correction es l z p a+(p::a::rs).getLast?.elim 0
          (fun q => closing es l (p::a::rs)*TernaryProfile.signed (z q)*TernaryProfile.signed (z p))
      have length : 3 ≤ (p::a::rs).length := by simp [rs]
      have wholeLast : (p::a::rs).getLast? = some last :=
        (List.getLast?_cons_of_ne_nil (by simp)).trans
          ((List.getLast?_cons_of_ne_nil (by simp [rs])).trans eq)
      rw [rest,wholeLast]
      simp only [closing,length,ite_true,List.head?_cons,Option.elim_some,wholeLast]
      unfold correction Chain.edgeCorrection
      ring

theorem component_value {es : List Coupling} {l : Layout} {ps : List Key}
    (fit : ComponentFits es l ps) (z : Key → Spin) :
    value es l ps z = diagonalCost es l z ps + pairSum (correction es l z) ps := by
  cases ps with
  | nil => simp [value,evaluate,diagonalCost,pairSum,pairs,tails]
  | cons p ps =>
    obtain ⟨localFit,clear⟩ := fit
    have eq := other_sum clear z
    have head : (Chain.evaluate es l z (z p) ps).1.2 = ps.head?.elim (z p) z := by cases ps <;> rfl
    change (evaluate es l (closing es l (p::ps)) z (z p) (p::ps)).2 = _
    rw [end_effect,pair_cons,eq]
    change Chain.localCost (Chain.site es l p ps) (z p) (Chain.evaluate es l z (z p) ps).1.2 +
        (Chain.evaluate es l z (z p) ps).2 + _ = _
    rw [head,path_part localFit]
    cases ps with
    | nil => simp [closing,Chain.localCost,Chain.site,diagonalCost]
    | cons q ps =>
      simp only [Chain.localCost,Chain.site,List.head?_cons,Option.elim_some,Chain.edgeCorrection,
        correction,diagonalCost,List.map_cons,List.sum_cons]
      ring

#print axioms component_check_iff
#print axioms energy_parts
#print axioms component_value

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Cycle

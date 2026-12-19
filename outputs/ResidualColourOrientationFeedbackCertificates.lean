import ResidualColourOrientationFeedback

namespace CanonicalResidual.ColourApexFold.OrientationFeedback

open Cslib.Logic.PL Cslib.Complexity
open SquareParity (label)

set_option maxHeartbeats 1000000

theorem first_forced {g : Graph} {o : Offer} (head : (offers g)[0]? = some o)
    (entails : ∀ bits, (board g).Holds bits → (pathRow (ApexLift.bound g) o.1 o.2).Holds bits) :
    select g (survey g).2 = some o := by
  have query : (batch g).2[0]? = some (pathRow (ApexLift.bound g) o.1 o.2) := by
    simp only [batch,List.getElem?_map,head,Option.map_some]
  have yes := (AffineSharedElimination.run_replies (batch g) 0).mpr ⟨_,query,entails⟩
  obtain ⟨tail,orders⟩ := List.head?_eq_some_iff.mp (List.head?_eq_getElem?.trans head)
  obtain ⟨rest,answers⟩ := List.head?_eq_some_iff.mp (List.head?_eq_getElem?.trans yes)
  simp [select,orders,show (survey g).2 = true :: rest from answers]

theorem triangle_glue {g : Graph} {u v w z : Nat} (uw : u < w) (vw : v < w) (wz : w < z)
    (first : (u,w,z) ∈ triangles g) (second : (v,w,z) ∈ triangles g) :
    ∀ bits, (board g).Holds bits → (pathRow (ApexLift.bound g) ((u,v),w) true).Holds bits := by
  intro bits model
  let n := ApexLift.bound g
  let x := bits (label n u w)
  let y := bits (label n v w)
  let j := bits (label n w z)
  have lawA : (pathRow n ((u,z),w) false).Holds bits :=
    model _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u,w,z),first,List.mem_cons_self⟩))
  have lawB : (pathRow n ((v,z),w) false).Holds bits :=
    model _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(v,w,z),second,List.mem_cons_self⟩))
  have firstXor : (x ^^ j) = false := by
    simpa [pathRow,AffineEquation.Holds,label,n,x,j,Nat.not_lt_of_ge uw.le,Nat.not_lt_of_ge wz.le,Bool.add_eq_xor] using lawA
  have secondXor : (y ^^ j) = false := by
    simpa [pathRow,AffineEquation.Holds,label,n,y,j,Nat.not_lt_of_ge vw.le,Nat.not_lt_of_ge wz.le,Bool.add_eq_xor] using lawB
  have eqA : x = j := by simpa using firstXor
  have eqB : y = j := by simpa using secondXor
  have ends : (x ^^ y) = false := by
    rw [eqA.trans eqB.symm]
    cases y <;> rfl
  have yReverse : bits (label n w v) = y := by simp [y,label,min_comm,max_comm]
  change ([x,bits (label n w v)] : List Bool).sum = (true ^^ (decide (w < u) ^^ decide (v < w)))
  rw [yReverse]
  simpa only [List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor,
    decide_eq_false_iff_not.mpr (Nat.not_lt_of_ge uw.le),decide_eq_true_eq.mpr vw,
    Bool.false_xor,Bool.xor_true,Bool.true_xor,Bool.not_false,Bool.not_true] using ends

theorem square_subset {g t : Graph} (vertices : g.1 ⊆ t.1)
    (edges : ∀ u v,adjacent g u v = true → adjacent t u v = true) :
    SquareParity.squares g ⊆ SquareParity.squares t := by
  have move (src low : Nat) : SquareParity.ahead g src low ⊆ SquareParity.ahead t src low := by
    intro x used
    obtain ⟨inside,ahead⟩ := List.mem_filter.mp used
    obtain ⟨present,linked⟩ := mem_shadows.mp inside
    exact List.mem_filter.mpr ⟨mem_shadows.mpr ⟨vertices present,edges _ _ linked⟩,ahead⟩
  intro q used
  obtain ⟨a,ha,r⟩ := List.mem_flatMap.mp used
  obtain ⟨b,hb,r⟩ := List.mem_flatMap.mp r
  obtain ⟨c,hc,r⟩ := List.mem_flatMap.mp r
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp r
  obtain ⟨big,endEdge⟩ := List.mem_filter.mp hd
  have test : SquareParity.closes t (a,b,c,d) = true := by
    have ⟨indices,last⟩ := Bool.and_eq_true_iff.mp endEdge
    exact Bool.and_eq_true_iff.mpr ⟨indices,edges d a last⟩
  exact List.mem_flatMap.mpr ⟨a,vertices ha,List.mem_flatMap.mpr ⟨b,move _ _ hb,
    List.mem_flatMap.mpr ⟨c,move _ _ hc,List.mem_map_of_mem (List.mem_filter.mpr ⟨move _ _ big,test⟩)⟩⟩⟩

theorem square_model_restrict {g t : Graph} (vertices : g.1 ⊆ t.1)
    (edges : ∀ u v,adjacent g u v = true → adjacent t u v = true)
    (possible : XORSAT.Satisfiable (SquareParity.system t)) : XORSAT.Satisfiable (SquareParity.system g) := by
  obtain ⟨bits,model⟩ := possible
  let before := ApexLift.bound g
  let after := ApexLift.bound t
  let remap (i : Nat) := bits (ApexLift.label after (i/before) (i%before))
  have edgeBit {u v : Nat} (uHere : u ∈ g.1) (vHere : v ∈ g.1) :
      remap (label before u v) = bits (label after u v) := by
    have hm : max u v < before := max_lt (ApexLift.below_bound uHere) (ApexLift.below_bound vHere)
    have data := ApexLift.label_read (u := min u v) hm
    simp only [remap,label,data.1,data.2]
  refine ⟨remap,?_⟩
  intro r used
  obtain ⟨⟨a,b,c,d⟩,listed,rfl⟩ := List.mem_map.mp used
  obtain ⟨ha,hb,hc,hd,_,_,_,_⟩ := SquareParity.square_facts listed
  have large : SquareParity.row after (a,b,c,d) ∈ SquareParity.system t :=
    List.mem_map_of_mem (square_subset vertices edges listed)
  change (SquareParity.row before (a,b,c,d)).Holds remap
  simpa only [SquareParity.row,AffineEquation.Holds,List.map_cons,List.map_nil,
    edgeBit ha hb,edgeBit hb hc,edgeBit hc hd,edgeBit hd ha] using model _ large

theorem inherited_square_failure {g t : Graph} (vertices : g.1 ⊆ t.1)
    (edges : ∀ u v,adjacent g u v = true → adjacent t u v = true)
    (bad : SquareParity.rejects g = true) : SquareParity.rejects t = true := by
  have inconsistent : ¬ XORSAT.Satisfiable (SquareParity.system g) := by
    intro yes
    have answer := (XORSAT.solve_eq_true_iff _).mpr yes
    simp [SquareParity.rejects,answer] at bad
  have fails : XORSAT.solve (SquareParity.system t) = false :=
    Bool.eq_false_iff.mpr (fun yes => inconsistent
      (square_model_restrict vertices edges ((XORSAT.solve_eq_true_iff _).mp yes)))
  simp [SquareParity.rejects,fails]

theorem step_of_square_failure {g : Graph} (bad : SquareParity.rejects g = true) : step g = none := by
  have inconsistent : (survey g).1 = false := by
    apply Bool.eq_false_iff.mpr
    intro good
    obtain ⟨bits,fit⟩ := (AffineSharedElimination.run_live (batch g)).mp good
    have yes : XORSAT.Satisfiable (SquareParity.system g) :=
      ⟨bits,fun r used => fit r (List.mem_append_left _ used)⟩
    simp [SquareParity.rejects,(XORSAT.solve_eq_true_iff _).mpr yes] at bad
  simp only [step,inconsistent,Bool.not_false,Bool.or_true,ite_true]

theorem run_from_one_forced (g : Graph) (o : Offer) (normal : PairQuotient.normalize g = g)
    (enough : 2 ≤ PairQuotient.fuel g) (forces : select g (survey g).2 = some o)
    (bad : SquareParity.rejects (replace g o) = true) : run g = none := by
  apply run_none_of_round g enough
  rw [normal]
  change advance (advance (some g)) = none
  change advance (step g) = none
  have cut : step (replace g o) = none := step_of_square_failure bad
  dsimp only [step]
  split
  · rfl
  · simp only [forces,Option.map_some,Option.getD_some,show advance (some (replace g o)) =
      step (replace g o) from rfl,cut]

end CanonicalResidual.ColourApexFold.OrientationFeedback

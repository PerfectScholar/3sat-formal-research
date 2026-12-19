import ResidualNAEQuadraticSignedBalanceDominance
import ResidualColourNeighbourhoodBoundaryNAEWeightedParityTransport

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Feedback

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (equations pins_hold table lookup expand expand_model rep candidates data table_read)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (Linked)
open CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityTransport (moveLit moveRow literal_eval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

abbrev State := List Pin×Balances

def Models (s : State) (a : Nat→Bool) : Prop := (equations s.1).Holds a ∧ HoldsBalances a s.2

def OptionModels (s : Option State) (a : Nat→Bool) : Prop :=
  match s with
  | none => False
  | some s => Models s a

def scopeNames (s : State) : List Nat := SignedClique.scope s.1++names s.2

def pool (ns : List Nat) : List Pin :=
  ns.flatMap (fun x=>ns.flatMap (fun y=>[((x,y),false),((x,y),true)]))

theorem pool_mem (ns : List Nat) (p : Pin) : p∈pool ns↔p.1.1∈ns ∧ p.1.2∈ns := by
  rcases p with ⟨⟨x,y⟩,b⟩
  cases b <;> simp [pool,List.mem_flatMap]

theorem base_scope (s : State) : s.1⊆pool (scopeNames s) := by
  intro p pm
  apply (pool_mem _ _).mpr
  constructor <;> apply List.mem_append_left <;> apply List.mem_dedup.mpr <;>
    exact List.mem_flatMap.mpr ⟨p,pm,by simp⟩

theorem rep_mem (ns : List Nat) (ps : List Pin) (x : Nat) (xm : x∈ns) :
    (lookup (table ns ps) x).1∈ns := by
  rw [table_read xm]
  change rep ns (CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.graph ps) x∈ns
  unfold rep
  cases h : candidates ns (CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.graph ps) x with
  | nil => simpa [h] using xm
  | cons y rest =>
    have inside : y∈candidates ns (CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.graph ps) x := by simp [h]
    exact (List.mem_filter.mp inside).1

def move (ns : List Nat) (ps : List Pin) (rs : Balances) : Balances :=
  rs.map (moveRow (table ns ps))

theorem move_tally (ns : List Nat) (ps : List Pin) (a : Nat→Bool) (r : Vertices)
    (fit : (equations ps).Holds a) (cover : r.map Prod.fst⊆ns) :
    tally a (moveRow (table ns ps) r)=tally a r := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    change tally a (moveLit (table ns ps) l::moveRow (table ns ps) ls)=tally a (l::ls)
    have held := cover (List.mem_map_of_mem List.mem_cons_self)
    have eq := expand_model fit held
    have tail := ih (fun x hx=>cover (List.mem_cons_of_mem _ hx))
    rw [tally_cons,tally_cons,tail]
    unfold sign
    rw [literal_eval]
    rcases l with ⟨v,b⟩
    change (expand (table ns ps) a v=a v) at eq
    simp only [Literal.eval,eq]
    rfl

theorem move_exact (ns : List Nat) (ps : List Pin) (rs : Balances) (a : Nat→Bool)
    (fit : (equations ps).Holds a) (cover : names rs⊆ns) :
    HoldsBalances a (move ns ps rs)↔HoldsBalances a rs := by
  simp only [HoldsBalances,move,List.forall_mem_map]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro rm
  have sub : r.map Prod.fst⊆ns := fun _ hx=>cover (List.mem_flatMap.mpr ⟨r,rm,hx⟩)
  rw [move_tally ns ps a r fit sub]

theorem move_positions (ns : List Nat) (ps : List Pin) (rs : Balances) :
    positions (move ns ps rs)=positions rs := by
  simp [move,positions,List.map_map,Function.comp_def,moveRow]

theorem move_names (ns : List Nat) (ps : List Pin) (rs : Balances) (cover : names rs⊆ns) :
    names (move ns ps rs)⊆ns := by
  intro x hx
  obtain ⟨q,qm,hit⟩ := List.mem_flatMap.mp hx
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp qm
  obtain ⟨l,lm,eq⟩ := List.mem_map.mp hit
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp lm
  change (lookup (table ns ps) p.1).1=x at eq
  rw [←eq]
  exact rep_mem ns ps p.1 (cover (List.mem_flatMap.mpr ⟨r,rm,List.mem_map_of_mem pm⟩))

theorem sublist_positions {rs qs : Balances} (h : rs.Sublist qs) : positions rs≤positions qs :=
  (h.map List.length).sum_le_sum (fun _ _=>Nat.zero_le _)

theorem sublist_names {rs qs : Balances} (h : rs.Sublist qs) : names rs⊆names qs := by
  intro x xm
  obtain ⟨r,rm,hit⟩ := List.mem_flatMap.mp xm
  exact List.mem_flatMap.mpr ⟨r,h.subset rm,hit⟩

theorem cancel_system (rs : Balances) :
    positions (rs.map cancel)≤positions rs ∧ names (rs.map cancel)⊆names rs := by
  constructor
  · induction rs with
    | nil => simp [positions]
    | cons r rs ih =>
      change (cancel r).length+positions (rs.map cancel)≤r.length+positions rs
      exact Nat.add_le_add (cancel_length r) ih
  · intro x hx
    obtain ⟨q,qm,hit⟩ := List.mem_flatMap.mp hx
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp qm
    exact List.mem_flatMap.mpr ⟨r,rm,cancel_names r hit⟩

theorem reduce_resources (rs : Balances) :
    positions (reduce rs)≤positions rs ∧ (reduce rs).length≤rs.length ∧ names (reduce rs)⊆names rs := by
  obtain ⟨pos,support⟩ := cancel_system rs
  obtain ⟨p,n,s⟩ := iterate_invariants (rs.map cancel) (positions (rs.map cancel))
  have sub : (reduce rs).Sublist (close (rs.map cancel)) := List.filter_sublist
  exact ⟨(sublist_positions sub).trans (p.trans pos),sub.length_le.trans (by simpa [close] using n.le),
    fun _ hx=>support (s (sublist_names sub hx))⟩

theorem classify_sublist (rs : Balances) : (Dominance.classifyAll rs).2.2.Sublist rs := by
  change ((rs.map Dominance.classify).flatMap (fun q=>q.2.2)).Sublist rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.flatMap_cons]
    cases h : r.find? (Dominance.heavy r) with
    | none => simpa [Dominance.classify,h] using ih.cons_cons r
    | some l => simpa [Dominance.classify,h] using ih.cons r

theorem classify_pins (rs : Balances) {ns : List Nat} (cover : names rs⊆ns) :
    (Dominance.classifyAll rs).2.1⊆pool ns := by
  intro p pm
  obtain ⟨e,em,pin⟩ := List.mem_flatMap.mp pm
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp em
  cases h : r.find? (Dominance.heavy r) with
  | none => simp [Dominance.classify,h] at pin
  | some l =>
    simp only [Dominance.classify,h,Dominance.pins] at pin
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp pin
    have left : l.1∈ns := cover (List.mem_flatMap.mpr ⟨r,rm,List.mem_map_of_mem (List.mem_of_find?_eq_some h)⟩)
    have right : q.1∈ns := cover (List.mem_flatMap.mpr ⟨r,rm,List.mem_map_of_mem (List.mem_filter.mp qm).1⟩)
    apply (pool_mem _ _).mpr
    unfold signedPin CanonicalResidual.NAE.QuadraticStar.edge
    split <;> simp [left,right]

def round (ns : List Nat) (s : State) : Option State :=
  let result := Dominance.classifyAll (reduce (move ns s.1 s.2))
  if result.1 then some ((s.1++result.2.1).dedup,result.2.2) else none

theorem round_exact (ns : List Nat) (s : State) (a : Nat→Bool) (cover : names s.2⊆ns) :
    OptionModels (round ns s) a↔Models s a := by
  let rr := reduce (move ns s.1 s.2)
  let out := Dominance.classifyAll rr
  have classify := Dominance.classify_all_exact a rr
  have red := reduce_exact (move ns s.1 s.2) a
  have cond (fit : (equations s.1).Holds a) : Dominance.Models out a↔HoldsBalances a s.2 :=
    classify.trans (red.trans (move_exact ns s.1 s.2 a fit cover))
  change OptionModels (if out.1 then some ((s.1++out.2.1).dedup,out.2.2) else none) a↔Models s a
  cases h : out.1 with
  | false =>
    simp only [Bool.false_eq_true,ite_false,OptionModels,false_iff]
    rintro ⟨fit,held⟩
    have impossible := (cond fit).mpr held
    exact Bool.noConfusion (h.symm.trans impossible.1)
  | true =>
    simp only [ite_true,OptionModels,Models]
    have eq : (equations ((s.1++out.2.1).dedup)).Holds a↔
      (equations s.1).Holds a∧(equations out.2.1).Holds a := by rw [←Constraint.append_pins,pins_hold,pins_hold]; simp only [List.mem_dedup]
    rw [eq]
    constructor
    · rintro ⟨⟨fit,pins⟩,rows⟩
      exact ⟨fit,(cond fit).mp ⟨h,pins,rows⟩⟩
    · rintro ⟨fit,rows⟩
      obtain ⟨_,pins,held⟩ := (cond fit).mpr rows
      exact ⟨⟨fit,pins⟩,held⟩

theorem round_resources (ns : List Nat) (s out : State) (h : round ns s=some out)
    (cover : names s.2⊆ns) (base : s.1⊆pool ns) :
    out.1.Nodup ∧ out.1⊆pool ns ∧ names out.2⊆ns ∧
      positions out.2≤positions s.2 ∧ out.2.length ≤ s.2.length := by
  let rr := reduce (move ns s.1 s.2)
  let res := Dominance.classifyAll rr
  have reduced := reduce_resources (move ns s.1 s.2)
  have support : names rr⊆ns := fun _ hx=>move_names ns s.1 s.2 cover (reduced.2.2 hx)
  have sub := classify_sublist rr
  have pins := classify_pins rr support
  have pos : positions rr≤positions s.2 := reduced.1.trans (move_positions ns s.1 s.2).le
  have len : rr.length ≤ s.2.length := reduced.2.1.trans (by simp [move])
  change (if res.1 then some ((s.1++res.2.1).dedup,res.2.2) else none)=some out at h
  split at h
  · have eq := Option.some.inj h
    subst out
    refine ⟨List.nodup_dedup _,?_,?_,(sublist_positions sub).trans pos,sub.length_le.trans len⟩
    · intro p pm
      rcases List.mem_append.mp (List.mem_dedup.mp pm) with old | fresh
      · exact base old
      · exact pins fresh
    · exact fun _ hx=>support (sublist_names sub hx)
  · contradiction

def tick (ns : List Nat) (s : Option State) : Option State := s.bind (round ns)

def close (s : State) : Option State := (tick (scopeNames s))^[s.2.length+1] (some s)

theorem close_exact (s : State) (a : Nat→Bool) : OptionModels (close s) a↔Models s a := by
  let ns := scopeNames s
  have inv (i : Nat) :
      let q := (tick ns)^[i] (some s)
      (OptionModels q a↔Models s a) ∧
        ∀ out,q=some out → out.1⊆pool ns ∧ names out.2⊆ns := by
    induction i with
    | zero =>
      refine ⟨Iff.rfl,?_⟩
      intro out h
      obtain rfl : s=out := Option.some.inj h
      exact ⟨base_scope s,fun _ hx=>List.mem_append_right _ hx⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨exactBefore,cover⟩ := ih
      cases h : (tick ns)^[i] (some s) with
      | none =>
        refine ⟨?_,?_⟩
        · simpa [tick,OptionModels,h] using exactBefore
        · intro out hit
          simp [tick] at hit
      | some mid =>
        obtain ⟨base,support⟩ := cover mid h
        have eq := round_exact ns mid a support
        refine ⟨?_,?_⟩
        · simpa [tick,h,OptionModels] using eq.trans (show Models mid a↔Models s a by simpa [h,OptionModels] using exactBefore)
        · intro out hit
          have good := round_resources ns mid out (by simpa [tick,h] using hit) support base
          exact ⟨good.2.1,good.2.2.1⟩
  exact (inv _).1

#print axioms move_exact
#print axioms reduce_resources
#print axioms round_exact
#print axioms round_resources
#print axioms close_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Feedback





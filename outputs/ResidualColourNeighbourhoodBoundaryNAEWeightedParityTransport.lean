import ResidualColourNeighbourhoodBoundaryNAEWeightedParityAccount

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityTransport

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (Linked)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins Table equations lookup expand table rep data candidates graph expand_model expand_satisfies table_read
    rep_eq_of_linked)
open Closure (names_iff)
open Opposed (positions positions_cons)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def moveLit (ps : Table) (l : Lit) : Lit :=
  let u := lookup ps l.1
  (u.1,l.2 != u.2)

def moveRow (ps : Table) (r : Row) : Row := r.map (moveLit ps)

def transport (ps : Table) (f : WeightedFormula) : WeightedFormula :=
  f.map (fun r=>(moveRow ps r.1,r.2))

theorem literal_eval (ps : Table) (l : Lit) (a : Nat→Bool) :
    (moveLit ps l).eval a=l.eval (expand ps a) := by
  rcases l with ⟨x,s⟩
  rcases h : lookup ps x with ⟨y,b⟩
  cases s <;> cases b <;> cases av : a y <;> simp [moveLit,expand,Literal.eval,h,av]

theorem row_eval (ps : Table) (r : Row) (a : Nat→Bool) :
    (moveRow ps r).eval a=r.eval (expand ps a) := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    change ((moveLit ps l).eval a || (moveRow ps ls).eval a)=_
    rw [literal_eval,ih,Clause.eval_cons]

theorem expand_neg (ps : Table) (a : Nat→Bool) :
    expand ps (fun x=> !(a x))=(fun x=> !(expand ps a x)) := by
  funext x
  unfold expand
  change (!(a (lookup ps x).1) ^^ (lookup ps x).2)= !(a (lookup ps x).1 ^^ (lookup ps x).2)
  cases a (lookup ps x).1 <;> cases (lookup ps x).2 <;> rfl

theorem penalty_exact (ps : Table) (r : WeightedRow) (a : Nat→Bool) :
    penalty r.2 (moveRow ps r.1) a=penalty r.2 r.1 (expand ps a) := by
  unfold penalty
  rw [row_eval,row_eval,expand_neg]

theorem transport_cost (ps : Table) (f : WeightedFormula) (a : Nat→Bool) :
    cost (transport ps f) a=cost f (expand ps a) := by
  unfold transport cost
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  exact penalty_exact ps r a

private theorem row_agree (r : Row) (a b : Nat→Bool) (h : ∀ l∈r,a l.1=b l.1) :
    r.eval a=r.eval b := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    rw [Clause.eval_cons,Clause.eval_cons,ih (fun q qm=>h q (List.mem_cons_of_mem _ qm))]
    simp [Literal.eval,h l List.mem_cons_self]

theorem cost_agree (f : WeightedFormula) (a b : Nat→Bool) (h : ∀ x∈names f,a x=b x) :
    cost f a=cost f b := by
  unfold cost
  congr 1
  apply List.map_congr_left
  intro r rm
  have agree : ∀ l∈r.1,a l.1=b l.1 :=
    fun l lm=>h l.1 ((names_iff _ _).mpr ⟨r,rm,carries_exact.mpr ⟨l,lm,rfl⟩⟩)
  have neg := row_agree r.1 (fun x=> !(a x)) (fun x=> !(b x)) (fun l lm=>by rw [agree l lm])
  unfold penalty
  rw [row_agree r.1 a b agree,neg]

theorem transport_positions (ps : Table) (f : WeightedFormula) :
    positions (transport ps f)=positions f := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    change positions ((moveRow ps r.1,r.2)::transport ps rs)=_
    rw [positions_cons,positions_cons,ih]
    simp [moveRow]

theorem transport_mass (ps : Table) (f : WeightedFormula) :
    SharedMeasure.mass (transport ps f)=SharedMeasure.mass f := by
  simp [SharedMeasure.mass,transport,List.map_map,Function.comp_def]

theorem rep_inside (ns : List Nat) (ps : Pins) (x : Nat) (h : x∈ns) :
    rep ns (graph ps) x∈ns := by
  unfold rep
  cases e : candidates ns (graph ps) x with
  | nil => exact h
  | cons y ys =>
    have used : y∈candidates ns (graph ps) x := by rw [e]; exact List.mem_cons_self
    exact (List.mem_filter.mp used).1

theorem move_inside (ns : List Nat) (ps : Pins) (l : Lit) (h : l.1∈ns) :
    (moveLit (table ns ps) l).1∈ns := by
  change (lookup (table ns ps) l.1).1∈ns
  rw [table_read h]
  exact rep_inside ns ps l.1 h

theorem transport_names (f g : WeightedFormula) (sub : g⊆f) (ps : Pins) (x : Nat)
    (h : x∈names (transport (table (names f) ps) g)) : x∈names f := by
  obtain ⟨r,rm,hit⟩ := (names_iff _ _).mp h
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
  obtain ⟨l,lm,e⟩ := carries_exact.mp hit
  obtain ⟨z,zm,rfl⟩ := List.mem_map.mp lm
  rw [←e]
  exact move_inside _ ps z ((names_iff _ _).mpr ⟨q,sub qm,carries_exact.mpr ⟨z,zm,rfl⟩⟩)

theorem pins_merged (f : WeightedFormula) (t : Int) (p : CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Pin)
    (h : p∈ParityAccount.pins f t) :
    (lookup (table (names f) (ParityAccount.pins f t)) p.1.1).1=
      (lookup (table (names f) (ParityAccount.pins f t)) p.1.2).1 := by
  have inside := ParityAccount.pins_endpoints f t p h
  rw [table_read inside.1,table_read inside.2]
  have linked : Linked (graph (ParityAccount.pins f t)) p.1.1 p.1.2 :=
    Relation.EqvGen.rel _ _ (List.mem_map_of_mem h)
  exact rep_eq_of_linked inside.1 linked

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev T := encList (encPair N (encPair N B))

theorem move_lit_poly : ComputableInPolyTime (fun p : Table×Lit=>moveLit p.1 p.2) (encPair T L) L := by
  let l := snd T L
  let u := CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.lookup_poly.comp
    ((fst T L).prod l.fst')
  let sign := bool_not.comp (beq l.snd' u.snd')
  refine (u.fst'.prod sign).of_enc_eq ?_
  intro p
  cases h : p.2.2 <;> cases j : (lookup p.1 p.2.1).2 <;> rfl

theorem move_row_poly : ComputableInPolyTime (fun p : Table×Row=>moveRow p.1 p.2) (encPair T R) R :=
  mapWithInput (f:=fun (p : Table×Row) l=>moveLit p.1 l) (snd T R)
    (move_lit_poly.comp ((fst (encPair T R) L).fst'.prod (snd (encPair T R) L)))

theorem transport_poly : ComputableInPolyTime (fun p : Table×WeightedFormula=>transport p.1 p.2)
    (encPair T Ws) Ws := by
  let src := (fst (encPair T Ws) W).fst'
  let r := snd (encPair T Ws) W
  have body : ComputableInPolyTime (fun p : (Table×WeightedFormula)×WeightedRow=>
      (moveRow p.1.1 p.2.1,p.2.2)) (encPair (encPair T Ws) W) W :=
    (move_row_poly.comp (src.prod r.fst')).prod r.snd'
  exact mapWithInput (f:=fun (p : Table×WeightedFormula) (r : WeightedRow)=>(moveRow p.1 r.1,r.2))
    (snd T Ws) body

#print axioms transport_cost
#print axioms transport_positions
#print axioms transport_mass
#print axioms transport_names
#print axioms pins_merged
#print axioms transport_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityTransport

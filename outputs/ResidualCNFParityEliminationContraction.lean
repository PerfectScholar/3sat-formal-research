import ResidualCNFParityEliminationFundamentalBlocksRecognizer

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open Fundamental.Blocks.Wiring (linkedCheck linkedCheck_exact)
open Fundamental (difference)

set_option maxHeartbeats 3200000
set_option maxRecDepth 8800

abbrev Pins := List (Edge × Bool)
abbrev Entry := Nat × Bool
abbrev Table := List (Nat × Entry)

def equation (p : Edge × Bool) : Eqn := ⟨[p.1.1,p.1.2],p.2⟩

def equations (pins : Pins) : Equations := pins.map equation

def graph (pins : Pins) : List Edge := pins.map Prod.fst

theorem pins_hold (pins : Pins) (a : Potential) :
    (equations pins).Holds a ↔ ∀ e ∈ pins, edgeBit a e.1 = e.2 := by
  simp only [equations,AffineSystem.Holds,List.forall_mem_map,equation,AffineEquation.Holds,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor,edgeBit]

def candidates (ns : List Nat) (es : List Edge) (v : Nat) : List Nat :=
  ns.filter fun w => linkedCheck es (v,w)

def rep (ns : List Nat) (es : List Edge) (v : Nat) : Nat := (candidates ns es v).headD v

private theorem candidate_exact (ns : List Nat) (es : List Edge) (v w : Nat) :
    w ∈ candidates ns es v ↔ w ∈ ns ∧ Linked es v w := by
  simp [candidates,linkedCheck_exact]

theorem rep_linked (ns : List Nat) (es : List Edge) (v : Nat) : Linked es v (rep ns es v) := by
  cases seen : candidates ns es v with
  | nil =>
    have value : rep ns es v = v := by simp [rep,seen]
    rw [value]
    exact Relation.EqvGen.refl _
  | cons w rest =>
    have ht : w ∈ candidates ns es v := by simp [seen]
    have value : rep ns es v = w := by simp [rep,seen]
    exact value ▸ ((candidate_exact ns es v w).mp ht).2

private theorem candidates_eq {es : List Edge} {u v : Nat} (joined : Linked es u v) (ns : List Nat) :
    candidates ns es u = candidates ns es v := by
  unfold candidates
  congr 1
  funext w
  apply Bool.eq_iff_iff.mpr
  rw [linkedCheck_exact,linkedCheck_exact]
  exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ joined) h,
    fun h => Relation.EqvGen.trans _ _ _ joined h⟩

theorem rep_eq_of_linked {ns : List Nat} {es : List Edge} {u v : Nat}
    (used : u ∈ ns) (joined : Linked es u v) : rep ns es u = rep ns es v := by
  have first : u ∈ candidates ns es u :=
    (candidate_exact ns es u u).mpr ⟨used,Relation.EqvGen.refl _⟩
  have same := candidates_eq joined ns
  cases row : candidates ns es u with
  | nil => simp [row] at first
  | cons w rest =>
    simp [rep,← same,row]

theorem rep_eq_iff {ns : List Nat} {es : List Edge} {u v : Nat} (used : u ∈ ns) :
    rep ns es u = rep ns es v ↔ Linked es u v := by
  constructor
  · intro same
    have link := rep_linked ns es v
    rw [← same] at link
    exact Relation.EqvGen.trans _ _ _ (rep_linked ns es u) (Relation.EqvGen.symm _ _ link)
  · exact rep_eq_of_linked used

def bias (pins : Pins) (v root : Nat) : Bool :=
  XORSAT.solve (difference (v,root) :: equations pins)

private theorem basis_labels {pins : Pins} {a b : Potential}
    (one : (equations pins).Holds a) (two : (equations pins).Holds b) :
    ∀ e ∈ graph pins, edgeBit a e = edgeBit b e := by
  intro e used
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
  exact ((pins_hold _ _).mp one p hp).trans (((pins_hold _ _).mp two p hp).symm)

theorem bias_exact {pins : Pins} {a : Potential} (aFit : (equations pins).Holds a)
    {v root : Nat} (joined : Linked (graph pins) v root) :
    bias pins v root = edgeBit a (v,root) := by
  have condition (p : Potential) :
      AffineSystem.Holds (difference (v,root) :: equations pins) p ↔
        edgeBit p (v,root) = true ∧ (equations pins).Holds p := by
    simp only [AffineSystem.Holds,List.forall_mem_cons,difference,AffineEquation.Holds,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor,edgeBit]
  apply Bool.eq_iff_iff.mpr
  rw [bias,XORSAT.solve_eq_true_iff]
  exact ⟨fun ⟨b,fit⟩ => (linked_labels_agree (basis_labels aFit ((condition b).mp fit).2) joined).trans
    ((condition b).mp fit).1,fun yes => ⟨a,(condition a).mpr ⟨yes,aFit⟩⟩⟩

def data (ns : List Nat) (pins : Pins) (v : Nat) : Entry :=
  let root := rep ns (graph pins) v
  (root,bias pins v root)

def table (ns : List Nat) (pins : Pins) : Table := ns.map (fun v => (v,data ns pins v))

def lookup (ps : Table) (v : Nat) : Entry :=
  ((ps.find? (fun pair => pair.1 == v)).map Prod.snd).getD (v,false)

theorem table_read {ns : List Nat} {pins : Pins} {v : Nat} (used : v ∈ ns) :
    lookup (table ns pins) v = data ns pins v := by
  unfold lookup
  cases found : (table ns pins).find? (fun pair => pair.1 == v) with
  | none =>
    have missing := List.find?_eq_none.mp found (v,data ns pins v) (List.mem_map_of_mem used)
    simp at missing
  | some p =>
    have fit := List.mem_of_find?_eq_some found
    have hasKey : (p.1 == v) = true := List.find?_some (p := fun pair : Nat × Entry => pair.1 == v) found
    have exactKey := beq_iff_eq.mp hasKey
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp fit
    change w = v at exactKey
    subst w
    rfl

private theorem xor_restore (x y : Bool) : (y ^^ (x ^^ y)) = x := by cases x <;> cases y <;> rfl

def expand (ps : Table) (a : Potential) (v : Nat) : Bool :=
  a (lookup ps v).1 ^^ (lookup ps v).2

theorem expand_model {ns : List Nat} {pins : Pins} {a : Potential} (fit : (equations pins).Holds a)
    {v : Nat} (used : v ∈ ns) : expand (table ns pins) a v = a v := by
  rw [expand,table_read used]
  change (a (rep ns (graph pins) v) ^^ bias pins v (rep ns (graph pins) v)) = a v
  rw [bias_exact fit (rep_linked ns (graph pins) v)]
  exact xor_restore ..

private theorem xor_chain (a : Potential) (u v r : Nat) :
    (edgeBit a (u,r) ^^ edgeBit a (v,r)) = edgeBit a (u,v) := by
  change ((a u ^^ a r) ^^ (a v ^^ a r)) = (a u ^^ a v)
  cases a u <;> cases a v <;> cases a r <;> rfl

theorem expand_satisfies {ns : List Nat} {pins : Pins} {p : Potential}
    (fit : (equations pins).Holds p)
    (cover : ∀ e ∈ pins,e.1.1 ∈ ns ∧ e.1.2 ∈ ns) (a : Potential) :
    (equations pins).Holds (expand (table ns pins) a) := by
  apply (pins_hold _ _).mpr
  intro e used
  let x := e.1.1
  let y := e.1.2
  let root := rep ns (graph pins) x
  let rootY := rep ns (graph pins) y
  have hxy : Linked (graph pins) x y := Relation.EqvGen.rel _ _ (List.mem_map_of_mem used)
  have equal : root = rootY := rep_eq_of_linked (cover e used).1 hxy
  have bx := bias_exact fit (rep_linked ns (graph pins) x)
  have by_ := bias_exact fit (rep_linked ns (graph pins) y)
  have eval := (pins_hold _ _).mp fit e used
  have lx : lookup (table ns pins) x = data ns pins x := table_read (cover e used).1
  have ly : lookup (table ns pins) y = data ns pins y := table_read (cover e used).2
  change edgeBit (expand (table ns pins) a) (x,y) = _
  simp only [edgeBit,expand,lx,ly,data,bx,by_]
  change ((a root ^^ edgeBit p (x,root)) ^^ (a rootY ^^ edgeBit p (y,rootY))) = _
  rw [← equal]
  have mix (s t q : Bool) : ((q ^^ s) ^^ (q ^^ t)) = (s ^^ t) := by cases s <;> cases t <;> cases q <;> rfl
  rw [mix,xor_chain]
  exact eval

def equalityOnEdges (ps : Table) (l : ParityLiteral) : ParityLiteral :=
  match edgeOf l.1 with
  | none => l
  | some (u,v) =>
    let x := lookup ps u
    let y := lookup ps v
    (if x.1 == y.1 then [] else [x.1,y.1],l.2 ^^ x.2 ^^ y.2)

def quotient (ps : Table) (f : ParityCNF) : ParityCNF :=
  (activeRows f).map (List.map (equalityOnEdges ps))

theorem quotient_shape {f : ParityCNF} (shape : Shape f) (ps : Table) : Shape (quotient ps f) := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have original := shape s (List.mem_filter.mp hs).1
  refine ⟨by simpa using original.1,?_⟩
  intro l hl
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  cases result : edgeOf x.1 with
  | none => simpa [equalityOnEdges,result] using original.2 x hx
  | some e =>
    obtain ⟨u,v⟩ := e
    by_cases same : (lookup ps u).1 = (lookup ps v).1 <;> simp [equalityOnEdges,result,same]

private theorem echo (k b c d : Bool) : ((k ^^ b ^^ c) == d) = (k == (d ^^ b ^^ c)) := by
  cases k <;> cases b <;> cases c <;> cases d <;> rfl

private theorem literal_eval (ps : Table) (a : Potential) (l : ParityLiteral) (short : l.1.length ≤ 2) :
    (evalSupport (equalityOnEdges ps l).1 a == (equalityOnEdges ps l).2) =
      (evalSupport l.1 (readGround (expand ps a)) == l.2) := by
  cases step : edgeOf l.1 with
  | none =>
    have empty : l.1 = [] := by
      rcases l with ⟨vs,sign⟩
      match vs with
      | [] => rfl
      | [_] | [_,_] => simp [edgeOf] at step
      | _::_::_::_ => simp at short
    have same : equalityOnEdges ps l = l := by simp only [equalityOnEdges,step]
    rw [same,empty]
    rfl
  | some e =>
    obtain ⟨u,v⟩ := e
    let x := lookup ps u
    let y := lookup ps v
    have across := (edgeOf_value step (readGround (expand ps a))).symm
    rw [edgeBit_ground_readGround] at across
    rw [across]
    have mapped : evalSupport (equalityOnEdges ps l).1 a = (a x.1 ^^ a y.1) := by
      by_cases same : x.1 = y.1
      · simp [equalityOnEdges,step,evalSupport,show (lookup ps u).1 = (lookup ps v).1 from same,same,Bool.zero_eq_false]
      · have ne : (lookup ps u).1 ≠ (lookup ps v).1 := same
        simp [equalityOnEdges,step,evalSupport,ne,Bool.add_eq_xor,x,y]
    have target : (equalityOnEdges ps l).2 = (l.2 ^^ x.2 ^^ y.2) := by
      simp only [equalityOnEdges,step]; rfl
    rw [mapped,target]
    change ((a x.1 ^^ a y.1) == (l.2 ^^ x.2 ^^ y.2)) =
      (((a x.1 ^^ x.2) ^^ (a y.1 ^^ y.2)) == l.2)
    rw [← echo]
    congr 1
    simp only [← Bool.add_eq_xor]
    ac_rfl

theorem quotient_eval {f : ParityCNF} (shape : Shape f) (ps : Table) (a : Potential) :
    parityEval (quotient ps f) a = parityEval f (readGround (expand ps a)) := by
  rw [← active_eval f (readGround (expand ps a))]
  apply Bool.eq_iff_iff.mpr
  simp only [quotient,parityEval,List.all_eq_true,List.forall_mem_map,List.any_eq_true]
  refine ⟨?_,?_⟩
  · intro accepts r hr
    obtain ⟨l,used,h⟩ := accepts r hr
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp used
    exact ⟨old,ho,(literal_eval ps a old ((shape r (List.mem_filter.mp hr).1).2 old ho).1).symm.trans h⟩
  · intro accepts r hr
    obtain ⟨l,used,h⟩ := accepts r hr
    have li := literal_eval ps a l ((shape r (List.mem_filter.mp hr).1).2 l used).1
    exact ⟨equalityOnEdges ps l,List.mem_map_of_mem used,li.trans h⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction

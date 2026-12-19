import ResidualNAEQuadraticSignedBalanceBoundaryDiscover
import ResidualNAEQuadraticSignedBalanceBoundaryContract

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryProjection

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open BoundaryAgreement (Valid support)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (pins_hold)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def Allows (p : Key) (rs : Balances) (b : Bool) : Prop :=
  ∃ a : Nat→Bool,HoldsBalances a rs ∧ edgeBit a p=b

def OptionAllows (p : Key) (rs : Option Balances) (b : Bool) : Prop :=
  match rs with
  | none => False
  | some out => Allows p out b

def localQuery (k : Nat) (p : Key) (rs : Balances) (b : Bool) : Option Bool :=
  if p.1==p.2 then
    if b then some false else Articulation.Closure.solve k ([],rs)
  else Articulation.Closure.solve k ([],BoundaryContract.contract p b rs)

theorem local_query_exact (k : Nat) (p : Key) (rs : Balances) (b ans : Bool)
    (hit : localQuery k p rs b=some ans) : ans=true↔Allows p rs b := by
  by_cases same : p.1=p.2
  · cases b with
    | false =>
      have h : Articulation.Closure.solve k ([],rs)=some ans := by simpa [localQuery,same] using hit
      rw [Articulation.Closure.solve_exact k ([],rs) ans h]
      apply exists_congr
      intro a
      simp [ReducedReach.empty_pins,edgeBit,same]
    | true =>
      have no : ans=false := by simpa [localQuery,same] using hit.symm
      subst ans
      simp [Allows,edgeBit,same]
  · have h : Articulation.Closure.solve k ([],BoundaryContract.contract p b rs)=some ans := by
      simpa [localQuery,same] using hit
    exact (Articulation.Closure.solve_exact k _ ans h).trans
      ((exists_congr (ReducedReach.empty_pins _)).trans (BoundaryContract.contract_exact p b same rs))
def realize (p : Key) (b : Bool) (x : Nat) : Bool := if x=p.2 then b else false

theorem realize_edge (p : Key) (different : p.1≠p.2) (b : Bool) :
    edgeBit (realize p b) p=b := by simp [edgeBit,realize,different]

theorem empty_allows (p : Key) (different : p.1≠p.2) (b : Bool) : Allows p [] b :=
  ⟨realize p b,by simp [HoldsBalances],realize_edge p different b⟩

theorem pin_allows (p : Key) (different : p.1≠p.2) (c b : Bool) :
    Allows p [ModFour.pinRow (p,c)] b↔b=c := by
  constructor
  · rintro ⟨a,fit,edge⟩
    exact edge.symm.trans ((Gram.pin_exact a (p,c)).mp (fit _ List.mem_cons_self))
  · intro h
    subst c
    refine ⟨realize p b,?_,realize_edge p different b⟩
    intro r rm
    have eq := List.mem_singleton.mp rm
    rw [eq]
    exact (Gram.pin_exact (realize p b) (p,b)).mpr (realize_edge p different b)

/-- Replace a locally complete two-port truth table by its unary parity
relation. A locally unresolved table keeps its original constraints. -/
def summarize (k : Nat) (p : Key) (rs : Balances) : Option Balances :=
  match localQuery k p rs false with
  | none => some rs
  | some same =>
    match localQuery k p rs true with
    | none => some rs
    | some other =>
      if same then
        if other then some [] else some [ModFour.pinRow (p,false)]
      else
        if other then some [ModFour.pinRow (p,true)] else none

theorem summarize_exact (k : Nat) (p : Key) (different : p.1≠p.2) (rs : Balances) (b : Bool) :
    OptionAllows p (summarize k p rs) b↔Allows p rs b := by
  cases hs : localQuery k p rs false with
  | none => simp [summarize,hs,OptionAllows]
  | some same =>
    cases ht : localQuery k p rs true with
    | none => simp [summarize,hs,ht,OptionAllows]
    | some other =>
      have left := local_query_exact k p rs false same hs
      have right := local_query_exact k p rs true other ht
      cases same <;> cases other <;> cases b <;>
        simp [summarize,hs,ht,OptionAllows,pin_allows p different,empty_allows p different] at left right ⊢ <;>
        simp_all

theorem summarize_shape (k : Nat) (p : Key) (rs out : Balances) (hit : summarize k p rs=some out) :
    out=rs∨out=[]∨out=[ModFour.pinRow (p,false)]∨out=[ModFour.pinRow (p,true)] := by
  cases hs : localQuery k p rs false with
  | none => exact Or.inl (by simpa [summarize,hs] using hit.symm)
  | some same =>
    cases ht : localQuery k p rs true with
    | none => exact Or.inl (by simpa [summarize,hs,ht] using hit.symm)
    | some other =>
      cases same <;> cases other <;> simp [summarize,hs,ht] at hit ⊢ <;> simp [←hit]

theorem summarize_count (k : Nat) (p : Key) (rs out : Balances) (nonempty : rs≠[])
    (hit : summarize k p rs=some out) : out.length≤rs.length := by
  have pos := List.length_pos_iff.mpr nonempty
  rcases summarize_shape k p rs out hit with rfl|rfl|rfl|rfl <;> simp_all <;> omega

theorem summarize_support (k : Nat) (p : Key) (rs out : Balances) (hit : summarize k p rs=some out)
    {x : Nat} (xm : x∈support out) (off : x∉[p.1,p.2]) : x∈support rs := by
  rcases summarize_shape k p rs out hit with rfl|rfl|rfl|rfl
  · exact xm
  · simp [support] at xm
  · simp [support,ModFour.pinRow] at xm off; exact (xm.elim off.1 off.2).elim
  · simp [support,ModFour.pinRow] at xm off; exact (xm.elim off.1 off.2).elim

theorem summarize_row (k : Nat) (p : Key) (rs out : Balances) (hit : summarize k p rs=some out)
    {r : Vertices} (rm : r∈out) :
    r∈rs∨r=ModFour.pinRow (p,false)∨r=ModFour.pinRow (p,true) := by
  rcases summarize_shape k p rs out hit with rfl|rfl|rfl|rfl <;> simp_all

def reports (k : Nat) (p : Key) (ps : List Balances) : List (Option Balances) := ps.map (summarize k p)

def rewritten (k : Nat) (p : Key) (ps : List Balances) : Option (List Balances) :=
  let xs := reports k p ps
  if xs.all Option.isSome then some (xs.map (fun x=>x.getD [])) else none

theorem rewritten_some (k : Nat) (p : Key) (ps outs : List Balances)
    (hit : rewritten k p ps=some outs) :
    (∀ q∈ps,∃ out∈outs,summarize k p q=some out) ∧
      (∀ out∈outs,∃ q∈ps,summarize k p q=some out) := by
  by_cases all : (reports k p ps).all Option.isSome=true
  · have eq : (reports k p ps).map (fun x=>x.getD [])=outs := by simpa [rewritten,all] using hit
    subst outs
    constructor
    · intro q qm
      have live := List.all_eq_true.mp all _ (List.mem_map_of_mem qm)
      cases h : summarize k p q with
      | none => simp [h] at live
      | some out => exact ⟨out,List.mem_map.mpr ⟨some out,by exact List.mem_map.mpr ⟨q,qm,h⟩,rfl⟩,rfl⟩
    · intro out om
      obtain ⟨x,xm,eq⟩ := List.mem_map.mp om
      obtain ⟨q,qm,h⟩ := List.mem_map.mp xm
      cases x with
      | none =>
        have live := List.all_eq_true.mp all _ xm
        simp at live
      | some y =>
        have eq' : y=out := eq
        exact ⟨q,qm,h.trans (congrArg some eq')⟩
  · simp [rewritten,all] at hit

theorem rewritten_failure (k : Nat) (p : Key) (ps : List Balances)
    (hit : rewritten k p ps=none) : ∃ q∈ps,summarize k p q=none := by
  have notAll : (reports k p ps).all Option.isSome=false := by
    cases h : (reports k p ps).all Option.isSome
    · rfl
    · simp [rewritten,h] at hit
  by_contra no
  have all : (reports k p ps).all Option.isSome=true := by
    apply List.all_eq_true.mpr
    intro x xm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp xm
    cases h : summarize k p q
    · exact (no ⟨q,qm,h⟩).elim
    · rfl
  rw [all] at notAll
  contradiction

theorem rewritten_valid (k : Nat) (p : Key) (rs : Balances) (ps outs : List Balances)
    (valid : Valid rs ps [p.1,p.2]) (hit : rewritten k p ps=some outs) :
    Valid outs.flatten outs [p.1,p.2] := by
  refine ⟨fun _=>List.mem_flatten,?_⟩
  intro u um v vm x xu xv off
  have origin := (rewritten_some k p ps outs hit).2
  obtain ⟨a,am,ha⟩ := origin u um
  obtain ⟨b,bm,hb⟩ := origin v vm
  have inA := summarize_support k p a u ha xu off
  have inB := summarize_support k p b v hb xv off
  have eq := valid.apart a am b bm x inA inB off
  rw [eq,hb] at ha
  exact (Option.some.inj ha).symm

theorem rewritten_relation (k : Nat) (p : Key) (different : p.1≠p.2) (rs : Balances)
    (ps outs : List Balances) (valid : Valid rs ps [p.1,p.2]) (hit : rewritten k p ps=some outs) (b : Bool) :
    Allows p outs.flatten b↔Allows p rs b := by
  rw [Allows,BoundaryAgreement.two_port_exact outs.flatten outs p.1 p.2 different
    (rewritten_valid k p rs ps outs valid hit) b,
    Allows,BoundaryAgreement.two_port_exact rs ps p.1 p.2 different valid b]
  obtain ⟨forward,backward⟩ := rewritten_some k p ps outs hit
  constructor
  · intro all q qm
    obtain ⟨o,om,h⟩ := forward q qm
    have eq := summarize_exact k p different q b
    rw [h] at eq
    exact eq.mp (all o om)
  · intro all o om
    obtain ⟨q,qm,h⟩ := backward o om
    have eq := summarize_exact k p different q b
    rw [h] at eq
    exact eq.mpr (all q qm)

def rewriteAt (k : Nat) (p : Key) (rs : Balances) : Option Balances :=
  (rewritten k p (BoundaryDiscover.split [p.1,p.2] rs)).map List.flatten

theorem rewrite_relation (k : Nat) (p : Key) (different : p.1≠p.2) (rs : Balances) (b : Bool) :
    OptionAllows p (rewriteAt k p rs) b↔Allows p rs b := by
  let ps := BoundaryDiscover.split [p.1,p.2] rs
  have valid := BoundaryDiscover.valid [p.1,p.2] rs
  cases h : rewritten k p ps with
  | none =>
    have fail := rewritten_failure k p ps h
    obtain ⟨q,qm,hq⟩ := fail
    have no := summarize_exact k p different q b
    rw [hq] at no
    constructor
    · simp [rewriteAt,ps,h,OptionAllows]
    · rintro ⟨a,fit,rel⟩
      have localFit : Allows p q b := ⟨a,fun r rm=>fit r ((BoundaryDiscover.piece_sublist [p.1,p.2] rs qm).subset rm),rel⟩
      exact (no.mpr localFit).elim
  | some outs =>
    simpa [rewriteAt,ps,h,OptionAllows] using rewritten_relation k p different rs ps outs valid h b

def OptionSat (rs : Option Balances) : Prop :=
  match rs with
  | none => False
  | some out => ∃ a : Nat→Bool,HoldsBalances a out

theorem rewrite_exact (k : Nat) (p : Key) (different : p.1≠p.2) (rs : Balances) :
    OptionSat (rewriteAt k p rs)↔∃ a : Nat→Bool,HoldsBalances a rs := by
  have h (b : Bool) := rewrite_relation k p different rs b
  cases out : rewriteAt k p rs with
  | none =>
    simp only [OptionSat,false_iff]
    rintro ⟨a,fit⟩
    exact (by simpa [out,OptionAllows] using h (edgeBit a p) |>.mpr ⟨a,fit,rfl⟩ : False)
  | some q =>
    constructor
    · rintro ⟨a,fit⟩
      obtain ⟨b,yes,_⟩ := (h (edgeBit a p)).mp (by simpa [out,OptionAllows] using (show Allows p q (edgeBit a p) from ⟨a,fit,rfl⟩))
      exact ⟨b,yes⟩
    · rintro ⟨a,fit⟩
      have localFit := (h (edgeBit a p)).mpr ⟨a,fit,rfl⟩
      obtain ⟨b,yes,_⟩ := (show Allows p q (edgeBit a p) from by simpa [out,OptionAllows] using localFit)
      exact ⟨b,yes⟩

theorem rewritten_mass (k : Nat) (p : Key) (ps outs : List Balances)
    (hit : rewritten k p ps=some outs) (nonempty : ∀ q∈ps,q≠[]) :
    Articulation.mass outs≤Articulation.mass ps := by
  by_cases all : (reports k p ps).all Option.isSome=true
  · have eq : (reports k p ps).map (fun x=>x.getD [])=outs := by simpa [rewritten,all] using hit
    rw [←eq,Articulation.mass,Articulation.mass,reports,List.map_map,List.map_map]
    apply List.sum_le_sum
    intro q qm
    change ((summarize k p q).getD []).length≤q.length
    cases h : summarize k p q with
    | none => simp
    | some out => exact summarize_count k p q out (nonempty q qm) h
  · simp [rewritten,all] at hit

theorem rewrite_some (k : Nat) (p : Key) (rs out : Balances) (hit : rewriteAt k p rs=some out) :
    ∃ outs,rewritten k p (BoundaryDiscover.split [p.1,p.2] rs)=some outs ∧ out=outs.flatten := by
  cases h : rewritten k p (BoundaryDiscover.split [p.1,p.2] rs) with
  | none => simp [rewriteAt,h] at hit
  | some outs => exact ⟨outs,rfl,by simpa [rewriteAt,h] using hit.symm⟩

theorem rewrite_count (k : Nat) (p : Key) (rs out : Balances) (hit : rewriteAt k p rs=some out) :
    out.length≤rs.length := by
  obtain ⟨outs,report,eq⟩ := rewrite_some k p rs out hit
  subst out
  rw [List.length_flatten]
  have ne : ∀ q∈BoundaryDiscover.split [p.1,p.2] rs,q≠[] := by
    intro q qm
    exact (by simpa [List.isEmpty_iff] using (List.mem_filter.mp qm).2)
  exact (rewritten_mass k p _ outs report ne).trans (BoundaryDiscover.split_mass [p.1,p.2] rs)

theorem rewrite_row (k : Nat) (p : Key) (rs out : Balances) (hit : rewriteAt k p rs=some out)
    {r : Vertices} (rm : r∈out) :
    r∈rs∨r=ModFour.pinRow (p,false)∨r=ModFour.pinRow (p,true) := by
  obtain ⟨outs,report,eq⟩ := rewrite_some k p rs out hit
  rw [eq] at rm
  obtain ⟨o,om,ro⟩ := List.mem_flatten.mp rm
  obtain ⟨q,qm,h⟩ := (rewritten_some k p _ outs report).2 o om
  rcases summarize_row k p q o h ro with inBank|fixed
  · exact Or.inl ((BoundaryDiscover.piece_sublist [p.1,p.2] rs qm).subset inBank)
  · exact Or.inr fixed
#print axioms local_query_exact
#print axioms summarize_exact
#print axioms summarize_shape
#print axioms rewrite_relation
#print axioms rewrite_exact
#print axioms rewrite_count
#print axioms rewrite_row

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryProjection

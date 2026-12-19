import ResidualNAEQuadraticSignedBalanceBoundaryProjectionClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleTable

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encBalances encVertices)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev Ports := Nat×Nat×Nat
abbrev Pattern := Bool×Bool
abbrev Mask := Bool×Bool×Bool×Bool

def patterns : List Pattern := [(false,false),(false,true),(true,false),(true,true)]

def allows (mask : Mask) (p : Pattern) : Bool :=
  match p with
  | (false,false) => mask.1
  | (false,true) => mask.2.1
  | (true,false) => mask.2.2.1
  | (true,true) => mask.2.2.2

def permitted (mask : Mask) : List Pattern := patterns.filter (allows mask)

def forbiddenRow (p : Pattern) : Vertices := [(0,true),(1,!p.1),(2,!p.2)]

/-- Express a complete complement-invariant ternary relation on canonical
labels. The empty relation is an immediate contradiction. -/
def canonical (mask : Mask) : Option Balances :=
  match permitted mask with
  | [] => none
  | [a] => some [ModFour.pinRow ((0,1),a.1),ModFour.pinRow ((0,2),a.2)]
  | [a,b] =>
    if a.1==b.1 then some [ModFour.pinRow ((0,1),a.1)]
    else if a.2==b.2 then some [ModFour.pinRow ((0,2),a.2)]
    else some [ModFour.pinRow ((1,2),a.1 ^^ a.2)]
  | [_,_,_] => some ((patterns.filter (fun p=> !allows mask p)).map forbiddenRow)
  | _ => some []

def assignment (p : Pattern) (x : Nat) : Bool :=
  if x=0 then false else if x=1 then p.1 else p.2

def OptionHolds (a : Nat→Bool) (rs : Option Balances) : Prop :=
  match rs with
  | none => False
  | some out => HoldsBalances a out

def check (m : Mask) (p : Pattern) : Bool :=
  match canonical m with
  | none => false
  | some rs => rs.all (fun r=>decide (|tally (assignment p) r|≤1))

theorem check_exact (m : Mask) (p : Pattern) : check m p=allows m p := by
  have all : ∀ m : Mask,∀ p : Pattern,check m p=allows m p := by decide +kernel
  exact all m p

theorem canonical_exact (m : Mask) (p : Pattern) :
    OptionHolds (assignment p) (canonical m)↔allows m p=true := by
  rw [←check_exact m p]
  cases h : canonical m with
  | none => simp [OptionHolds,check,h]
  | some rs => simp [OptionHolds,check,h,HoldsBalances,List.all_eq_true]

def canonicalShape (m : Mask) : Bool :=
  match canonical m with
  | none => true
  | some rs => decide (rs.length≤2) && rs.all (fun r=>decide (r.length≤3) && r.all (fun l=>decide (l.1≤2)))

theorem canonical_shape_checked (m : Mask) : canonicalShape m=true := by
  have all : ∀ m : Mask,canonicalShape m=true := by decide +kernel
  exact all m

theorem canonical_shape (m : Mask) (rs : Balances) (hit : canonical m=some rs) :
    rs.length≤2 ∧ ∀ r∈rs,r.length≤3 ∧ ∀ l∈r,l.1≤2 := by
  have check := canonical_shape_checked m
  simpa [canonicalShape,hit,Bool.and_eq_true_iff,List.all_eq_true] using check

def port (t : Ports) (x : Nat) : Nat :=
  if x=0 then t.1 else if x=1 then t.2.1 else t.2.2

def transfer (t : Ports) (r : Vertices) : Vertices := r.map (fun l=>(port t l.1,l.2))

def transferBank (t : Ports) (rs : Balances) : Balances := rs.map (transfer t)

def emit (t : Ports) (m : Mask) : Option Balances := (canonical m).map (transferBank t)

def patternOf (t : Ports) (a : Nat→Bool) : Pattern :=
  (edgeBit a (t.1,t.2.1),edgeBit a (t.1,t.2.2))

theorem transfer_tally (t : Ports) (a : Nat→Bool) (r : Vertices) :
    tally a (transfer t r)=tally (a ∘ port t) r := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    change tally a ((port t l.1,l.2)::transfer t ls)=_
    rw [tally_cons,tally_cons,ih]
    rfl

theorem transfer_exact (t : Ports) (a : Nat→Bool) (rs : Balances) :
    HoldsBalances a (transferBank t rs)↔HoldsBalances (a ∘ port t) rs := by
  simp only [transferBank,HoldsBalances,List.forall_mem_map,transfer_tally]

theorem normalized_pull (t : Ports) (a : Nat→Bool) :
    Articulation.normalize 0 (a ∘ port t)=assignment (patternOf t a) := by
  funext x
  by_cases h0 : x=0
  · subst x
    simp [Articulation.normalize_at,assignment]
  · by_cases h1 : x=1
    · subst x
      simp [Articulation.normalize,assignment,patternOf,port,edgeBit,Bool.xor_comm]
    · simp [Articulation.normalize,assignment,patternOf,port,h0,h1,edgeBit,Bool.xor_comm]

theorem normalize_exact (root : Nat) (a : Nat→Bool) (rs : Balances) :
    HoldsBalances (Articulation.normalize root a) rs↔HoldsBalances a rs := by
  constructor
  · intro fit r rm
    have h := fit r rm
    cases e : a root with
    | false =>
      have eq : Articulation.normalize root a=a := by funext x; simp [Articulation.normalize,e]
      rwa [eq] at h
    | true =>
      have eq : Articulation.normalize root a=(fun x=> !a x) := by funext x; simp [Articulation.normalize,e]
      rw [eq,Articulation.flip_assignment_tally,abs_neg] at h
      exact h
  · exact Articulation.normalize_fit root a rs

theorem emit_exact (t : Ports) (m : Mask) (a : Nat→Bool) :
    OptionHolds a (emit t m)↔allows m (patternOf t a)=true := by
  rw [←canonical_exact m (patternOf t a)]
  cases h : canonical m with
  | none => simp [emit,h,OptionHolds]
  | some rs =>
    simp only [emit,h,Option.map_some,OptionHolds]
    rw [transfer_exact,←normalized_pull,normalize_exact]

theorem emit_count (t : Ports) (m : Mask) (out : Balances) (hit : emit t m=some out) :
    out.length≤2 := by
  cases h : canonical m with
  | none => simp [emit,h] at hit
  | some rs =>
    have eq : transferBank t rs=out := by simpa [emit,h] using hit
    subst out
    simp [transferBank,(canonical_shape m rs h).1]

theorem emit_row (t : Ports) (m : Mask) (out : Balances) (hit : emit t m=some out)
    {r : Vertices} (rm : r∈out) : r.length≤3 ∧ ∀ l∈r,l.1∈[t.1,t.2.1,t.2.2] := by
  cases h : canonical m with
  | none => simp [emit,h] at hit
  | some rs =>
    have eq : transferBank t rs=out := by simpa [emit,h] using hit
    subst out
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
    have shape := (canonical_shape m rs h).2 q qm
    refine ⟨by simpa [transfer] using shape.1,?_⟩
    intro l lm
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp lm
    by_cases h0 : x.1=0
    · simp [port,h0]
    · by_cases h1 : x.1=1 <;> simp [port,h0,h1]

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev T := encPair N (encPair N N)
private abbrev M := encPair B (encPair B (encPair B B))
private abbrev O := encOption RS

theorem canonical_poly : ComputableInPolyTime canonical M O :=
  ComputableInPolyTime.of_finite _

theorem port_poly : ComputableInPolyTime (fun p : Ports×Nat=>port p.1 p.2) (encPair T N) N := by
  let t := fst T N
  let x := snd T N
  refine ((beq x (const 0)).ite t.fst' ((beq x (const 1)).ite t.snd'.fst' t.snd'.snd')).of_enc_eq ?_
  intro p
  by_cases h0 : p.2=0
  · simp [port,h0]
  · by_cases h1 : p.2=1 <;> simp [port,h0,h1]

theorem transfer_poly : ComputableInPolyTime (fun p : Ports×Vertices=>transfer p.1 p.2) (encPair T R) R := by
  let ctx := fst (encPair T R) L
  let l := snd (encPair T R) L
  have body : ComputableInPolyTime (fun q : (Ports×Vertices)×Vertex=>(port q.1.1 q.2.1,q.2.2))
      (encPair (encPair T R) L) L :=
    (port_poly.comp (ctx.fst'.prod l.fst')).prod l.snd'
  exact mapWithInput (f:=fun (p : Ports×Vertices) (l : Vertex)=>(port p.1 l.1,l.2)) (snd T R) body

theorem transfer_bank_poly : ComputableInPolyTime (fun p : Ports×Balances=>transferBank p.1 p.2) (encPair T RS) RS :=
  mapWithInput (f:=fun (p : Ports×Balances) r=>transfer p.1 r) (snd T RS)
    (transfer_poly.comp ((fst (encPair T RS) R).fst'.prod (snd (encPair T RS) R)))

attribute [local irreducible] canonical in
theorem emit_poly : ComputableInPolyTime (fun p : Ports×Mask=>emit p.1 p.2) (encPair T M) O :=
  optionMapWithInput (f:=fun (p : Ports×Mask) rs=>transferBank p.1 rs)
    (canonical_poly.comp (snd T M))
    (transfer_bank_poly.comp ((fst (encPair T M) RS).fst'.prod (snd (encPair T M) RS)))

#print axioms canonical_exact
#print axioms canonical_shape
#print axioms emit_exact
#print axioms emit_count
#print axioms emit_row
#print axioms emit_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleTable

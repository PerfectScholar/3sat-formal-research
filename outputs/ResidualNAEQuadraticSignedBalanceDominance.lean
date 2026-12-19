import ResidualNAEQuadraticSignedBalanceClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Dominance

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encVertices encBalances)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations pins_hold)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def rest (r : Vertices) (l : Vertex) : Vertices := r.filter (· != l)
def same (a : Nat→Bool) (l : Vertex) (r : Vertices) : Nat :=
  ((rest r l).filter (fun q=>l.eval a==q.eval a)).length

def pins (r : Vertices) (l : Vertex) : List Pin := (rest r l).map (signedPin l)

theorem product_sign (a : Nat→Bool) (l q : Vertex) :
    sign a l*sign a q=if l.eval a==q.eval a then 1 else -1 := by
  unfold sign
  cases l.eval a <;> cases q.eval a <;> decide

theorem identity (a : Nat→Bool) (l : Vertex) (r : Vertices) :
    sign a l*tally a r=(r.length:Int)-2*((rest r l).length:Int)+2*(same a l r:Int) := by
  induction r with
  | nil => simp [tally,rest,same]
  | cons q rs ih =>
    rw [tally_cons,mul_add,ih,product_sign]
    by_cases h : q=l
    · subst q
      simp [rest,same]
      omega
    · cases agrees : (l.eval a==q.eval a) <;>
        simp [rest,same,h,agrees] <;> omega

theorem zero_same (a : Nat→Bool) (r : Vertices) (l : Vertex) :
    same a l r=0↔(equations (pins r l)).Holds a := by
  rw [←Constraint.count_zero_iff]
  simp only [same,pins,Trace.badCount,List.filter_map,List.length_map,Function.comp_def,signed_bad]

theorem heavy_exact (a : Nat→Bool) (r : Vertices) (l : Vertex)
    (heavy : 2*(rest r l).length≤r.length) :
    |tally a r|≤1↔r.length≤2*(rest r l).length+1 ∧ (equations (pins r l)).Holds a := by
  have unit : |sign a l|=1 := by unfold sign; split <;> norm_num
  have id := identity a l r
  have absSame : |sign a l*tally a r|=|tally a r| := by rw [abs_mul,unit,one_mul]
  rw [←absSame,abs_le,←zero_same]
  omega

def heavy (r : Vertices) (l : Vertex) : Bool := decide (2*(rest r l).length≤r.length)

abbrev RowResult := Bool×(List Pin×Balances)

def classify (r : Vertices) : RowResult :=
  match r.find? (heavy r) with
  | none => (true,[],[r])
  | some l => (decide (r.length≤2*(rest r l).length+1),pins r l,[])

def Models (c : RowResult) (a : Nat→Bool) : Prop :=
  c.1=true ∧ (equations c.2.1).Holds a ∧ HoldsBalances a c.2.2

theorem classify_exact (a : Nat→Bool) (r : Vertices) : Models (classify r) a↔|tally a r|≤1 := by
  cases h : r.find? (heavy r) with
  | none => simp [classify,h,Models,HoldsBalances,pins_hold]
  | some l =>
    have weight : 2*(rest r l).length≤r.length := of_decide_eq_true (List.find?_some (p:=heavy r) h)
    rw [heavy_exact a r l weight]
    simp [classify,h,Models,HoldsBalances]

def classifyAll (rs : Balances) : RowResult :=
  ((rs.map classify).all Prod.fst,(rs.map classify).flatMap (fun q=>q.2.1),
    (rs.map classify).flatMap (fun q=>q.2.2))

theorem classify_all_exact (a : Nat→Bool) (rs : Balances) :
    Models (classifyAll rs) a↔HoldsBalances a rs := by
  induction rs with
  | nil => simp [classifyAll,Models,HoldsBalances,pins_hold]
  | cons r rs ih =>
    rw [HoldsBalances,List.forall_mem_cons]
    change Models (classifyAll (r::rs)) a↔|tally a r|≤1 ∧ HoldsBalances a rs
    rw [←classify_exact a r,←ih]
    simp only [classifyAll,Models,List.map_cons,List.all_cons,List.flatMap_cons,
      Bool.and_eq_true,Constraint.append_pins,HoldsBalances,List.forall_mem_append]
    tauto

theorem classify_positions (r : Vertices) : positions (classify r).2.2≤r.length := by
  cases h : r.find? (heavy r) <;> simp [classify,h,positions]

theorem classify_progress (r : Vertices) (h : (classify r).2.2≠[r]) :
    (classify r).2.2=[] := by
  cases find : r.find? (heavy r) with
  | none => exact (h (by simp [classify,find])).elim
  | some l => simp [classify,find]

theorem classify_retained (r : Vertices) : (classify r).2.2⊆[r] := by
  cases h : r.find? (heavy r) <;> simp [classify,h]

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev Ls := encVertices
private abbrev Bs := encBalances
private abbrev Ps := encPins
private abbrev C := encPair Ls L
abbrev encResult := encPair B (encPair Ps Bs)
private abbrev R := encResult

theorem rest_poly : ComputableInPolyTime (fun p : Vertices×Vertex=>rest p.1 p.2) C Ls := by
  let src := fst C L
  let q := snd C L
  exact filterWithInput (test:=fun p q=>q != p.2) (fst Ls L) (bool_not.comp (beq q src.snd'))

theorem pins_poly : ComputableInPolyTime (fun p : Vertices×Vertex=>pins p.1 p.2) C Ps := by
  let x := (fst C L).snd'
  let y := snd C L
  exact mapWithInput (f:=fun (p : Vertices×Vertex) q=>signedPin p.2 q)
    rest_poly (signed_pin_poly.comp (x.prod y))

theorem heavy_poly : ComputableInPolyTime (fun p : Vertices×Vertex=>heavy p.1 p.2) C B := by
  let n := (length_list_binary L).comp (fst Ls L)
  let k := (length_list_binary L).comp rest_poly
  exact binary_le' (binary_mul' (const 2) k) n

theorem classify_poly : ComputableInPolyTime classify Ls R := by
  let found := findWithInput (test:=heavy) (id' (encIn:=Ls)) heavy_poly
  let n := (length_list_binary L).comp (fst Ls L)
  let k := (length_list_binary L).comp rest_poly
  let valid := binary_le' n (binary_add' (binary_mul' (const 2) k) (const 1))
  let out := valid.prod (pins_poly.prod (const (encOut:=Bs) []))
  let fallback := (const (encOut:=B) true).prod ((const (encOut:=Ps) []).prod (cons' id' (const (encOut:=Bs) [])))
  have result := optionElimWithInput (body:=fun (r : Vertices) l=>
    (decide (r.length≤2*(rest r l).length+1),pins r l,([] : Balances))) found fallback out
  exact result.of_enc_eq (fun r=>by cases h : r.find? (heavy r) <;> simp [classify,h])

theorem classify_all_poly : ComputableInPolyTime classifyAll Bs R := by
  let rows := map classify_poly
  let ok := allWithInput (test:=fun (_ : Balances) q=>q.1) rows (snd Bs R).fst'
  let ps := flatMapWithInput (f:=fun (_ : Balances) q=>q.2.1) rows (snd Bs R).snd'.fst'
  let rem := flatMapWithInput (f:=fun (_ : Balances) q=>q.2.2) rows (snd Bs R).snd'.snd'
  exact ok.prod (ps.prod rem)

#print axioms heavy_exact
#print axioms classify_exact
#print axioms classify_all_exact
#print axioms classify_all_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Dominance



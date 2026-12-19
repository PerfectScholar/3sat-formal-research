import ResidualNAEQuadraticSignedBalanceJointReachNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.RankTwo

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open Gram (spinVal)
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

abbrev Cell := Vertices×Nat

def scope (rs : Balances) : List Nat := (rs.flatMap (List.map Prod.fst)).dedup

def cells (rs : Balances) : List Cell := rs.flatMap (fun r=>(scope rs).map (r,·))

theorem cell_mem (rs : Balances) (p : Cell) : p∈cells rs↔p.1∈rs ∧ p.2∈scope rs := by
  rcases p with ⟨r,n⟩
  simp [cells,List.mem_flatMap]

theorem cover (rs : Balances) (r : Vertices) (hr : r∈rs) : r.map Prod.fst⊆scope rs := by
  intro x hx
  exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,hr,hx⟩)

def coeff (p : Cell) : Int := Gram.coefficient p.1 p.2
def live (p : Cell) : Bool := coeff p != 0

def determinant (p q : Cell) : Int :=
  coeff p*coeff q-coeff (p.1,q.2)*coeff (q.1,p.2)

def independent (p q : Cell) : Bool := determinant p q != 0

def leftFactor (p q : Cell) (r : Vertices) : Int :=
  coeff (r,p.2)*coeff q-coeff (r,q.2)*coeff (q.1,p.2)

def rightFactor (p q : Cell) (r : Vertices) : Int :=
  coeff p*coeff (r,q.2)-coeff (p.1,q.2)*coeff (r,p.2)

def inSpan (p q t : Cell) : Bool :=
  determinant p q*coeff t==
    leftFactor p q t.1*coeff (p.1,t.2)+rightFactor p q t.1*coeff (q.1,t.2)

def first (cs : List Cell) : Option Cell := cs.find? live
def second (cs : List Cell) (p : Cell) : Option Cell := cs.find? (independent p)

def allEven (rs : Balances) : Bool := rs.all (fun r=>decide (r.length%2=0))

def rankAtMostTwo (rs : Balances) : Prop :=
  ∀ p∈cells rs, ∀ q∈cells rs, ∀ t∈cells rs, inSpan p q t=true

def scan (cs : List Cell) : Option Balances :=
  match first cs with
  | none => some []
  | some p =>
    match second cs p with
    | none => some [p.1]
    | some q => if cs.all (inSpan p q) then some [p.1,q.1] else none

def reduce (rs : Balances) : Option Balances :=
  if allEven rs then scan (cells rs) else none

theorem tally_relation (rs : Balances) (a : Nat→Bool) (r u v : Vertices)
    (hr : r∈rs) (hu : u∈rs) (hv : v∈rs) (d b c : Int)
    (rel : ∀ n∈scope rs,d*Gram.coefficient r n=b*Gram.coefficient u n+c*Gram.coefficient v n) :
    d*tally a r=b*tally a u+c*tally a v := by
  let ns := scope rs
  have nd : ns.Nodup := List.nodup_dedup _
  rw [←Gram.coefficient_sum a r ns nd (cover rs r hr),←Gram.coefficient_sum a u ns nd (cover rs u hu),
    ←Gram.coefficient_sum a v ns nd (cover rs v hv)]
  simp only [←List.sum_map_mul_left,←List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro n hn
  have eq := rel n hn
  calc
    d*(Gram.coefficient r n*spinVal (a n))=(d*Gram.coefficient r n)*spinVal (a n) := by ring
    _=(b*Gram.coefficient u n+c*Gram.coefficient v n)*spinVal (a n) := by rw [eq]
    _=b*(Gram.coefficient u n*spinVal (a n))+c*(Gram.coefficient v n*spinVal (a n)) := by ring

theorem zero_bank (rs : Balances) (a : Nat→Bool) (h : first (cells rs)=none) :
    HoldsBalances a rs := by
  intro r rm
  have zero : ∀ n∈scope rs,Gram.coefficient r n=0 := by
    intro n nm
    have cell : (r,n)∈cells rs := (cell_mem rs _).mpr ⟨rm,nm⟩
    have no := List.find?_eq_none.mp h _ cell
    simpa [live,coeff] using no
  have sum := Gram.coefficient_sum a r (scope rs) (List.nodup_dedup _) (cover rs r rm)
  have allzero : ((scope rs).map (fun n=>Gram.coefficient r n*spinVal (a n))).sum=0 := by
    apply List.sum_eq_zero
    intro z zm
    obtain ⟨n,nm,rfl⟩ := List.mem_map.mp zm
    simp [zero n nm]
  rw [allzero] at sum
  simp [←sum]

theorem one_bank (rs : Balances) (a : Nat→Bool) {p : Cell} (even : allEven rs=true)
    (hp : first (cells rs)=some p) (hs : second (cells rs) p=none) :
    HoldsBalances a [p.1]↔HoldsBalances a rs := by
  have pm := (cell_mem rs p).mp (List.mem_of_find?_eq_some hp)
  have nz : coeff p≠0 := by simpa [live] using List.find?_some (p:=live) hp
  have evenP := of_decide_eq_true ((List.all_eq_true.mp even) p.1 pm.1)
  constructor
  · intro fit r rm
    have zero := even_zero a p.1 evenP (fit p.1 (by simp))
    have rel : ∀ n∈scope rs,coeff p*Gram.coefficient r n=
        coeff (r,p.2)*Gram.coefficient p.1 n+0*Gram.coefficient p.1 n := by
      intro n nm
      have no := List.find?_eq_none.mp hs (r,n) ((cell_mem rs _).mpr ⟨rm,nm⟩)
      have h : determinant p (r,n)=0 := by simpa [independent] using no
      change coeff p*coeff (r,n)=coeff (r,p.2)*coeff (p.1,n)+0*coeff (p.1,n)
      simp only [zero_mul,add_zero]
      exact (sub_eq_zero.mp h).trans (mul_comm _ _)
    have eq := tally_relation rs a r p.1 p.1 rm pm.1 pm.1 (coeff p) (coeff (r,p.2)) 0 rel
    rw [zero,mul_zero,mul_zero,add_zero] at eq
    have zr := (mul_eq_zero.mp eq).resolve_left nz
    simp [zr]
  · intro fit r rm
    have e : r=p.1 := by simpa using rm
    subst r
    exact fit _ pm.1

theorem two_bank (rs : Balances) (a : Nat→Bool) {p q : Cell} (even : allEven rs=true)
    (hp : first (cells rs)=some p) (hq : second (cells rs) p=some q)
    (span : (cells rs).all (inSpan p q)=true) :
    HoldsBalances a [p.1,q.1]↔HoldsBalances a rs := by
  have pm := (cell_mem rs p).mp (List.mem_of_find?_eq_some hp)
  have qm := (cell_mem rs q).mp (List.mem_of_find?_eq_some hq)
  have nz : determinant p q≠0 := by simpa [independent] using List.find?_some (p:=independent p) hq
  have evenP := of_decide_eq_true ((List.all_eq_true.mp even) p.1 pm.1)
  have evenQ := of_decide_eq_true ((List.all_eq_true.mp even) q.1 qm.1)
  constructor
  · intro fit r rm
    have zp := even_zero a p.1 evenP (fit p.1 (by simp))
    have zq := even_zero a q.1 evenQ (fit q.1 (by simp))
    have rel : ∀ n∈scope rs,determinant p q*Gram.coefficient r n=
        leftFactor p q r*Gram.coefficient p.1 n+rightFactor p q r*Gram.coefficient q.1 n := by
      intro n nm
      have h := List.all_eq_true.mp span (r,n) ((cell_mem rs _).mpr ⟨rm,nm⟩)
      exact beq_iff_eq.mp h
    have eq := tally_relation rs a r p.1 q.1 rm pm.1 qm.1 (determinant p q) (leftFactor p q r) (rightFactor p q r) rel
    rw [zp,zq,mul_zero,mul_zero,add_zero] at eq
    have zr := (mul_eq_zero.mp eq).resolve_left nz
    simp [zr]
  · intro fit r rm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rm
    rcases rm with h|h
    · exact fit r (h.symm ▸ pm.1)
    · exact fit r (h.symm ▸ qm.1)

theorem reduce_exact (rs out : Balances) (hit : reduce rs=some out) (a : Nat→Bool) :
    HoldsBalances a out↔HoldsBalances a rs := by
  by_cases even : allEven rs=true
  · cases hp : first (cells rs) with
    | none =>
      have h : []=out := by simpa [reduce,even,scan,hp] using hit
      subst out
      constructor
      · intro _; exact zero_bank rs a hp
      · intro _; simp [Constraint.HoldsBalances]
    | some p =>
      cases hq : second (cells rs) p with
      | none =>
        have h : [p.1]=out := by simpa [reduce,even,scan,hp,hq] using hit
        subst out
        exact one_bank rs a even hp hq
      | some q =>
        by_cases span : (cells rs).all (inSpan p q)=true
        · have h : [p.1,q.1]=out := by simpa [reduce,even,scan,hp,hq,span] using hit
          subst out
          exact two_bank rs a even hp hq span
        · simp [reduce,even,scan,hp,hq,span] at hit
  · simp [reduce,even] at hit

theorem reduce_shape (rs out : Balances) (hit : reduce rs=some out) : out⊆rs ∧ out.length≤2 := by
  by_cases even : allEven rs=true
  · cases hp : first (cells rs) with
    | none =>
      have h : []=out := by simpa [reduce,even,scan,hp] using hit
      subst out
      simp
    | some p =>
      have pm := (cell_mem rs p).mp (List.mem_of_find?_eq_some hp)
      cases hq : second (cells rs) p with
      | none =>
        have h : [p.1]=out := by simpa [reduce,even,scan,hp,hq] using hit
        subst out
        simp [pm.1]
      | some q =>
        have qm := (cell_mem rs q).mp (List.mem_of_find?_eq_some hq)
        by_cases span : (cells rs).all (inSpan p q)=true
        · have h : [p.1,q.1]=out := by simpa [reduce,even,scan,hp,hq,span] using hit
          subst out
          simp [pm.1,qm.1]
        · simp [reduce,even,scan,hp,hq,span] at hit
  · simp [reduce,even] at hit

theorem reduce_covered (rs : Balances) (even : allEven rs=true) (rank : rankAtMostTwo rs) :
    ∃ out,reduce rs=some out := by
  cases hp : first (cells rs) with
  | none => exact ⟨[],by simp [reduce,even,scan,hp]⟩
  | some p =>
    cases hq : second (cells rs) p with
    | none => exact ⟨[p.1],by simp [reduce,even,scan,hp,hq]⟩
    | some q =>
      have span : (cells rs).all (inSpan p q)=true := List.all_eq_true.mpr
        (rank p (List.mem_of_find?_eq_some hp) q (List.mem_of_find?_eq_some hq))
      exact ⟨[p.1,q.1],by simp [reduce,even,scan,hp,hq,span]⟩

def solveSmall (rs : Balances) : Bool :=
  match rs with
  | [] => true
  | [r] => Reach.decideRow r
  | r::s::_ => JointReach.decideJoint r s

theorem solve_small_exact (rs : Balances) (small : rs.length≤2) :
    solveSmall rs=true↔∃ a : Nat→Bool,HoldsBalances a rs := by
  cases rs with
  | nil => simp [solveSmall,Constraint.HoldsBalances]
  | cons r rs =>
    cases rs with
    | nil => simpa [solveSmall,Constraint.HoldsBalances] using Reach.decide_row_exact r
    | cons s rs =>
      have empty : rs=[] := by simp only [List.length_cons] at small; exact List.length_eq_zero_iff.mp (by omega)
      subst rs
      simpa [solveSmall,Constraint.HoldsBalances] using JointReach.decide_joint_exact r s

def solve (rs : Balances) : Option Bool := (reduce rs).map solveSmall

theorem solve_exact (rs : Balances) (b : Bool) (hit : solve rs=some b) :
    b=true↔∃ a : Nat→Bool,HoldsBalances a rs := by
  cases h : reduce rs with
  | none => simp [solve,h] at hit
  | some out =>
    have ans : solveSmall out=b := by simpa [solve,h] using hit
    rw [←ans,solve_small_exact out (reduce_shape rs out h).2]
    exact exists_congr (reduce_exact rs out h)

theorem solve_covered (rs : Balances) (even : allEven rs=true) (rank : rankAtMostTwo rs) :
    ∃ b,solve rs=some b := by
  obtain ⟨out,hit⟩ := reduce_covered rs even rank
  exact ⟨solveSmall out,by simp [solve,hit]⟩

#print axioms tally_relation
#print axioms reduce_exact
#print axioms reduce_shape
#print axioms reduce_covered
#print axioms solve_exact
#print axioms solve_covered

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.RankTwo

import ResidualNAEQuadraticSignedBalanceParityClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.AffineProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equation equations pins_hold)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open Constraint (Balances HoldsBalances encVertices encBalances)
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

/-- A balanced even row has half its literal values true. Hence it has a
canonical affine shadow, including every occurrence and each literal sign. -/
def odd (n : Nat) : Bool := decide (n%2=1)

def rhs (r : Vertices) : Bool :=
  odd (r.length/2) ^^ odd (r.countP (fun l=> !l.2))

def row (r : Vertices) : Eqn := ⟨r.map Prod.fst,rhs r⟩

def evenRows (rs : Balances) : Equations :=
  (rs.filter (fun r=>decide (r.length%2=0))).map row

theorem sum_count {α : Type} (f : α→Bool) (xs : List α) :
    (xs.map f).sum=odd (xs.countP f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [odd,List.countP_cons,Bool.add_eq_xor]
    cases h : f x with
    | false => simp
    | true =>
      simp only [Bool.true_xor,ite_true]
      by_cases k : xs.countP f%2=1
      · have v : (xs.countP f+1)%2≠1 := by omega
        simp [k,v]
      · have v : (xs.countP f+1)%2=1 := by omega
        simp [k,v]

theorem literal_sum (a : Nat→Bool) (l : Vertex) : l.eval a=a l.1+ !l.2 := by
  rcases l with ⟨v,b⟩
  cases b <;> cases hv : a v <;> simp [Literal.eval,hv,Bool.add_eq_xor]

theorem signed_sum (a : Nat→Bool) (r : Vertices) :
    (r.map (Literal.eval a)).sum=((r.map Prod.fst).map a).sum+(r.map (fun l=> !l.2)).sum := by
  induction r with
  | nil => simp
  | cons l r ih =>
    simp only [List.map_cons,List.sum_cons,literal_sum,ih]
    ac_rfl

theorem row_sound (a : Nat→Bool) (r : Vertices) (even : r.length%2=0) (fit : |tally a r|≤1) :
    (row r).Holds a := by
  have zero := even_zero a r even fit
  have count : r.countP (Literal.eval a)=r.length/2 := by unfold tally at zero; omega
  have e := sum_count (Literal.eval a) r
  rw [count,signed_sum,sum_count (fun l : Vertex=> !l.2) r] at e
  unfold row AffineEquation.Holds rhs
  simp only [Bool.add_eq_xor,List.map_map] at e
  simp only [List.map_map]
  cases h : (r.map (a ∘ Prod.fst)).sum <;>
    cases k : odd (r.countP fun l=> !l.2) <;> cases n : odd (r.length/2) <;>
      simp [h,k,n] at e ⊢

theorem even_rows_sound (a : Nat→Bool) (rs : Balances) (fit : HoldsBalances a rs) :
    (evenRows rs).Holds a := by
  intro e used
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp used
  obtain ⟨old,even⟩ := List.mem_filter.mp rm
  exact row_sound a r (of_decide_eq_true even) (fit r old)

def system (s : Feedback.State) : Equations := equations s.1++evenRows s.2

theorem system_sound (s : Feedback.State) (a : Nat→Bool) (fit : Feedback.Models s a) :
    (system s).Holds a := by
  intro e em
  rcases List.mem_append.mp em with old | new
  · exact fit.1 e old
  · exact even_rows_sound a s.2 fit.2 e new

def forces (g : Equations) (p : Pin) : Bool :=
  !(XORSAT.solve (equations [Trace.invert p]++g))

theorem forced_sound (a : Nat→Bool) (g : Equations) (p : Pin)
    (fit : g.Holds a) (h : forces g p=true) : edgeBit a p.1=p.2 := by
  by_contra bad
  have wrong := bne_iff_ne.mpr bad
  have inv : (equations [Trace.invert p]).Holds a := by
    apply (pins_hold _ _).mpr
    intro q qm
    obtain rfl := List.mem_singleton.mp qm
    exact (Trace.invert_holds_iff a p).mpr wrong
  have all : (equations [Trace.invert p]++g).Holds a := by
    intro e em
    rcases List.mem_append.mp em with old | new
    · exact inv e old
    · exact fit e new
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,all⟩
  simp [forces,yes] at h

def forcePool (ns : List Nat) (g : Equations) : List Pin :=
  (Feedback.pool ns).filter (forces g)

def propagateWith (ns : List Nat) (s : Feedback.State) : Option Feedback.State :=
  let g := system s
  if XORSAT.solve g then some ((s.1++forcePool ns g).dedup,s.2) else none

theorem propagate_with_exact (ns : List Nat) (s : Feedback.State) (a : Nat→Bool) :
    Feedback.OptionModels (propagateWith ns s) a↔Feedback.Models s a := by
  cases h : XORSAT.solve (system s) with
  | false =>
    simp only [propagateWith,h,Bool.false_eq_true,ite_false,Feedback.OptionModels,false_iff]
    intro fit
    have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,system_sound s a fit⟩
    rw [h] at yes
    contradiction
  | true =>
    simp only [propagateWith,h,ite_true,Feedback.OptionModels,Feedback.Models]
    rw [pins_hold,pins_hold]
    constructor
    · rintro ⟨fit,bal⟩
      exact ⟨fun p pm=>fit p (List.mem_dedup.mpr (List.mem_append_left _ pm)),bal⟩
    · rintro ⟨fit,bal⟩
      have model := system_sound s a ⟨(pins_hold _ _).mpr fit,bal⟩
      refine ⟨?_,bal⟩
      intro p used
      rcases List.mem_append.mp (List.mem_dedup.mp used) with old | added
      · exact fit p old
      · exact forced_sound a _ p model (List.mem_filter.mp added).2

def propagate (s : Feedback.State) : Option Feedback.State := propagateWith (Feedback.scopeNames s) s

theorem propagate_exact (s : Feedback.State) (a : Nat→Bool) :
    Feedback.OptionModels (propagate s) a↔Feedback.Models s a :=
  propagate_with_exact _ s a

theorem propagate_resources (ns : List Nat) (s out : Feedback.State)
    (hit : propagateWith ns s=some out) (base : s.1⊆Feedback.pool ns) :
    out.1⊆Feedback.pool ns ∧ out.2=s.2 := by
  change (if XORSAT.solve (system s) then some ((s.1++forcePool ns (system s)).dedup,s.2) else none)=some out at hit
  split at hit
  · have eq := Option.some.inj hit
    subst out
    refine ⟨?_,rfl⟩
    intro p pm
    rcases List.mem_append.mp (List.mem_dedup.mp pm) with old | added
    · exact base old
    · exact (List.mem_filter.mp added).1
  · contradiction

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev Ls := encVertices
private abbrev Bs := encBalances
private abbrev Ps := encPins
private abbrev P := encPin
private abbrev G := XORSAT.encoding
private abbrev S := Feedback.encState
private abbrev Ns := encList N
private abbrev O := encOption S

theorem odd_poly : ComputableInPolyTime odd N B :=
  beq (binary_mod' id' (const 2)) (const 1)

theorem rhs_poly : ComputableInPolyTime rhs Ls B := by
  let half := binary_div' (length_list_binary L) (const 2)
  let neg := (length_list_binary L).comp (filter (bool_not.comp (snd N B)))
  have out := bool_xor.comp ((odd_poly.comp half).prod (odd_poly.comp neg))
  refine out.of_enc_eq ?_
  intro r
  change B (odd (r.length/2) ^^ odd (r.countP (fun l=> !l.2))) =
    B (odd (r.length/2) ^^ odd ((r.filter (fun l=> !l.2)).length))
  rw [List.countP_eq_length_filter]

theorem row_poly : ComputableInPolyTime row Ls encEqn :=
  encAffineEquation_mk_polyTime N (map (fst N B)) rhs_poly

theorem even_rows_poly : ComputableInPolyTime evenRows Bs G := by
  let parity := binary_mod' (length_list_binary L) (const 2)
  exact (map row_poly).comp (filter (beq parity (const 0)))

theorem system_poly : ComputableInPolyTime system S G :=
  listAppend' (CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.equations_poly.comp (fst Ps Bs))
    (even_rows_poly.comp (snd Ps Bs))

theorem forces_poly : ComputableInPolyTime (fun p : Equations×Pin=>forces p.1 p.2) (encPair G P) B := by
  let g := fst G P
  let p := snd G P
  let invert := p.fst'.prod (bool_not.comp p.snd')
  let single := cons' invert (const (encOut:=Ps) [])
  let neg := CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.equations_poly.comp single
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp (listAppend' neg g))

theorem force_pool_poly : ComputableInPolyTime (fun p : List Nat×Equations=>forcePool p.1 p.2) (encPair Ns G) Ps := by
  let X := encPair Ns G
  let g := (fst X P).snd'
  let p := snd X P
  exact filterWithInput (test:=fun (p : List Nat×Equations) q=>forces p.2 q)
    (Feedback.pool_poly.comp (fst Ns G)) (forces_poly.comp (g.prod p))

theorem propagate_with_poly : ComputableInPolyTime (fun p : List Nat×Feedback.State=>propagateWith p.1 p.2)
    (encPair Ns S) O := by
  let s := snd Ns S
  let g := system_poly.comp s
  let force := force_pool_poly.comp ((fst Ns S).prod g)
  let base := (AutarkyProfile.dedup_poly P).comp (listAppend' s.fst' force)
  let answer := (optionSome S).comp (base.prod s.snd')
  exact (XORSAT.computableInPolyTime_solve.comp g).ite answer (const none)

theorem propagate_poly : ComputableInPolyTime propagate S O :=
  propagate_with_poly.comp (Feedback.scope_poly.prod id')

#print axioms row_sound
#print axioms system_sound
#print axioms forced_sound
#print axioms propagate_exact
#print axioms propagate_resources
#print axioms propagate_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.AffineProjection






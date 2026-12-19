import ResidualNAEQuadraticSignedBalanceArticulationClosure
import ResidualNAEQuadraticSignedBalanceArticulationDecision

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open Feedback (State Models)
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev W := encList RS
private abbrev M := encPair B W
private abbrev S := Feedback.encState
private abbrev O := encOption B

attribute [local irreducible] splitAt in
theorem useful_poly : ComputableInPolyTime (fun p : Balances×Nat=>useful p.1 p.2) (encPair RS N) B := by
  let parts := split_poly.comp ((snd RS N).prod (fst RS N))
  exact binary_lt' (const 1) ((length_list_binary RS).comp parts)

theorem find_cut_poly : ComputableInPolyTime findCut RS (encOption N) :=
  findWithInput (test:=fun (rs : Balances) v=>useful rs v)
    (CNF.computableInPolyTime_distinctVars N) useful_poly

attribute [local irreducible] splitAt findCut in
theorem refine_bank_poly : ComputableInPolyTime refineBank RS W := by
  let none := cons' (id' (encIn:=RS)) (const [])
  let body := split_poly.comp ((snd RS N).prod (fst RS N))
  refine (optionElimWithInput (body:=fun rs v=>splitAt v rs) find_cut_poly none body).of_enc_eq ?_
  intro rs
  cases h : findCut rs <;> simp [refineBank,h]

theorem advance_poly : ComputableInPolyTime advance W W :=
  flatMapWithInput (f:=fun (_ : Banks) p=>refineBank p) id' (refine_bank_poly.comp (snd W RS))

theorem start_poly : ComputableInPolyTime start RS W :=
  (listIsEmpty' R).ite (const []) (cons' id' (const []))

attribute [local irreducible] advance in
theorem fast_tick_poly : ComputableInPolyTime fastTick M M := by
  let old := snd B W
  let next := advance_poly.comp old
  exact (fst B W).ite id' ((beq next old).prod next)

def cap (rs : Balances) : Nat := 3+(RS rs).length*(2*(RS rs).length+1)

theorem cap_poly : PolyBounded (fun rs : Balances=>(RS rs).length) cap :=
  (PolyBounded.const 3).add (PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 1)))

theorem work_size (rs : Balances) (n : Nat) :
    (W (advance^[n] (start rs))).length≤(RS rs).length*(2*(RS rs).length+1) := by
  let ps := advance^[n] (start rs)
  obtain ⟨massBound,sub⟩ := reachable rs n
  have count : ps.length≤(RS rs).length :=
    ((count_le_mass ps (fun p pm=>(sub p pm).1)).trans massBound).trans (length_le_length_encList R rs)
  have single (p : Balances) (pm : p∈ps) : (RS p).length≤(RS rs).length :=
    length_encList_sublist R (sub p pm).2
  change (W ps).length≤_
  rw [length_encList]
  calc
    _≤(ps.map (fun _=>2*(RS rs).length+1)).sum := by
      apply List.sum_le_sum
      intro p pm
      have hp := single p pm
      omega
    _=ps.length*(2*(RS rs).length+1) := by simp [List.map_const',List.sum_replicate]
    _≤_ := Nat.mul_le_mul_right _ count

theorem cap_reachable (rs : Balances) (n : Nat) :
    (M ((fastTick^[n] (false,start rs)))).length≤cap rs := by
  rw [length_encPair,encBool_apply]
  simp only [List.length_singleton]
  rw [(fast_iterate rs n).1]
  exact Nat.add_le_add_left (work_size rs n) 3

theorem close_poly : ComputableInPolyTime close RS W := by
  let init := (const (encIn:=RS) (encOut:=B) false).prod start_poly
  have loop := iterateWith (step:=fun (_ : Balances) p=>fastTick p) (id' (encIn:=RS))
    (length_list R) init (fast_tick_poly.comp (snd RS M)) cap_poly (fun rs i _=>cap_reachable rs i)
  exact loop.snd'

def solve (k : Nat) (s : State) : Option Bool :=
  decideBanks k (close (Components.prepare (Gram.rows s)))

theorem solve_exact (k : Nat) (s : State) (b : Bool) (hit : solve k s=some b) :
    b=true↔∃ a,Models s a :=
  (decide_banks_exact k _ b hit).trans ((close_exact _).trans (exists_congr (fun a=>
    (Components.prepare_exact (Gram.rows s) a).trans (Gram.models_rows s a))))

theorem solve_covered (k : Nat) (s : State)
    (fits : ∀ p∈close (Components.prepare (Gram.rows s)),(ReducedReach.reduceEven (Gram.rows ([],p))).length≤2) :
    ∃ b,solve k s=some b :=
  decide_banks_covered k _ (fun p pm=>ReducedReach.solve_covered k ([],p) (fits p pm))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) S O :=
  (decide_banks_poly k).comp (close_poly.comp (Components.prepare_poly.comp Gram.rows_poly))

#print axioms advance_poly
#print axioms cap_reachable
#print axioms close_poly
#print axioms solve_exact
#print axioms solve_covered
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation.Closure

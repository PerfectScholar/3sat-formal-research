import ResidualNAEQuadraticSignedBalanceArticulationResources

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encBalances)
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def bankAnswers (k : Nat) (ps : List Balances) : List (Option Bool) :=
  ps.map (fun p=>ReducedReach.solve k ([],p))

def decideBanks (k : Nat) (ps : List Balances) : Option Bool :=
  Components.collect (bankAnswers k ps)

theorem decide_banks_exact (k : Nat) (ps : List Balances) (b : Bool) (hit : decideBanks k ps=some b) :
    b=true↔∀ p∈ps,∃ a : Nat→Bool,HoldsBalances a p := by
  by_cases bad : (some false : Option Bool)∈bankAnswers k ps
  · have bf : b=false := by simpa [decideBanks,Components.collect,bad] using hit.symm
    subst b
    simp only [Bool.false_eq_true,false_iff]
    intro all
    obtain ⟨p,pm,hp⟩ := List.mem_map.mp bad
    exact Bool.false_ne_true ((Components.piece_exact k p false hp).mpr (all p pm))
  · by_cases good : (bankAnswers k ps).all (fun x=>x==some true)=true
    · have bt : b=true := by simpa [decideBanks,Components.collect,bad,good] using hit.symm
      subst b
      refine ⟨fun _ p pm=>?_,fun _=>rfl⟩
      have hm : ReducedReach.solve k ([],p)∈bankAnswers k ps := List.mem_map_of_mem pm
      have yes := beq_iff_eq.mp (List.all_eq_true.mp good _ hm)
      exact (Components.piece_exact k p true yes).mp rfl
    · simp [decideBanks,Components.collect,bad,good] at hit

theorem decide_banks_covered (k : Nat) (ps : List Balances)
    (total : ∀ p∈ps,∃ b,ReducedReach.solve k ([],p)=some b) : ∃ b,decideBanks k ps=some b := by
  by_cases bad : (some false : Option Bool)∈bankAnswers k ps
  · exact ⟨false,by simp [decideBanks,Components.collect,bad]⟩
  · have good : (bankAnswers k ps).all (fun x=>x==some true)=true := by
      apply List.all_eq_true.mpr
      intro x xm
      obtain ⟨p,pm,rfl⟩ := List.mem_map.mp xm
      obtain ⟨b,h⟩ := total p pm
      cases b with
      | false => exact (bad (h ▸ xm)).elim
      | true => simp [h]
    exact ⟨true,by simp [decideBanks,Components.collect,bad,good]⟩

def decideSplit (k v : Nat) (rs : Balances) : Option Bool := decideBanks k (splitAt v rs)

theorem decide_split_exact (k v : Nat) (rs : Balances) (b : Bool) (hit : decideSplit k v rs=some b) :
    b=true↔∃ a : Nat→Bool,HoldsBalances a rs :=
  (decide_banks_exact k _ b hit).trans (split_exact v rs).symm

theorem decide_split_covered (k v : Nat) (rs : Balances)
    (fits : ∀ p∈splitAt v rs,(ReducedReach.reduceEven (Gram.rows ([],p))).length≤2) :
    ∃ b,decideSplit k v rs=some b :=
  decide_banks_covered k _ (fun p pm=>ReducedReach.solve_covered k ([],p) (fits p pm))

private abbrev N := encNat
private abbrev B := encBool
private abbrev RS := encBalances
private abbrev P := encList RS
private abbrev O := encOption B
private abbrev Os := encList O

theorem decide_banks_poly (k : Nat) : ComputableInPolyTime (decideBanks k) P O :=
  Components.collect_poly.comp
    (map ((ReducedReach.solve_poly k).comp ((const (encOut:=encPins) []).prod id')))

theorem decide_split_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×Balances=>decideSplit k p.1 p.2)
    (encPair N RS) O := (decide_banks_poly k).comp split_poly

#print axioms decide_banks_exact
#print axioms decide_split_exact
#print axioms decide_split_covered
#print axioms decide_split_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation

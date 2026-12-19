import ResidualGuardedLayerBankBranchSeparatorSolve

/-! Record the requested local solvers. The cofactor matching test is
performed before making the second request, and a dead phase requests none. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Separator

open Cslib.Logic.PL

def requests (p : Arm) : List Query :=
  let pair := cofactors (p.2,p.1.1)
  let flags := p.1.2
  if flags.1 then
    if flags.2 then
      if pair.1 == pair.2 then [pair.1] else [pair.1,pair.2]
    else [pair.1]
  else
    if flags.2 then [pair.2] else []

def placeReplies (flags : Status) (rs : List (Option Bool)) : Profile :=
  let first := rs.head?.join
  if flags.1 then (first,if flags.2 then rs[1]?.getD first else none)
  else (none,if flags.2 then first else none)

theorem ask_schedule (k : Nat) (p : Arm) :
    ask k p = placeReplies p.1.2 ((requests p).map (Board.run k)) := by
  rcases p with ⟨⟨v,⟨zero,one⟩⟩,q⟩
  cases zero <;> cases one
  · rfl
  · rfl
  · rfl
  · by_cases same : (cofactors (q,v)).1 == (cofactors (q,v)).2 <;>
      simp [ask,askBoth,requests,placeReplies,same]

theorem requests_bound (p : Arm) : (requests p).length ≤ 2 := by
  rcases p with ⟨⟨v,⟨zero,one⟩⟩,q⟩
  cases zero <;> cases one <;> simp [requests]
  split <;> simp

theorem shared_request (q : Query) (v : Nat) (same : cut q (v,false) = cut q (v,true)) :
    (requests ((v,(true,true)),q)).length = 1 := by
  simp [requests,cofactors,same]

def schedule (p : Request) : List Query :=
  let data := prepare p
  let flags := live (data.1,p.2)
  data.2.flatMap (fun arm => requests ((p.2,flags),arm))

theorem schedule_bound (q : Query) (v : Nat) : (schedule (q,v)).length ≤ 2 * (layout q v).numVars := by
  have each (cap : Capture) (as : List Query) :
      (as.flatMap fun arm => requests (cap,arm)).length ≤ 2 * as.length := by
    induction as with
    | nil => simp
    | cons a as ih =>
      simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
        using Nat.add_le_add (requests_bound (cap,a)) ih
  exact (each _ _).trans (Nat.mul_le_mul_left _ (arms_count ..))

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Separator

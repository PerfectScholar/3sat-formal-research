import ResidualAffinePhaseMaskSignedCoverCount

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (deny deny_exact)
open AffineRelativeBasis (holds_append)
open AffineRows (Equations)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def anchor (b : Bool) : Row := [(0,b)]
def branch (i : Nat) : Row := [(0,true),(i+1,true)]
def paired (b : Bool) : Row := [(0,true),(1,b)]
def two : Table := [([],1),(deny (anchor true),-1)]

private theorem anchor_holds (a : Assignment) : (deny (anchor true)).Holds a ↔ a 0 = false := by
  rw [deny_exact]
  simp [anchor,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem branch_holds (a : Assignment) (i : Nat) :
    (deny (branch i)).Holds a ↔ a 0 = false ∧ a (i+1) = false := by
  rw [deny_exact]
  simp [branch,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_false_iff]

private theorem branch_live (i : Nat) : live (deny (branch i),(-1 : Int)) = true :=
  (XORSAT.solve_eq_true_iff _).mpr ⟨fun _ => false,(branch_holds _ i).mpr ⟨rfl,rfl⟩⟩

theorem absorbed_step (i : Nat) : step two (branch i) = two := by
  let A := deny (anchor true)
  let D := deny (branch i)
  have merged : same (D ++ A) D = true := (same_exact ..).mpr fun a => by
    rw [holds_append,branch_holds,anchor_holds]
    tauto
  have back : same D (D ++ A) = true :=
    (same_exact ..).mpr fun a => ((same_exact ..).mp merged a).symm
  have kept : live (D ++ A,1) = true := (XORSAT.solve_eq_true_iff _).mpr
    ⟨fun _ => false,(holds_append ..).mpr ⟨(branch_holds _ i).mpr ⟨rfl,rfl⟩,(anchor_holds _).mpr rfl⟩⟩
  have cutA : same A [] = false := by decide +kernel
  have sepEmpty : same D [] = false := Bool.eq_false_iff.mpr fun h => by
    have yes := ((same_exact ..).mp h (fun _ => true)).mpr (by simp [AffineSystem.Holds])
    exact Bool.false_ne_true ((branch_holds _ i).mp yes).1.symm
  have sepAnchor : same D A = false := Bool.eq_false_iff.mpr fun h => by
    let a : Assignment := fun n => n != 0
    have yes := ((same_exact ..).mp h a).mpr ((anchor_holds _).mpr rfl)
    have impossible := ((branch_holds _ i).mp yes).2
    simp [a] at impossible
  have reverseFalse {F G : Equations} (h : same F G = false) : same G F = false := by
    simp only [same,Bool.and_comm] at h ⊢
    exact h
  have more (F : Equations) (h : same D F = false) : same (D ++ A) F = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact Bool.false_ne_true (h.symm.trans (same_trans back yes))
  change normalize ([([],1),(A,-1)] ++
    ([(D ++ [],-(1 : Int)),(D ++ A,-(-1 : Int))].filter live)) = _
  have keepD : live (D,-1) = true := branch_live i
  simp only [List.append_nil,Int.neg_neg,List.filter_cons,keepD,kept,ite_true,List.filter_nil,List.cons_append,List.nil_append]
  change normalize [([],1),(A,-1),(D,-1),(D ++ A,1)] = _
  simp [normalize,regroup,representatives,List.eraseDupsBy_cons,coefficient,cutA,sepEmpty,sepAnchor,
    more _ sepEmpty,more _ sepAnchor,reverseFalse cutA,reverseFalse sepEmpty,reverseFalse sepAnchor,merged,nonzero,two,A]

theorem arbitrary_tail (is : List Nat) :
    run [] (anchor true :: is.map branch) = two := by
  have first : step (start []) (anchor true) = two := by decide +kernel
  rw [run,List.foldl_cons,first]
  induction is with
  | nil => rfl
  | cons i is ih => simpa only [List.map_cons,List.foldl_cons,absorbed_step] using ih

def probe (b : Bool) : Query := ([],[anchor b,branch 1])
def joint : Query := ([],paired true :: paired false :: [branch 1])

theorem paired_same_answer (a : Assignment) (rest : CNF Nat) :
    CNF.eval a (paired true :: paired false :: rest) = CNF.eval a (anchor true :: rest) := by
  cases h : a 0 <;> cases j : a 1 <;>
    simp [paired,anchor,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,h,j]

theorem opposite_anchor_expands :
    (run (probe true).1 (probe true).2).length = 2 ∧
    (run (probe false).1 (probe false).2).length = 3 :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem identical_answer_different_support :
    (run joint.1 joint.2).length = 6 ∧ (run (probe true).1 (probe true).2).length = 2 :=
  ⟨by decide +kernel,opposite_anchor_expands.1⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Controls

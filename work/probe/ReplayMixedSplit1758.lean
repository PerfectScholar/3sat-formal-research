import ModThreeMixedSplitNative
import ReplayDominanceMixed1757

namespace CanonicalResidual.ModThreeDense.MixedMasks.Split.Replay

open Cslib.Logic.PL Cslib.Complexity
open Signatures (trace prepare)
open CoordinateMasks (coordinates active)
open CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed.Replay
  (wide sharedClause wide_satisfiable)

set_option maxHeartbeats 1300000
set_option maxRecDepth 45000

private def guardedWide : BinaryBankHull.Banks :=
  banks (coordinates wide.width (trace wide.width wide.rows)) [(0,true),(1,true)]

private def expectedWide : CNF Nat :=
  [[(2,false),(3,false)],[(2,false),(4,false)],[(2,false),(5,false)],
   [(3,false),(4,false)],[(3,false),(5,false)],[(4,false),(5,false)]]

private theorem wide_bank_models (a : Nat → Bool) :
    BinaryBankHull.Models guardedWide a ↔ expectedWide.eval a = true := by
  have shape : guardedWide =
      [[[(2,false),(3,false)],[(4,false),(5,false)],[(2,true),(3,false)],[(2,false),(3,true)]],
       [[(2,false),(3,false)],[(4,false),(5,false)],[(4,true),(5,false)],[(4,false),(5,true)]]] := by
    decide +kernel
  rw [shape]
  cases h₂ : a 2 <;> cases h₃ : a 3 <;> cases h₄ : a 4 <;> cases h₅ : a 5 <;>
    simp [BinaryBankHull.Models,expectedWide,CNF.eval_cons,Clause.eval_cons,Literal.eval,h₂,h₃,h₄,h₅]

private theorem wide_banks_thin : ∀ g ∈ guardedWide,∀ d ∈ g,d.length ≤ 2 := by
  decide +kernel

private theorem wide_choice : ∃ g,plan (coordinates wide.width (trace wide.width wide.rows))
    [(0,true),(1,true)] = some g := by
  have closed : BoundaryStates.MajorityClosed (BinaryBankHull.Models guardedWide) := by
    intro a b c ha hb hc
    exact (wide_bank_models _).mpr (BinaryCoreSummary.widthTwo_majority expectedWide
      (by decide +kernel) a b c ((wide_bank_models a).mp ha) ((wide_bank_models b).mp hb)
      ((wide_bank_models c).mp hc))
  have yes := (BinaryBankHull.exactCheck_iff_majority (fs := guardedWide)
    (by decide +kernel) wide_banks_thin).mpr closed
  have ok : ready (coordinates wide.width (trace wide.width wide.rows)) [(0,true),(1,true)] = true := by
    decide +kernel
  have actual : BinaryBankHull.summary guardedWide = some (BinaryBankHull.compact (BinaryBankHull.hull guardedWide)) := by
    simp [BinaryBankHull.summary,yes]
  exact ⟨_,by simpa only [plan,ok,ite_true,guardedWide] using actual⟩

private theorem short_row_available (n : Nat) (c : Clause Nat) (fits : c.length ≤ 2) :
    PairMasks.available (PairMasks.Bucket.Sweep.row n c) = true := by
  let r := PairMasks.Bucket.Sweep.row n c
  let found := active r.coeffs 0
  let support := found.map Prod.snd
  have distinct : support.Nodup :=
    ((List.filter_sublist : found.Sublist r.coeffs.zipIdx).map Prod.snd).nodup
      (List.nodup_zipIdx_map_snd r.coeffs)
  have reads (i : Nat) (hi : i ∈ support) : PairMasks.Peel.reads r i = true := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    obtain ⟨seen,nonzero⟩ := List.mem_filter.mp hp
    have got := List.mem_zipIdx_iff_getElem?.mp seen
    unfold PairMasks.Peel.reads
    simpa [List.getD_eq_getElem?_getD,got] using nonzero
  have subset : support ⊆ c.map Prod.fst := by
    intro i hi
    by_contra miss
    have absent : ∀ l ∈ c,l.1 ≠ i := fun l hl eq => miss (eq ▸ List.mem_map_of_mem hl)
    exact Bool.false_ne_true ((PairMasks.Bucket.Sweep.row_unread absent).symm.trans (reads i hi))
  have cnt : support.length ≤ 2 := (distinct.length_le_of_subset subset).trans (by simpa using fits)
  exact decide_eq_true (show (active r.coeffs 0).length ≤ 2 from by simpa [support,found] using cnt)

theorem wide_repaired : solve (wide,sharedClause) = some true := by
  let ps := trace wide.width wide.rows
  let base := coordinates wide.width ps
  obtain ⟨g,pick⟩ := wide_choice
  have qualifies : ready base [(0,true),(1,true)] = true := by decide +kernel
  have summarized : BinaryBankHull.summary guardedWide = some g := by
    simpa only [plan,qualifies,ite_true,guardedWide,base,ps] using pick
  have small : guardedWide.length ≤ 4 := by decide +kernel
  have thin := (BinaryBankHull.summary_exact small wide_banks_thin summarized).1
  have low : ∀ r ∈ base,PairMasks.available r = true := by decide +kernel
  have allRows : ∀ r ∈ forms wide.width base sharedClause,PairMasks.available r = true := by
    intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact low r old
    · have late : r ∈ g.map (PairMasks.Bucket.Sweep.row wide.width) := by
        simpa [forms,sharedClause,compile,base,ps,pick] using new
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp late
      exact short_row_available wide.width c (thin c hc)
  obtain ⟨out,built⟩ := PairMasks.build_exists allRows
  have checked : (ModThreeDense.checks wide && checkSide wide.width sharedClause) = true := by decide +kernel
  have prepared : prepare wide = some ps := by decide +kernel
  have answered : solve (wide,sharedClause) = some (TwoSAT.solve out) := by
    unfold solve
    rw [if_pos checked,prepared]
    simp [verdict,base,PairMasks.Contract.verdict,PairMasks.verdict,built]
  rw [(solve_exact answered).mpr wide_satisfiable] at answered
  exact answered

def longer : Input :=
  ⟨6,[⟨[1,0,2,2,0,0],0⟩,⟨[0,1,0,0,2,2],0⟩]⟩

def separate : Clause Nat := [(0,true),(1,true)]

private def base : System := coordinates longer.width (trace longer.width longer.rows)

private def localBanks : BinaryBankHull.Banks := banks base separate

private def singletonBit (j : Nat) (i : Nat) : Bool := i == j

private theorem passes₂ : BinaryBankHull.Models localBanks (singletonBit 2) := by
  unfold BinaryBankHull.Models
  decide +kernel

private theorem passes₃ : BinaryBankHull.Models localBanks (singletonBit 3) := by
  unfold BinaryBankHull.Models
  decide +kernel

private theorem passes₄ : BinaryBankHull.Models localBanks (singletonBit 4) := by
  unfold BinaryBankHull.Models
  decide +kernel

private theorem fails_zero : ¬ BinaryBankHull.Models localBanks (fun _ => false) := by
  unfold BinaryBankHull.Models
  decide +kernel

private theorem majority_zero :
    (fun i => BoundaryStates.majority (singletonBit 2 i) (singletonBit 3 i) (singletonBit 4 i)) = fun _ => false := by
  funext i
  by_cases h₂ : i = 2 <;> by_cases h₃ : i = 3 <;> by_cases h₄ : i = 4 <;>
    simp_all [singletonBit,BoundaryStates.majority]

theorem four_variable_obstruction :
    ready base separate = true ∧ plan base separate = none ∧
      ¬ ∃ g : CNF Nat,(∀ d ∈ g,d.length ≤ 2) ∧ ∀ a : Nat → Bool,
        GuardedCoreProjection.Projects g (BinaryBankHull.names localBanks) a ↔ BinaryBankHull.Models localBanks a := by
  have go : ready base separate = true := by decide +kernel
  have no : ¬ ∃ g : CNF Nat,(∀ d ∈ g,d.length ≤ 2) ∧ ∀ a : Nat → Bool,
      GuardedCoreProjection.Projects g (BinaryBankHull.names localBanks) a ↔ BinaryBankHull.Models localBanks a := by
    rintro ⟨g,thin,meaning⟩
    have mixed := BinaryCoreSummary.projected_majority g (BinaryBankHull.names localBanks) thin
      (singletonBit 2) (singletonBit 3) (singletonBit 4) ((meaning _).mpr passes₂) ((meaning _).mpr passes₃)
      ((meaning _).mpr passes₄)
    rw [majority_zero] at mixed
    exact fails_zero ((meaning _).mp mixed)
  exact ⟨go,(plan_refusal_exact go).mpr no,no⟩


end CanonicalResidual.ModThreeDense.MixedMasks.Split.Replay

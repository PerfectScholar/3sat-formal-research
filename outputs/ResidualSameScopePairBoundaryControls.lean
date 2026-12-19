import ResidualSameScopePairBoundarySolve
import ResidualSameScopeBinaryBoundaryControls

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 16000
set_option maxHeartbeats 10500000

def parity (x y z : Nat) (rhs : Bool) : CNF Nat :=
  [[(x,true),(y,true),(z,rhs)],[(x,true),(y,false),(z,!rhs)],
    [(x,false),(y,true),(z,!rhs)],[(x,false),(y,false),(z,rhs)]]

def xorCycle (last : Bool) : CNF Nat :=
  parity 0 1 2 false ++ parity 0 2 3 false ++ parity 0 3 4 false ++ parity 0 4 1 last

private theorem step_of_empty {ts : Tables} (empty : scaffold ts = []) : step ts = ts := by
  calc
    step ts = ts.map id := by
      apply List.map_congr_left
      intro t _
      apply Prod.ext
      · rfl
      · apply List.filter_eq_self.mpr
        intro w _
        exact (probe_exact (scaffold_width ts) t w).mpr ⟨value t.1 w,by rw [empty]; rfl,fun _ _ => rfl⟩
    _ = ts := List.map_id _

private theorem boundary_declines {f : CNF Nat}
    (checked : NAE.SharedSelectors.widthCheck f = true) (empty : scaffold (tables f) = [])
    (live : Leaf.dead (tables f) = false) (noLeaf : Leaf.pick (tables f) = none)
    (noSingle : Boundary.pick (tables f) = none) (a : Nat → Bool) (bad : f.eval a = false) :
    Boundary.run f = none := by
  have width : ∀ r ∈ f,r.length ≤ 3 := by simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using checked
  have bin : TwoSAT.solve (scaffold (tables f)) = true := by rw [empty]; decide +kernel
  have no : covered (scaffold (tables f)) (tables f) ≠ true := by
    intro yes
    have all := (covered_exact (scaffold_width _) (tables_small width)).mp yes
    have source := all a (by rw [empty]; rfl)
    exact Bool.false_ne_true (bad.symm.trans ((tables_exact width _).mp source))
  have declined : solveClosed (tables f) = none := by simp [solveClosed,fastTwo_same,bin,no]
  have fixed : close (tables f) = tables f := Function.iterate_fixed (step_of_empty empty) _
  have peelFix : Leaf.prune (tables f) = tables f := by simp [Leaf.prune,noLeaf]
  have peelSame : Leaf.peel (tables f) = tables f := Function.iterate_fixed peelFix _
  have singleFix : Boundary.advance (tables f) = tables f := by simp [Boundary.advance,noSingle]
  have singleSame : Boundary.reduce (tables f) = tables f := Function.iterate_fixed singleFix _
  simp [Boundary.run,checked,Boundary.solvePrepared,singleSame,declined,fixed,Leaf.solvePrepared,live,peelSame]

theorem old_entries_stall_on_both_cycles :
    Boundary.run (xorCycle false) = none ∧ Boundary.run (xorCycle true) = none := by
  refine ⟨boundary_declines (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun v => v == 0) (by decide +kernel),
    boundary_declines (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun v => v == 0) (by decide +kernel)⟩

theorem cycles_have_opposite_joint_results :
    ((reduce (tables (xorCycle false))).map fun t => t.1.length) = [0] ∧
      ((reduce (tables (xorCycle true))).map fun t => t.1.length) = [0] ∧
      run (xorCycle false) = some true ∧ run (xorCycle true) = some false := by
  decide +kernel

theorem cycles_have_opposite_sat : (xorCycle false).Satisfiable ∧ ¬ (xorCycle true).Satisfiable := by
  exact ⟨(run_exact cycles_have_opposite_joint_results.2.2.1).mp rfl,
    fun model => Bool.false_ne_true ((run_exact cycles_have_opposite_joint_results.2.2.2).mpr model)⟩

theorem guarded_cycles_have_opposite_answers :
    runRecovered (PairEraseSemantic.guarded (xorCycle false)) = some true ∧
      runRecovered (PairEraseSemantic.guarded (xorCycle true)) = some false := by
  have well (b : Bool) : (xorCycle b).IsExactThreeDistinct := by
    cases b <;> exact (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)
  simp [runRecovered,SinglePivotSemantic.recover_image (well false),SinglePivotSemantic.recover_image (well true),
    cycles_have_opposite_joint_results.2.2.1,cycles_have_opposite_joint_results.2.2.2]

def wideFormula : CNF Nat := Leaf.nae [0,1,2] ++ Leaf.nae [0,3,4]

def outer : Names := [1,2,3,4]

def externalTables : Tables := outer.map fun v => ([v],[[false],[true]])

theorem real_private_overlap_can_leave_four_names :
    let parts := tables wideFormula
    let p := (parts[0]!,parts[1]!)
    let ts := parts ++ externalTables
    privateOverlap (rest ts p) p = true ∧
      (boundary (rest ts p) p).length = 4 ∧ eligible ts p = false := by
  decide +kernel

private def mixed (a b c : Bool) : Bool := (a != b) || (b != c)

def wideOK (a : Nat → Bool) : Bool :=
  [false,true].any fun v => mixed v (a 1) (a 2) && mixed v (a 3) (a 4)

private theorem wide_eval (a : Nat → Bool) :
    wideFormula.eval a = (mixed (a 0) (a 1) (a 2) && mixed (a 0) (a 3) (a 4)) := by
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;> cases h₃ : a 3 <;> cases h₄ : a 4 <;>
    simp [wideFormula,Leaf.nae,mixed,CNF.eval_cons,Clause.eval_cons,Literal.eval,
      h₀,h₁,h₂,h₃,h₄]

theorem four_name_projection_exact (a : Nat → Bool) :
    wideOK a = true ↔ ∃ b : Nat → Bool, (∀ v ∈ outer,b v = a v) ∧ wideFormula.eval b = true := by
  simp only [wideOK,List.any_eq_true]
  constructor
  · rintro ⟨v,_,hit⟩
    let b := fun n => if n = 0 then v else a n
    have same : ∀ n ∈ outer,b n = a n := by
      intro n seen
      have ne : n ≠ 0 := by intro eq; subst n; exact (show 0 ∉ outer by decide) seen
      simp [b,ne]
    exact ⟨b,same,by simpa [wide_eval,b] using hit⟩
  · rintro ⟨b,same,hit⟩
    have one : b 1 = a 1 := same _ (by decide)
    have two : b 2 = a 2 := same _ (by decide)
    have three : b 3 = a 3 := same _ (by decide)
    have four : b 4 = a 4 := same _ (by decide)
    refine ⟨b 0,by cases b 0 <;> decide,?_⟩
    simpa [wide_eval,one,two,three,four] using hit

private def bad (v : Nat) : Bool := v == 3 || v == 4

private def flip (slot v : Nat) : Bool := if v = slot then !(bad v) else bad v

private theorem every_single_flip_accepted {v : Nat} (hv : v ∈ outer) : wideOK (flip v) = true := by
  have cases : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by simpa [outer] using hv
  rcases cases with rfl | rfl | rfl | rfl <;> decide +kernel

theorem no_width_three_formula_expresses_four_name_projection :
    ¬ ∃ f : CNF Nat,(∀ r ∈ f,r.length ≤ 3) ∧
      ∀ a : Nat → Bool,f.eval a = wideOK a := by
  rintro ⟨f,small,equation⟩
  have yes : f.eval bad = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have spare : ∃ v ∈ outer,v ∉ r.map Prod.fst := by
      classical
      by_contra unseen
      push Not at unseen
      have sub : outer ⊆ r.map Prod.fst := unseen
      have count := (show outer.Nodup by decide).length_le_of_subset sub
      have width := small r used
      simp [outer] at count
      omega
    obtain ⟨v,hv,absent⟩ := spare
    have litAgree : r.eval (flip v) = r.eval bad := by
      apply Clause.eval_congr
      intro l hl
      have ne : l.1 ≠ v := fun eq => absent (eq ▸ List.mem_map_of_mem hl)
      simp [flip,ne]
    have fSat : f.eval (flip v) = true := (equation _).trans (every_single_flip_accepted hv)
    exact litAgree.symm.trans ((CNF.eval_eq_true_iff ..).mp fSat r used)
  exact Bool.false_ne_true (((equation bad).trans (by decide +kernel)).symm.trans yes)

theorem fano_pair_still_stalls :
    reduce (tables NAE.fano) = tables NAE.fano ∧ reduce (tables Leaf.almostFano) = tables Leaf.almostFano ∧
      run NAE.fano = none ∧ run Leaf.almostFano = none :=
  by
    have full : pick (tables NAE.fano) = none := by decide +kernel
    have fewer : pick (tables Leaf.almostFano) = none := by decide +kernel
    have fullEq : reduce (tables NAE.fano) = tables NAE.fano :=
      Function.iterate_fixed (by simp [advance,full]) _
    have fewerEq : reduce (tables Leaf.almostFano) = tables Leaf.almostFano :=
      Function.iterate_fixed (by simp [advance,fewer]) _
    have width₁ : NAE.SharedSelectors.widthCheck NAE.fano = true := by decide +kernel
    have width₂ : NAE.SharedSelectors.widthCheck Leaf.almostFano = true := by decide +kernel
    have old₁ := Boundary.fano_pair_retains_all_ternary_boundaries.2.2.1
    have old₂ := Boundary.fano_pair_retains_all_ternary_boundaries.2.2.2.1
    have both₁ : Boundary.solvePrepared (tables NAE.fano) = none := by simpa [Boundary.run,width₁] using old₁
    have both₂ : Boundary.solvePrepared (tables Leaf.almostFano) = none := by simpa [Boundary.run,width₂] using old₂
    exact ⟨fullEq,fewerEq,by simp [run,solvePrepared,width₁,fullEq,both₁],
      by simp [run,solvePrepared,width₂,fewerEq,both₂]⟩

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary


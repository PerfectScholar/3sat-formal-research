import ResidualColourNeighbourhoodBoundaryNAEAffineGuideConditionedComponents

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ConditionedComponents

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open RankSearch (Charted)

set_option maxRecDepth 22500
set_option maxHeartbeats 10500000

def refuted (s : Board) : Bool :=
  !(XORSAT.solve s.1 && ResidualProduct.noEmpty s.2)

def bounded (k : Nat) (s : Board) : Bool :=
  (CoupledComponents.bundle (ReducedComponents.board s)).all (fun b => ResidualProduct.ternaryCount b.2 ≤ k)

theorem bounded_exact {k : Nat} {s : Board} :
    bounded k s = true ↔ ∀ h ∈ ReducedComponents.components s,
      ResidualProduct.ternaryCount (TwoTerminal.localRows s.2 h) ≤ k := by
  constructor
  · intro ok h listed
    have chosen := List.all_eq_true.mp ok _ (List.mem_map_of_mem listed)
    exact of_decide_eq_true chosen
  · intro ok
    apply List.all_eq_true.mpr
    intro b used
    obtain ⟨h,listed,rfl⟩ := List.mem_map.mp used
    exact decide_eq_true (ok h listed)

private theorem legal_of_open {s : Board} (live : refuted s = false) : ∀ r ∈ s.2,r ≠ [] := by
  have both : (XORSAT.solve s.1 && ResidualProduct.noEmpty s.2) = true := by
    simpa [refuted] using live
  have rows := (Bool.and_eq_true_iff.mp both).2
  simpa [ResidualProduct.noEmpty,List.all_eq_true,List.isEmpty_iff,Bool.eq_false_iff] using rows

theorem refuted_sound {s : Board} (no : refuted s = true) : ¬ BoardSat s := by
  rintro ⟨a,base,raw⟩
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,base⟩
  have nonempty : ResidualProduct.noEmpty s.2 = true := by
    apply List.all_eq_true.mpr
    intro r used
    have mixed := (models_iff ..).mp raw r used
    cases r with
    | nil => simp [Mix,Clause.eval_nil] at mixed
    | cons => rfl
  simp [refuted,yes,nonempty] at no

def leaf (k : Nat) (s : Board) : Option Bool :=
  if refuted s then some false
  else if ReducedComponents.certified k s then some true
  else if bounded k s then some false else none

theorem leaf_exact {k : Nat} {s : Board} (charted : Charted s) (width : ∀ r ∈ s.2,r.length ≤ 3)
    {answer : Bool} (found : leaf k s = some answer) : answer = true ↔ BoardSat s := by
  by_cases no : refuted s = true
  · have eq : answer = false := by simpa [leaf,no,eq_comm] using found
    simp [eq,refuted_sound no]
  · have openBoard := Bool.eq_false_of_not_eq_true no
    by_cases yes : ReducedComponents.certified k s = true
    · have eq : answer = true := by simpa [leaf,no,yes,eq_comm] using found
      simp [eq,ReducedComponents.certified_sound yes]
    · by_cases small : bounded k s = true
      · have eq : answer = false := by simpa [leaf,no,yes,small,eq_comm] using found
        have impossible : ¬ BoardSat s := fun sat => yes ((ReducedComponents.complete_at_reduced_width charted width
          (legal_of_open openBoard) (bounded_exact.mp small)).mpr sat)
        simp [eq,impossible]
      · simp [leaf,no,yes,small] at found

def combine (a b : Option Bool) : Option Bool :=
  if a.getD false || b.getD false then some true
  else if a.isSome && b.isSome then some false else none

theorem combine_exact {a b : Option Bool} {x : Bool} {A B : Prop}
    (left : ∀ y, a = some y → (y = true ↔ A))
    (right : ∀ y, b = some y → (y = true ↔ B)) (found : combine a b = some x) :
    x = true ↔ A ∨ B := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    cases x <;> simp_all [combine]

/-- A depth bound limits how many variables are fixed on any one path.
    The next name is chosen from the current residual, independently in each branch. -/
def assess (k : Nat) : Nat → Board → Option Bool
  | 0,s => leaf k s
  | d+1,s => (leaf k s).orElse fun _ =>
      s.2.distinctVars.findSome? (fun v => combine
        (assess k d (condition s (v,false))) (assess k d (condition s (v,true))))

theorem assess_exact {k d : Nat} {s : Board} (charted : Charted s) (width : ∀ r ∈ s.2,r.length ≤ 3)
    {answer : Bool} (found : assess k d s = some answer) : answer = true ↔ BoardSat s := by
  induction d generalizing s answer with
  | zero => exact leaf_exact charted width found
  | succ d ih =>
    cases seen : leaf k s with
    | some got =>
      have eq : got = answer := by simpa [assess,seen] using found
      exact leaf_exact charted width (seen.trans (congrArg some eq))
    | none =>
      have choice : (s.2.distinctVars.findSome? fun v => combine
          (assess k d (condition s (v,false))) (assess k d (condition s (v,true)))) = some answer := by
        simpa [assess,seen] using found
      obtain ⟨v,_,chosen⟩ := List.exists_of_findSome?_eq_some choice
      exact (combine_exact (fun _ h => ih (condition_charted charted _) (condition_width width _) h)
        (fun _ h => ih (condition_charted charted _) (condition_width width _) h) chosen).trans
        (split_sat charted width v).symm

inductive BoundedSections (k : Nat) : Nat → Board → Prop
  | small {d s} : bounded k s = true → BoundedSections k d s
  | impossible {d s} : refuted s = true → BoundedSections k d s
  | split {d s v} : v ∈ s.2.distinctVars →
      BoundedSections k d (condition s (v,false)) → BoundedSections k d (condition s (v,true)) →
      BoundedSections k (d+1) s

theorem assess_total {k d : Nat} {s : Board} (covered : BoundedSections k d s) :
    ∃ answer, assess k d s = some answer := by
  have ifLeaf {d : Nat} {s : Board} {b : Bool} (found : leaf k s = some b) :
      assess k d s = some b := by
    cases d <;> simp [assess,found]
  induction covered with
  | @small d s small =>
    by_cases no : refuted s = true
    · exact ⟨false,ifLeaf (by simp [leaf,no])⟩
    · by_cases yes : ReducedComponents.certified k s = true
      · exact ⟨true,ifLeaf (by simp [leaf,no,yes])⟩
      · exact ⟨false,ifLeaf (by simp [leaf,no,yes,small])⟩
  | impossible no => exact ⟨false,ifLeaf (by simp [leaf,no])⟩
  | @split d s v used _ _ ih₁ ih₂ =>
    obtain ⟨a,hA⟩ := ih₁
    obtain ⟨b,hB⟩ := ih₂
    cases immediate : leaf k s with
    | some got => exact ⟨got,ifLeaf immediate⟩
    | none =>
      cases found : assess k (d+1) s with
      | some got => exact ⟨got,rfl⟩
      | none =>
        have each := (List.findSome?_eq_none_iff.mp (by simpa [assess,immediate] using found)) v used
        rw [hA,hB] at each
        cases a <;> cases b <;> simp [combine] at each


/-- If one common variable meets every row, both sections have empty raw
    residuals. The variable search is still part of the assessed algorithm. -/
theorem one_port_total {s : Board} {v : Nat}
    (touches : ∀ r ∈ s.2,∃ l ∈ r,l.1 = v) : ∃ answer, assess 0 1 s = some answer := by
  have small {q : Board} (empty : q.2 = []) : bounded 0 q = true := by
    apply bounded_exact.mpr
    intro _ _
    simp [empty,TwoTerminal.localRows,ResidualProduct.ternaryCount]
  by_cases noRows : s.2 = []
  · exact assess_total (.small (small noRows))
  · obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ noRows
    obtain ⟨l,hl,eq⟩ := touches r hr
    have live : v ∈ s.2.distinctVars := CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,hr,l.2,eq ▸ (l.eta ▸ hl)⟩)
    have empty (b : Bool) : (condition s (v,b)).2 = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro row owned
      obtain ⟨inOriginal,off⟩ := TwoTerminal.mem_outside.mp owned
      obtain ⟨k,hk,atPort⟩ := touches row inOriginal
      exact off k hk (List.mem_singleton.mpr atPort)
    exact assess_total (.split live (.small (small (empty false))) (.small (small (empty true))))

#print axioms bounded_exact
#print axioms refuted_sound
#print axioms leaf_exact
#print axioms assess_exact
#print axioms assess_total
#print axioms one_port_total

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ConditionedComponents

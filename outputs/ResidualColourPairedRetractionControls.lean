import ResidualColourPairedRetractionDiscovery

namespace CanonicalResidual.ColourApexFold.PairedRetraction

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 800000
set_option maxRecDepth 16000

def crossedCore : Graph := ([0,1,2,3,4],[(0,1),(0,2),(0,3),(0,4),(1,3),(2,4)])

def crossed : Graph :=
  ([0,1,2,3,4,5,6],crossedCore.2 ++ [(1,5),(5,4),(2,6),(6,3)])

def crossedPairs : List Edge := [(1,4),(2,3)]

theorem crossed_minima_fail : (clauses (crossedCore,crossedPairs)).eval (fun _ => false) = false := by decide +kernel

private theorem crossed_witness : EdgePreserving (crossedCore,crossedPairs) (fun v => v == 2) :=
  (clauses_exact ..).mp (by decide +kernel)

theorem crossed_orientation_succeeds : TwoSAT.solve (clauses (crossedCore,crossedPairs)) = true :=
  (solver_has_orientation _).mpr ⟨_,crossed_witness⟩

private theorem crossed_lower : lower (crossed,kept crossed) = ([5,6],[]) := by decide +kernel

theorem crossed_discovery : discover (crossed,kept crossed) = crossedPairs := by
  unfold discover
  rw [crossed_lower]
  decide +kernel

private theorem crossed_separated : Separated crossedCore crossedPairs := by
  constructor
  · intro e used
    simp only [crossedPairs,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> decide
  · intro e eh f fh v ev fv
    simp only [crossedPairs,List.mem_cons,List.not_mem_nil,or_false] at eh fh
    rcases eh with rfl | rfl <;> rcases fh with rfl | rfl
    · rfl
    · have a := covers_exact.mp ev
      have b := covers_exact.mp fv
      omega
    · have a := covers_exact.mp ev
      have b := covers_exact.mp fv
      omega
    · rfl

private theorem crossed_fold_triangle {a : Nat → Bool} (edgeMap : EdgePreserving (crossedCore,crossedPairs) a) :
    let out := induce crossedCore (fixed crossedCore (select crossedPairs a))
    out.1.length = 3 ∧ out.2.length = 3 := by
  have checked := edgeMap (1,3) (by decide)
  cases first : a 1 <;> cases second : a 2
  · have bad : adjacent crossedCore 1 2 = true := by simpa [select,options,crossedPairs,endpoint,covers,first,second] using checked
    exact False.elim ((by decide : adjacent crossedCore 1 2 ≠ true) bad)
  · simp [induce,fixed,select,options,crossedPairs,crossedCore,endpoint,covers,first,second]
  · simp [induce,fixed,select,options,crossedPairs,crossedCore,endpoint,covers,first,second]
  · have bad : adjacent crossedCore 4 3 = true := by simpa [select,options,crossedPairs,endpoint,covers,first,second] using checked
    exact False.elim ((by decide : adjacent crossedCore 4 3 ≠ true) bad)

theorem crossed_retracts_to_triangle : (strip crossed).1.length = 3 ∧ (strip crossed).2.length = 3 := by
  let request : Input := (crossedCore,crossedPairs)
  have source : OpenTwinQuotient.collapse (induce crossed crossed.1) = crossed := by decide +kernel
  have body : induce crossed (kept crossed) = crossedCore := by decide +kernel
  have accepted : TwoSAT.solve (clauses request) = true := crossed_orientation_succeeds
  let f := selectedMap request
  let out := induce crossedCore (fixed crossedCore f)
  have stable : closes crossedCore f = true := selected_closed crossed_separated (assignment request).contains
  have small : (fixed crossedCore f).length < crossedCore.1.length :=
    selected_strict crossed_separated (by decide) (assignment request).contains
  have valid : (closes crossedCore f && decide ((fixed crossedCore f).length < crossedCore.1.length)) = true :=
    Bool.and_eq_true_iff.mpr ⟨stable,decide_eq_true small⟩
  have found : tryFold request = some out := by
    unfold tryFold
    rw [ite_eq_left accepted]
    change (if closes crossedCore f && decide ((fixed crossedCore f).length < crossedCore.1.length) then
      some out else none) = some out
    rw [ite_eq_left valid]
  unfold strip
  rw [source]
  dsimp only
  rw [body,crossed_discovery]
  change ((tryFold request).getD crossedCore).1.length = 3 ∧ ((tryFold request).getD crossedCore).2.length = 3
  rw [found]
  exact crossed_fold_triangle (assignment_preserves (q := request) accepted)

def linked : Graph := ([0,1],[(0,1)])

theorem linked_matching_cannot_fold : tryFold (linked,[(0,1)]) = none := by decide +kernel

theorem linked_is_colourable : Colourable linked 3 := by
  let paint (v : Nat) : Fin 3 := if v = 0 then 0 else 1
  refine ⟨paint,?_⟩
  have ends : paint 0 ≠ paint 1 := by decide
  intro a _ b _ edge
  rcases adjacent_iff.mp edge with hit | hit
  · simp only [linked,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ends
  · simp only [linked,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ends.symm

end CanonicalResidual.ColourApexFold.PairedRetraction

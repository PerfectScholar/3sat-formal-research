import ResidualColourPairRigidForestGlue
import ResidualCNFParityEliminationSupportForestNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest

open Cslib.Logic.PL
open Erase (Pattern inspect)
open CanonicalResidual.ParityElimination.WidthTwo
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build conflict_exact)

def solveWith (s : Prepared) (edges : List Edge) : Option Bool :=
  if s.2.1 then some false
  else if SupportForest.forestCheck edges then solveBoard s (boardWith s edges) else none

def solvePrepared (s : Prepared) : Option Bool := solveWith s (seams s)

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then solvePrepared (prepare p) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

theorem board_bound {p : Pattern}
    (bound : ∀ r ∈ keys (mobileGraph (prepare p)),
      AtMostTwoProjections (frame p) (zone (mobileGraph (prepare p)) r)) :
    ∀ ns ∈ board (prepare p), AtMostTwoProjections (frame p) ns := by
  let s := prepare p
  intro ns used
  rcases List.mem_append.mp used with frozen | moving
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp frozen
    exact ⟨fun _ => false,fun _ => false,fun z fit =>
      .inl (fun v h => fixed_zone r v h z fit)⟩
  · obtain ⟨r,live,rfl⟩ := List.mem_map.mp moving
    let fixedNames := (atMobile s r).flatMap (zone (rigidGraph s))
    have allFixed : Fixed p fixedNames := by
      intro v used z fit
      obtain ⟨_,_,inside⟩ := List.mem_flatMap.mp used
      exact rigid_false (zone_rigid inside) fit
    obtain ⟨a,b,agrees⟩ := fixed_adds_no_choices allFixed (bound r live)
    refine ⟨a,b,fun z fit => (agrees z fit).imp (fun h v hv => h v ?_) (fun h v hv => h v ?_)⟩ <;>
      exact List.mem_append.mpr (List.mem_append.mp hv).symm

theorem solve_prepared_exact {p : Pattern} {b : Bool} (got : solvePrepared (prepare p) = some b) :
    b = true ↔ ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d := by
  unfold solvePrepared solveWith at got
  split at got
  · rename_i clash
    obtain rfl := Option.some.inj got
    exact iff_of_false (by decide) fun ⟨z,_,fit,_⟩ => (conflict_exact (frame_width p)).mp clash ⟨z,fit⟩
  · rename_i calm
    split at got
    · rename_i answerForest
      have forest := (SupportForest.forestCheck_exact (seams_distinct (prepare p))).mp answerForest
      have sat : (frame p).Satisfiable := by
        by_contra no
        exact calm ((conflict_exact (frame_width p)).mpr no)
      exact (solve_board_exact got).trans ((and_iff_right sat).symm.trans (board_exact forest))
    · contradiction

theorem solve_prepared_total {p : Pattern} (forest : SupportForest.Forest (seams (prepare p)))
    (bound : ∀ r ∈ keys (mobileGraph (prepare p)),
      AtMostTwoProjections (frame p) (zone (mobileGraph (prepare p)) r)) :
    ∃ b,solvePrepared (prepare p) = some b := by
  unfold solvePrepared solveWith
  split
  · exact ⟨false,rfl⟩
  · have valid := (SupportForest.forestCheck_exact (seams_distinct (prepare p))).mpr forest
    rw [ite_eq_left valid]
    exact solve_board_total (board_bound bound)

theorem attempt_exact {g : Graph} {x : Nat} {b : Bool} (live : x ∈ g.1) (got : attempt (g,x) = some b) :
    b = true ↔ Colourable g 3 := by
  change (if shape (inspect (g,x)) then solvePrepared (prepare (inspect (g,x))) else none) = some b at got
  split at got
  · rename_i good
    exact (solve_prepared_exact got).trans (boundary_exact live good).symm
  · contradiction

theorem attempt_total {g : Graph} {x : Nat} (good : shape (inspect (g,x)) = true)
    (forest : SupportForest.Forest (seams (prepare (inspect (g,x)))))
    (bound : ∀ r ∈ keys (mobileGraph (prepare (inspect (g,x)))),
      AtMostTwoProjections (frame (inspect (g,x))) (zone (mobileGraph (prepare (inspect (g,x)))) r)) :
    ∃ b,attempt (g,x) = some b := by
  obtain ⟨b,h⟩ := solve_prepared_total forest bound
  exact ⟨b,by simpa only [attempt,ite_eq_left good] using h⟩

theorem answer_graph_exact {g : Graph} {b : Bool} (got : answerGraph g = some b) : b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,hit⟩ := List.exists_of_findSome?_eq_some got
  exact attempt_exact live hit

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest

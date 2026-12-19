import ResidualColourApexLift
import ResidualColourApexFoldControls

namespace CanonicalResidual.ColourApexFold.ApexLift.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

private def acceptsLink (g : Graph) (apex : Nat) (e : Edge × Edge) : Bool :=
  g.1.contains e.1.1 && g.1.contains e.2.1 && (shadows g apex).contains e.1.2 && (shadows g apex).contains e.2.2 &&
    adjacent g e.1.2 e.2.1 && adjacent g e.2.2 e.1.1 && adjacent g e.1.1 e.2.1

private theorem accepts_separates {g : Graph} {apex : Nat} {a : Nat → Fin 2} {e : Edge × Edge}
    (proper : Proper (lift g apex) a) (checked : acceptsLink g apex e = true) :
    a (label (bound g) e.1.1 e.1.2) ≠ a (label (bound g) e.2.1 e.2.2) := by
  have ready : Supports g apex e.1.1 e.2.1 e.1.2 e.2.2 ∧ adjacent g e.1.1 e.2.1 = true := by
    simp only [acceptsLink,Bool.and_eq_true_iff,List.contains_iff_mem] at checked
    unfold Supports
    tauto
  exact proper _ (state_mem ready.1.1 ready.1.2.2.1) _ (state_mem ready.1.2.1 ready.1.2.2.2.1)
    (lift_has_link ready.2 ready.1)

private theorem same_after_two (a b c : Fin 2) : a ≠ b → b ≠ c → a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

def chordGraph : Graph := image ColourApexFold.Controls.chorded
def chordWalk : List (Edge × Edge) :=
  [((0,5),(1,6)),((1,6),(2,7)),((2,7),(3,8)),((3,8),(4,9)),((4,9),(0,5))]

theorem chord_refuted_at_apex : rejectsAt chordGraph 10 = true := by
  apply rejects_at_iff.mpr
  rintro ⟨a,proper⟩
  let value (e : Edge) := a (label (bound chordGraph) e.1 e.2)
  have ready : chordWalk.all (acceptsLink chordGraph 10) = true := by decide +kernel
  have on (x y : Edge) (seen : (x,y) ∈ chordWalk) : value x ≠ value y :=
    accepts_separates proper (List.all_eq_true.mp ready (x,y) seen)
  have first := same_after_two (value (0,5)) (value (1,6)) (value (2,7))
    (on _ _ (by decide)) (on _ _ (by decide))
  have second := same_after_two (value (2,7)) (value (3,8)) (value (4,9))
    (on _ _ (by decide)) (on _ _ (by decide))
  exact on (4,9) (0,5) (by decide) (first.trans second).symm

theorem chord_raw_rejected (rank cap held width : Nat) : solveCNF rank cap held width ColourApexFold.Controls.chordedRaw = some false := by
  have recognized : readGraph ColourApexFold.Controls.chorded = some chordGraph := by apply beq_iff_eq.mp; decide +kernel
  have apex : 10 ∈ chordGraph.1 := by decide +kernel
  have hit : rejects chordGraph = true := List.any_eq_true.mpr ⟨10,apex,chord_refuted_at_apex⟩
  simp [solveCNF,ColourApexFold.Controls.chorded_raw_decodes,attempt,recognized,hit]

theorem uncovered_relaxation_passes : rejects ColourApexFold.Controls.uncovered = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have scope : ∀ e ∈ ColourApexFold.Controls.uncovered.2,
      e.1 ∈ ColourApexFold.Controls.uncovered.1 ∧ e.2 ∈ ColourApexFold.Controls.uncovered.1 := by
    have checked : ColourApexFold.Controls.uncovered.2.all (inScope ColourApexFold.Controls.uncovered.1) = true := by decide +kernel
    intro e he
    simpa only [inScope,Bool.and_eq_true_iff,List.contains_iff_mem] using List.all_eq_true.mp checked e he
  exact rejects_sound bad ((encoding_exact scope).mp ColourApexFold.Controls.uncovered_still_satisfiable)

def repeated : Graph := (List.range 18,
  [(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(5,6),(6,7),(0,7),
   (1,8),(7,8),(4,9),(5,9),(0,10),(2,10),(1,11),(3,11),(2,12),(4,12),
   (0,13),(3,13),(0,14),(6,14),(5,15),(7,15),(0,16),(6,16),
   (8,17),(9,17),(10,17),(11,17),(12,17),(13,17),(14,17),(15,17),(16,17)])

def changingWalk : List (Edge × Edge) :=
  [((0,8),(1,10)),((1,10),(2,11)),((2,11),(3,12)),((3,12),(4,13)),((4,13),(0,9)),
   ((0,9),(5,14)),((5,14),(6,15)),((6,15),(7,16)),((7,16),(0,8))]

theorem changing_representatives_refute : rejectsAt repeated 17 = true := by
  apply rejects_at_iff.mpr
  rintro ⟨a,proper⟩
  let value (e : Edge) := a (label (bound repeated) e.1 e.2)
  have ready : changingWalk.all (acceptsLink repeated 17) = true := by decide +kernel
  have on (x y : Edge) (seen : (x,y) ∈ changingWalk) : value x ≠ value y :=
    accepts_separates proper (List.all_eq_true.mp ready (x,y) seen)
  have first := same_after_two (value (0,8)) (value (1,10)) (value (2,11))
    (on _ _ (by decide)) (on _ _ (by decide))
  have second := same_after_two (value (2,11)) (value (3,12)) (value (4,13))
    (on _ _ (by decide)) (on _ _ (by decide))
  have third := same_after_two (value (4,13)) (value (0,9)) (value (5,14))
    (on _ _ (by decide)) (on _ _ (by decide))
  have fourth := same_after_two (value (5,14)) (value (6,15)) (value (7,16))
    (on _ _ (by decide)) (on _ _ (by decide))
  exact on (7,16) (0,8) (by decide) (first.trans (second.trans (third.trans fourth))).symm

def chooseOnce (rep : Nat → Nat) : Graph :=
  let bs := base repeated 17
  (bs,repeated.2.filter (fun e => inScope bs e && adjacent repeated (rep e.1) e.2 && adjacent repeated (rep e.2) e.1))

private def colouringAfter (removed : Edge) (u : Nat) : Fin 2 :=
  if (if removed.2 = 1 then [2,4,5,7] else [1,3,5,7]).contains u then 1 else 0

private theorem one_choice_colouring (rep : Nat → Nat) (removed : Edge)
    (missing : removed ∉ (chooseOnce rep).2)
    (control : repeated.2.all (fun e => !(inScope (base repeated 17) e) || e == removed ||
      colouringAfter removed e.1 != colouringAfter removed e.2) = true) : Colourable (chooseOnce rep) 2 := by
  have on (e : Edge) (he : e ∈ (chooseOnce rep).2) : colouringAfter removed e.1 ≠ colouringAfter removed e.2 := by
    obtain ⟨old,inside⟩ := List.mem_filter.mp he
    have scopedEdge := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inside).1).1
    have different : e ≠ removed := fun eq => missing (eq ▸ he)
    have selected := List.all_eq_true.mp control e old
    simpa [scopedEdge,different] using selected
  refine ⟨colouringAfter removed,fun u _ v _ yes => ?_⟩
  rcases adjacent_iff.mp yes with left | right
  · exact on (u,v) left
  · exact (on (v,u) right).symm

theorem one_representative_per_vertex_misses (rep : Nat → Nat)
    (valid : ∀ u ∈ base repeated 17,rep u ∈ shadows repeated 17) : Colourable (chooseOnce rep) 2 := by
  have located : 0 ∈ base repeated 17 := by decide +kernel
  have limits : (shadows repeated 17).all (fun t => !(adjacent repeated t 1 && adjacent repeated t 4)) = true := by decide +kernel
  have incomplete := List.all_eq_true.mp limits (rep 0) (valid 0 located)
  cases onFirst : adjacent repeated (rep 0) 1
  · apply one_choice_colouring rep (0,1) ?_ (by decide +kernel)
    intro membership
    have inside := (List.mem_filter.mp membership).2
    simp [onFirst] at inside
  · have onLast : adjacent repeated (rep 0) 4 = false := by simpa [onFirst] using incomplete
    apply one_choice_colouring rep (0,4) ?_ (by decide +kernel)
    intro membership
    have inside := (List.mem_filter.mp membership).2
    simp [onLast] at inside

end CanonicalResidual.ColourApexFold.ApexLift.Controls

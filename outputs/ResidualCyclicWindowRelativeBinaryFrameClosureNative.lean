import ResidualCyclicWindowRelativeBinaryFrameClosure
import ResidualCyclicWindowRelativeBinarySharedSupportNative
import ResidualAffineFrameRankOneNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.FrameClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open PhaseJoin.AffineRows (encEqn encSystem encNames)
open AffineAbsorption (State)
open SharedSupport (on hidden_poly)
open AffineFrameConsequences (catalog_poly hull_poly)
open Cofactor.AffineHorn (asCNF_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

private abbrev G := encSystem
private abbrev F := encCNF
private abbrev E := encEqn
private abbrev B := encBool
private abbrev O := encOption B
private abbrev S := encPair G F
private abbrev J := encPair S G
private abbrev K := encPair J G
private abbrev M := encPair B G

private theorem frame_poly :
    ComputableInPolyTime (fun p : CNF Nat × Rows => frame p.1 p.2) (encPair F G) F :=
  listAppend' (fst F G) (asCNF_poly.comp (snd F G))

attribute [local irreducible] frame AffineFrameConsequences.hull in
private theorem background_poly :
    ComputableInPolyTime (fun p : Job × Rows => background p.1 p.2) K G := by
  let j := fst J G
  let filled := frame_poly.comp (j.fst'.snd'.prod (snd J G))
  exact listAppend' j.fst'.fst' (hull_poly.comp filled)

attribute [local irreducible] background AffineWidthTwo.implies in
theorem step_poly :
    ComputableInPolyTime (fun p : Job × Rows => step p.1 p.2) K G := by
  let A := encPair G (encPair G G)
  let get := fst A E
  let r := snd A E
  let done := contains get.snd'.snd' r
  let row := AffineWidthTwo.implies_poly.comp (get.fst'.prod r)
  let pass := filterWithInput
    (test := fun (q : Rows × (Rows × Rows)) e => if q.2.2.contains e then true else AffineWidthTwo.implies (q.1,e))
    (snd G (encPair G G)).fst' (done.ite (const true) row)
  let input := background_poly.prod ((fst J G).snd'.prod (snd J G))
  exact pass.comp input

attribute [local irreducible] step in
private theorem tick_poly :
    ComputableInPolyTime (fun p : Job × Snapshot => tick p.1 p.2) (encPair J M) M := by
  let prev := snd J M
  let next := step_poly.comp ((fst J M).prod prev.snd')
  let test := (beq (fst G G) (snd G G)).prod (fst G G)
  let grown := test.comp (next.prod prev.snd')
  exact prev.fst'.ite prev grown

attribute [local irreducible] tick in
theorem close_poly : ComputableInPolyTime close J G := by
  let invariant (j : Job) (_ : Nat) (curr : Snapshot) := curr.2.Sublist j.2
  have initial : ∀ j, invariant j 0 (false,[]) := fun j => List.nil_sublist j.2
  have stepBound : ∀ (j : Job) i curr, i < j.2.length → invariant j i curr →
      invariant j (i+1) (tick j curr) :=
    fun _ _ _ _ h => tick_sublist h
  have memory : ComputableInPolyTime (fun j : Job => (false,j.2)) J M :=
    (const false).prod (snd S G)
  have ready := (iterateWith_spec (par := id) (step := tick) id'
    ((length_list E).comp (snd S G)) (const (false,[])) tick_poly invariant
    initial stepBound memory.polyBounded_length (fun j _ curr _ h => by
      rw [length_encPair,length_encPair]
      cases curr.1 <;> exact Nat.add_le_add_left (length_encList_sublist E h) _)).1
  exact (snd B G).comp ready

private theorem package_poly : ComputableInPolyTime package S J := by
  let f := snd G F
  let names := (CNF.computableInPolyTime_vars encNat).comp f
  let query := (fst G F).prod names
  have projected : ComputableInPolyTime (fun p : Rows × List Nat => on p.1 p.2) (encPair G encNames) G :=
    AffineRows.project_poly.comp ((fst G encNames).prod hidden_poly)
  exact ((projected.comp query).prod f).prod (catalog_poly.comp f)

attribute [local irreducible] frame close in
theorem materialize_poly : ComputableInPolyTime materialize J S := by
  let original := fst S G
  let f := frame_poly.comp (original.snd'.prod close_poly)
  exact original.fst'.prod f

attribute [local irreducible] materialize package in
theorem closedState_poly : ComputableInPolyTime closedState S S :=
  materialize_poly.comp package_poly

attribute [local irreducible] materialize AffineFrameConsequences.hull in
private theorem decideClosed_poly : ComputableInPolyTime decideClosed J O := by
  let decide := AffineFrameRankOne.check_poly.comp
    ((hull_poly.comp (snd G F)).prod (fst G F))
  exact decide.comp materialize_poly

attribute [local irreducible] decideClosed package in
theorem solveMixed_poly : ComputableInPolyTime solveMixed S O :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite (decideClosed_poly.comp package_poly) (const none)

#print axioms step_poly
#print axioms close_poly
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.FrameClosure

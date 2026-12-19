import ResidualColourNeighbourhoodBoundaryNAEAffineSubsumptionNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineSubsumption

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open FiveBoundary (Names)

set_option maxRecDepth 22000
set_option maxHeartbeats 65000000

private def ports : Names := [0,1,2,3,4]
private def hole : FiveBoundary.Phase := (true,true,true,true)

private def body : Formula :=
  FiveBoundary.emit ports 5 6 hole ++ FiveBoundary.emit ports 7 8 hole

private def positiveBody : Formula :=
  (FiveBoundary.emit ports 5 6 hole).drop 1 ++ (FiveBoundary.emit ports 7 8 hole).drop 1

private def padding : Formula :=
  (List.range 9).flatMap (fun x =>
    [[(x,true),(9,true),(10,false)],[(x,true),(11,true),(12,false)],
     [(x,true),(13,true),(9,false)]])

private def links : Formula :=
  ([10,11,12,13] : List Nat).flatMap
    (fun w => [[(9,true),(w,false),(0,true)],[(9,true),(w,false),(0,false)]])

private def locks (bit : Bool) : Formula :=
  ([1,2,3,4] : List Nat).map (fun x => [(0,true),(x,bit)])

private def source (bit : Bool) : Formula := body ++ (padding ++ (links ++ locks bit))

private def equations (bit : Bool) : XORSAT.System :=
  ([1,2,3,4] : List Nat).map (fun x => ⟨[0,x],bit⟩) ++
    ([10,11,12,13] : List Nat).map (fun x => ⟨[9,x],false⟩)

private def paired (bit : Bool) : Board := (equations bit,body ++ padding)

theorem padded_source_sat : (source false).NAESatisfiable := ⟨fun _ => false,rfl⟩

theorem padded_source_unsat : ¬ (source true).NAESatisfiable := by
  rintro ⟨a,good⟩
  have locked (i : Nat) (listed : i ∈ ([1,2,3,4] : List Nat)) : (a i ^^ a 0) = true := by
    have used : [(0,true),(i,true)] ∈ source true :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem listed)))
    have parity := (NeutralWires.ParityClosure.binary_exact a (0,true) (i,true)).mp
      ((models_iff ..).mp good _ used)
    simpa [Bool.xor_comm] using parity
  have forbidden : FiveBoundary.phase ports a = hole := by
    change (a 1 ^^ a 0,a 2 ^^ a 0,a 3 ^^ a 0,a 4 ^^ a 0) = hole
    rw [locked 1 (by simp),locked 2 (by simp),locked 3 (by simp),locked 4 (by simp)]
    rfl
  have valid : (FiveBoundary.emit ports 5 6 hole).evalNAE a = true :=
    (models_iff ..).mpr (fun r used =>
      (models_iff ..).mp good r (List.mem_append_left _ (List.mem_append_left _ used)))
  exact ((FiveBoundary.emit_exact (by decide) (by decide) (by decide) (by decide) _ a).mpr
    ⟨a,fun _ _ => rfl,valid⟩) forbidden

private def odd : XORSAT.System := [⟨[0,1,2,3],true⟩]
private def four : Row := [(0,true),(1,true),(2,true),(3,true)]

theorem fourth_literal_requires_group :
    (∀ a, odd.Holds a → Mix a four) ∧
      (∀ x y : Fin 4, ∃ a : Nat → Bool, odd.Holds a ∧
        ¬ (unequal (x.val,true) (y.val,true)).Holds a) := by
  refine ⟨(direct_exact odd four).mp (by decide +kernel),?_⟩
  intro x y
  obtain ⟨k,off⟩ := FiveBoundary.spare (names := [x,y]) (by simp)
  have hx : x.val ≠ k.val := fun eq => off (List.mem_cons.mpr (.inl (Fin.ext eq.symm)))
  have hy : y.val ≠ k.val := fun eq => off (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (Fin.ext eq.symm))))
  let a (v : Nat) := v == k.val
  refine ⟨a,?_,?_⟩
  · intro e used
    have row : e = ⟨[0,1,2,3],true⟩ := List.mem_singleton.mp used
    subst e
    fin_cases k <;> rfl
  · rw [unequal_exact]
    simp [difference,Literal.eval,a,hx,hy]

private def count (s : Board) : Nat × Nat × Nat :=
  (s.2.length,s.2.distinctVars.length,(FiveBoundary.quintuples s.2).length)

private def previousArm (u v z w : Nat) : Formula :=
  ((ports ++ [u,v]).map (fun x => [(x,true),(z,true),(w,false)])) ++ FiveBoundary.emit ports u v hole

private def previousControl (bit : Bool) : Board :=
  (([1,2,3,4] : List Nat).map (fun x => ⟨[0,x],bit⟩) ++ [⟨[7,8],false⟩,⟨[11,12],false⟩],
    previousArm 5 6 7 8 ++ previousArm 9 10 11 12)

#eval show IO Unit from do
  let earlierY := previousControl false
  let earlierN := previousControl true
  let earlier := (count earlierY,count (pruneNormalized earlierY),count earlierN,count (pruneNormalized earlierN))
  unless earlier == ((20,13,1287),(4,7,21),(20,13,1287),(6,9,126)) do
    throw (IO.userError (reprStr earlier))
  IO.println s!"previous controls, rows, labels and candidates {reprStr earlier}"
  let p := paired false
  let q := paired true
  let x := ([],source false)
  let y := ([],source true)
  let normalizedX := FourBoundary.Affine.Joint.normalize (seed x)
  let normalizedY := FourBoundary.Affine.Joint.normalize (seed y)
  let shortX := trim normalizedX
  let shortY := trim normalizedY
  unless shortX.2 == positiveBody && shortY.2 == body do
    throw (IO.userError (reprStr (shortX,shortY)))
  let shape := (count normalizedX,count shortX,count normalizedY,count shortY)
  unless shape == ((45,14,2002),(4,7,21),(45,14,2002),(6,9,126)) do
    throw (IO.userError (reprStr shape))
  let early := (step (seed x),step (seed y))
  unless early == (some shortX,some shortY) do throw (IO.userError (reprStr early))
  let actual := (solve (source false),solve (source true))
  unless actual == (some true,some false) do throw (IO.userError (reprStr actual))
  IO.println s!"rows, labels and five-terminal candidates {reprStr shape}"
  IO.println s!"unique shared queries {(requests normalizedX.2).length}"
  IO.println s!"pruned formula decisions {reprStr actual}"
  let prior := (FiveBoundary.solveBoard p,FiveBoundary.solveBoard q)
  unless prior == (none,none) do throw (IO.userError (reprStr prior))
  IO.println s!"prior joint decisions on affine boards {reprStr prior}"

#print axioms padded_source_sat
#print axioms padded_source_unsat
#print axioms fourth_literal_requires_group

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineSubsumption

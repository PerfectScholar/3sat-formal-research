import ResidualScopeBinaryDefinabilityWitness

/-! A fixed-polynomial verifier for nondefinability on binary exterior fibers. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryDefinability

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime BoundaryStates

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev K := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev QR := encPair Q R
private abbrev W := encPair Q encBits

private theorem projectedRow_poly :
    ComputableInPolyTime (fun p : Query × Clause Nat => (inner p.1.2 p.2,outer p.1.2 p.2))
      QR (encPair R R) := by
  let ctx := fst QR L
  let marked := contains ctx.fst'.snd' (snd QR L).fst'
  have inside := filterWithInput (test := fun (p : Query × Clause Nat) (l : Literal Nat) => p.1.2.contains l.1)
    (snd Q R) marked
  have outside := filterWithInput (test := fun (p : Query × Clause Nat) (l : Literal Nat) => !p.1.2.contains l.1)
    (snd Q R) (bool_not.comp marked)
  exact inside.prod outside

private theorem shapeCheck_poly : ComputableInPolyTime shapeCheck Q B := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst Q N).fst'
  have live := allWithInput (test := fun (q : Query) v => q.1.distinctVars.contains v)
    (snd C K) (contains names (snd Q N))
  have sizes := (unary_le' ((length_list L).comp projectedRow_poly.fst') (const 1)).prod
    (unary_le' ((length_list L).comp projectedRow_poly.snd') (const 2))
  have limits : ComputableInPolyTime (fun p : Query × Clause Nat =>
      decide ((inner p.1.2 p.2).length ≤ 1) && decide ((outer p.1.2 p.2).length ≤ 2)) QR B :=
    bool_and.comp sizes
  have wide := allWithInput (test := fun (q : Query) (r : Clause Nat) =>
      decide ((inner q.2 r).length ≤ 1) && decide ((outer q.2 r).length ≤ 2)) (fst C K) limits
  exact bool_and' live wide

private theorem outside_poly : ComputableInPolyTime outside Q K := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C K)
  exact filterWithInput (test := fun (q : Query) v => !q.2.contains v) names
    (bool_not.comp (contains (fst Q N).snd' (snd Q N)))

theorem completes_poly : ComputableInPolyTime (fun p : Query × List Nat => completes p.1 p.2) (encPair Q K) B := by
  let f := (fst Q K).fst'
  let ns := outside_poly.comp (fst Q K)
  have wire := (f.prod ns).prod (snd Q K)
  exact TwoSAT.computableInPolyTime_solve.comp (Polarity.fiber_poly.comp wire)

private abbrev Trio := (List Nat × List Nat) × List Nat
private abbrev ETrio := encPair (encPair K K) K
private abbrev Packet := encPair Q ETrio

private theorem ballot_poly : ComputableInPolyTime (fun p : Query × Trio => ballot p.1 p.2.1.1 p.2.1.2 p.2.2)
    Packet K := by
  let top := fst Packet N
  let v := snd Packet N
  let x := contains top.snd'.fst'.fst' v
  let y := contains top.snd'.fst'.snd' v
  let z := contains top.snd'.snd' v
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst Q ETrio).fst'
  have choose : ComputableInPolyTime
      (fun p : (Query × Trio) × Nat => majority (p.1.2.1.1.contains p.2) (p.1.2.1.2.contains p.2)
        (p.1.2.2.contains p.2)) (encPair Packet N) B :=
    bool_or' (bool_or' (bool_and' x y) (bool_and' x z)) (bool_and' y z)
  exact filterWithInput (test := fun (p : Query × Trio) v =>
    majority (p.2.1.1.contains v) (p.2.1.2.contains v) (p.2.2.contains v)) names choose

private theorem bad_poly : ComputableInPolyTime (fun p : Query × Trio => bad p.1 p.2.1.1 p.2.1.2 p.2.2)
    Packet B := by
  let base := fst Q ETrio
  let data := snd Q ETrio
  let x := completes_poly.comp (base.prod data.fst'.fst')
  let y := completes_poly.comp (base.prod data.fst'.snd')
  let z := completes_poly.comp (base.prod data.snd')
  let vote := completes_poly.comp (base.prod ballot_poly)
  exact bool_and' (bool_and' (bool_and' x y) z) (bool_not.comp vote)

private theorem word_poly (i : Nat) : ComputableInPolyTime (fun p : Query × List Bool => word p i) W K := by
  let n := (CNF.computableInPolyTime_distinctVars N).comp (fst Q encBits).fst'
  let count := unary_mul' (const i) ((length_list N).comp n)
  let bits := bitsToList.comp (snd Q encBits)
  let tail := listToBits.comp (listDropWithInput bits count)
  exact paint_poly.comp (n.prod tail)

set_option maxHeartbeats 650000 in
theorem verify_poly : ComputableInPolyTime verify W B := by
  have words := (fst Q encBits).prod (((word_poly 0).prod (word_poly 1)).prod (word_poly 2))
  have evaluate := bad_poly.comp words
  have shape := shapeCheck_poly.comp (fst Q encBits)
  exact shape.ite evaluate (const true)

theorem language_coNPComplete : coNPComplete encQuery Language :=
  ⟨mem_coNP.mpr (mem_NP.mpr ⟨_,_,verify_poly,verifies_complement⟩),language_coNPHard⟩

end CanonicalResidual.PinSummary.ExteriorScope.BinaryDefinability

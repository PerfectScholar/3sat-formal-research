import ResidualCoveredPhaseInterface
import ResidualPrivatePivotBinaryInterfaceNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative
import ResidualProbeSharedSeedListsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.CoveredPhaseInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query)
open TwoNameComponentQuotient (Names)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks
  (findSome_poly)

set_option maxHeartbeats 1550000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encPair C K
private abbrev S := encPair K C
private abbrev P := encPair C N
private abbrev MoveEnc := encPair N C
private abbrev Arms := encPair C C
private abbrev Result := encOption C
private abbrev Verdict := encOption B

theorem covered_by_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => coveredBy p.1 p.2) Arms B := by
  let left := fst Arms R
  let right := snd Arms R
  have test := anyWithInput
    (test := fun (p : (CNF Nat × CNF Nat) × Clause Nat) c => c.all p.2.contains)
    left.fst' (CanonicalResidual.Probe.SharedSeedConsequences.ListTable.subset_list_poly.comp
      ((snd (encPair Arms R) R).prod (fst (encPair Arms R) R).snd'))
  exact allWithInput
    (test := fun (p : CNF Nat × CNF Nat) r => p.1.any (fun c => c.all r.contains)) (snd C C) test

private theorem narrow_poly : ComputableInPolyTime narrow C B :=
  computableInPolyTime_all_length_le 2

private theorem keep_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => keep p.1 p.2) Arms B :=
  bool_and' (narrow_poly.comp (fst C C)) (covered_by_poly.comp ((snd C C).prod (fst C C)))

private theorem choose_poly : ComputableInPolyTime chooseArm Arms Result :=
  keep_poly.ite ((optionSome C).comp (fst C C))
    ((keep_poly.comp ((snd C C).prod (fst C C))).ite ((optionSome C).comp (snd C C)) (const none))

theorem fast_poly : ComputableInPolyTime fast P Result := by
  let arms := (BoundedPivot.phase_poly false).prod (BoundedPivot.phase_poly true)
  let name := snd C N
  let rest := PairProjection.outsideRows_poly.comp ((fst C N).prod (name.prod name))
  exact optionMapWithInput (f := fun (p : BoundedPivot.Input) g => BoundedPivot.outsideRows p ++ g)
    (choose_poly.comp arms) (listAppend' (rest.comp (fst P C)) (snd P C))

theorem semantic_poly : ComputableInPolyTime semantic P Result :=
  optionMapWithInput (f := ContextualBinaryPivot.output) BinaryCoverProfile.summary_poly
    (listAppend' (ContextualBinaryPivot.remaining_poly.comp (fst P C)) (snd P C))

theorem probe_poly : ComputableInPolyTime probe P Result := by
  have machine := optionElimWithInput (body := fun (_ : BoundedPivot.Input) f => some f)
    fast_poly semantic_poly ((optionSome C).comp (snd P C))
  exact machine.of_enc_eq (fun p => by cases h : fast p <;> simp [probe,h])

theorem pick_poly : ComputableInPolyTime pick Q (encOption MoveEnc) := by
  let q := fst Q N
  let v := snd Q N
  let blocked := contains q.snd' v
  let call := probe_poly.comp (q.fst'.prod v)
  let report := optionMapWithInput (f := fun (p : Query × Nat) g => (p.2,g))
    call ((fst (encPair Q N) C).snd'.prod (snd (encPair Q N) C))
  exact findSome_poly ((CNF.computableInPolyTime_distinctVars N).comp (fst C K))
    (blocked.ite (const none) report)

theorem step_poly : ComputableInPolyTime (fun p : Names × CNF Nat => step p.1 p.2) S C := by
  let q := (snd K C).prod (fst K C)
  let take := optionElimWithInput (body := fun (_ : Names × CNF Nat) (m : Move) => m.2)
    (pick_poly.comp q) (snd K C) (snd S MoveEnc).snd'
  exact (AutarkyProfile.dedup_poly R).comp take

def storageLimit (n : Nat) : Nat := (n + (1 + n + n^2)) * (8*n+5)

theorem storage_poly : PolyBounded (fun q : Query => (Q q).length)
    (fun q => storageLimit (Q q).length) := by
  let n : PolyBounded (fun q : Query => (Q q).length) (fun q => (Q q).length) := .self
  simpa only [storageLimit,pow_two] using
    (n.add (((PolyBounded.const 1).add n).add (n.mul n))).mul (((PolyBounded.const 8).mul n).add (.const 5))

theorem footprint_storage {f g : CNF Nat} {n : Nat} (bits : (C f).length ≤ n)
    (known : Footprint f g) : (C g).length ≤ storageLimit n := by
  let catalog := ConsequenceClosure.shortWords f.flatten 2
  have sub : g ⊆ f ++ catalog := by
    intro r hr
    apply List.mem_append.mpr
    exact (known.2.2 r hr).imp id (fun width => ConsequenceClosure.mem_shortWords.mpr
      ⟨width,fun _ hl => known.2.1 (List.mem_flatten.mpr ⟨r,hr,hl⟩)⟩)
  have rows := known.1.length_le_of_subset sub
  have catalog_count : catalog.length = 1 + f.flatten.length + f.flatten.length^2 := by
    simp only [catalog,ConsequenceClosure.length_shortWords_succ]
    change 1 + f.flatten.length * (1 + f.flatten.length * 1) = _
    ring
  have flat : f.flatten.length ≤ n := by
    have bound : f.flatten.length ≤ (C f).length := by
      simpa [List.length_flatten] using GuardSupport.Folding.slots_le_bytes f
    exact bound.trans bits
  have count := (length_le_length_encList R f).trans bits
  have total : g.length ≤ n + (1+n+n^2) := by
    rw [List.length_append,catalog_count] at rows
    exact rows.trans (Nat.add_le_add count
      (Nat.add_le_add (Nat.add_le_add_left flat 1) (Nat.pow_le_pow_left flat 2)))
  have rowSize (r : Clause Nat) (hr : r ∈ g) : (R r).length ≤ 4*n+2 := by
    rcases known.2.2 r hr with old | width
    · have size := (length_le_encList_of_mem R old).trans bits
      omega
    · have literal (l : Literal Nat) (hl : l ∈ r) : (L l).length ≤ n := by
        obtain ⟨c,hc,seen⟩ := List.mem_flatten.mp (known.2.1 (List.mem_flatten.mpr ⟨r,hr,hl⟩))
        exact (length_le_encList_of_mem L seen).trans ((length_le_encList_of_mem R hc).trans bits)
      exact ((length_encList_le L r literal).trans (Nat.mul_le_mul_right (2*n+1) width)).trans_eq (by omega)
  have size := length_encList_le R g rowSize
  rw [show 2*(4*n+2)+1 = 8*n+5 by omega] at size
  exact size.trans (Nat.mul_le_mul_right _ total)

theorem close_poly : ComputableInPolyTime close Q C := by
  let rounds := (length_list N).comp ((CNF.computableInPolyTime_distinctVars N).comp (fst C K))
  let init := (AutarkyProfile.dedup_poly R).comp (fst C K)
  exact (iterateWith_spec (snd C K) rounds init step_poly
    (fun q _ g => Footprint q.1 g) (fun q => footprint_dedup q.1)
    (fun q _ _ _ known => step_footprint q.2 known) storage_poly
    (fun q _ _ _ known => footprint_storage (by rw [length_encPair]; omega) known)).1

private abbrev Task := encPair U C
private abbrev CutTask := encPair Task K

theorem finish_poly :
    ComputableInPolyTime (fun p : (Nat × CNF Nat) × Names => finish p.1.1 (p.1.2,p.2))
      CutTask Result := by
  let f := (fst Task K).snd'
  exact (narrow_poly.comp f).ite ((optionSome C).comp f) PrivatePivotBinaryInterface.prepare_poly

attribute [local irreducible] close finish in
theorem prepare_poly :
    ComputableInPolyTime (fun p : (Nat × CNF Nat) × Names => prepare p.1.1 (p.1.2,p.2))
      (encPair Task K) Result := by
  let cut := snd Task K
  let q := (fst Task K).snd'.prod cut
  let pack (p : (Nat × CNF Nat) × Names) := ((p.1.1,close (p.1.2,p.2)),p.2)
  have packed : ComputableInPolyTime pack CutTask CutTask :=
    ((fst Task K).fst'.prod (close_poly.comp q)).prod cut
  have run : ComputableInPolyTime
      ((fun p : (Nat × CNF Nat) × Names => finish p.1.1 (p.1.2,p.2)) ∘ pack) CutTask Result :=
    ComputableInPolyTime.comp finish_poly packed
  exact run.of_enc_eq (fun _ => rfl)

theorem candidates_poly : ComputableInPolyTime candidates C (encList K) := by
  let names := CNF.computableInPolyTime_distinctVars N
  let v := snd C N
  let read := fst (encPair C N) N
  let x := snd (encPair C N) N
  have exclude : ComputableInPolyTime (fun p : CNF Nat × Nat => pinnedExcept p.1 p.2) (encPair C N) K :=
    filterWithInput (test := fun (p : CNF Nat × Nat) w => w != p.2)
      (names.comp (fst C N)) (bool_not.comp (beq x read.snd'))
  exact listAppend' BinaryComponentInterface.candidates_poly
    (mapWithInput (f := pinnedExcept) names exclude)

theorem locate_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => locate p.1 p.2) Task Result :=
  findSome_poly (candidates_poly.comp (snd U C)) prepare_poly

attribute [local irreducible] locate PrivatePivotBinaryInterface.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  have machine := optionElimWithInput (body := fun (_ : Nat × CNF Nat) g => some (TwoSAT.solve g))
    locate_poly PrivatePivotBinaryInterface.solve_with_poly
    ((optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp (snd Task C)))
  exact machine.of_enc_eq (fun p => by cases h : locate p.1 p.2 <;> simp [solveWith,h])

attribute [local irreducible] solveWith CheckedBinaryInterface.budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict := by
  let pack (f : CNF Nat) : Nat × CNF Nat := (CheckedBinaryInterface.budget f,f)
  have packed : ComputableInPolyTime pack C Task := CheckedBinaryInterface.budget_poly.prod (id' (encIn := C))
  have machine : ComputableInPolyTime ((fun p : Nat × CNF Nat => solveWith p.1 p.2) ∘ pack) C Verdict :=
    ComputableInPolyTime.comp solve_with_poly packed
  exact machine.of_enc_eq (fun _ => rfl)

theorem solve_exact {f : CNF Nat} {answer : Bool} (hit : solve f = some answer) :
    answer = true ↔ f.Satisfiable := solve_with_exact hit

end CanonicalResidual.PinSummary.ExteriorScope.CoveredPhaseInterface

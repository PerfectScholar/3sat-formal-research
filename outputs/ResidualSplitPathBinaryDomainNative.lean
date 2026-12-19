import ResidualSplitPathBinaryDomain
import ResidualSplitPathBranchAgreementNative

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names outsideRows_poly)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 550000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Z := encList K
private abbrev F := encPair B L
private abbrev A := encList F
private abbrev J := encPair (encList (encPair (encPair N N) K)) K
private abbrev S := encPair (encPair C R) J
private abbrev E := encPair S C
private abbrev U := encPair E A
private abbrev Q := encPair E L
private abbrev V := encPair U L

private theorem present_poly (b : Bool) : ComputableInPolyTime (fun v => present v b) N L :=
  (binary_mul' (const 3) id').prod (const b)

private theorem paid_poly (b : Bool) : ComputableInPolyTime (fun l => paid l b) L L :=
  (binary_add' (binary_mul' (const 3) (fst N B)) ((snd N B).ite (const 2) (const 1))).prod (const b)

private theorem links_poly : ComputableInPolyTime links N C := by
  have pay (s b : Bool) := (paid_poly b).comp (id'.prod (const s))
  let p₀ := pay false false
  let p₁ := pay true false
  let on := present_poly true
  let r₁ := cons' p₀ (cons' on (const []))
  let r₂ := cons' p₁ (cons' on (const []))
  let r₃ := cons' p₀ (cons' p₁ (const []))
  let r₄ := cons' (present_poly false) (cons' (pay false true) (cons' (pay true true) (const [])))
  exact cons' r₁ (cons' r₂ (cons' r₃ (cons' r₄ (const []))))

private theorem obligations_poly : ComputableInPolyTime obligations R C := by
  let write := cons' ((present_poly false).comp (snd R L).fst') (fst R L)
  let build := mapWithInput (f := fun (p : Clause Nat × Clause Nat) (l : BranchAgreement.Lit) => present l.1 false :: p.2)
    (fst R R) (write.comp ((fst (encPair R R) L).snd'.prod (snd (encPair R R) L)))
  exact build.comp (id'.prod (map (paid_poly true)))

private theorem widths_poly : ComputableInPolyTime widths R C :=
  (beq ((length_list L).comp id') (const 3)).ite
    (cons' (map ((present_poly false).comp (fst N B))) (const [])) (const [])

theorem compile_poly : ComputableInPolyTime compile C C :=
  listAppend'
    (flatMapWithInput (f := fun (_ : CNF Nat) v => links v) (CNF.computableInPolyTime_distinctVars N)
      (links_poly.comp (snd C N)))
    (flatMapWithInput (f := fun (_ : CNF Nat) r => obligations r ++ widths r) id'
      ((listAppend' obligations_poly widths_poly).comp (snd C R)))

private theorem pinsOf_poly : ComputableInPolyTime pinsOf F R := by
  let l := snd B L
  let name := l.fst'
  let negate := l.fst'.prod (bool_not.comp l.snd')
  have off (b : Bool) := (paid_poly false).comp (name.prod (const b))
  let denied := cons' ((present_poly false).comp name) (cons' (off false) (cons' (off true) (const [])))
  let admitted := cons' ((present_poly true).comp name)
    (cons' ((paid_poly true).comp l) (cons' ((paid_poly false).comp negate) (const [])))
  exact (fst B L).ite denied admitted

theorem condition_poly : ComputableInPolyTime (fun p : CNF Nat × BranchAgreement.Facts => condition p.1 p.2)
    (encPair C A) C := by
  have pins := flatMapWithInput (f := fun (_ : CNF Nat × BranchAgreement.Facts) e => pinsOf e)
    (snd C A) (pinsOf_poly.comp (snd (encPair C A) F))
  exact GuardAnchorChain.condition_poly.comp ((fst C A).prod pins)

theorem frame_poly : ComputableInPolyTime (fun p : CNF Nat × BranchAgreement.Facts => frame p.1 p.2)
    (encPair C A) C :=
  (filter (unary_le' (length_list L) (const 2))).comp condition_poly

theorem dead_poly : ComputableInPolyTime (fun p : CNF Nat × BranchAgreement.Facts => dead p.1 p.2)
    (encPair C A) B :=
  GuardImplicationTable.build_poly.fst'.comp frame_poly

attribute [local irreducible] BranchAgreement.split dead ComputableInPolyTime in
private theorem candidateDead_poly :
    ComputableInPolyTime (fun p : ((SeedBoundary.Context × CNF Nat) × BranchAgreement.Facts) × BranchAgreement.Lit =>
      candidateDead p.1.1.1 p.1.1.2 p.1.2 p.2) V B := by
  let p := fst U L
  have facts : ComputableInPolyTime
      (fun p : ((SeedBoundary.Context × CNF Nat) × BranchAgreement.Facts) × BranchAgreement.Lit =>
        BranchAgreement.split p.1.1.1 p.1.2 p.2) V A :=
    BranchAgreement.split_poly.comp ((p.fst'.fst'.prod p.snd').prod (snd U L))
  exact dead_poly.comp (p.fst'.snd'.prod facts)

attribute [local irreducible] candidateDead ComputableInPolyTime in
theorem omissions_poly :
    ComputableInPolyTime (fun p : (SeedBoundary.Context × CNF Nat) × BranchAgreement.Facts =>
      omissions p.1.1 p.1.2 p.2) U K := by
  let p := fst U N
  have query (b : Bool) : ComputableInPolyTime
      (fun p : ((SeedBoundary.Context × CNF Nat) × BranchAgreement.Facts) × Nat =>
        candidateDead p.1.1.1 p.1.1.2 p.1.2 (p.2,b)) (encPair U N) B :=
    candidateDead_poly.comp (p.prod ((snd U N).prod (const b)))
  exact filterWithInput (test := fun (p : (SeedBoundary.Context × CNF Nat) × BranchAgreement.Facts) v =>
    candidateDead p.1.1 p.1.2 p.2 (v,false) &&
    candidateDead p.1.1 p.1.2 p.2 (v,true)) (fst E A).fst'.snd'.snd'
    (bool_and' (query false) (query true))

theorem close_poly :
    ComputableInPolyTime (fun p : (SeedBoundary.Context × CNF Nat) × BranchAgreement.Lit => close p.1.1 p.1.2 p.2)
      Q A := by
  let pending := BranchAgreement.close_poly.comp ((fst E L).fst'.prod (snd E L))
  have banNames : ComputableInPolyTime BranchAgreement.ban N F := (const true).prod (id'.prod (const false))
  have feedback := listAppend' (snd E A) ((map banNames).comp omissions_poly)
  exact feedback.comp ((fst E L).prod pending)

private def readScope (p : CNF Nat × Clause Nat) : Names :=
  decode p.1 (fun v => p.2.contains (v,true))

private theorem readScope_poly : ComputableInPolyTime readScope (encPair C R) K := by
  let frame := encPair C R
  let row := fst frame N
  exact filterWithInput (test := fun (p : CNF Nat × Clause Nat) v => p.2.contains (present v true))
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C R))
    (contains row.snd' ((present_poly true).comp (snd frame N)))

theorem region_poly :
    ComputableInPolyTime (fun p : (SeedBoundary.Context × CNF Nat) × BranchAgreement.Lit => region p.1.1 p.1.2 p.2)
      Q K := by
  let ctx := (fst E L).fst'
  let low := frame_poly.comp ((fst E L).snd'.prod close_poly)
  let pick := TwoSAT.computableInPolyTime_chosenLiterals.comp low
  let result := readScope_poly.comp (ctx.fst'.fst'.prod pick)
  let root := (snd E L).fst'
  have keep : ComputableInPolyTime (fun p : Names × Nat => if p.1.contains p.2 then p.1 else [])
      (encPair K N) K := (contains (fst K N) (snd K N)).ite (fst K N) (const [])
  exact keep.comp (result.prod root)

attribute [local irreducible] region SeedBoundary.setup compile ComputableInPolyTime in
theorem regions_poly : ComputableInPolyTime regions C Z :=
  ((AutarkyProfile.dedup_poly K).comp (mapWithInput (f := fun (p : SeedBoundary.Context × CNF Nat) l =>
    region p.1 p.2 l) (fst S C).fst'.snd' region_poly)).comp (SeedBoundary.setup_poly.prod compile_poly)

attribute [local irreducible] regions passes ComputableInPolyTime in
theorem erase_poly : ComputableInPolyTime erase C C :=
  outsideRows_poly.comp (id'.prod ((flatten N).comp (filterWithInput (test := passes) regions_poly passes_poly)))

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) BranchAgreement.attempt_poly
    (BranchAgreement.attempt_poly.comp erase_poly) ((optionSome B).comp (snd C B))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

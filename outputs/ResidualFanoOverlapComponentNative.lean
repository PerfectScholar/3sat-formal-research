import ResidualFanoOverlapComponentProjection
import ResidualFanoOverlapNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 1450000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev NN := encList N
private abbrev K := encPair N N
private abbrev G := encList K
private abbrev T := encPair N K
private abbrev I := encList (encPair K N)
private abbrev S := encPair T (encPair N T)
private abbrev SS := encList S
private abbrev E := encPair T N
private abbrev ES := encList E
private abbrev P := encPair S N
private abbrev PS := encList P
private abbrev U := encPair I NN
private abbrev Q := encPair I T
private abbrev F := encPair C SS

private theorem increasingSeed_poly : ComputableInPolyTime increasingSeed T B :=
  bool_and' (binary_lt' (fst N K) (snd N K).fst') (binary_lt' (snd N K).fst' (snd N K).snd')

private theorem finishSeed_poly : ComputableInPolyTime finishSeed Q SS := by
  let site := snd Q S
  exact filterWithInput (test := fun (_ : SeedQuery) s => decide (s.1.2.2 < s.2.1)) group_poly
    (binary_lt' site.fst'.snd'.snd' site.snd'.fst')

theorem collect_poly : ComputableInPolyTime collect U SS := by
  have seedsSorted : ComputableInPolyTime (fun p : Index × List Nat => (seeds p.2).filter increasingSeed)
      U (encList T) := (filter increasingSeed_poly).comp (seeds_poly.comp (snd I NN))
  have bundle : ComputableInPolyTime (fun p : (Index × List Nat) × Triple => finishSeed (p.1.1,p.2)) (encPair U T) SS :=
    finishSeed_poly.comp ((fst U T).fst'.prod (snd U T))
  exact flatMapWithInput (encB := S) (f := fun (p : Index × List Nat) t => finishSeed (p.1,t)) seedsSorted bundle

theorem catalog_poly : ComputableInPolyTime catalog C SS :=
  collect_poly.comp ((index_poly.prod GlobalCut.vertexNames_poly).comp GlobalCut.recover_poly)

private theorem anchor_poly : ComputableInPolyTime anchor S N := (snd T (encPair N T)).snd'.fst'

private theorem overlapKeys_poly : ComputableInPolyTime overlapKeys S (encList T) := by
  let seed := fst T (encPair N T)
  let a := seed.fst'
  let b := seed.snd'.fst'
  let c := seed.snd'.snd'
  let d := (snd T (encPair N T)).fst'
  exact cons' seed (cons' (a.prod (b.prod d)) (cons' (a.prod (c.prod d)) (cons' (b.prod (c.prod d)) (const []))))

theorem tags_poly : ComputableInPolyTime tags SS ES := by
  have one : ComputableInPolyTime (fun s : Site => (overlapKeys s).map (·,anchor s)) S ES :=
    mapWithInput (f := fun (s : Site) (t : Triple) => (t,anchor s)) overlapKeys_poly
      ((snd S T).prod (anchor_poly.comp (fst S T)))
  exact NAE.listFlatMap_poly one

private theorem firstOwner_poly : ComputableInPolyTime firstOwner (encPair ES E) N := by
  let input := encPair ES E
  have found : ComputableInPolyTime (fun q : List Tag × Tag => q.1.find? (fun t => t.1 == q.2.1))
      input (encOption E) :=
    findWithInput (test := fun (q : List Tag × Tag) (t : Tag) => t.1 == q.2.1) (fst ES E)
      (beq (snd input E).fst' (fst input E).snd'.fst')
  have read := optionElimWithInput (body := fun (_ : List Tag × Tag) (t : Tag) => t.2) found
    (snd ES E).snd' (snd input E).snd'
  exact read.of_enc_eq (fun p => by cases hit : p.1.find? (fun t => t.1 == p.2.1) <;> simp [firstOwner,hit])

theorem seedLinks_poly : ComputableInPolyTime seedLinks ES G :=
  mapWithInput (f := fun (xs : List Tag) (t : Tag) => (t.2,firstOwner (xs,t))) id'
    ((snd ES E).snd'.prod firstOwner_poly)

private theorem portLinks_poly : ComputableInPolyTime portLinks S G := by
  let tail := (snd T (encPair N T)).snd'.snd'
  exact cons' (anchor_poly.prod tail.fst') (cons' (anchor_poly.prod tail.snd') (const []))

theorem network_poly : ComputableInPolyTime network SS G :=
  (AutarkyProfile.dedup_poly K).comp (listAppend' (NAE.listFlatMap_poly portLinks_poly) (seedLinks_poly.comp tags_poly))

theorem tags_count (ss : List Site) : (tags ss).length = 4 * ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change ((overlapKeys s).map (·,anchor s) ++ tags ss).length = _
    simp only [List.length_append,List.length_map,ih,List.length_cons]
    change 4 + 4 * ss.length = 4 * (ss.length+1)
    omega

theorem network_bound (ss : List Site) : (network ss).length ≤ 6 * ss.length := by
  have ports : (ss.flatMap portLinks).length ≤ ss.length * 2 :=
    List.length_flatMap_le (fun s _ => by rfl)
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_append,seedLinks,List.length_map,tags_count]
  omega

theorem locate_poly : ComputableInPolyTime locate SS PS := by
  let input := encPair SS G
  have entry : ComputableInPolyTime (fun q : (List Site × Graph) × Site =>
      (q.2,Batch.lookup q.1.2 (anchor q.2))) (encPair input S) P :=
    (snd input S).prod (Batch.lookup_poly.comp ((fst input S).snd'.prod (anchor_poly.comp (snd input S))))
  have mapped : ComputableInPolyTime (fun q : List Site × Graph => q.1.map fun s =>
      (s,Batch.lookup q.2 (anchor s))) input PS :=
    mapWithInput (f := fun (q : List Site × Graph) (s : Site) => (s,Batch.lookup q.2 (anchor s))) (fst SS G) entry
  exact mapped.comp ((id' (encIn := SS)).prod (Batch.aliases_poly.comp network_poly))

theorem exposures_poly : ComputableInPolyTime exposures PS G := by
  have rows : ComputableInPolyTime (fun p : Located => (Projection.inside p.1).map (·,p.2)) P G :=
    mapWithInput (f := fun (p : Located) (x : Nat) => (x,p.2)) (Projection.inside_poly.comp (fst S N))
      ((snd P N).prod (fst P N).snd')
  exact NAE.listFlatMap_poly rows

theorem sameOwner_poly : ComputableInPolyTime sameOwner (encPair G N) B := by
  let input := encPair G N
  let state := encPair input N
  let env := (fst state K).fst'
  let e := snd state K
  have check : ComputableInPolyTime (fun p : (Graph × Nat) × Nat =>
      p.1.1.all fun e => e.1 != p.1.2 || e.2 == p.2) state B :=
    allWithInput (test := fun (p : (Graph × Nat) × Nat) (e : Nat × Nat) => e.1 != p.1.2 || e.2 == p.2)
      (fst input N).fst' (bool_or' (ComputableInPolyTime.bne e.fst' env.snd')
        (beq e.snd' (fst state K).snd'))
  exact check.comp ((id' (encIn := input)).prod Batch.lookup_poly)

theorem hiddenByClass_poly : ComputableInPolyTime hiddenByClass (encPair F G) NN := by
  let input := encPair F G
  exact filterWithInput (test := fun (p : (CNF Nat × List Site) × Graph) x => sameOwner (p.2,x))
    (Overlap.hiddenBy_poly.comp (fst F G))
    (sameOwner_poly.comp ((fst input N).snd'.prod (snd input N)))

theorem fragments_poly : ComputableInPolyTime fragments (encPair PS NN) C := by
  let input := encPair PS NN
  let entry := snd input P
  let output := link_poly.comp (entry.snd'.prod (anchor_poly.comp entry.fst'))
  let body := Projection.boundary_poly.comp (entry.fst'.prod (fst input P).snd')
  exact flatMapWithInput (encB := R) (f := fun (p : List Located × List Nat) (x : Located) =>
    link x.2 (anchor x.1) ++ Projection.boundary (x.1,p.2)) (fst PS NN) (listAppend' output body)

attribute [local irreducible] fragments locate exposures hiddenByClass exterior in
theorem replaceAll_poly : ComputableInPolyTime replaceAll F C := by
  let input := encPair F PS
  let scopes := hiddenByClass_poly.comp ((fst F PS).prod (exposures_poly.comp (snd F PS)))
  have replaceBank : ComputableInPolyTime (fun p : (CNF Nat × List Site) × List Located =>
      p.1.1 ++ fragments (p.2,hiddenByClass (p.1,exposures p.2))) input C :=
    listAppend' (fst F PS).fst' (fragments_poly.comp ((snd F PS).prod scopes))
  exact replaceBank.comp ((exterior_poly.prod (snd C SS)).prod (locate_poly.comp (snd C SS)))

attribute [local irreducible] replaceAll catalog in
theorem prepare_poly : ComputableInPolyTime prepare C C :=
  replaceAll_poly.comp ((id' (encIn := C)).prod catalog_poly)

def decideReduced (f : CNF Nat) : Option Bool :=
  if ClauseMinimum.narrow f then some (TwoSAT.solve f) else Overlap.solve f

attribute [local irreducible] TwoSAT.solve Overlap.solve in
theorem decideReduced_poly : ComputableInPolyTime decideReduced C (encOption B) := by
  have check : ComputableInPolyTime ClauseMinimum.narrow C B := computableInPolyTime_all_length_le 2
  exact check.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) Overlap.solve_poly

def solve (f : CNF Nat) : Option Bool := decideReduced (prepare f)

theorem decideReduced_exact {f : CNF Nat} {b : Bool} (hit : decideReduced f = some b) : b = true ↔ f.Satisfiable := by
  by_cases quick : ClauseMinimum.narrow f = true
  · have accept : SignedPacket.decideNarrow f = some b := by
      simpa [decideReduced,SignedPacket.decideNarrow,quick] using hit
    exact SignedPacket.decideNarrow_exact accept
  · have accepted : Overlap.solve f = some b := by simpa [decideReduced,quick] using hit
    exact Overlap.solve_exact accepted

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (decideReduced_exact hit).trans (prepare_sat f)

theorem solve_binary {f : CNF Nat} (shape : ∀ r ∈ prepare f,r.length ≤ 2) :
    solve f = some (TwoSAT.solve (prepare f)) := by
  have narrow := (ClauseMinimum.narrow_exact (prepare f)).mpr shape
  simp [solve,decideReduced,narrow]

attribute [local irreducible] decideReduced prepare in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) := decideReduced_poly.comp prepare_poly

end CanonicalResidual.NAE.FanoIndex.Overlap.Components

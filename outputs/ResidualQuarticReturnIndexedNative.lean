
import ResidualQuarticReturnIndexed
import ResidualBinaryBankTernaryTripleNative
import ResidualPrivateWireCopyFoldSolver
import ResidualThreeLiteralFeedback

namespace CanonicalResidual.FourLiteralReturn.Indexed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ThreeLiteralClosure (Lit alphabet ordered)
open BoundedInputResolution (opposite)
open BinaryBankHull.LearnedFrame.TernaryTriples (filterMapWith)
open ChainMatching.Resource.PrivateTickets
open PrivateWireContraction (prepare prepare_sat prepare_poly)
open PrivateWireContraction.CopyFold (fold fold_sat fold_poly)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encPair L (encPair L L)
private abbrev I := encList V
private abbrev A := encPair I (encPair L L)
private abbrev Q := encPair I (encPair V V)
private abbrev S := encPair Q L
private abbrev T := encPair S L
private abbrev E := encList N
private abbrev QueryInput := List View × View × View

set_option maxHeartbeats 1300000
attribute [local irreducible] ComputableInPolyTime

private theorem flip_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem views_poly : ComputableInPolyTime views R I := by
  let tail := listTail L
  let read := listHeadDWithInput (id' (encIn := R)) (const ((0,false) : Lit))
  let x := read
  let y := read.comp tail
  let z := read.comp (tail.comp tail)
  let make := cons' (x.prod (y.prod z))
    (cons' (y.prod (x.prod z)) (cons' (z.prod (y.prod x)) (cons' (y.prod (z.prod x))
      (cons' (z.prod (x.prod y)) (cons' (x.prod (z.prod y)) (const (encOut := I) []))))))
  have check := beq (length_list L) (const (encOut := U) 3)
  exact (check.ite make (const [])).of_enc_eq (fun r => by
    rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> rfl)

theorem index_poly : ComputableInPolyTime index C I :=
  flatMapWithInput (f := fun (_ : CNF Nat) r => views r) id' (views_poly.comp (snd C R))

private theorem third_poly :
    ComputableInPolyTime (fun a : List View × Lit × Lit => third a.1 a.2.1 a.2.2) A (encOption L) := by
  let key := (fst A V).snd'
  let v := snd A V
  let found := findWithInput (test := fun (a : List View × Lit × Lit) v => hasPair a.2.1 a.2.2 v)
    (fst I (encPair L L)) (bool_and' (beq v.fst' key.fst') (beq v.snd'.fst' key.snd'))
  have use : ComputableInPolyTime (fun p : (List View × Lit × Lit) × View => some p.2.2.2)
      (encPair A V) (encOption L) := (optionSome L).comp v.snd'.snd'
  have run := optionElimWithInput (body := fun (_ : List View × Lit × Lit) v => some v.2.2)
    found (const none) use
  exact run.of_enc_eq (fun a => by unfold third; cases a.1.find? (hasPair a.2.1 a.2.2) <;> rfl)

private def emit (p : QueryInput × Lit) (d : Lit) : Option (Clause Nat) :=
  let a := p.1.2.1
  let b := p.1.2.2
  let c := p.2
  if c == d && distinct a.1 a.2.1 b.2.1 a.2.2 b.2.2 c then some [a.2.2,b.2.2,c] else none

private theorem emit_poly : ComputableInPolyTime
    (fun t : (QueryInput × Lit) × Lit => emit t.1 t.2) T (encOption R) := by
  let head := (fst S L).fst'.snd'.fst'
  let mate := (fst S L).fst'.snd'.snd'
  let c := (fst S L).snd'
  let d := snd S L
  let namesOut := cons' head.fst'.fst' (cons' head.snd'.fst'.fst' (cons' mate.snd'.fst'.fst'
    (cons' head.snd'.snd'.fst' (cons' mate.snd'.snd'.fst' (cons' c.fst' (const (encOut := E) []))))))
  let size := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp namesOut)
  let eq6 := beq size (const (encOut := U) 6)
  let yes := (optionSome R).comp (cons' head.snd'.snd' (cons' mate.snd'.snd' (cons' c (const []))))
  exact (bool_and' (beq c d) eq6).ite yes (const none)

theorem query_poly : ComputableInPolyTime
    (fun p : List View × View × View => query p.1 p.2.1 p.2.2) Q (encOption R) := by
  let table := fst I (encPair V V)
  let a := (snd I (encPair V V)).fst'
  let b := (snd I (encPair V V)).snd'
  let test := beq (flip_poly.comp a.fst') b.fst'
  let left := third_poly.comp (table.prod ((flip_poly.comp a.snd'.fst').prod b.snd'.snd'))
  let right := third_poly.comp ((table.prod ((flip_poly.comp b.snd'.fst').prod a.snd'.snd')).comp (fst Q L))
  let proceed := optionElimWithInput (body := emit) right (const none) emit_poly
  let chosen := optionElimWithInput
    (body := fun (p : QueryInput) c =>
      (third p.1 (opposite p.2.2.2.1) p.2.1.2.2).elim none (emit (p,c)))
    left (const none) proceed
  exact (test.ite chosen (const none)).of_enc_eq (fun p => by
    apply congrArg (encOption R)
    simp only [Function.comp_apply]
    cases h : third p.1 (opposite p.2.1.2.1) p.2.2.2.2 <;>
      cases k : third p.1 (opposite p.2.2.2.1) p.2.1.2.2 <;>
      simp [query,emit,h,k])

theorem collect_poly : ComputableInPolyTime collect I C := by
  let input := encPair I V
  let lookup := query_poly.comp ((fst input V).fst'.prod ((fst input V).snd'.prod (snd input V)))
  let inside := filterMapWith (model := fun (p : List View × View) b => query p.1 p.2 b)
    (fst I V) lookup
  exact flatMapWithInput (f := fun (table : List View) a => table.filterMap (query table a)) id' inside

theorem recover_poly : ComputableInPolyTime recover C C := by
  have all : ComputableInPolyTime alphabet C R := (AutarkyProfile.dedup_poly L).comp (flatten L)
  have normalize : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => ordered p.1 p.2)
      (encPair R R) R :=
    filterWithInput (fst R R) (contains (fst (encPair R R) L).snd' (snd (encPair R R) L))
  have render := mapWithInput (f := fun (p : Clause Nat × CNF Nat) r => ordered p.1 r) (snd R C)
    (normalize.comp ((fst (encPair R C) R).fst'.prod (snd (encPair R C) R)))
  exact (AutarkyProfile.dedup_poly R).comp (render.comp (all.prod (collect_poly.comp index_poly)))

theorem enrich_poly : ComputableInPolyTime enrich C C := listAppend' id' recover_poly

private abbrev O := encOption B

def afterFold (f : CNF Nat) : Option Bool :=
  (MixedOrientation.readCNF f).elim none (fun g =>
    ShortResolution.attemptCNF (enrich (fold (prepare (MixedOrientation.compressed g)))))

private theorem afterFold_exact {f : CNF Nat} {b : Bool} (h : afterFold f = some b) :
    b = true ↔ f.Satisfiable := by
  cases read : MixedOrientation.readCNF f with
  | none => simp [afterFold,read] at h
  | some g =>
    let base := prepare (MixedOrientation.normalized f)
    let ext := enrich (fold base)
    have yes : ShortResolution.attemptCNF ext = some b := by
      simpa [afterFold,read,MixedOrientation.normalized,base,ext] using h
    exact (ShortResolution.attemptCNF_sound yes).trans
      ((exists_congr (enrich_exact (fold base))).trans ((fold_sat _).trans
        ((prepare_sat _).trans (MixedOrientation.normalized_exact read))))

attribute [local irreducible] ShortResolution.attemptCNF enrich fold prepare MixedOrientation.compressed
  MixedOrientation.readCNF in
private theorem afterFold_poly : ComputableInPolyTime afterFold C O := by
  have before := fold_poly.comp (prepare_poly.comp MixedOrientation.compressed_poly)
  have steps := ShortResolution.attemptCNF_poly.comp (enrich_poly.comp before)
  let run := optionElimWithInput (body := fun (_ : CNF Nat) g =>
    ShortResolution.attemptCNF (enrich (fold (prepare (MixedOrientation.compressed g)))))
    MixedOrientation.readCNF_poly (const (encOut := O) none) (steps.comp (snd C C))
  exact run.of_enc_eq (fun _ => rfl)

def solve (f : CNF Nat) : Option Bool :=
  (PrivateWireContraction.CopyFold.solve f).orElse (fun _ => afterFold f)

theorem solve_retains {f : CNF Nat} {b : Bool} (h : PrivateWireContraction.CopyFold.solve f = some b) :
    solve f = some b := by simp [solve,h]

theorem solve_exact {f : CNF Nat} {b : Bool} (h : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases old : PrivateWireContraction.CopyFold.solve f with
  | none => exact afterFold_exact (by simpa [solve,old] using h)
  | some a => exact PrivateWireContraction.CopyFold.solve_exact (by simpa [solve,old] using h)

theorem solve_poly : ComputableInPolyTime solve C O := by
  let run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    PrivateWireContraction.CopyFold.solve_poly afterFold_poly ((optionSome B).comp (snd C B))
  exact run.of_enc_eq (fun f => by cases old : PrivateWireContraction.CopyFold.solve f <;> simp [solve,old])

#print axioms index_poly
#print axioms recover_poly
#print axioms solve_retains
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.FourLiteralReturn.Indexed

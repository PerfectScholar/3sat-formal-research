import ResidualPhaseChoiceHellyEdgeNeighborhood
import ResidualPhaseChoiceHellyNeighborhoodNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.EdgeNeighborhood

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Choice Edge Domain State Relation allowed)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev E := encPair V V
private abbrev W := encPair V E
private abbrev Z := encPair L (encPair L L)
private abbrev Vs := encList V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev Q := encPair T D
private abbrev P := encPair S D
private abbrev X := encPair Q (encPair T Vs)
private abbrev Y := encPair X (encPair W Z)
private abbrev F := encPair T B
private abbrev O := encOption B
private abbrev A := encPair E O
private abbrev Job := Data × Triple × Witnesses

set_option maxHeartbeats 4100000
set_option maxRecDepth 13000
attribute [local irreducible] ComputableInPolyTime

theorem queries_poly : ComputableInPolyTime queries X T := by
  let d := fst X E
  let pair := snd X E
  let pool := d.snd'.snd'
  have ends := bool_and' (contains pool pair.fst') (contains pool pair.snd')
  have ordered := unary_lt' pair.fst'.fst' pair.snd'.fst'
  have compatible := ChoicePair.allowed_poly.comp (d.snd'.fst'.prod pair)
  have active := filterWithInput (test := fun (d : Data) e => eligibleEdge d e) (snd Q (encPair T Vs)).fst'
    (bool_and' (bool_and' ends ordered) compatible)
  exact (AutarkyProfile.dedup_poly E).comp active

theorem common_neighbors_poly : ComputableInPolyTime (fun p : Data × Edge => commonNeighbors p.1 p.2) (encPair X E) Vs := by
  let fields := fst (encPair X E) V
  let r := fields.fst'.snd'.fst'
  let a := fields.snd'.fst'
  let b := fields.snd'.snd'
  let c := snd (encPair X E) V
  have left := coherent_choices_poly.comp (r.prod (a.prod c))
  have right := coherent_choices_poly.comp (r.prod (b.prod c))
  exact filterWithInput (test := fun (p : Data × Edge) x => coherent p.1.2.1 p.2.1 x && coherent p.1.2.1 p.2.2 x)
    (fst X E).snd'.snd' (bool_and' left right)

theorem review_poly : ComputableInPolyTime (fun p : Data × Edge => review p.1 p.2) (encPair X E) O := by
  let d := fst X Vs
  let ns := snd X Vs
  have closed := Neighborhood.clique_poly.comp (d.snd'.fst'.prod ns)
  have answer := Neighborhood.has_witness_poly.ite (const (encOut := O) (some true))
    (closed.ite (const (encOut := O) (some false)) (const (encOut := O) none))
  exact answer.comp ((fst X E).prod common_neighbors_poly)

theorem select_poly : ComputableInPolyTime select X (encOption A) := by
  have packets := mapWithInput (f := fun (d : Data) e => (e,review d e)) queries_poly ((snd X E).prod review_poly)
  exact findWithInput (test := fun (_ : Data) p => p.2.isSome) packets (optionIsSome (snd X A).snd')

private theorem cut_poly : ComputableInPolyTime (fun p : Relation × Edge => cut p.1 p.2) (encPair T E) T := by
  let arg := encPair T E
  let pair := (fst arg E).snd'
  let seen := snd arg E
  have fwd := bne seen pair
  have rev := bne seen (pair.snd'.prod pair.fst')
  exact filterWithInput (test := fun (p : Relation × Edge) e => e != p.2 && e != (p.2.2,p.2.1)) (fst T E)
    (bool_and' fwd rev)

private theorem apply_review_poly : ComputableInPolyTime (fun p : Relation × (Edge × Option Bool) => applyReview p.1 p.2)
    (encPair T A) F := by
  let I := encPair T A
  let fields := fst I B
  let old := fields.fst'
  let candidate := fields.snd'.fst'
  have remove := cut_poly.comp (old.prod candidate)
  have step := (snd I B).ite (remove.prod (const (encOut := B) false)) (old.prod (const (encOut := B) true))
  have result := optionElimWithInput (body := fun (p : Relation × (Edge × Option Bool)) b =>
      if b then (cut p.1 p.2.1,false) else (p.1,true)) (snd T A).snd' ((fst T A).prod (const (encOut := B) false)) step
  exact result.of_enc_eq (fun p => by cases h : p.2.2 with | none => simp [applyReview,h] | some b => cases b <;> simp [applyReview,h])

theorem step_poly : ComputableInPolyTime (fun p : Data × Stage => step p.1 p.2) (encPair X F) F := by
  let d := fst X F
  let s := snd X F
  let input := d.fst'.prod (s.fst'.prod d.snd'.snd')
  have picked := select_poly.comp input
  have body := apply_review_poly.comp (((fst (encPair X F) A).snd'.fst').prod (snd (encPair X F) A))
  have next := optionElimWithInput (body := fun (p : Data × Stage) a => applyReview p.2.1 a) picked s body
  exact s.snd'.ite s next

theorem sweep_edges_poly : ComputableInPolyTime sweepEdges X F := by
  let edges := (snd Q (encPair T Vs)).fst'
  have fuel := unary_succ.comp ((length_list E).comp edges)
  have initial := edges.prod (const (encOut := B) false)
  exact (iterateWith_spec id' fuel initial step_poly
    (fun d _ s => s.1.Sublist d.2.1) (fun _ => List.Sublist.refl _)
    (fun d _ s _ sub => (step_sublist d s).trans sub) initial.polyBounded_length
    (fun d _ s _ sub => by
      have bits : (T s.1).length ≤ (T d.2.1).length := length_encList_sublist E sub
      change (F s).length ≤ (F (d.2.1,false)).length
      simp only [length_encPair,encBool_apply,List.length_singleton]
      omega)).1

theorem unary_poly : ComputableInPolyTime unary X B := by
  let ctx := fst (encPair X V) L
  let w := snd (encPair X V) L
  let a := ctx.snd'
  let ds := fst X V
  let menu := (fst Q (encPair T Vs)).snd'.fst'
  have empty : ComputableInPolyTime (fun xs : List Lit => xs.isEmpty) R B := by fun_prop
  have found := anyWithInput (test := fun (p : Data × Choice) w => supports p.1.1 w p.2)
    (menu.comp ds) (Anchored.supports_poly.comp (ctx.fst'.fst'.prod (w.prod a)))
  have all := allWithInput (test := fun (d : Data) a => d.1.2.1.any (fun w => supports d.1 w a))
    (snd Q (encPair T Vs)).snd' found
  exact bool_and' (bool_not.comp (empty.comp menu)) all

theorem inspect_poly : ComputableInPolyTime inspect X O := by
  let d := fst X F
  let s := snd X F
  let input := d.fst'.prod (s.fst'.prod d.snd'.snd')
  have empty : ComputableInPolyTime (fun rs : Relation => rs.isEmpty) T B := by fun_prop
  have noneLeft := empty.comp (queries_poly.comp input)
  have after := s.snd'.ite (const (encOut := O) (some false))
    (noneLeft.ite (const (encOut := O) (some true)) (const (encOut := O) none))
  exact unary_poly.ite (after.comp (id'.prod sweep_edges_poly)) (const (some false))

theorem inspect_wide_poly : ComputableInPolyTime inspectWide X O := by
  have combined := optionElimWithInput (body := fun (_ : Data) b => some b)
    Neighborhood.inspect_poly inspect_poly ((optionSome B).comp (snd X B))
  exact combined.of_enc_eq (fun d => by cases h : Neighborhood.inspect d <;> simp [inspectWide,h])

theorem resolves_poly : ComputableInPolyTime (fun p : Job => resolves p.1 p.2.1 p.2.2) Y B := by
  let len := (length_list L).comp (fst Q (encPair T Vs)).snd'.fst'
  have large := beq inspect_wide_poly (const (encOut := O) (some true))
  have choose := (unary_le' len (const 3)).ite ShortTail.short_poly large
  apply (choose.comp (MaximalSupports.compress_poly.comp ShortTail.narrow_poly)).of_enc_eq
  intro p
  by_cases h : (MaximalSupports.compress (narrow p.1 p.2.1 p.2.2)).1.2.1.length ≤ 3 <;> simp [resolves,h]

theorem refined_poly : ComputableInPolyTime (fun p : State × Domain => refined p.1 p.2) P B :=
  refined_with_poly resolves_poly

private theorem eligible_poly : ComputableInPolyTime (fun p : State × Domain => eligible p.1 p.2) P B :=
  bool_or' (bool_and' (unary_le' ((length_list L).comp (snd S D).fst') (const 3))
    (bool_not.comp Local.badLocal_poly)) refined_poly

theorem advance_poly : ComputableInPolyTime advance S S := by
  have found : ComputableInPolyTime pick S (encOption D) := findWithInput (fst G T) eligible_poly
  have work := optionElimWithInput (body := project) found id' ChoiceHelly.project_poly
  exact (ChoicePair.emptyDomain_poly.ite id' work).of_enc_eq (fun s => by cases h : pick s <;> simp [advance,h])

theorem advance_bits (s : State) : (S (advance s)).length ≤ (S s).length := by
  by_cases empty : ChoicePair.emptyDomain s = true
  · simp [advance,empty]
  cases h : pick s with
  | none => simp [advance,empty,h]
  | some r => simpa [advance,empty,h] using project_bits s r

theorem sweep_poly : ComputableInPolyTime sweep S S := by
  have fuel := (length_list D).comp (fst G T)
  exact (iterate_spec fuel id' advance_poly (fun s _ t => (S t).length ≤ (S s).length)
    (fun _ => le_rfl) (fun _ _ t _ h => (advance_bits t).trans h) PolyBounded.self
    (fun _ _ _ _ h => h)).1

theorem finish_poly : ComputableInPolyTime finish S (encOption B) := ChoicePair.decideResidual_poly.comp sweep_poly

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.EdgeNeighborhood

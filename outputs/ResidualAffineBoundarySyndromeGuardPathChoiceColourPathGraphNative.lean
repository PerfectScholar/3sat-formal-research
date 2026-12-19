import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathGraphPadding

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4450

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev V := encList N
private abbrev O := encOption N
private abbrev S := encPair O B
private abbrev Ss := encList S
private abbrev CellCode := encPair S S
private abbrev TrackCode := encList CellCode
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es
private abbrev Row := encPair N Ss
private abbrev NamedTrack := encPair N TrackCode

private theorem rail_poly : ComputableInPolyTime (fun p : Nat × Bool => rail p.1 p.2) (encPair N B) N := by
  let b := (snd N B).ite (const (encOut := N) 1) (const 0)
  exact binary_pair' (const 1) (binary_pair' (fst N B) b)

private theorem node_poly : ComputableInPolyTime (fun p : Nat × Nat => node p.1 p.2) E N :=
  binary_pair' (const 2) (binary_pair' (fst N N) (snd N N))

private theorem port_poly : ComputableInPolyTime port S N := by
  let assignVar := rail_poly.comp ((snd S N).prod (fst S N).snd')
  have pinned : ComputableInPolyTime (fun p : Signal => pole (if p.2 then 2 else 1)) S N :=
    ((snd O B).ite (const (encOut := N) (pole 2)) (const (pole 1))).of_enc_eq
      (fun p => by cases p.2 <;> rfl)
  exact optionElimWithInput (body := fun (p : Signal) n => rail n p.2) (fst O B) pinned assignVar

private theorem pairSignals_poly : ComputableInPolyTime (fun p : Cell => [p.1,p.2]) CellCode Ss :=
  cons' (fst S S) (cons' (snd S S) (const []))

theorem signals_poly : ComputableInPolyTime signals TrackCode Ss := by
  have flattening := (flatten S).comp (map pairSignals_poly)
  exact flattening.of_enc_eq (fun t => by simp [signals,List.flatMap_def])

theorem railNames_poly : ComputableInPolyTime railNames encBank V := by
  let all := (flatten S).comp (map signals_poly)
  let value := cons' (snd S N) (const (encOut := V) [])
  have names := optionElimWithInput (body := fun (_ : Signal) n => [n]) (fst O B) (const []) value
  have same : (fun s : Signal => s.1.toList) = (fun s : Signal => s.1.elim [] (fun n => [n])) := by
    funext s
    cases s.1 <;> rfl
  exact ((AutarkyProfile.dedup_poly N).comp ((flatten N).comp ((map names).comp all))).of_enc_eq (fun _ => by
    simp [railNames,List.flatMap_def,Function.comp_def,same])

private theorem rails_poly : ComputableInPolyTime rails N Es := by
  let t := rail_poly.comp (id'.prod (const (encOut := B) true))
  let f := rail_poly.comp (id'.prod (const (encOut := B) false))
  let p := const (encIn := N) (encOut := N) (pole 0)
  exact cons' (t.prod f) (cons' (t.prod p) (cons' (f.prod p) (const [])))

private theorem line_poly : ComputableInPolyTime (fun p : Nat × List Signal => line p.1 p.2) Row Es := by
  let length := (length_list S).comp (snd N Ss)
  let range := unary_range' (unary_add' length (const (encOut := U) 1))
  let x := (fst Row U).fst'
  let i := unary_to_binary.comp (snd Row U)
  let current := node_poly.comp (x.prod i)
  let next := node_poly.comp (x.prod (binary_add' i (const 1)))
  have build := mapWithInput (f := fun (p : Nat × List Signal) i => (node p.1 i,node p.1 (i+1))) range (current.prod next)
  exact build.of_enc_eq (fun _ => by simp [line])

private theorem spokes_poly : ComputableInPolyTime (fun p : Nat × List Signal => spokes p.1 p.2) Row Es := by
  let Position := encPair S U
  let pair := snd Row Position
  let stage := binary_add' (unary_to_binary.comp pair.snd') (const 1)
  let site := node_poly.comp ((fst Row Position).fst'.prod stage)
  let lead := port_poly.comp pair.fst'
  exact mapWithInput (f := fun (p : Nat × List Signal) (x : Signal × Nat) => (node p.1 (x.2+1),port x.1))
    ((zipIdx S).comp (snd N Ss)) (site.prod lead)

private theorem terminals_poly : ComputableInPolyTime (fun p : Nat × List Signal => terminals p.1 p.2) Row Es := by
  let first := node_poly.comp ((fst N Ss).prod (const (encOut := N) 0))
  let len := binary_add' (length_list_binary' (snd N Ss)) (const 1)
  let last := node_poly.comp ((fst N Ss).prod len)
  let p := const (encIn := Row) (encOut := N) (pole 1)
  let q := const (encIn := Row) (encOut := N) (pole 2)
  exact cons' (first.prod p) (cons' (first.prod q) (cons' (last.prod p) (cons' (last.prod q) (const []))))

private theorem trackEdges_poly : ComputableInPolyTime (fun p : Nat × Track => trackEdges p.1 p.2)
    NamedTrack Es :=
  (listAppend' (listAppend' line_poly spokes_poly) terminals_poly).comp
    ((fst N TrackCode).prod (signals_poly.comp (snd N TrackCode)))

theorem edges_poly : ComputableInPolyTime edges encBank Es := by
  let position := (zipIdx TrackCode)
  let i := unary_to_binary.comp (snd TrackCode U)
  let index := i.prod (fst TrackCode U)
  let localEdges := (flatten E).comp ((map (trackEdges_poly.comp index)).comp position)
  let shared := (flatten E).comp ((map rails_poly).comp railNames_poly)
  exact (listAppend' (listAppend' (const (encOut := Es) triangle) shared) localEdges).of_enc_eq (fun _ => by
    simp [edges,List.flatMap_def,Function.comp_def])

theorem graph_poly : ComputableInPolyTime graph encBank G := by
  let ends := cons' (fst N N) (cons' (snd N N) (const (encOut := V) []))
  let nodes := (flatten N).comp (map ends)
  exact ((nodes.prod id').comp edges_poly).of_enc_eq (fun _ => by simp [graph,List.flatMap_def])

theorem hardGraph_poly : ComputableInPolyTime hardGraph encBank G :=
  (ColourApexFold.DegreeAttachment.attach_poly 4).comp
    (ColourApexFold.LargeGirthPadding.pad_poly.comp graph_poly)

theorem rawBank_poly : ComputableInPolyTime rawBank encBank encCNF :=
  ChoiceColourFrame.raw_poly.comp hardGraph_poly

def realizedCNF (f : CNF Nat) : CNF Nat := rawBank (fromCNF f).2

theorem realizedCNF_poly : ComputableInPolyTime realizedCNF encCNF encCNF :=
  rawBank_poly.comp ((snd encSystem encBank).comp fromCNF_poly)

theorem realizedCNF_exact (f : CNF Nat) : (realizedCNF f).Satisfiable ↔ f.Satisfiable :=
  (raw_exact (fromCNF f).2).trans (fromCNF_exact f)

theorem realizedCNF_declines (f : CNF Nat) : ChoiceCoherent.attempt (realizedCNF f) = none :=
  raw_declines (fromCNF f).2

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization

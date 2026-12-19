import SideProjectionStar

namespace CanonicalResidual.Coverage.SideProjectionStar

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth.ChoiceBipartite

set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encList encNat
private abbrev H := encList V
private abbrev E := encPair encNat encNat
private abbrev ES := encList E
private abbrev AE := ParityReach.encEdge
private abbrev AS := ParityReach.encEdges
private abbrev P := encPair H (encPair ES AS)
private abbrev S := encPair ES (encPair H H)
private abbrev G := ConflictTransversal.encInstance encNat
private abbrev O := encOption encBool

private theorem widthCheck_poly : ComputableInPolyTime NAE.SharedSelectors.widthCheck C encBool :=
  allWithInput (id' (encIn := C))
    (unary_le' ((length_list L).comp (snd C R)) (const 3))

private theorem choiceRows_poly : ComputableInPolyTime choiceRows C H := by
  have signs : ComputableInPolyTime (fun r : Clause Nat => r.all Prod.snd) R encBool :=
    allWithInput (id' (encIn := R)) (snd R L).snd'
  have valid := bool_and' (bool_not.comp (listIsEmpty' L)) signs
  exact (map (map (fst encNat encBool))).comp (filter valid)

private theorem denials_poly : ComputableInPolyTime denials C ES := by
  have neg : ComputableInPolyTime (fun r : Clause Nat => r.all (fun l => !l.2)) R encBool :=
    allWithInput (id' (encIn := R)) (bool_not.comp (snd R L).snd')
  have good := bool_and' (decide_eq' (length_list L) (const 2)) neg
  have loc (j : Nat) : ComputableInPolyTime (fun r : Clause Nat => (r.getD j (0,false)).1) R encNat :=
    (fst encNat encBool).comp ((listGetDWithInput id' (const j) (0,false)).of_enc_eq
      (fun _ => by simp [List.getD_eq_getElem?_getD]))
  exact (map ((loc 0).prod (loc 1))).comp (filter good)

private theorem owner_poly :
    ComputableInPolyTime (fun p : Rows × Nat => owner p.1 p.2) (encPair H encNat) encNat :=
  unary_to_binary.comp (findIdxWithInput (pred := fun (p : Rows × Nat) r => r.contains p.2)
    (fst H encNat) (contains (snd (encPair H encNat) V) (fst (encPair H encNat) V).snd'))

private theorem rowGraph_poly :
    ComputableInPolyTime (fun p : Rows × Edges => rowGraph p.1 p.2) (encPair H ES) AS := by
  let pair := encPair H ES
  let orig := fst pair E
  let e := snd pair E
  have add : ComputableInPolyTime (fun p : (Rows × Edges) × Edge => rowArc p.1.1 p.2)
      (encPair pair E) AE :=
    (owner_poly.comp (orig.fst'.prod e.fst')).prod
      ((owner_poly.comp (orig.fst'.prod e.snd')).prod (const true))
  have arcs := mapWithInput (f := fun (p : Rows × Edges) e => rowArc p.1 e) (snd H ES) add
  let vertex := snd pair AE
  let count := (length_list_binary V).comp (fst pair AE).fst'
  have keep : ComputableInPolyTime (fun p : (Rows × Edges) × ParityReach.Edge => onRows p.1.1 p.2)
      (encPair pair AE) encBool :=
    bool_and' (binary_lt' vertex.fst' count) (binary_lt' vertex.snd'.fst' count)
  exact (AutarkyProfile.dedup_poly AE).comp (filterWithInput arcs keep)

private theorem context_poly : ComputableInPolyTime context C P := by
  let pair := encPair H ES
  have data := (fst H ES).prod ((snd H ES).prod rowGraph_poly)
  exact data.comp (choiceRows_poly.prod denials_poly)

private theorem rowOK_poly : ComputableInPolyTime rowOK V encBool :=
  bool_and' (bool_not.comp (listIsEmpty' encNat)) (unary_le' (length_list encNat) (const 3))

private theorem arcOK_poly : ComputableInPolyTime arcOK AE encBool :=
  bool_and' (bool_and' (beq (fst encNat (encPair encNat encBool)) (const 0))
    (binary_lt' (const 0) (snd encNat (encPair encNat encBool)).fst'))
    (snd encNat (encPair encNat encBool)).snd'

private theorem fans_poly : ComputableInPolyTime fans P encBool := by
  let edges := (snd H (encPair ES AS)).snd'
  have shaped := allWithInput (test := fun (_ : Context) a => arcOK a) edges
    (arcOK_poly.comp (snd P AE))
  have size := (length_list V).comp ((listTail V).comp (fst H (encPair ES AS)))
  have indices := ComputableInPolyTime.range.comp size
  let i := unary_to_binary.comp (unary_add' (snd P encUnary) (const 1))
  let point := (const (encOut := encNat) 0).prod (i.prod (const (encOut := encBool) true))
  have covered := allWithInput (test := fun (p : Context) i => p.2.2.contains (0,i+1,true))
    indices (contains (edges.comp (fst P encUnary)) point)
  exact bool_and' shaped covered

private theorem starts_poly : ComputableInPolyTime
    (fun p : Row × Row => SideProjection.starts p.1 p.2) (encPair V V) encBool := by
  exact allWithInput (snd V V) (bool_not.comp
    (contains (fst (encPair V V) encNat).fst' (snd (encPair V V) encNat)))

private theorem sinkRows_poly : ComputableInPolyTime
    (fun p : Edges × Rows => sinkRows p.1 p.2) (encPair ES H) encBool := by
  let input := encPair ES H
  let starts := starts_poly.comp ((((map (snd encNat encNat)).comp (fst input V).fst')).prod (snd input V))
  exact allWithInput (snd ES H) (bool_not.comp starts)

private theorem checkContext_poly : ComputableInPolyTime checkContext P encBool := by
  let rows := fst H (encPair ES AS)
  let edges := (snd H (encPair ES AS)).fst'
  let head := listHeadDWithInput rows (const ([] : Row))
  let tail := (listTail V).comp rows
  have nonempty := bool_not.comp ((listIsEmpty' V).comp rows)
  have small := allWithInput (test := fun (_ : Context) r => rowOK r) rows (rowOK_poly.comp (snd P V))
  have orient := SideProjection.shape_poly.comp (edges.prod ((cons' head (const [])).prod tail))
  have sink := sinkRows_poly.comp (edges.prod tail)
  exact bool_and' (bool_and' (bool_and' (bool_and' nonempty small) orient) sink) fans_poly

private theorem checkAligned_poly : ComputableInPolyTime
    (fun a : Graph × Context => checkAligned a.1 a.2) (encPair G P) encBool := by
  let g := fst G P
  let p := snd G P
  exact bool_and' (bool_and' (beq g.fst' p.fst') (beq g.snd' p.snd'.fst'))
    (checkContext_poly.comp p)

theorem recognizes_poly : ComputableInPolyTime recognizes C encBool := by
  have decoded := ConflictTransversal.decode_poly.comp SideProjection.invert_poly
  have structural := optionElimWithInput
    (body := fun (f : CNF Nat) g => checkAligned g (context f))
    decoded (const false)
    (checkAligned_poly.comp ((snd C G).prod (context_poly.comp (fst C G))))
  exact bool_and' widthCheck_poly structural

def checkedSolve (f : CNF Nat) : Option Bool :=
  if recognizes f then SideProjection.solveCNF f else none

theorem checkedSolve_poly : ComputableInPolyTime checkedSolve C O :=
  recognizes_poly.ite SideProjection.solveCNF_poly (const none)

theorem recognized_family_decides {f : CNF Nat} (h : Family f) :
    ∃ b, checkedSolve f = some b ∧ SideProjection.solveCNF f = some b ∧
      (b = true ↔ f.Satisfiable) := by
  obtain ⟨b,hit,correct⟩ := returns_on_family h
  exact ⟨b,by simp only [checkedSolve,(recognizes_exact f).mpr h,ite_true,hit],hit,correct⟩

theorem uniform_handoff :
    ComputableInPolyTime recognizes encCNF encBool ∧
    ComputableInPolyTime checkedSolve encCNF (encOption encBool) ∧
    ∀ f, Family f → ∃ b, SideProjection.solveCNF f = some b ∧ (b = true ↔ f.Satisfiable) :=
  ⟨recognizes_poly,checkedSolve_poly,fun _ h => returns_on_family h⟩

end CanonicalResidual.Coverage.SideProjectionStar

#print axioms CanonicalResidual.Coverage.SideProjectionStar.uniform_handoff


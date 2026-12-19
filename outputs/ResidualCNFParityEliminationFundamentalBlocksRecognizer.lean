import ResidualCNFParityEliminationFundamentalBlocksNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks.Wiring

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)

set_option maxHeartbeats 3100000
set_option maxRecDepth 8900
attribute [local irreducible] ComputableInPolyTime

def rowLinks (r : Eqn) : List Edge := r.vars.map (r.vars.headD 0, ·)

def incidence (edges : List Edge) : List Edge := (build edges).flatMap rowLinks

private theorem incidence_mem {edges : List Edge} {u v : Nat} :
    (u,v) ∈ incidence edges ↔ ∃ e ∈ chords edges (greedyTree edges),
      u = key e ∧ (v = key e ∨ ∃ d ∈ path (greedyTree edges) e, v = key d) := by
  simp only [incidence,build,List.mem_flatMap,List.mem_map,Prod.mk.injEq,rowLinks]
  constructor
  · rintro ⟨r,⟨e,he,rfl⟩,x,hx,root,tip⟩
    change x ∈ key e :: (path (greedyTree edges) e).map key at hx
    refine ⟨e,he,root.symm,?_⟩
    rcases List.mem_cons.mp hx with rfl | further
    · exact Or.inl tip.symm
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp further
      exact Or.inr ⟨d,hd,tip.symm⟩
  · rintro ⟨e,he,rfl,near⟩
    refine ⟨row (greedyTree edges) e,⟨e,he,rfl⟩,v,?_,rfl,rfl⟩
    rcases near with rfl | ⟨d,hd,rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hd)

theorem incidence_exact (edges : List Edge) (e d : Edge) :
    Linked (incidence edges) (key e) (key d) ↔ SameBlock edges (greedyTree edges) e d := by
  constructor
  · intro path
    suffices every : ∀ u v, Linked (incidence edges) u v →
        SameBlock edges (greedyTree edges) (decodeKey u) (decodeKey v) by
      simpa only [decode_key] using every _ _ path
    intro u v route
    induction route with
    | rel x y used =>
      obtain ⟨a,complete,rfl,rfl | ⟨b,kept,rfl⟩⟩ := incidence_mem.mp used
      · exact Relation.EqvGen.refl _
      · have step : SameBlock edges (greedyTree edges) a b := Relation.EqvGen.rel _ _ ⟨complete,kept⟩
        simpa only [decode_key] using step
    | refl => exact Relation.EqvGen.refl _
    | symm x y _ prev => exact Relation.EqvGen.symm _ _ prev
    | trans x y z _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  · intro path
    induction path with
    | rel a b near =>
      exact Relation.EqvGen.rel _ _ (incidence_mem.mpr ⟨a,near.1,rfl,Or.inr ⟨b,near.2,rfl⟩⟩)
    | refl => exact Relation.EqvGen.refl _
    | symm x y _ prev => exact Relation.EqvGen.symm _ _ prev
    | trans x y z _ _ first last => exact Relation.EqvGen.trans _ _ _ first last

def equalRow (e : Edge) : Eqn := ⟨[e.1,e.2],false⟩

def linkedCheck (arcs : List Edge) (e : Edge) : Bool :=
  !XORSAT.solve (difference e :: arcs.map equalRow)

theorem linkedCheck_exact (arcs : List Edge) (e : Edge) :
    linkedCheck arcs e = true ↔ Linked arcs e.1 e.2 := by
  have unsat : linkedCheck arcs e = true ↔
      ¬ ∃ p : Potential, edgeBit p e = true ∧ ∀ d ∈ arcs, edgeBit p d = false := by
    simp [linkedCheck,Bool.eq_false_iff,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,AffineSystem.Holds,
      difference,equalRow,AffineEquation.Holds,edgeBit,Bool.add_eq_xor]
  rw [unsat]
  constructor
  · intro rejects
    classical
    by_contra absent
    let p (v : Nat) := decide (Linked arcs e.1 v)
    have self : Linked arcs e.1 e.1 := Relation.EqvGen.refl _
    apply rejects
    refine ⟨p,by simp [edgeBit,p,self,absent],?_⟩
    intro d hd
    have step : Linked arcs d.1 d.2 := Relation.EqvGen.rel _ _ hd
    have eq : Linked arcs e.1 d.1 ↔ Linked arcs e.1 d.2 :=
      ⟨fun p => Relation.EqvGen.trans _ _ _ p step,fun p =>
        Relation.EqvGen.trans _ _ _ p (Relation.EqvGen.symm _ _ step)⟩
    simp [edgeBit,p,eq]
  · intro path
    rintro ⟨p,different,zero⟩
    have matchEnds := linked_zero zero path
    rw [edgeBit,matchEnds] at different
    simp at different

def screen (edges : List Edge) : Bool :=
  let graph := incidence edges
  let r := edges.headD (0,0)
  !edges.isEmpty && edges.all (fun e => linkedCheck graph (key r,key e))

def checkOne (f : ParityCNF) : Bool := screen (supportEdges f)

theorem checkOne_exact (f : ParityCNF) : checkOne f = true ↔ OneBlock f := by
  unfold checkOne screen OneBlock
  let es := supportEdges f
  change ((!es.isEmpty) && es.all (fun e => linkedCheck (incidence es) (key (es.headD (0,0)),key e))) = true ↔
    ∃ root ∈ es,∀ e ∈ es,SameBlock es (greedyTree es) root e
  cases es with
  | nil => simp
  | cons root rest =>
    simp only [List.isEmpty_cons,Bool.not_false,Bool.true_and,List.headD_cons,List.all_eq_true]
    constructor
    · intro all
      exact ⟨root,List.mem_cons_self,fun e he => (incidence_exact (root :: rest) root e).mp
        ((linkedCheck_exact _ _).mp (all e he))⟩
    · rintro ⟨chosen,used,all⟩ d hd
      apply (linkedCheck_exact _ _).mpr
      apply (incidence_exact (root :: rest) root d).mpr
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (all root List.mem_cons_self)) (all d hd)

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := XORSAT.encoding
private abbrev S := encParityCNF
private abbrev Ns := encList N

private theorem key_machine : ComputableInPolyTime key E N := by
  let raw := binary_pair' (fst N N) (snd N N)
  exact binary_add' (binary_mul' (const 2) raw) (const 1)

private theorem row_links_poly : ComputableInPolyTime rowLinks encEqn Es := by
  let items := encAffineEquation_vars_polyTime N (id' (encIn := encEqn))
  let first := (headD (encA := N) (encL := Ns) (0 : Nat)).comp items
  exact mapWithInput (f := fun (r : Eqn) v => (r.vars.headD 0,v)) items
    ((first.comp (fst encEqn N)).prod (snd encEqn N))

theorem incidence_poly : ComputableInPolyTime incidence Es Es :=
  (CanonicalResidual.NAE.listFlatMap_poly row_links_poly).comp build_poly

private theorem edge_row_poly (b : Bool) : ComputableInPolyTime
    (fun e : Edge => (⟨[e.1,e.2],b⟩ : Eqn)) E encEqn := by
  let names := cons' (fst N N) (cons' (snd N N) (const []))
  exact encAffineEquation_mk_polyTime N names (const b)

theorem linked_check_poly : ComputableInPolyTime (fun p : List Edge × Edge => linkedCheck p.1 p.2)
    (encPair Es E) B := by
  let board := ((map (edge_row_poly false)).comp (fst Es E))
  let request := (edge_row_poly true).comp (snd Es E)
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp (cons' request board))

theorem screen_poly : ComputableInPolyTime screen Es B := by
  let existsEdge := bool_not.comp (decide_eq' (length_list E) (const 0))
  let ctx := fst Es E
  let root := (headD (encA := E) (encL := Es) ((0,0) : Edge)).comp ctx
  let d := snd Es E
  let keys := (key_machine.comp root).prod (key_machine.comp d)
  let links := incidence_poly.comp ctx
  let test := linked_check_poly.comp (links.prod keys)
  have all := allWithInput (test := fun (es : List Edge) e =>
    linkedCheck (incidence es) (key (es.headD (0,0)),key e)) (id' (encIn := Es)) test
  exact (bool_and' existsEdge all).of_enc_eq (fun es => by cases es <;> rfl)

theorem checkOne_poly : ComputableInPolyTime checkOne S B :=
  screen_poly.comp supportEdges_poly

theorem image_recognized (f : CNF Nat) : checkOne (image f) = true :=
  (checkOne_exact _).mpr (image_block f).2

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks.Wiring

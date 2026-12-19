import ResidualProbeSharedSeedPairCoverTriangleInteractionEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.TriangleInteraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encPair B E
private abbrev Ws := encList W
private abbrev Q := encPair Es N
private abbrev Ns := encList N
private abbrev Quoted := encPair Q Ws

theorem home_poly : ComputableInPolyTime home N N :=
  binary_mul' (const 4) id'

theorem block_poly : ComputableInPolyTime (fun p : Wire × Nat => block p.2 p.1) (encPair W N) Es := by
  let w := fst W N
  let base := binary_mul' (const 4) (snd W N)
  let a := binary_add' base (const 1)
  let b := binary_add' base (const 2)
  let c := binary_add' base (const 3)
  let u := home_poly.comp w.snd'.fst'
  let v := home_poly.comp w.snd'.snd'
  let lane := w.fst'.ite c a
  let edges := cons' (a.prod b) (cons' (b.prod c) (cons' (c.prod a)
    (cons' (u.prod a) (cons' (u.prod b) (cons' (v.prod lane) (const []))))))
  exact edges.of_enc_eq (fun p => by cases hot : p.1.1 <;> simp [block,triangle,slot,home,hot])

theorem graph_poly : ComputableInPolyTime (graphFrom 0) Ws Es := by
  let row := snd Ws (encPair W U)
  exact flatMapWithInput (f := fun (_ : List Wire) (p : Wire × Nat) => block p.2 p.1) (zipIdx W)
    (block_poly.comp (row.fst'.prod (unary_to_binary.comp row.snd')))

theorem core_poly : ComputableInPolyTime core Ws Es :=
  (map (snd B E)).comp (filter (fst B E))

theorem boundary_poly : ComputableInPolyTime boundary Ws Ns :=
  (map home_poly).comp (vertices_poly.comp (map (snd B E)))

theorem read_at_poly :
    ComputableInPolyTime (fun p : Edges × Nat => readAt p.1 p.2) (encPair Es U) W := by
  let rows := fst Es U
  let offset := unary_mul' (const 6) (snd Es U)
  let x := listGetDWithInput rows (unary_add' offset (const 3)) ((0,0) : Nat × Nat)
  let y := listGetDWithInput rows (unary_add' offset (const 5)) ((0,0) : Nat × Nat)
  let hot := beq (binary_mod' y.snd' (const 4)) (const 3)
  let u := binary_div' x.fst' (const 4)
  let v := binary_div' y.fst' (const 4)
  exact hot.prod (u.prod v)

theorem read_graph_poly : ComputableInPolyTime readGraph Es Ws := by
  let slots := unary_range' (unary_div' (length_list E) (const 6))
  exact mapWithInput (f := readAt) slots read_at_poly

theorem recognizes_poly : ComputableInPolyTime recognizes Es B :=
  beq (graph_poly.comp read_graph_poly) id'

private theorem base_poly : ComputableInPolyTime (fun ws : List Wire => 2*ws.length) Ws N :=
  binary_mul' (const 2) (unary_to_binary.comp (length_list W))

theorem quotient_poly :
    ComputableInPolyTime (fun p : List Wire × Nat => quotient p.1 p.2) (encPair Ws N) Q := by
  let base := base_poly.comp (fst Ws N)
  let k := snd Ws N
  let reduced := (core_poly.comp (fst Ws N)).prod (binary_sub' k base)
  exact ((binary_le' base k).ite reduced (const (([(0,1)] : Edges),0))).of_enc_eq
    (fun p => by simp [quotient])

theorem compile_poly : ComputableInPolyTime compile Q (encOption Q) := by
  let prepare := (id' (encIn := Q)).prod (read_graph_poly.comp (fst Es N))
  let saved := fst Q Ws
  let wires := snd Q Ws
  let certified := beq (graph_poly.comp wires) saved.fst'
  let compressed := quotient_poly.comp (wires.prod saved.snd')
  exact (certified.ite ((optionSome Q).comp compressed) (const none)).comp prepare

theorem bipartite_answer_poly : ComputableInPolyTime bipartiteAnswer Q (encOption B) := by
  let selected := pair_minimum_poly.comp (fst Es N)
  let machine := optionMapWithInput (f := fun (q : SearchQuery) n => decide (n ≤ q.2)) selected
    (binary_le' (unary_to_binary.comp (snd Q U)) (fst Q U).snd')
  exact machine

theorem solve_bipartite_poly : ComputableInPolyTime solveBipartite Q (encOption B) :=
  (optionElimWithInput (body := fun (_ : SearchQuery) p => bipartiteAnswer p)
    compile_poly (const none) (bipartite_answer_poly.comp (snd Q Q))).of_enc_eq
    (fun q => by cases found : compile q <;> simp [solveBipartite,found])

def hardWires (g : Edges) : List Wire := g.map fun e => (true,e)

theorem hard_wires_core (g : Edges) : core (hardWires g) = g := by
  induction g with
  | nil => rfl
  | cons e tail ih =>
    change core ((true,e)::hardWires tail) = e::tail
    simp [core_cons,ih]

def hardImage (q : SearchQuery) : SearchQuery :=
  (graphFrom 0 (hardWires q.1),q.2+2*q.1.length)

theorem hard_image_poly : ComputableInPolyTime hardImage Q Q := by
  let edges := fst Es N
  let tags := (map ((const (encIn := E) (encOut := B) true).prod id')).comp edges
  let bill := binary_mul' (const 2) (unary_to_binary.comp ((length_list E).comp edges))
  exact (graph_poly.comp tags).prod (binary_add' (snd Es N) bill)

theorem hard_image_recognized (q : SearchQuery) : recognizes (hardImage q).1 = true :=
  (recognizes_exact _).mpr ⟨hardWires q.1,rfl⟩

theorem hard_image_round_trip (q : SearchQuery) : compile (hardImage q) = some q := by
  have len : (hardWires q.1).length = q.1.length := by simp [hardWires]
  have enough : 2*q.1.length ≤ q.2+2*q.1.length := by omega
  simp only [hardImage,compile_graph,quotient,hard_wires_core,len,ite_eq_left enough,Nat.add_sub_cancel]

theorem hard_image_exact (q : SearchQuery) :
    Tie.FixedPoint.within (hardImage q) ↔ Tie.FixedPoint.within q :=
  (compile_exact (hard_image_round_trip q)).symm

def uniform (g : Edges) : Bool := recognizes g && (readGraph g).all Prod.fst

theorem uniform_poly : ComputableInPolyTime uniform Es B := by
  let allHot := allWithInput (test := fun (_ : Edges) (w : Wire) => w.1) read_graph_poly
    ((fst B E).comp (snd Es W))
  exact bool_and' recognizes_poly allHot

theorem hard_image_uniform (q : SearchQuery) : uniform (hardImage q).1 = true := by
  have tags : ∀ g : Edges, (hardWires g).all Prod.fst = true := by
    intro g
    induction g with
    | nil => rfl
    | cons e tail ih => simp [hardWires]
  have recognized := hard_image_recognized q
  change recognizes (graphFrom 0 (hardWires q.1)) = true at recognized
  simp [uniform,hardImage,recognized,read_graph_from,tags]

def UniformTriangleCover : Set SearchQuery :=
  { q | uniform q.1 = true ∧ Tie.FixedPoint.within q }

theorem vertex_cover_to_triangle : PolyTimeReducible encVertexCoverInstance Q VertexCover UniformTriangleCover := by
  let reduce := Tie.FixedPoint.reduce
  refine ⟨hardImage ∘ reduce,hard_image_poly.comp Tie.FixedPoint.reduce_poly,fun q => ?_⟩
  change q ∈ VertexCover ↔ uniform (hardImage (reduce q)).1 = true ∧
    Tie.FixedPoint.within (hardImage (reduce q))
  rw [hard_image_exact]
  exact (Tie.FixedPoint.reduce_correct q).symm.trans ⟨fun yes => ⟨hard_image_uniform _,yes⟩,And.right⟩

theorem triangle_cover_npHard : NPHard Q UniformTriangleCover :=
  VertexCover_npComplete.2.trans vertex_cover_to_triangle

theorem P_eq_NP_of_triangle_solver (ask : SearchQuery → Bool) (time : ComputableInPolyTime ask Q B)
    (correct : ∀ q, uniform q.1 = true → (ask q = true ↔ Tie.FixedPoint.within q))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ enc
  let reduce := Tie.FixedPoint.reduce
  refine ⟨ask ∘ hardImage ∘ reduce,time.comp (hard_image_poly.comp Tie.FixedPoint.reduce_poly),fun q => ?_⟩
  exact ((correct _ (hard_image_uniform (reduce q))).trans
    ((hard_image_exact (reduce q)).trans (Tie.FixedPoint.reduce_correct q))).symm

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.TriangleInteraction

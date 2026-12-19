import ResidualColourPaletteBoundaryHeadBudget

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.HeadBudget

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open SharedHead (Head gateRows gateEquation fans gate_exact)

set_option maxRecDepth 6500
set_option maxHeartbeats 1250000

def blockRows (q : Packet × Nat) : CNF Nat := gateRows q.2 q.1.1 ++ fans q.2 q.1.2

def blockEquation (q : Packet × Nat) : AffineEquation Nat := gateEquation q.2 q.1.1

def compilePackets (P : List Packet) : Native.State :=
  (P.zipIdx.flatMap blockRows,P.zipIdx.map blockEquation)

private theorem block_eval (q : Packet × Nat) (b : Nat → Bool) :
    (blockRows q).eval b = true ∧ (blockEquation q).Holds b ↔
      (b (Native.left q.2) = (q.1.1.1.eval (b ∘ Native.source) || q.1.1.2.eval (b ∘ Native.source)) ∧
       b (Native.right q.2) = (b (Native.left q.2) ^^
         q.1.1.1.eval (b ∘ Native.source) ^^ q.1.1.2.eval (b ∘ Native.source))) ∧
      ∀ t ∈ q.1.2,(b (Native.left q.2) || t.eval (b ∘ Native.source)) = true := by
  have tailEval : (fans q.2 q.1.2).eval b = true ↔
      ∀ t ∈ q.1.2,(b (Native.left q.2) || t.eval (b ∘ Native.source)) = true := by
    rw [fans,CNF.eval_map_eq_true_iff]
    apply forall_congr'
    intro t
    cases t
    simp [Native.carry,Clause.eval_cons,Literal.eval]
  rw [← gate_exact,← tailEval]
  simp only [blockRows,blockEquation,CNF.eval_append,Bool.and_eq_true]
  tauto

private theorem packets_holds (P : List Packet) (b : Nat → Bool) :
    Native.Holds (compilePackets P) b ↔
      ∀ q ∈ P.zipIdx,(blockRows q).eval b = true ∧ (blockEquation q).Holds b := by
  simp only [Native.Holds,compilePackets,CNF.eval_flatMap_eq_true_iff,AffineSystem.Holds,List.forall_mem_map]
  exact ⟨fun ⟨r,e⟩ q seen => ⟨r q seen,e q seen⟩,fun h => ⟨fun q seen => (h q seen).1,fun q seen => (h q seen).2⟩⟩

private def witness (P : List Packet) (a : Nat → Bool) (x : Nat) : Bool :=
  if x % 2 = 0 then a (x/2)
  else
    let p := (P.getD (x/4) (anchored 0,[])).1
    let s := p.1.eval a || p.2.eval a
    if x % 4 = 1 then s else s ^^ p.1.eval a ^^ p.2.eval a

private theorem witness_source (P : List Packet) (a : Nat → Bool) : witness P a ∘ Native.source = a := by
  funext x
  have h₁ : Native.source x % 2 = 0 := by unfold Native.source; omega
  have h₂ : Native.source x / 2 = x := by unfold Native.source; omega
  simp [witness,h₁,h₂]

private theorem witness_pair (P : List Packet) (a : Nat → Bool) {q : Packet × Nat} (seen : q ∈ P.zipIdx) :
    witness P a (Native.left q.2) = (q.1.1.1.eval a || q.1.1.2.eval a) ∧
    witness P a (Native.right q.2) = (witness P a (Native.left q.2) ^^ q.1.1.1.eval a ^^ q.1.1.2.eval a) := by
  have src : P[q.2]? = some q.1 := List.mem_zipIdx_iff_getElem?.mp seen
  have l₁ : Native.left q.2 % 2 ≠ 0 := by unfold Native.left; omega
  have l₂ : Native.left q.2 % 4 = 1 := by unfold Native.left; omega
  have l₃ : Native.left q.2 / 4 = q.2 := by unfold Native.left; omega
  have r₁ : Native.right q.2 % 2 ≠ 0 := by unfold Native.right; omega
  have r₂ : Native.right q.2 % 4 ≠ 1 := by unfold Native.right; omega
  have r₃ : Native.right q.2 / 4 = q.2 := by unfold Native.right; omega
  simp [witness,l₁,l₂,l₃,r₁,r₂,r₃,List.getD_eq_getElem?_getD,src]

theorem packets_project (P : List Packet) (a : Nat → Bool) :
    (packetCNF P).eval a = true ↔
      ∃ b,Native.Holds (compilePackets P) b ∧ b ∘ Native.source = a := by
  constructor
  · intro h
    let b := witness P a
    have source := witness_source P a
    refine ⟨b,(packets_holds P b).mpr ?_,source⟩
    intro q seen
    have picked : b (Native.left q.2) = (q.1.1.1.eval a || q.1.1.2.eval a) ∧
        b (Native.right q.2) = (b (Native.left q.2) ^^ q.1.1.1.eval a ^^ q.1.1.2.eval a) :=
      witness_pair P a seen
    have eq := (block_eval q b)
    rw [source] at eq
    refine eq.mpr ⟨picked,?_⟩
    rw [picked.1]
    exact (packet_eval P a).mp h _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp seen))
  · rintro ⟨b,h,source⟩
    apply (packet_eval P a).mpr
    intro p hp
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp hp
    have listed : (p,i) ∈ P.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hit
    have bin := (block_eval (p,i) b).mp ((packets_holds P b).mp h _ listed)
    rw [source] at bin
    have all := bin.2
    rw [bin.1.1] at all
    exact all

theorem packet_counts (P : List Packet) :
    (compilePackets P).1.length = (packetCNF P).length + 2 * P.length ∧
      (compilePackets P).2.length = P.length := by
  have sumRows : (P.zipIdx.flatMap blockRows).length =
      ((P.zipIdx.map fun q => q.1.2.length).sum) + 2 * P.zipIdx.length := by
    induction P.zipIdx with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.length_append,blockRows,gateRows,fans,List.length_cons,
        List.length_nil,List.length_map,List.map_cons,List.sum_cons,ih]
      omega
  have counts : (P.zipIdx.map fun q => q.1.2.length) = (P.map fun q => q.2.length) := by
    change P.zipIdx.map ((fun q : Packet => q.2.length) ∘ Prod.fst) = _
    rw [← List.map_map,List.zipIdx_map_fst]
  rw [counts,List.length_zipIdx] at sumRows
  exact ⟨by simpa only [compilePackets,packetCNF,rows,List.length_flatMap,List.length_map] using sumRows,
    by simp [compilePackets]⟩

private abbrev L := encPair encNat encBool
private abbrev R := encList L
private abbrev K := encPair L L
private abbrev X := encPair K R
private abbrev E := encPair encNat encNat
private abbrev G := encList E
private abbrev S := encList encNat
private abbrev D := encList X
private abbrev Data := encPair S G

private theorem edges_poly : ComputableInPolyTime edges encGraph G := by
  let different := bool_not.comp (beq (fst encNat encNat) (snd encNat encNat))
  exact (ComputableInPolyTime.filter different).comp VertexCover.computableInPolyTime_declaredEdges

@[fun_prop] private theorem vertex_poly : ComputableInPolyTime vertex encNat L := by
  unfold vertex
  fun_prop

@[fun_prop] private theorem anchored_poly : ComputableInPolyTime anchored encNat K :=
  (const marker).prod vertex_poly

private theorem edge_row_poly : ComputableInPolyTime edgeRow E R := by
  unfold edgeRow
  fun_prop

theorem input_poly : ComputableInPolyTime input encGraph encCNF :=
  (ComputableInPolyTime.map edge_row_poly).comp edges_poly

private theorem endpoint_poly :
    ComputableInPolyTime (fun p : List Nat × Edge => endpoint p.1 p.2) (encPair S E) encNat := by
  let u := (fst encNat encNat).comp (snd S E)
  let v := (snd encNat encNat).comp (snd S E)
  exact (ComputableInPolyTime.contains (fst S E) u).ite u v

private theorem tail_poly :
    ComputableInPolyTime (fun p : List Nat × Edge => tail p.1 p.2) (encPair S E) L := by
  let u := (fst encNat encNat).comp (snd S E)
  let v := (snd encNat encNat).comp (snd S E)
  exact (ComputableInPolyTime.contains (fst S E) u).ite (vertex_poly.comp v) (vertex_poly.comp u)

private theorem packet_poly :
    ComputableInPolyTime (fun p : (List Nat × List Edge) × Nat => packet p.1.1 p.1.2 p.2)
      (encPair Data encNat) X := by
  let In := encPair Data encNat
  let z := fst In E
  let S₁ := (fst S G).comp (fst Data encNat)
  let E₁ := (snd S G).comp (fst Data encNat)
  have read : ComputableInPolyTime (fun p : ((List Nat × List Edge) × Nat) × Edge => endpoint p.1.1.1 p.2)
      (encPair In E) encNat :=
    endpoint_poly.comp ((S₁.comp z).prod (snd In E))
  have test := beq read ((snd Data encNat).comp z)
  have keep := filterWithInput (test := fun (p : (List Nat × List Edge) × Nat) e => endpoint p.1.1 e == p.2)
    E₁ test
  have send := tail_poly.comp ((S₁.comp z).prod (snd In E))
  exact (anchored_poly.comp (snd Data encNat)).prod (mapWithInput keep send)

theorem allocate_poly : ComputableInPolyTime allocate encGraph D := by
  have cover := VertexCover.computableInPolyTime_approxCover
  have prepared := cover.prod edges_poly
  have run := mapWithInput (f := fun (p : List Nat × List Edge) v => packet p.1 p.2 v)
    (fst S G) packet_poly
  have nonempty : ComputableInPolyTime (fun p : Packet => !p.2.isEmpty) X encBool :=
    bool_not.comp ((listIsEmpty' L).comp (snd K R))
  exact (ComputableInPolyTime.filter nonempty).comp (run.comp prepared)

@[fun_prop] private theorem pick_left_poly : ComputableInPolyTime Native.left encUnary encNat := by
  have binary : ComputableInPolyTime Native.left encNat encNat := by unfold Native.left; fun_prop
  exact binary.comp unary_to_binary

@[fun_prop] private theorem pick_right_poly : ComputableInPolyTime Native.right encUnary encNat := by
  have binary : ComputableInPolyTime Native.right encNat encNat := by unfold Native.right; fun_prop
  exact binary.comp unary_to_binary

@[fun_prop] private theorem source_poly : ComputableInPolyTime Native.source encNat encNat := by
  unfold Native.source
  fun_prop

@[fun_prop] private theorem carry_poly : ComputableInPolyTime Native.carry L L := by unfold Native.carry; fun_prop

private theorem block_rows_poly : ComputableInPolyTime blockRows (encPair X encUnary) encCNF := by
  let In := encPair X encUnary
  let n := snd X encUnary
  have gate : ComputableInPolyTime (fun q : Packet × Nat => gateRows q.2 q.1.1) In encCNF := by
    unfold gateRows
    fun_prop
  have row : ComputableInPolyTime (fun p : (Packet × Nat) × Literal Nat =>
      [(Native.left p.1.2,true),Native.carry p.2]) (encPair In L) R :=
    cons' (((pick_left_poly.comp n).comp (fst In L)).prod (const true))
      (cons' (carry_poly.comp (snd In L)) (const []))
  have tails := mapWithInput (f := fun (q : Packet × Nat) t => [(Native.left q.2,true),Native.carry t])
    ((snd K R).comp (fst X encUnary)) row
  exact listAppend' gate tails

private theorem block_equation_poly :
    ComputableInPolyTime blockEquation (encPair X encUnary) (encAffineEquation encNat) := by
  unfold blockEquation gateEquation
  fun_prop

attribute [local irreducible] ComputableInPolyTime blockRows blockEquation in
theorem compile_packets_poly : ComputableInPolyTime compilePackets D Native.encState := by
  have indexed : ComputableInPolyTime (fun ps : List Packet => ps.zipIdx) D (encList (encPair X encUnary)) := zipIdx X
  have emit := (flatten R).comp ((ComputableInPolyTime.map block_rows_poly).comp indexed)
  have binary : ComputableInPolyTime (fun ps : List Packet => ps.zipIdx.flatMap blockRows) D (encList R) := by
    simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using emit
  exact binary.prod ((ComputableInPolyTime.map block_equation_poly).comp indexed)

def compileAnchored (g : Graph) : Native.State := compilePackets (allocate g)

theorem compile_anchored_poly : ComputableInPolyTime compileAnchored encGraph Native.encState :=
  compile_packets_poly.comp allocate_poly

theorem compile_anchored_exact (g : Graph) (a : Nat → Bool) :
    (input g).eval a = true ↔
      ∃ b,Native.Holds (compileAnchored g) b ∧ b ∘ Native.source = a :=
  (allocation_eval g a).trans (packets_project (allocate g) a)

theorem compile_anchored_budget (g : Graph) {k : Nat} (budget : HasBudget (input g) k) :
    (compileAnchored g).2.length ≤ 2*k ∧
      (compileAnchored g).1.length ≤ (input g).length + 4*k := by
  obtain ⟨binary,affine⟩ := packet_counts (allocate g)
  have max := approximation g budget
  have exactRows := allocation_length g
  change (compilePackets (allocate g)).2.length ≤ 2*k ∧
    (compilePackets (allocate g)).1.length ≤ (input g).length + 4*k
  omega

def emit (p : CNF Nat × List Packet) : Native.State :=
  if 2*p.2.length ≤ p.1.length then compilePackets p.2 else Native.compile p.1

def choose (g : Graph) : Native.State := emit (input g,allocate g)

private theorem emit_poly : ComputableInPolyTime emit (encPair encCNF D) Native.encState := by
  let ps := snd encCNF D
  let size := (length_list X).comp ps
  let old := (length_list R).comp (fst encCNF D)
  let twice := unary_add' size size
  have test := unary_le' twice old
  apply (test.ite (compile_packets_poly.comp ps) (Native.compile_poly.comp (fst encCNF D))).of_enc_eq
  intro p
  simp [emit,two_mul]

theorem choose_poly : ComputableInPolyTime choose encGraph Native.encState :=
  emit_poly.comp (input_poly.prod allocate_poly)

theorem choose_exact (g : Graph) (a : Nat → Bool) :
    (input g).eval a = true ↔ ∃ b,Native.Holds (choose g) b ∧ b ∘ Native.source = a := by
  unfold choose emit
  split
  · exact compile_anchored_exact g a
  · exact Native.compile_project (input g) (by
      intro r hr
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
      rfl) a

theorem choose_bounds (g : Graph) :
    (choose g).1.length ≤ (Native.compile (input g)).1.length ∧
      (choose g).2.length ≤ (Native.compile (input g)).2.length := by
  have ⟨r,e⟩ := packet_counts (allocate g)
  have old := Native.compile_counts (input g)
  have size := allocation_length g
  unfold choose emit
  split <;> rename_i taken
  · simp only at taken ⊢
    omega
  · exact ⟨le_rfl,le_rfl⟩

theorem guaranteed_saving (g : Graph) {k : Nat} (budget : HasBudget (input g) k)
    (room : 4*k ≤ (input g).length) (nonempty : 0 < (input g).length) :
    choose g = compileAnchored g ∧ (choose g).2.length < (Native.compile (input g)).2.length := by
  have small := approximation g budget
  have eligible : 2 * (allocate g).length ≤ (input g).length := by omega
  have mode : choose g = compileAnchored g := by simp [choose,emit,eligible,compileAnchored]
  have counts := (packet_counts (allocate g)).2
  have old := (Native.compile_counts (input g)).2
  refine ⟨mode,?_⟩
  rw [mode,compileAnchored,counts,old]
  omega

abbrev Instance := CNF Nat × Nat
abbrev encInstance := encPair encCNF encNat

def Language : Set Instance := {q | q.1.Satisfiable ∧ HasBudget q.1 q.2}

private def single : Graph := ⟨[0,1],[(0,1)]⟩

private def reduce (x : VertexCoverInstance) : Instance :=
  if x.k ≤ x.graph.vertices.dedup.length then (input x.graph,x.k) else (input single,0)

private theorem reduce_poly : ComputableInPolyTime reduce encVertexCoverInstance encInstance := by
  have num : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance encNat := by fun_prop
  have graph : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have nodes : ComputableInPolyTime Cslib.Complexity.Graph.vertices encGraph S := by fun_prop
  let uniq := (AutarkyProfile.dedup_poly encNat).comp (nodes.comp graph)
  let length := unary_to_binary.comp ((length_list encNat).comp uniq)
  apply (binary_le' num length).ite ((input_poly.comp graph).prod num) (const (input single,0)) |>.of_enc_eq
  intro x
  simp [reduce]

private theorem single_has_no_empty_cover : ¬ HasBudget (input single) 0 := by
  rintro found
  obtain ⟨S,_,cover,small⟩ := (budget_iff_vertex_cover single 0).mp found
  have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero small)
  have edge : single.toSimpleGraph.Adj 0 1 :=
    Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨by decide,.inl (by decide)⟩
  have h := cover 0 (by decide) 1 (by decide) edge
  simp [empty] at h

private theorem reduce_exact (x : VertexCoverInstance) : reduce x ∈ Language ↔ x ∈ VertexCover := by
  have size : x.graph.vertices.dedup.length = x.graph.vertices.toFinset.card := by
    rw [← List.toFinset_dedup,List.toFinset_card_of_nodup (List.nodup_dedup _)]
  rw [mem_VertexCover_iff_exists_card_le,reduce,size]
  by_cases bound : x.k ≤ x.graph.vertices.toFinset.card
  · have sat : (input x.graph).Satisfiable := ⟨fun _ => true,input_all_true x.graph⟩
    simp only [bound,ite_true,true_and,Language,Set.mem_ofPred_eq,and_iff_right sat,
      budget_iff_vertex_cover]
  · simp [bound,Language,single_has_no_empty_cover]

theorem budget_np_hard : NPHard encInstance Language :=
  VertexCover_npHard.trans ⟨reduce,reduce_poly,fun x => (reduce_exact x).symm⟩

private def pathGraph : Graph := ⟨[0,1,2,3,4],[(0,1),(0,2),(1,3),(2,4)]⟩

private def starGraph : Graph := ⟨[0,1,2,3,4],[(0,1),(0,2),(0,3),(0,4)]⟩

theorem matched_cost_controls :
    (input pathGraph).length = 4 ∧ (input starGraph).length = 4 ∧
    (allocate pathGraph).length = 3 ∧ (allocate starGraph).length = 1 ∧
    (choose pathGraph).1.length = 8 ∧ (choose pathGraph).2.length = 4 ∧
    (choose starGraph).1.length = 6 ∧ (choose starGraph).2.length = 1 := by decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.HeadBudget

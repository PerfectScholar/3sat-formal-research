import ResidualColourCrownSaturation

namespace CanonicalResidual.ColourApexFold.CrownAdmission

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encGraph
private abbrev S := encPair G encBool
private abbrev O := encOption encBool

set_option maxHeartbeats 750000

theorem sweep_state_bits {source : Graph} {s : SweepState} (inventory : Inventory source s.1) :
    (S s).length ≤ 24 * ((G source).length+1)^2 := by
  let n := (G source).length
  have originalNames : (V source.1).length ≤ n := by
    change (V source.1).length ≤ (encPair V Es source).length
    rw [length_encPair]
    omega
  have originalEdges : (Es source.2).length ≤ n := by
    change (Es source.2).length ≤ (encPair V Es source).length
    rw [length_encPair]
    omega
  have nameBits (v : Nat) (used : v ∈ s.1.1) : (N v).length ≤ n :=
    (length_le_encList_of_mem N (inventory.names used)).trans originalNames
  have edgeBits (e : Edge) (used : e ∈ s.1.2) : (E e).length ≤ 3*n+1 := by
    obtain ⟨a,b⟩ := inventory.scope e used
    have left := nameBits _ a
    have right := nameBits _ b
    rw [length_encPair]
    omega
  have vertexCount : s.1.1.length ≤ n :=
    ((inventory.unique.length_le_of_subset inventory.names).trans (length_le_length_encList N _)).trans originalNames
  have edgeCount : s.1.2.length ≤ n :=
    (inventory.edge_count.trans (length_le_length_encList E _)).trans originalEdges
  have names : (V s.1.1).length ≤ n * (2*n+1) :=
    (length_encList_le N _ nameBits).trans (Nat.mul_le_mul_right _ vertexCount)
  have edges : (Es s.1.2).length ≤ n * (2*(3*n+1)+1) :=
    (length_encList_le E _ edgeBits).trans (Nat.mul_le_mul_right _ edgeCount)
  have bits : (encBool s.2).length ≤ 1 := by cases s.2 <;> decide
  change (encPair (encPair V Es) encBool s).length ≤ 24*(n+1)^2
  simp only [length_encPair]
  nlinarith

private theorem normalized_poly : ComputableInPolyTime CutFactor.prepare G G :=
  induce_poly.comp ((id' (encIn := G)).prod ((AutarkyProfile.dedup_poly N).comp (fst V Es)))

theorem rounds_poly : ComputableInPolyTime rounds G encUnary :=
  unary_add' ((unary_log_const 4).comp ((length_list N).comp (fst V Es))) (const 2)

theorem tick_poly : ComputableInPolyTime tick S S := by
  let current := fst G encBool
  let done := snd G encBool
  let found := try_shrink_poly.comp current
  let none := current.prod (const (encOut := encBool) true)
  let some := (snd S G).prod (const (encOut := encBool) false)
  let update := optionElimWithInput (body := fun (_ : SweepState) q => (q,false)) found none some
  exact (done.ite id' update).of_enc_eq (fun s => by
    cases flag : s.2
    · cases out : tryShrink s.1 <;> simp [tick,flag,out]
    · simp [tick,flag])

theorem trace_end_poly : ComputableInPolyTime traceEnd G S :=
  (iterate_spec rounds_poly (normalized_poly.prod (const (encOut := encBool) false)) tick_poly
    (fun source _ state => Inventory source state.1)
    (fun graph => prepare_inventory graph)
    (fun _ _ _ _ safe => tick_inventory safe)
    (PolyBounded.of_forall_le 24 2 (fun _ => le_rfl))
    (fun _ _ _ _ safe => sweep_state_bits safe)).1

theorem saturate_poly : ComputableInPolyTime saturate G G := (fst G encBool).comp trace_end_poly

def resumeAtFixed (g : Graph) : Option Bool :=
  let final := saturate g
  if final.1.length < g.1.length then PortPhaseJoin.solveGraph final else none

def afterMany (g : Graph) : Option Bool :=
  (tryShrink g).bind fun next =>
    match PortPhaseJoin.solveGraph next with
    | some b => some b
    | none => resumeAtFixed next

def solveFixedGraph (g : Graph) : Option Bool :=
  match PortPhaseJoin.solveGraph g with
  | some b => some b
  | none => afterMany g

theorem resume_at_fixed_exact {g : Graph} {b : Bool} (hit : resumeAtFixed g = some b) :
    b = true ↔ Colourable g 3 := by
  dsimp only [resumeAtFixed] at hit
  split at hit
  · exact (PortPhaseJoin.solve_graph_exact hit).trans (saturate_exact g)
  · contradiction

theorem after_many_exact {g : Graph} {b : Bool} (hit : afterMany g = some b) :
    b = true ↔ Colourable g 3 := by
  unfold afterMany at hit
  cases first : tryShrink g with
  | none => simp [first] at hit
  | some next =>
    cases initial : PortPhaseJoin.solveGraph next with
    | none => exact (resume_at_fixed_exact (by simpa [first,initial] using hit)).trans (try_shrink_exact first)
    | some c =>
      have eq : c = b := by simpa [first,initial] using hit
      exact (PortPhaseJoin.solve_graph_exact (eq ▸ initial)).trans (try_shrink_exact first)

theorem solve_fixed_graph_exact {g : Graph} {b : Bool} (hit : solveFixedGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  unfold solveFixedGraph at hit
  cases base : PortPhaseJoin.solveGraph g with
  | none => exact after_many_exact (by simpa [base] using hit)
  | some c =>
    have eq : c = b := by simpa [base] using hit
    exact PortPhaseJoin.solve_graph_exact (eq ▸ base)

theorem solve_fixed_graph_preserves {g : Graph} {b : Bool} (hit : solveGraph g = some b) :
    solveFixedGraph g = some b := by
  cases first : PortPhaseJoin.solveGraph g with
  | some c => simpa [solveGraph,solveFixedGraph,first] using hit
  | none =>
    cases out : tryShrink g with
    | none => simp [solveGraph,first,afterShrink,out] at hit
    | some next =>
      have old : PortPhaseJoin.solveGraph next = some b := by simpa [solveGraph,first,afterShrink,out] using hit
      simp [solveFixedGraph,first,afterMany,out,old]

theorem resume_at_fixed_poly : ComputableInPolyTime resumeAtFixed G O := by
  let current := fst G G
  let out := snd G G
  let count := length_list N
  let less := unary_lt' (count.comp out.fst') (count.comp current.fst')
  exact ((less.ite (PortPhaseJoin.solve_graph_poly.comp out) (const (encOut := O) none)).comp
    ((id' (encIn := G)).prod saturate_poly)).of_enc_eq (fun _ => by simp [resumeAtFixed])

private theorem answer_or_resume_poly :
    ComputableInPolyTime (fun q : Graph => match PortPhaseJoin.solveGraph q with
      | some b => some b
      | none => resumeAtFixed q) G O :=
  (optionElimWithInput (body := fun (_ : Graph) b => some b) PortPhaseJoin.solve_graph_poly resume_at_fixed_poly
    ((optionSome encBool).comp (snd G encBool))).of_enc_eq
    (fun q => by cases PortPhaseJoin.solveGraph q <;> simp)

theorem after_many_poly : ComputableInPolyTime afterMany G O :=
  (optionElimWithInput (body := fun (_ : Graph) q => match PortPhaseJoin.solveGraph q with
    | some b => some b
    | none => resumeAtFixed q) try_shrink_poly (const (encOut := O) none)
    (answer_or_resume_poly.comp (snd G G))).of_enc_eq
    (fun g => by cases h : tryShrink g <;> simp [afterMany,h])

theorem solve_fixed_graph_poly : ComputableInPolyTime solveFixedGraph G O :=
  (optionElimWithInput (body := fun (_ : Graph) b => some b) PortPhaseJoin.solve_graph_poly after_many_poly
    ((optionSome encBool).comp (snd G encBool))).of_enc_eq
    (fun g => by cases h : PortPhaseJoin.solveGraph g <;> simp [solveFixedGraph,h])

def solveFixedCNF (f : CNF Nat) : Option Bool :=
  solveFixedGraph (WideRelativeCompletion.PairCompatibility.ObservedColour.compactAttack f)

theorem solve_fixed_cnf_exact {f : CNF Nat} {b : Bool} (hit : solveFixedCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_fixed_graph_exact hit).trans (WideRelativeCompletion.PairCompatibility.ObservedColour.compact_attack_exact f)

theorem solve_fixed_cnf_poly : ComputableInPolyTime solveFixedCNF encCNF O :=
  solve_fixed_graph_poly.comp WideRelativeCompletion.PairCompatibility.ObservedColour.compact_attack_poly

end CanonicalResidual.ColourApexFold.CrownAdmission

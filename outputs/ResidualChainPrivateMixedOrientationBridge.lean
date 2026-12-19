
import ResidualChainPrivateMixedOrientationSolverNative
import ResidualChainPrivateOccurrenceBridge

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChainMatching.Resources (collisionTable negativePair)
open ChainMatching.Resources.Lifting (checked functional_exact coversClause carriers tickets separated)

set_option maxHeartbeats 700000
attribute [local irreducible] ComputableInPolyTime

theorem formula_table {sizes : Lengths} {carrier ticket : Names} {pairs : CNF Nat}
    (distinct : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs) :
    collisionTable (formula sizes carrier ticket pairs) = pairs := by
  have noOther : ((rooted sizes carrier ++ stopped sizes carrier) ++
      (edges sizes carrier ticket).map sourceClause : CNF Nat).filter negativePair = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    rcases List.mem_append.mp hr with ends | steps
    · rcases List.mem_append.mp ends with first | last
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp first
        simp [negativePair]
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp last
        simp [negativePair]
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp steps
      simp [negativePair,sourceClause]
  have all : pairs.filter negativePair = pairs := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨i,hi,j,hj,a,ha,b,hb,apart,rfl⟩ := hp r hr
    have no : ticket i j ≠ ticket a b := fun eq =>
      apart.elim (fun h => h (distinct.distinctTicket i hi j hj a ha b hb eq).1)
        (fun h => h (distinct.distinctTicket i hi j hj a ha b hb eq).2)
    simpa [negativePair] using no
  rw [collisionTable,formula,List.filter_append,noOther,all,List.nil_append]

private theorem flag_origin {sizes : Lengths} {carrier ticket : Names} {pairs : CNF Nat}
    (hp : PairRows sizes ticket pairs) {x : Nat} (used : x ∈ carriers (formula sizes carrier ticket pairs)) :
    ∃ i < sizes.length, ∃ j ≤ Width sizes i, x = carrier i j := by
  simp only [carriers,form_roots hp,form_network hp] at used
  rcases List.mem_append.mp used with starts | rest
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp starts
    exact ⟨i,List.mem_range.mp hi,0,Nat.zero_le _,rfl⟩
  rcases List.mem_append.mp rest with stops | links
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp stops
    exact ⟨i,List.mem_range.mp hi,_,le_rfl,rfl⟩
  rcases List.mem_append.mp links with before | after
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp before
    obtain ⟨i,hi,j,hj,rfl⟩ := edge_origin he
    exact ⟨i,hi,j,hj.le,rfl⟩
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp after
    obtain ⟨i,hi,j,hj,rfl⟩ := edge_origin he
    exact ⟨i,hi,j+1,Nat.succ_le_of_lt hj,rfl⟩

private theorem ticket_origin {sizes : Lengths} {carrier ticket : Names} {pairs : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs)
    {x : Nat} (used : x ∈ tickets (formula sizes carrier ticket pairs)) :
    ∃ i < sizes.length, ∃ j < Width sizes i, x = ticket i j := by
  simp only [tickets,form_network hp,formula_table ok hp] at used
  rcases List.mem_append.mp used with steps | pairs
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp steps
    obtain ⟨i,hi,j,hj,rfl⟩ := edge_origin he
    exact ⟨i,hi,j,hj,rfl⟩
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pairs
    obtain ⟨r,hr,there⟩ := List.mem_flatten.mp hl
    obtain ⟨i,hi,j,hj,a,ha,b,hb,_,rfl⟩ := hp r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at there
    rcases there with rfl | rfl
    · exact ⟨i,hi,j,hj,rfl⟩
    · exact ⟨a,ha,b,hb,rfl⟩

theorem formula_checked {sizes : Lengths} {carrier ticket : Names} {pairs : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs) :
    checked (formula sizes carrier ticket pairs) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro r hr
      rcases List.mem_append.mp hr with prior | pair
      · rcases List.mem_append.mp prior with ends | steps
        · rcases List.mem_append.mp ends with roots | stops
          · obtain ⟨i,_,rfl⟩ := List.mem_map.mp roots
            rfl
          · obtain ⟨i,_,rfl⟩ := List.mem_map.mp stops
            rfl
        · obtain ⟨e,_,rfl⟩ := List.mem_map.mp steps
          rfl
      · have hit := List.mem_filter.mp (show r ∈ collisionTable (formula sizes carrier ticket pairs) by
          simpa only [formula_table ok hp] using pair)
        simp [coversClause,hit.2]
    · exact (functional_exact _).mpr (form_functional ok hp)
  · simp only [separated,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
    intro v marked collision
    obtain ⟨i,hi,j,hj,eqFlag⟩ := flag_origin hp marked
    obtain ⟨a,ha,b,hb,eqTicket⟩ := ticket_origin ok hp (List.contains_iff_mem.mp collision)
    exact ok.separate i hi j hj a ha b hb (eqFlag.symm.trans eqTicket)

theorem shape_reads {f : CNF Nat} (shape : Shape f) : readCNF f = some f := by
  obtain ⟨dims,carrier,ticket,pairs,rfl,ok,pairRows,_⟩ := shape
  simp [readCNF,formula_checked ok pairRows]

attribute [local irreducible] normalized reduce

theorem normalized_reduce_exact (f : CNF Nat) : (normalized (reduce f)).Satisfiable ↔ f ∈ ThreeSAT :=
  (normalized_exact (shape_reads (reduce_shape f))).trans (reduce_sat f)

def NormalizedImage (f : CNF Nat) : Prop := ∃ raw : CNF Nat, f = normalized (reduce raw)

def NormalizedSAT : Set (CNF Nat) := {f | NormalizedImage f ∧ f.Satisfiable}

theorem normalized_image_hard : NPHard encCNF NormalizedSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨normalized ∘ reduce,normalized_poly.comp reduce_poly,fun f => ?_⟩
  have image : NormalizedImage (normalized (reduce f)) := ⟨f,rfl⟩
  change f ∈ ThreeSAT ↔ NormalizedImage (normalized (reduce f)) ∧ (normalized (reduce f)).Satisfiable
  rw [and_iff_right image]
  exact (normalized_reduce_exact f).symm

theorem P_eq_NP_of_normalized_decider (solveBoard : CNF Nat → Bool)
    (time : ComputableInPolyTime solveBoard encCNF encBool)
    (exactOn : ∀ f, NormalizedImage f → (solveBoard f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨solveBoard ∘ normalized ∘ reduce,time.comp (normalized_poly.comp reduce_poly),fun f => ?_⟩
  exact ((exactOn _ ⟨f,rfl⟩).trans (normalized_reduce_exact f)).symm

#print axioms formula_table
#print axioms formula_checked
#print axioms shape_reads
#print axioms normalized_reduce_exact
#print axioms normalized_image_hard
#print axioms P_eq_NP_of_normalized_decider

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation

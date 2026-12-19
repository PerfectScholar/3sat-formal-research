import ResidualGuardedParityDelayedSyndromeCNFImageRank
import ResidualGuardedParityDelayedSyndromeCNFExplicitRoute

/-! Count the words passed to the local filter on the actual explicit CNF route. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open Cslib.Logic.PL

private theorem sourceNames_le_copyRows (f : CNF Nat) (repeats : RepeatsOutside f) :
    (sourceNames f).card ≤ (copyRows f).length := by
  apply sourceNames_le_copyRows_of_partners
  intro p hp
  obtain ⟨q,hq,l,hl,rfl⟩ := (occurrence_exact f p).mp hp
  obtain ⟨r,hr,other,t,ht,same⟩ := repeats q hq l hl
  exact ⟨(r.2,t.1),(occurrence_exact ..).mpr ⟨r,hr,t,ht,rfl⟩,other,same⟩

private theorem nae_clause_count (edges : NAE.Hypergraph) : (NAE.encode edges).length = 2 * edges.card := by
  simp [NAE.encode,List.length_flatMap,Nat.mul_comm]

theorem nae_settle_row_count {edges : NAE.Hypergraph} (uniform : NAE.ThreeUniform edges)
    (nonempty : 0 < edges.card) :
    let f := NAE.encode edges
    let p := settle (encode f)
    p.1.length = 6 * edges.card - (sourceNames f).card ∧ 3 * edges.card ≤ p.1.length := by
  let f := NAE.encode edges
  have shape := NAE.uniform_encode edges uniform
  have clauses : f.length = 2 * edges.card := nae_clause_count edges
  have live : 0 < f.length := by omega
  have repeats := nae_repeatsOutside edges
  have count : (occurrences f).card = 6 * edges.card := by
    rw [occurrences_count f shape,(ternary_encode_counts f (fun c hc => (shape c hc).1)).1,clauses]
    omega
  have remaining : (copyRows f).length = 6 * edges.card - (sourceNames f).card := by
    rw [copyRows_length,count]
  have enough := sourceNames_le_copyRows f repeats
  change (settle (encode f)).1.length = _ ∧ _ ≤ (settle (encode f)).1.length
  rw [encoded_settle_rows f shape repeats live,(encoded_checkRows_copy_rank f shape live).1]
  constructor
  · exact remaining
  · omega

theorem nae_explicit_signature_scan {edges : NAE.Hypergraph} (uniform : NAE.ThreeUniform edges)
    (expand : NAE.LargeUnions edges 4) (bad : ¬ ∃ a, NAE.Coloring edges a) :
    let f := NAE.encode edges
    let p := settle (encode f)
    let scans := words p.1.length
    scans.length = 2^(6 * edges.card - (sourceNames f).card) ∧
      2^(3 * edges.card) ≤ scans.length ∧
      localTable p.1 (baseFactor f) = scans.filter (feasible (baseFactor f) p.1) ∧
      decideThree f =
        (table p.1 (baseFactor f :: (f.zipIdx.map clauseFactor ++ [free p.1 p.2]))).contains
          (p.1.map AffineEquation.rhs) := by
  let f := NAE.encode edges
  let p := settle (encode f)
  have nonempty : 0 < edges.card := by
    by_contra! empty
    have nil : edges = ∅ := Finset.card_eq_zero.mp (by omega)
    exact bad ⟨fun _ => 0,by simp [nil,NAE.Coloring]⟩
  obtain ⟨count,lower⟩ := nae_settle_row_count uniform nonempty
  obtain ⟨_,_,route⟩ := nae_signature_route uniform expand bad
  have shape := NAE.uniform_encode edges uniform
  have live : 0 < f.length := by
    have clauses : f.length = 2 * edges.card := nae_clause_count edges
    omega
  have factors : p.2 = baseFactor f :: f.zipIdx.map clauseFactor :=
    congrArg Prod.snd (encoded_settle_rows f shape (nae_repeatsOutside edges) live)
  change (words p.1.length).length = _ ∧ _ ≤ (words p.1.length).length ∧ _
  rw [words_length]
  refine ⟨congrArg (fun n => 2^n) count,Nat.pow_le_pow_right (by decide) lower,rfl,?_⟩
  rw [route]
  unfold acceptsRows
  have completed : p.2 ++ [free p.1 p.2] =
      baseFactor f :: (f.zipIdx.map clauseFactor ++ [free p.1 p.2]) :=
    congrArg (fun fs => fs ++ [free p.1 p.2]) factors
  rw [completed]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.nae_explicit_signature_scan

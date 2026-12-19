import ResidualProbeSharedSeedPairCoverSignedInteractionPinsNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Pins

open TwoPortPrices (Prices atMask)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 900000

def choiceRow (v : Nat) : Term := ((v,v),(0,0,0,1))
def edgeRow (e : Nat × Nat) : Term := (e,(1,0,0,0))

def coverRows (g : Edges) : List Term := (vertices g).map choiceRow++g.map edgeRow

def unpaid (g : Edges) (a : Assignment) : Edges := g.filter fun e => !(a e.1 || a e.2)

private theorem count_prices {α : Type} (xs : List α) (f : α → Bool) :
    (xs.map fun x => if f x then 1 else 0).sum = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    cases b : f x <;> simp only [List.map_cons,List.sum_cons,List.filter_cons,b,Bool.false_eq_true,
      ite_true,ite_false,List.length_cons,ih] <;> omega

theorem cover_score_value (g : Edges) (a : Assignment) :
    score (coverRows g) a = ((vertices g).filter a).length+(unpaid g a).length := by
  unfold score coverRows unpaid
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def]
  congr 1
  · rw [← count_prices (vertices g) a]
    congr 1
    apply List.map_congr_left
    intro x _
    change atMask (0,0,0,1) (a x) (a x) = _
    cases a x <;> rfl
  · rw [← count_prices g (fun e => !(a e.1 || a e.2))]
    congr 1
    apply List.map_congr_left
    intro e _
    change atMask (1,0,0,0) (a e.1) (a e.2) = _
    cases a e.1 <;> cases a e.2 <;> rfl

theorem cover_rows_exact (g : Edges) (k : Nat) :
    within (coverRows g) k ↔ DoubleCover.Tie.FixedPoint.within (g,k) := by
  constructor
  · rintro ⟨a,price⟩
    rw [cover_score_value] at price
    let paid := ((vertices g).filter a).toFinset
    let repair := ((unpaid g a).map Prod.fst).toFinset
    have cap : (paid∪repair).card ≤ k := by
      have x : paid.card ≤ ((vertices g).filter a).length := List.toFinset_card_le _
      have y : repair.card ≤ (unpaid g a).length := by simpa using List.toFinset_card_le ((unpaid g a).map Prod.fst)
      have sum := Finset.card_union_le paid repair
      omega
    refine ⟨paid∪repair,?_,cap⟩
    intro e used
    have take {x : Nat} (live : x ∈ vertices g) (yes : a x = true) : x ∈ paid :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨live,yes⟩)
    cases l : a e.1
    · cases r : a e.2
      · have bad : e ∈ unpaid g a := by simp [unpaid,used,l,r]
        exact .inl (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem bad)))
      · exact .inr (Finset.mem_union_left _ (take (vertices_iff.mpr ⟨e,used,.inr rfl⟩) r))
    · exact .inl (Finset.mem_union_left _ (take (vertices_iff.mpr ⟨e,used,.inl rfl⟩) l))
  · rintro ⟨s,cover,cap⟩
    let a : Assignment := fun v => decide (v ∈ s)
    have empty : unpaid g a = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e found
      have seen : e ∈ g := (List.mem_filter.mp found).1
      have paid := cover e seen
      simp [unpaid,a,seen] at found
      exact paid.elim found.1 found.2
    let t := (vertices g).filter a
    have sub : t.toFinset ⊆ s := by
      intro x used
      exact of_decide_eq_true ((List.mem_filter.mp (List.mem_toFinset.mp used)).2)
    have unique : t.Nodup := (List.nodup_dedup _).filter _
    have size := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup unique] at size
    refine ⟨a,?_⟩
    simpa only [cover_score_value,empty,List.length_nil,Nat.add_zero] using size.trans cap

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev G := encPair Es N
private abbrev P := encPair N (encPair N (encPair N N))

theorem cover_rows_poly : ComputableInPolyTime coverRows Es encRows := by
  let n := id' (encIn := N)
  let unary := (n.prod n).prod (const (encOut := P) (0,0,0,1))
  let edge := (id' (encIn := E)).prod (const (encOut := P) (1,0,0,0))
  exact listAppend' ((map unary).comp vertices_poly) (map edge)

def solveCover (cap : Nat) (q : DoubleCover.Tie.FixedPoint.Query) : Option Bool :=
  solve cap (coverRows q.1,q.2)

theorem solve_cover_exact {cap : Nat} {q : DoubleCover.Tie.FixedPoint.Query} {b : Bool}
    (found : solveCover cap q = some b) : b = true ↔ DoubleCover.Tie.FixedPoint.within q := by
  simpa only [cover_rows_exact] using solve_exact found

theorem solve_cover_poly (cap : Nat) : ComputableInPolyTime (solveCover cap) G (encOption B) :=
  (solve_poly cap).comp ((cover_rows_poly.comp (fst Es N)).prod (snd Es N))

def atSource (cap : Nat) (v : VertexCoverInstance) : Option Bool :=
  if v.k ≤ v.graph.vertices.toFinset.card then
    solveCover cap (DoubleCover.Tie.FixedPoint.clean v.graph,v.k)
  else some false

theorem at_source_exact {cap : Nat} {v : VertexCoverInstance} {b : Bool} (answer : atSource cap v = some b) :
    b = true ↔ v ∈ VertexCover := by
  rw [DoubleCover.Tie.FixedPoint.source_exact]
  by_cases fit : v.k ≤ v.graph.vertices.toFinset.card
  · have yes : solveCover cap (DoubleCover.Tie.FixedPoint.clean v.graph,v.k) = some b := by
      simpa only [atSource,ite_eq_left fit] using answer
    exact (solve_cover_exact yes).trans (and_iff_right fit).symm
  · have no : false = b := by
      simpa only [atSource,ite_eq_right fit,Option.some.injEq] using answer
    subst b
    exact iff_of_false (by decide) (fun yes => fit yes.1)

theorem at_source_poly (cap : Nat) :
    ComputableInPolyTime (atSource cap) encVertexCoverInstance (encOption B) := by
  have graph : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have budget : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  have label : ComputableInPolyTime Graph.vertices encGraph Ns := by fun_prop
  let count := unary_to_binary.comp ((length_list N).comp ((AutarkyProfile.dedup_poly N).comp (label.comp graph)))
  let request := (DoubleCover.Tie.FixedPoint.clean_poly.comp graph).prod budget
  let run := (binary_le' budget count).ite ((solve_cover_poly cap).comp request) (const (some false))
  apply run.of_enc_eq
  intro q
  have same : q.graph.vertices.dedup.length = q.graph.vertices.toFinset.card := by
    rw [← List.toFinset_dedup,List.toFinset_card_of_nodup (List.nodup_dedup _)]
  simp only [atSource,Function.comp_apply,same,decide_eq_true_eq]

def fromSAT (cap : Nat) (f : CNF Nat) : Option Bool :=
  atSource cap (IndependentSet.toVertexCover (SAT.toIndependentSet f))

theorem from_sat_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : fromSAT cap f = some b) :
    b = true ↔ f.Satisfiable :=
  (at_source_exact answer).trans ((IndependentSet.toVertexCover_mem_iff _).trans (SAT.toIndependentSet_mem_iff _))

theorem from_sat_poly (cap : Nat) : ComputableInPolyTime (fromSAT cap) encCNF (encOption B) :=
  (at_source_poly cap).comp (IndependentSet.computableInPolyTime_toVertexCover.comp SAT.computableInPolyTime_toIndependentSet)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Pins

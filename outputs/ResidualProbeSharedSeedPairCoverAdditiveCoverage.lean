import ResidualProbeSharedSeedPairCoverAdditiveNative

/-! Count the stored component tables and exercise a shared boundary with and without a cross edge. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverAdditive

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (costRows_bound)

def entries (fs : Factors) : Nat := (fs.map fun f => f.2.1.length).sum

private theorem sum_bound (l : List Nat) (m : Nat) (h : ∀ x ∈ l, x ≤ m) :
    l.sum ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons x tail ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))).trans_eq (Nat.add_comm ..)

theorem entries_bound {cap : Nat} {q : WeightedQuery} {region : List Nat} {fs : Factors}
    (h : compile cap q region = some fs) : entries fs ≤ fs.length*2^cap := by
  unfold entries
  rw [← List.length_map (f := fun f : Factor => f.2.1.length)]
  apply sum_bound
  intro x hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  let chunks := parts q.1.1 region.dedup
  change (if chunks.all (fun p => decide (p.length ≤ cap)) then some (chunks.map (cache cap q)) else none)
    = some fs at h
  split at h <;> rename_i guard
  · rw [← Option.some.inj h] at hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    have fit := of_decide_eq_true (List.all_eq_true.mp guard p hp)
    exact (costRows_bound fit).trans (Nat.pow_le_pow_right (by decide) fit)
  · contradiction

theorem matching_parts (n : Nat) :
    parts (matchingEdges n) (matchingInside n) = (matchingInside n).map (fun v => [v]) := by
  have empty : Components.split [] = [] := rfl
  have noNames : vertices ([] : Edges) = [] := rfl
  rw [parts,matching_inner,partition,empty]
  simp [isolated,noNames]

theorem matching_compile (n : Nat) : ∃ fs, compile 1 (matchingQuery n) (matchingInside n) = some fs ∧
    fs.length = n ∧ entries fs ≤ 2*n := by
  let chunks := (matchingInside n).map (fun x => [x])
  let fs := chunks.map (cache 1 (matchingQuery n))
  have unique : (matchingInside n).Nodup :=
    List.nodup_range.map (show Function.Injective (fun x : Nat => n+x) by
      intro a b eq
      exact Nat.add_left_cancel eq)
  have fits : chunks.all (fun p => decide (p.length ≤ 1)) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    simp
  have built : compile 1 (matchingQuery n) (matchingInside n) = some fs := by
    change (if (parts (matchingEdges n) (matchingInside n).dedup).all
      (fun p => decide (p.length ≤ 1)) then some
        ((parts (matchingEdges n) (matchingInside n).dedup).map (cache 1 (matchingQuery n)))
      else none) = some fs
    rw [List.dedup_eq_self.mpr unique,matching_parts]
    exact congrArg (fun b : Bool => if b then some fs else none) fits
  have length : fs.length = n := by simp [fs,chunks,matchingInside]
  refine ⟨fs,built,length,?_⟩
  simpa [length,Nat.mul_comm] using entries_bound built

def whole (cap : Nat) (q : WeightedQuery) : Option Bool := decideAt cap q (vertices q.1.1) []

theorem whole_exact {cap : Nat} {q : WeightedQuery} {answer : Bool} (h : whole cap q = some answer) :
    answer = true ↔ weightedWithin q := by
  have fixed := decideAt_exact h
  change answer = true ↔ OnExterior q (vertices q.1.1) ∅ at fixed
  rw [fixed]
  constructor
  · rintro ⟨s,_,cover,limit⟩
    exact ⟨s,cover,limit⟩
  · rintro ⟨s,cover,limit⟩
    let t := s ∩ (vertices q.1.1).toFinset
    have hit : edgeCover q.1.1 t := by
      intro e he
      exact (cover e he).imp
        (fun a => Finset.mem_inter.mpr ⟨a,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
        (fun b => Finset.mem_inter.mpr ⟨b,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)
    have scoreLe : CoverPlateau.score q.1.2 t ≤ CoverPlateau.score q.1.2 s :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_left
    exact ⟨t,Finset.sdiff_eq_empty_iff_subset.mpr Finset.inter_subset_right,hit,scoreLe.trans limit⟩

section Runtime

attribute [local irreducible] decideAt

theorem whole_poly (cap : Nat) :
    ComputableInPolyTime (whole cap) TwinQuotient.encWeightedQuery (encOption encBool) := by
  let E := encList (encPair encNat encNat)
  let Ns := encList encNat
  let W := encPair (encPair E E) encNat
  let g := (fst (encPair E E) encNat).fst'
  have ready : ComputableInPolyTime (fun q : WeightedQuery => ((q,vertices q.1.1),([] : List Nat)))
      W (encPair (encPair W Ns) Ns) :=
    ((id' (encIn := W)).prod (vertices_poly.comp g)).prod (const (encOut := Ns) [])
  exact ((decideAt_poly cap).comp ready).of_enc_eq (fun _ => rfl)

end Runtime

namespace Coverage

def loose : WeightedQuery :=
  (([(0,1),(2,3),(1,4),(2,4)],[(0,1),(1,5),(2,7),(3,2),(4,1)]),4)

def connected : WeightedQuery :=
  ((loose.1.1 ++ [(1,2)],loose.1.2),loose.2)

def fourNames : List Nat := [0,1,2,3]

theorem shared_boundary_control :
    ((parts loose.1.1 fourNames).map List.length) = [2,2] ∧
    evaluate 2 loose fourNames [4] = some 3 ∧ evaluate 2 loose fourNames [] = some 12 ∧
    ((parts connected.1.1 fourNames).map List.length) = [4] ∧
    evaluate 2 connected fourNames [4] = none ∧ evaluate 4 connected fourNames [4] = some 7 := by
  decide +kernel

theorem shared_boundary_answers :
    decideAt 2 loose fourNames [4] = some true ∧
    decideAt 2 loose fourNames [] = some false ∧
    decideAt 4 connected fourNames [4] = some false := by
  decide +kernel

theorem shared_boundary_exact :
    OnExterior loose fourNames ({4} : Finset Nat) ∧
    ¬ OnExterior connected fourNames ({4} : Finset Nat) := by
  have yes := (decideAt_exact shared_boundary_answers.1).mp rfl
  have no (h : OnExterior connected fourNames (keptOutside fourNames [4]).toFinset) :=
    (decideAt_exact shared_boundary_answers.2.2).mpr h
  exact ⟨yes,fun h => Bool.false_ne_true (no h)⟩

theorem whole_weighted_control :
    whole 4 loose = none ∧ whole 5 loose = some true ∧ whole 5 connected = some false := by
  decide +kernel

end Coverage

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverAdditive

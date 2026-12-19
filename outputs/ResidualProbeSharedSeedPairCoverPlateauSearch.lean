import ResidualProbeSharedSeedPairCoverPlateauNative

/-! Discover certified small interiors without bounding the number of exterior vertices. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverPlateau

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin readWeight)

def regions : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, vs => [] :: vs.flatMap fun x => (regions k vs).map (x :: ·)

theorem regions_complete {vs xs : List Nat} {cap : Nat}
    (sub : xs ⊆ vs) (fit : xs.length ≤ cap) : xs ∈ regions cap vs := by
  induction cap generalizing xs with
  | zero =>
    have eq : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fit)
    simp [regions,eq]
  | succ k ih =>
    cases xs with
    | nil => exact List.mem_cons_self ..
    | cons x tail =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨x,sub (List.mem_cons_self ..),List.mem_map.mpr
          ⟨tail,ih (fun _ h => sub (List.mem_cons_of_mem _ h)) (by simpa using fit),rfl⟩⟩)

def pick (cap : Nat) (q : WeightedQuery) : Option (List Nat) :=
  (regions cap (vertices q.1.1)).find? fun xs => (offer cap q xs).isSome

def discover (cap : Nat) (q : WeightedQuery) : Option WeightedQuery :=
  (pick cap q).bind (offer cap q)

theorem discover_exact {cap : Nat} {q after : WeightedQuery} (h : discover cap q = some after) :
    weightedWithin q ↔ weightedWithin after := by
  cases chosen : pick cap q with
  | none => simp [discover,chosen] at h
  | some xs => exact offer_exact (by simpa [discover,chosen] using h : offer cap q xs = some after)

theorem discover_exists {cap : Nat} {q : WeightedQuery} {xs : List Nat} {after : WeightedQuery}
    (sub : xs ⊆ vertices q.1.1) (fit : xs.length ≤ cap) (worked : offer cap q xs = some after) :
    (discover cap q).isSome = true := by
  cases chosen : pick cap q with
  | none =>
    have missed := List.find?_eq_none.mp chosen xs (regions_complete sub fit)
    simp [worked] at missed
  | some selected =>
    have ok := List.find?_some (p := fun region => (offer cap q region).isSome) chosen
    simpa [discover,chosen] using ok

private abbrev N := encNat
private abbrev Es := encList (encPair N N)
private abbrev Ns := encList N
private abbrev Family := encList Ns
private abbrev W := encPair (encPair Es Es) N

theorem regions_poly (cap : Nat) : ComputableInPolyTime (regions cap) Ns Family := by
  induction cap with
  | zero => exact const ([[]] : List (List Nat))
  | succ k ih =>
    let ctx := encPair Ns N
    let base := fst ctx Ns
    let row := snd ctx Ns
    have prepend := mapWithInput (f := fun (p : List Nat × Nat) xs => p.2 :: xs)
      (ih.comp (fst Ns N)) (cons' base.snd' row)
    have body := flatMapWithInput (f := fun vs x => (regions k vs).map (x :: ·))
      (id' (encIn := Ns)) prepend
    exact cons' (const ([] : List Nat)) body

theorem pick_poly (cap : Nat) : ComputableInPolyTime (pick cap) W (encOption Ns) := by
  have current := (regions_poly cap).comp (vertices_poly.comp (fst (encPair Es Es) N).fst')
  exact findWithInput (test := fun (q : WeightedQuery) xs => (offer cap q xs).isSome)
    current (optionIsSome (offer_poly cap))

theorem discover_poly (cap : Nat) : ComputableInPolyTime (discover cap) W (encOption W) := by
  apply (optionElimWithInput (body := offer cap) (pick_poly cap) (const none) (offer_poly cap)).of_enc_eq
  intro q
  cases chosen : pick cap q <;> simp [discover,chosen]

namespace Coverage

def region : List Nat := [0,1,2,3]

def graph (first : Nat) : Edges :=
  [(0,1),(1,2),(2,3),(0,4),(1,4),(first,5),(3,5),(0,6),(1,6),(3,6),(4,5)]

def query (first : Nat) : WeightedQuery :=
  ((graph first,[(0,1),(1,1),(2,1),(3,1),(5,4)]),2)

theorem same_size_fixed_points :
    (vertices (graph 0)).length = 7 ∧ (vertices (graph 1)).length = 7 ∧
    (graph 0).length = 11 ∧ (graph 1).length = 11 ∧
    WeightedTwins.close (query 0) = query 0 ∧ WeightedTwins.close (query 1) = query 1 := by
  decide +kernel

theorem boundary_checks :
    (ports (graph 0) region).length = 3 ∧ (ports (graph 1) region).length = 3 ∧
    need (graph 0) region 4 = [0,1] ∧ need (graph 0) region 5 = [0,3] ∧
    need (graph 0) region 6 = [0,1,3] ∧ observe 4 (query 0) region = ((2,3),true) ∧
    observe 4 (query 1) region = ((2,3),false) := by
  decide +kernel

theorem genuine_offer : offer 4 (query 0) region = some (reduced (query 0) region 0 2 3) := by
  decide +kernel

theorem missed_boundary : offer 4 (query 1) region = none := by
  decide +kernel

private theorem reduced_no (last : Nat) (isPort : (0,5) ∈ (reduced (query last) region 0 2 3).1.1) :
    ¬ weightedWithin (reduced (query last) region 0 2 3) := by
  let q := reduced (query last) region 0 2 3
  rintro ⟨s,cover,lim⟩
  have edge := cover _ isPort
  have low {v : Nat} (pick : v ∈ s) : readWeight q.1.2 v ≤ (∑ x ∈ s,readWeight q.1.2 x) :=
    Finset.single_le_sum (f := readWeight q.1.2) (fun _ _ => Nat.zero_le _) pick
  change (∑ x ∈ s,readWeight q.1.2 x) ≤ 0 at lim
  rcases edge with left | right
  · have bound : 1 ≤ (∑ x ∈ s,readWeight q.1.2 x) := low left
    omega
  · have bound : 4 ≤ (∑ x ∈ s,readWeight q.1.2 x) := low right
    omega

theorem opposite_answers : ¬ weightedWithin (query 0) ∧ weightedWithin (query 1) := by
  refine ⟨fun h => reduced_no 0 (by decide +kernel) ((offer_exact genuine_offer).mp h),?_⟩
  refine ⟨{1,3,4,6},?_,by decide +kernel⟩
  unfold edgeCover
  decide +kernel

theorem unsound_if_only_extremes :
    weightedWithin (query 1) ∧ ¬ weightedWithin (reduced (query 1) region 0 2 3) :=
  ⟨opposite_answers.2,reduced_no 1 (by decide +kernel)⟩

def jointQuery : WeightedQuery :=
  (([(0,1),(1,2),(2,3),(0,4),(2,4),(1,5),(3,5),(1,6),(2,6)],
    (query 0).1.2),2)

theorem singleton_agreement_insufficient :
    let rs := costRows 4 jointQuery region
    let fallback := listScore jointQuery.1.2 region
    ((ports jointQuery.1.1 region).map fun z =>
      readCost rs fallback (need jointQuery.1.1 region z)) = [2,2,2] ∧
    observe 4 jointQuery region = ((2,4),false) := by
  decide +kernel

theorem discovery_reaches_a_reduction : (discover 4 (query 0)).isSome = true := by
  apply discover_exists (xs := region) (after := reduced (query 0) region 0 2 3)
  · intro x hx
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by simpa [region] using hx) with
      rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
  · exact genuine_offer

end Coverage

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverPlateau

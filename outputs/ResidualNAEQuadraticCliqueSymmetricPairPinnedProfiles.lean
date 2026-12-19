import ResidualNAEQuadraticCliqueSymmetricPairPinnedField

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.Pinned

set_option maxHeartbeats 1100000

abbrev Profile := List (Int × Int)

def supports (n j : Nat) : List Counts :=
  let p := j-n
  let q := n-j
  (List.range ((n-p-q)/2+1)).map (fun k => (p+k,q+k))

theorem supports_exact {n j : Nat} (hj : j ≤ 2*n) (c : Counts) :
    c ∈ supports n j ↔ c.1+c.2 ≤ n ∧ linear c = (j : Int)-(n : Int) := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hk' := List.mem_range.mp hk
    dsimp only [linear]
    constructor <;> omega
  · rintro ⟨fit,net⟩
    rcases c with ⟨p,q⟩
    simp only [linear] at net
    refine List.mem_map.mpr ⟨min p q,List.mem_range.mpr ?_,?_⟩
    · omega
    · change (j-n+min p q,n-j+min p q) = (p,q)
      exact Prod.ext (by omega) (by omega)

def localPrice (ws : List Int) (rate : Int) (c : Counts) : Int :=
  rate*active c + extremes id ws c

def pricesAt (ws : List Int) (rate : Int) (j : Nat) : List Int :=
  (supports ws.length j).map (localPrice ws rate)

def least (xs : List Int) : Int :=
  (xs.insertionSort (· ≤ ·)).headD 0

private theorem least_attained (xs : List Int) (nonempty : xs ≠ []) : least xs ∈ xs := by
  let sorted := xs.insertionSort (· ≤ ·)
  have same : sorted.Perm xs := List.perm_insertionSort ..
  cases h : sorted with
  | nil => exact (nonempty (List.nil_perm.mp (h ▸ same))).elim
  | cons y ys =>
    change sorted.headD 0 ∈ xs
    rw [h]
    exact same.mem_iff.mp (by simp [h])

private theorem least_lower {xs : List Int} {v : Int} (seen : v ∈ xs) : least xs ≤ v := by
  let sorted := xs.insertionSort (· ≤ ·)
  have member : v ∈ sorted := (List.perm_insertionSort ..).mem_iff.mpr seen
  have sorted_order : sorted.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ xs
  change sorted.headD 0 ≤ v
  cases h : sorted with
  | nil => rw [h] at member; cases member
  | cons y ys =>
    rw [h] at member sorted_order
    rcases List.mem_cons.mp member with rfl | h
    · exact le_rfl
    · exact (List.pairwise_cons.mp sorted_order).1 v h

private theorem prices_nonempty (ws : List Int) (rate : Int) (j : Nat) :
    pricesAt ws rate j ≠ [] := by
  have mem : (j-ws.length,ws.length-j) ∈ supports ws.length j := by
    refine List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),?_⟩
    simp
  have existsMember : localPrice ws rate (j-ws.length,ws.length-j) ∈ pricesAt ws rate j :=
    List.mem_map_of_mem mem
  exact fun empty => (List.not_mem_nil (empty ▸ existsMember)).elim

def chart (ws : List Int) (rate : Int) : Profile :=
  (List.range (2*ws.length+1)).map fun (j : Nat) =>
    ((j : Int)-(ws.length : Int),least (pricesAt ws rate j))

theorem chart_size (ws : List Int) (rate : Int) : (chart ws rate).length = 2*ws.length+1 := by
  simp [chart]

theorem chart_attained {ws : List Int} {rate : Int} {v : Int × Int} (h : v ∈ chart ws rate) :
    ∃ c ∈ choices ws.length, v = (linear c,localPrice ws rate c) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have bound : j ≤ 2*ws.length := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  have member := least_attained (pricesAt ws rate j) (prices_nonempty ws rate j)
  obtain ⟨c,seen,eq⟩ := List.mem_map.mp member
  obtain ⟨fit,net⟩ := (supports_exact bound c).mp seen
  exact ⟨c,(seen_choice ..).mpr fit,Prod.ext net.symm eq.symm⟩

theorem chart_dominates {ws : List Int} {rate : Int} {c : Counts} (h : c ∈ choices ws.length) :
    ∃ v ∈ chart ws rate, v.1 = linear c ∧ v.2 ≤ localPrice ws rate c := by
  have fit := (seen_choice ..).mp h
  let j := ws.length+c.1-c.2
  have bound : j ≤ 2*ws.length := by dsimp [j]; omega
  have net : linear c = (j : Int)-(ws.length : Int) := by dsimp [j,linear]; omega
  have seen := (supports_exact bound c).mpr ⟨fit,net⟩
  exact ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_iff.mpr bound),rfl⟩,
    net.symm,least_lower (List.mem_map_of_mem (f := localPrice ws rate) seen)⟩

def joined (m : Model) (x y : Int × Int) : Int :=
  x.2 + m.2.2.1*x.1^2 + y.2 + m.2.2.2.1*y.1^2 + 2*m.2.2.2.2*x.1*y.1

theorem joined_price (m : Model) (ws zs : List Int) (a b : Counts) :
    joined m (linear a,localPrice ws (leftRate m) a) (linear b,localPrice zs (rightRate m) b) =
      score m a b + extremes id ws a + extremes id zs b := by
  simp only [joined,localPrice,score,leftRate,rightRate]
  ring

def fields (es : List Coupling) (p : Key) (xs : List Key) : List Int :=
  (order es p xs).map (field es p)

theorem fields_size (es : List Coupling) (p : Key) (xs : List Key) :
    (fields es p xs).length = xs.length := by
  exact (List.length_map ..).trans (order_perm es p xs).length_eq

theorem extreme_fields (w : Key → Int) (xs : List Key) (a : Counts) :
    extremes id (xs.map w) a = extremes w xs a := by
  simp [extremes,sumOf,← List.map_take,← List.map_drop]

def pinnedReaches (es : List Coupling) (p : Key) (m : Model) (t : Int) : Bool :=
  let left := chart (fields es p m.1.1) (leftRate m)
  let right := chart (fields es p m.1.2) (rightRate m)
  left.any fun v => right.any fun u => decide (joined m v u ≤ t)

#print axioms supports_exact
#print axioms chart_size
#print axioms chart_attained
#print axioms chart_dominates
#print axioms joined_price

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.Pinned

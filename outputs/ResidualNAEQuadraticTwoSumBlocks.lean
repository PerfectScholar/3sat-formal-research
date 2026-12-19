import ResidualNAEQuadraticTwoSumProfile
import ResidualNAEQuadraticCliqueSymmetricPairJointAlgebra

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum

open TernaryProfile (Spin)

set_option maxHeartbeats 1500000

abbrev Rates := Int × Int × Int
abbrev Layout := List Key × Rates
abbrev Block := Key × Option Key

def keys (b : Block) : List Key := b.1 :: b.2.toList
def vertices (bs : List Block) : List Key := bs.flatMap keys

def lane (l : Layout) (p : Key) (s : Int) : Coord :=
  if l.1.contains p then (s,0) else (0,s)

def rate (l : Layout) (p q : Key) : Int :=
  if l.1.contains p then
    if l.1.contains q then l.2.1 else l.2.2.2
  else
    if l.1.contains q then l.2.2.2 else l.2.2.1

def across (l : Layout) (u v : Coord) : Int :=
  l.2.1*u.1*v.1+l.2.2.1*u.2*v.2+l.2.2.2*(u.1*v.2+u.2*v.1)

def core (l : Layout) (u : Coord) : Int := across l u u

def totals (l : Layout) (z : Key → Spin) (ps : List Key) : Coord :=
  ((ps.map (fun p => (lane l p (TernaryProfile.signed (z p))).1)).sum,
   (ps.map (fun p => (lane l p (TernaryProfile.signed (z p))).2)).sum)

def diagonalCost (es : List Coupling) (l : Layout) (z : Key → Spin) (ps : List Key) : Int :=
  (ps.map (fun p => (penalty es p-rate l p p)*(TernaryProfile.signed (z p))^2)).sum

def correction (es : List Coupling) (l : Layout) (z : Key → Spin) (p q : Key) : Int :=
  2*(bias es p q-rate l p q)*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)

def localOffer (es : List Coupling) (l : Layout) (z : Key → Spin) (b : Block) : Offer :=
  (totals l z (keys b),diagonalCost es l z (keys b)+pairSum (correction es l z) (keys b))

def assemble (es : List Coupling) (l : Layout) (z : Key → Spin) (bs : List Block) : Offer :=
  (bs.map (localOffer es l z)).foldr (fun a b => (add a.1 b.1,a.2+b.2)) ((0,0),0)

def Separated (es : List Coupling) (l : Layout) (bs : List Block) : Prop :=
  bs.Pairwise fun b c => ∀ p ∈ keys b, ∀ q ∈ keys c, bias es p q = rate l p q

def put (b : Block) (x y : Spin) (p : Key) : Spin :=
  if p = b.1 then x else y

def alphabet : List Spin := [0,1,2]

def menu (es : List Coupling) (l : Layout) (b : Block) : Menu :=
  alphabet.flatMap fun x => (if b.2.isSome then alphabet else [0]).map fun y =>
    localOffer es l (put b x y) b

theorem menu_size (es : List Coupling) (l : Layout) (b : Block) : (menu es l b).length ≤ 9 := by
  cases b with
  | mk p q => cases q <;> simp [menu,alphabet]

private theorem pair_cons (f : Key → Key → Int) (p : Key) (ps : List Key) :
    pairSum f (p::ps) = (ps.map (f p)).sum+pairSum f ps := by
  simp [pairSum,pairs_cons,List.map_map,Function.comp_def]

private theorem pair_append (f : Key → Key → Int) (xs ys : List Key) :
    pairSum f (xs++ys) = pairSum f xs + pairSum f ys +
      (xs.map fun x => (ys.map (f x)).sum).sum := by
  induction xs with
  | nil => simp [pairSum,pairs,tails]
  | cons p ps ih =>
    simp only [List.cons_append,pair_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    ring

private theorem core_add (l : Layout) (u v : Coord) :
    core l (add u v) = core l u + core l v + 2*across l u v := by
  simp only [core,across,add]
  ring

private theorem local_across (l : Layout) (p q : Key) (x y : Int) :
    across l (lane l p x) (lane l q y) = rate l p q*x*y := by
  simp only [lane,rate,across]
  cases l.1.contains p <;> cases l.1.contains q <;> simp <;> ring

private theorem across_add (l : Layout) (p q r : Coord) :
    across l p (add q r) = across l p q + across l p r := by
  simp only [across,add]
  ring

private theorem totals_cons (l : Layout) (z : Key → Spin) (p : Key) (ps : List Key) :
    totals l z (p::ps) = add (lane l p (TernaryProfile.signed (z p))) (totals l z ps) := rfl

private theorem totals_append (l : Layout) (z : Key → Spin) (xs ys : List Key) :
    totals l z (xs++ys) = add (totals l z xs) (totals l z ys) := by
  simp only [totals,add,List.map_append,List.sum_append]

private theorem cross_sum (l : Layout) (z : Key → Spin) (p : Key) (ps : List Key) :
    across l (lane l p (TernaryProfile.signed (z p))) (totals l z ps) =
      (ps.map fun q => rate l p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)).sum := by
  induction ps with
  | nil => simp [totals,across]
  | cons q qs ih => rw [totals_cons,across_add,local_across,ih]; rfl

private theorem core_expands (l : Layout) (z : Key → Spin) (ps : List Key) :
    core l (totals l z ps) =
      (ps.map (fun p => rate l p p*(TernaryProfile.signed (z p))^2)).sum +
        pairSum (fun p q => 2*rate l p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)) ps := by
  induction ps with
  | nil => simp [totals,core,across,pairSum,pairs,tails]
  | cons p ps ih =>
    rw [totals_cons,core_add,ih,cross_sum,pair_cons]
    simp only [core,local_across,List.map_cons,List.sum_cons]
    have scaled (ys : List Key) :
        2*(ys.map fun q => rate l p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)).sum =
        (ys.map fun q => 2*rate l p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)).sum := by
      induction ys with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons,List.sum_cons]
        rw [mul_add,ih]
        ring
    rw [scaled]
    ring

private theorem parts (es : List Coupling) (l : Layout) (z : Key → Spin) (ps : List Key) :
    core l (totals l z ps) + (diagonalCost es l z ps + pairSum (correction es l z) ps) =
      (ps.map (fun p => penalty es p*(TernaryProfile.signed (z p))^2)).sum +
        pairSum (fun p q => 2*bias es p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)) ps := by
  rw [core_expands]
  unfold diagonalCost pairSum correction
  have verticesEq : (ps.map (fun p => rate l p p*(TernaryProfile.signed (z p))^2)).sum +
      (ps.map (fun p => (penalty es p-rate l p p)*(TernaryProfile.signed (z p))^2)).sum =
      (ps.map (fun p => penalty es p*(TernaryProfile.signed (z p))^2)).sum := by
    rw [← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left (fun _ _ => by ring))
  have edgesEq : ((pairs ps).map fun p => 2*rate l p.1 p.2*TernaryProfile.signed (z p.1)*TernaryProfile.signed (z p.2)).sum +
      ((pairs ps).map fun p => 2*(bias es p.1 p.2-rate l p.1 p.2)*TernaryProfile.signed (z p.1)*TernaryProfile.signed (z p.2)).sum =
      ((pairs ps).map fun p => 2*bias es p.1 p.2*TernaryProfile.signed (z p.1)*TernaryProfile.signed (z p.2)).sum := by
    rw [← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left (fun _ _ => by ring))
  linarith only [verticesEq,edgesEq]

private theorem assemble_split {es : List Coupling} {l : Layout} {bs : List Block}
    (sep : Separated es l bs) (z : Key → Spin) :
    assemble es l z bs = (totals l z (vertices bs),
      diagonalCost es l z (vertices bs) + pairSum (correction es l z) (vertices bs)) := by
  induction bs with
  | nil => simp [assemble,vertices,totals,diagonalCost,pairSum,pairs,tails]
  | cons b bs ih =>
    obtain ⟨outer,inner⟩ := List.pairwise_cons.mp sep
    have zero : ((keys b).map fun p => ((vertices bs).map (correction es l z p)).sum).sum = 0 := by
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
      obtain ⟨c,hc,seen⟩ := List.mem_flatMap.mp hq
      simp [correction,outer c hc p hp q seen]
    change (add (localOffer es l z b).1 (assemble es l z bs).1,
      (localOffer es l z b).2 + (assemble es l z bs).2) =
        (totals l z (keys b++vertices bs),diagonalCost es l z (keys b++vertices bs) +
          pairSum (correction es l z) (keys b++vertices bs))
    rw [ih inner,totals_append,pair_append,zero]
    simp only [localOffer,diagonalCost,List.map_append,List.sum_append]
    exact Prod.ext rfl (by ring)

theorem assemble_energy {es : List Coupling} {l : Layout} {bs : List Block}
    (sep : Separated es l bs) (z : Key → Spin) :
    let a := assemble es l z bs
    core l a.1+a.2 =
      ((vertices bs).map (fun p => penalty es p*(TernaryProfile.signed (z p))^2)).sum +
        pairSum (fun p q => 2*bias es p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)) (vertices bs) := by
  dsimp only
  rw [assemble_split sep]
  exact parts es l z (vertices bs)

#print axioms menu_size
#print axioms assemble_energy

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum

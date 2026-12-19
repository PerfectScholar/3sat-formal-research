import ResidualNAEQuadraticCliqueSymmetricPairActivation

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation

open Cslib.Complexity
open Iteration (Feasible evalInteger evalInteger_exact)
open DensePairs.SoftLock.PairBand (endpoints linkRows link_cost)

set_option maxHeartbeats 2900000

def pairOf (v : Nat) : Key := (2*v,2*v+1)

def roster (ws : List VertexWeight) : List Key :=
  (List.range (3*ws.length+1)).map pairOf

def unaryItems (p : VertexWeight) : List (Nat × Int) :=
  [(valueVertex p.1,(p.2 : Int)^2+1),(plusVertex p.1,2),(minusVertex p.1,2)]

def unaryCoefficients (ws : List VertexWeight) : List (Nat × Int) :=
  (0,(ws.length : Int)-1) :: ws.flatMap unaryItems

def rankBond (pq : VertexWeight × VertexWeight) : Coupling :=
  ((valueVertex pq.1.1,valueVertex pq.2.1),2*(pq.1.2 : Int)*(pq.2.2 : Int))

def localBonds (p : VertexWeight) : List Coupling :=
  [((0,plusVertex p.1),-2),((0,minusVertex p.1),-2),
    ((valueVertex p.1,plusVertex p.1),-2),((valueVertex p.1,minusVertex p.1),2)]

def bondCoefficients (ws : List VertexWeight) : List Coupling :=
  (pairs ws).map rankBond ++ ws.flatMap localBonds

def lockRow (v : Nat × Int) : Coupling := uniformRow (-2*v.2) (pairOf v.1)

def bondRows (e : Coupling) : List Coupling := linkRows e.2 (pairOf e.1.1) (pairOf e.1.2)

def rows (ws : List VertexWeight) : List Coupling :=
  (unaryCoefficients ws).map lockRow ++ (bondCoefficients ws).flatMap bondRows

def equalCost (ws : List VertexWeight) : Int :=
  ((unaryCoefficients ws).map (fun r => -2*r.2)).sum

def image (xs : List Nat) : Energy × List Key :=
  let ws := items xs
  ((equalCost ws-1,rows ws),roster ws)

def induced (a : Nat → Bool) (v : Nat) : Int := difference a (pairOf v)

private theorem induced_ternary (a : Nat → Bool) : Ternary (induced a) := by
  intro v
  unfold induced difference
  cases h : a (pairOf v).1 <;> cases j : a (pairOf v).2 <;> norm_num [h,j]

private def encodeSpins (s : Nat → Int) (v : Nat) : Bool :=
  if v % 2 = 0 then s (v/2) == 1 else s (v/2) == -1

private theorem induced_encode (s : Nat → Int) (valid : Ternary s) :
    induced (encodeSpins s) = s := by
  funext v
  have even : 2*v % 2 = 0 := by omega
  have odd : (2*v+1) % 2 ≠ 0 := by omega
  have left : 2*v / 2 = v := by omega
  have right : (2*v+1)/2 = v := by omega
  rcases valid v with h | h | h <;>
    norm_num [induced,difference,pairOf,encodeSpins,even,odd,left,right,h]

private theorem int_pair_square (f : VertexWeight → Int) (ws : List VertexWeight) :
    2*(((pairs ws).map (fun p => f p.1*f p.2)).sum) + ((ws.map (fun p => (f p)^2)).sum) =
      ((ws.map f).sum)^2 := by
  have eq := pair_square (fun p => (f p : ℚ)) ws
  apply (Int.cast_inj (α := ℚ)).mp
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_list_sum,
    List.map_map,Function.comp_def] using eq

private def unaryValue (s : Nat → Int) (v : Nat × Int) : Int := v.2*(s v.1)^2

private def bondValue (s : Nat → Int) (b : Coupling) : Int := b.2*s b.1.1*s b.1.2

private theorem expanded_cost (ws : List VertexWeight) (s : Nat → Int) :
    ((unaryCoefficients ws).map (unaryValue s)).sum +
    ((bondCoefficients ws).map (bondValue s)).sum = cost ws s := by
  let f := fun p : VertexWeight => (p.2 : Int)*s (valueVertex p.1)
  have rank : (((pairs ws).map rankBond).map (bondValue s)).sum =
      2*((pairs ws).map (fun pq => f pq.1*f pq.2)).sum := by
    rw [List.map_map]
    induction (pairs ws) with
    | nil => simp
    | cons p tail ih =>
      simp only [List.map_cons,List.sum_cons,ih,Function.comp_apply,bondValue,rankBond,f]
      ring
  have locals :
      ((ws.flatMap unaryItems).map (unaryValue s)).sum + ((ws.flatMap localBonds).map (bondValue s)).sum =
        (ws.map (fun p => (f p)^2)).sum + localCosts ws s := by
    simp only [Recover.Articulation.sum_flat,← List.sum_map_add,localCosts]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    simp only [unaryItems,localBonds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      unaryValue,bondValue,localCost,f]
    ring
  simp only [unaryCoefficients,bondCoefficients,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
    unaryValue] at *
  unfold cost
  have main := int_pair_square f ws
  change _ + _ = (signedSum ws s)^2 at main
  linarith only [locals,rank,main]

private theorem lock_value (a : Nat → Bool) (r : Nat × Int) :
    evalInteger [lockRow r] a = -2*r.2+4*unaryValue (induced a) r := by
  rw [← integer_quadratic_bool]
  have order : (pairOf r.1).1 ≤ (pairOf r.1).2 := by simp [pairOf]
  cases h : a (pairOf r.1).1 <;> cases j : a (pairOf r.1).2 <;>
    simp [integerQuadratic,lockRow,uniformRow,edge,order,unaryValue,induced,difference,integerSpin,h,j] <;> ring

private theorem bond_value (a : Nat → Bool) (r : Coupling) :
    evalInteger (bondRows r) a = 4*bondValue (induced a) r := by
  have reads (p : Key) : spin (a p.1) - spin (a p.2) = 2*(difference a p : ℚ) := by
    cases h : a p.1 <;> cases j : a p.2 <;> norm_num [spin,difference,h,j]
  have eq : (evalInteger (bondRows r) a : ℚ) = (4*bondValue (induced a) r : Int) := by
    rw [evalInteger_exact,bondRows,link_cost,reads,reads]
    simp only [bondValue,induced,Int.cast_mul,Int.cast_ofNat]
    ring
  exact_mod_cast eq

private theorem eval_append (a : Nat → Bool) (xs ys : List Coupling) :
    evalInteger (xs++ys) a = evalInteger xs a + evalInteger ys a := by
  simp only [evalInteger,List.map_append,List.sum_append]

theorem image_cost (ws : List VertexWeight) (a : Nat → Bool) :
    evalInteger (rows ws) a = equalCost ws + 4*cost ws (induced a) := by
  have unary (us : List (Nat × Int)) :
      evalInteger (us.map lockRow) a = (us.map (fun r => -2*r.2)).sum +
        4*(us.map (unaryValue (induced a))).sum := by
    induction us with
    | nil => simp [evalInteger]
    | cons u tail ih =>
      have eq := eval_append a [lockRow u] (tail.map lockRow)
      change evalInteger ((u::tail).map lockRow) a = _ at eq
      rw [eq,lock_value,ih]
      simp only [List.map_cons,List.sum_cons]
      ring
  have bonds (bs : List Coupling) :
      evalInteger (bs.flatMap bondRows) a = 4*(bs.map (bondValue (induced a))).sum := by
    induction bs with
    | nil => simp [evalInteger]
    | cons b tail ih =>
      rw [List.flatMap_cons,eval_append,bond_value,ih,List.map_cons,List.sum_cons]
      ring
  rw [rows,eval_append,unary,bonds,equalCost,← expanded_cost]
  ring

private theorem affordable (t : Int) (rs : List Coupling) :
    Feasible (t,rs) ↔ ∃ a, evalInteger rs a ≤ t := by
  apply exists_congr
  intro a
  change energyCost a rs ≤ (t : ℚ) ↔ _
  rw [← evalInteger_exact]
  exact Int.cast_le

theorem image_feasible_iff (xs : List Nat) : Feasible (image xs).1 ↔ xs ∈ Partition := by
  rw [image,affordable,← negative_cost_iff_partition]
  constructor
  · rintro ⟨a,ha⟩
    rw [image_cost] at ha
    exact ⟨induced a,induced_ternary a,by omega⟩
  · rintro ⟨s,hs,h⟩
    refine ⟨encodeSpins s,?_⟩
    rw [image_cost,induced_encode s hs]
    omega

private theorem item_index {xs : List Nat} {p : VertexWeight} (h : p ∈ items xs) :
    p.1 < (items xs).length := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  have low := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hq)).1
  simpa [items,indexed] using low

private theorem value_named {xs : List Nat} {p : VertexWeight} (h : p ∈ items xs) :
    pairOf (valueVertex p.1) ∈ roster (items xs) := by
  have low := item_index h
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr (by unfold valueVertex; omega),rfl⟩

private theorem plus_named {xs : List Nat} {p : VertexWeight} (h : p ∈ items xs) :
    pairOf (plusVertex p.1) ∈ roster (items xs) := by
  have low := item_index h
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr (by unfold plusVertex; omega),rfl⟩

private theorem minus_named {xs : List Nat} {p : VertexWeight} (h : p ∈ items xs) :
    pairOf (minusVertex p.1) ∈ roster (items xs) := by
  have low := item_index h
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr (by unfold minusVertex; omega),rfl⟩

private theorem anchor_named (ws : List VertexWeight) : pairOf 0 ∈ roster ws :=
  List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩

private theorem all_endpoints (n : Nat) :
    endpoints ((List.range n).map pairOf) = List.range (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,endpoints,List.flatMap_append,← endpoints,ih]
    have eq : 2*(n+1) = (2*n+1)+1 := by omega
    rw [eq,List.range_succ,List.range_succ]
    simp [pairOf,List.append_assoc]

theorem image_disjoint (xs : List Nat) : (endpoints (image xs).2).Nodup := by
  change (endpoints ((List.range (3*(items xs).length+1)).map pairOf)).Nodup
  rw [all_endpoints]
  exact List.nodup_range

def PureDifferenceFrame (q : Energy × List Key) : Prop :=
  (endpoints q.2).Nodup ∧
    ∃ ds : List (Nat × Int), ∃ bs : List Coupling,
      q.1.2 = ds.map lockRow ++ bs.flatMap bondRows ∧
      (∀ d ∈ ds, pairOf d.1 ∈ q.2 ∧ 0 < d.2) ∧
      (∀ b ∈ bs, pairOf b.1.1 ∈ q.2 ∧ pairOf b.1.2 ∈ q.2 ∧ b.1.1 < b.1.2)

private theorem ordered_pairs {ws : List VertexWeight}
    (sorted : ws.Pairwise (fun p q => p.1 < q.1)) {pq : VertexWeight × VertexWeight}
    (hp : pq ∈ pairs ws) : pq.1.1 < pq.2.1 := by
  induction ws with
  | nil => simp [pairs,tails] at hp
  | cons p tail ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sorted
    rw [pairs_cons] at hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact head q hq
    · exact ih rest h

theorem image_pure_difference (xs : List Nat) : PureDifferenceFrame (image xs) := by
  let ws := items xs
  refine ⟨image_disjoint xs,unaryCoefficients ws,bondCoefficients ws,rfl,?_,?_⟩
  · intro d hd
    rcases List.mem_cons.mp hd with h | h
    · subst d
      refine ⟨anchor_named ws,?_⟩
      have len : ws.length = xs.length + 2 := by simp [ws,items,indexed,Nat.add_assoc]
      change 0 < (ws.length : Int) - 1
      omega
    · obtain ⟨p,hp,use⟩ := List.mem_flatMap.mp h
      simp only [unaryItems,List.mem_cons,List.not_mem_nil,or_false] at use
      rcases use with rfl | rfl | rfl
      · exact ⟨value_named hp,by dsimp only; nlinarith [sq_nonneg (p.2 : Int)]⟩
      · exact ⟨plus_named hp,by change 0 < (2 : Int); decide⟩
      · exact ⟨minus_named hp,by change 0 < (2 : Int); decide⟩
  · intro b hb
    rcases List.mem_append.mp hb with hr | hl
    · obtain ⟨pq,hpq,rfl⟩ := List.mem_map.mp hr
      have sorted : ws.Pairwise (fun p q => p.1 < q.1) := by
        rw [← List.pairwise_map (f := Prod.fst)]
        simp only [ws,items,indexed,List.map_map,Function.comp_def,List.zipIdx_map_snd]
        exact List.pairwise_lt_range'
      have order := ordered_pairs sorted hpq
      obtain ⟨left,right⟩ := pair_members hpq
      refine ⟨value_named left,value_named right,?_⟩
      change valueVertex pq.1.1 < valueVertex pq.2.1
      unfold valueVertex
      omega
    · obtain ⟨p,hp,use⟩ := List.mem_flatMap.mp hl
      simp only [localBonds,List.mem_cons,List.not_mem_nil,or_false] at use
      rcases use with rfl | rfl | rfl | rfl
      · exact ⟨anchor_named ws,plus_named hp,by change 0 < plusVertex p.1; unfold plusVertex; omega⟩
      · exact ⟨anchor_named ws,minus_named hp,by change 0 < minusVertex p.1; unfold minusVertex; omega⟩
      · exact ⟨value_named hp,plus_named hp,by change valueVertex p.1 < plusVertex p.1; unfold valueVertex plusVertex; omega⟩
      · exact ⟨value_named hp,minus_named hp,by change valueVertex p.1 < minusVertex p.1; unfold valueVertex minusVertex; omega⟩

theorem all_equal_energy (xs : List Nat) (a : Nat → Bool)
    (agree : ∀ p ∈ (image xs).2, a p.1 = a p.2) :
    evalInteger (image xs).1.2 a = equalCost (items xs) := by
  have zero_at (v : Nat) (hv : pairOf v ∈ roster (items xs)) : induced a v = 0 := by
    unfold induced difference
    rw [agree _ hv,sub_self]
  have anchor : induced a 0 = 0 :=
    zero_at 0 (anchor_named (items xs))
  have terms : signedSum (items xs) (induced a) = 0 := by
    unfold signedSum
    rw [show (items xs).map _ = (items xs).map (fun _ => (0 : Int)) from List.map_congr_left (fun p hp => by
      rw [zero_at _ (value_named hp),mul_zero])]
    simp
  have parts : localCosts (items xs) (induced a) = 0 := by
    unfold localCosts
    rw [show (items xs).map _ = (items xs).map (fun _ => (0 : Int)) from List.map_congr_left (fun p hp => by
      simp [anchor,zero_at _ (value_named hp),zero_at _ (plus_named hp),zero_at _ (minus_named hp),localCost])]
    simp
  change evalInteger (rows (items xs)) a = _
  rw [image_cost,cost,terms,parts,anchor]
  ring

def SoundContraction (q : Energy × List Key) : Prop :=
  ∀ a : Nat → Bool, ∃ b : Nat → Bool,
    (∀ p ∈ q.2, b p.1 = b p.2) ∧ evalInteger q.1.2 b ≤ evalInteger q.1.2 a

theorem image_sound_iff (xs : List Nat) : SoundContraction (image xs) ↔ xs ∉ Partition := by
  rw [← negative_cost_iff_partition,not_exists]
  constructor
  · intro sound s hs
    obtain ⟨b,agree,le⟩ := sound (encodeSpins s)
    rw [all_equal_energy xs b agree] at le
    change equalCost (items xs) ≤ evalInteger (rows (items xs)) (encodeSpins s) at le
    rw [image_cost,induced_encode s hs.1] at le
    omega
  · intro safe a
    refine ⟨fun _ => false,fun _ _ => rfl,?_⟩
    rw [all_equal_energy xs _ (fun _ _ => rfl)]
    change equalCost (items xs) ≤ evalInteger (rows (items xs)) a
    rw [image_cost]
    have nonneg : 0 ≤ cost (items xs) (induced a) :=
      le_of_not_gt (fun neg => safe _ ⟨induced_ternary a,neg⟩)
    omega

#print axioms image_cost
#print axioms image_feasible_iff
#print axioms image_disjoint
#print axioms image_pure_difference
#print axioms all_equal_energy
#print axioms image_sound_iff

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation

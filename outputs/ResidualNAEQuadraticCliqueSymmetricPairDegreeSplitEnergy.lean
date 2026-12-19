import ResidualNAEQuadraticCliqueSymmetricPairActivationNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open Cslib.Complexity
open Iteration (Feasible evalInteger evalInteger_exact)
open DensePairs.SoftLock.PairBand (link_cost)

set_option maxHeartbeats 1950000

abbrev Charges := List (Nat × Int)
abbrev Model := Charges × List Coupling

def unary (s : Nat → Int) (r : Nat × Int) : Int := r.2*(s r.1)^2
def bond (s : Nat → Int) (r : Coupling) : Int := r.2*s r.1.1*s r.1.2
def energy (m : Model) (s : Nat → Int) : Int := (m.1.map (unary s)).sum+(m.2.map (bond s)).sum
def constant (ds : Charges) : Int := (ds.map (fun r => -2*r.2)).sum
def compile (m : Model) : List Coupling := m.1.map lockRow ++ m.2.flatMap bondRows

theorem induced_valid (b : Nat → Bool) : Ternary (induced b) := by
  intro v
  unfold induced difference
  cases h : b (pairOf v).1 <;> cases j : b (pairOf v).2 <;> norm_num [h,j]

def encodeSpins (s : Nat → Int) (v : Nat) : Bool :=
  if v % 2 = 0 then s (v/2) == 1 else s (v/2) == -1

theorem induced_encode (s : Nat → Int) (valid : Ternary s) : induced (encodeSpins s) = s := by
  funext v
  have even : 2*v % 2 = 0 := by omega
  have odd : (2*v+1) % 2 ≠ 0 := by omega
  have left : 2*v / 2 = v := by omega
  have right : (2*v+1)/2 = v := by omega
  rcases valid v with h | h | h <;>
    norm_num [induced,difference,pairOf,encodeSpins,even,odd,left,right,h]

private theorem lock_cost (a : Nat → Bool) (r : Nat × Int) :
    evalInteger [lockRow r] a = -2*r.2+4*unary (induced a) r := by
  rw [← integer_quadratic_bool]
  have order : (pairOf r.1).1 ≤ (pairOf r.1).2 := by simp [pairOf]
  cases h : a (pairOf r.1).1 <;> cases j : a (pairOf r.1).2 <;>
    simp [integerQuadratic,lockRow,uniformRow,edge,order,unary,induced,difference,integerSpin,h,j] <;> ring

private theorem bond_cost (a : Nat → Bool) (r : Coupling) :
    evalInteger (bondRows r) a = 4*bond (induced a) r := by
  have reads (p : Key) : spin (a p.1) - spin (a p.2) = 2*(difference a p : ℚ) := by
    cases h : a p.1 <;> cases j : a p.2 <;> norm_num [spin,difference,h,j]
  have eq : (evalInteger (bondRows r) a : ℚ) = (4*bond (induced a) r : Int) := by
    rw [evalInteger_exact,bondRows,link_cost,reads,reads]
    simp only [bond,induced,Int.cast_mul,Int.cast_ofNat]
    ring
  exact_mod_cast eq

private theorem plus (a : Nat → Bool) (xs ys : List Coupling) :
    evalInteger (xs++ys) a = evalInteger xs a+evalInteger ys a := by
  simp only [evalInteger,List.map_append,List.sum_append]

theorem compile_cost (m : Model) (a : Nat → Bool) :
    evalInteger (compile m) a = constant m.1+4*energy m (induced a) := by
  have units (us : Charges) : evalInteger (us.map lockRow) a = constant us+4*(us.map (unary (induced a))).sum := by
    induction us with
    | nil => rfl
    | cons u tail ih =>
      have h := plus a [lockRow u] (tail.map lockRow)
      change evalInteger ((u::tail).map lockRow) a = _ at h
      rw [h,lock_cost,ih]
      simp only [constant,List.map_cons,List.sum_cons]
      ring
  have links (bs : List Coupling) : evalInteger (bs.flatMap bondRows) a = 4*(bs.map (bond (induced a))).sum := by
    induction bs with
    | nil => rfl
    | cons e bs ih =>
      rw [List.flatMap_cons,plus,bond_cost,ih,List.map_cons,List.sum_cons]
      ring
  rw [compile,plus,units,links,energy]
  ring

theorem negative_iff_feasible (m : Model) :
    Feasible (constant m.1-1,compile m) ↔ ∃ s, Ternary s ∧ energy m s < 0 := by
  have bound (a : Nat → Bool) : energyCost a (compile m) ≤ ((constant m.1-1 : Int) : ℚ) ↔
      evalInteger (compile m) a ≤ constant m.1-1 := by rw [← evalInteger_exact]; exact Int.cast_le
  constructor
  · rintro ⟨a,h⟩
    have paid := (bound a).mp h
    rw [compile_cost] at paid
    exact ⟨induced a,induced_valid a,by omega⟩
  · rintro ⟨s,hs,h⟩
    refine ⟨encodeSpins s,(bound _).mpr ?_⟩
    rw [compile_cost,induced_encode s hs]
    omega

def fromPartition (xs : List Nat) : Model := (unaryCoefficients (items xs),bondCoefficients (items xs))

theorem partition_iff_negative (xs : List Nat) :
    xs ∈ Partition ↔ ∃ s, Ternary s ∧ energy (fromPartition xs) s < 0 := by
  rw [← negative_iff_feasible]
  exact (image_feasible_iff xs).symm

def span (m : Model) : Nat := 2*m.2.length+2

def atCopy (m : Model) (v slot : Nat) : Nat := v*span m+slot

def vertices (m : Model) : List Nat :=
  ((m.1.map Prod.fst) ++ m.2.flatMap (fun r => [r.1.1,r.1.2])).eraseDups

def ridge (m : Model) (v : Nat) : List (Nat × Nat) :=
  (List.range (span m-1)).map fun i => (atCopy m v i,atCopy m v (i+1))

def wires (m : Model) : List (Nat × Nat) := (vertices m).flatMap (ridge m)

def movedBond (m : Model) (p : Coupling × Nat) : Coupling :=
  (edge (atCopy m p.1.1.1 (2*p.2)) (atCopy m p.1.1.2 (2*p.2+1)),p.1.2)

def lifted (m : Model) : Model :=
  (m.1.map (fun r => (atCopy m r.1 0,r.2)),m.2.zipIdx.map (movedBond m))

def magnitude (m : Model) : Nat := (m.1.map (fun r => r.2.natAbs)).sum+(m.2.map (fun r => r.2.natAbs)).sum

def strength (m : Model) : Int := (magnitude m : Int)+1

def glueCharges (k : Int) (ws : List (Nat × Nat)) : Charges :=
  ws.flatMap fun p => [(p.1,k),(p.2,k)]

def glueBonds (k : Int) (ws : List (Nat × Nat)) : List Coupling :=
  ws.map fun p => (p,-2*k)

def split (m : Model) : Model :=
  let ws := wires m
  let k := strength m
  ((lifted m).1 ++ glueCharges k ws,(lifted m).2 ++ glueBonds k ws)

def gapSum (ws : List (Nat × Nat)) (s : Nat → Int) : Int :=
  (ws.map (fun p => (s p.1-s p.2)^2)).sum

theorem split_cost (m : Model) (s : Nat → Int) :
    energy (split m) s = energy (lifted m) s+strength m*gapSum (wires m) s := by
  have glued (ws : List (Nat × Nat)) : energy (glueCharges (strength m) ws,glueBonds (strength m) ws) s =
      strength m*gapSum ws s := by
    induction ws with
    | nil => simp [energy,glueCharges,glueBonds,gapSum]
    | cons p ps ih =>
      simp only [energy,glueCharges,glueBonds,gapSum,List.flatMap_cons,List.map_cons,List.sum_cons,
        List.map_append,List.sum_append,List.map_nil,List.sum_nil,unary,bond,add_zero,mul_add] at *
      linarith only [ih,show strength m*(s p.1)^2+strength m*(s p.2)^2+(-2*strength m)*s p.1*s p.2 =
        strength m*(s p.1-s p.2)^2 by ring]
  have h := glued (wires m)
  simp only [split,energy,List.map_append,List.sum_append] at *
  omega

theorem weak_bound (s : Nat → Int) (hs : Ternary s) (m : Model) : -(magnitude m : Int) ≤ energy m s := by
  have a (ds : Charges) : -((ds.map (fun r => r.2.natAbs)).sum : Int) ≤ (ds.map (unary s)).sum := by
    induction ds with
    | nil => simp
    | cons u ds ih =>
      have h : -(u.2.natAbs : Int) ≤ unary s u := by
        have a : u.2 ≤ (u.2.natAbs : Int) := Int.le_natAbs
        have b : -u.2 ≤ (u.2.natAbs : Int) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -u.2))
        rw [Int.natCast_natAbs] at a b
        rcases hs u.1 with t | t | t <;> norm_num [unary,t] <;> omega
      simp only [List.map_cons,List.sum_cons]
      omega
  have b (bs : List Coupling) : -((bs.map (fun r => r.2.natAbs)).sum : Int) ≤ (bs.map (bond s)).sum := by
    induction bs with
    | nil => simp
    | cons r bs ih =>
      have h : -(r.2.natAbs : Int) ≤ bond s r := by
        have a : r.2 ≤ (r.2.natAbs : Int) := Int.le_natAbs
        have b : -r.2 ≤ (r.2.natAbs : Int) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -r.2))
        rw [Int.natCast_natAbs] at a b
        rcases hs r.1.1 with x | x | x <;> rcases hs r.1.2 with y | y | y <;> norm_num [bond,x,y] <;> omega
      simp only [List.map_cons,List.sum_cons]
      omega
  have left := a m.1
  have right := b m.2
  rw [energy,magnitude,Int.natCast_add,neg_add]
  simpa only [Nat.cast_list_sum,List.map_map,Function.comp_def] using add_le_add left right

theorem magnitude_lifted (m : Model) : magnitude (lifted m) = magnitude m := by
  simp only [magnitude,lifted,List.map_map,Function.comp_def,movedBond]
  have eq := congrArg (List.map (fun r : Coupling => r.2.natAbs)) (List.zipIdx_map_fst 0 m.2)
  rw [show (m.2.zipIdx.map (fun r => r.1.2.natAbs)) = m.2.map (fun r => r.2.natAbs) from by
    simpa only [List.map_map,Function.comp_def] using eq]

private theorem gaps_nonnegative (s : Nat → Int) (ws : List (Nat × Nat)) : 0 ≤ gapSum ws s :=
  List.sum_nonneg (fun x hx => by obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx; positivity)

private theorem positive_gap {s : Nat → Int} {ws : List (Nat × Nat)} {u v : Nat} (seen : (u,v) ∈ ws)
    (ne : s u ≠ s v) : 1 ≤ gapSum ws s := by
  induction ws with
  | nil => cases seen
  | cons p ps ih =>
    rcases List.mem_cons.mp seen with rfl | h
    · have tail := gaps_nonnegative s ps
      have pos : 0 < (s u-s v)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
      change 1 ≤ (s u-s v)^2+gapSum ps s
      omega
    · have pos : 0 ≤ (s p.1-s p.2)^2 := sq_nonneg _
      have tail := ih h
      change 1 ≤ (s p.1-s p.2)^2+gapSum ps s
      omega

theorem negative_coherent {m : Model} {s : Nat → Int} (valid : Ternary s) (neg : energy (split m) s < 0) :
    ∀ w ∈ wires m, s w.1 = s w.2 := by
  intro ⟨u,v⟩ used
  by_contra different
  have sum := positive_gap used different
  have low := weak_bound s valid (lifted m)
  rw [magnitude_lifted] at low
  have k : 0 ≤ strength m := by unfold strength; omega
  have large := mul_le_mul_of_nonneg_left sum k
  rw [split_cost] at neg
  rw [mul_one] at large
  change (magnitude m : Int)+1 ≤ strength m*gapSum (wires m) s at large
  omega

theorem copy_eq {m : Model} {s : Nat → Int} (consistent : ∀ w ∈ wires m, s w.1 = s w.2)
    {v i : Nat} (hv : v ∈ vertices m) (pos : i < span m) : s (atCopy m v i) = s (atCopy m v 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hop : (atCopy m v i,atCopy m v (i+1)) ∈ wires m := by
      exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩⟩
    exact (consistent _ hop).symm.trans (ih (by omega))

theorem node_of_unit {m : Model} {r : Nat × Int} (h : r ∈ m.1) : r.1 ∈ vertices m :=
  List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_map_of_mem h))

theorem nodes_of_bond {m : Model} {r : Coupling} (h : r ∈ m.2) :
    r.1.1 ∈ vertices m ∧ r.1.2 ∈ vertices m := by
  have both (v : Nat) (hv : v ∈ [r.1.1,r.1.2]) : v ∈ vertices m :=
    List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,h,hv⟩))
  exact ⟨both _ (by simp),both _ (by simp)⟩

private theorem bond_order (s : Nat → Int) (u v : Nat) (w : Int) : bond s (edge u v,w) = w*s u*s v := by
  unfold bond edge
  split <;> simp; ring

theorem lifted_restrict {m : Model} {s : Nat → Int} (consistent : ∀ w ∈ wires m, s w.1 = s w.2) :
    energy (lifted m) s = energy m (fun v => s (atCopy m v 0)) := by
  unfold energy
  congr 1
  · simp only [lifted,List.map_map]; rfl
  · have mapEq : ((lifted m).2.map (bond s)) = m.2.zipIdx.map (fun r => bond (fun v => s (atCopy m v 0)) r.1) := by
      rw [lifted,List.map_map]
      apply List.map_congr_left
      intro p hp
      have idx := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
      have inBonds := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
      obtain ⟨left,right⟩ := nodes_of_bond inBonds
      have i : p.2 < m.2.length := idx.1
      have a : 2*p.2 < span m := by unfold span; omega
      have b : 2*p.2+1 < span m := by unfold span; omega
      dsimp only [Function.comp_def,movedBond]
      rw [bond_order]
      change p.1.2*s (atCopy m p.1.1.1 (2*p.2))*s (atCopy m p.1.1.2 (2*p.2+1)) = _
      rw [copy_eq consistent left a,copy_eq consistent right b]
      rfl
    rw [mapEq]
    have h := congrArg (List.map (bond (fun v => s (atCopy m v 0)))) (List.zipIdx_map_fst 0 m.2)
    exact congrArg List.sum (by simpa only [List.map_map,Function.comp_def] using h)

theorem span_pos (m : Model) : 0 < span m := by unfold span; omega

theorem copy_div {m : Model} {v i : Nat} (hi : i < span m) : atCopy m v i / span m = v := by
  rw [atCopy,Nat.mul_comm v,Nat.mul_add_div (span_pos m),Nat.div_eq_of_lt hi,Nat.add_zero]

theorem copy_mod {m : Model} {v i : Nat} (hi : i < span m) : atCopy m v i % span m = i := by
  rw [atCopy,Nat.mul_comm v,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hi]

theorem split_negative (m : Model) :
    (∃ s, Ternary s ∧ energy (split m) s < 0) ↔ ∃ s, Ternary s ∧ energy m s < 0 := by
  constructor
  · rintro ⟨s,valid,low⟩
    let home := fun v => s (atCopy m v 0)
    refine ⟨home,fun v => valid _,?_⟩
    have read := lifted_restrict (negative_coherent valid low)
    have wiresPaid := mul_nonneg (show 0 ≤ strength m by unfold strength; omega) (gaps_nonnegative s (wires m))
    rw [split_cost,read] at low
    exact lt_of_le_of_lt (le_add_of_nonneg_right wiresPaid) low
  · rintro ⟨s,valid,low⟩
    let z (u : Nat) := s (u / span m)
    have eq (v i : Nat) (hi : i < span m) : z (atCopy m v i) = s v := by
      change s (atCopy m v i / span m) = s v
      rw [copy_div hi]
    have same (w : Nat × Nat) (h : w ∈ wires m) : z w.1 = z w.2 := by
      obtain ⟨v,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨i,within,rfl⟩ := List.mem_map.mp h
      have n := List.mem_range.mp within
      exact (eq v i (by omega)).trans (eq v (i+1) (by omega)).symm
    have zero : gapSum (wires m) z = 0 := by
      unfold gapSum
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      simp [same _ hp]
    have home : (fun v => z (atCopy m v 0)) = s := funext (fun v => eq v 0 (span_pos m))
    refine ⟨z,fun u => valid _,?_⟩
    simpa only [split_cost,zero,mul_zero,add_zero,lifted_restrict same,home] using low

#print axioms compile_cost
#print axioms partition_iff_negative
#print axioms split_cost
#print axioms negative_coherent
#print axioms lifted_restrict
#print axioms split_negative

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

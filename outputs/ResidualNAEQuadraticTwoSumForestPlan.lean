import ResidualNAEQuadraticTwoSumForestMenus

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open TernaryProfile (Spin)
open DensePairs.SoftLock.PairBand (endpoints)

set_option maxHeartbeats 1550000

inductive Plan where
  | atom : Key → Plan
  | attach : Plan → Plan → Plan

def Plan.root : Plan → Key
  | .atom p => p
  | .attach a _ => a.root

def Plan.keys : Plan → List Key
  | .atom p => [p]
  | .attach a b => a.keys++b.keys

theorem Plan.first (a : Plan) : ∃ tail, a.keys = a.root::tail := by
  induction a with
  | atom p => exact ⟨[],rfl⟩
  | attach a b ha _ =>
    obtain ⟨as,part⟩ := ha
    exact ⟨as++b.keys,by simp only [Plan.keys,Plan.root,part,List.cons_append]⟩

theorem Plan.root_mem (a : Plan) : a.root ∈ a.keys := by
  obtain ⟨as,eq⟩ := a.first
  rw [eq]
  exact List.mem_cons_self

def price (es : List Coupling) (l : Layout) (p : Key) : Int := penalty es p-rate l p p

def value (es : List Coupling) (l : Layout) (z : Key → Spin) : Plan → Int
  | .atom p => price es l p*(TernaryProfile.signed (z p))^2
  | .attach a b => value es l z a+value es l z b+
      link (Chain.edgeCorrection es l a.root b.root) (z a.root) (z b.root)

def compile (es : List Coupling) (l : Layout) (ks : List Coord) : Plan → RootMenus
  | .atom p => initial l p (price es l p)
  | .attach a b => fuse ks (Chain.edgeCorrection es l a.root b.root) (compile es l ks a) (compile es l ks b)

private theorem value_congr {es : List Coupling} {l : Layout} {x y : Key → Spin} {a : Plan}
    (h : ∀ p ∈ a.keys, x p = y p) : value es l x a = value es l y a := by
  induction a with
  | atom p => simp only [value,h p (List.mem_cons_self)]
  | attach a b ha hb =>
    have left p (hp : p ∈ a.keys) := h p (List.mem_append_left _ hp)
    have right p (hp : p ∈ b.keys) := h p (List.mem_append_right _ hp)
    rw [value,value,ha left,hb right,left _ a.root_mem,right _ b.root_mem]

private theorem total_append (l : Layout) (z : Key → Spin) (a b : List Key) :
    totals l z (a++b) = add (totals l z a) (totals l z b) := by
  simp only [totals,add,List.map_append,List.sum_append]

private theorem total_congr (l : Layout) {a : List Key} {x y : Key → Spin}
    (h : ∀ p ∈ a, x p = y p) : totals l x a = totals l y a := by
  unfold totals
  exact Prod.ext (congrArg List.sum (List.map_congr_left (fun p hp => by rw [h p hp])))
    (congrArg List.sum (List.map_congr_left (fun p hp => by rw [h p hp])))

private theorem total_atom (l : Layout) (p : Key) (z : Key → Spin) :
    totals l z [p] = lane l p (TernaryProfile.signed (z p)) := by simp [totals]

theorem total_box (l : Layout) (z : Key → Spin) (ps : List Key) : InBox ps.length (totals l z ps) := by
  induction ps with
  | nil => simp [totals,InBox]
  | cons p ps ih =>
    change InBox ([p]++ps).length (totals l z ([p]++ps))
    rw [total_append,total_atom,List.length_append]
    exact box_add (initial_box l p (z p)) ih

theorem compile_attained {es : List Coupling} {l : Layout} {ks : List Coord} {a : Plan}
    (nd : a.keys.Nodup) {o : Offer} {s : Spin} (seen : o ∈ read (compile es l ks a) s) :
    ∃ z, z a.root = s ∧ totals l z a.keys = o.1 ∧ value es l z a = o.2 := by
  induction a generalizing o s with
  | atom p =>
    rw [compile,initial,read_pack,List.mem_singleton] at seen
    subst o
    refine ⟨fun _ => s,rfl,total_atom l p _,rfl⟩
  | attach a b ha hb =>
    obtain ⟨nda,ndb,apart⟩ := List.nodup_append'.mp nd
    obtain ⟨t,x,y,hx,hy,rfl⟩ := fuse_attained seen
    obtain ⟨u,ur,ut,uv⟩ := ha nda hx
    obtain ⟨v,vr,vt,vv⟩ := hb ndb hy
    let z (q : Key) := if q ∈ a.keys then u q else v q
    have left (q : Key) (hq : q ∈ a.keys) : z q = u q := by simp [z,hq]
    have right (q : Key) (hq : q ∈ b.keys) : z q = v q := by
      have clear : q ∉ a.keys := fun hp => List.disjoint_left.mp apart hp hq
      exact ite_eq_right clear
    refine ⟨z,(left _ a.root_mem).trans ur,?_,?_⟩
    · rw [Plan.keys,total_append,total_congr l left,total_congr l right,ut,vt]
    · rw [value,value_congr left,value_congr right,uv,vv,left _ a.root_mem,right _ b.root_mem,ur,vr]

theorem compile_dominates {es : List Coupling} {l : Layout} {n : Nat} {a : Plan}
    (nd : a.keys.Nodup) (room : a.keys.length ≤ n) (z : Key → Spin) :
    ∃ v, (totals l z a.keys,v) ∈ read (compile es l (grid n) a) (z a.root) ∧ v ≤ value es l z a := by
  induction a with
  | atom p =>
    refine ⟨value es l z (.atom p),?_,le_rfl⟩
    simp only [compile,initial,read_pack,List.mem_singleton,Plan.keys,Plan.root,total_atom,value]
  | attach a b ha hb =>
    obtain ⟨nda,ndb,_⟩ := List.nodup_append'.mp nd
    have cap : a.keys.length+b.keys.length ≤ n := by simpa only [Plan.keys,List.length_append] using room
    obtain ⟨v,hv,hvLow⟩ := ha nda (by omega)
    obtain ⟨w,hw,hwLow⟩ := hb ndb (by omega)
    have bounds (p : Plan) (clean : p.keys.Nodup) (s : Spin) (o : Offer)
        (seen : o ∈ read (compile es l (grid n) p) s) : InBox p.keys.length o.1 := by
      obtain ⟨q,_,eq,_⟩ := compile_attained clean seen
      rw [← eq]
      exact total_box l q p.keys
    have first := bounds a nda (z a.root)
    obtain ⟨m,hm,lower⟩ := fuse_dominates cap first (bounds b ndb) hv hw
    refine ⟨m,?_,?_⟩
    · simpa only [compile,Plan.keys,Plan.root,total_append] using hm
    · simp only [value]
      omega

def Cross (es : List Coupling) (l : Layout) (a b : Plan) : Prop :=
  ∀ p ∈ a.keys, ∀ q ∈ b.keys, p ≠ a.root ∨ q ≠ b.root → bias es p q = rate l p q

def Fits (es : List Coupling) (l : Layout) : Plan → Prop
  | .atom _ => True
  | .attach a b => Cross es l a b ∧ Fits es l a ∧ Fits es l b

def crossCheck (es : List Coupling) (l : Layout) (a b : Plan) : Bool :=
  a.keys.all fun p => b.keys.all fun q => ((p == a.root) && (q == b.root)) || (bias es p q == rate l p q)

theorem cross_iff (es : List Coupling) (l : Layout) (a b : Plan) :
    crossCheck es l a b = true ↔ Cross es l a b := by
  simp only [crossCheck,Cross,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · intro h p hp q hq miss
    exact (h p hp q hq).elim (fun h => (miss.elim (fun ne => ne h.1) (fun ne => ne h.2)).elim) id
  · intro h p hp q hq
    by_cases aRoot : p = a.root
    · by_cases bRoot : q = b.root
      · exact .inl ⟨aRoot,bRoot⟩
      · exact .inr (h p hp q hq (.inr bRoot))
    · exact .inr (h p hp q hq (.inl aRoot))

def check (es : List Coupling) (l : Layout) : Plan → Bool
  | .atom _ => true
  | .attach a b => crossCheck es l a b && (check es l a && check es l b)

theorem check_iff (es : List Coupling) (l : Layout) (a : Plan) : check es l a = true ↔ Fits es l a := by
  induction a with
  | atom => simp [check,Fits]
  | attach a b ha hb => simp only [check,Fits,Bool.and_eq_true,cross_iff,ha,hb]

private theorem cross_sum {es : List Coupling} {l : Layout} {a b : Plan}
    (cert : Cross es l a b) (nd : (a.keys++b.keys).Nodup) (z : Key → Spin) :
    (a.keys.map fun p => (b.keys.map (correction es l z p)).sum).sum =
      link (Chain.edgeCorrection es l a.root b.root) (z a.root) (z b.root) := by
  obtain ⟨xs,ex⟩ := a.first
  obtain ⟨ys,ey⟩ := b.first
  obtain ⟨xa,yb,_⟩ := List.nodup_append'.mp nd
  rw [ex] at xa
  rw [ey] at yb
  have first (p : Key) (hp : p ∈ xs) : (b.keys.map (correction es l z p)).sum = 0 := by
    apply List.sum_eq_zero
    intro w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
    have ne : p ≠ a.root := fun eq => (List.nodup_cons.mp xa).1 (eq ▸ hp)
    simp [correction,cert p (by rw [ex]; exact List.mem_cons_of_mem _ hp) q hq (.inl ne)]
  have all : (xs.map fun p => (b.keys.map (correction es l z p)).sum).sum = 0 := by
    apply List.sum_eq_zero
    intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact first p hp
  have tail : (ys.map (correction es l z a.root)).sum = 0 := by
    apply List.sum_eq_zero
    intro w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
    have ne : q ≠ b.root := fun eq => (List.nodup_cons.mp yb).1 (eq ▸ hq)
    simp [correction,cert a.root a.root_mem q (by rw [ey]; exact List.mem_cons_of_mem _ hq) (.inr ne)]
  rw [ex,List.map_cons,List.sum_cons,all,add_zero,ey,List.map_cons,List.sum_cons,tail,add_zero]
  rfl

theorem value_parts {es : List Coupling} {l : Layout} {a : Plan}
    (cert : Fits es l a) (nd : a.keys.Nodup) (z : Key → Spin) :
    value es l z a = diagonalCost es l z a.keys + pairSum (correction es l z) a.keys := by
  induction a with
  | atom p => simp [value,price,Plan.keys,diagonalCost,pairSum,pairs,tails]
  | attach a b ha hb =>
    obtain ⟨cross,za,zb⟩ := cert
    obtain ⟨ndA,ndB,_⟩ := List.nodup_append'.mp nd
    rw [value,ha za ndA,hb zb ndB,Plan.keys,Cycle.pair_append,cross_sum cross nd]
    simp only [diagonalCost,List.map_append,List.sum_append]
    ring

def Plan.crossQueries : Plan → Nat
  | .atom _ => 0
  | .attach a b => a.crossQueries+b.crossQueries+a.keys.length*b.keys.length

theorem cross_queries (a : Plan) : 2*a.crossQueries+a.keys.length = a.keys.length^2 := by
  induction a with
  | atom => rfl
  | attach a b ha hb =>
    simp only [Plan.crossQueries,Plan.keys,List.length_append]
    rw [show 2*(a.crossQueries+b.crossQueries+a.keys.length*b.keys.length)+
        (a.keys.length+b.keys.length) = (2*a.crossQueries+a.keys.length)+
        (2*b.crossQueries+b.keys.length)+2*(a.keys.length*b.keys.length) by ring,ha,hb]
    ring

#print axioms compile_attained
#print axioms compile_dominates
#print axioms value_parts
#print axioms check_iff
#print axioms cross_queries

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

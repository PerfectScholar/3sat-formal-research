import ResidualAffineDenialOrbitTwoKernelKeys
import ResidualAffineObservationRankPrivateGroupMass

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.TwoKernels

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials SAT)
open AffineClauseVolume (Bits Covered extend worlds mem_worlds nonempty_worlds)
open AffineRelativeBasis (select holds_append)
open Cofactor (Assignment)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass (homogeneous_select_length)

set_option maxRecDepth 16500
set_option maxHeartbeats 4900000

abbrev Banks := Table × Table
abbrev Input := Equations × Banks

def split (q : Query) : Query × Query :=
  let ds := liveDenials q
  let ref := q.1 ++ ds.headD []
  let legal (d : Equations) := Parallels.parallel ref (q.1 ++ d)
  ((q.1,ds.filter legal),(q.1,ds.filter fun d => !legal d))

def compileBanks (q : Query) : Option Banks :=
  let halves := split q
  (Cells.compile halves.1).bind fun a => (Cells.compile halves.2).map fun b => (a,b)

def frequency (ls : List Word) (w : Word) : Nat := (ls.filter (· == w)).length

def joined (ls rs : List Word) : Nat :=
  (ls.dedup.map fun w => frequency ls w * frequency rs w).sum

def marked (input : Input) : List Word × List Word :=
  let ((f : Equations),(a,b)) := input
  let common := free f a.1 b.1
  (a.2.map (leftMark f a.1 b.1 common),b.2.map (rightMark f a.1 b.1 common))

def weight (precision : Nat) (base rows : Equations) : Nat :=
  SmallCoverage.scale precision (select (zeroRows base) (zeroRows rows)).length

def compare (input : Input) : Bool :=
  let (f,(a,b)) := input
  let width := a.1.length + b.1.length
  let tags := marked input
  let first := a.2.length * weight width f a.1
  let second := b.2.length * weight width f b.1
  let shared := joined tags.1 tags.2 * weight width f (a.1 ++ b.1)
  decide (first + second < 2^width + shared)

def run (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then (compileBanks q).map (fun banks => compare (q.1,banks))
  else some false

theorem split_models {q : Query} {a : Assignment} (fit : q.1.Holds a) :
    (∃ d ∈ q.2,d.Holds a) ↔
      (∃ d ∈ (split q).1.2,d.Holds a) ∨ (∃ d ∈ (split q).2.2,d.Holds a) := by
  constructor
  · rintro ⟨d,hd,model⟩
    have still := live_mem.mpr ⟨hd,⟨a,(holds_append ..).mpr ⟨fit,model⟩⟩⟩
    by_cases same : Parallels.parallel (q.1 ++ (liveDenials q).headD []) (q.1 ++ d) = true
    · exact .inl ⟨d,List.mem_filter.mpr ⟨still,same⟩,model⟩
    · exact .inr ⟨d,List.mem_filter.mpr ⟨still,(Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr same)⟩,model⟩
  · rintro (⟨d,hd,model⟩ | ⟨d,hd,model⟩) <;>
      exact ⟨d,(live_mem.mp (List.mem_filter.mp hd).1).1,model⟩

private theorem both_compiled {q : Query} {a b : Table} (done : compileBanks q = some (a,b)) :
    Cells.compile (split q).1 = some a ∧ Cells.compile (split q).2 = some b := by
  obtain ⟨ta,first,later⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨tb,second,eq⟩ := Option.map_eq_some_iff.mp later
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨first,second⟩

/-- A histogram of compatibility labels counts matching cells without
materializing a pair of denials or running a pairwise affine consistency test. -/
theorem joined_exact (xs ys : List Word) (lm rm : Word → Word)
    (ndX : xs.Nodup) (ndY : ys.Nodup) :
    joined (xs.map lm) (ys.map rm) =
      ((xs.toFinset.product ys.toFinset).filter fun p => lm p.1 = rm p.2).card := by
  classical
  let ks := ((xs.map lm).dedup).toFinset
  let pairs := (xs.toFinset.product ys.toFinset).filter fun p => lm p.1 = rm p.2
  have inKeys : ∀ p ∈ pairs, lm p.1 ∈ ks := by
    intro p hp
    have fromLeft := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_toFinset.mp fromLeft)))
  have fibre (k : Word) :
      (pairs.filter fun p => lm p.1 = k) =
        (xs.toFinset.filter fun x => lm x = k).product (ys.toFinset.filter fun y => rm y = k) := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨inPairs,key⟩ := Finset.mem_filter.mp hp
      obtain ⟨chosen,same⟩ := Finset.mem_filter.mp inPairs
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp chosen
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx,key⟩,
        Finset.mem_filter.mpr ⟨hy,same.symm.trans key⟩⟩
    · intro hp
      obtain ⟨a,b⟩ := Finset.mem_product.mp hp
      obtain ⟨hx,lk⟩ := Finset.mem_filter.mp a
      obtain ⟨hy,rk⟩ := Finset.mem_filter.mp b
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx,hy⟩,lk.trans rk.symm⟩,lk⟩
  have size (ls : List Word) (mark : Word → Word) (unique : ls.Nodup) (k : Word) :
      (ls.toFinset.filter fun x => mark x = k).card = frequency (ls.map mark) k := by
    have same : ls.toFinset.filter (fun x => mark x = k) = (ls.filter fun x => mark x == k).toFinset := by
      ext x
      simp
    rw [same,List.toFinset_card_of_nodup (unique.filter _)]
    simp only [frequency,List.filter_map,List.length_map,Function.comp_def]
  calc
    joined (xs.map lm) (ys.map rm) =
        ∑ k ∈ ks, frequency (xs.map lm) k * frequency (ys.map rm) k :=
      (List.sum_toFinset _ (List.nodup_dedup _)).symm
    _ = ∑ k ∈ ks, (pairs.filter fun p => lm p.1 = k).card := by
      apply Finset.sum_congr rfl
      intro k _
      rw [fibre]
      exact (congrArg₂ Nat.mul (size xs lm ndX k).symm (size ys rm ndY k).symm).trans
        (Finset.card_product _ _).symm
    _ = pairs.card := (Finset.card_eq_sum_card_fiberwise inKeys).symm

private def counted {I Key : Type} [DecidableEq Key] (samples : Finset I)
    (keys : Finset Key) (read : I → Key) : Finset I := samples.filter fun i => read i ∈ keys

private theorem count_fibres {I Key : Type} [DecidableEq Key] (samples : Finset I)
    (keys : Finset Key) (read : I → Key) {scale unit : Nat}
    (uniform : ∀ k ∈ keys, scale * (samples.filter fun i => read i = k).card = unit) :
    scale * (counted samples keys read).card = keys.card * unit := by
  have buckets := Finset.card_eq_sum_card_fiberwise (s := counted samples keys read)
    (t := keys) (f := read) (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [buckets,Finset.mul_sum]
  have equal (k : Key) (hk : k ∈ keys) :
      ((counted samples keys read).filter fun i => read i = k) = samples.filter (fun i => read i = k) := by
    ext i
    simp only [counted,Finset.mem_filter]
    constructor
    · rintro ⟨⟨use,_⟩,atK⟩
      exact ⟨use,atK⟩
    · rintro ⟨use,atK⟩
      exact ⟨⟨use,atK.symm ▸ hk⟩,atK⟩
  calc
    ∑ k ∈ keys,scale * ((counted samples keys read).filter fun i => read i = k).card =
        ∑ _ ∈ keys,unit := Finset.sum_congr rfl fun k hk => by rw [equal k hk,uniform k hk]
    _ = keys.card * unit := by simp

private theorem pinned_scope {s : Finset Nat} {key : Equations} (cover : Covered s key) (w : Word) :
    Covered s (pinned key w) := by
  intro e he
  obtain ⟨⟨r,b⟩,listed,rfl⟩ := List.mem_map.mp he
  have member (xs : Equations) (ys : Word) (hit : (r,b) ∈ xs.zip ys) : r ∈ xs := by
    induction xs generalizing ys with
    | nil => contradiction
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rw [List.zip_cons_cons] at hit
        rcases List.mem_cons.mp hit with here | later
        · exact List.mem_cons.mpr (Or.inl (congrArg Prod.fst here))
        · exact List.mem_cons_of_mem _ (ih ys later)
  exact cover r (member key w listed)

private theorem scaled_fibre {s : Finset Nat} {F key actual : Equations} {cap : Nat}
    (fitF : Covered s F) (fitD : Covered s actual) (length : actual.length ≤ cap)
    (same : zeroRows actual = zeroRows key) (live : XORSAT.Satisfiable (actual ++ F)) :
    2^cap * (worlds s (actual ++ F)).card = (worlds s F).card * weight cap F key := by
  have eq := SmallCoverage.mass_exact fitF fitD length
  have yes := (XORSAT.solve_eq_true_iff _).mpr live
  have rank : (select (zeroRows F) (zeroRows actual)).length = (select F actual).length :=
    homogeneous_select_length live
  rw [same] at rank
  simp only [SmallCoverage.mass,yes,ite_true,← rank] at eq
  exact eq.symm.trans (Nat.mul_comm ..)

noncomputable def events (s : Finset Nat) (F : Equations) (t : Table) : Finset (Bits s) :=
  counted (worlds s F) t.2.toFinset (fun a => signature t.1 (extend s a))

theorem bank_mass {s : Finset Nat} {F : Equations} {t : Table} {cap : Nat}
    (fitF : Covered s F) (fitT : Covered s t.1) (length : t.1.length ≤ cap) (nd : t.2.Nodup)
    (world : ∀ w ∈ t.2, w.length = t.1.length ∧ XORSAT.Satisfiable (leftRegion F t.1 w)) :
    2^cap * (events s F t).card = (t.2.length * weight cap F t.1) * (worlds s F).card := by
  have num (k : Word) (inTable : k ∈ t.2.toFinset) :
      2^cap * ((worlds s F).filter fun a => signature t.1 (extend s a) = k).card =
        (worlds s F).card * weight cap F t.1 := by
    obtain ⟨size,⟨b,h⟩⟩ := world k (List.mem_toFinset.mp inTable)
    have live : XORSAT.Satisfiable (pinned t.1 k ++ F) :=
      ⟨b,(holds_append ..).mpr ((holds_append ..).mp h).symm⟩
    have eventsEq : (worlds s F).filter (fun a => signature t.1 (extend s a) = k) =
        worlds s (pinned t.1 k ++ F) := by
      ext a
      simp only [Finset.mem_filter,mem_worlds,holds_append,pinned_exact size,and_comm]
    rw [eventsEq]
    exact scaled_fibre fitF (pinned_scope fitT k) (by rwa [pinned_length size]) (zero_pinned size) live
  have charge := count_fibres (worlds s F) t.2.toFinset
    (fun a => signature t.1 (extend s a)) num
  simpa only [events,List.toFinset_card_of_nodup nd,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using charge

theorem shared_mass {s : Finset Nat} {F : Equations} {a b : Table} {cap : Nat}
    (fits : a.1.length + b.1.length ≤ cap)
    (fitF : Covered s F) (fitA : Covered s a.1) (fitB : Covered s b.1)
    (ndA : a.2.Nodup) (ndB : b.2.Nodup)
    (worldA : ∀ w ∈ a.2,w.length = a.1.length ∧ XORSAT.Satisfiable (leftRegion F a.1 w))
    (worldB : ∀ w ∈ b.2,w.length = b.1.length) :
    let tags := marked (F,(a,b))
    2^cap * (events s F a ∩ events s F b).card =
      (joined tags.1 tags.2 * weight cap F (a.1 ++ b.1)) * (worlds s F).card := by
  let key := free F a.1 b.1
  let left := leftMark F a.1 b.1 key
  let right := rightMark F a.1 b.1 key
  let pairs := (a.2.toFinset.product b.2.toFinset).filter fun p => left p.1 = right p.2
  let record (w : Bits s) := (signature a.1 (extend s w),signature b.1 (extend s w))
  have measure (p : Word × Word) (inPairs : p ∈ pairs) :
      2^cap * ((worlds s F).filter fun w => record w = p).card =
        (worlds s F).card * weight cap F (a.1 ++ b.1) := by
    obtain ⟨used,ok⟩ := Finset.mem_filter.mp inPairs
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp used
    obtain ⟨widthA,liveA⟩ := worldA _ (List.mem_toFinset.mp ha)
    have widthB := worldB _ (List.mem_toFinset.mp hb)
    obtain ⟨sol,fit⟩ := (compatible_iff_marks widthA widthB liveA).mpr ok
    have past := (holds_append ..).mp fit
    have region := (holds_append ..).mp past.1
    have live : XORSAT.Satisfiable ((pinned a.1 p.1 ++ pinned b.1 p.2) ++ F) :=
      ⟨sol,(holds_append ..).mpr ⟨(holds_append ..).mpr ⟨region.2,past.2⟩,region.1⟩⟩
    have same : (worlds s F).filter (fun w => record w = p) =
        worlds s ((pinned a.1 p.1 ++ pinned b.1 p.2) ++ F) := by
      ext w
      rcases p with ⟨x,y⟩
      simp only [record,Finset.mem_filter,mem_worlds,Prod.mk.injEq,holds_append,
        pinned_exact widthA,pinned_exact widthB,and_comm]
    rw [same]
    apply scaled_fibre fitF (DenialRank.covered_append (pinned_scope fitA _) (pinned_scope fitB _)) _ _ live
    · simpa only [List.length_append,pinned_length widthA,pinned_length widthB] using fits
    · rw [zero_append,zero_append,zero_pinned widthA,zero_pinned widthB]
  have cover : (events s F a ∩ events s F b) = counted (worlds s F) pairs record := by
    ext w
    simp only [events,counted,record,pairs,Finset.mem_inter,Finset.mem_filter,
      mem_worlds,List.mem_toFinset]
    constructor
    · rintro ⟨⟨fit,ha⟩,_,hb⟩
      refine ⟨fit,Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ha,List.mem_toFinset.mpr hb⟩,?_⟩
      obtain ⟨size,live⟩ := worldA _ ha
      have sizeB := worldB _ hb
      exact (compatible_iff_marks size sizeB live).mp
        ⟨_,(holds_append ..).mpr ⟨(holds_append ..).mpr ⟨fit,(pinned_exact size _).mpr rfl⟩,
          (pinned_exact sizeB _).mpr rfl⟩⟩
    · rintro ⟨fit,member,_⟩
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp member
      exact ⟨⟨fit,List.mem_toFinset.mp ha⟩,fit,List.mem_toFinset.mp hb⟩
  have bill := count_fibres (worlds s F) pairs record measure
  rw [← cover,← joined_exact a.2 b.2 left right ndA ndB] at bill
  simpa only [marked,key,left,right,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bill

theorem scope_signature {s : Finset Nat} {key : Equations} (scope : Covered s key) (a : Assignment) :
    signature key (extend s (fun i : ↥s => a i)) = signature key a := by
  apply List.map_congr_left
  intro e he
  unfold reading
  congr 1
  apply List.map_congr_left
  intro v hv
  simp [extend,scope e he v hv]

theorem compare_exact {F : Equations} {a b : Table} (live : XORSAT.Satisfiable F)
    (ndA : a.2.Nodup) (ndB : b.2.Nodup)
    (worldA : ∀ w ∈ a.2,w.length = a.1.length ∧ XORSAT.Satisfiable (leftRegion F a.1 w))
    (worldB : ∀ w ∈ b.2,w.length = b.1.length ∧ XORSAT.Satisfiable (leftRegion F b.1 w)) :
    compare (F,(a,b)) = true ↔ ∃ m : Assignment,F.Holds m ∧
      signature a.1 m ∉ a.2 ∧ signature b.1 m ∉ b.2 := by
  classical
  let combined := F ++ (a.1 ++ b.1)
  let s := (XORSAT.labels combined).toFinset
  have allScope : Covered s combined := fun e he v hv =>
    List.mem_toFinset.mpr (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
  have fScope : Covered s F := fun e he => allScope e (List.mem_append_left _ he)
  have aScope : Covered s a.1 := fun e he => allScope e (List.mem_append_right _ (List.mem_append_left _ he))
  have bScope : Covered s b.1 := fun e he => allScope e (List.mem_append_right _ (List.mem_append_right _ he))
  let cap := a.1.length+b.1.length
  let l := a.2.length * weight cap F a.1
  let r := b.2.length * weight cap F b.1
  let tags := marked (F,(a,b))
  let inter := joined tags.1 tags.2 * weight cap F (a.1 ++ b.1)
  let total := (worlds s F).card
  have countL : 2^cap * (events s F a).card = l * total :=
    bank_mass fScope aScope (Nat.le_add_right ..) ndA worldA
  have countR : 2^cap * (events s F b).card = r * total :=
    bank_mass fScope bScope (Nat.le_add_left ..) ndB worldB
  have countShared : 2^cap * (events s F a ∩ events s F b).card = inter * total :=
    shared_mass le_rfl fScope aScope bScope ndA ndB worldA (fun w hw => (worldB w hw).1)
  have countAny := congrArg (2^cap * ·) (Finset.card_union_add_card_inter (events s F a) (events s F b))
  rw [Nat.mul_add,Nat.mul_add,countL,countR,countShared,← Nat.add_mul] at countAny
  have positive : 0 < total := Finset.card_pos.mpr ((nonempty_worlds fScope).mpr live)
  have scalePositive : 0 < 2^cap := Nat.pow_pos (by decide)
  have compareEq : compare (F,(a,b)) = true ↔ (events s F a ∪ events s F b).card < total := by
    change decide (l+r < 2^cap + inter) = true ↔ _
    rw [decide_eq_true_eq,← Nat.mul_lt_mul_right positive,Nat.add_mul (2^cap) inter total,← countAny]
    exact Nat.add_lt_add_iff_right.trans (Nat.mul_lt_mul_left scalePositive)
  rw [compareEq]
  let union := events s F a ∪ events s F b
  have covered : union ⊆ worlds s F := by
    intro v hv
    rcases Finset.mem_union.mp hv with left | right
    · exact (Finset.mem_filter.mp left).1
    · exact (Finset.mem_filter.mp right).1
  constructor
  · intro smaller
    have proper : union ⊂ worlds s F := ssubset_iff_subset_ne.mpr ⟨covered,fun eq => by
      change union.card < (worlds s F).card at smaller
      rw [eq] at smaller
      exact (Nat.lt_irrefl _) smaller⟩
    obtain ⟨w,hw,hout⟩ := Finset.exists_of_ssubset proper
    refine ⟨_,mem_worlds.mp hw,?_,?_⟩
    · exact fun bad => hout (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hw,List.mem_toFinset.mpr bad⟩)))
    · exact fun bad => hout (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hw,List.mem_toFinset.mpr bad⟩)))
  · rintro ⟨m,fit,noA,noB⟩
    let w : Bits s := fun i => m i
    have hw : w ∈ worlds s F := by
      apply mem_worlds.mpr
      intro e he
      have same : e.vars.map (extend s w) = e.vars.map m := by
        apply List.map_congr_left
        intro v hv
        simp [extend,w,fScope e he v hv]
      change (e.vars.map (extend s w)).sum = e.rhs
      rw [same]
      exact fit e he
    have notMem : w ∉ union := by
      intro used
      rcases Finset.mem_union.mp used with left | right
      · have key := List.mem_toFinset.mp (Finset.mem_filter.mp left).2
        exact noA (by simpa only [w,scope_signature aScope] using key)
      · have key := List.mem_toFinset.mp (Finset.mem_filter.mp right).2
        exact noB (by simpa only [w,scope_signature bScope] using key)
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨covered,fun equal => by
      apply notMem
      change w ∈ events s F a ∪ events s F b
      rwa [equal]⟩)

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) : b = true ↔ SAT q := by
  unfold run at hit
  split at hit
  · rename_i hasBase
    have live := (XORSAT.solve_eq_true_iff _).mp hasBase
    obtain ⟨⟨la,rb⟩,tables,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨left,right⟩ := both_compiled tables
    obtain ⟨ndL,_,wL⟩ := Cells.compile_sparse left
    obtain ⟨ndR,_,wR⟩ := Cells.compile_sparse right
    have leftLive (w : Word) (used : w ∈ la.2) :
        w.length = la.1.length ∧ XORSAT.Satisfiable (leftRegion q.1 la.1 w) := by
      have size := wL w used
      obtain ⟨a,base,obs⟩ := Cells.compile_surjective left live size
      exact ⟨size,⟨a,(holds_append ..).mpr ⟨base,(pinned_exact size a).mpr obs⟩⟩⟩
    have rightLive (w : Word) (used : w ∈ rb.2) :
        w.length = rb.1.length ∧ XORSAT.Satisfiable (leftRegion q.1 rb.1 w) := by
      have size := wR w used
      obtain ⟨a,base,obs⟩ := Cells.compile_surjective right live size
      exact ⟨size,⟨a,(holds_append ..).mpr ⟨base,(pinned_exact size a).mpr obs⟩⟩⟩
    refine (compare_exact live ndL ndR leftLive rightLive).trans ?_
    apply exists_congr
    intro a
    refine and_congr_right fun base => ?_
    rw [show (signature la.1 a ∈ la.2) ↔ ∃ d ∈ (split q).1.2,d.Holds a from
      Cells.compile_models left base,show (signature rb.1 a ∈ rb.2) ↔ ∃ d ∈ (split q).2.2,d.Holds a from
      Cells.compile_models right base,← not_or,← split_models base]
    simp only [not_exists,not_and]
  · rename_i no
    have dead : ¬ SAT q := fun ⟨a,base,_⟩ => no ((XORSAT.solve_eq_true_iff _).mpr ⟨a,base⟩)
    obtain rfl := (Option.some.inj hit).symm
    simp [dead]

#print axioms split_models
#print axioms joined_exact
#print axioms compare_exact
#print axioms run_exact

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.TwoKernels

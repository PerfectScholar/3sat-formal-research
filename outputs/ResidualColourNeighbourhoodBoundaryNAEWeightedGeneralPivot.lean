import ResidualColourNeighbourhoodBoundaryNAEWeightedRelativePartitionNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

abbrev Cell := Row×Option Bool
abbrev Pay := Int×Int
abbrev Packet := Row×Pay

/-- A row omits the common anchor, which is inserted when checking its violation. -/
def cells (tail : Row) : List Cell :=
  match tail with
  | [] => [([],some true)]
  | l::ls =>
    (l::ls,some true)::((l::ls).map opposite,some false)::
      ((firstMismatch [l] ls 0).map (fun r=>(r.1,none))++
       (firstMismatch [opposite l] (ls.map opposite) 0).map (fun r=>(r.1,none)))

private theorem mismatch_anchor (anchor : Lit) (base tail : Row) (w : Int) (a : Nat→Bool) :
    ((firstMismatch base tail 0).map (fun q=>penalty w (anchor::q.1) a)).sum =
      cost (firstMismatch (anchor::base) tail w) a := by
  induction tail generalizing base with
  | nil => rfl
  | cons l ls ih =>
    change penalty w (anchor::(base++[opposite l])) a+
      ((firstMismatch (base++[l]) ls 0).map (fun q=>penalty w (anchor::q.1) a)).sum=_
    rw [ih]
    rfl

theorem cell_select (anchor : Lit) (tail : Row) (a : Nat→Bool) (price : Option Bool→Int) :
    ((cells tail).map (fun c=>penalty (price c.2) (anchor::c.1) a)).sum =
      price (relativeState anchor tail a) := by
  let p : Prices := (price (some true),price (some false),price none)
  have eq (s : Option Bool) : read p s=price s := by cases s with | none=>rfl | some b=>cases b <;> rfl
  rw [←eq]
  rw [←relative_rows_cost anchor tail p a]
  cases tail with
  | nil => simp [cells,relativeRows,p,cost]
  | cons l ls =>
    simp only [cells,List.map_cons,List.map_append,List.map_map,List.sum_cons,List.sum_append,Function.comp_def]
    rw [mismatch_anchor,mismatch_anchor]
    change _=penalty p.1 (anchor::l::ls) a+
      (penalty p.2.1 (anchor::(l::ls).map opposite) a+
        cost (firstMismatch [anchor,l] ls p.2.2++firstMismatch [anchor,opposite l] (ls.map opposite) p.2.2) a)
    rw [weighted_cost_append]
    rfl

def statePay (w : Int) (s : Option Bool) : Pay :=
  match s with
  | some true => (w,0)
  | some false => (0,w)
  | none => (0,0)

def addPay (p q : Pay) : Pay := (p.1+q.1,p.2+q.2)

def combine (r : WeightedRow) (next : List Packet) : List Packet :=
  (cells r.1).flatMap (fun c=>next.map (fun d=>(c.1++d.1,addPay (statePay r.2 c.2) d.2)))

def packets (arms : WeightedFormula) : List Packet :=
  match arms with
  | [] => [([],0,0)]
  | r::rs => combine r (packets rs)

def totals (anchor : Lit) (arms : WeightedFormula) (a : Nat→Bool) : Pay :=
  match arms with
  | [] => (0,0)
  | r::rs => addPay (statePay r.2 (relativeState anchor r.1 a)) (totals anchor rs a)

private theorem sum_flat {α β : Type} (xs : List α) (f : α→List β) (p : β→Int) :
    ((xs.flatMap f).map p).sum=(xs.map (fun x=>((f x).map p).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

theorem anchored_penalty (anchor : Lit) (r s : Row) (w : Int) (a : Nat→Bool) :
    penalty w (anchor::(r++s)) a =
      if mixed (anchor::r) a then 0 else penalty w (anchor::s) a := by
  have read (r : Row) : penalty w r a=if mixed r a then 0 else w := rfl
  rw [read,read,anchored_conjunction]
  cases mixed (anchor::r) a <;> simp

theorem packets_select (anchor : Lit) (arms : WeightedFormula) (a : Nat→Bool) (price : Pay→Int) :
    ((packets arms).map (fun d=>penalty (price d.2) (anchor::d.1) a)).sum =
      price (totals anchor arms a) := by
  induction arms generalizing price with
  | nil => simp [packets,totals,singleton_penalty]
  | cons r rs ih =>
    unfold packets combine
    rw [sum_flat]
    have each (c : Cell) :
        (((packets rs).map (fun d=>(c.1++d.1,addPay (statePay r.2 c.2) d.2))).map
          (fun d : Packet=>penalty (price d.2) (anchor::d.1) a)).sum =
        penalty (price (addPay (statePay r.2 c.2) (totals anchor rs a))) (anchor::c.1) a := by
      rw [List.map_map]
      have read (d : Packet) :
          penalty (price (addPay (statePay r.2 c.2) d.2)) (anchor::(c.1++d.1)) a=
          if mixed (anchor::c.1) a then 0 else penalty (price (addPay (statePay r.2 c.2) d.2)) (anchor::d.1) a :=
        anchored_penalty anchor c.1 d.1 _ a
      have target : penalty (price (addPay (statePay r.2 c.2) (totals anchor rs a))) (anchor::c.1) a=
          if mixed (anchor::c.1) a then 0 else price (addPay (statePay r.2 c.2) (totals anchor rs a)) := rfl
      rw [target]
      cases h : mixed (anchor::c.1) a
      · have hmap : (packets rs).map ((fun d : Packet =>penalty (price d.2) (anchor::d.1) a) ∘
            fun d=>(c.1++d.1,addPay (statePay r.2 c.2) d.2)) =
            (packets rs).map (fun d=>penalty (price (addPay (statePay r.2 c.2) d.2)) (anchor::d.1) a) := by
          apply List.map_congr_left
          intro d _
          simpa only [Function.comp_apply,h,Bool.false_eq_true,ite_false] using read d
        rw [hmap]
        simpa only [Bool.false_eq_true,ite_false] using ih (fun q=>price (addPay (statePay r.2 c.2) q))
      · have hmap : (packets rs).map ((fun d : Packet =>penalty (price d.2) (anchor::d.1) a) ∘
            fun d=>(c.1++d.1,addPay (statePay r.2 c.2) d.2)) =
            (packets rs).map (fun _=>0) := by
          apply List.map_congr_left
          intro d _
          simpa only [Function.comp_apply,h,ite_true] using read d
        rw [hmap]
        simp
    have hm :
        (cells r.1).map (fun c =>
          (((packets rs).map (fun d=>(c.1++d.1,addPay (statePay r.2 c.2) d.2))).map
          (fun d : Packet=>penalty (price d.2) (anchor::d.1) a)).sum) =
        (cells r.1).map (fun c=>penalty (price (addPay (statePay r.2 c.2) (totals anchor rs a))) (anchor::c.1) a) := by
      apply List.map_congr_left
      intro c _
      exact each c
    rw [hm]
    exact cell_select anchor r.1 a (fun s=>price (addPay (statePay r.2 s) (totals anchor rs a)))

def summary (anchor : Lit) (arms : WeightedFormula) : WeightedFormula :=
  (packets arms).map (fun p=>(anchor::p.1,min p.2.1 p.2.2))

theorem summary_cost (anchor : Lit) (arms : WeightedFormula) (a : Nat→Bool) :
    cost (summary anchor arms) a=min (totals anchor arms a).1 (totals anchor arms a).2 := by
  unfold summary cost
  rw [List.map_map]
  exact packets_select anchor arms a (fun p=>min p.1 p.2)

private theorem flip_eval (r : Row) (a : Nat→Bool) :
    Clause.eval a (r.map opposite)=r.eval (fun v=> !(a v)) := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨v,b⟩
    cases b <;> cases h : a v <;> simp [opposite,Clause.eval_cons,Literal.eval,h,ih]

theorem state_pay_exact (anchor : Lit) (r : WeightedRow) (a : Nat→Bool) (live : r.1≠[]) :
    statePay r.2 (relativeState anchor r.1 a)=
      (armPay r.2 (positive r.1 a) (negative r.1 a) (anchor.eval a),
       armPay r.2 (positive r.1 a) (negative r.1 a) (!(anchor.eval a))) := by
  have available := tail_live r.1 a live
  have eq (c : Nat→Bool) := flip_eval r.1 c
  rcases anchor with ⟨v,b⟩
  cases b <;> cases h : a v <;>
    simp [relativeState,mixed,Clause.eval_cons,Literal.eval,h,eq,armPay,positive,negative] <;>
    cases hp : r.1.eval a <;> cases hn : r.1.eval (fun v=> !(a v)) <;>
    simp_all [statePay,positive,negative]

def sourceCost (arms : WeightedFormula) (a : Nat→Bool) (b : Bool) : Int :=
  (arms.map (fun r=>armPay r.2 (positive r.1 a) (negative r.1 a) b)).sum

theorem totals_exact (anchor : Lit) (arms : WeightedFormula) (a : Nat→Bool)
    (live : ∀ r∈arms,r.1≠[]) :
    totals anchor arms a=(sourceCost arms a (anchor.eval a),sourceCost arms a (!(anchor.eval a))) := by
  induction arms with
  | nil => rfl
  | cons r rs ih =>
    rw [totals,state_pay_exact anchor r a (live r List.mem_cons_self),ih (fun q qm=>live q (List.mem_cons_of_mem _ qm))]
    rfl

theorem summary_min (anchor : Lit) (arms : WeightedFormula) (a : Nat→Bool)
    (live : ∀ r∈arms,r.1≠[]) :
    cost (summary anchor arms) a=min (sourceCost arms a false) (sourceCost arms a true) := by
  rw [summary_cost,totals_exact anchor arms a live]
  cases anchor.eval a <;> simp [min_comm]

theorem source_cost_exact (v : Nat) (arms : WeightedFormula) (a : Nat→Bool) (b : Bool)
    (off : ∀ r∈arms,carries v r.1=false) :
    cost (arms.map (source v)) (assignAt a v b)=sourceCost arms a b := by
  induction arms with
  | nil => rfl
  | cons r rs ih =>
    change penalty (source v r).2 (source v r).1 (assignAt a v b)+
      cost (rs.map (source v)) (assignAt a v b)=
        armPay r.2 (positive r.1 a) (negative r.1 a) b+sourceCost rs a b
    rw [arm_penalty v r a b (off r List.mem_cons_self),ih (fun q qm=>off q (List.mem_cons_of_mem _ qm))]

theorem context_exact (v : Nat) (anchor : Lit) (arms f : WeightedFormula) (budget : Int)
    (live : ∀ r∈arms,r.1≠[]) (off : ∀ r∈arms,carries v r.1=false)
    (exterior : ∀ r∈f,carries v r.1=false) :
    FeasibleAt (arms.map (source v)++f) budget↔FeasibleAt (summary anchor arms++f) budget := by
  have read (a : Nat→Bool) (b : Bool) :
      cost (arms.map (source v)++f) (assignAt a v b)=sourceCost arms a b+cost f a := by
    rw [weighted_cost_append,source_cost_exact v arms a b off,weighted_cost_assign_outside f a v b exterior]
  constructor
  · rintro ⟨a,paid⟩
    have same : assignAt a v (a v)=a := by
      funext x
      by_cases h : x=v <;> simp [assignAt,h]
    have eq := read a (a v)
    rw [same] at eq
    refine ⟨a,?_⟩
    rw [weighted_cost_append,summary_min anchor arms a live]
    cases h : a v <;> rw [h] at eq <;> omega
  · rintro ⟨a,paid⟩
    rw [weighted_cost_append,summary_min anchor arms a live] at paid
    by_cases h : sourceCost arms a false ≤ sourceCost arms a true
    · exact ⟨assignAt a v false,by rw [read]; omega⟩
    · exact ⟨assignAt a v true,by rw [read]; omega⟩

theorem cells_length (r : Row) : (cells r).length≤2*r.length+1 := by
  cases r with
  | nil => simp [cells]
  | cons l ls => simp [cells,first_mismatch_length]; omega

theorem cells_width (r : Row) : ∀ c∈cells r,c.1.length≤r.length := by
  intro c cm
  cases r with
  | nil =>
    obtain rfl := List.mem_singleton.mp cm
    exact le_rfl
  | cons l ls =>
    rcases List.mem_cons.mp cm with rfl | cm
    · exact le_rfl
    · rcases List.mem_cons.mp cm with rfl | cm
      · simp
      · rcases List.mem_append.mp cm with hm | hm
        · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hm
          have bound := first_mismatch_width [l] ls 0 q qm
          simp at bound ⊢
          omega
        · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hm
          have bound := first_mismatch_width [opposite l] (ls.map opposite) 0 q qm
          simp at bound ⊢
          omega

theorem cells_off (r : Row) (v : Nat) (off : carries v r=false) :
    ∀ c∈cells r,carries v c.1=false := by
  intro c cm
  cases r with
  | nil =>
    obtain rfl := List.mem_singleton.mp cm
    rfl
  | cons l ls =>
    have head : carries v [l]=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨z,zm,e⟩ := carries_exact.mp h
      have eq := List.mem_singleton.mp zm
      subst z
      exact Bool.false_ne_true (off.symm.trans (carries_exact.mpr ⟨l,List.mem_cons_self,e⟩))
    have tail : carries v ls=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨z,zm,e⟩ := carries_exact.mp h
      exact Bool.false_ne_true (off.symm.trans (carries_exact.mpr ⟨z,List.mem_cons_of_mem _ zm,e⟩))
    rcases List.mem_cons.mp cm with rfl | cm
    · exact off
    · rcases List.mem_cons.mp cm with rfl | cm
      · rw [Closure.carries_flip]; exact off
      · rcases List.mem_append.mp cm with hm | hm
        · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hm
          exact Closure.mismatch_off [l] ls 0 v head tail q qm
        · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hm
          have e : carries v [opposite l]=false := by
            simpa only [List.map_cons,List.map_nil] using (Closure.carries_flip v [l]).trans head
          exact Closure.mismatch_off [opposite l] (ls.map opposite) 0 v e
            ((Closure.carries_flip v ls).trans tail) q qm

theorem packets_length (arms : WeightedFormula) (d : Nat) (width : ∀ r∈arms,r.1.length≤d) :
    (packets arms).length≤(2*d+1)^arms.length := by
  induction arms with
  | nil => simp [packets]
  | cons r rs ih =>
    have left : (cells r.1).length≤2*d+1 :=
      (cells_length r.1).trans (by have h := width r List.mem_cons_self; omega)
    have right := ih (fun q qm=>width q (List.mem_cons_of_mem _ qm))
    have mul := Nat.mul_le_mul left right
    simpa [packets,combine,List.length_flatMap,List.map_const',List.sum_replicate,pow_succ,Nat.mul_comm] using mul

theorem packets_off (arms : WeightedFormula) (v : Nat) (off : ∀ r∈arms,carries v r.1=false) :
    ∀ d∈packets arms,carries v d.1=false := by
  induction arms with
  | nil =>
    intro d dm
    obtain rfl := List.mem_singleton.mp dm
    rfl
  | cons r rs ih =>
    intro d dm
    obtain ⟨c,cm,hm⟩ := List.mem_flatMap.mp dm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hm
    rw [Closure.carries_append]
    simp [cells_off r.1 v (off r List.mem_cons_self) c cm,ih (fun t tm=>off t (List.mem_cons_of_mem _ tm)) q qm]

def Fits (p : Pay) (k : Int) : Prop := 0≤p.1 ∧ p.1≤k ∧ 0≤p.2 ∧ p.2≤k

theorem packets_weight (arms : WeightedFormula) (nn : ∀ r∈arms,0≤r.2) :
    ∀ d∈packets arms,Fits d.2 ((arms.map Prod.snd).sum) := by
  induction arms with
  | nil =>
    intro d dm
    obtain rfl := List.mem_singleton.mp dm
    simp [Fits]
  | cons r rs ih =>
    intro d dm
    obtain ⟨c,cm,hm⟩ := List.mem_flatMap.mp dm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hm
    have h := ih (fun t tm=>nn t (List.mem_cons_of_mem _ tm)) q qm
    have nz := nn r List.mem_cons_self
    unfold Fits at h ⊢
    simp only [List.map_cons,List.sum_cons,addPay]
    cases c.2 with
    | none => simp [statePay]; omega
    | some b => cases b <;> simp [statePay] <;> omega

theorem summary_weight (anchor : Lit) (arms : WeightedFormula) (nn : ∀ r∈arms,0≤r.2) :
    ∀ q∈summary anchor arms,0≤q.2 ∧ q.2≤(arms.map Prod.snd).sum := by
  intro q qm
  obtain ⟨d,dm,rfl⟩ := List.mem_map.mp qm
  have h := packets_weight arms nn d dm
  unfold Fits at h
  change 0≤min d.2.1 d.2.2 ∧ min d.2.1 d.2.2≤_
  omega

theorem summary_off (anchor : Lit) (arms : WeightedFormula) (v : Nat) (av : anchor.1≠v)
    (off : ∀ r∈arms,carries v r.1=false) :
    ∀ q∈summary anchor arms,carries v q.1=false := by
  intro q qm
  obtain ⟨d,dm,rfl⟩ := List.mem_map.mp qm
  change carries v ([anchor]++d.1)=false
  rw [Closure.carries_append,packets_off arms v off d dm]
  simp [carries,Ne.symm av]

def packetsWithin (k : Nat) (arms : WeightedFormula) : List Packet :=
  match k,arms with
  | 0,_ => [([],0,0)]
  | _+1,[] => [([],0,0)]
  | j+1,r::rs => combine r (packetsWithin j rs)

theorem packets_within_exact (k : Nat) (arms : WeightedFormula) (fit : arms.length≤k) :
    packetsWithin k arms=packets arms := by
  induction k generalizing arms with
  | zero =>
    have e : arms=[] := List.length_eq_zero_iff.mp (by omega)
    subst arms
    rfl
  | succ k ih =>
    cases arms with
    | nil => rfl
    | cons r rs =>
      change combine r (packetsWithin k rs)=combine r (packets rs)
      rw [ih rs (by simp at fit; omega)]

def summaryWithin (k : Nat) (anchor : Lit) (arms : WeightedFormula) : WeightedFormula :=
  (packetsWithin k arms).map (fun p=>(anchor::p.1,min p.2.1 p.2.2))

theorem summary_within_exact (k : Nat) (anchor : Lit) (arms : WeightedFormula) (fit : arms.length≤k) :
    summaryWithin k anchor arms=summary anchor arms := by
  simp only [summaryWithin,summary,packets_within_exact k arms fit]

def orientedArms (f : WeightedFormula) (v : Nat) : WeightedFormula :=
  (hits f v).map (orient v)

def anchorOf (arms : WeightedFormula) : Lit :=
  (arms.headD ([],0)).1.headD (0,true)

theorem anchor_mem (arms : WeightedFormula) (ne : arms≠[]) (live : ∀ r∈arms,r.1≠[]) :
    ∃ r∈arms,anchorOf arms∈r.1 := by
  rcases arms with _ | ⟨r,rs⟩
  · contradiction
  · refine ⟨r,List.mem_cons_self,?_⟩
    have h := live r List.mem_cons_self
    rcases r with ⟨row,w⟩
    rcases row with _ | ⟨l,ls⟩
    · contradiction
    · exact List.mem_cons_self

def projectedAt (k : Nat) (f : WeightedFormula) (v : Nat) : Option WeightedFormula :=
  if 0<degree f v ∧ degree f v≤k then
    let arms := orientedArms f v
    some (summaryWithin k (anchorOf arms) arms++rest f v)
  else none

theorem projected_data (k : Nat) (f out : WeightedFormula) (v : Nat)
    (hit : projectedAt k f v=some out) :
    0<degree f v ∧ degree f v≤k ∧
      out=summary (anchorOf (orientedArms f v)) (orientedArms f v)++rest f v := by
  unfold projectedAt at hit
  split at hit
  · rename_i h
    have eq : out=summaryWithin k (anchorOf (orientedArms f v)) (orientedArms f v)++rest f v :=
      (Option.some.inj hit).symm
    have len : (orientedArms f v).length≤k := by simpa [orientedArms,degree] using h.2
    rw [summary_within_exact _ _ _ len] at eq
    exact ⟨h.1,h.2,eq⟩
  · contradiction

theorem oriented_live (f : WeightedFormula) (v : Nat) (g : Good f) :
    ∀ r∈orientedArms f v,r.1≠[] := by
  intro r rm
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
  exact orient_live v q (g q (mem_hits.mp qm).1).1 (mem_hits.mp qm).2 (good_hit_wide g qm)

theorem oriented_off (f : WeightedFormula) (v : Nat) :
    ∀ r∈orientedArms f v,carries v r.1=false := by
  intro r rm
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp rm
  exact orient_off v q

theorem oriented_cost (f : WeightedFormula) (v : Nat) (g : Good f) (a : Nat→Bool) :
    cost ((orientedArms f v).map (source v)) a=cost (hits f v) a := by
  unfold orientedArms cost
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro q qm
  exact orient_penalty v q a (g q (mem_hits.mp qm).1).1 (mem_hits.mp qm).2

theorem projected_exact (k : Nat) (f out : WeightedFormula) (v : Nat) (budget : Int)
    (g : Good f) (hit : projectedAt k f v=some out) : FeasibleAt f budget↔FeasibleAt out budget := by
  have ⟨_,_,eq⟩ := projected_data k f out v hit
  rw [eq]
  have perm : FeasibleAt f budget↔FeasibleAt ((orientedArms f v).map (source v)++rest f v) budget := by
    apply exists_congr
    intro a
    rw [weighted_cost_append,oriented_cost f v g a,←weighted_cost_append,cost_perm (partition_perm f v)]
  exact perm.trans (context_exact v _ _ _ budget (oriented_live f v g) (oriented_off f v)
    (fun r rm=>(mem_rest.mp rm).2))

theorem projected_off (k : Nat) (f out : WeightedFormula) (v x : Nat) (g : Good f)
    (hit : projectedAt k f v=some out) (off : x=v ∨ ¬x∈names f) :
    ∀ q∈out,carries x q.1=false := by
  have ⟨degreePos,_,eq⟩ := projected_data k f out v hit
  have armOff : ∀ r∈orientedArms f v,carries x r.1=false := by
    intro r rm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
    rcases off with e | no
    · subst x
      exact orient_off v q
    · apply Closure.orient_subset
      apply Bool.eq_false_iff.mpr
      intro h
      exact no ((Closure.names_iff f x).mpr ⟨q,(mem_hits.mp qm).1,h⟩)
  have ne : orientedArms f v≠[] := by
    intro e
    have len : degree f v=0 := by simpa [orientedArms,degree] using congrArg List.length e
    omega
  obtain ⟨r,rm,am⟩ := anchor_mem _ ne (oriented_live f v g)
  have anchorOff : (anchorOf (orientedArms f v)).1≠x := by
    intro h
    exact Bool.false_ne_true ((armOff r rm).symm.trans (carries_exact.mpr ⟨_,am,h⟩))
  intro q qm
  rw [eq] at qm
  rcases List.mem_append.mp qm with hm | hm
  · exact summary_off _ _ x anchorOff armOff q hm
  · rcases off with e | no
    · subst x
      exact (mem_rest.mp hm).2
    · apply Bool.eq_false_iff.mpr
      intro h
      exact no ((Closure.names_iff f x).mpr ⟨q,(mem_rest.mp hm).1,h⟩)

private theorem sum_upper (arms : WeightedFormula) (K : Int)
    (upper : ∀ r∈arms,r.2≤K) : (arms.map Prod.snd).sum≤(arms.length:Int)*K := by
  induction arms with
  | nil => simp
  | cons r rs ih =>
    change r.2+(rs.map Prod.snd).sum≤((rs.length+1:Nat):Int)*K
    have h := ih (fun q qm=>upper q (List.mem_cons_of_mem _ qm))
    have rK := upper r List.mem_cons_self
    push_cast
    rw [add_mul,one_mul]
    omega

theorem projected_weight (k : Nat) (f out : WeightedFormula) (v : Nat) (g : Good f)
    (hit : projectedAt k f v=some out) (K : Int) (kn : 0≤K) (upper : ∀ r∈f,r.2≤K) :
    ∀ q∈out,0≤q.2 ∧ q.2≤((k:Int)+1)*K := by
  have ⟨_,fit,eq⟩ := projected_data k f out v hit
  have info : ∀ r∈orientedArms f v,0≤r.2 ∧ r.2≤K := by
    intro r rm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
    exact ⟨(g q (mem_hits.mp qm).1).2.2,upper q (mem_hits.mp qm).1⟩
  have len : ((orientedArms f v).length:Int)≤k := by exact_mod_cast (show (orientedArms f v).length≤k by simpa [orientedArms,degree] using fit)
  have sum := sum_upper (orientedArms f v) K (fun r rm=>(info r rm).2)
  have mult := mul_le_mul_of_nonneg_right len kn
  intro q qm
  rw [eq] at qm
  rcases List.mem_append.mp qm with hm | hm
  · have h := summary_weight _ _ (fun r rm=>(info r rm).1) q hm
    rw [add_mul,one_mul]
    omega
  · have h := (g q (mem_rest.mp hm).1).2.2
    have u := upper q (mem_rest.mp hm).1
    have mul := mul_nonneg (Int.natCast_nonneg k) kn
    rw [add_mul,one_mul]
    omega

theorem projected_length (k : Nat) (f out : WeightedFormula) (v d : Nat)
    (hit : projectedAt k f v=some out) (width : ∀ r∈f,r.1.length≤d) :
    out.length≤f.length+(2*d+1)^k := by
  have ⟨_,fit,eq⟩ := projected_data k f out v hit
  have armWidth : ∀ r∈orientedArms f v,r.1.length≤d := by
    intro r rm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
    exact (Closure.orient_width v q).trans (width q (mem_hits.mp qm).1)
  have len : (orientedArms f v).length≤k := by simpa [orientedArms,degree] using fit
  have packetsSize := (packets_length _ d armWidth).trans (Nat.pow_le_pow_right (by omega) len : _≤(2*d+1)^k)
  have restSize : (rest f v).length≤f.length := List.length_filter_le ..
  rw [eq,List.length_append]
  simp only [summary,List.length_map]
  omega

theorem packets_length_exact (arms : WeightedFormula) :
    (packets arms).length=(arms.map (fun r=>(cells r.1).length)).prod := by
  induction arms with
  | nil => rfl
  | cons r rs ih =>
    simp [packets,combine,List.length_flatMap,List.map_const',List.sum_replicate,ih]

theorem singleton_packet_count (arms : WeightedFormula) (single : ∀ r∈arms,r.1.length=1) :
    (packets arms).length=2^arms.length := by
  rw [packets_length_exact]
  have each : (arms.map (fun r=>(cells r.1).length))=arms.map (fun _=>2) := by
    apply List.map_congr_left
    intro r rm
    obtain ⟨l,e⟩ := List.length_eq_one_iff.mp (single r rm)
    simp [e,cells,firstMismatch]
  simp [each,List.map_const',List.prod_replicate]

#print axioms cell_select
#print axioms packets_select
#print axioms summary_cost
#print axioms context_exact
#print axioms packets_length
#print axioms summary_weight
#print axioms summary_off
#print axioms projected_exact
#print axioms projected_off
#print axioms projected_weight
#print axioms projected_length
#print axioms singleton_packet_count

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General


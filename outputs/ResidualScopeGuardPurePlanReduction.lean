import ResidualScopeGuardPureStarPlans
import ResidualPureSweepNative

/-! Encode ordinary clause satisfaction as selection of one true literal per clause. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Selection.PurePlans

open Cslib.Logic.PL Cslib.Complexity
open Discovered (base pending)

abbrev Lit := Literal Nat

def pos (v : Nat) : Lit := (v,true)
def marked (v : Nat) : Clause Nat := [(v,false),(v,true)]
def header : CNF Nat := [marked 0,marked 1,marked 2]

def original (v : Nat) (b : Bool) : Nat := 4*v + if b then 3 else 4
def take (i j : Nat) : Nat := 4*(3*i+j)+5
def spare (i j : Nat) : Nat := 4*(3*i+j)+6
def oppositeName (l : Lit) : Nat := original l.1 (!l.2)
def read (r : Clause Nat) (j : Nat) : Lit := r.getD j (0,false)

def variableRow (v : Nat) : Clause Nat := [pos (original v true),pos (original v false),pos 0]
def selectRow (i : Nat) : Clause Nat := [pos (take i 0),pos (take i 1),pos (take i 2)]
def checkRow (p : Clause Nat × Nat) (j : Nat) : Clause Nat :=
  [pos (take p.2 j),pos (oppositeName (read p.1 j)),pos (spare p.2 j)]

def block (p : Clause Nat × Nat) : CNF Nat := selectRow p.2 :: (List.range 3).map (checkRow p)

def body (f : CNF Nat) : CNF Nat := f.distinctVars.map variableRow ++ f.zipIdx.flatMap block

def encode (f : CNF Nat) : CNF Nat := header ++ body f

theorem encode_length (f : CNF Nat) : (encode f).length = 3 + f.distinctVars.length + 4*f.length := by
  have each : (fun p : Clause Nat × Nat => (block p).length) = fun _ => 4 := by
    funext p
    simp [block]
  simp [encode,header,body,List.length_flatMap,each,Nat.mul_comm,Nat.add_assoc]
  omega

private theorem body_rows {f : CNF Nat} {r : Clause Nat} (used : r ∈ body f) :
    (∃ v ∈ f.distinctVars, r = variableRow v) ∨
      ∃ p ∈ f.zipIdx, r = selectRow p.2 ∨ ∃ j < 3, r = checkRow p j := by
  rcases List.mem_append.mp used with byVar | byBlock
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp byVar
    exact Or.inl ⟨v,hv,rfl⟩
  · obtain ⟨p,hp,fromBlock⟩ := List.mem_flatMap.mp byBlock
    refine Or.inr ⟨p,hp,?_⟩
    rcases List.mem_cons.mp fromBlock with rfl | later
    · exact Or.inl rfl
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp later
      exact Or.inr ⟨j,List.mem_range.mp hj,rfl⟩

private theorem body_three {f : CNF Nat} {r : Clause Nat} (used : r ∈ body f) : r.length = 3 := by
  rcases body_rows used with ⟨v,_,rfl⟩ | ⟨p,_,rfl | ⟨j,_,rfl⟩⟩ <;> rfl

@[simp] theorem encoded_base (f : CNF Nat) : base (encode f) = header := by
  have long : (body f).filter LocalBinary.isBinary = [] := List.filter_eq_nil_iff.mpr (fun _ used => by
    simp [LocalBinary.isBinary,body_three used])
  change (header ++ body f).filter LocalBinary.isBinary = _
  rw [List.filter_append,long,List.append_nil]
  rfl

@[simp] theorem encoded_pending (f : CNF Nat) : pending (encode f) = body f := by
  have keep : (body f).filter (fun r => !LocalBinary.isBinary r) = body f :=
    List.filter_eq_self.mpr (fun _ used => by simp [LocalBinary.isBinary,body_three used])
  change (header ++ body f).filter (fun r => !LocalBinary.isBinary r) = _
  rw [List.filter_append,keep]
  rfl

theorem encode_promise (f : CNF Nat) : Promise (encode f) := by
  refine ⟨?_,?_,?_⟩
  · intro r used
    rcases List.mem_append.mp used with short | long
    · simp only [header,List.mem_cons,List.not_mem_nil,or_false] at short
      rcases short with rfl | rfl | rfl <;> exact Nat.le_succ 2
    · exact (body_three long).le
  · intro r used l entry
    rw [encoded_pending] at used
    rcases body_rows used with ⟨v,_,rfl⟩ | ⟨p,_,rfl | ⟨j,_,rfl⟩⟩ <;>
      simp only [variableRow,selectRow,checkRow,List.mem_cons,List.not_mem_nil,or_false] at entry <;>
      rcases entry with rfl | rfl | rfl <;> rfl
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rcases List.mem_append.mp used with initial | later
    · simp only [header,List.mem_cons,List.not_mem_nil,or_false] at initial
      rcases initial with rfl | rfl | rfl <;> rfl
    · rcases body_rows later with ⟨v,_,rfl⟩ | ⟨p,_,rfl | ⟨j,_,rfl⟩⟩ <;> rfl

private theorem header_names (v : Nat) : v ∈ header.distinctVars ↔ v = 0 ∨ v = 1 ∨ v = 2 := by
  change v ∈ [0,1,2] ↔ _
  simp

private theorem original_high (v : Nat) (b : Bool) : 3 ≤ original v b := by
  cases b <;> simp [original]

private theorem take_high (i j : Nat) : 3 ≤ take i j := by unfold take; omega
private theorem spare_high (i j : Nat) : 3 ≤ spare i j := by unfold spare; omega

private theorem unmarked {v : Nat} (h : 3 ≤ v) : v ∉ header.distinctVars := by
  rw [header_names]
  omega

theorem pureSweep_encode (f : CNF Nat) : PureSweep.sweep (encode f) = header := by
  have noNegative (v : Nat) (high : 3 ≤ v) : PureSweep.occurs (encode f) (v,false) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro seen
    obtain ⟨r,used,found⟩ := (PureSweep.occurs_iff ..).mp seen
    rcases List.mem_append.mp used with inHeader | inBody
    · exact unmarked high (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,inHeader,false,found⟩))
    · have pendingRow : r ∈ pending (encode f) := by rw [encoded_pending]; exact inBody
      exact Bool.false_ne_true ((encode_promise f).2.1 r pendingRow _ found)
  have kept (v : Nat) (used : marked v ∈ header) : PureSweep.keep (encode f) (marked v) = true := by
    apply List.all_eq_true.mpr
    intro l hl
    have there : marked v ∈ encode f := List.mem_append_left _ used
    simp only [marked,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl <;>
      exact (PureSweep.occurs_iff ..).mpr ⟨marked v,there,by simp [marked]⟩
  have first : header.filter (PureSweep.keep (encode f)) = header := by
    apply List.filter_eq_self.mpr
    intro r used
    have which := used
    simp only [header,List.mem_cons,List.not_mem_nil,or_false] at which
    rcases which with rfl | rfl | rfl <;> exact kept _ used
  have second : (body f).filter (PureSweep.keep (encode f)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used pass
    obtain ⟨v,large,hit⟩ : ∃ v, 3 ≤ v ∧ pos v ∈ r := by
      rcases body_rows used with ⟨v,_,rfl⟩ | ⟨p,_,rfl | ⟨j,_,rfl⟩⟩
      · exact ⟨_,original_high v true,List.mem_cons_self⟩
      · exact ⟨_,take_high p.2 0,List.mem_cons_self⟩
      · exact ⟨_,take_high p.2 j,List.mem_cons_self⟩
    have opposite := List.all_eq_true.mp pass (pos v) hit
    change PureSweep.occurs (encode f) (v,false) = true at opposite
    rw [noNegative v large] at opposite
    contradiction
  change (header ++ body f).filter (PureSweep.keep (encode f)) = header
  rw [List.filter_append,first,second,List.append_nil]

private theorem variable_view (f : CNF Nat) (v : Nat) :
    visibleNames (encode f) (variableRow v) = [original v true,original v false] := by
  have protectedName : 0 ∈ header.distinctVars := (header_names 0).mpr (by simp)
  simp [visibleNames,variableRow,pos,unmarked (original_high v true),unmarked (original_high v false),protectedName]

private theorem select_view (f : CNF Nat) (i : Nat) :
    visibleNames (encode f) (selectRow i) = [take i 0,take i 1,take i 2] := by
  simp [visibleNames,selectRow,pos,unmarked (take_high i 0),unmarked (take_high i 1),unmarked (take_high i 2)]

private theorem check_view (f : CNF Nat) (p : Clause Nat × Nat) (j : Nat) :
    visibleNames (encode f) (checkRow p j) =
      [take p.2 j,oppositeName (read p.1 j),spare p.2 j] := by
  simp [visibleNames,checkRow,pos,unmarked (take_high p.2 j),unmarked (spare_high p.2 j),
    oppositeName,unmarked (original_high (read p.1 j).1 (!(read p.1 j).2))]

def Conditions (f : CNF Nat) (a : Nat → Bool) : Prop :=
  (∀ v ∈ f.distinctVars, ExactlyOne [original v true,original v false] a) ∧
  ∀ p ∈ f.zipIdx, ExactlyOne [take p.2 0,take p.2 1,take p.2 2] a ∧ ∀ j < 3,
    ExactlyOne [take p.2 j,oppositeName (read p.1 j),spare p.2 j] a

theorem encode_conditions (f : CNF Nat) (a : Nat → Bool) : Valid (encode f) a ↔ Conditions f a := by
  have ready := encode_promise f
  rw [valid_visible ready.1 ready.2.1,encoded_pending]
  constructor
  · intro yes
    constructor
    · intro v listed
      have hit := yes (variableRow v) (List.mem_append_left _ (List.mem_map_of_mem listed))
      rwa [variable_view] at hit
    · intro p used
      refine ⟨?_,?_⟩
      · have hit := yes (selectRow p.2) (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨p,used,List.mem_cons_self⟩))
        rwa [select_view] at hit
      · intro j hj
        have hit := yes (checkRow p j) (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨p,used,List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr hj))⟩))
        rwa [check_view] at hit
  · rintro ⟨vars,blocks⟩ r used
    rcases body_rows used with ⟨v,hv,rfl⟩ | ⟨p,hp,rfl | ⟨j,hj,rfl⟩⟩
    · rw [variable_view]
      exact vars v hv
    · rw [select_view]
      exact (blocks p hp).1
    · rw [check_view]
      exact (blocks p hp).2 j hj

private theorem original_pair (v : Nat) : original v true ≠ original v false := by
  simp [original]

private theorem take_original (i j v : Nat) (b : Bool) : take i j ≠ original v b := by
  cases b <;> simp [take,original] <;> omega

private theorem take_spare (i j : Nat) : take i j ≠ spare i j := by simp [take,spare]

private theorem original_spare (i j v : Nat) (b : Bool) : original v b ≠ spare i j := by
  cases b <;> simp [original,spare] <;> omega

theorem encode_exact_width {f : CNF Nat} {r : Clause Nat} (used : r ∈ pending (encode f)) :
    r.IsExactThreeDistinct := by
  rw [encoded_pending] at used
  apply Clause.isExactThreeDistinct_iff.mpr
  rcases body_rows used with ⟨v,_,rfl⟩ | ⟨p,_,rfl | ⟨j,_,rfl⟩⟩
  · refine ⟨_,_,_,rfl,original_pair v,?_,?_⟩
    · change original v true ≠ 0
      have h := original_high v true
      omega
    · change original v false ≠ 0
      have h := original_high v false
      omega
  · refine ⟨_,_,_,rfl,?_,?_,?_⟩ <;> (dsimp [pos]; unfold take; omega)
  · exact ⟨_,_,_,rfl,take_original p.2 j _ _,take_spare p.2 j,original_spare p.2 j _ _⟩

private theorem pair_values {u v : Nat} (diff : u ≠ v) (a : Nat → Bool) :
    ExactlyOne [u,v] a ↔ a v = !a u := by
  constructor
  · rintro ⟨w,used,on,unique⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · have off : a v = false := Bool.eq_false_of_not_eq_true
        (fun hit => diff (unique v (by simp) hit).symm)
      simp [on,off]
    · have off : a u = false := Bool.eq_false_of_not_eq_true
        (fun hit => diff (unique u (by simp) hit))
      simp [on,off]
  · intro off
    cases hit : a u
    · refine ⟨v,by simp,by simpa [hit] using off,?_⟩
      intro w used on
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · simp [hit] at on
      · rfl
    · refine ⟨u,by simp,hit,?_⟩
      intro w used on
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · rfl
      · simp [hit,on] at off

private theorem slack_exact {u v w : Nat} {a : Nat → Bool}
    (compatible : ¬ (a u = true ∧ a v = true)) (fill : a w = !(a u || a v)) :
    ExactlyOne [u,v,w] a := by
  have install (p : Nat) (used : p ∈ [u,v,w]) (on : a p = true)
      (only : ∀ q, q ∈ [u,v,w] → a q = true → q = p) : ExactlyOne [u,v,w] a :=
    ⟨p,used,on,only⟩
  cases hu : a u <;> cases hv : a v
  · have hw : a w = true := by simpa [hu,hv] using fill
    refine install w (by simp) hw ?_
    intro q used on
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · simp [hu] at on
    · simp [hv] at on
    · rfl
  · have hw : a w = false := by simpa [hu,hv] using fill
    refine install v (by simp) hv ?_
    intro q used on
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · simp [hu] at on
    · rfl
    · simp [hw] at on
  · have hw : a w = false := by simpa [hu,hv] using fill
    refine install u (by simp) hu ?_
    intro q used on
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · rfl
    · simp [hv] at on
    · simp [hw] at on
  · exact (compatible ⟨hu,hv⟩).elim

private theorem never_both {u v w : Nat} {a : Nat → Bool}
    (diff : u ≠ v) (exact_ : ExactlyOne [u,v,w] a) (on : a u = true) : a v = false := by
  obtain ⟨t,_,_,unique⟩ := exact_
  apply Bool.eq_false_of_not_eq_true
  intro yes
  exact diff ((unique u (by simp) on).trans (unique v (by simp) yes).symm)

private theorem take_mem (i v : Nat) : v ∈ [take i 0,take i 1,take i 2] ↔ ∃ j < 3, v = take i j := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
  · rintro ⟨j,bound,rfl⟩
    interval_cases j <;> simp

private theorem read_mem {r : Clause Nat} (width : r.length = 3) {j : Nat} (bound : j < 3) :
    read r j ∈ r := by
  have atRow : j < r.length := width ▸ bound
  simp only [read,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem atRow,Option.getD_some]
  exact List.getElem_mem atRow

private def pick (f : CNF Nat) (a : Nat → Bool) (i : Nat) : Nat :=
  let r := f.getD i []
  if (read r 0).eval a then 0 else if (read r 1).eval a then 1 else 2

private theorem pick_small (f : CNF Nat) (a : Nat → Bool) (i : Nat) : pick f a i < 3 := by
  dsimp only [pick]
  split
  · decide
  · split <;> decide

private theorem row_at {f : CNF Nat} {r : Clause Nat} {i : Nat} (used : (r,i) ∈ f.zipIdx) :
    f.getD i [] = r := by
  rw [List.getD_eq_getElem?_getD,List.mem_zipIdx_iff_getElem?.mp used]
  rfl

private theorem pick_true {f : CNF Nat} {r : Clause Nat} {i : Nat} (used : (r,i) ∈ f.zipIdx)
    (width : r.length = 3) {a : Nat → Bool} (model : r.eval a = true) :
    (read r (pick f a i)).eval a = true := by
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z : Lit, r = [x,y,z] := by
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rs⟩⟩⟩⟩ <;> simp at width
    exact ⟨x,y,z,rfl⟩
  unfold pick
  rw [row_at used]
  cases hx : x.eval a <;> cases hy : y.eval a <;>
    simp [read,Clause.eval_cons,Clause.eval_nil,hx,hy] at model ⊢
  exact model

private def liftPlan (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v%4 = 3 then a (v/4)
  else if v%4 = 0 then !a ((v-4)/4)
  else if v%4 = 1 then decide (pick f a (((v-5)/4)/3) = ((v-5)/4)%3)
  else
    let i := ((v-6)/4)/3
    let j := ((v-6)/4)%3
    !(decide (pick f a i = j) || !(read (f.getD i []) j).eval a)

private theorem lift_original (f : CNF Nat) (a : Nat → Bool) (v : Nat) (b : Bool) :
    liftPlan f a (original v b) = (if b then a v else !a v) := by
  cases b
  · have div : (original v false-4)/4 = v := by simp [original]
    have rem : original v false % 4 = 0 := by simp [original]
    simp [liftPlan,div,rem]
  · have div : original v true /4 = v := by unfold original; simp; omega
    have rem : original v true % 4 = 3 := by simp [original]
    simp [liftPlan,div,rem]

private theorem lift_take (f : CNF Nat) (a : Nat → Bool) (i : Nat) {j : Nat} (bound : j < 3) :
    liftPlan f a (take i j) = decide (pick f a i = j) := by
  have rem : take i j % 4 = 1 := by unfold take; omega
  have div : (take i j-5)/4 = 3*i+j := by unfold take; omega
  have idx : (3*i+j)/3 = i := by omega
  have localIndex : (3*i+j)%3 = j := by omega
  simp [liftPlan,rem,div,idx,localIndex]

private theorem lift_spare (f : CNF Nat) (a : Nat → Bool) (i : Nat) {j : Nat} (bound : j < 3) :
    liftPlan f a (spare i j) = !(decide (pick f a i = j) || !(read (f.getD i []) j).eval a) := by
  have rem : spare i j % 4 = 2 := by unfold spare; omega
  have div : (spare i j-6)/4 = 3*i+j := by unfold spare; omega
  have idx : (3*i+j)/3 = i := by omega
  have localIndex : (3*i+j)%3 = j := by omega
  simp [liftPlan,rem,div,idx,localIndex]

private theorem lift_opposite (f : CNF Nat) (a : Nat → Bool) (l : Lit) :
    liftPlan f a (oppositeName l) = !l.eval a := by
  rcases l with ⟨v,b⟩
  rw [oppositeName,lift_original]
  cases b <;> cases ha : a v <;> simp [Literal.eval,ha]

theorem encode_exact {f : CNF Nat} (shape : ∀ r ∈ f, r.length = 3) :
    (∃ a, Valid (encode f) a) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,valid⟩
    obtain ⟨vars,blocks⟩ := (encode_conditions f a).mp valid
    let source (v : Nat) := a (original v true)
    refine ⟨source,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨i,ix⟩ := List.mem_iff_getElem?.mp used
    have listed : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr ix
    have ⟨selected,chosen,yes,_⟩ := (blocks (r,i) listed).1
    obtain ⟨j,bound,same⟩ := (take_mem i selected).mp chosen
    have litSeen := read_mem (shape r used) bound
    let l := read r j
    have lListed : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,litSeen⟩)
    have oppositeOff : a (oppositeName l) = false :=
      never_both (take_original i j l.1 (!l.2)) ((blocks (r,i) listed).2 j bound) (same ▸ yes)
    have pair := (pair_values (original_pair l.1) a).mp (vars l.1 lListed)
    have op : a (oppositeName l) = !l.eval source := by
      rcases l with ⟨v,b⟩
      cases b <;> cases hv : a (original v true) <;>
        simp [oppositeName,Literal.eval,source,hv,pair]
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,litSeen,by
      have t : (!l.eval source) = false := op.symm.trans oppositeOff
      have isTrue : l.eval source = true := by simpa using t
      simpa [Literal.eval] using isTrue⟩
  · rintro ⟨a,model⟩
    let lifted := liftPlan f a
    refine ⟨lifted,(encode_conditions f lifted).mpr ⟨?_,?_⟩⟩
    · intro v _
      apply (pair_values (original_pair v) lifted).mpr
      simp [lifted,lift_original]
    · rintro ⟨r,i⟩ used
      have row := List.fst_mem_of_mem_zipIdx used
      have chosen := pick_true used (shape r row) ((CNF.eval_eq_true_iff ..).mp model r row)
      have small := pick_small f a i
      constructor
      · refine ⟨take i (pick f a i),(take_mem _ _).mpr ⟨_,small,rfl⟩,?_,?_⟩
        · simp [lifted,lift_take f a i small]
        · intro v hv yes
          obtain ⟨j,below,rfl⟩ := (take_mem i v).mp hv
          have same : pick f a i = j := of_decide_eq_true ((lift_take f a i below).symm.trans yes)
          rw [same]
      · intro j below
        apply slack_exact
        · rintro ⟨picked,wrong⟩
          have same : pick f a i = j := of_decide_eq_true ((lift_take f a i below).symm.trans picked)
          have hits : (read r j).eval a = true := same ▸ chosen
          simp [lifted,lift_opposite,hits] at wrong
        · change liftPlan f a (spare i j) =
            !(liftPlan f a (take i j) || liftPlan f a (oppositeName (read r j)))
          rw [lift_spare f a i below,lift_take f a i below,lift_opposite,row_at used]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Selection.PurePlans

import ResidualUnitBankAdaptiveSharedGateMajorityPocketPairCofactorNative
import ResidualPairEraseSemanticHardnessNative

/-! The already-satisfiable guarded splitter preserves an arbitrary exact-three
formula in one cofactor, while the local binary tests see no obstruction. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Promise

open Cslib.Logic.PL Cslib.Complexity
open PairEraseSemantic (home wire lift read guarded guarded_at_zero guarded_sat_when_on)
open Shortening (Lit Binary)

set_option maxHeartbeats 950000

abbrev Site := Clause Nat × Nat

def target : Pair := ((0,true),(2,true))
def anchor : Clause Nat := [(0,true),(2,true),(1,true)]
def plant (f : CNF Nat) : CNF Nat := anchor :: guarded f

def left (p : Site) : Clause Nat := [lift (read p.1 0),(wire p.2,true)]
def right (p : Site) : Clause Nat := [(wire p.2,false),lift (read p.1 1),lift (read p.1 2)]
def body (f : CNF Nat) : CNF Nat := f.zipIdx.flatMap fun p => [left p,right p]
def base (f : CNF Nat) : CNF Nat := f.zipIdx.map left
def pad (keep : Bool) (f : CNF Nat) : CNF Nat := if keep then [[(1,true)]] ++ f else f

private theorem home_high (v : Nat) : 4 ≤ home v := by unfold home; omega
private theorem wire_high (i : Nat) : 3 ≤ wire i := by unfold wire; omega
private theorem wire_home (i v : Nat) : wire i ≠ home v := by unfold wire home; omega
private theorem wire_injective : Function.Injective wire := by intro i j equal; unfold wire at equal; omega
private theorem home_injective : Function.Injective home := by intro i j equal; unfold home at equal; omega

private theorem pack_no_low (p : Site) (v : Nat) (small : v < 2) : v ∉ (PairEraseSemantic.pack p).vars := by
  intro used
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  simp only [PairEraseSemantic.pack,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · simp only [lift,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
    have h := home_high (read p.1 0).1
    have w := wire_high p.2
    rcases hb with hit | hit | hit <;> omega
  · simp only [lift,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
    have h := home_high (read p.1 1).1
    have k := home_high (read p.1 2).1
    have w := wire_high p.2
    rcases hb with hit | hit | hit <;> omega

private theorem guarded_no_low (f : CNF Nat) (v : Nat) (small : v < 2) : v ∉ (guarded f).vars := by
  intro used
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
  obtain ⟨p,_,has⟩ := List.mem_flatMap.mp hr
  exact pack_no_low p v small (CNF.mem_vars.mpr ⟨r,has,b,hb⟩)

private theorem restrict_append (f g : CNF Nat) (v : Nat) (b : Bool) :
    (f ++ g).restrict v b = f.restrict v b ++ g.restrict v b := by
  simp [CNF.restrict,List.filter_append,List.map_append]

private theorem restrict_pack (p : Site) : (PairEraseSemantic.pack p).restrict 2 false = [left p,right p] := by
  have homes (v : Nat) : home v ≠ 2 := by have h := home_high v; omega
  have aux : wire p.2 ≠ 2 := by have h := wire_high p.2; omega
  have away (v : Nat) : 2 ≠ home v := (homes v).symm
  simp [CNF.restrict,PairEraseSemantic.pack,left,right,lift,homes,away,aux,Ne.symm aux]

theorem restrict_guarded (f : CNF Nat) : (guarded f).restrict 2 false = body f := by
  unfold guarded body
  induction f.zipIdx with
  | nil => rfl
  | cons p ps ih => simp only [List.flatMap_cons,restrict_append,restrict_pack,ih]

theorem cofactor_eq (f : CNF Nat) : cofactor (plant f) target = pad true (body f) := by
  change (plant f).restrictList [(0,false),(2,false)] = _
  change CNF.restrictList ([anchor] ++ guarded f) [(0,false),(2,false)] = _
  rw [CNF.restrictList_cons,CNF.restrictList_cons,CNF.restrictList_nil,restrict_append,
    CNF.restrict_eq_self_of_notMem_vars (guarded_no_low f 0 (by decide)),restrict_append,restrict_guarded]
  rfl

theorem plant_shape {f : CNF Nat} (well : f.IsExactThreeDistinct) : (plant f).IsExactThreeDistinct := by
  intro r used
  rcases List.mem_cons.mp used with rfl | rest
  · decide
  · exact PairEraseSemantic.raw_width well r (List.mem_append_right _ rest)

theorem plant_sat (f : CNF Nat) : (plant f).Satisfiable := by
  refine ⟨fun v => v == 2,?_⟩
  simp [plant,anchor,CNF.eval_cons,Clause.eval_cons,Literal.eval,guarded_sat_when_on]

theorem plant_count (f : CNF Nat) : (plant f).length = 2*f.length+1 := by
  have old := PairEraseSemantic.raw_count f
  simp [PairEraseSemantic.raw,PairEraseSemantic.localBlock] at old
  simp only [plant,List.length_cons]
  omega

theorem cofactor_projects {f : CNF Nat} (well : f.IsExactThreeDistinct) (a : Nat → Bool) :
    (∃ b, b ∘ home = a ∧ (cofactor (plant f) target).eval b = true) ↔ f.eval a = true := by
  rw [cofactor_eq]
  constructor
  · rintro ⟨b,visible,yes⟩
    have bBody : (body f).eval b = true := by
      exact (Bool.and_eq_true_iff.mp (show (Clause.eval b [(1,true)] && (body f).eval b) = true from yes)).2
    let b' := Function.update b 2 false
    have same : b' ∘ home = a := by
      funext v
      have apart : home v ≠ 2 := by have h := home_high v; omega
      exact (Function.update_of_ne apart _ _).trans (congrFun visible v)
    have bModel : (guarded f).eval b' = true := ((CNF.eval_restrict ..).symm.trans
      (congrArg (fun g : CNF Nat => g.eval b) (restrict_guarded f))).trans bBody
    exact (guarded_at_zero well a).mp ⟨b',by simp [b'],same,bModel⟩
  · intro good
    obtain ⟨b,off,visible,valid⟩ := (guarded_at_zero well a).mpr good
    let b' := Function.update b 1 true
    have same : b' ∘ home = a := by
      funext v
      have apart : home v ≠ 1 := by have h := home_high v; omega
      exact (Function.update_of_ne apart _ _).trans (congrFun visible v)
    have keep : (guarded f).eval (Function.update b' 2 false) = (guarded f).eval b := by
      apply CNF.eval_congr
      intro v live
      have apart : v ≠ 1 := fun h => guarded_no_low f 1 (by decide) (h ▸ live)
      by_cases eq : v = 2
      · subst v
        simp [off]
      · simp [b',Function.update_of_ne eq,Function.update_of_ne apart]
    have bBody : (body f).eval b' = true := by rw [← restrict_guarded,CNF.eval_restrict,keep,valid]
    exact ⟨b',same,by simp [pad,CNF.eval_cons,Clause.eval_cons,Literal.eval,b',bBody]⟩

theorem cofactor_sat_iff {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    (cofactor (plant f) target).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,good⟩
    exact ⟨b ∘ home,(cofactor_projects well _).mp ⟨b,rfl,good⟩⟩
  · rintro ⟨a,good⟩
    obtain ⟨b,_,model⟩ := (cofactor_projects well a).mpr good
    exact ⟨b,model⟩

theorem binary_rows (keep : Bool) (f : CNF Nat) :
    CrossDenials.smallRows (pad keep (body f)) = pad keep (base f) := by
  have take (ps : List Site) : CrossDenials.smallRows (ps.flatMap fun p => [left p,right p]) = ps.map left := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      change CrossDenials.smallRows ([left p,right p] ++ ps.flatMap (fun p => [left p,right p])) = left p :: ps.map left
      simp only [CrossDenials.smallRows] at ih ⊢
      rw [List.filter_append,ih]
      rfl
  cases keep
  · exact take f.zipIdx
  · change ([[ (1,true) ]] ++ body f).filter (fun r => decide (r.length ≤ 2)) = [[(1,true)]] ++ base f
    rw [List.filter_append,show (body f).filter _ = base f from take f.zipIdx]
    rfl

private def trial (i : Nat) (a : Nat → Bool) (bit : Bool) (v : Nat) : Bool :=
  if v = wire i then bit else if v % 2 = 0 then a ((v-4)/2) else true

private theorem trial_home (i : Nat) (a : Nat → Bool) (bit : Bool) (v : Nat) :
    trial i a bit (home v) = a v := by
  have parity : home v % 2 = 0 := by unfold home; omega
  have address : (home v-4)/2 = v := by unfold home; omega
  simp [trial,(wire_home i v).symm,parity,address]

private theorem trial_wire (i j : Nat) (a : Nat → Bool) (bit : Bool) :
    trial i a bit (wire j) = if j = i then bit else true := by
  by_cases same : j = i
  · subst j
    simp [trial]
  · have parity : wire j % 2 ≠ 0 := by unfold wire; omega
    simp [trial,wire_injective.ne same,parity,same]

private theorem trial_one (i : Nat) (a : Nat → Bool) (bit : Bool) : trial i a bit 1 = true := by
  have away : 1 ≠ wire i := by have h := wire_high i; omega
  simp [trial,away]

private theorem trial_base (keep : Bool) {f : CNF Nat} {p : Site} (used : p ∈ f.zipIdx)
    (a : Nat → Bool) (bit : Bool) (first : (read p.1 0).eval a = true) :
    (pad keep (base f)).eval (trial p.2 a bit) = true := by
  have all : (base f).eval (trial p.2 a bit) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨⟨s,j⟩,hs,rfl⟩ := List.mem_map.mp hr
    by_cases same : j = p.2
    · subst j
      have origin : s = p.1 := Option.some.inj
        ((List.mk_mem_zipIdx_iff_getElem?.mp hs).symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp used))
      subst s
      have on : a (read p.1 0).1 = (read p.1 0).2 := by simpa [Literal.eval] using first
      simp [left,lift,Clause.eval_cons,Literal.eval,trial_home,on]
    · simp [left,Clause.eval_cons,Literal.eval,trial_wire,same]
  cases keep
  · exact all
  · simp [pad,CNF.eval_cons,Clause.eval_cons,Literal.eval,trial_one,all]

theorem full_pattern (keep : Bool) {f : CNF Nat} (well : f.IsExactThreeDistinct) {p : Site} (used : p ∈ f.zipIdx)
    (b x y : Bool) : ∃ a : Nat → Bool, (pad keep (base f)).eval a = true ∧
      a (wire p.2) = b ∧ a (home (read p.1 1).1) = x ∧ a (home (read p.1 2).1) = y := by
  obtain ⟨r,i⟩ := p
  obtain ⟨l,m,n,rfl,lm,ln,mn⟩ := Clause.isExactThreeDistinct_iff.mp (well r (List.fst_mem_of_mem_zipIdx used))
  let a v := if v = l.1 then l.2 else if v = m.1 then x else y
  refine ⟨trial i a b,trial_base keep used a b ?_,?_,?_,?_⟩
  · change l.eval a = true
    simp [a,Literal.eval]
  · simp [trial_wire]
  · change trial i a b (home m.1) = x
    simp [trial_home,a,lm.symm]
  · change trial i a b (home n.1) = y
    simp [trial_home,a,ln.symm,mn.symm]

private theorem row_fixed (keep : Bool) {f : CNF Nat} (well : f.IsExactThreeDistinct) {p : Site}
    (used : p ∈ f.zipIdx) : Shortening.cut (pad keep (base f)) (right p) = right p := by
  let board := pad keep (base f)
  have small : Binary board := by
    change Binary (pad keep (base f))
    rw [← binary_rows keep f]
    exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  let x : Lit := (wire p.2,false)
  let y := lift (read p.1 1)
  let z := lift (read p.1 2)
  have xy : Shortening.single board x y z = true := by
    obtain ⟨a,ok,b,u,v⟩ := full_pattern keep well used true (!y.2) z.2
    apply (Shortening.single_iff small x y z).mpr
    exact ⟨a,ok,by simp [x,Literal.eval,b],by simp [Literal.eval,show a y.1 = !y.2 from u],
      by simp [Literal.eval,show a z.1 = z.2 from v]⟩
  have xz : Shortening.single board x z y = true := by
    obtain ⟨a,ok,b,u,v⟩ := full_pattern keep well used true y.2 (!z.2)
    apply (Shortening.single_iff small x z y).mpr
    exact ⟨a,ok,by simp [x,Literal.eval,b],by simp [Literal.eval,show a z.1 = !z.2 from v],
      by simp [Literal.eval,show a y.1 = y.2 from u]⟩
  have yz : Shortening.single board y z x = true := by
    obtain ⟨a,ok,b,u,v⟩ := full_pattern keep well used false (!y.2) (!z.2)
    apply (Shortening.single_iff small y z x).mpr
    exact ⟨a,ok,by simp [Literal.eval,show a y.1 = !y.2 from u],by simp [Literal.eval,show a z.1 = !z.2 from v],
      by simp [x,Literal.eval,b]⟩
  change Shortening.cut board [x,y,z] = [x,y,z]
  simp only [Shortening.cut,xy,xz,yz,ite_true]

theorem body_fixed (keep : Bool) {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    Shortening.step (pad keep (body f)) = pad keep (body f) := by
  unfold Shortening.step
  rw [binary_rows]
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro r hr
  have casesRow : r = [(1,true)] ∨ r ∈ body f := by
    cases keep
    · exact .inr hr
    · simpa [pad] using hr
  rcases casesRow with rfl | listed
  · exact Shortening.cut_keeps_short _ (by decide)
  · obtain ⟨p,hp,atRow⟩ := List.mem_flatMap.mp listed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atRow
    rcases atRow with rfl | rfl
    · exact Shortening.cut_keeps_short _ (by simp [left])
    · exact row_fixed keep well hp

theorem cofactor_fixed {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    Shortening.step (cofactor (plant f) target) = cofactor (plant f) target := by
  rw [cofactor_eq]
  exact body_fixed true well

theorem binary_satisfiable (keep : Bool) (f : CNF Nat) : (pad keep (base f)).Satisfiable := by
  have yes : (base f).eval (fun _ => true) = true := (CNF.eval_eq_true_iff ..).mpr fun r hr => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    simp [left,Clause.eval_cons,Literal.eval]
  refine ⟨fun _ => true,?_⟩
  cases keep <;> simp [pad,CNF.eval_cons,Clause.eval_cons,Literal.eval,yes]

theorem cofactor_query_misses {f : CNF Nat} (well : f.IsExactThreeDistinct) : rejects (plant f) target = false := by
  unfold rejects core
  rw [Shortening.close,Function.iterate_fixed (cofactor_fixed well),cofactor_eq,binary_rows]
  have small : Binary (pad true (base f)) := by
    rw [← binary_rows true f]
    exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  exact congrArg Bool.not ((TwoSAT.solve_eq_true_iff _).mpr ⟨small,binary_satisfiable true f⟩)

theorem unit_propagation_removes_anchor_only (f : CNF Nat) :
    (cofactor (plant f) target).unitPropagate = body f := by
  have away : 1 ∉ (body f).vars := by
    intro used
    rw [← restrict_guarded] at used
    have original := Finset.mem_of_mem_erase (CNF.vars_restrict_subset (List.mem_toFinset.mpr used))
    exact guarded_no_low f 1 (by decide) (List.mem_toFinset.mp original)
  have keep := CNF.restrict_eq_self_of_notMem_vars (b := true) away
  have noUnit : (body f).findUnit? = none := (CNF.findUnit?_eq_none_iff).mpr fun r hr => by
    obtain ⟨p,_,row⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl | rfl <;> simp [left,right]
  have idle (k : Nat) : CNF.unitPropagateWithTrailAux k (body f) = ([],body f) := by
    cases k with
    | zero => rfl
    | succ k => simp [CNF.unitPropagateWithTrailAux,noUnit]
  rw [cofactor_eq]
  change (CNF.unitPropagateWithTrailAux ((body f).length+1) ([(1,true)] :: body f)).2 = body f
  have unit : CNF.findUnit? ([(1,true)] :: body f) = some (1,true) := rfl
  rw [CNF.unitPropagateWithTrailAux,unit]
  change (CNF.unitPropagateWithTrailAux (body f).length (CNF.restrict ([(1,true)] :: body f) 1 true)).2 = body f
  have removed : CNF.restrict ([(1,true)] :: body f) 1 true = body f := by
    have pref : CNF.restrict ([[(1,true)]] : CNF Nat) 1 true = [] := rfl
    change CNF.restrict ([[(1,true)]] ++ body f) 1 true = body f
    rw [restrict_append,pref,keep,List.nil_append]
  rw [removed,idle]

theorem propagated_cofactor_fixed {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    Shortening.step (cofactor (plant f) target).unitPropagate = (cofactor (plant f) target).unitPropagate := by
  rw [unit_propagation_removes_anchor_only]
  exact body_fixed false well

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Promise

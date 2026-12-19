import ResidualTwoPinChoiceCompletion

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

abbrev Axis := Fin 3

abbrev Position := Axis × Slot

local instance : Nonempty Position := ⟨(0,.left)⟩

def axes : List Axis := [0,1,2]

def sides (b : Bool) : Slot := if b then .right else .left

def switchRow (x y z : Bool) : Clause Position :=
  [((0,sides x),true),((1,sides y),true),((2,sides z),true)]

def switches : CNF Position :=
  [false,true].flatMap fun x => [false,true].flatMap fun y => [false,true].map (switchRow x y)

def location (i : Axis) (s : Slot) : Position := (i,s)

def network (f : CNF Nat) : CNF Position :=
  switches ++ axes.flatMap fun i => (localRows f).relabel (location i)

private theorem all_axes (i : Axis) : i ∈ axes := by fin_cases i <;> decide

private theorem switch_mem (x y z : Bool) : switchRow x y z ∈ switches := by
  cases x <;> cases y <;> cases z <;> decide

theorem activation_exact (a : Position → Bool) : switches.eval a = true ↔
    ∃ i : Axis, a (i,.left) = true ∧ a (i,.right) = true := by
  constructor
  · intro accepted
    by_contra absent
    have miss (i : Axis) : ∃ b, a (i,sides b) = false := by
      cases l : a (i,.left)
      · exact ⟨false,l⟩
      · have r : a (i,.right) = false := Bool.eq_false_iff.mpr fun yes => absent ⟨i,l,yes⟩
        exact ⟨true,r⟩
    obtain ⟨x,hx⟩ := miss 0
    obtain ⟨y,hy⟩ := miss 1
    obtain ⟨z,hz⟩ := miss 2
    have one := (CNF.eval_eq_true_iff ..).mp accepted _ (switch_mem x y z)
    simp [switchRow,Clause.eval_cons,Literal.eval,hx,hy,hz] at one
  · rintro ⟨i,yesL,yesR⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨x,_,xy⟩ := List.mem_flatMap.mp used
    obtain ⟨y,_,xyz⟩ := List.mem_flatMap.mp xy
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp xyz
    have on (b : Bool) : a (i,sides b) = true := by cases b <;> assumption
    apply (Clause.eval_eq_true_iff ..).mpr
    fin_cases i
    · exact ⟨_,List.mem_cons_self,on x⟩
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,on y⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),on z⟩

theorem network_eval (f : CNF Nat) (a : Position → Bool) : (network f).eval a = true ↔
    (∃ i : Axis,a (i,.left) = true ∧ a (i,.right) = true) ∧
      ∀ i : Axis, (localRows f).eval (fun s => a (i,s)) = true := by
  rw [network,CNF.eval_append,Bool.and_eq_true,activation_exact]
  constructor
  · rintro ⟨go,body⟩
    refine ⟨go,fun i => ?_⟩
    have good : ((localRows f).relabel (location i)).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r used =>
        (CNF.eval_eq_true_iff ..).mp body _ (List.mem_flatMap.mpr ⟨i,all_axes i,used⟩)
    simpa only [CNF.eval_relabel,location,Function.comp_def] using good
  · rintro ⟨go,body⟩
    refine ⟨go,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp used
    have good : ((localRows f).relabel (location i)).eval a = true := by
      simpa only [CNF.eval_relabel,location,Function.comp_def] using body i
    exact (CNF.eval_eq_true_iff ..).mp good _ inside

theorem network_model_source {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {a : Position → Bool} (model : (network f).eval a = true) : f.Satisfiable := by
  obtain ⟨⟨i,left,right⟩,body⟩ := (network_eval f a).mp model
  let m : Slot → Bool := fun s => a (i,s)
  have on : (localRows f).eval m = true := body i
  have controls : localAssignment true true (fun n => m (.orig n))
      (fun k => m (.head k)) (fun k => m (.tail k)) = m := by
    have ml : m .left = true := left
    have mr : m .right = true := right
    simpa only [ml,mr] using (evaluate_endpoint m).symm
  exact ⟨_,active_local_exact shape (controls.symm ▸ on)⟩

theorem network_two_pin_extension {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (sat : f.Satisfiable) (a : Position → Bool) (u v : Position) :
    ∃ m : Position → Bool, (network f).eval m = true ∧ m u = a u ∧ m v = a v := by
  classical
  have spare : ∀ x y : Axis, ∃ i : Axis, x ≠ i ∧ y ≠ i := by decide
  obtain ⟨i,iu,iv⟩ := spare u.1 v.1
  let req (j : Axis) : Finset Slot :=
    (if u.1 = j then {u.2} else ∅) ∪ (if v.1 = j then {v.2} else ∅)
  have req_exact (j : Axis) (s : Slot) :
      s ∈ req j ↔ (u.1 = j ∧ s = u.2) ∨ (v.1 = j ∧ s = v.2) := by
    by_cases hu : u.1 = j <;> by_cases hv : v.1 = j <;> simp [req,hu,hv]
  have perAxis (j : Axis) : ∃ m : Slot → Bool,
      (localRows f).eval m = true ∧ (∀ s ∈ req j, m s = a (j,s)) ∧
        (j = i → m .left = true ∧ m .right = true) := by
    by_cases eq : j = i
    · subst j
      obtain ⟨x,satisfied⟩ := sat
      obtain ⟨m,good,left,right⟩ := active_local_model shape satisfied
      refine ⟨m,good,fun s atReq => ?_,fun _ => ⟨left,right⟩⟩
      simp [req,iu,iv] at atReq
    · have subset : req j ⊆ ({u.2,v.2} : Finset Slot) := by
        intro s used
        rcases (req_exact j s).mp used with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
      have cap := (Finset.card_le_card subset).trans Finset.card_le_two
      obtain ⟨m,good,kept⟩ := local_two_pin_extension shape sat (req j) cap (fun s => a (j,s))
      exact ⟨m,good,kept,fun h => (eq h).elim⟩
  choose m good agree selected using perAxis
  let w (s : Position) : Bool := m s.1 s.2
  have model : (network f).eval w = true :=
    (network_eval f w).mpr ⟨⟨i,(selected i rfl).1,(selected i rfl).2⟩,good⟩
  exact ⟨w,model,agree _ _ ((req_exact _ _).mpr (.inl ⟨rfl,rfl⟩)),
    agree _ _ ((req_exact _ _).mpr (.inr ⟨rfl,rfl⟩))⟩

def code : Slot → Nat
  | .left => 0
  | .right => 1
  | .orig v => 3*v+2
  | .head i => 3*i+3
  | .tail i => 3*i+4

def visit (p : Position) : Nat := 3*code p.2+p.1.val

theorem code_inj : Function.Injective code := by
  intro x y h
  cases x <;> cases y <;> simp only [code] at h <;>
    first | rfl | omega | (congr 1; omega)

theorem visit_inj : Function.Injective visit := by
  intro x y h
  obtain ⟨a,s⟩ := x
  obtain ⟨b,t⟩ := y
  have ha := a.isLt
  have hb := b.isLt
  change 3*code s+a.val = 3*code t+b.val at h
  have sameAxis : a.val = b.val := by omega
  have sameSlot : code s = code t := by omega
  exact Prod.ext (Fin.ext sameAxis) (code_inj sameSlot)

def encoded (f : CNF Nat) : CNF Nat := (network f).relabel visit

theorem encoded_pair_extends {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    PairExtends (encoded f) ↔ f.Satisfiable := by
  constructor
  · intro cover
    obtain ⟨m,accepted,_,_⟩ := cover (fun _ => false) 0 0
    apply network_model_source shape (a := m ∘ visit)
    simpa only [encoded,CNF.eval_relabel] using accepted
  · intro sat a u v
    classical
    let inv := Function.invFun visit
    obtain ⟨w,good,hu,hv⟩ := network_two_pin_extension shape sat (a ∘ visit) (inv u) (inv v)
    let lifted := Function.extend visit w a
    have leftInverse : Function.LeftInverse inv visit := Function.leftInverse_invFun visit_inj
    have same : lifted ∘ visit = w := funext fun p => visit_inj.extend_apply _ _ _
    have processed : (encoded f).eval lifted = true := by
      rw [encoded,CNF.eval_relabel,same]
      exact good
    have fixed (n : Nat) (matchBit : w (inv n) = a (visit (inv n))) : lifted n = a n := by
      by_cases inRange : n ∈ Set.range visit
      · obtain ⟨p,rfl⟩ := inRange
        rw [leftInverse p] at matchBit
        exact congrFun same p |>.trans matchBit
      · exact Function.extend_apply' _ _ _ inRange
    exact ⟨lifted,processed,fixed u hu,fixed v hv⟩

theorem encoded_sat {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (encoded f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨m,good⟩
    apply network_model_source shape (a := m ∘ visit)
    simpa only [encoded,CNF.eval_relabel] using good
  · intro yes
    obtain ⟨a,good,_,_⟩ := (encoded_pair_extends shape).mpr yes (fun _ => false) 0 0
    exact ⟨a,good⟩

theorem encoded_width (f : CNF Nat) : ∀ r ∈ encoded f,r.length = 3 := by
  intro r good
  obtain ⟨s,old,rfl⟩ := List.mem_map.mp good
  rw [Clause.length_relabel]
  rcases List.mem_append.mp old with control | body
  · obtain ⟨x,_,mid⟩ := List.mem_flatMap.mp control
    obtain ⟨y,_,last⟩ := List.mem_flatMap.mp mid
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp last
    rfl
  · obtain ⟨i,_,used⟩ := List.mem_flatMap.mp body
    obtain ⟨g,inLocal,rfl⟩ := List.mem_map.mp used
    rw [Clause.length_relabel]
    obtain ⟨p,_,found⟩ := List.mem_flatMap.mp inLocal
    simp only [gadget,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl | rfl <;> rfl

private theorem relabel_names_nodup {V W : Type} {r : Clause V}
    (unique : (r.map Prod.fst).Nodup) {g : V → W} (injective : Function.Injective g) :
    ((r.relabel g).map Prod.fst).Nodup := by
  have same : (r.relabel g).map Prod.fst = (r.map Prod.fst).map g := by
    unfold Clause.relabel
    simp only [List.map_map]
    rfl
  rw [same]
  exact unique.map injective

theorem encoded_exact_three {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (encoded f).IsExactThreeDistinct := by
  intro r used
  refine ⟨encoded_width f r used,?_⟩
  obtain ⟨s,old,rfl⟩ := List.mem_map.mp used
  apply relabel_names_nodup _ visit_inj
  rcases List.mem_append.mp old with ctrl | copy
  · obtain ⟨x,_,mid⟩ := List.mem_flatMap.mp ctrl
    obtain ⟨y,_,last⟩ := List.mem_flatMap.mp mid
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp last
    cases x <;> cases y <;> cases z <;> decide
  · obtain ⟨i,_,whereSeen⟩ := List.mem_flatMap.mp copy
    obtain ⟨g,inLocal,rfl⟩ := List.mem_map.mp whereSeen
    apply relabel_names_nodup _ (fun _ _ eq => congrArg Prod.snd eq)
    obtain ⟨p,inSource,found⟩ := List.mem_flatMap.mp inLocal
    have carry : ∀ q ∈ f.zipIdx,q.1 ∈ f :=
      List.forall_mem_zipIdx'.mpr (fun _ hi => List.getElem_mem hi)
    have neq := suffix_distinct (shape p.1 (carry p inSource))
    simp only [gadget,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl | rfl <;> simp [wire,neq]

theorem positive_automatic_residual {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (sat : f.Satisfiable) : compactAt (raw (encoded f)) = some (compile (encoded f)) :=
  automatic_residual_fixed ((encoded_pair_extends shape).mpr sat)

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin

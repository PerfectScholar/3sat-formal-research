import ResidualTwoPinChoiceRecoveryNative

/-! The numbered activation construction can carry a different source on
each axis. Satisfiability is an OR of the sources; two-pin extension is an
AND. The distinction matters when recovering the sources from the image. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8500
set_option maxHeartbeats 2450000

abbrev Sources := CNF Nat × (CNF Nat × CNF Nat)
local instance : Nonempty Position := ⟨(0,.left)⟩

def source (f : Sources) (i : Axis) : CNF Nat :=
  if i = 0 then f.1 else if i = 1 then f.2.1 else f.2.2

def shaped (f : Sources) : Prop := ∀ i, (source f i).IsExactThreeDistinct

def network (f : Sources) : CNF Position :=
  switches ++ axes.flatMap fun i => (localRows (source f i)).relabel (location i)

def compile (f : Sources) : CNF Nat :=
  switches.relabel visit ++ (numberedCopy 0 f.1 ++ numberedCopy 1 f.2.1 ++ numberedCopy 2 f.2.2)

theorem source_shape_exact (f : Sources) :
    shaped f ↔ f.1.IsExactThreeDistinct ∧ f.2.1.IsExactThreeDistinct ∧ f.2.2.IsExactThreeDistinct := by
  constructor
  · intro ready
    exact ⟨ready 0,ready 1,ready 2⟩
  · rintro ⟨x,y,z⟩ i
    fin_cases i
    · exact x
    · exact y
    · exact z

private theorem all_axes (i : Axis) : i ∈ axes := by fin_cases i <;> decide

theorem network_exact (f : Sources) (a : Position → Bool) : (network f).eval a = true ↔
    (∃ i : Axis, a (i,.left) = true ∧ a (i,.right) = true) ∧
      ∀ i : Axis, (localRows (source f i)).eval (fun s => a (i,s)) = true := by
  rw [network,CNF.eval_append,Bool.and_eq_true,activation_exact]
  have onAxis (i : Axis) :
      ((localRows (source f i)).relabel (location i)).eval a = true ↔
        (localRows (source f i)).eval (fun s => a (i,s)) = true := by
    rw [CNF.eval_relabel]
    rfl
  apply and_congr_right
  intro _
  constructor
  · intro body i
    apply (onAxis i).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r inCopy
    exact (CNF.eval_eq_true_iff ..).mp body r
      (List.mem_flatMap.mpr ⟨i,all_axes i,inCopy⟩)
  · intro perAxis
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨i,_,inCopy⟩ := List.mem_flatMap.mp used
    exact (CNF.eval_eq_true_iff ..).mp ((onAxis i).mpr (perAxis i)) r inCopy

private theorem emitted (i : Axis) (f : CNF Nat) :
    ((localRows f).relabel (location i)).relabel visit = numberedCopy i f := by
  unfold localRows numberedCopy CNF.relabel
  rw [List.map_flatMap,List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  simp [Clause.relabel,gadget,wire,emit,location,visit,code,slotName,litName]

theorem compile_exact (f : Sources) : compile f = (network f).relabel visit := by
  unfold compile network CNF.relabel
  rw [List.map_append,List.map_flatMap]
  change switches.relabel visit ++ (_ ++ _ ++ _) =
    switches.relabel visit ++ axes.flatMap (fun i =>
      ((localRows (source f i)).relabel (location i)).relabel visit)
  simp [axes,emitted,source,List.append_assoc]

private theorem source_at_active {f : Sources} (shape : shaped f) {a : Position → Bool}
    (model : (network f).eval a = true) {i : Axis}
    (left : a (i,.left) = true) (right : a (i,.right) = true) : (source f i).Satisfiable := by
  let m : Slot → Bool := fun s => a (i,s)
  have fit : (localRows (source f i)).eval m = true := ((network_exact f a).mp model).2 i
  have ls : m .left = true := left
  have rs : m .right = true := right
  have restored : localAssignment true true (fun n => m (.orig n)) (fun k => m (.head k))
      (fun k => m (.tail k)) = m := by
    simpa only [ls,rs] using (evaluate_endpoint m).symm
  exact ⟨_,active_local_exact (shape i) (restored.symm ▸ fit)⟩

private theorem inactive_default (f : CNF Nat) :
    (localRows f).eval (fun _ => false) = true := by
  apply (localRows_eval f _).mpr
  intro i
  have flat : localAssignment false false (fun _ => false) (fun _ => false) (fun _ => false) =
      (fun _ : Slot => false) := by
    funext slot
    cases slot <;> rfl
  rw [← flat]
  exact (gadget_eval ..).mpr ⟨rfl,rfl,rfl⟩

theorem network_sat {f : Sources} (shape : shaped f) :
    (network f).Satisfiable ↔ ∃ i : Axis, (source f i).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨i,left,right⟩ := ((network_exact f a).mp model).1
    exact ⟨i,source_at_active shape model left right⟩
  · rintro ⟨i,x,fit⟩
    obtain ⟨m,good,left,right⟩ := active_local_model (shape i) fit
    let a (p : Position) := if p.1 = i then m p.2 else false
    refine ⟨a,(network_exact f a).mpr ⟨⟨i,by simpa [a] using left,by simpa [a] using right⟩,?_⟩⟩
    intro j
    by_cases same : j = i
    · subst j
      simpa [a] using good
    · simpa [a,same] using inactive_default (source f j)

theorem compile_sat {f : Sources} (shape : shaped f) :
    (compile f).Satisfiable ↔ ∃ i : Axis, (source f i).Satisfiable := by
  rw [compile_exact,← network_sat shape]
  constructor
  · rintro ⟨a,fit⟩
    exact ⟨a ∘ visit,by simpa only [CNF.eval_relabel] using fit⟩
  · rintro ⟨a,fit⟩
    classical
    let m := Function.extend visit a (fun _ => false)
    have same : m ∘ visit = a := by
      funext s
      change Function.extend visit a (fun _ => false) (visit s) = a s
      exact visit_inj.extend_apply _ _ _
    exact ⟨m,by rwa [CNF.eval_relabel,same]⟩

theorem compile_sat_disjunction {f : Sources} (shape : shaped f) :
    (compile f).Satisfiable ↔ f.1.Satisfiable ∨ f.2.1.Satisfiable ∨ f.2.2.Satisfiable := by
  rw [compile_sat shape]
  constructor
  · rintro ⟨i,fit⟩
    fin_cases i
    · exact .inl fit
    · exact .inr (.inl fit)
    · exact .inr (.inr fit)
  · rintro (x | y | z)
    · exact ⟨0,x⟩
    · exact ⟨1,y⟩
    · exact ⟨2,z⟩

private theorem network_all_extend {f : Sources} (shape : shaped f)
    (sat : ∀ i, (source f i).Satisfiable) (a : Position → Bool) (u v : Position) :
    ∃ m : Position → Bool,(network f).eval m = true ∧ m u = a u ∧ m v = a v := by
  classical
  have spare : ∀ x y : Axis, ∃ i : Axis, x ≠ i ∧ y ≠ i := by decide
  obtain ⟨i,iu,iv⟩ := spare u.1 v.1
  let req (j : Axis) : Finset Slot :=
    (if u.1 = j then {u.2} else ∅) ∪ (if v.1 = j then {v.2} else ∅)
  have req_exact (j : Axis) (s : Slot) :
      s ∈ req j ↔ (u.1 = j ∧ s = u.2) ∨ (v.1 = j ∧ s = v.2) := by
    by_cases hu : u.1 = j <;> by_cases hv : v.1 = j <;> simp [req,hu,hv]
  have perAxis (j : Axis) : ∃ m : Slot → Bool,
      (localRows (source f j)).eval m = true ∧ (∀ s ∈ req j, m s = a (j,s)) ∧
        (j = i → m .left = true ∧ m .right = true) := by
    by_cases eq : j = i
    · subst j
      obtain ⟨x,fit⟩ := sat i
      obtain ⟨m,good,left,right⟩ := active_local_model (shape i) fit
      refine ⟨m,good,fun s atReq => ?_,fun _ => ⟨left,right⟩⟩
      simp [req,iu,iv] at atReq
    · have subset : req j ⊆ ({u.2,v.2} : Finset Slot) := by
        intro s used
        rcases (req_exact j s).mp used with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
      have cap := (Finset.card_le_card subset).trans Finset.card_le_two
      obtain ⟨m,good,kept⟩ := local_two_pin_extension (shape j) (sat j) (req j) cap (fun s => a (j,s))
      exact ⟨m,good,kept,fun h => (eq h).elim⟩
  choose m good agree selected using perAxis
  let w (s : Position) : Bool := m s.1 s.2
  have fit := (network_exact f w).mpr ⟨⟨i,(selected i rfl).1,(selected i rfl).2⟩,good⟩
  exact ⟨w,fit,agree _ _ ((req_exact _ _).mpr (.inl ⟨rfl,rfl⟩)),
    agree _ _ ((req_exact _ _).mpr (.inr ⟨rfl,rfl⟩))⟩

theorem compile_pairExtends {f : Sources} (shape : shaped f) :
    PairExtends (compile f) ↔ ∀ i : Axis, (source f i).Satisfiable := by
  rw [compile_exact]
  constructor
  · intro spreads i
    obtain ⟨m,fit,left,right⟩ := spreads (fun _ => true) (visit (i,.left)) (visit (i,.right))
    exact source_at_active shape ((CNF.eval_relabel ..) ▸ fit) left right
  · intro sat a u v
    classical
    let inv := Function.invFun visit
    obtain ⟨w,good,hu,hv⟩ := network_all_extend shape sat (a ∘ visit) (inv u) (inv v)
    let lifted := Function.extend visit w a
    have leftInverse : Function.LeftInverse inv visit := Function.leftInverse_invFun visit_inj
    have same : lifted ∘ visit = w := funext fun p => visit_inj.extend_apply _ _ _
    have processed : ((network f).relabel visit).eval lifted = true := by
      rw [CNF.eval_relabel,same]
      exact good
    have fixed (n : Nat) (matchBit : w (inv n) = a (visit (inv n))) : lifted n = a n := by
      by_cases inRange : n ∈ Set.range visit
      · obtain ⟨p,rfl⟩ := inRange
        rw [leftInverse p] at matchBit
        exact (congrFun same p).trans matchBit
      · exact Function.extend_apply' _ _ _ inRange
    exact ⟨lifted,processed,fixed u hu,fixed v hv⟩

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies

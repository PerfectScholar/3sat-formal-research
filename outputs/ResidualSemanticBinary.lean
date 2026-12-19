import BinaryCoreBarrier
import ResidualCrossingCore

/-! An always-satisfiable width-three instance whose exact binary representability detects UNSAT. -/
namespace CanonicalResidual.SemanticBinary

open BoundaryStates Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open ComputableInPolyTime CrossingCore

private def monitor : Clause Nat := [(0,false),(1,true),(2,true)]

private def gates (ci : Clause Nat × Nat) : CNF Nat :=
  let (c,i) := ci
  [[(0,false),carry (slot c 0),(portName i,true)],
    [(portName i,false),carry (slot c 1),carry (slot c 2)],
    [(portName i,false),(0,true)]]

def guarded (f : CNF Nat) : CNF Nat := monitor :: f.zipIdx.flatMap gates

def native (f : CNF Nat) : CNF Nat := guarded (SupportBlindReduction.reduceThreeSAT f)

private theorem gate_meaning (ci : Clause Nat × Nat) (x : Nat → Bool) :
    (gates ci).eval x = true ↔
      (x 0 = false ∨ Literal.eval x (carry (slot ci.1 0)) = true ∨ x (portName ci.2) = true) ∧
      (x (portName ci.2) = false ∨ Literal.eval x (carry (slot ci.1 1)) = true ∨
        Literal.eval x (carry (slot ci.1 2)) = true) ∧
      (x (portName ci.2) = false ∨ x 0 = true) := by
  rcases ci with ⟨c,i⟩
  simp [gates,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.or_eq_true,Bool.and_eq_true]

private theorem guarded_meaning (f : CNF Nat) (x : Nat → Bool) :
    (guarded f).eval x = true ↔
      (x 0 = false ∨ x 1 = true ∨ x 2 = true) ∧ ∀ ci ∈ f.zipIdx, (gates ci).eval x = true := by
  simp [guarded,monitor,CNF.eval_cons,Clause.eval_cons,Literal.eval,
    Bool.or_eq_true,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff]

theorem inactive_iff (f : CNF Nat) (x : Nat → Bool) (off : x 0 = false) :
    (guarded f).eval x = true ↔ ∀ ci ∈ f.zipIdx, x (portName ci.2) = false := by
  rw [guarded_meaning]
  simp only [off, true_or, true_and, Bool.false_eq_true, or_false, gate_meaning]
  constructor
  · intro h ci used
    exact (h ci used).2
  · intro h ci used
    exact ⟨Or.inl (h ci used),h ci used⟩

theorem zero_model (f : CNF Nat) : (guarded f).eval (fun _ => false) = true :=
  (inactive_iff f _ rfl).mpr (fun _ _ => rfl)

private theorem carry_eval (x : Nat → Bool) (l : Literal Nat) :
    Literal.eval x (carry l) = Literal.eval (x ∘ sourceName) l := by
  rcases l with ⟨v,s⟩
  rfl

private theorem row_value (c : Clause Nat) (shape : c.length = 3) (a : Nat → Bool) :
    c.eval a = (Literal.eval a (slot c 0) || Literal.eval a (slot c 1) ||
      Literal.eval a (slot c 2)) := by
  conv_lhs => rw [triple_slots shape]
  simp [Clause.eval_cons,Clause.eval_nil,Bool.or_assoc]

theorem active_projects {f : CNF Nat} (width : ∀ c ∈ f, c.length = 3) {x : Nat → Bool}
    (on : x 0 = true) (yes : (guarded f).eval x = true) : f.eval (x ∘ sourceName) = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  obtain ⟨i,entry⟩ := List.mem_iff_getElem?.mp hc
  have used : (c,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr entry
  obtain ⟨front,back,_⟩ := (gate_meaning (c,i) x).mp ((guarded_meaning f x).mp yes |>.2 _ used)
  simp only [on,Bool.true_eq_false,false_or,carry_eval] at front back
  simp only [row_value _ (width c hc),Bool.or_assoc,Bool.or_eq_true]
  cases bit : x (portName i)
  · exact Or.inl (by simpa only [bit,Bool.false_eq_true,or_false] using front)
  · exact Or.inr (by simpa only [bit,Bool.true_eq_false,false_or] using back)

private def lifted (f : CNF Nat) (a : Nat → Bool) (u v : Bool) (w : Nat) : Bool :=
  if w = 0 then true
  else if w = 1 then u
  else if w = 2 then v
  else if w % 2 = 0 then a ((w-4)/2)
  else
    let c := f.getD ((w-5)/2) []
    Literal.eval a (slot c 1) || Literal.eval a (slot c 2)

private theorem lifted_source (f : CNF Nat) (a : Nat → Bool) (u v : Bool) :
    lifted f a u v ∘ sourceName = a := by
  funext w
  have n0 : sourceName w ≠ 0 := by unfold sourceName; omega
  have n1 : sourceName w ≠ 1 := by unfold sourceName; omega
  have n2 : sourceName w ≠ 2 := by unfold sourceName; omega
  have parity : sourceName w % 2 = 0 := by unfold sourceName; omega
  have undo : (sourceName w-4)/2 = w := by unfold sourceName; omega
  simp [lifted,n0,n1,n2,parity,undo]

private theorem lifted_port (f : CNF Nat) (a : Nat → Bool) (u v : Bool) {c : Clause Nat} {i : Nat}
    (used : (c,i) ∈ f.zipIdx) :
    lifted f a u v (portName i) = (Literal.eval a (slot c 1) || Literal.eval a (slot c 2)) := by
  have n0 : portName i ≠ 0 := by unfold portName; omega
  have n1 : portName i ≠ 1 := by unfold portName; omega
  have n2 : portName i ≠ 2 := by unfold portName; omega
  have parity : ¬portName i % 2 = 0 := by unfold portName; omega
  have undo : (portName i-5)/2 = i := by unfold portName; omega
  have atIndex := List.mem_zipIdx_iff_getElem?.mp used
  change f[i]? = some c at atIndex
  simp [lifted,n0,n1,n2,parity,undo,List.getD_eq_getElem?_getD,atIndex]

private theorem lifted_model {f : CNF Nat} (width : ∀ c ∈ f, c.length = 3) {a : Nat → Bool}
    (model : f.eval a = true) {u v : Bool} (monitorOn : u = true ∨ v = true) :
    (guarded f).eval (lifted f a u v) = true := by
  refine (guarded_meaning f _).mpr ⟨Or.inr (by simpa [lifted] using monitorOn),?_⟩
  rintro ⟨c,i⟩ used
  have known : c ∈ f := List.mem_iff_getElem?.mpr ⟨i,List.mem_zipIdx_iff_getElem?.mp used⟩
  have row := (CNF.eval_eq_true_iff _ _).mp model c known
  rw [row_value _ (width c known)] at row
  apply (gate_meaning (c,i) _).mpr
  simp only [carry_eval,lifted_source,lifted_port f a u v used]
  have on : lifted f a u v 0 = true := by simp [lifted]
  refine ⟨Or.inr ?_,?_,Or.inr on⟩
  · simpa only [Bool.or_eq_true,or_assoc] using row
  · cases bit : (Literal.eval a (slot c 1) || Literal.eval a (slot c 2))
    · exact Or.inl rfl
    · exact Or.inr (Bool.or_eq_true_iff.mp bit)

theorem majority_iff_unsat (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) :
    MajorityClosed (fun x => (guarded f).eval x = true) ↔ ¬f.Satisfiable := by
  constructor
  · intro closed yes
    obtain ⟨a,model⟩ := yes
    have first := lifted_model width model (u := true) (v := false) (Or.inl rfl)
    have last := lifted_model width model (u := false) (v := true) (Or.inr rfl)
    have combo := closed _ _ _ first last (zero_model f)
    have monitorHolds := (guarded_meaning f _).mp combo |>.1
    have h0 : majority (lifted f a true false 0) (lifted f a false true 0) false = true := rfl
    have h1 : majority (lifted f a true false 1) (lifted f a false true 1) false = false := rfl
    have h2 : majority (lifted f a true false 2) (lifted f a false true 2) false = false := rfl
    simp [h0,h1,h2] at monitorHolds
  · intro no x y z mx my mz
    have off (a : Nat → Bool) (yes : (guarded f).eval a = true) : a 0 = false := by
      cases flag : a 0
      · rfl
      · exact False.elim (no ⟨_,active_projects width flag yes⟩)
    have ax := off x mx
    have ay := off y my
    have az := off z mz
    apply (inactive_iff f _ (by simp [ax,ay,az,BoundaryStates.majority])).mpr
    intro ci used
    simp [(inactive_iff f x ax).mp mx ci used,(inactive_iff f y ay).mp my ci used,
      (inactive_iff f z az).mp mz ci used,BoundaryStates.majority]

theorem guarded_width (f : CNF Nat) : ∀ c ∈ guarded f, c.length ≤ 3 := by
  intro c used
  rcases List.mem_cons.mp used with eq | rest
  · subst c
    decide
  · obtain ⟨⟨r,i⟩,_,row⟩ := List.mem_flatMap.mp rest
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl | rfl | rfl <;> simp

private abbrev encLit := encPair encNat encBool
private abbrev encCl := encList encLit
private abbrev encIndexed := encPair encCl encUnary

@[fun_prop] private theorem carry_poly : ComputableInPolyTime carry encLit encLit := by
  unfold carry sourceName
  fun_prop

@[fun_prop] private theorem port_poly : ComputableInPolyTime portName encUnary encNat := by
  have h : ComputableInPolyTime portName encNat encNat := by unfold portName; fun_prop
  exact h.comp unary_to_binary

@[fun_prop] private theorem slot_poly (j : Nat) : ComputableInPolyTime (fun c => slot c j) encCl encLit := by
  unfold slot
  simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput id' (const j) (0,true))

private theorem gates_poly : ComputableInPolyTime gates encIndexed encCNF := by
  change ComputableInPolyTime (fun (q : Clause Nat × Nat) =>
    [[(0,false),carry (slot q.1 0),(portName q.2,true)],
     [(portName q.2,false),carry (slot q.1 1),carry (slot q.1 2)],
     [(portName q.2,false),(0,true)]]) encIndexed encCNF
  fun_prop

theorem native_poly : ComputableInPolyTime native encCNF encCNF := by
  have indexed : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx) encCNF (encList encIndexed) := zipIdx encCl
  have tail : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx.flatMap gates) encCNF encCNF := by
    change ComputableInPolyTime (fun f : CNF Nat => f.zipIdx.flatMap gates) encCNF (encList encCl)
    simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
      (flatten encCl).comp ((ComputableInPolyTime.map gates_poly).comp indexed)
  have all : ComputableInPolyTime guarded encCNF encCNF := cons' (const monitor) tail
  exact all.comp SupportBlindReduction.reduceThreeSAT_poly

def KnownModelMajority : Set (CNF Nat) :=
  {f | (∀ c ∈ f, c.length ≤ 3) ∧ f.eval (fun _ => false) = true ∧
    MajorityClosed (fun a => f.eval a = true)}

private theorem normalized_sat (f : CNF Nat) :
    (SupportBlindReduction.reduceThreeSAT f).Satisfiable ↔ f ∈ ThreeSAT := by
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  exact ⟨fun yes => (SupportBlindReduction.reduceThreeSAT_correct f).mpr ⟨shape,yes⟩,
    fun yes => ((SupportBlindReduction.reduceThreeSAT_correct f).mp yes).2⟩

theorem native_iff (f : CNF Nat) : native f ∈ KnownModelMajority ↔ f ∉ ThreeSAT := by
  let g := SupportBlindReduction.reduceThreeSAT f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have sat := normalized_sat f
  have close := majority_iff_unsat g (fun c hc => (shape.1 c hc).1)
  exact ⟨fun yes => fun model => close.mp yes.2.2 (sat.mpr model),
    fun no => ⟨guarded_width g,zero_model g,close.mpr (fun yes => no (sat.mp yes))⟩⟩

theorem native_guard_live (f : CNF Nat) : 0 ∈ (native f).vars :=
  CNF.mem_vars.mpr ⟨monitor,List.mem_cons_self,false,by simp [monitor]⟩

theorem native_monitor_sound {f : CNF Nat} {a : Nat → Bool} (model : (native f).eval a = true) :
    a 0 = false ∨ a 1 = true ∨ a 2 = true :=
  ((guarded_meaning _ a).mp model).1

theorem native_monitor_family {f : CNF Nat} (sat : f ∈ ThreeSAT) :
    ∃ a : Bool → Bool → Nat → Bool,
      (∀ u v,(u || v) = true → (native f).eval (a u v) = true) ∧
      (∀ u v,a u v 0 = true ∧ a u v 1 = u ∧ a u v 2 = v) ∧
      (∀ u v w z x,x ≠ 1 → x ≠ 2 → a u v x = a w z x) := by
  let g := SupportBlindReduction.reduceThreeSAT f
  obtain ⟨a, model⟩ := (normalized_sat f).mpr sat
  have width : ∀ c ∈ g, c.length = 3 :=
    fun c hc => ((SupportBlindReduction.reduceThreeSAT_shape f).1 c hc).1
  refine ⟨lifted g a,fun _ _ on => lifted_model width model (Bool.or_eq_true_iff.mp on),
    fun _ _ => ⟨rfl,rfl,rfl⟩,?_⟩
  intro u v w z x offFirst offSecond
  simp [lifted,offFirst,offSecond]

theorem native_monitor_active {f : CNF Nat} (sat : f ∈ ThreeSAT) {u v : Bool}
    (on : u = true ∨ v = true) :
    ∃ a,(native f).eval a = true ∧ a 0 = true ∧ a 1 = u ∧ a 2 = v := by
  obtain ⟨a, models, flags, _⟩ := native_monitor_family sat
  exact ⟨a u v, models u v (Bool.or_eq_true_iff.mpr on),flags u v⟩

theorem native_active_iff (f : CNF Nat) :
    (∃ a : Nat → Bool, (native f).eval a = true ∧ a 0 = true) ↔ f ∈ ThreeSAT := by
  let g := SupportBlindReduction.reduceThreeSAT f
  have sat := normalized_sat f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have width : ∀ c ∈ g, c.length = 3 := fun c hc => (shape.1 c hc).1
  constructor
  · rintro ⟨a,yes,on⟩
    exact sat.mp ⟨_,active_projects width on yes⟩
  · intro yes
    obtain ⟨a, model, on, _, _⟩ := native_monitor_active yes (Or.inl rfl : true = true ∨ false = true)
    exact ⟨a,model,on⟩

theorem knownModelMajority_coNPHard : coNPHard encCNF KnownModelMajority :=
  ThreeSAT_npHard.compl.trans ⟨native,native_poly,fun f => (native_iff f).symm⟩

end CanonicalResidual.SemanticBinary

#print axioms CanonicalResidual.SemanticBinary.majority_iff_unsat
#print axioms CanonicalResidual.SemanticBinary.native_poly
#print axioms CanonicalResidual.SemanticBinary.native_active_iff
#print axioms CanonicalResidual.SemanticBinary.knownModelMajority_coNPHard

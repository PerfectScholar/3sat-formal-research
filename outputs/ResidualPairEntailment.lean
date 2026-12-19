import ResidualTernaryPairLimits
import ResidualCrossingCore

/-! A fixed pair's phase extension can encode arbitrary 3-SAT behind shared third names. -/
namespace CanonicalResidual.PairEntailment

open Cslib.Logic.PL
open CrossingCore (slot triple_slots)

def pinName (i : Fin 8) : Nat := i.val+5
def tailName (i : Nat) : Nat := 4*i+16
def sourceName (v : Nat) : Nat := 4*v+17
def portName (i : Nat) : Nat := 4*i+18

def pins : CNF Nat := DistinctSupportPins.pins.relabel pinName

def connectors : CNF Nat :=
  [[(1,false),(2,true),(8,true)],[(1,true),(2,false),(9,true)],
   [(1,false),(3,true),(8,true)],[(1,true),(3,false),(9,true)],
   [(0,false),(2,true),(4,true)],[(0,true),(3,false),(4,true)]]

def frame : CNF Nat := pins ++ connectors

def visible (i : Nat) : Clause Nat := [(0,true),(1,true),(tailName i,true)]
def tailTrue (i : Nat) : Clause Nat := [(4,true),(tailName i,true),(8,true)]
def tailFalse (i : Nat) : Clause Nat := [(4,false),(tailName i,false),(9,true)]
def tailRows (i : Nat) : CNF Nat := [visible i,tailTrue i,tailFalse i]
def tails (n : Nat) : CNF Nat := (List.range n).flatMap tailRows

def carry (l : Literal Nat) : Literal Nat := (sourceName l.1,l.2)

def front (c : Clause Nat) (i : Nat) : Clause Nat := [(4,false),carry (slot c 0),(portName i,true)]
def back (c : Clause Nat) (i : Nat) : Clause Nat := [(portName i,false),carry (slot c 1),carry (slot c 2)]
def gate (p : Clause Nat × Nat) : CNF Nat := [front p.1 p.2,back p.1 p.2]
def gated (f : CNF Nat) : CNF Nat := f.zipIdx.flatMap gate

def image (n : Nat) (f : CNF Nat) : CNF Nat := frame ++ tails n ++ gated f

def Extends (g : CNF Nat) (x y : Bool) : Prop :=
  ∃ a : Nat → Bool, g.eval a = true ∧ a 0 = x ∧ a 1 = y

def Entails (g : CNF Nat) : Prop := ∀ a : Nat → Bool, g.eval a = true → a 0 = a 1

theorem pins_low {a : Nat → Bool} (model : pins.eval a = true) :
    a 8 = false ∧ a 9 = false := by
  have used : DistinctSupportPins.pins.eval (a ∘ pinName) = true := by
    simpa [pins,CNF.eval_relabel] using model
  have low := DistinctSupportPins.pins_force _ used
  exact ⟨low.1,low.2.1⟩

theorem connectors_iff (a : Nat → Bool) (p : a 8 = false) (q : a 9 = false) :
    connectors.eval a = true ↔
    a 2 = a 1 ∧ a 3 = a 1 ∧ (a 0 ≠ a 1 → a 4 = true) := by
  simp only [connectors,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Literal.eval,p,q,Bool.or_false,Bool.and_true]
  generalize a 0 = x
  generalize a 1 = y
  generalize a 2 = y₁
  generalize a 3 = y₂
  generalize a 4 = flag
  cases x <;> cases y <;> cases y₁ <;> cases y₂ <;> cases flag <;> decide

theorem mismatched_activates {a : Nat → Bool} (yes : frame.eval a = true) (ne : a 0 ≠ a 1) :
    a 4 = true := by
  have parts : pins.eval a = true ∧ connectors.eval a = true := by
    simpa only [frame,CNF.eval_append,Bool.and_eq_true] using yes
  obtain ⟨p,q⟩ := pins_low parts.1
  exact ((connectors_iff a p q).mp parts.2).2.2 ne

theorem forced_tail {n : Nat} {f : CNF Nat} {a : Nat → Bool}
    (yes : (image n f).eval a = true) {i : Nat} (hi : i < n) :
    a (tailName i) = !a 4 := by
  have hasPart : frame.eval a = true ∧ (tails n).eval a = true := by
    have all : (frame.eval a = true ∧ (tails n).eval a = true) ∧ (gated f).eval a = true := by
      simpa only [image,CNF.eval_append,Bool.and_eq_true] using yes
    exact all.1
  have pinModel : pins.eval a = true := by
    exact (Bool.and_eq_true_iff.mp (by simpa only [frame,CNF.eval_append] using hasPart.1)).1
  obtain ⟨p,q⟩ := pins_low pinModel
  have rowT : tailTrue i ∈ tails n := List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr hi,by simp [tailRows]⟩
  have rowF : tailFalse i ∈ tails n := List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr hi,by simp [tailRows]⟩
  have t := (CNF.eval_eq_true_iff ..).mp hasPart.2 _ rowT
  have f := (CNF.eval_eq_true_iff ..).mp hasPart.2 _ rowF
  cases bit : a 4 with
  | false => simpa [tailTrue,Clause.eval_cons,Clause.eval_nil,Literal.eval,p,bit] using t
  | true => simpa [tailFalse,Clause.eval_cons,Clause.eval_nil,Literal.eval,q,bit] using f

theorem front_iff (c : Clause Nat) (i : Nat) (a : Nat → Bool) :
    (front c i).eval a = true ↔
    a 4 = false ∨ Literal.eval (a ∘ sourceName) (slot c 0) = true ∨ a (portName i) = true := by
  simp [front,Clause.eval_cons,Clause.eval_nil,carry,Literal.eval,Bool.or_eq_true]

theorem back_iff (c : Clause Nat) (i : Nat) (a : Nat → Bool) :
    (back c i).eval a = true ↔
    a (portName i) = false ∨ Literal.eval (a ∘ sourceName) (slot c 1) = true ∨
      Literal.eval (a ∘ sourceName) (slot c 2) = true := by
  simp [back,Clause.eval_cons,Clause.eval_nil,carry,Literal.eval,Bool.or_eq_true]

theorem clause_iff (c : Clause Nat) (width : c.length = 3) (a : Nat → Bool) :
    c.eval a = true ↔ Literal.eval a (slot c 0) = true ∨ Literal.eval a (slot c 1) = true ∨
      Literal.eval a (slot c 2) = true := by
  conv_lhs => rw [triple_slots width]
  simp [Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true]

theorem active_projects {f : CNF Nat} (width : ∀ c ∈ f, c.length = 3) {a : Nat → Bool}
    (model : (gated f).eval a = true) (on : a 4 = true) : f.eval (a ∘ sourceName) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨i,entry⟩ := List.mem_iff_getElem?.mp hc
  have hcI : (c,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr entry
  have frontIn : front c i ∈ gated f := List.mem_flatMap.mpr ⟨(c,i),hcI,by simp [gate]⟩
  have backIn : back c i ∈ gated f := List.mem_flatMap.mpr ⟨(c,i),hcI,by simp [gate]⟩
  have first := (front_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ frontIn)
  have last := (back_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ backIn)
  apply (clause_iff c (width c hc) _).mpr
  cases phase : a (portName i)
  · exact Or.inl (by simpa [on,phase] using first)
  · exact Or.inr (by simpa [phase] using last)

def localValues (x y flag : Bool) (v : Nat) : Bool :=
  if v = 0 then x else if v = 1 || v = 2 || v = 3 then y
  else if v = 4 then flag else v == pinName 6

def lift (f : CNF Nat) (a : Nat → Bool) (x y flag : Bool) (v : Nat) : Bool :=
  if v < 16 then localValues x y flag v
  else if v%4 = 0 then !flag
  else if v%4 = 1 then a ((v-17)/4)
  else
    let c := f.getD ((v-18)/4) []
    flag && (Literal.eval a (slot c 1) || Literal.eval a (slot c 2))

theorem lift_zero (f : CNF Nat) (a : Nat → Bool) (x y flag : Bool) : lift f a x y flag 0 = x := rfl
theorem lift_one (f : CNF Nat) (a : Nat → Bool) (x y flag : Bool) : lift f a x y flag 1 = y := rfl
theorem lift_flag (f : CNF Nat) (a : Nat → Bool) (x y flag : Bool) : lift f a x y flag 4 = flag := rfl

private theorem lift_pin (f : CNF Nat) (a : Nat → Bool) (x y flag : Bool) :
    lift f a x y flag ∘ pinName = DistinctSupportPins.pinWitness := by
  funext i
  fin_cases i <;> rfl

private theorem lift_tail (f : CNF Nat) (a : Nat → Bool) (x y flag : Bool) (i : Nat) :
    lift f a x y flag (tailName i) = !flag := by
  have high : ¬ tailName i < 16 := by unfold tailName; omega
  have mod : tailName i % 4 = 0 := by unfold tailName; omega
  simp [lift,high,mod]

private theorem lift_source (f : CNF Nat) (a : Nat → Bool) (x y flag : Bool) :
    lift f a x y flag ∘ sourceName = a := by
  funext i
  have high : ¬ sourceName i < 16 := by unfold sourceName; omega
  have mod : sourceName i % 4 = 1 := by unfold sourceName; omega
  have back : (sourceName i-17)/4=i := by unfold sourceName; omega
  simp [lift,high,mod,back]

private theorem lift_port {f : CNF Nat} (a : Nat → Bool) (x y flag : Bool) {c : Clause Nat} {i : Nat}
    (used : (c,i) ∈ f.zipIdx) : lift f a x y flag (portName i) =
      (flag && (Literal.eval a (slot c 1) || Literal.eval a (slot c 2))) := by
  have high : ¬ portName i < 16 := by unfold portName; omega
  have mod : portName i % 4 = 2 := by unfold portName; omega
  have back : (portName i-18)/4=i := by unfold portName; omega
  have idx := List.mem_zipIdx_iff_getElem?.mp used
  simp [lift,high,mod,back,List.getD_eq_getElem?_getD,idx]

theorem lift_model (n : Nat) {f : CNF Nat} (width : ∀ c ∈ f, c.length = 3) (a : Nat → Bool)
    (x y flag : Bool) (ignition : x ≠ y → flag = true) (source : flag = true → f.eval a = true)
    (on : flag = true → x = true ∨ y = true) : (image n f).eval (lift f a x y flag) = true := by
  let m := lift f a x y flag
  have p : m 8 = false := rfl
  have q : m 9 = false := rfl
  have mx : m 0 = x := rfl
  have my : m 1 = y := rfl
  have mf : m 4 = flag := rfl
  have head : frame.eval m = true := by
    rw [frame,CNF.eval_append]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,(connectors_iff m p q).mpr ⟨rfl,rfl,ignition⟩⟩
    change (DistinctSupportPins.pins.relabel pinName).eval m = true
    rw [CNF.eval_relabel,lift_pin]
    exact DistinctSupportPins.witness_holds
  have rest : (tails n).eval m = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,_,member⟩ := List.mem_flatMap.mp hr
    simp only [tailRows,List.mem_cons,List.not_mem_nil,or_false] at member
    have mt : m (tailName i) = !flag := lift_tail ..
    rcases member with rfl | rfl | rfl
    · cases bit : flag
      · simp [visible,Clause.eval_cons,Clause.eval_nil,Literal.eval,mt,bit]
      · rcases on bit with hx | hy
        · simp [visible,Clause.eval_cons,Clause.eval_nil,Literal.eval,mx,hx]
        · simp [visible,Clause.eval_cons,Clause.eval_nil,Literal.eval,my,hy]
    · cases bit : flag <;>
        simp [tailTrue,Clause.eval_cons,Clause.eval_nil,Literal.eval,mt,bit,mf]
    · cases bit : flag <;>
        simp [tailFalse,Clause.eval_cons,Clause.eval_nil,Literal.eval,mt,bit,mf]
  have gates : (gated f).eval m = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨⟨c,i⟩,here,member⟩ := List.mem_flatMap.mp hr
    have hc : c ∈ f := List.mem_iff_getElem?.mpr ⟨i,List.mem_zipIdx_iff_getElem?.mp here⟩
    have mp : m (portName i) = (flag && (Literal.eval a (slot c 1) || Literal.eval a (slot c 2))) :=
      lift_port a x y flag here
    have ls : m ∘ sourceName = a := lift_source ..
    have flagValue : m 4 = flag := rfl
    simp only [gate,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · rw [front_iff,ls,flagValue]
      cases bit : flag
      · exact Or.inl rfl
      · have clause := (CNF.eval_eq_true_iff ..).mp (source bit) c hc
        rcases (clause_iff c (width c hc) a).mp clause with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simp [mp,bit,h]))
        · exact Or.inr (Or.inr (by simp [mp,bit,h]))
    · rw [back_iff,ls]
      by_cases available : (Literal.eval a (slot c 1) || Literal.eval a (slot c 2)) = true
      · exact Or.inr (Bool.or_eq_true_iff.mp available)
      · have no : (Literal.eval a (slot c 1) || Literal.eval a (slot c 2)) = false :=
          Bool.eq_false_iff.mpr available
        exact Or.inl (by simp [mp,no])
  simpa only [image,CNF.eval_append,Bool.and_eq_true] using And.intro (And.intro head rest) gates

theorem phase_iff (n : Nat) (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) (x y : Bool) :
    Extends (image n f) x y ↔ x = y ∨ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes,hx,hy⟩
    by_cases eq : x = y
    · exact Or.inl eq
    · have parts : (frame.eval a = true ∧ (tails n).eval a = true) ∧ (gated f).eval a = true := by
        simpa only [image,CNF.eval_append,Bool.and_eq_true] using yes
      have neq : a 0 ≠ a 1 := by rwa [hx,hy]
      exact Or.inr ⟨_,active_projects width parts.2 (mismatched_activates parts.1.1 neq)⟩
  · intro existsModel
    by_cases eq : x = y
    · refine ⟨lift f (fun _ => false) x y false,lift_model n width _ x y false ?_ ?_ ?_,rfl,rfl⟩
      · exact fun diff => (diff eq).elim
      · intro bad; contradiction
      · intro bad; contradiction
    · obtain ⟨a,model⟩ := existsModel.resolve_left eq
      refine ⟨lift f a x y true,lift_model n width a x y true (fun _ => rfl) (fun _ => model) ?_,rfl,rfl⟩
      intro _
      cases x <;> cases y <;> simp_all

theorem entails_iff (n : Nat) (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) :
    Entails (image n f) ↔ ¬ f.Satisfiable := by
  constructor
  · intro every sat
    obtain ⟨a,model,hx,hy⟩ := (phase_iff n f width false true).mpr (Or.inr sat)
    exact Bool.false_ne_true (hx.symm.trans ((every a model).trans hy))
  · intro no a model
    exact ((phase_iff n f width (a 0) (a 1)).mp ⟨a,model,rfl,rfl⟩).resolve_right no

end CanonicalResidual.PairEntailment

#print axioms CanonicalResidual.PairEntailment.phase_iff
#print axioms CanonicalResidual.PairEntailment.entails_iff

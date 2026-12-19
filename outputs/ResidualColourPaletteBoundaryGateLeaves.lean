import ResidualColourPaletteBoundaryGateHorn
import ResidualCNFPinHallProjection

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Leaves

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open CanonicalResidual.CNFPinHall (pinRows pinRows_exact)
open BoundaryStates (Fits)
open Interface (Names)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev Bank := List (CNF Nat)
abbrev State := Bank × Clause Nat
abbrev Out := Option State
abbrev Profile := Option (Clause Nat)

def collect (p : Interface.Prepared) : Option Bank :=
  let reports := Symbolic.reports Horn.summarize p
  if reports.all Option.isSome then
    some ((p.2.1.map fun c => [c]) ++ reports.map (·.getD []))
  else none

def compile (q : Input) : Option Bank := collect (Interface.prepare q)

def shared (f : CNF Nat) (rest : Bank) : Names :=
  f.distinctVars.filter (CNF.distinctVars rest.flatten).contains

def localFormula (f : CNF Nat) (units : Clause Nat) : CNF Nat :=
  f ++ pinRows (units.filter fun l => f.distinctVars.contains l.1)

def word (p : CNF Nat × Nat × Bool) : Bool :=
  HornSAT.solve (p.1 ++ [[(p.2.1,p.2.2)]])

def ordinal (q : CNF Nat × Names) : Nat :=
  q.2.headD 0

def values (q : CNF Nat × Names) : Bool × Bool :=
  let base := Orientation.oriented q.1
  if q.2.isEmpty then
    let outcome := HornSAT.solve base
    (outcome,outcome)
  else
    let v := ordinal q
    let m := TwoSAT.assignment (Orientation.checks q.1) v
    (word (base,v,m),word (base,v,!m))

def deliver (p : Nat × Bool × Bool) : Profile :=
  match p.2.1,p.2.2 with
  | false,false => none
  | true,true => some []
  | false,true => some [(p.1,true)]
  | true,false => some [(p.1,false)]

def report (q : CNF Nat × Names) : Option Profile :=
  if q.2.length ≤ 1 then
    if TwoSAT.solve (Orientation.checks q.1) then some (deliver (ordinal q,values q)) else none
  else none

def formula (s : State) : CNF Nat := s.1.flatten ++ pinRows s.2

def Holds (o : Out) : Prop := o.elim False (fun s => (formula s).Satisfiable)

def Allows (p : Profile) (a : Nat → Bool) : Prop := p.elim False (Fits a)

def Peelable (original : Bank) : Prop :=
  ∀ remaining : Bank, remaining.Sublist original → remaining ≠ [] →
    ∃ f ∈ remaining, (shared f (remaining.erase f)).length ≤ 1

def attempt (s : State) (f : CNF Nat) : Option Out :=
  let rest := s.1.erase f
  (report (localFormula f s.2,shared f rest)).map (fun p => p.map (fun message => (rest,message ++ s.2)))

def step (o : Out) : Out :=
  o.bind fun s => (s.1.findSome? (attempt s)).getD (some s)

def peel (b : Bank) : Out := (step^[b.length]) (some (b,[]))

def terminal (f : CNF Nat) : Option Bool :=
  if narrow f then some (TwoSAT.solve f) else Orientation.decideHorn f

def solveBank (b : Bank) : Option Bool := (peel b).elim (some false) (fun s => terminal (formula s))

def run (q : Input) : Option Bool := (compile q).bind solveBank

private theorem shared_has {f : CNF Nat} {rest : Bank} {x : Nat} :
    x ∈ shared f rest ↔ x ∈ f.vars ∧ x ∈ CNF.vars rest.flatten := by
  simp [shared,List.mem_filter,CNF.mem_distinctVars]

private theorem local_units {f : CNF Nat} {us : Clause Nat} {l : Literal Nat} :
    l ∈ us.filter (fun t => f.distinctVars.contains t.1) ↔ l ∈ us ∧ l.1 ∈ f.vars := by
  simp [List.mem_filter,CNF.mem_distinctVars]

private theorem horn_plain {f : CNF Nat} (good : TwoSAT.solve (Orientation.checks f) = true) :
    HornSAT.solve (Orientation.oriented f) = true ↔ f.Satisfiable := by
  rw [HornSAT.solve_eq_true_iff,and_iff_right (Orientation.oriented_horn good)]
  exact PolarityChange.formula_sat ..

private theorem horn_pinned {f : CNF Nat} (good : TwoSAT.solve (Orientation.checks f) = true)
    (v : Nat) (s : Bool) :
    word (Orientation.oriented f,v,SignedPropagationSubstitution.signedValue s
      (TwoSAT.assignment (Orientation.checks f) v)) = true ↔
      ∃ a,f.eval a = true ∧ a v = s := by
  let mask := TwoSAT.assignment (Orientation.checks f)
  have expand : Orientation.oriented f ++ [[(v,SignedPropagationSubstitution.signedValue s (mask v))]] =
      PolarityChange.formula mask (f ++ [[(v,s)]]) := by
    simp [Orientation.oriented,PolarityChange.formula,PolarityChange.row,PolarityChange.lit,mask]
  have shape : (PolarityChange.formula mask (f ++ [[(v,s)]])).IsHorn := by
    rw [← expand]
    intro r hr
    rcases List.mem_append.mp hr with base | unit
    · exact Orientation.oriented_horn good r base
    · rcases List.mem_singleton.mp unit with rfl
      exact List.length_filter_le _ _
  rw [word,show TwoSAT.assignment (Orientation.checks f) = mask from rfl,expand,
    HornSAT.solve_eq_true_iff,and_iff_right shape,PolarityChange.formula_sat]
  simp [CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true,Clause.eval_cons,Literal.eval]

private theorem deliver_exact (v : Nat) (bits : Bool × Bool) (a : Nat → Bool) :
    Allows (deliver (v,bits)) a ↔ (if a v then bits.2 else bits.1) = true := by
  obtain ⟨lo,hi⟩ := bits
  cases lo <;> cases hi <;> cases hx : a v <;> simp [Allows,deliver,Fits,hx]

theorem report_exact {q : CNF Nat × Names} {p : Profile} (hit : report q = some p)
    (a : Nat → Bool) :
    Allows p a ↔ ∃ d,q.1.eval d = true ∧ ∀ x ∈ q.2,d x = a x := by
  unfold report at hit
  split at hit
  next small =>
    split at hit
    next good =>
      cases hit
      rw [deliver_exact]
      rcases q with ⟨f,ports⟩
      cases ports with
      | nil =>
        simp only [values,List.isEmpty_nil,ite_true,ite_self,horn_plain good,CNF.Satisfiable,
          List.not_mem_nil,false_implies,implies_true,and_true]
      | cons v extra =>
        have empty : extra = [] := List.length_eq_zero_iff.mp (by
          change (v :: extra).length ≤ 1 at small
          simp only [List.length_cons] at small
          omega)
        subst extra
        have low := horn_pinned good v false
        have high := horn_pinned good v true
        simp only [ordinal,List.headD_cons,values,List.isEmpty_cons,Bool.false_eq_true,ite_false]
        change (if a v then
          word (Orientation.oriented f,v, !TwoSAT.assignment (Orientation.checks f) v)
          else word (Orientation.oriented f,v,TwoSAT.assignment (Orientation.checks f) v)) = true ↔ _
        cases hx : a v
        · simpa [SignedPropagationSubstitution.signedValue,List.forall_mem_singleton,hx] using low
        · simpa [SignedPropagationSubstitution.signedValue,List.forall_mem_singleton,hx] using high
    next _ => cases hit
  next _ => cases hit

theorem report_size {q : CNF Nat × Names} {message : Clause Nat} (hit : report q = some (some message)) :
    message = [] ∨ ∃ x ∈ q.2, ∃ b,message = [(x,b)] := by
  unfold report at hit
  split at hit
  · split at hit
    · have same : deliver (ordinal q,values q) = some message := Option.some.inj hit
      by_cases empty : q.2 = []
      · have both : (values q).1 = (values q).2 := by simp [values,empty]
        cases h : (values q).1
        · have off := both.symm.trans h
          simp [deliver,h,off] at same
        · have high := both.symm.trans h
          exact .inl (by simpa [deliver,h,high] using same.symm)
      · have named : ordinal q ∈ q.2 := by
          cases h : q.2 with
          | nil => exact (empty h).elim
          | cons x xs => simp [ordinal,h]
        cases lo : (values q).1 <;> cases hi : (values q).2
        · simp [deliver,lo,hi] at same
        · exact .inr ⟨_,named,true,by simpa [deliver,lo,hi] using same.symm⟩
        · exact .inr ⟨_,named,false,by simpa [deliver,lo,hi] using same.symm⟩
        · exact .inl (by simpa [deliver,lo,hi] using same.symm)
    · cases hit
  · cases hit

theorem report_total {q : CNF Nat × Names} (small : q.2.length ≤ 1) (localHorn : Orientation.Renamable q.1) :
    (report q).isSome = true := by
  have ready := (Orientation.solve_checks q.1).mpr localHorn
  simp [report,small,ready]

private theorem parts {s : State} {f : CNF Nat} (seen : f ∈ s.1) (a : Nat → Bool) :
    (formula s).eval a = true ↔ f.eval a = true ∧ CNF.eval a (s.1.erase f).flatten = true ∧ Fits a s.2 := by
  have order := (List.perm_cons_erase seen).flatten
  change s.1.flatten.Perm (f ++ (s.1.erase f).flatten) at order
  have evalS : CNF.eval a s.1.flatten = (f ++ (s.1.erase f).flatten).eval a :=
    Bool.eq_iff_iff.mpr (by simp only [CNF.eval_eq_true_iff,order.mem_iff])
  simp only [formula,CNF.eval_append,Bool.and_eq_true,pinRows_exact]
  rw [evalS,CNF.eval_append,Bool.and_eq_true]
  tauto

private theorem local_exact {f : CNF Nat} {units : Clause Nat} {a : Nat → Bool} :
    (localFormula f units).eval a = true ↔ f.eval a = true ∧
      ∀ l ∈ units,l.1 ∈ f.vars → a l.1 = l.2 := by
  rw [localFormula,CNF.eval_append,Bool.and_eq_true,pinRows_exact]
  apply and_congr_right
  intro _
  exact ⟨fun h l hl inside => h l (local_units.mpr ⟨hl,inside⟩),
    fun h l hl => h l (local_units.mp hl).1 (local_units.mp hl).2⟩

theorem attempt_exact {s : State} {f : CNF Nat} (seen : f ∈ s.1) {out : Out}
    (hit : attempt s f = some out) : Holds out ↔ (formula s).Satisfiable := by
  let rest := s.1.erase f
  obtain ⟨p,hp,eq⟩ := Option.map_eq_some_iff.mp hit
  rw [← eq]
  constructor
  · intro next
    cases ph : p with
    | none => simp [Holds,ph] at next
    | some message =>
      have valid : (formula (rest,message ++ s.2)).Satisfiable := by simpa [Holds,ph] using next
      obtain ⟨a,good⟩ := valid
      change CNF.eval a (rest.flatten ++ pinRows (message ++ s.2)) = true at good
      rw [CNF.eval_append,Bool.and_eq_true,pinRows_exact] at good
      have allowed : Allows p a := by rw [ph]; exact fun l hl => good.2 l (List.mem_append_left _ hl)
      obtain ⟨d,dm,agree⟩ := (report_exact hp a).mp allowed
      obtain ⟨old,requirements⟩ := local_exact.mp dm
      let combined (x : Nat) := if x ∈ f.vars then d x else a x
      have chooseIn (x : Nat) (hx : x ∈ f.vars) : combined x = d x := ite_eq_left hx
      have chooseOut (x : Nat) (hx : x ∈ CNF.vars rest.flatten) : combined x = a x := by
        by_cases here : x ∈ f.vars
        · exact (chooseIn x here).trans (agree x (shared_has.mpr ⟨here,hx⟩))
        · exact ite_eq_right here
      refine ⟨combined,(parts seen combined).mpr ⟨?_,?_,?_⟩⟩
      · exact (CNF.eval_congr chooseIn).trans old
      · exact (CNF.eval_congr chooseOut).trans good.1
      · intro l hl
        by_cases here : l.1 ∈ f.vars
        · exact (chooseIn _ here).trans (requirements l hl here)
        · exact (ite_eq_right here).trans (good.2 l (List.mem_append_right _ hl))
  · rintro ⟨a,truth⟩
    obtain ⟨base,other,units⟩ := (parts seen a).mp truth
    have allowed := (report_exact hp a).mpr ⟨a,local_exact.mpr ⟨base,fun l hl _ => units l hl⟩,fun _ _ => rfl⟩
    cases ph : p with
    | none => simp [Allows,ph] at allowed
    | some message =>
      have payload : Fits a message := by simpa [Allows,ph] using allowed
      refine ⟨a,?_⟩
      change CNF.eval a (rest.flatten ++ pinRows (message ++ s.2)) = true
      rw [CNF.eval_append,Bool.and_eq_true,pinRows_exact]
      exact ⟨other,fun l hl => (List.mem_append.mp hl).elim (payload l) (units l)⟩

theorem attempt_shape {s : State} {f : CNF Nat} {t : State} (hit : attempt s f = some (some t)) :
    t.1 = s.1.erase f ∧ ∃ message, t.2 = message ++ s.2 ∧
      (message = [] ∨ ∃ x ∈ f.vars, ∃ b,message = [(x,b)]) := by
  obtain ⟨p,hp,eq⟩ := Option.map_eq_some_iff.mp hit
  cases p with
  | none => cases eq
  | some message =>
    cases eq
    refine ⟨rfl,message,rfl,?_⟩
    rcases report_size hp with empty | ⟨x,hx,b,eq⟩
    · exact .inl empty
    · exact .inr ⟨x,(shared_has.mp hx).1,b,eq⟩

private theorem unit_stability {f : CNF Nat} (ready : Orientation.Renamable f) (units : Clause Nat) :
    Orientation.Renamable (localFormula f units) := by
  obtain ⟨mask,ok⟩ := ready
  refine ⟨mask,?_⟩
  intro r used
  unfold localFormula PolarityChange.formula at used
  obtain ⟨before,inFormula,rfl⟩ := List.mem_map.mp used
  rcases List.mem_append.mp inFormula with old | pin
  · exact ok _ (List.mem_map_of_mem old)
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp pin
    exact List.length_filter_le _ _

theorem attempt_total {s : State} {f : CNF Nat}
    (width : (shared f (s.1.erase f)).length ≤ 1) (localHorn : Orientation.Renamable f) :
    (attempt s f).isSome = true := by
  have known := report_total (q := (localFormula f s.2,shared f (s.1.erase f))) width (unit_stability localHorn s.2)
  exact Option.isSome_map.trans known

theorem step_exact (o : Out) : Holds (step o) ↔ Holds o := by
  cases o with
  | none => rfl
  | some s =>
    cases h : s.1.findSome? (attempt s) with
    | none => simp [step,h,Holds]
    | some out =>
      obtain ⟨f,hf,hit⟩ := List.exists_of_findSome?_eq_some h
      simpa only [step,Option.bind_some,h,Option.getD_some,Holds,Option.elim_some] using attempt_exact hf hit

private theorem iterate_exact (o : Out) (n : Nat) : Holds ((step^[n]) o) ↔ Holds o := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step_exact,ih]

theorem peel_exact (b : Bank) : Holds (peel b) ↔ CNF.Satisfiable b.flatten := by
  simpa [peel,Holds,formula,pinRows] using iterate_exact (some (b,[])) b.length

private theorem progress {s t : State}
    (someTrial : ∃ f ∈ s.1, (attempt s f).isSome = true)
    (eq : step (some s) = some t) : t.1.Sublist s.1 ∧ t.1.length < s.1.length := by
  cases picked : s.1.findSome? (attempt s) with
  | none =>
    obtain ⟨f,hf,pos⟩ := someTrial
    have none := (List.findSome?_eq_none_iff.mp picked) f hf
    simp [none] at pos
  | some out =>
    have chosen : out = some t := by simpa [step,picked] using eq
    obtain ⟨f,hf,hit⟩ := List.exists_of_findSome?_eq_some picked
    rw [chosen] at hit
    obtain ⟨remainder,_,_⟩ := attempt_shape hit
    rw [remainder]
    exact ⟨List.erase_sublist,by rw [List.length_erase_of_mem hf]; exact Nat.sub_lt (List.length_pos_of_mem hf) (by decide)⟩

theorem peel_exhausts {b : Bank} (shape : Peelable b)
    (localHorn : ∀ f ∈ b, Orientation.Renamable f) {t : State} (found : peel b = some t) : t.1 = [] := by
  have shrink (s : State) (contained : s.1.Sublist b) (notEmpty : s.1 ≠ []) :
      ∃ f ∈ s.1, (attempt s f).isSome = true := by
    obtain ⟨f,hf,small⟩ := shape s.1 contained notEmpty
    exact ⟨f,hf,attempt_total small (localHorn f (contained.subset hf))⟩
  have exhaust (n : Nat) (o : Out)
      (within : ∀ s, o = some s → s.1.Sublist b ∧ s.1.length ≤ n) :
      ∀ s, (step^[n]) o = some s → s.1 = [] := by
    induction n generalizing o with
    | zero =>
      intro s hs
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (within s hs).2)
    | succ n ih =>
      intro t ht
      rw [Function.iterate_succ_apply] at ht
      apply ih (step o) ?_ t ht
      intro s hs
      cases o with
      | none => cases hs
      | some old =>
        obtain ⟨contained,count⟩ := within old rfl
        by_cases empty : old.1 = []
        · have fixed : s = old := by simpa [step,empty] using hs.symm
          subst s
          exact ⟨contained,by simp [empty]⟩
        · obtain ⟨sub,lt⟩ := progress (shrink old contained empty) hs
          exact ⟨sub.trans contained,by omega⟩
  exact exhaust b.length (some (b,[])) (fun s h => by cases h; exact ⟨List.Sublist.refl _,le_rfl⟩) t found

private theorem terminal_exact {f : CNF Nat} {b : Bool} (hit : terminal f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold terminal at hit
  split at hit
  · rename_i short
    rw [← Option.some.inj hit,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right ((narrow_iff _).mp short)]
  · exact ((Orientation.decideHorn_spec f b).mp hit).2

theorem solve_bank_exact {fs : Bank} {b : Bool} (yes : solveBank fs = some b) :
    b = true ↔ CNF.Satisfiable fs.flatten := by
  unfold solveBank at yes
  cases h : peel fs with
  | none =>
    rw [h,Option.elim_none] at yes
    cases yes
    exact ⟨Bool.noConfusion,fun proof => False.elim (by simpa [Holds,h] using (peel_exact fs).mpr proof)⟩
  | some s =>
    rw [h,Option.elim_some] at yes
    rw [← peel_exact fs,h,Holds,Option.elim_some]
    exact terminal_exact yes

theorem solve_bank_total {fs : Bank} (shape : Peelable fs)
    (localHorn : ∀ f ∈ fs, Orientation.Renamable f) : (solveBank fs).isSome = true := by
  unfold solveBank
  cases h : peel fs with
  | none => rfl
  | some t =>
    have empty := peel_exhausts shape localHorn h
    have narrowUnits : narrow (formula t) = true := by
      apply (narrow_iff _).mpr
      simp only [formula,empty,List.flatten_nil,List.nil_append,pinRows]
      intro c hc
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
      exact Nat.le_succ 1
    simp only [Option.elim_some,terminal,ite_eq_left narrowUnits,Option.isSome_some]

theorem collect_exact (p : Interface.Prepared) :
    (collect p).map List.flatten = Symbolic.assemble Horn.summarize p := by
  unfold collect Symbolic.assemble
  dsimp only
  split
  · simp [List.flatten_eq_flatMap,List.flatMap_map]
  · rfl

theorem compile_exact {q : Input} {fs : Bank} (hit : compile q = some fs) :
    CNF.Satisfiable fs.flatten ↔ Feasible q := by
  have slice : Horn.compile q = some fs.flatten := by
    rw [Horn.compile,← collect_exact]
    exact congrArg (Option.map List.flatten) hit
  constructor
  · rintro ⟨a,aModel⟩
    obtain ⟨d,good,_⟩ := (Horn.compile_exact slice a).mp aModel
    exact ⟨d,good⟩
  · rintro ⟨a,good⟩
    exact ⟨a,(Horn.compile_exact slice a).mpr ⟨a,good,fun _ _ => rfl⟩⟩

theorem run_exact {q : Input} {b : Bool} (hit : run q = some b) : b = true ↔ Feasible q := by
  obtain ⟨fs,found,decided⟩ := Option.bind_eq_some_iff.mp hit
  exact (solve_bank_exact decided).trans (compile_exact found)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Leaves

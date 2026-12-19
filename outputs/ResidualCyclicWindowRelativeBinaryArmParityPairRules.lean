import ResidualCyclicWindowRelativeBinaryArmParityPair

/-! Eliminate the two shared repair bits by their one-, two-, and three-row conflicts. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityPair

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open ParityHub (normalized active ones Repair incompatible incompatible_exact)

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

abbrev Ticket := Bits × Bool
abbrev Rule := Ticket × Rows
abbrev Bank := List Rule

def badOne (x : Ticket) : Bool := x.1 == (false,false) && x.2
def badTwo (x y : Ticket) : Bool := (x.1 == y.1) && (x.2 ^^ y.2)
def badThree (x y z : Ticket) : Bool :=
  x.1 != (false,false) && y.1 != (false,false) && z.1 != (false,false) &&
    x.1 != y.1 && x.1 != z.1 && y.1 != z.1 && (x.2 ^^ y.2 ^^ z.2)

def Obstruction (seen : Ticket → Bool) : Prop :=
  (∃ x,seen x = true ∧ badOne x = true) ∨
    (∃ x y,seen x = true ∧ seen y = true ∧ badTwo x y = true) ∨
    (∃ x y z,seen x = true ∧ seen y = true ∧ seen z = true ∧ badThree x y z = true)

theorem finite_conflicts (seen : Ticket → Bool) :
    (¬ ∃ b : Bits,∀ x,seen x = true → read x.1 b = x.2) ↔ Obstruction seen := by
  have check : ∀ seen : Ticket → Bool,
      (¬ ∃ b : Bits,∀ x,seen x = true → read x.1 b = x.2) ↔ Obstruction seen := by
    unfold Obstruction
    decide +kernel
  exact check seen

def rowRule (k : Nat) (p : Pair) (e : AffineEquation Nat) (b : Bool) : Rule :=
  let vs := tail p e
  ((sig p e,b),⟨vs,b ^^ e.rhs ^^ ones vs⟩ :: vs.map (fun v => pin (v-k) true))

theorem rowRule_exact (k : Nat) (p : Pair) (e : AffineEquation Nat) (b : Bool) (a : Nat → Bool) :
    (rowRule k p e b).2.Holds a ↔
      (∀ v ∈ tail p e,active k a v = true) ∧
      b = (e.rhs ^^ ((tail p e).map fun v => !a v).sum) := by
  let vs := tail p e
  let r : AffineEquation Nat := ⟨vs,b ^^ e.rhs ^^ ones vs⟩
  have headExact : r.Holds a ↔ b = (e.rhs ^^ (vs.map (fun v => !a v)).sum) := by
    change (vs.map a).sum = (b ^^ e.rhs ^^ ones vs) ↔ _
    rw [ParityHub.xor_sum]
    generalize (vs.map a).sum = x
    generalize e.rhs = y
    generalize ones vs = z
    cases x <;> cases y <;> cases z <;> cases b <;> decide
  change (∀ q ∈ r :: vs.map (fun v => pin (v-k) true),q.Holds a) ↔ _
  simp only [List.forall_mem_cons,List.forall_mem_map,pin_exact,active,headExact,and_comm]
  rfl

def pivotRule (k v : Nat) (s : Bits) (b : Bool) : Rule :=
  ((s,b),[pin (v-k) true,pin v (!b)])

theorem pivotRule_exact (k v : Nat) (s : Bits) (b : Bool) (a : Nat → Bool) :
    (pivotRule k v s b).2.Holds a ↔ active k a v = true ∧ b = !a v := by
  have bit : a v = !b ↔ b = !a v := by cases a v <;> cases b <;> decide
  simp only [pivotRule,AffineSystem.Holds,List.forall_mem_cons,pin_exact,active,bit]
  simp

def rules (k : Nat) (p : Pair) (K : Rows) : Bank :=
  pivotRule k p.1 (true,false) false :: pivotRule k p.1 (true,false) true ::
  pivotRule k p.2 (false,true) false :: pivotRule k p.2 (false,true) true ::
    K.flatMap fun e => [rowRule k p e false,rowRule k p e true]

def Fits (rs : Bank) (a : Nat → Bool) (b : Bits) : Prop :=
  ∀ r ∈ rs,r.2.Holds a → read r.1.1 b = r.1.2

theorem fits_rules (k : Nat) (p : Pair) (K : Rows) (a : Nat → Bool) (b : Bits) :
    Fits (rules k p K) a b ↔ GoodChoice k p b K a := by
  constructor
  · intro fits
    have pivotL (bit : Bool) : pivotRule k p.1 (true,false) bit ∈ rules k p K := by
      cases bit <;> simp [rules]
    have pivotR (bit : Bool) : pivotRule k p.2 (false,true) bit ∈ rules k p K := by
      cases bit <;> simp [rules]
    refine ⟨?_,?_,?_⟩
    · intro live
      have value := fits _ (pivotL (!a p.1)) ((pivotRule_exact ..).mpr ⟨live,rfl⟩)
      simpa [pivotRule,read] using value
    · intro live
      have value := fits _ (pivotR (!a p.2)) ((pivotRule_exact ..).mpr ⟨live,rfl⟩)
      simpa [pivotRule,read] using value
    · intro e he live
      let bit := e.rhs ^^ ((tail p e).map fun v => !a v).sum
      have seen : rowRule k p e bit ∈ rules k p K := by
        apply List.mem_cons_of_mem
        apply List.mem_cons_of_mem
        apply List.mem_cons_of_mem
        apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨e,he,by cases bit <;> simp⟩
      have value := fits _ seen ((rowRule_exact ..).mpr ⟨live,rfl⟩)
      change read (sig p e) b = bit at value
      dsimp only [bit] at value
      have undo (v t r : Bool) : v = (r ^^ t) → t = (r ^^ v) := by
        cases v <;> cases t <;> cases r <;> decide
      exact undo _ _ _ value
  · rintro ⟨left,right,rows⟩ r h
    have atLeft (bit : Bool) (trigger : (pivotRule k p.1 (true,false) bit).2.Holds a) :
        read (true,false) b = bit := by
      obtain ⟨on,eq⟩ := (pivotRule_exact ..).mp trigger
      simpa only [read,Bool.true_and,Bool.false_and,Bool.xor_false] using (left on).trans eq.symm
    have atRight (bit : Bool) (trigger : (pivotRule k p.2 (false,true) bit).2.Holds a) :
        read (false,true) b = bit := by
      obtain ⟨on,eq⟩ := (pivotRule_exact ..).mp trigger
      simpa only [read,Bool.true_and,Bool.false_and,Bool.false_xor] using (right on).trans eq.symm
    have atRow (e : AffineEquation Nat) (he : e ∈ K) (bit : Bool)
        (trigger : (rowRule k p e bit).2.Holds a) : read (sig p e) b = bit := by
      obtain ⟨all,eq⟩ := (rowRule_exact ..).mp trigger
      rw [rows e he all] at eq
      have undo (v s r : Bool) : s = (r ^^ (r ^^ v)) → v = s := by
        cases v <;> cases s <;> cases r <;> decide
      exact undo _ _ _ eq
    simp only [rules,List.mem_cons,List.mem_flatMap] at h
    rcases h with rfl | rfl | rfl | rfl | ⟨e,he,inRow⟩
    · exact atLeft false
    · exact atLeft true
    · exact atRight false
    · exact atRight true
    · rcases inRow with rfl | rfl | impossible
      · exact atRow e he false
      · exact atRow e he true
      · exact (List.not_mem_nil impossible).elim

def seen (rs : Bank) (a : Nat → Bool) (x : Ticket) : Bool :=
  rs.any fun r => (r.1 == x) && AffineRows.test r.2 a

private theorem seen_exact (rs : Bank) (a : Nat → Bool) (x : Ticket) :
    seen rs a x = true ↔ ∃ r ∈ rs,r.1 = x ∧ r.2.Holds a := by
  simp [seen,List.any_eq_true,AffineRows.test_exact]

theorem fits_seen (rs : Bank) (a : Nat → Bool) (b : Bits) :
    Fits rs a b ↔ ∀ x,seen rs a x = true → read x.1 b = x.2 := by
  constructor
  · intro fit x on
    obtain ⟨r,hr,rfl,active_⟩ := (seen_exact rs a x).mp on
    exact fit r hr active_
  · intro fit r hr yes
    exact fit r.1 ((seen_exact rs a r.1).mpr ⟨r,hr,rfl,yes⟩)

def checked (g : Rows) (rs : Bank) : Bool :=
  rs.all fun x =>
    (!badOne x.1 || incompatible g x.2 []) &&
    rs.all fun y =>
      (!badTwo x.1 y.1 || incompatible g x.2 y.2) &&
      rs.all fun z => !badThree x.1 y.1 z.1 || incompatible g x.2 (y.2 ++ z.2)

theorem checked_exact (g : Rows) (rs : Bank) :
    checked g rs = true ↔ ∀ a,g.Holds a → ∃ b,Fits rs a b := by
  classical
  have conditional (x y : Bool) : (!x || y) = true ↔ x = true → y = true := by cases x <;> simp
  simp only [checked,List.all_eq_true,Bool.and_eq_true,conditional,incompatible_exact,holds_append]
  constructor
  · intro good a model
    by_contra no
    have bad := (finite_conflicts (seen rs a)).mp
      (fun ⟨b,h⟩ => no ⟨b,(fits_seen rs a b).mpr h⟩)
    rcases bad with ⟨i,iv,one⟩ | ⟨i,j,iv,jv,two⟩ | ⟨i,j,k,iv,jv,kv,three⟩
    · obtain ⟨x,hx,rfl,on⟩ := (seen_exact ..).mp iv
      exact (good x hx).1 one ⟨a,model,on,fun _ hv => (List.not_mem_nil hv).elim⟩
    · obtain ⟨x,hx,rfl,on⟩ := (seen_exact ..).mp iv
      obtain ⟨y,hy,rfl,byes⟩ := (seen_exact ..).mp jv
      exact ((good x hx).2 y hy).1 two ⟨a,model,on,byes⟩
    · obtain ⟨x,hx,rfl,on⟩ := (seen_exact ..).mp iv
      obtain ⟨y,hy,rfl,byes⟩ := (seen_exact ..).mp jv
      obtain ⟨z,hz,rfl,cyes⟩ := (seen_exact ..).mp kv
      exact ((good x hx).2 y hy).2 z hz three ⟨a,model,on,byes,cyes⟩
  · intro possible x hx
    have notBad (a : Nat → Bool) (model : g.Holds a) : ¬ Obstruction (seen rs a) := by
      obtain ⟨b,yes⟩ := possible a model
      exact fun bad => ((finite_conflicts (seen rs a)).mpr bad) ⟨b,(fits_seen rs a b).mp yes⟩
    have activeRule (a : Nat → Bool) (x : Rule) (hx : x ∈ rs) (yes : x.2.Holds a) :
        seen rs a x.1 = true := (seen_exact ..).mpr ⟨x,hx,rfl,yes⟩
    refine ⟨?_,fun y hy => ⟨?_,?_⟩⟩
    · rintro one ⟨a,model,on,_⟩
      exact notBad a model (Or.inl ⟨x.1,activeRule a x hx on,one⟩)
    · rintro two ⟨a,model,on,byes⟩
      exact notBad a model (Or.inr (Or.inl ⟨x.1,y.1,activeRule a x hx on,activeRule a y hy byes,two⟩))
    · rintro z hz three ⟨a,model,on,byes,cyes⟩
      exact notBad a model (Or.inr (Or.inr
        ⟨x.1,y.1,z.1,activeRule a x hx on,activeRule a y hy byes,activeRule a z hz cyes,three⟩))

def admitted (k : Nat) (g : Rows) : Bool :=
  let K := normalized k g
  (choosePair k K).elim false fun p => checked g (rules k p K)

theorem admitted_exact {k : Nat} {g : Rows} :
    admitted k g = true ↔ (choosePair k (normalized k g)).isSome = true ∧
      ∀ a,g.Holds a → Repair k g a := by
  dsimp only [admitted]
  cases h : choosePair k (normalized k g) with
  | none => simp
  | some p =>
    have ⟨diff,_,_,apart⟩ := choosePair_shape h
    simp only [Option.elim_some,Option.isSome_some,true_and,checked_exact]
    constructor
    · intro yes a ha
      obtain ⟨b,fit⟩ := yes a ha
      exact (repair_choice diff apart ha).mpr ⟨b,(fits_rules ..).mp fit⟩
    · intro yes a ha
      obtain ⟨b,fit⟩ := (repair_choice diff apart ha).mp (yes a ha)
      exact ⟨b,(fits_rules ..).mpr fit⟩

theorem erase_with_exterior {k : Nat} {g : Rows} (yes : admitted k g = true) {f : CNF Nat}
    (outside : ∀ v ∈ f.vars,v ∉ targetNames k) : Satisfiable (g,board k ++ f) ↔ Satisfiable (g,f) := by
  constructor
  · rintro ⟨a,rows,ordinary⟩
    have conjunct : ((board k).eval a && f.eval a) = true := by
      simpa only [CNF.eval_append] using ordinary
    exact ⟨a,rows,(Bool.and_eq_true_iff.mp conjunct).2⟩
  · rintro ⟨a,rows,ordinary⟩
    obtain ⟨b,agree,hb,ok⟩ := (admitted_exact.mp yes).2 a rows
    have same : f.eval b = f.eval a := CNF.eval_congr (fun v hv => agree v (outside v hv))
    exact ⟨b,hb,by simp [CNF.eval_append,ok,same,ordinary]⟩

def attempt (s : State) : Option Bool :=
  let k := s.2.length
  if s.2 = board k then
    if admitted k s.1 then some (XORSAT.solve s.1) else none
  else none

theorem attempt_exact {s : State} {b : Bool} (out : attempt s = some b) :
    b = true ↔ Satisfiable s := by
  let k := s.2.length
  dsimp only [attempt] at out
  split at out
  · rename_i shape
    split at out
    · rename_i yes
      change s.2 = board k at shape
      have same : Satisfiable s ↔ Satisfiable (s.1,board k ++ []) := by
        obtain ⟨g,f⟩ := s
        dsimp only at shape ⊢
        rw [shape,List.append_nil]
      have aff : XORSAT.Satisfiable s.1 ↔ Satisfiable (s.1, ([] : CNF Nat)) := by
        simp [XORSAT.Satisfiable,Satisfiable,CNF.eval_nil]
      have emptyOutside : ∀ v ∈ CNF.vars ([] : CNF Nat), v ∉ targetNames k := by
        intro v hv
        obtain ⟨r,hr,_,_⟩ := CNF.mem_vars.mp hv
        exact (List.not_mem_nil hr).elim
      have erase := erase_with_exterior yes emptyOutside
      rw [← Option.some.inj out,XORSAT.solve_eq_true_iff]
      exact aff.trans (erase.symm.trans same.symm)
    · contradiction
  · contradiction

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt s).orElse (fun _ => ParityHub.solveMixed cap s)

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => ParityHub.solveMixed_exact) out

#print axioms finite_conflicts
#print axioms rowRule_exact
#print axioms fits_rules
#print axioms checked_exact
#print axioms admitted_exact
#print axioms erase_with_exterior
#print axioms attempt_exact
#print axioms solveMixed_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityPair

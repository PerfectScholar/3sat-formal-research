import ResidualNonGrowingPivotOverlapSaturation
import ResidualTwoTerminalProjection

namespace CanonicalResidual.NonGrowingPivot.Overlap.TwoShared

open Cslib.Logic.PL
open PropagationRepair (opposite)

set_option maxHeartbeats 1500000

abbrev Pair := Lit × Lit
abbrev Job := Pair × (Pair × Pair)
abbrev Choice := Job × Bool
abbrev Names := List Nat

def arm (hub port : Pair) : CNF Nat :=
  packet (hub.1,hub.2,port.1) port.2

def bank (q : Job) : CNF Nat := arm q.1 q.2.1 ++ arm q.1 q.2.2

def equality (q : Job) : CNF Nat :=
  packet (q.2.1.1,q.2.1.2,opposite q.2.2.1) (opposite q.2.2.2)

def side (q : Job) : CNF Nat := mirrored q.1.2 q.2.1.1 q.2.1.2

def interior (c : Choice) : Names :=
  if c.2 then [c.1.1.1.1,c.1.1.2.1] else [c.1.1.1.1]

def summary (c : Choice) : CNF Nat :=
  if c.2 then equality c.1 else side c.1 ++ equality c.1

def ports (q : Job) : List Lit := [q.2.1.1,q.2.1.2,q.2.2.1,q.2.2.2]

def layout (q : Job) : Bool :=
  (q.1.1.1 != q.1.2.1) &&
    (ports q).all fun l => l.1 != q.1.1.1 && l.1 != q.1.2.1

private theorem layout_spec {q : Job} (ok : layout q = true) :
    q.1.1.1 ≠ q.1.2.1 ∧ ∀ l ∈ ports q, l.1 ≠ q.1.1.1 ∧ l.1 ≠ q.1.2.1 := by
  simpa [layout,List.all_eq_true] using ok

def sum (a : Nat → Bool) (p : Pair) : Nat := weight (p.1.eval a) + weight (p.2.eval a)

private theorem weight_le_one (a : Nat → Bool) (l : Lit) : weight (l.eval a) ≤ 1 := by
  cases l.eval a <;> decide

private theorem opposite_weight (a : Nat → Bool) (l : Lit) :
    weight ((opposite l).eval a) + weight (l.eval a) = 1 := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases h : a v <;> simp [opposite,Literal.eval,h,weight]

theorem bank_count (q : Job) (a : Nat → Bool) :
    (bank q).eval a = true ↔
      sum a q.1 + sum a q.2.1 = 2 ∧ sum a q.1 + sum a q.2.2 = 2 := by
  rw [bank,CNF.eval_append,Bool.and_eq_true,arm,packet_count,arm,packet_count]
  simp only [sum,Nat.add_assoc]

theorem equality_count (q : Job) (a : Nat → Bool) :
    (equality q).eval a = true ↔ sum a q.2.1 = sum a q.2.2 := by
  rw [equality,packet_count]
  have x := opposite_weight a q.2.2.1
  have y := opposite_weight a q.2.2.2
  dsimp only [sum]
  omega

private theorem mirrored_count (x y z : Lit) (a : Nat → Bool) :
    (mirrored x y z).eval a = true ↔
      1 ≤ weight (x.eval a) + weight (y.eval a) + weight (z.eval a) ∧
      weight (x.eval a) + weight (y.eval a) + weight (z.eval a) ≤ 2 := by
  have opp (l : Lit) : (opposite l).eval a = !l.eval a := by
    obtain ⟨v,b⟩ := l
    cases b <;> cases h : a v <;> simp [opposite,Literal.eval,h]
  cases hx : x.eval a <;> cases hy : y.eval a <;> cases hz : z.eval a <;>
    simp [mirrored,CNF.eval_cons,Clause.eval_cons,opp,hx,hy,hz,weight]

theorem side_count (q : Job) (a : Nat → Bool) :
    (side q).eval a = true ↔
      1 ≤ weight (q.1.2.eval a) + sum a q.2.1 ∧
      weight (q.1.2.eval a) + sum a q.2.1 ≤ 2 := by
  simpa only [side,sum,Nat.add_assoc] using mirrored_count q.1.2 q.2.1.1 q.2.1.2 a

private def writeLit (a : Nat → Bool) (l : Lit) (b : Bool) : Nat → Bool :=
  Function.update a l.1 (if b then l.2 else !l.2)

private theorem read_on (a : Nat → Bool) (l : Lit) (b : Bool) :
    l.eval (writeLit a l b) = b := by
  cases b <;> obtain ⟨v,s⟩ := l <;> cases s <;> simp [writeLit,Literal.eval]

private theorem read_off (a : Nat → Bool) (x l : Lit) (b : Bool) (away : x.1 ≠ l.1) :
    x.eval (writeLit a l b) = x.eval a := by
  simp [writeLit,Literal.eval,Function.update_of_ne away]

theorem summary_exact {c : Choice} (ok : layout c.1 = true) (a : Nat → Bool) :
    (summary c).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ interior c,b v = a v) ∧ (bank c.1).eval b = true := by
  obtain ⟨q,both⟩ := c
  obtain ⟨hubs,off⟩ := layout_spec ok
  have left1 := off q.2.1.1 (by simp [ports])
  have left2 := off q.2.1.2 (by simp [ports])
  have right1 := off q.2.2.1 (by simp [ports])
  have right2 := off q.2.2.2 (by simp [ports])
  constructor
  · intro yes
    cases both with
    | false =>
      obtain ⟨fits,eq⟩ := Bool.and_eq_true_iff.mp
        (show ((side q).eval a && (equality q).eval a) = true by
          simpa only [summary,Bool.false_eq_true,ite_false,CNF.eval_append] using yes)
      have range := (side_count q a).mp fits
      have equal := (equality_count q a).mp eq
      let bit := decide (weight (q.1.2.eval a) + sum a q.2.1 = 1)
      let b := writeLit a q.1.1 bit
      refine ⟨b,?_,(bank_count q b).mpr ?_⟩
      · intro v outer
        have ne : v ≠ q.1.1.1 := by simpa [interior] using outer
        exact Function.update_of_ne ne _ _
      · have first : sum b q.2.1 = sum a q.2.1 := by
          simp only [sum,b,read_off a _ _ _ left1.1,read_off a _ _ _ left2.1]
        have second : sum b q.2.2 = sum a q.2.2 := by
          simp only [sum,b,read_off a _ _ _ right1.1,read_off a _ _ _ right2.1]
        have head : sum b q.1 = weight bit + weight (q.1.2.eval a) := by
          simp only [sum,b,read_on,read_off a _ _ _ (Ne.symm hubs)]
        rw [first,second,head,← equal]
        by_cases isOne : weight (q.1.2.eval a) + sum a q.2.1 = 1
        · have w : weight bit = 1 := by
            have h : bit = true := decide_eq_true isOne
            rw [h]
            rfl
          omega
        · have w : weight bit = 0 := by
            have h : bit = false := Bool.eq_false_iff.mpr (fun yes => isOne (of_decide_eq_true yes))
            rw [h]
            rfl
          omega
    | true =>
      have equal := (equality_count q a).mp (show (equality q).eval a = true by simpa [summary] using yes)
      let x := decide (sum a q.2.1 < 2)
      let y := decide (sum a q.2.1 = 0)
      let inner := writeLit a q.1.1 x
      let b := writeLit inner q.1.2 y
      refine ⟨b,?_,(bank_count q b).mpr ?_⟩
      · intro v outer
        have ne : v ≠ q.1.1.1 ∧ v ≠ q.1.2.1 := by simpa [interior] using outer
        simp [b,inner,writeLit,Function.update_of_ne ne.1,Function.update_of_ne ne.2]
      · have first : sum b q.2.1 = sum a q.2.1 := by
          simp only [sum,b,inner,read_off _ _ _ _ left1.2,read_off _ _ _ _ left2.2,
            read_off _ _ _ _ left1.1,read_off _ _ _ _ left2.1]
        have second : sum b q.2.2 = sum a q.2.2 := by
          simp only [sum,b,inner,read_off _ _ _ _ right1.2,read_off _ _ _ _ right2.2,
            read_off _ _ _ _ right1.1,read_off _ _ _ _ right2.1]
        have head : sum b q.1 = weight x + weight y := by
          simp only [sum,b,inner,read_off _ _ _ _ hubs,read_on]
        have small : sum a q.2.1 ≤ 2 := by
          have l := weight_le_one a q.2.1.1
          have r := weight_le_one a q.2.1.2
          unfold sum
          omega
        rw [first,second,head,← equal]
        by_cases zero : sum a q.2.1 = 0
        · simp [x,y,weight,zero]
        by_cases two : sum a q.2.1 = 2
        · simp [x,y,weight,two]
        have one : sum a q.2.1 = 1 := by omega
        simp [x,y,weight,one]
  · rintro ⟨b,agree,mod⟩
    have agreePort (l : Lit) (h : l ∈ ports q) : l.eval b = l.eval a := by
      unfold Literal.eval
      rw [agree l.1]
      have away := off l h
      cases both <;> simp [interior,away.1,away.2]
    have leftEq : sum b q.2.1 = sum a q.2.1 := by
      rw [sum,sum,agreePort _ (by simp [ports]),agreePort _ (by simp [ports])]
    have rightEq : sum b q.2.2 = sum a q.2.2 := by
      rw [sum,sum,agreePort _ (by simp [ports]),agreePort _ (by simp [ports])]
    obtain ⟨left,right⟩ := (bank_count q b).mp mod
    rw [leftEq] at left
    rw [rightEq] at right
    have equal : (equality q).eval a = true := (equality_count q a).mpr (by omega)
    cases both with
    | true => simpa [summary] using equal
    | false =>
      have agreesSecond : q.1.2.eval b = q.1.2.eval a := by
        unfold Literal.eval
        rw [agree q.1.2.1 (by simp [interior,Ne.symm hubs])]
      have small := weight_le_one b q.1.1
      have fits : (side q).eval a = true := by
        apply (side_count q a).mpr
        change weight (q.1.1.eval b) + weight (q.1.2.eval b) + sum a q.2.1 = 2 at left
        rw [agreesSecond] at left
        omega
      simpa [summary,CNF.eval_append,equal] using fits

def claimed (q : Job) (r : Clause Nat) : Bool := (bank q).any (sameLiterals r)

def kept (f : CNF Nat) (q : Job) : CNF Nat := f.filter fun r => !claimed q r

def privateCheck (f : CNF Nat) (c : Choice) : Bool :=
  (kept f c.1).all fun r => !TwoTerminal.touches (interior c) r

def benefit (f : CNF Nat) (c : Choice) : Bool :=
  decide ((kept f c.1).length + (summary c).length < f.length)

def applyChoice (f : CNF Nat) (c : Choice) : CNF Nat := kept f c.1 ++ summary c

private theorem split_exact (f : CNF Nat) (q : Job) (cover : covered f (bank q) = true)
    (a : Nat → Bool) :
    f.eval a = true ↔ (kept f q).eval a = true ∧ (bank q).eval a = true := by
  constructor
  · intro mod
    exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp mod r (List.mem_filter.mp hr).1),covered_exact cover mod⟩
  · rintro ⟨outside,inside⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases removable : claimed q r
    · exact (CNF.eval_eq_true_iff ..).mp outside r (List.mem_filter.mpr ⟨hr,by simp [removable]⟩)
    · obtain ⟨s,hs,eq⟩ := List.any_eq_true.mp removable
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp inside s hs)
      exact (Clause.eval_eq_true_iff ..).mpr
        ⟨l,List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp eq).2 l hl),yes⟩

theorem apply_exact {f : CNF Nat} {c : Choice} (shape : layout c.1 = true)
    (cover : covered f (bank c.1) = true) (safe : privateCheck f c = true) (a : Nat → Bool) :
    (applyChoice f c).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ interior c,b v = a v) ∧ f.eval b = true := by
  have equalOutside {b : Nat → Bool} (agree : ∀ v ∉ interior c,b v = a v) :
      (kept f c.1).eval b = (kept f c.1).eval a := by
    apply CNF.eval_congr
    intro v seen
    obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp seen
    apply agree v
    intro inside
    have blocked := List.all_eq_true.mp safe r hr
    have touch := (TwoTerminal.touches_iff ..).mpr ⟨(v,s),hl,inside⟩
    simp [touch] at blocked
  simp only [applyChoice,CNF.eval_append,Bool.and_eq_true,summary_exact shape]
  constructor
  · rintro ⟨outside,b,agree,model⟩
    exact ⟨b,agree,(split_exact f c.1 cover b).mpr ⟨(equalOutside agree).trans outside,model⟩⟩
  · rintro ⟨b,agree,model⟩
    obtain ⟨left,right⟩ := (split_exact f c.1 cover b).mp model
    exact ⟨(equalOutside agree).symm.trans left,b,agree,right⟩

abbrev FormulaJob := CNF Nat × Job
abbrev RootInput := CNF Nat × Nat

/-- Recognizer and cost guards shared by both choices of interior. -/
def ready (p : FormulaJob) : Bool := layout p.2 && covered p.1 (bank p.2)

def acceptable (f : CNF Nat) (c : Choice) : Bool := privateCheck f c && benefit f c

def offer (p : FormulaJob) : Option Choice :=
  if ready p then
    if acceptable p.1 (p.2,true) then some (p.2,true)
    else if acceptable p.1 (p.2,false) then some (p.2,false)
    else none
  else none

/-- Mirror symmetry permits using the positive sign of the root for both arms. -/
def rootRows (p : RootInput) : CNF Nat := p.1.filter fun r => r.contains (p.2,true)

def signature (p : RootInput) : List Lit :=
  ((rootRows p).flatten.filter fun l => l.1 != p.2).dedup

/-- Choose the common port and one of the three pairings of the other four literals. -/
def orders : List (List Nat) :=
  [[0,1,2,3,4],
   [0,1,3,2,4],
   [0,1,4,2,3],
   [1,0,2,3,4],
   [1,0,3,2,4],
   [1,0,4,2,3],
   [2,0,1,3,4],
   [2,0,3,1,4],
   [2,0,4,1,3],
   [3,0,1,2,4],
   [3,0,2,1,4],
   [3,0,4,1,2],
   [4,0,1,2,3],
   [4,0,2,1,3],
   [4,0,3,1,2]]

theorem orders_count : orders.length = 15 := rfl

def orderLiterals (xs : List Lit) (order : List Nat) : List Lit :=
  order.map fun i => (xs.drop i).headD (0,false)

def form (root : Nat) (xs : List Lit) : Job :=
  let l (i : Nat) := (xs.drop i).headD (0,false)
  (((root,true),l 0),((l 1,l 2),(l 3,l 4)))

def attempt (p : (RootInput × List Lit) × List Nat) : Option Choice :=
  offer (p.1.1.1,form p.1.1.2 (orderLiterals p.1.2 p.2))

def chooseRoot (p : RootInput) : Option Choice :=
  let sig := signature p
  if sig.length == 5 then orders.findSome? fun order => attempt ((p,sig),order)
  else none

def pick (f : CNF Nat) : Option Choice := f.distinctVars.findSome? fun n => chooseRoot (f,n)

private theorem offer_spec {p : FormulaJob} {c : Choice} (h : offer p = some c) :
    c.1 = p.2 ∧ ready p = true ∧ acceptable p.1 c = true := by
  by_cases gate : ready p = true
  · by_cases both : acceptable p.1 (p.2,true) = true
    · have eq : (p.2,true) = c := by simpa [offer,gate,both] using h
      subst c
      exact ⟨rfl,gate,both⟩
    · by_cases first : acceptable p.1 (p.2,false) = true
      · have eq : (p.2,false) = c := by simpa [offer,gate,both,first] using h
        subst c
        exact ⟨rfl,gate,first⟩
      · simp [offer,gate,both,first] at h
  · simp [offer,gate] at h

theorem pick_spec {f : CNF Nat} {c : Choice} (h : pick f = some c) :
    layout c.1 = true ∧ covered f (bank c.1) = true ∧
      privateCheck f c = true ∧ benefit f c = true := by
  obtain ⟨n,_,found⟩ := List.exists_of_findSome?_eq_some h
  by_cases fits : (signature (f,n)).length == 5
  · have selected : orders.findSome? (fun pi => attempt (((f,n),signature (f,n)),pi)) = some c := by
      simpa [chooseRoot,fits] using found
    obtain ⟨pi,_,got⟩ := List.exists_of_findSome?_eq_some selected
    obtain ⟨same,ready,accept⟩ := offer_spec got
    obtain ⟨shape,cover⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨safe,cheap⟩ := Bool.and_eq_true_iff.mp accept
    exact ⟨same.symm ▸ shape,same.symm ▸ cover,safe,cheap⟩
  · simp [chooseRoot,fits] at found

def step (f : CNF Nat) : CNF Nat :=
  (pick f).elim f (applyChoice f)

theorem picked_exact {f : CNF Nat} {c : Choice} (h : pick f = some c) (a : Nat → Bool) :
    (step f).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ interior c,b v = a v) ∧ f.eval b = true := by
  obtain ⟨shape,cover,safe,_⟩ := pick_spec h
  simpa [step,h] using apply_exact shape cover safe a

theorem picked_decreases {f : CNF Nat} {c : Choice} (h : pick f = some c) :
    (step f).length < f.length := by
  simpa [step,h,applyChoice] using of_decide_eq_true (pick_spec h).2.2.2

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases h : pick f with
  | none => simp [step,h]
  | some c =>
    constructor
    · rintro ⟨a,mod⟩
      obtain ⟨b,_,yes⟩ := (picked_exact h a).mp mod
      exact ⟨b,yes⟩
    · rintro ⟨b,mod⟩
      exact ⟨b,(picked_exact h b).mpr ⟨b,fun _ _ => rfl,mod⟩⟩

end CanonicalResidual.NonGrowingPivot.Overlap.TwoShared

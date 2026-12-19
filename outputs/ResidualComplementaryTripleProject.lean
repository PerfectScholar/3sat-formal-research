import ResidualComplementaryTripleRead
import ResidualTransversalSplitGroups

/-! Contract the equivalent private fragment while preserving all assignments on its boundary. -/
namespace CanonicalResidual.ComplementaryTriple

open Cslib.Logic.PL

def touches (k : Anchor) (r : Clause Nat) : Bool := r.any (fun l => privateName k l.1)

def sealed (k : Anchor) (r : Clause Nat) : Bool := r.all (fun l => privateName k l.1)

def remainder (k : Anchor) (f : CNF Nat) : CNF Nat := f.filter (fun r => !touches k r)

def closed (k : Anchor) (f : CNF Nat) : CNF Nat := f.filter (fun r => touches k r && sealed k r)

def crossing (k : Anchor) (f : CNF Nat) : CNF Nat := f.filter (fun r => touches k r && !sealed k r)

def isAnchor (k : Anchor) (r : Clause Nat) : Bool := sameRow r (headRow k)

def isOpposite (k : Anchor) (r : Clause Nat) : Bool := sameRow r ((headRow k).map flip)

def closedOK (k : Anchor) (f : CNF Nat) : Bool :=
  let core := closed k f
  core.any (isAnchor k) && core.any (isOpposite k) && core.all (fun r => isAnchor k r || isOpposite k r)

def ready (k : Anchor) (f : CNF Nat) : Bool :=
  let cs := crossing k f
  distinct k && closedOK k f && (cs.length == 3) && cs.all (linkOK k)

def getRow (f : CNF Nat) (i : Nat) : Clause Nat := f[i]?.getD []

def contract (k : Anchor) (f : CNF Nat) : CNF Nat :=
  let cs := crossing k f
  let x := readLink k (getRow cs 0)
  let y := readLink k (getRow cs 1)
  let z := readLink k (getRow cs 2)
  if extension x.2 y.2 z.2 false false false then remainder k f
  else [x.1,y.1,z.1] :: remainder k f

def tryAnchor (k : Anchor) (f : CNF Nat) : Option (CNF Nat) := if ready k f then some (contract k f) else none

def anchorOf (r : Clause Nat) : Anchor := (getLit r 0,getLit r 1,getLit r 2)

def pickAnchor (f : CNF Nat) : Option (Clause Nat) :=
  (f.filter (fun r => r.length == 3)).find? (fun r => ready (anchorOf r) f)

def tryContract (f : CNF Nat) : Option (CNF Nat) := (pickAnchor f).map (fun r => contract (anchorOf r) f)

private theorem split_eval (k : Anchor) (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = true ↔ (remainder k f).eval a = true ∧ (closed k f).eval a = true ∧ (crossing k f).eval a = true := by
  simp only [CNF.eval_eq_true_iff,remainder,closed,crossing,List.mem_filter]
  constructor
  · intro yes
    exact ⟨fun r h => yes r h.1,fun r h => yes r h.1,fun r h => yes r h.1⟩
  · rintro ⟨rest,inner,across⟩ r used
    cases h : touches k r
    · exact rest r ⟨used,by simp [h]⟩
    · cases s : sealed k r
      · exact across r ⟨used,by simp [h,s]⟩
      · exact inner r ⟨used,by simp [h,s]⟩

private theorem closed_eval {k : Anchor} {f : CNF Nat} (ready : closedOK k f = true) (a : Nat → Bool) :
    (closed k f).eval a = true ↔ readPhase k a ∈ phases := by
  have h := ready
  simp only [closedOK,Bool.and_eq_true,List.any_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨p,pMem,pOk⟩,⟨q,qMem,qOk⟩⟩,every⟩ := h
  rw [CNF.eval_eq_true_iff]
  have tests : readPhase k a ∈ phases ↔
      Clause.eval a (headRow k) = true ∧ Clause.eval a ((headRow k).map flip) = true := by
    rw [anchor_eval,opposite_eval]
    exact phase_mem ..
  rw [tests]
  constructor
  · intro old
    exact ⟨(sameRow_eval pOk a).symm.trans (old p pMem),(sameRow_eval qOk a).symm.trans (old q qMem)⟩
  · rintro ⟨left,right⟩ r used
    rcases Bool.or_eq_true_iff.mp (every r used) with pos | neg
    · exact (sameRow_eval pos a).trans left
    · exact (sameRow_eval neg a).trans right

def Agree (k : Anchor) (a b : Nat → Bool) : Prop := ∀ v, privateName k v = false → a v = b v

private theorem agree_lit {k : Anchor} {a b : Nat → Bool} (same : Agree k a b) {l : Literal Nat}
    (outside : privateName k l.1 = false) : l.eval a = l.eval b := by
  simp only [Literal.eval,same _ outside]

private theorem agree_remainder {k : Anchor} {f : CNF Nat} {a b : Nat → Bool} (same : Agree k a b) :
    (remainder k f).eval a = true ↔ (remainder k f).eval b = true := by
  have eqOn (r : Clause Nat) (used : r ∈ remainder k f) : Clause.eval a r = Clause.eval b r := by
    have drop := (List.mem_filter.mp used).2
    have test : touches k r = false := by simpa only [Bool.not_eq_true'] using drop
    have outside (l : Literal Nat) (found : l ∈ r) : privateName k l.1 = false := by
      exact Bool.eq_false_iff.mpr (fun on => by
        have yes : touches k r = true := List.any_eq_true.mpr ⟨l,found,on⟩
        simp [test] at yes)
    apply Bool.eq_iff_iff.mpr
    rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l,seen,holds⟩
      exact ⟨l,seen,(same _ (outside l seen)).symm.trans holds⟩
    · rintro ⟨l,seen,holds⟩
      exact ⟨l,seen,(same _ (outside l seen)).trans holds⟩
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  exact ⟨fun h r used => (eqOn r used).symm.trans (h r used),fun h r used => (eqOn r used).trans (h r used)⟩

theorem contract_exact {k : Anchor} {f : CNF Nat} (certified : ready k f = true) (a : Nat → Bool) :
    (contract k f).eval a = true ↔ ∃ b : Nat → Bool, Agree k b a ∧ f.eval b = true := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at certified
  obtain ⟨⟨⟨apart,core⟩,size⟩,check⟩ := certified
  obtain ⟨p,q,r,rows⟩ := ConflictTransversal.Squares.triple_of_length size
  let x := readLink k p
  let y := readLink k q
  let z := readLink k r
  have checkedP := check p (by simp [rows])
  have checkedQ := check q (by simp [rows])
  have checkedR := check r (by simp [rows])
  have three (b : Nat → Bool) : (crossing k f).eval b = true ↔
      (x.1.eval b || pass (readPhase k b) x.2) = true ∧
      (y.1.eval b || pass (readPhase k b) y.2) = true ∧
      (z.1.eval b || pass (readPhase k b) z.2) = true := by
    rw [rows]
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_true,
      readLink_eval checkedP b,readLink_eval checkedQ b,readLink_eval checkedR b,x,y,z]
  have same (b : Nat → Bool) (agree : Agree k b a) :
      x.1.eval b = x.1.eval a ∧ y.1.eval b = y.1.eval a ∧ z.1.eval b = z.1.eval a :=
    ⟨agree_lit agree (readLink_exterior checkedP),agree_lit agree (readLink_exterior checkedQ),
      agree_lit agree (readLink_exterior checkedR)⟩
  have output : (contract k f).eval a = true ↔
      (remainder k f).eval a = true ∧ extension x.2 y.2 z.2 (x.1.eval a) (y.1.eval a) (z.1.eval a) = true := by
    rw [extension_exact _ _ _ (readLink_valid checkedP) (readLink_valid checkedQ) (readLink_valid checkedR)]
    rw [contract,rows]
    change CNF.eval a (if extension x.2 y.2 z.2 false false false then remainder k f else
      [x.1,y.1,z.1] :: remainder k f) = true ↔ _
    cases extension x.2 y.2 z.2 false false false <;>
      simp [CNF.eval_cons,Clause.eval_cons,Bool.and_comm,Bool.or_assoc]
  rw [output]
  constructor
  · rintro ⟨remainderOn,possible⟩
    obtain ⟨s,inside,pOn,qOn,rOn⟩ := extension_spec.mp possible
    let b := setPhase k s a
    have agree : Agree k b a := fun _ no => setPhase_external no
    have phase : readPhase k b = s := setPhase_read apart s a
    obtain ⟨xp,yp,zp⟩ := same b agree
    refine ⟨b,agree,(split_eval k f b).mpr ⟨(agree_remainder agree).mpr remainderOn,?_,?_⟩⟩
    · exact (closed_eval core b).mpr (phase ▸ inside)
    · apply (three b).mpr
      rw [phase,xp,yp,zp]
      exact ⟨pOn,qOn,rOn⟩
  · rintro ⟨b,agree,model⟩
    obtain ⟨rest,internal,across⟩ := (split_eval k f b).mp model
    refine ⟨(agree_remainder agree).mp rest,extension_spec.mpr ⟨readPhase k b,(closed_eval core b).mp internal,?_⟩⟩
    have on := (three b).mp across
    obtain ⟨xp,yp,zp⟩ := same b agree
    rwa [xp,yp,zp] at on

theorem tryAnchor_exact {k : Anchor} {f g : CNF Nat} (hit : tryAnchor k f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  by_cases ok : ready k f = true
  · have same : contract k f = g := by simpa [tryAnchor,ok] using hit
    subst g
    constructor
    · rintro ⟨a,on⟩
      obtain ⟨b,_,model⟩ := (contract_exact ok a).mp on
      exact ⟨b,model⟩
    · rintro ⟨a,model⟩
      exact ⟨a,(contract_exact ok a).mpr ⟨a,fun _ _ => rfl,model⟩⟩
  · simp [tryAnchor,ok] at hit

theorem tryContract_cert {f g : CNF Nat} (hit : tryContract f = some g) :
    ∃ k, ready k f = true ∧ contract k f = g := by
  cases found : pickAnchor f with
  | none => simp [tryContract,found] at hit
  | some r =>
    have ok : ready (anchorOf r) f = true := List.find?_some (p := fun q => ready (anchorOf q) f) found
    exact ⟨anchorOf r,ok,by simpa [tryContract,found] using hit⟩

theorem tryContract_exact {f g : CNF Nat} (hit : tryContract f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨k,ok,same⟩ := tryContract_cert hit
  exact tryAnchor_exact (show tryAnchor k f = some g by simp [tryAnchor,ok,same])

end CanonicalResidual.ComplementaryTriple

#print axioms CanonicalResidual.ComplementaryTriple.contract_exact
#print axioms CanonicalResidual.ComplementaryTriple.tryContract_exact

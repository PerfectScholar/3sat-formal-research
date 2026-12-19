import ResidualGuardSupportFoldingDiscovery

namespace CanonicalResidual.GuardSupport.SourceProjection

open Cslib.Logic.PL
open Folding (pairRow pairRow_exact)

abbrev Signal := Literal Nat
abbrev Pivot := Signal × Signal

def flip (l : Signal) : Signal := (l.1,!l.2)

def recover (t : Folding.Pivot Signal) : Pivot :=
  (t.1, if t.2.1 = flip t.1 then t.2.2 else t.2.1)

structure Safe (f : CNF Nat) (p : Pivot) : Prop where
  different : p.1.1 ≠ p.2.1
  gate : ∃ r ∈ f, pairRow r p.1 p.2 = true
  covered : ∀ r ∈ f, p.1 ∈ r → flip p.1 ∈ r ∨ p.2 ∈ r

private theorem flip_eval (l : Signal) (a : Nat → Bool) : (flip l).eval a = !l.eval a := by
  rcases l with ⟨v,b⟩
  cases b <;> cases e : a v <;> simp [flip,Literal.eval,e]

theorem same_name {x y : Signal} (same : x.1 = y.1) (different : x ≠ y) : y = flip x := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  change i = j at same
  subst j
  cases a <;> cases b <;> simp_all [flip]

private theorem mem_anchor {v : Nat} {l : Signal} (h : l ∈ alternatives v) : l.1 = v := by
  rcases List.mem_cons.mp h with first | rest
  · exact congrArg Prod.fst first
  · exact congrArg Prod.fst (List.mem_singleton.mp rest)

private theorem name_in_source {f : CNF Nat} {r : Clause Nat} {l : Signal}
    (rIn : r ∈ f) (lIn : l ∈ r) : l.1 ∈ f.distinctVars :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,rIn,l.2,lIn⟩)

private theorem anchor_present {f : CNF Nat} {l : Signal} (present : l.1 ∈ f.distinctVars) :
    alternatives l.1 ∈ (prepare f).1 :=
  List.mem_append.mpr (.inl (List.mem_map.mpr ⟨l.1,present,rfl⟩))

private theorem in_anchor (l : Signal) : l ∈ alternatives l.1 ∧ flip l ∈ alternatives l.1 := by
  rcases l with ⟨_,b⟩
  cases b <;> simp [alternatives,flip]

private theorem anchor_pair (l : Signal) : pairRow (alternatives l.1) l (flip l) = true := by
  obtain ⟨x,y⟩ := in_anchor l
  refine pairRow_exact.mpr ⟨x,y,?_⟩
  rcases l with ⟨v,b⟩
  cases b <;> simp [alternatives,flip]

private theorem gate_is_source {f : CNF Nat} {r : Clause Nat} {v w : Signal}
    (h : v.1 ≠ w.1) (used : r ∈ (prepare f).1) (gate : pairRow r v w = true) : r ∈ f := by
  rcases List.mem_append.mp used with anchor | source
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp anchor
    obtain ⟨inV,inW,_⟩ := pairRow_exact.mp gate
    exact (h ((mem_anchor inV).trans (mem_anchor inW).symm)).elim
  · exact source

private theorem recover_oriented {f : CNF Nat} {v a b : Signal}
    (valid : Folding.Valid (prepare f).1 (v,a,b)) (other : b = flip v) : Safe f (v,a) := by
  have ne : v.1 ≠ a.1 := by
    intro same
    exact valid.ends_ne ((same_name same valid.center_ne_keep).trans other.symm)
  refine ⟨ne,?_,?_⟩
  · obtain ⟨r,used,test⟩ := valid.left
    exact ⟨r,gate_is_source ne used test,test⟩
  · intro r used on
    simpa [other,or_comm] using valid.covered r (List.mem_append_right _ used) on

theorem recover_safe {f : CNF Nat} {t : Folding.Pivot Signal}
    (valid : Folding.Valid (prepare f).1 t) : Safe f (recover t) := by
  obtain ⟨v,a,b⟩ := t
  have listed : v.1 ∈ f.distinctVars := by
    obtain ⟨r,used,test⟩ := valid.left
    have seen := (pairRow_exact.mp test).1
    rcases List.mem_append.mp used with anchor | raw
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp anchor
      exact (mem_anchor seen).symm ▸ hz
    · exact name_in_source raw seen
  have one := valid.covered (alternatives v.1) (anchor_present listed) (in_anchor v).1
  rcases one with first | second
  · have eq : a = flip v := same_name (mem_anchor (in_anchor v).1 |>.trans (mem_anchor first).symm)
      valid.center_ne_keep
    have swap : Folding.Valid (prepare f).1 (v,b,a) :=
      ⟨valid.center_ne_drop,valid.center_ne_keep,Ne.symm valid.ends_ne,valid.right,valid.left,
        fun r used hit => (valid.covered r used hit).symm⟩
    simpa [recover,eq] using recover_oriented swap eq
  · have eq : b = flip v := same_name (mem_anchor (in_anchor v).1 |>.trans (mem_anchor second).symm)
      valid.center_ne_drop
    have other : a ≠ flip v := fun h => valid.ends_ne (h.trans eq.symm)
    simpa [recover,other] using recover_oriented valid eq

theorem safe_prepared {f : CNF Nat} {p : Pivot} (safe : Safe f p) :
    Folding.Valid (prepare f).1 (p.1,flip p.1,p.2) := by
  obtain ⟨r,used,test⟩ := safe.gate
  have appears := name_in_source used (pairRow_exact.mp test).1
  have notFlip : p.1 ≠ flip p.1 := by
    rintro same
    have eq := congrArg Prod.snd same
    cases sign : p.1.2 <;> simp [flip,sign] at eq
  have notW : p.1 ≠ p.2 := fun eq => safe.different (congrArg Prod.fst eq)
  have flip_notW : flip p.1 ≠ p.2 := by
    intro eq
    have names := congrArg Prod.fst eq
    exact safe.different names
  refine ⟨notFlip,notW,flip_notW,⟨_,anchor_present appears,anchor_pair _⟩,
    ⟨r,List.mem_append_right _ used,test⟩,?_⟩
  intro rr inF on
  rcases List.mem_append.mp inF with anchor | source
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp anchor
    exact .inl ((mem_anchor on) ▸ (in_anchor p.1).2)
  · exact safe.covered rr source on

def choose (f : CNF Nat) : Option Pivot :=
  (Folding.chooseDirect (prepare f).1).map recover

theorem choose_safe {f : CNF Nat} {p : Pivot} (found : choose f = some p) : Safe f p := by
  unfold choose at found
  cases h : Folding.chooseDirect (prepare f).1 with
  | none => simp [h] at found
  | some t =>
    have eq : recover t = p := by simpa [h] using found
    rw [← eq]
    exact recover_safe (Folding.choose_valid ((Folding.chooseDirect_eq_choose _).symm.trans h))

def project (f : CNF Nat) (p : Pivot) : CNF Nat := Folding.fold f (p.1,p.2,flip p.1)

private theorem project_lit {p : Pivot} (a : Nat → Bool) {l : Signal} (away : l ≠ p.1)
    (b : Bool) (e : (flip p.1).eval (Function.update a p.1.1 b) = p.2.eval a) :
    (Folding.identify (p.1,p.2,flip p.1) l).eval a = l.eval (Function.update a p.1.1 b) := by
  by_cases same : l = flip p.1
  · subst l
    simpa [Folding.identify] using e.symm
  · have different : l.1 ≠ p.1.1 := fun h => same (same_name h.symm (Ne.symm away))
    simp [Folding.identify,same,Literal.eval,Function.update_of_ne different]

theorem project_extension {f : CNF Nat} {p : Pivot} (safe : Safe f p) (a : Nat → Bool) :
    (project f p).eval a = true ↔ ∃ b : Bool, f.eval (Function.update a p.1.1 b) = true := by
  have gateSatisfied (b : Bool) (model : f.eval (Function.update a p.1.1 b) = true) :
      p.1.eval (Function.update a p.1.1 b) = true ∨ p.2.eval a = true := by
    obtain ⟨r,used,shape⟩ := safe.gate
    obtain ⟨l,mem,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r used)
    rcases (pairRow_exact.mp shape).2.2 l mem with rfl | rfl
    · exact .inl (by simpa [Literal.eval] using truth)
    · exact .inr (by simpa [Literal.eval,Function.update_of_ne (Ne.symm safe.different)] using truth)
  constructor
  · intro reduced
    let b := if p.2.eval a then !p.1.2 else p.1.2
    have center : p.1.eval (Function.update a p.1.1 b) = !p.2.eval a := by
      change (Function.update a p.1.1 b p.1.1 == p.1.2) = !p.2.eval a
      rw [Function.update_self]
      unfold b
      cases p.2.eval a <;> cases p.1.2 <;> decide
    have opposite : (flip p.1).eval (Function.update a p.1.1 b) = p.2.eval a := by rw [flip_eval,center,Bool.not_not]
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    by_cases hasCenter : p.1 ∈ r
    · by_cases mate : p.2.eval a = true
      · rcases safe.covered r used hasCenter with neg | other
        · exact (Clause.eval_eq_true_iff ..).mpr ⟨flip p.1,neg,by simpa [Literal.eval] using opposite.trans mate⟩
        · exact (Clause.eval_eq_true_iff ..).mpr ⟨p.2,other,
            by simpa [Literal.eval,Function.update_of_ne (Ne.symm safe.different)] using mate⟩
      · have off := Bool.eq_false_iff.mpr mate
        have on : p.1.eval (Function.update a p.1.1 b) = true := center.trans (by rw [off]; rfl)
        exact (Clause.eval_eq_true_iff ..).mpr ⟨p.1,hasCenter,by simpa [Literal.eval] using on⟩
    · have inside : r.map (Folding.identify (p.1,p.2,flip p.1)) ∈ project f p :=
        List.mem_map_of_mem (Folding.mem_outside.mpr ⟨used,hasCenter⟩)
      obtain ⟨l,loc,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp reduced _ inside)
      obtain ⟨old,inOld,rfl⟩ := List.mem_map.mp loc
      have away : old ≠ p.1 := fun eq => hasCenter (eq ▸ inOld)
      have fixed := project_lit (p := p) a away b opposite
      have hit : (Folding.identify (p.1,p.2,flip p.1) old).eval a = true := by simpa [Literal.eval] using value
      have yes := fixed.symm.trans hit
      exact (Clause.eval_eq_true_iff ..).mpr ⟨old,inOld,by simpa [Literal.eval] using yes⟩
  · rintro ⟨b,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨old,inOutside,rfl⟩ := List.mem_map.mp used
    obtain ⟨inF,off⟩ := Folding.mem_outside.mp inOutside
    obtain ⟨l,loc,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model old inF)
    refine (Clause.eval_eq_true_iff ..).mpr ⟨Folding.identify (p.1,p.2,flip p.1) l,List.mem_map_of_mem loc,?_⟩
    by_cases neg : l = flip p.1
    · subst l
      have trueOpp : (flip p.1).eval (Function.update a p.1.1 b) = true := by simpa [Literal.eval] using truth
      have centerOff : p.1.eval (Function.update a p.1.1 b) ≠ true := by
        intro on
        rw [flip_eval,on] at trueOpp
        contradiction
      have other := (gateSatisfied b model).resolve_left centerOff
      simpa [Folding.identify,Literal.eval] using other
    · have l_ne : l ≠ p.1 := fun eq => off (eq ▸ loc)
      have different : l.1 ≠ p.1.1 := fun same => neg (same_name same.symm (Ne.symm l_ne))
      simpa [Folding.identify,neg,Function.update_of_ne different] using truth

theorem project_sat {f : CNF Nat} {p : Pivot} (safe : Safe f p) :
    (project f p).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,lifted⟩ := (project_extension safe a).mp model
    exact ⟨_,lifted⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(project_extension safe a).mpr ⟨a p.1.1,by simpa using model⟩⟩

end CanonicalResidual.GuardSupport.SourceProjection

#print axioms CanonicalResidual.GuardSupport.SourceProjection.project_extension

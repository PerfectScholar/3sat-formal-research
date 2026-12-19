import ResidualPhaseAffineMixed
import SignedPropagationSubstitution

/-! Reuse one affine definition at all clause occurrences of a projected name. -/
namespace CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations Board)
open SignedPropagationSubstitution (signedValue Substitution)

abbrev Definition := Nat × Eqn
abbrev State := List Definition × MixedAffine.State

def otherNames (r : Definition) : List Nat := r.2.vars.filter (· != r.1)

def bit (r : Definition) (a : Nat → Bool) : Bool := r.2.rhs + ((otherNames r).map a).sum

def restore (r : Definition) (a : Nat → Bool) : Nat → Bool := Function.update a r.1 (bit r a)

def lift (defs : List Definition) (a : Nat → Bool) : Nat → Bool := defs.foldl (fun now r => restore r now) a

def Valid (s : State) (a : Nat → Bool) : Prop := s.2.1.Holds a ∧ eval s.2.2 (lift s.1 a) = true

private theorem map_update {ns : List Nat} {v : Nat} (away : v ∉ ns) (a : Nat → Bool) (b : Bool) :
    ns.map (Function.update a v b) = ns.map a := by
  apply List.map_congr_left
  intro x hx
  have ne : x ≠ v := by intro same; subst x; exact away hx
  exact Function.update_of_ne ne _ _

private theorem filter_absent {ns : List Nat} {v : Nat} (away : v ∉ ns) : ns.filter (· != v) = ns := by
  apply List.filter_eq_self.mpr
  intro x hx
  have ne : x ≠ v := by intro same; subst x; exact away hx
  simp [ne]

private theorem equation_value {r : Definition} (distinct : r.2.vars.Nodup) (used : r.1 ∈ r.2.vars)
    (a : Nat → Bool) (b : Bool) :
    (r.2.vars.map (Function.update a r.1 b)).sum = b + ((otherNames r).map a).sum := by
  obtain ⟨before,after,eq,noBefore⟩ := List.eq_append_cons_of_mem used
  have ordered : (before ++ r.1 :: after).Nodup := eq ▸ distinct
  have noAfter := (List.nodup_cons.mp (List.nodup_append.mp ordered).2.1).1
  have rest : otherNames r = before ++ after := by
    simp [otherNames,eq,List.filter_append,filter_absent noBefore,filter_absent noAfter]
  rw [eq,rest]
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,Function.update_self,
    map_update noBefore,map_update noAfter]
  ac_rfl

theorem defines_bit {r : Definition} (distinct : r.2.vars.Nodup) (used : r.1 ∈ r.2.vars)
    (a : Nat → Bool) (b : Bool) : r.2.Holds (Function.update a r.1 b) ↔ b = bit r a := by
  unfold AffineEquation.Holds bit
  rw [equation_value distinct used]
  generalize (List.map a (otherNames r)).sum = c
  cases r.2.rhs <;> cases b <;> cases c <;> decide

def choose (rows : Equations) (v : Nat) : Option Eqn := rows.find? fun e => e.vars.contains v

def advance (ns : List Nat) (s : State) (v : Nat) : Option State :=
  (choose s.2.1 v).map fun p => ((v,p)::s.1,(AffineRows.step ns v s.2.1,s.2.2))

theorem choose_spec {rows : Equations} {v : Nat} {e : Eqn} (found : choose rows v = some e) :
    e ∈ rows ∧ v ∈ e.vars := by
  exact ⟨List.mem_of_find?_eq_some found,List.contains_iff_mem.mp
    (List.find?_some (p := fun e : Eqn => e.vars.contains v) found)⟩

theorem advance_spec {ns : List Nat} {s out : State} {v : Nat} (hit : advance ns s v = some out) :
    ∃ p, choose s.2.1 v = some p ∧ out = ((v,p)::s.1,(AffineRows.step ns v s.2.1,s.2.2)) := by
  cases found : choose s.2.1 v with
  | none => simp [advance,found] at hit
  | some p => exact ⟨p,rfl,(by simpa [advance,found] using hit : _ = _).symm⟩

theorem advance_exact {ns : List Nat} {s out : State} {v : Nat} (distinct : ns.Nodup) (ok : Board ns s.2.1)
    (hit : advance ns s v = some out) (a : Nat → Bool) :
    Valid out a ↔ ∃ b : Bool, Valid s (Function.update a v b) := by
  obtain ⟨p,chosen,rfl⟩ := advance_spec hit
  obtain ⟨hp,hv⟩ := choose_spec chosen
  have unique := (ok p hp).nodup distinct
  change (AffineRows.step ns v s.2.1).Holds a ∧ eval s.2.2 (lift s.1 (restore (v,p) a)) = true ↔ _
  rw [AffineRows.step_exact distinct ok]
  constructor
  · rintro ⟨⟨b,eqs⟩,cnf⟩
    have bEq := (defines_bit (r := (v,p)) unique hv a b).mp (eqs p hp)
    exact ⟨b,eqs,by simpa only [restore,← bEq] using cnf⟩
  · rintro ⟨b,eqs,cnf⟩
    have bEq := (defines_bit (r := (v,p)) unique hv a b).mp (eqs p hp)
    exact ⟨⟨b,eqs⟩,by simpa only [restore,← bEq] using cnf⟩

def walk (ns : List Nat) : State → List Nat → Option State
  | s, [] => some s
  | s, v::rest => (advance ns s v).bind fun mid => walk ns mid rest

theorem walk_exact {ns : List Nat} {s out : State} {vs : List Nat}
    (distinct : ns.Nodup) (ok : Board ns s.2.1) (found : walk ns s vs = some out) (a : Nat → Bool) :
    Valid out a ↔ (vs.foldl quantify (Valid s)) a := by
  induction vs generalizing s with
  | nil => exact (Option.some.inj found) ▸ Iff.rfl
  | cons v rest ih =>
    cases hit : advance ns s v with
    | none => simp [walk,hit] at found
    | some mid =>
      have live : Board ns mid.2.1 := by
        obtain ⟨_,_,rfl⟩ := advance_spec hit
        exact AffineRows.step_board _ ok
      have passed : walk ns mid rest = some out := by
        rw [walk,hit] at found
        exact found
      have one : Valid mid = quantify (Valid s) v := funext fun x => propext (advance_exact distinct ok hit x)
      rw [List.foldl_cons,← one]
      exact ih live passed

def start (s : MixedAffine.State) : State :=
  ([],(AffineRows.normalize (XORSAT.labels s.1) s.1,s.2))

theorem start_exact (s : MixedAffine.State) (a : Nat → Bool) : Valid (start s) a ↔ MixedAffine.Valid s a := by
  change (AffineRows.normalize (XORSAT.labels s.1) s.1).Holds a ∧ eval s.2 a = true ↔ _
  rw [AffineRows.normalize_eval]
  rfl

def project (q : MixedAffine.State × List Nat) : Option State :=
  walk (XORSAT.labels q.1.1) (start q.1) q.2

private theorem walk_layout {ns : List Nat} {s out : State} {vs : List Nat}
    (found : walk ns s vs = some out) :
    out.1.map Prod.fst = vs.reverse ++ s.1.map Prod.fst ∧
    out.2.1 = AffineRows.run ns s.2.1 vs ∧ out.2.2 = s.2.2 := by
  induction vs generalizing s with
  | nil =>
    obtain rfl := Option.some.inj found
    simp [AffineRows.run]
  | cons v rest ih =>
    cases hit : advance ns s v with
    | none => simp [walk,hit] at found
    | some mid =>
      rw [walk,hit] at found
      obtain ⟨targets,rows,split⟩ := ih (s := mid) found
      obtain ⟨_,_,rfl⟩ := advance_spec hit
      simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
        AffineRows.run,List.foldl_cons] using And.intro targets (And.intro rows split)

theorem project_layout {q : MixedAffine.State × List Nat} {out : State} (hit : project q = some out) :
    out.1.map Prod.fst = q.2.reverse ∧ out.2.1 = AffineRows.project q.1.1 q.2 ∧ out.2.2 = q.1.2 := by
  simpa [start,AffineRows.project] using walk_layout hit

theorem project_exact {q : MixedAffine.State × List Nat} {out : State} (hit : project q = some out)
    (a : Nat → Bool) : Valid out a ↔ (q.2.foldl quantify (MixedAffine.Valid q.1)) a := by
  have shape := walk_exact (XORSAT.nodup_labels q.1.1) (AffineRows.normalize_board (XORSAT.labels q.1.1) q.1.1) hit a
  have same : Valid (start q.1) = MixedAffine.Valid q.1 := funext fun x => propext (start_exact q.1 x)
  rw [same] at shape
  exact shape

def transform (q : Split × List Nat) : Option State := project (MixedAffine.detach q.1,q.2)

theorem transform_exact {q : Split × List Nat} {out : State} (hit : transform q = some out)
    (a : Nat → Bool) : Valid out a ↔ (q.2.foldl quantify (fun b => eval q.1 b = true)) a := by
  have same : MixedAffine.Valid (MixedAffine.detach q.1) = (fun b => eval q.1 b = true) :=
    funext fun b => propext (MixedAffine.detach_exact q.1 b)
  simpa only [same] using project_exact (q := (MixedAffine.detach q.1,q.2)) hit a

def signedSubstitution (v w : Nat) (flip : Bool) : Substitution Nat :=
  fun x => if x = v then (w,flip) else (x,false)

def rewriteSplit (s : Substitution Nat) (split : Split) : Split :=
  let r := SignedPropagationSubstitution.rewrite s
  ((r split.1.1,r split.1.2),split.2.map fun g => (g.1.map r,g.2.map r))

theorem rewrite_eval (s : Substitution Nat) (split : Split) (a : Nat → Bool) :
    eval (rewriteSplit s split) a = eval split (SignedPropagationSubstitution.restore s a) := by
  simp only [eval,rewriteSplit,List.any_map,Function.comp_def,evalGroup,SignedPropagationSubstitution.rewrite_eval]

theorem signed_alias {v w : Nat} (distinct : v ≠ w) (flip : Bool) (s : MixedAffine.State) (F : Equations) (a : Nat → Bool) :
    Valid ([(v,⟨[v,w],flip⟩)],(F,s.2)) a ↔ MixedAffine.Valid (F,rewriteSplit (signedSubstitution v w flip) s.2) a := by
  have same : restore (v,⟨[v,w],flip⟩) a = SignedPropagationSubstitution.restore (signedSubstitution v w flip) a := by
    funext x
    by_cases h : x = v
    · subst x
      rw [restore,Function.update_self]
      cases flip <;> cases hw : a w <;>
        simp [bit,otherNames,SignedPropagationSubstitution.restore,signedValue,signedSubstitution,Ne.symm distinct,
          hw,Bool.zero_eq_false,Bool.add_eq_xor]
    · simp [restore,SignedPropagationSubstitution.restore,signedSubstitution,h,signedValue]
  change F.Holds a ∧ eval s.2 (restore (v,⟨[v,w],flip⟩) a) = true ↔ _
  simp only [MixedAffine.Valid,rewrite_eval,same]

theorem lift_agrees {defs : List Definition} {v : Nat} (outside : v ∉ defs.map Prod.fst)
    (a : Nat → Bool) : lift defs a v = a v := by
  induction defs generalizing a with
  | nil => rfl
  | cons r rest ih =>
    have ne : v ≠ r.1 := fun h => outside (by simp [h])
    have tail : v ∉ rest.map Prod.fst := fun h => outside (List.mem_cons_of_mem _ h)
    change lift rest (restore r a) v = a v
    rw [ih tail,restore,Function.update_of_ne ne]

def appendLeftHeader (s : MixedAffine.State) (f : CNF Nat) : MixedAffine.State :=
  (s.1,((s.2.1.1 ++ f,s.2.1.2),s.2.2))

def attachHeader (s : State) (f : CNF Nat) : State := (s.1,appendLeftHeader s.2 f)

private theorem advance_attach (ns : List Nat) (s : State) (v : Nat) (f : CNF Nat) :
    advance ns (attachHeader s f) v = (advance ns s v).map (attachHeader · f) := by
  have same : (attachHeader s f).2.1 = s.2.1 := rfl
  simp only [advance,same]
  cases choose s.2.1 v <;> rfl

private theorem walk_attach (ns : List Nat) (s : State) (vs : List Nat) (f : CNF Nat) :
    walk ns (attachHeader s f) vs = (walk ns s vs).map (attachHeader · f) := by
  induction vs generalizing s with
  | nil => rfl
  | cons v rest ih =>
    simp only [walk,advance_attach]
    cases h : advance ns s v with
    | none => rfl
    | some mid => exact ih mid

theorem attachHeader_commutes (s : MixedAffine.State) (vs : List Nat) (f : CNF Nat) :
    project (appendLeftHeader s f,vs) = (project (s,vs)).map (attachHeader · f) :=
  walk_attach (XORSAT.labels s.1) (start s) vs f

theorem attachHeader_lifted (s : State) (f : CNF Nat) (a : Nat → Bool) :
    Valid (attachHeader s f) a ↔ Valid s a ∧ f.eval (lift s.1 a) = true := by
  simp only [Valid,attachHeader,appendLeftHeader,eval,CNF.eval_append,Bool.and_eq_true]
  tauto

theorem attachHeader_exact (s : State) (f : CNF Nat)
    (visible : ∀ v ∈ f.vars, v ∉ s.1.map Prod.fst) (a : Nat → Bool) :
    Valid (attachHeader s f) a ↔ Valid s a ∧ f.eval a = true := by
  have same : f.eval (lift s.1 a) = f.eval a := CNF.eval_congr (fun v hv => lift_agrees (visible v hv) a)
  rw [attachHeader_lifted,same]

end CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.project_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.project_layout
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.transform_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.signed_alias
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.attachHeader_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.attachHeader_commutes

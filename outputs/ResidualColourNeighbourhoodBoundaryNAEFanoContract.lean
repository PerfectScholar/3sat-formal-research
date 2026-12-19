import ResidualColourNeighbourhoodBoundaryNAENeutralLinearWiresNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoContract

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (signedValue rewrite)
open CanonicalResidual.LiteralSelector.NAEMotif (sameRow neg)

set_option maxRecDepth 19000
set_option maxHeartbeats 4000000

/-- Three exposed names followed by the four private names of the six-row Fano pattern. -/
abbrev Ports := Nat × Nat × Nat
abbrev Inner := Nat × Nat × Nat × Nat
abbrev Site := Ports × Inner

def names (s : Site) : List Nat :=
  [s.1.1,s.1.2.1,s.1.2.2,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2]

def privateNames (s : Site) : List Nat := [s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2]

def boundaryNames (s : Site) : List Nat := s.1.1 :: s.1.2.2 :: privateNames s

def boundarySafe (s : Site) : Bool :=
  ((boundaryNames s).dedup.length == 6) &&
    ((s.1.2.1 == s.1.1) || !(boundaryNames s).contains s.1.2.1)

def label (s : Site) (i : Nat) : Nat × Bool := ((names s).getD i 0,i == 2)

def body (s : Site) : Formula :=
  template.map (fun r => r.map (SignedPropagationSubstitution.rename (label s)))

def touches (s : Site) (r : Row) : Bool := r.any (fun l => (privateNames s).contains l.1)

def outside (f : Formula) (s : Site) : Formula := f.filter (fun r => !touches s r)

def ready (f : Formula) (s : Site) : Bool :=
  boundarySafe s && (body s).all (Quotient.hasMatch f) &&
    f.all (fun r => !touches s r || Quotient.hasMatch (body s) r)

def collapse (s : Site) (x : Nat) : Nat × Bool :=
  if x == s.1.2.1 then (s.1.1,false)
  else if x == s.1.2.2 || (privateNames s).contains x then (s.1.1,true)
  else (x,false)

def contract (f : Formula) (s : Site) : Formula := rewrite (collapse s) (outside f s)

theorem eval_named_body (s : Site) (a : Nat → Bool) :
    (body s).evalNAE a = template.evalNAE (SignedPropagationSubstitution.restore (label s) a) := by
  have same (b : Nat → Bool) : (body s).eval b = template.eval (SignedPropagationSubstitution.restore (label s) b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.eval_eq_true_iff,body,List.forall_mem_map,SignedPropagationSubstitution.eval_rename_clause]
  have flip : SignedPropagationSubstitution.restore (label s) (fun x => !(a x)) = fun x => !(SignedPropagationSubstitution.restore (label s) a x) := by
    funext x
    by_cases changed : (label s x).2 = true <;> simp [SignedPropagationSubstitution.restore,signedValue,changed]
  rw [CNF.evalNAE,CNF.evalNAE,same,same,flip]

theorem body_ports {s : Site} {a : Nat → Bool} (model : (body s).evalNAE a = true) :
    a s.1.1 = a s.1.2.1 ∧ a s.1.1 = !(a s.1.2.2) := by
  rw [eval_named_body] at model
  exact template_model_ports model

private theorem ready_boundary {f : Formula} {s : Site} (chosen : ready f s = true) :
    boundarySafe s = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp chosen).1).1

private theorem outside_body_and_original {f : Formula} {s : Site} {a : Nat → Bool}
    (chosen : ready f s = true) :
    f.evalNAE a = true ↔ (outside f s).evalNAE a = true ∧ (body s).evalNAE a = true := by
  have ⟨both,cover⟩ := Bool.and_eq_true_iff.mp chosen
  have needs := (Bool.and_eq_true_iff.mp both).2
  constructor
  · intro model
    refine ⟨(models_iff ..).mpr (fun r used => (models_iff ..).mp model r (List.mem_filter.mp used).1),?_⟩
    exact (models_iff ..).mpr (fun r used => Quotient.matches_mix (List.all_eq_true.mp needs r used) model)
  · rintro ⟨rest,model⟩
    apply (models_iff ..).mpr
    intro r used
    cases here : touches s r with
    | false => exact (models_iff ..).mp rest _ (List.mem_filter.mpr ⟨used,by simp [here]⟩)
    | true => exact Quotient.matches_mix (by simpa [here] using List.all_eq_true.mp cover r used) model

private theorem separated {s : Site} (safe : boundarySafe s = true) :
    s.1.1 ≠ s.1.2.2 ∧ s.1.2.1 ≠ s.1.2.2 ∧
      s.1.1 ∉ privateNames s ∧ s.1.2.1 ∉ privateNames s ∧ s.1.2.2 ∉ privateNames s := by
  obtain ⟨count,rightCheck⟩ := Bool.and_eq_true_iff.mp safe
  have size : (boundaryNames s).dedup.length = (boundaryNames s).length := by
    simpa [boundaryNames,privateNames] using beq_iff_eq.mp count
  have unique := (List.dedup_sublist _ |>.eq_of_length size) ▸ List.nodup_dedup _
  change (s.1.1 :: s.1.2.2 :: privateNames s).Nodup at unique
  obtain ⟨first,tail⟩ := List.nodup_cons.mp unique
  have ls : s.1.1 ≠ s.1.2.2 := fun eq => first (eq ▸ List.mem_cons_self)
  have lp : s.1.1 ∉ privateNames s := fun hit => first (List.mem_cons_of_mem _ hit)
  have right : s.1.2.1 = s.1.1 ∨ s.1.2.1 ∉ boundaryNames s := by
    simpa [beq_iff_eq] using rightCheck
  have separatedRight : s.1.2.1 ≠ s.1.2.2 ∧ s.1.2.1 ∉ privateNames s := by
    rcases right with same | other
    · simpa [same] using And.intro ls lp
    · exact ⟨fun eq => other (eq ▸ List.mem_cons_of_mem _ List.mem_cons_self),
        fun hit => other (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit))⟩
  exact ⟨ls,separatedRight.1,lp,separatedRight.2,(List.nodup_cons.mp tail).1⟩

theorem restore_body {s : Site} (safe : boundarySafe s = true) (a : Nat → Bool) :
    (body s).evalNAE (SignedPropagationSubstitution.restore (collapse s) a) = true := by
  have ⟨ls,rs,lp,rp,sp⟩ := separated safe
  have left : SignedPropagationSubstitution.restore (collapse s) a s.1.1 = a s.1.1 := by
    by_cases lr : s.1.1 = s.1.2.1 <;>
      simp [SignedPropagationSubstitution.restore,collapse,beq_iff_eq,lr,ls,lp,signedValue]
  have right : SignedPropagationSubstitution.restore (collapse s) a s.1.2.1 = a s.1.1 := by
    simp [SignedPropagationSubstitution.restore,collapse,signedValue]
  have spare : SignedPropagationSubstitution.restore (collapse s) a s.1.2.2 = !(a s.1.1) := by
    simp [SignedPropagationSubstitution.restore,collapse,beq_iff_eq,Ne.symm rs,signedValue]
  have inner {x : Nat} (used : x ∈ privateNames s) :
      SignedPropagationSubstitution.restore (collapse s) a x = !(a s.1.1) := by
    have diff : x ≠ s.1.2.1 := fun eq => rp (eq ▸ used)
    simp [SignedPropagationSubstitution.restore,collapse,beq_iff_eq,diff,used,signedValue]
  have same {i : Nat} (bound : i < 7) :
      SignedPropagationSubstitution.restore (label s) (SignedPropagationSubstitution.restore (collapse s) a) i = extend (a s.1.1) i := by
    interval_cases i
    · exact left
    · exact right
    · exact (congrArg Bool.not spare).trans (Bool.not_not _)
    · exact inner (x := s.2.1) (by simp [privateNames])
    · exact inner (x := s.2.2.1) (by simp [privateNames])
    · exact inner (x := s.2.2.2.1) (by simp [privateNames])
    · exact inner (x := s.2.2.2.2) (by simp [privateNames])
  rw [eval_named_body]
  exact (CNF.evalNAE_congr (fun i live => by
    obtain ⟨r,listed,b,used⟩ := CNF.mem_vars.mp live
    exact same (template_bounds listed used))).trans (extend_exact _)

theorem restore_outside_agrees {f : Formula} {s : Site} {a : Nat → Bool}
    (model : (body s).evalNAE a = true) {x : Nat} (used : x ∈ (outside f s).vars) :
    SignedPropagationSubstitution.restore (collapse s) a x = a x := by
  obtain ⟨r,listed,b,has⟩ := CNF.mem_vars.mp used
  have away : x ∉ privateNames s := by
    intro private'
    have hit : touches s r = true := List.any_eq_true.mpr ⟨(x,b),has,List.contains_iff_mem.mpr private'⟩
    have absent := (List.mem_filter.mp listed).2
    simp [hit] at absent
  obtain ⟨equal,opposite⟩ := body_ports model
  by_cases right : x = s.1.2.1
  · simp [SignedPropagationSubstitution.restore,collapse,right,signedValue,equal]
  · by_cases spare : x = s.1.2.2
    · subst x
      simp [SignedPropagationSubstitution.restore,collapse,right,beq_iff_eq,signedValue,opposite]
    · simp [SignedPropagationSubstitution.restore,collapse,right,spare,beq_iff_eq,signedValue,away]

private theorem eval_rewrite (p : Nat → Nat × Bool) (f : Formula) (a : Nat → Bool) :
    (rewrite p f).evalNAE a = f.evalNAE (SignedPropagationSubstitution.restore p a) := by
  have flip : SignedPropagationSubstitution.restore p (fun x => !(a x)) = fun x => !(SignedPropagationSubstitution.restore p a x) := by
    funext x
    by_cases changed : (p x).2 = true <;> simp [SignedPropagationSubstitution.restore,signedValue,changed]
  rw [CNF.evalNAE,CNF.evalNAE,SignedPropagationSubstitution.rewrite_eval,
    SignedPropagationSubstitution.rewrite_eval,flip]

theorem contract_projects {f : Formula} {s : Site} (chosen : ready f s = true) (a : Nat → Bool) :
    (contract f s).evalNAE a = true ↔ f.evalNAE (SignedPropagationSubstitution.restore (collapse s) a) = true := by
  simp [contract,eval_rewrite,outside_body_and_original chosen,restore_body (ready_boundary chosen)]

theorem contract_sat {f : Formula} {s : Site} (chosen : ready f s = true) :
    (contract f s).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(contract_projects chosen a).mp model⟩
  · rintro ⟨a,model⟩
    obtain ⟨outer,inner⟩ := (outside_body_and_original chosen).mp model
    refine ⟨a,?_⟩
    rw [contract,eval_rewrite]
    exact (CNF.evalNAE_congr (fun _ used => restore_outside_agrees inner used)).trans outer

theorem match_name {f : Formula} {r : Row} {l : Lit}
    (found : Quotient.hasMatch f r = true) (used : l ∈ r) : l.1 ∈ f.vars := by
  obtain ⟨q,listed,test⟩ := List.any_eq_true.mp found
  have either : sameRow q r = true ∨ sameRow q (r.map neg) = true := by simpa using test
  rcases either with plain | inverted
  · exact CNF.mem_vars.mpr ⟨q,listed,l.2,
      List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp plain).1 _ used)⟩
  · have opposite' : neg l ∈ q := List.contains_iff_mem.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp inverted).1 _ (List.mem_map_of_mem used))
    exact CNF.mem_vars.mpr ⟨q,listed,(neg l).2,opposite'⟩

theorem first_body (s : Site) : [(s.1.1,true),(s.2.1,true),(s.2.2.1,true)] ∈ body s := by
  simp [body,template,lines,label,names,SignedPropagationSubstitution.rename,signedValue]

theorem body_found {f : Formula} {s : Site} (chosen : ready f s = true) {r : Row}
    (used : r ∈ body s) : Quotient.hasMatch f r = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp chosen).1).2 _ used

theorem strict {f : Formula} {s : Site} (chosen : ready f s = true) :
    (contract f s).length < f.length := by
  let first : Row := [(s.1.1,true),(s.2.1,true),(s.2.2.1,true)]
  have matched := body_found chosen (first_body s)
  obtain ⟨r,listed,hit⟩ := List.any_eq_true.mp matched
  have same : sameRow r first = true ∨ sameRow r (first.map neg) = true :=
    by simpa [first] using hit
  have has : ∃ l ∈ r, l.1 = s.2.1 := by
    rcases same with direct | flipped
    · exact ⟨(s.2.1,true),List.contains_iff_mem.mp
        (List.all_eq_true.mp (Bool.and_eq_true_iff.mp direct).1 _ (by simp [first])),rfl⟩
    · exact ⟨(s.2.1,false),List.contains_iff_mem.mp
        (List.all_eq_true.mp (Bool.and_eq_true_iff.mp flipped).1 _ (by simp [first,neg])),rfl⟩
  obtain ⟨l,used,eq⟩ := has
  have removed : touches s r = true := List.any_eq_true.mpr ⟨l,used,by simp [eq,privateNames]⟩
  have smaller : (outside f s).length < f.length := List.length_filter_lt_length_iff_exists.mpr
    ⟨r,listed,by simp [removed]⟩
  exact (SignedPropagationSubstitution.rewrite_length _ _).trans_lt smaller

theorem contract_resources {f : Formula} {s : Site} (chosen : ready f s = true) :
    Quotient.Closure.Resources f (contract f s) := by
  have leftLive : s.1.1 ∈ f.vars := match_name (body_found chosen (first_body s))
    (l := (s.1.1,true)) List.mem_cons_self
  have fewer {g h : Formula} (sub : g.Sublist h) : g.vars.length ≤ h.vars.length :=
    (sub.flatten.map Prod.fst).length_le
  have filtered : (outside f s).Sublist f := List.filter_sublist
  have same : (CNF.vars ((outside f s).map (fun r : Row => r.map (SignedPropagationSubstitution.rename (collapse s))))).length =
      (outside f s).vars.length := by
    simp only [CNF.length_vars,List.map_map,Function.comp_def,List.length_map]
  refine ⟨(strict chosen).le,
    (fewer List.filter_sublist).trans (same.le.trans (fewer filtered)),?_⟩
  intro x used
  obtain ⟨r,inResult,p,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨q,fromOutside,rfl⟩ := List.mem_map.mp (List.mem_filter.mp inResult).1
  obtain ⟨l,inQ,renamed⟩ := List.mem_map.mp lit
  have original : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨q,filtered.subset fromOutside,l.2,inQ⟩
  have whereFrom : x = (collapse s l.1).1 := congrArg Prod.fst renamed.symm
  rw [whereFrom]
  unfold collapse
  split
  · exact leftLive
  · split
    · exact leftLive
    · exact original

#print axioms body_ports
#print axioms restore_body
#print axioms contract_projects
#print axioms contract_sat
#print axioms strict
#print axioms contract_resources

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires.FanoContract

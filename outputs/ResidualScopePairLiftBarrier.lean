import ResidualScopePairLift
import ResidualSemanticSupportSplitDerivation
import ResidualSemanticSupportPruning

/-! Each learned relation has an inference with at most two premises and six names. -/
namespace CanonicalResidual.ScopePairLift

open Cslib.Logic.PL SemanticSupport
open SameScopeTrim (Table scope table group)
open ScopeConsistency (Tables Reads)

private def fact (t : Table) : Fact Nat where
  scope := t.1.toFinset
  holds := Reads t
  equalOn same := by
    constructor <;> rintro ⟨w,used,read⟩
    · exact ⟨w,used,fun v hv => (read v hv).trans (same v (List.mem_toFinset.mpr hv))⟩
    · exact ⟨w,used,fun v hv => (read v hv).trans (same v (List.mem_toFinset.mpr hv)).symm⟩

private abbrev Builds {E : Type} [DecidableEq E] (f : CNF E) := Derivation (ClauseInputs f) 2 6

private theorem transfer {E : Type} [DecidableEq E] {f : CNF E} {p q : Fact E}
    (known : Builds f p) (small : q.scope.card ≤ 6)
    (entails : ∀ a, p.holds a → q.holds a) : Builds f q := by
  refine .infer [p] (by change 1 ≤ 2; decide) small ?_ (fun a model => entails a (model p (by simp)))
  intro v seen
  obtain rfl := List.mem_singleton.mp seen
  exact known

private theorem combine {E : Type} [DecidableEq E] {f : CNF E} {p q r : Fact E}
    (left : Builds f p) (right : Builds f q) (small : r.scope.card ≤ 6)
    (entails : ∀ a, p.holds a → q.holds a → r.holds a) : Builds f r := by
  refine .infer [p,q] (by change 2 ≤ 2; decide) small ?_ (fun a model => entails a (model p (by simp)) (model q (by simp)))
  intro v seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl
  · exact left
  · exact right

private theorem initial_derivable {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    {t : Table} (used : t ∈ ScopeConsistency.tables f) : Builds f (fact t) := by
  obtain ⟨e,listed,rfl⟩ := List.mem_map.mp used
  obtain ⟨r,hr,rfl⟩ := SameScopeTrim.entry_source listed
  let head := SameScopeTrim.headOfScope f r
  let premises := (group f head).map clauseFact
  have small := width head (SameScopeTrim.headOfScope_mem hr).1
  have bounded : (scope head).toFinset.card ≤ 6 := by
    exact (clause_width head).trans (small.trans (by decide))
  have included : ∀ p ∈ premises, p.scope ⊆ (scope head).toFinset := by
    intro p hp v hv
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    have equal := (SameScopeTrim.equalScope_exact.mp (List.mem_filter.mp hs).2) v
    exact List.mem_toFinset.mpr (equal.mpr (List.mem_toFinset.mp hv))
  have all : ∀ p ∈ premises, Builds f p := by
    intro p hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    have inFormula := (List.mem_filter.mp hs).1
    exact .input ⟨s,inFormula,rfl⟩ ((clause_width _).trans ((width _ inFormula).trans (by decide)))
  have joined := derive_conjunction (k := 2) (by decide) bounded premises included all
  have trueOn (a : Nat → Bool) : (conjunction (scope head).toFinset premises included).holds a →
      (group f head).eval a = true := by
    intro holds
    exact (CNF.eval_eq_true_iff ..).mpr (fun s hs => holds (clauseFact s) (List.mem_map_of_mem hs))
  exact transfer joined bounded (fun a model => (ScopeConsistency.reads_table f small a).mpr (trueOn a model))

private theorem lift_derivable {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    {t : Table} (seen : t ∈ lift (ScopeConsistency.tables f)) : Builds f (fact t) := by
  have small : (fact t).scope.card ≤ 6 := (List.toFinset_card_le t.1).trans (initial_bounds width t seen).1
  rcases lift_source seen with before | ⟨u,hu,v,hv,rfl⟩
  · exact initial_derivable width before
  · exact combine (initial_derivable width hu) (initial_derivable width hv) small
      (fun a hu hv => (reads_fuse u v a).mpr ⟨hu,hv⟩)

private theorem retained_derivable {f : CNF Nat} (t : Table) (ts : Tables)
    (source : Builds f (fact t)) (each : ∀ u ∈ ts, Builds f (fact u)) :
    Builds f (fact (ScopeConsistency.retain ts t)) := by
  have small := derivation_width source
  induction ts with
  | nil =>
    have same : ScopeConsistency.retain [] t = t := by
      apply Prod.ext
      · rfl
      · exact List.filter_eq_self.mpr (fun _ _ => rfl)
    simpa only [same] using source
  | cons u rest ih =>
    have tail := ih (fun v hv => each v (List.mem_cons_of_mem _ hv))
    apply combine (r := fact (ScopeConsistency.retain (u :: rest) t)) tail (each u List.mem_cons_self) small
    intro a tmodel umodel
    obtain ⟨w,hw,read⟩ := tmodel
    obtain ⟨z,hz,other⟩ := umodel
    have kept := List.mem_filter.mp hw
    have fits := (ScopeConsistency.agrees_exact t u w z).mpr (fun v lt rt => (read v lt).trans (other v rt).symm)
    have ok : ScopeConsistency.supported (u :: rest) t w = true := by
      simp only [ScopeConsistency.supported,List.all_cons,Bool.and_eq_true]
      exact ⟨List.any_eq_true.mpr ⟨z,hz,fits⟩,kept.2⟩
    exact ⟨w,List.mem_filter.mpr ⟨kept.1,ok⟩,read⟩

theorem rejection_has_derivation {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (hit : reject (ScopeConsistency.tables f) = true) :
    ∃ p, Derivation (ClauseInputs f) 2 6 p ∧ ∀ a, ¬p.holds a := by
  let ts := lift (ScopeConsistency.tables f)
  have replay (n : Nat) : ∀ t ∈ (ScopeConsistency.step^[n]) ts, Builds f (fact t) := by
    induction n with
    | zero => exact fun _ ht => lift_derivable width ht
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro updated used
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
      exact retained_derivable t _ (ih t ht) ih
  obtain ⟨target,inClose,empty⟩ := List.any_eq_true.mp hit
  refine ⟨fact target,replay _ target inClose,?_⟩
  rintro a ⟨w,used,_⟩
  exact (List.ne_nil_of_mem used) (List.isEmpty_iff.mp empty)

private def pullLabels {E : Type} [DecidableEq E] (name : Nat → E) (p : Fact Nat) : Fact E where
  scope := p.scope.image name
  holds a := p.holds (a ∘ name)
  equalOn same := p.equalOn (fun v hv => same (name v) (Finset.mem_image.mpr ⟨v,hv,rfl⟩))

private theorem labels_pull_derivation {E : Type} [DecidableEq E] (e : E ↪ Nat)
    (name : Nat → E) (back : Function.LeftInverse name e) {f : CNF E}
    (width : ∀ r ∈ f, r.length ≤ 3) {p : Fact Nat} (proof : Builds (f.relabel e) p) :
    Builds f (pullLabels name p) := by
  induction proof with
  | input source size =>
    obtain ⟨r,hr,rfl⟩ := source
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have root : Builds f (clauseFact q) :=
      .input ⟨q,hq,rfl⟩ ((clause_width q).trans ((width q hq).trans (by decide)))
    apply transfer root (Finset.card_image_le.trans size)
    intro a holds
    change (q.relabel e).eval (a ∘ name) = true
    have roundtrip : ((a ∘ name) ∘ e) = a := funext fun v => congrArg a (back v)
    rw [Clause.eval_relabel,roundtrip]
    exact holds
  | infer premises small fits _ valid ih =>
    refine .infer (premises.map (pullLabels name)) (by simpa using small)
      (Finset.card_image_le.trans fits) ?_ ?_
    · intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact ih r hr
    · intro a good
      exact valid (a ∘ name) (fun q hq => good (pullLabels name q) (List.mem_map_of_mem hq))

theorem lift_refuter_family (n : Nat) (large : 12960000 < n) :
    ∃ bad good : CNF Nat, ¬bad.Satisfiable ∧ good.Satisfiable ∧
      (∀ r ∈ bad ++ good, r.length ≤ 3) ∧
      bad.length ≤ n*2^120*120 ∧ good.length ≤ n*2^120*120 ∧
      reject (ScopeConsistency.tables bad) = false ∧ reject (ScopeConsistency.tables good) = false := by
  obtain ⟨m,_,f,g,unsat,sat,small,fSize,gSize,barrier⟩ := exists_ternary_pair n (by omega)
  let E := Fin m ⊕ (Nat × Nat)
  let label : E ↪ Nat := ⟨Encodable.encode,Encodable.encode_injective⟩
  let name (i : Nat) : E := (Encodable.decode i).getD (.inr (0,0))
  have back : Function.LeftInverse name label := by intro v; simp [name,label,Encodable.encodek]
  let bad := f.relabel label
  let good := g.relabel label
  have liftWidth (source : CNF E) (width : ∀ r ∈ source, r.length ≤ 3) :
      ∀ r ∈ source.relabel label, r.length ≤ 3 := by
    intro r used
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    simpa [Clause.relabel] using width s hs
  have fWidth : ∀ r ∈ f, r.length ≤ 3 := fun r hr => small r (List.mem_append_left _ hr)
  have gWidth : ∀ r ∈ g, r.length ≤ 3 := fun r hr => small r (List.mem_append_right _ hr)
  have hasModel : good.Satisfiable := (CNF.satisfiable_relabel label.injective g).mpr sat
  refine ⟨bad,good,fun model => unsat ((CNF.satisfiable_relabel label.injective f).mp model),
    hasModel,?_,?_,?_,?_,?_⟩
  · intro r used
    exact (List.mem_append.mp used).elim (liftWidth f fWidth r) (liftWidth g gWidth r)
  · simpa [bad,CNF.relabel] using fSize
  · simpa [good,CNF.relabel] using gSize
  · apply Bool.eq_false_iff.mpr
    intro answer
    obtain ⟨p,derived,empty⟩ := rejection_has_derivation (liftWidth f fWidth) answer
    have cost := barrier 2 6 _ (labels_pull_derivation label name back fWidth derived)
      (fun a => empty (a ∘ name))
    have limit : (2+1)*max 1 (720000*6) = (12960000 : Nat) := by decide
    exact (Nat.not_le_of_lt large) (limit ▸ cost)
  · apply Bool.eq_false_iff.mpr
    intro answer
    obtain ⟨a,model⟩ := hasModel
    exact reject_sound answer a ((ScopeConsistency.tables_exact (liftWidth g gWidth) a).mpr model)

theorem lift_refuter_incomplete : ∃ f : CNF Nat, (∀ r ∈ f, r.length ≤ 3) ∧ ¬f.Satisfiable ∧
    reject (ScopeConsistency.tables f) = false := by
  obtain ⟨f,g,unsat,_,width,_,_,miss,_⟩ := lift_refuter_family 12960001 (by decide)
  exact ⟨f,fun r hr => width r (List.mem_append_left g hr),unsat,miss⟩

end CanonicalResidual.ScopePairLift

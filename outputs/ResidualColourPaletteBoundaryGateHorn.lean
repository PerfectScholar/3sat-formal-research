import ResidualColourPaletteBoundaryGateSymbolic
import ResidualHornOrientationNative
import ResidualBinarySubclause

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Horn

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck_exact)
open Interface (Names Region)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

def complement (c : Clause Nat) : Bool :=
  c.any fun l => c.contains (flip l)

def normalize (f : CNF Nat) : CNF Nat :=
  (f.map List.dedup).filter (fun c => !complement c)

def shorter (c d : Clause Nat) : Bool :=
  decide (c.length < d.length) && c.all d.contains

def minimal (f : CNF Nat) : CNF Nat :=
  let rows := normalize f
  rows.filter fun d => !(rows.any fun c => shorter c d)

def candidates (p : Symbolic.Phases) : CNF Nat :=
  SharedProduct.shared p ++ SharedProduct.products (SharedProduct.separate p)

def projectUnion (q : Names × Symbolic.Phases) : CNF Nat :=
  minimal (candidates (Symbolic.projected q.1 q.2))

def summarize (r : Region) : Option (CNF Nat) :=
  (Symbolic.phases r).map (fun p => projectUnion (r.2,p))

def compile (q : Input) : Option (CNF Nat) := Symbolic.assemble summarize (Interface.prepare q)

def run (q : Input) : Option Bool := (compile q).bind Orientation.decideHorn

def Entailed (r : Region) (c : Clause Nat) : Prop :=
  ∀ a,Symbolic.Projection r a → c.eval a = true

def signedMeet (mask a b : Nat → Bool) : Nat → Bool :=
  PolarityChange.assignment mask (fun v =>
    PolarityChange.assignment mask a v && PolarityChange.assignment mask b v)

def ClosedUnderMeet (r : Region) (mask : Nat → Bool) : Prop :=
  ∀ a b,Symbolic.Projection r a → Symbolic.Projection r b → Symbolic.Projection r (signedMeet mask a b)

private theorem complement_exact (c : Clause Nat) :
    complement c = true ↔ ∃ l ∈ c, flip l ∈ c := by
  simp [complement,List.any_eq_true]

private theorem complement_true {c : Clause Nat} (hit : complement c = true) (a : Nat → Bool) : c.eval a = true := by
  obtain ⟨⟨x,s⟩,hl,hr⟩ := (complement_exact c).mp hit
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases yes : a x = s
  · exact ⟨(x,s),hl,yes⟩
  · exact ⟨flip (x,s),hr,by cases h : a x <;> cases s <;> simp_all [flip]⟩

private theorem row_monotone {c d : Clause Nat} {a : Nat → Bool} (sub : c ⊆ d) :
    c.eval a = true → d.eval a = true := by
  rintro hit
  obtain ⟨l,hl,h⟩ := (Clause.eval_eq_true_iff ..).mp hit
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,h⟩

private theorem norm_exact (f : CNF Nat) (a : Nat → Bool) :
    (normalize f).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro model c hc
    by_cases dropped : complement c.dedup = true
    · exact row_monotone (fun _ h => List.mem_dedup.mp h) (complement_true dropped a)
    · have used : c.dedup ∈ normalize f :=
        List.mem_filter.mpr ⟨List.mem_map_of_mem hc,by simp [Bool.eq_false_iff.mpr dropped]⟩
      exact row_monotone (fun _ h => List.mem_dedup.mp h) (model _ used)
  · intro model c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    exact row_monotone (fun _ h => List.mem_dedup.mpr h) (model _ hd)

private theorem shorter_exact {c d : Clause Nat} :
    shorter c d = true ↔ c.length < d.length ∧ c ⊆ d := by
  constructor
  · intro hit
    obtain ⟨lt,sub⟩ := Bool.and_eq_true_iff.mp hit
    exact ⟨of_decide_eq_true lt,fun _ hl => List.contains_iff_mem.mp (List.all_eq_true.mp sub _ hl)⟩
  · rintro ⟨lt,sub⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt,
      List.all_eq_true.mpr (fun _ hl => List.contains_iff_mem.mpr (sub hl))⟩

private theorem retained_below (f : CNF Nat) {c : Clause Nat} (hc : c ∈ normalize f) :
    ∃ d ∈ minimal f,d ⊆ c := by
  by_cases hit : ((normalize f).any fun d => shorter d c) = true
  · obtain ⟨d,hd,lt⟩ := List.any_eq_true.mp hit
    obtain ⟨short,sub⟩ := shorter_exact.mp lt
    obtain ⟨e,he,inside⟩ := retained_below f hd
    exact ⟨e,he,fun _ h => sub (inside h)⟩
  · exact ⟨c,List.mem_filter.mpr ⟨hc,by simp [Bool.eq_false_iff.mpr hit]⟩,fun _ h => h⟩
termination_by c.length

theorem minimal_exact (f : CNF Nat) (a : Nat → Bool) :
    (minimal f).eval a = true ↔ f.eval a = true := by
  rw [← norm_exact f a,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro keep r hr
    obtain ⟨d,hd,sub⟩ := retained_below f hr
    exact row_monotone sub (keep d hd)
  · exact fun yes r hr => yes r (List.mem_filter.mp hr).1

private theorem before_minimal {f : CNF Nat} {c : Clause Nat} (hc : c ∈ minimal f) :
    ∃ d ∈ f,d.dedup = c :=
  List.mem_map.mp (List.mem_filter.mp (List.mem_filter.mp hc).1).1

private theorem not_subsumed {f : CNF Nat} {c : Clause Nat} (hc : c ∈ minimal f)
    {d : Clause Nat} (hd : d ∈ normalize f) (inside : d ⊆ c) :
    ¬ d.length < c.length := by
  intro lt
  have hit : ((normalize f).any fun r => shorter r c) = true :=
    List.any_eq_true.mpr ⟨d,hd,shorter_exact.mpr ⟨lt,inside⟩⟩
  have none := (List.mem_filter.mp hc).2
  rw [hit] at none
  cases none

private theorem catalog_row {x : CNF Nat} {ns : Names} {c : Clause Nat} (h : c ∈ Symbolic.project (x,ns)) :
    c.length ≤ 2 ∧ ∀ l ∈ c,l.1 ∈ ns :=
  (BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp h).1

private theorem project_sound {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) (ns : Names)
    {a : Nat → Bool} (model : f.eval a = true) : (Symbolic.project (f,ns)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  exact (clauseCheck_exact thin c (catalog_row hc).1).mp (List.mem_filter.mp hc).2 a model

private theorem small_projected {f : CNF Nat} (thin : ∀ c ∈ f,c.length ≤ 2) {ns : Names}
    {c : Clause Nat} (scope : ∀ l ∈ c,l.1 ∈ ns)
    (implied : ∀ a,(Symbolic.project (f,ns)).eval a = true → c.eval a = true) :
    ∃ t ∈ Symbolic.project (f,ns), t ⊆ c := by
  obtain ⟨t,short,sub,entails⟩ := (BinarySubclause.entailment_has_binary_subclause
    (fun _ hr => (catalog_row hr).1) c).mp implied
  have alphabet := (BinaryCoreSummary.catalog_spec ns t).mpr ⟨short,fun l hl => scope l (sub hl)⟩
  refine ⟨t,List.mem_filter.mpr ⟨alphabet,(clauseCheck_exact thin t short).mpr ?_⟩,sub⟩
  exact fun a model => entails a (project_sound thin ns model)

theorem entailed_has_candidate {r : Region} {p : Symbolic.Phases} (phases : Symbolic.phases r = some p)
    {c : Clause Nat} (scope : ∀ l ∈ c,l.1 ∈ r.2) (implied : Entailed r c) :
    ∃ d ∈ candidates (Symbolic.projected r.2 p),d ⊆ c := by
  have width := Symbolic.phases_width phases
  have ⟨l,hl,subL⟩ := small_projected width.1 scope
    (fun a model => implied a ((Symbolic.pair_projects phases a).mp (.inl model)))
  have ⟨s,hs,subR⟩ := small_projected width.2 scope
    (fun a model => implied a ((Symbolic.pair_projects phases a).mp (.inr model)))
  by_cases matchL : l ∈ (Symbolic.projected r.2 p).2
  · exact ⟨l,List.mem_append_left _ (SharedProduct.in_shared.mpr ⟨hl,matchL⟩),subL⟩
  by_cases matchR : s ∈ (Symbolic.projected r.2 p).1
  · exact ⟨s,List.mem_append_left _ (SharedProduct.in_shared.mpr ⟨matchR,hs⟩),subR⟩
  have across := SharedProduct.in_products.mpr
    ⟨l,SharedProduct.in_separate_left.mpr ⟨hl,matchL⟩,s,SharedProduct.in_separate_right.mpr ⟨hs,matchR⟩,rfl⟩
  refine ⟨(l ++ s).dedup,List.mem_append_right _ across,fun x hx => ?_⟩
  exact (List.mem_append.mp (List.mem_dedup.mp hx)).elim (fun h => subL h) (fun h => subR h)

private theorem candidate_shape {ns : Names} {p : Symbolic.Phases} {c : Clause Nat}
    (used : c ∈ candidates (Symbolic.projected ns p)) : c.length ≤ 4 ∧ ∀ l ∈ c,l.1 ∈ ns := by
  rcases List.mem_append.mp used with common | product
  · obtain ⟨short,names⟩ := catalog_row (SharedProduct.in_shared.mp common).1
    exact ⟨short.trans (by decide),names⟩
  · obtain ⟨l,hl,s,hs,rfl⟩ := SharedProduct.in_products.mp product
    obtain ⟨smallL,namesL⟩ := catalog_row (SharedProduct.in_separate_left.mp hl).1
    obtain ⟨smallR,namesR⟩ := catalog_row (SharedProduct.in_separate_right.mp hs).1
    have bound : (l ++ s).length ≤ 4 := by rw [List.length_append]; omega
    refine ⟨(List.dedup_sublist _).length_le.trans bound,fun x hx => ?_⟩
    exact (List.mem_append.mp (List.mem_dedup.mp hx)).elim (namesL x) (namesR x)

theorem summarize_exact {r : Region} {f : CNF Nat} (hit : summarize r = some f) :
    (∀ c ∈ f,c.length ≤ 4) ∧ (∀ c ∈ f,∀ l ∈ c,l.1 ∈ r.2) ∧
    ∀ a,f.eval a = true ↔ Symbolic.Projection r a := by
  obtain ⟨p,hp,eq⟩ := Option.map_eq_some_iff.mp hit
  rcases eq with rfl
  refine ⟨fun c hc => ?_,fun c hc l hl => ?_,fun a => ?_⟩
  · obtain ⟨d,used,rfl⟩ := before_minimal hc
    exact (List.dedup_sublist _).length_le.trans (candidate_shape used).1
  · obtain ⟨d,used,rfl⟩ := before_minimal hc
    exact (candidate_shape used).2 l (List.mem_dedup.mp hl)
  · exact ((minimal_exact _ a).trans (SharedProduct.factor_eval _ a)).trans (Symbolic.pair_projects hp a)

theorem summarize_prime {r : Region} {f : CNF Nat} (hit : summarize r = some f) {c : Clause Nat}
    (hc : c ∈ f) :
    c.Nodup ∧ complement c = false ∧
      ∀ d : Clause Nat,d ⊆ c → d.length < c.length → ¬ Entailed r d := by
  obtain ⟨p,hp,eq⟩ := Option.map_eq_some_iff.mp hit
  rcases eq with rfl
  have hx := (List.mem_filter.mp hc).1
  have clean := List.mem_filter.mp hx
  have noTaut : complement c = false := by
    have kept := clean.2
    change (!complement c) = true at kept
    simpa only [Bool.not_eq_true'] using kept
  obtain ⟨original,orig,rfl⟩ := List.mem_map.mp clean.1
  refine ⟨List.nodup_dedup _,noTaut,?_⟩
  intro d sub lt proves
  obtain ⟨e,he,inside⟩ := entailed_has_candidate hp
    (fun l hl => (candidate_shape orig).2 l (List.mem_dedup.mp (sub hl))) proves
  have eSub : e.dedup ⊆ original.dedup := fun _ used => sub (inside (List.mem_dedup.mp used))
  have eClean : e.dedup ∈ normalize (candidates (Symbolic.projected r.2 p)) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map_of_mem he,?_⟩
    cases witness : complement e.dedup
    · rfl
    · obtain ⟨l,hl,other⟩ := (complement_exact _).mp witness
      have fromC := (complement_exact _).mpr ⟨l,eSub hl,eSub other⟩
      rw [noTaut] at fromC
      cases fromC
  have eShort := (List.nodup_dedup e).length_le_of_subset (fun _ used => inside (List.mem_dedup.mp used))
  exact not_subsumed hc eClean eSub (eShort.trans_lt lt)

theorem pair_members {c : Clause Nat} (unique : c.Nodup)
    {p : Clause Nat} (seen : p ∈ Orientation.rowChecks c) :
    ∃ l ∈ c,∃ r ∈ c,l ≠ r ∧ p = [l,r] := by
  induction c with
  | nil => simp [Orientation.rowChecks] at seen
  | cons l tail ih =>
    obtain ⟨no,uniqueTail⟩ := List.nodup_cons.mp unique
    rw [Orientation.rowChecks_cons] at seen
    rcases List.mem_append.mp seen with here | later
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp here
      exact ⟨l,List.mem_cons_self,r,List.mem_cons_of_mem _ hr,fun eq => no (eq.symm ▸ hr),rfl⟩
    · obtain ⟨x,hx,y,hy,ne,eq⟩ := ih uniqueTail later
      exact ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,ne,eq⟩

theorem eval_signedMeet (mask a b : Nat → Bool) (l : Literal Nat) :
    l.eval (signedMeet mask a b) =
      if l.eval mask then l.eval a || l.eval b else l.eval a && l.eval b := by
  rcases l with ⟨x,s⟩
  cases hx : mask x <;> cases ha : a x <;> cases hb : b x <;> cases s <;>
    simp [signedMeet,PolarityChange.assignment,SignedPropagationSubstitution.signedValue,Literal.eval,hx,ha,hb]

theorem summarize_horn_iff {r : Region} {f : CNF Nat} (found : summarize r = some f) (mask : Nat → Bool) :
    (PolarityChange.formula mask f).IsHorn ↔ ClosedUnderMeet r mask := by
  have means := (summarize_exact found).2.2
  constructor
  · intro horn a b ma mb
    have turned (w : Nat → Bool) (m : Symbolic.Projection r w) :
        (PolarityChange.formula mask f).eval (PolarityChange.assignment mask w) = true := by
      rw [PolarityChange.formula_eval,PolarityChange.assignment_inverse]
      exact (means w).mpr m
    have closed := (isPolymorphism_and_iff _).mp (CNF.isPolymorphism_and horn) _ (turned a ma) _ (turned b mb)
    change (PolarityChange.formula mask f).eval
      (fun x => PolarityChange.assignment mask a x && PolarityChange.assignment mask b x) = true at closed
    rw [PolarityChange.formula_eval] at closed
    exact (means _).mp closed
  · intro closed
    apply (Orientation.checks_exact mask f).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro p hp
    obtain ⟨c,hc,pair⟩ := List.mem_flatMap.mp hp
    obtain ⟨nodup,_,prime⟩ := summarize_prime found hc
    obtain ⟨l,hl,t,ht,apart,rfl⟩ := pair_members nodup pair
    by_contra failed
    have both : (l.eval mask || t.eval mask) = false := by
      simpa [Clause.eval_cons] using Bool.eq_false_iff.mpr failed
    have masks := Bool.or_eq_false_iff.mp both
    have missing (k : Literal Nat) (hk : k ∈ c) :
        ∃ a,Symbolic.Projection r a ∧ Clause.eval a (c.erase k) = false := by
      classical
      have lt : (c.erase k).length < c.length := by
        rw [List.length_erase_of_mem hk]
        exact Nat.sub_lt (List.length_pos_of_mem hk) (by decide)
      have no := prime (c.erase k) List.erase_subset lt
      by_contra none
      exact no (fun a model => Bool.eq_true_of_not_eq_false (fun bad => none ⟨a,model,bad⟩))
    obtain ⟨a,ma,amiss⟩ := missing l hl
    obtain ⟨b,mb,bmiss⟩ := missing t ht
    have off {k h : Literal Nat} {v : Nat → Bool} (inside : k ∈ c) (apart : k ≠ h)
        (miss : Clause.eval v (c.erase h) = false) : k.eval v = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have old : Clause.eval v (c.erase h) = true := (Clause.eval_eq_true_iff ..).mpr
        ⟨k,(List.mem_erase_of_ne apart).mpr inside,(Literal.eval_eq_true_iff ..).mp yes⟩
      rw [miss] at old
      cases old
    have good := (CNF.eval_eq_true_iff ..).mp ((means _).mpr (closed a b ma mb)) c hc
    obtain ⟨x,hx,xYes⟩ := (Clause.eval_eq_true_iff ..).mp good
    have xFalse : x.eval (signedMeet mask a b) = false := by
      rw [eval_signedMeet]
      by_cases xl : x = l
      · subst x
        simp [masks.1,off hl apart bmiss]
      by_cases xt : x = t
      · subst x
        simp [masks.2,off ht apart.symm amiss]
      simp [off hx xl amiss,off hx xt bmiss]
    have trueLit := (Literal.eval_eq_true_iff ..).mpr xYes
    rw [xFalse] at trueLit
    cases trueLit

theorem compile_exact {q : Input} {f : CNF Nat} (hit : compile q = some f) (a : Nat → Bool) :
    f.eval a = true ↔ Interface.Extends q a := by
  have checked := Symbolic.assemble_exact (emit := summarize) (rowProperty := fun _ => True)
    (q := q) (fun _ _ => trivial) (fun _ _ h => ⟨fun _ _ => trivial,(summarize_exact h).2.2⟩) hit
  exact checked.2 a

theorem run_exact {q : Input} {b : Bool} (hit : run q = some b) : b = true ↔ Feasible q := by
  obtain ⟨f,found,decision⟩ := Option.bind_eq_some_iff.mp hit
  rw [((Orientation.decideHorn_spec f b).mp decision).2]
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨d,full,_⟩ := (compile_exact found a).mp model
    exact ⟨d,full⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(compile_exact found a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem compile_total {q : Input}
    (ready : ∀ r ∈ Interface.regions (Interface.prepare q), narrow r.1.2 = true ∧
      ∃ v ∈ pivots r.1.1,Ready r.1 v) : (compile q).isSome = true := by
  have all : (Symbolic.reports summarize (Interface.prepare q)).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro value used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨width,v,hv,live⟩ := ready r hr
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp (Symbolic.phases_ready width hv live)
    simp only [summarize,hit,Option.map_some,Option.isSome_some]
  simp only [compile,Symbolic.assemble,ite_eq_left all,Option.isSome_some]

theorem run_total {q : Input} {f : CNF Nat} (ready : compile q = some f)
    (compatible : Orientation.Renamable f) : (run q).isSome = true := by
  have found := (Orientation.solve_checks f).mpr compatible
  simp only [run,ready,Option.bind_some,Orientation.decideHorn,ite_eq_left found,Option.isSome_some]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Horn

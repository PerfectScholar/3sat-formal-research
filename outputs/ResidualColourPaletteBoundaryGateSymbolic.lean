import ResidualColourPaletteBoundaryGateInterface
import ResidualBinaryFrameSharedProjectionNative
import ResidualPhaseSharedProductNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Symbolic

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.UnitConsequences
  (rejects rejects_exact)
open Interface (Names Region Agrees)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev Phases := CNF Nat × CNF Nat
abbrev Search := GatePhase.Prepared × Names

def equality (p : Nat × Literal Nat) : CNF Nat :=
  [[(p.1,false),p.2],[(p.1,true),flip p.2]]

def marks (ns : Names) : CNF Nat := ns.map fun x => [(x,true),(x,false)]

def links (pin : Literal Nat) (plan : List ChoiceBits) (ns : Names) : CNF Nat :=
  ns.flatMap fun x => equality (x,SignedPropagationSubstitution.rename (substitution pin plan) (x,true))

def body (f : CNF Nat) (pin : Literal Nat) (plan : List ChoiceBits) : CNF Nat :=
  [[pin]] ++ f.map (fun c => c.map (SignedPropagationSubstitution.rename (substitution pin plan)))

def branch (d : Search) (pin : Literal Nat) : Option (CNF Nat) :=
  if rejects (d.1.2.2,[pin]) then some ([] :: marks d.2)
  else (plan (d.1.2.2,pin) d.1.1).map (fun bits => body d.1.2.1 pin bits ++ links pin bits d.2)

def atPivot (d : Search) (v : Nat) : Option Phases :=
  (branch d (Native.source v,false)).bind fun lo =>
    (branch d (Native.source v,true)).map (lo,·)

def phases (r : Region) : Option Phases :=
  if narrow r.1.2 then (pivots r.1.1).findSome? (atPivot (GatePhase.prepare r.1,r.2)) else none

def project (x : CNF Nat × Names) : CNF Nat :=
  let table := GuardImplicationTable.build x.1
  (BinaryCoreSummary.catalog x.2).filter (clauseCheck table)

def projected (ns : Names) (q : Phases) : Phases :=
  (project (q.1,ns),project (q.2,ns))

def test (p : SharedProduct.Prepared) : Bool :=
  let oracle := GuardImplicationTable.build p.1
  (p.2.1 ++ p.2.2).all fun c => rejects (oracle,c.map flip)

def compress (p : SharedProduct.Prepared) : Option (CNF Nat) :=
  if test p then some p.1 else none

def analyze (r : Region) : Option SharedProduct.Prepared :=
  (phases r).map (fun q => SharedProduct.prepare (projected r.2 q))

def summarize (r : Region) : Option (CNF Nat) := (analyze r).bind compress

def Projection (r : Region) (a : Nat → Bool) : Prop := ∃ d, Model r.1 d ∧ Agrees r.2 d a

def ExactBinary (r : Region) (g : CNF Nat) : Prop :=
  (∀ c ∈ g,c.length ≤ 2) ∧ (∀ c ∈ g,∀ l ∈ c,l.1 ∈ r.2) ∧
    ∀ a, g.eval a = true ↔ Projection r a

private theorem equality_exact (p : Nat × Literal Nat) (a : Nat → Bool) :
    (equality p).eval a = true ↔ a p.1 = p.2.eval a := by
  rcases p with ⟨x,⟨y,b⟩⟩
  cases ax : a x <;> cases ay : a y <;> cases b <;>
    simp [equality,CNF.eval_cons,Clause.eval_cons,Literal.eval,flip,ax,ay]

private theorem links_exact (pin : Literal Nat) (bits : List ChoiceBits) (ns : Names) (a : Nat → Bool) :
    (links pin bits ns).eval a = true ↔
      Agrees ns (SignedPropagationSubstitution.restore (substitution pin bits) a) a := by
  simp only [links,CNF.eval_flatMap_eq_true_iff,equality_exact,Agrees]
  have reads (x : Nat) :
      (SignedPropagationSubstitution.rename (substitution pin bits) (x,true)).eval a =
        SignedPropagationSubstitution.restore (substitution pin bits) a x := by
    simpa [Clause.eval_cons,Literal.eval] using
      SignedPropagationSubstitution.eval_rename_clause (substitution pin bits) a [(x,true)]
  simp only [reads]
  exact ⟨fun h x hx => (h x hx).symm,fun h x hx => (h x hx).symm⟩

private theorem links_width (pin : Literal Nat) (bits : List ChoiceBits) (ns : Names) :
    ∀ c ∈ links pin bits ns,c.length ≤ 2 := by
  intro c hc
  obtain ⟨x,_,rows⟩ := List.mem_flatMap.mp hc
  rcases List.mem_pair.mp rows with rfl | rfl <;> exact Nat.le_refl 2

private theorem links_scope (pin : Literal Nat) (bits : List ChoiceBits) (ns : Names) :
    ns ⊆ (links pin bits ns).vars := by
  intro x hx
  exact CNF.mem_vars.mpr ⟨_,List.mem_flatMap.mpr ⟨x,hx,List.mem_cons_self⟩,false,List.mem_cons_self⟩

private theorem marks_scope (ns : Names) : ns ⊆ (marks ns).vars := by
  intro x hx
  exact CNF.mem_vars.mpr ⟨_,List.mem_map_of_mem hx,true,List.mem_cons_self⟩

private theorem marks_hold (ns : Names) (a : Nat → Bool) : (marks ns).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
  cases h : a x <;> simp [Clause.eval_cons,Literal.eval,h]

theorem binary_hidden {r : Region} {g : CNF Nat} (thin : ∀ c ∈ g,c.length ≤ 2)
    (means : ∀ a,GuardedCoreProjection.Projects g r.2 a ↔ Projection r a) :
    ∃ f,ExactBinary r f := by
  let extended := g ++ marks r.2
  have within : r.2 ⊆ extended.vars := by
    intro x hx
    obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp (marks_scope r.2 hx)
    exact CNF.mem_vars.mpr ⟨c,List.mem_append_right _ hc,b,hl⟩
  have short : ∀ c ∈ extended,c.length ≤ 2 := by
    intro c hc
    rcases List.mem_append.mp hc with orig | added
    · exact thin c orig
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp added
      exact Nat.le_refl 2
  refine ⟨GuardPrivate.summary extended r.2,fun _ hc => (GuardPrivate.summary_row hc).1,
    fun _ hc => (GuardPrivate.summary_row hc).2,fun a => ?_⟩
  rw [GuardPrivate.summary_exact short within,← means]
  constructor
  · rintro ⟨d,valid,agree⟩
    change (g ++ marks r.2).eval d = true at valid
    rw [CNF.eval_append,Bool.and_eq_true] at valid
    exact ⟨d,valid.1,agree⟩
  · rintro ⟨d,valid,agree⟩
    exact ⟨d,by simp [extended,CNF.eval_append,valid,marks_hold],agree⟩

private theorem branch_properties {r : Region} (wide : narrow r.1.2 = true) {v : Nat} {b : Bool}
    {f : CNF Nat} (h : branch (GatePhase.prepare r.1,r.2) (Native.source v,b) = some f) :
    (∀ c ∈ f,c.length ≤ 2) ∧ r.2 ⊆ f.vars ∧
    ∀ a, GuardedCoreProjection.Projects f r.2 a ↔
      ∃ d, Model r.1 d ∧ d (Native.source v) = b ∧ Agrees r.2 d a := by
  let p : Literal Nat := (Native.source v,b)
  change (if rejects (GuardImplicationTable.build (board r.1),[p]) then some ([] :: marks r.2)
    else (plan (GuardImplicationTable.build (board r.1),p) r.1.1).map (fun bits =>
      body (board r.1) p bits ++ links p bits r.2)) = some f at h
  split at h
  next dead =>
    cases h
    refine ⟨?_,fun x hx => ?_,?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | old
      · exact Nat.zero_le 2
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp old
        exact Nat.le_refl 2
    · obtain ⟨c,hc,s,hs⟩ := CNF.mem_vars.mp (marks_scope r.2 hx)
      exact CNF.mem_vars.mpr ⟨c,List.mem_cons_of_mem _ hc,s,hs⟩
    · intro a
      have impossible : ¬ ∃ d,Model r.1 d ∧ d (Native.source v) = b ∧ Agrees r.2 d a := by
        rintro ⟨d,dm,on,_⟩
        apply (rejects_exact (board_width wide) _).mp dead
        exact ⟨d,dm.1,fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact on⟩
      refine ⟨?_,fun no => (impossible no).elim⟩
      rintro ⟨d,fail,_⟩
      exact Bool.noConfusion ((CNF.eval_eq_true_iff ..).mp fail [] List.mem_cons_self)
  next _ =>
    obtain ⟨bits,used,eq⟩ := Option.map_eq_some_iff.mp h
    rw [← eq]
    have reduce : body (board r.1) p bits = reduced r.1 p bits := rfl
    rw [reduce]
    refine ⟨?_,fun x hx => ?_,?_⟩
    · intro c hc
      exact (List.mem_append.mp hc).elim (reduced_width wide p bits c) (links_width p bits r.2 c)
    · obtain ⟨c,hc,s,hs⟩ := CNF.mem_vars.mp (links_scope p bits r.2 hx)
      exact CNF.mem_vars.mpr ⟨c,List.mem_append_right _ hc,s,hs⟩
    · intro a
      constructor
      · rintro ⟨d,full,bound⟩
        rw [CNF.eval_append,Bool.and_eq_true] at full
        obtain ⟨m,pin⟩ := branch_model wide used full.1
        have agrees := (links_exact ..).mp full.2
        exact ⟨_,m,(Literal.eval_eq_true_iff ..).mp pin,fun x hx => (agrees x hx).trans (bound x hx)⟩
      · rintro ⟨d,m,pin,bound⟩
        have pinEval : p.eval d = true := (Literal.eval_eq_true_iff ..).mpr pin
        have unchanged : SignedPropagationSubstitution.restore (substitution p bits) d = d :=
          branch_fixed wide used m pinEval
        refine ⟨d,?_,bound⟩
        rw [CNF.eval_append,Bool.and_eq_true]
        constructor
        · apply (reduced_eval r.1 p bits d).mpr
          refine ⟨pinEval,?_⟩
          change (board r.1).eval (SignedPropagationSubstitution.restore (substitution p bits) d) = true
          rw [unchanged]
          exact m.1
        · exact (links_exact ..).mpr (by rw [unchanged]; exact fun _ _ => rfl)

private theorem at_pivot_hit {d : Search} {v : Nat} {p : Phases} (h : atPivot d v = some p) :
    branch d (Native.source v,false) = some p.1 ∧ branch d (Native.source v,true) = some p.2 := by
  unfold atPivot at h
  obtain ⟨lo,low,out⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hi,high,eq⟩ := Option.map_eq_some_iff.mp out
  rcases eq with rfl
  exact ⟨low,high⟩

private theorem phases_hit {r : Region} {q : Phases} (h : phases r = some q) :
    narrow r.1.2 = true ∧ ∃ v,atPivot (GatePhase.prepare r.1,r.2) v = some q := by
  unfold phases at h
  split at h
  · rename_i thin
    obtain ⟨v,_,chosen⟩ := List.exists_of_findSome?_eq_some h
    exact ⟨thin,v,chosen⟩
  · cases h

theorem phases_width {r : Region} {q : Phases} (h : phases r = some q) :
    Implicate.Binary q := by
  obtain ⟨thin,_,run⟩ := phases_hit h
  obtain ⟨l,hi⟩ := at_pivot_hit run
  exact ⟨(branch_properties thin l).1,(branch_properties thin hi).1⟩

private theorem project_eq (f : CNF Nat) (ns : Names) (thin : ∀ c ∈ f,c.length ≤ 2) :
    project (f,ns) = GuardPrivate.summary f ns := by
  apply List.filter_congr
  intro c hc
  have short := ((BinaryCoreSummary.catalog_spec _ _).mp hc).1
  exact Bool.eq_iff_iff.mpr ((clauseCheck_exact thin c short).trans (GuardPrivate.rejects_exact thin c).symm)

private theorem project_width (f : CNF Nat) (ns : Names) :
    ∀ c ∈ project (f,ns),c.length ≤ 2 := by
  intro c hc
  exact ((BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp hc).1).1

theorem pair_projects {r : Region} {q : Phases} (h : phases r = some q) (a : Nat → Bool) :
    Unate.model (projected r.2 q) a ↔ Projection r a := by
  obtain ⟨thin,v,hv⟩ := phases_hit h
  obtain ⟨low,high⟩ := at_pivot_hit hv
  obtain ⟨lwidth,lscope,lmeans⟩ := branch_properties thin low
  obtain ⟨rwidth,rscope,rmeans⟩ := branch_properties thin high
  simp only [Unate.model,projected,project_eq _ _ lwidth,project_eq _ _ rwidth,
    GuardPrivate.summary_exact lwidth lscope,GuardPrivate.summary_exact rwidth rscope,lmeans,rmeans]
  constructor
  · rintro (⟨d,yes,_,agrees⟩ | ⟨d,yes,_,agrees⟩) <;> exact ⟨d,yes,agrees⟩
  · rintro ⟨d,yes,agrees⟩
    cases hh : d (Native.source v)
    · exact .inl ⟨d,yes,hh,agrees⟩
    · exact .inr ⟨d,yes,hh,agrees⟩

private theorem earlier_basis_complete {r : Region} {q : Phases} (h : phases r = some q)
    {g : CNF Nat} (alternative : ExactBinary r g) :
    g ⊆ SharedProduct.shared (projected r.2 q) := by
  obtain ⟨thin,v,hv⟩ := phases_hit h
  obtain ⟨l,h⟩ := at_pivot_hit hv
  obtain ⟨lwidth,_,lreads⟩ := branch_properties thin l
  obtain ⟨rwidth,_,rreads⟩ := branch_properties thin h
  intro c hc
  have short := alternative.1 c hc
  have alphabet := (BinaryCoreSummary.catalog_spec r.2 c).mpr ⟨short,alternative.2.1 c hc⟩
  apply SharedProduct.in_shared.mpr
  constructor
  · refine List.mem_filter.mpr ⟨alphabet,(clauseCheck_exact lwidth c short).mpr ?_⟩
    intro a yes
    obtain ⟨d,m,_,agrees⟩ := (lreads a).mp ⟨a,yes,fun _ _ => rfl⟩
    exact (CNF.eval_eq_true_iff ..).mp ((alternative.2.2 a).mpr ⟨d,m,agrees⟩) c hc
  · refine List.mem_filter.mpr ⟨alphabet,(clauseCheck_exact rwidth c short).mpr ?_⟩
    intro a yes
    obtain ⟨d,m,_,agrees⟩ := (rreads a).mp ⟨a,yes,fun _ _ => rfl⟩
    exact (CNF.eval_eq_true_iff ..).mp ((alternative.2.2 a).mpr ⟨d,m,agrees⟩) c hc

private theorem pair_width (ns : Names) (q : Phases) : Implicate.Binary (projected ns q) :=
  ⟨project_width q.1 ns,project_width q.2 ns⟩

private theorem context_width {q : Phases} (thin : Implicate.Binary q) :
    ∀ c ∈ (SharedProduct.prepare q).1,c.length ≤ 2 := by
  intro c hc
  rcases List.mem_append.mp hc with common | product
  · exact thin.1 c (SharedProduct.in_shared.mp common).1
  · exact of_decide_eq_true (List.mem_filter.mp product).2

private theorem prepare_holds (q : Phases) (a : Nat → Bool) :
    Unate.model q a ↔ (SharedProduct.prepare q).1.eval a = true ∧
      ((SharedProduct.prepare q).2.1 ++ (SharedProduct.prepare q).2.2).eval a = true := by
  rw [← SharedProduct.factor_eval]
  simp only [SharedProduct.prepare,SharedProduct.partition,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨base,pairs⟩
    have satisfies := (CNF.eval_eq_true_iff ..).mp pairs
    refine ⟨⟨base,(CNF.eval_eq_true_iff ..).mpr ?_⟩,
      (CNF.eval_eq_true_iff ..).mpr ?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    all_goals exact fun c hc => satisfies c (List.mem_filter.mp hc).1
  · rintro ⟨⟨base,short⟩,medium,long⟩
    refine ⟨base,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    by_cases size : c.length ≤ 2
    · exact (CNF.eval_eq_true_iff ..).mp short c (List.mem_filter.mpr ⟨hc,decide_eq_true size⟩)
    · by_cases mid : c.length = 3
      · exact (CNF.eval_eq_true_iff ..).mp medium c (List.mem_filter.mpr ⟨hc,beq_iff_eq.mpr mid⟩)
      · have large : 3 < c.length := by omega
        exact (CNF.eval_eq_true_iff ..).mp long c (List.mem_filter.mpr ⟨hc,decide_eq_true large⟩)

private theorem opposite_values (c : Clause Nat) (a : Nat → Bool) :
    (∀ l ∈ c.map flip,a l.1 = l.2) ↔ c.eval a ≠ true := by
  have flipped (l : Literal Nat) : a (flip l).1 = (flip l).2 ↔ a l.1 ≠ l.2 := by
    rcases l with ⟨x,s⟩
    cases hx : a x <;> cases s <;> simp [flip,hx]
  constructor
  · intro assignments yes
    obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp yes
    exact (flipped l).mp (assignments _ (List.mem_map_of_mem hl)) truth
  · intro no l hl
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
    exact (flipped t).mpr fun yes => no ((Clause.eval_eq_true_iff ..).mpr ⟨t,ht,yes⟩)

theorem test_means {p : SharedProduct.Prepared} (thin : ∀ c ∈ p.1,c.length ≤ 2) :
    test p = true ↔ ∀ a,p.1.eval a = true → (p.2.1 ++ p.2.2).eval a = true := by
  unfold test
  rw [List.all_eq_true]
  constructor
  · intro all a model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    by_contra hit
    exact (rejects_exact thin _).mp (all c hc) ⟨a,model,(opposite_values c a).mpr hit⟩
  · intro entails c hc
    apply (rejects_exact thin _).mpr
    rintro ⟨a,model,bad⟩
    exact (opposite_values c a).mp bad ((CNF.eval_eq_true_iff ..).mp (entails a model) c hc)

private theorem ctx_scope {r : Region} {q : Phases} {c : Clause Nat}
    (used : c ∈ (SharedProduct.prepare (projected r.2 q)).1) : ∀ l ∈ c,l.1 ∈ r.2 := by
  have side {f : CNF Nat} {e : Clause Nat} (he : e ∈ project (f,r.2)) :
      ∀ l ∈ e,l.1 ∈ r.2 :=
    ((BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp he).1).2
  rcases List.mem_append.mp used with common | product
  · exact side (SharedProduct.in_shared.mp common).1
  · obtain ⟨lo,hlo,hi,hhi,rfl⟩ := SharedProduct.in_products.mp (List.mem_filter.mp product).1
    intro l hl
    exact (List.mem_append.mp (List.mem_dedup.mp hl)).elim
      (side (SharedProduct.in_separate_left.mp hlo).1 l) (side (SharedProduct.in_separate_right.mp hhi).1 l)

private theorem known_exact {r : Region} {q : Phases} (h : phases r = some q)
    (testYes : test (SharedProduct.prepare (projected r.2 q)) = true) :
    ExactBinary r (SharedProduct.prepare (projected r.2 q)).1 := by
  let d := SharedProduct.prepare (projected r.2 q)
  have thin := context_width (pair_width r.2 q)
  have implied := (test_means thin).mp testYes
  refine ⟨thin,fun _ => ctx_scope,fun a => ?_⟩
  have part := prepare_holds (projected r.2 q) a
  have fold : d.1.eval a = true ↔ Unate.model (projected r.2 q) a := by
    constructor
    · exact fun first => part.mpr ⟨first,implied a first⟩
    · exact fun full => (part.mp full).1
  exact fold.trans (pair_projects h a)

theorem test_exact {r : Region} {d : SharedProduct.Prepared} (h : analyze r = some d) :
    test d = true ↔ ∃ g,ExactBinary r g := by
  obtain ⟨p,hp,eq⟩ := Option.map_eq_some_iff.mp h
  rcases eq with rfl
  constructor
  · exact fun yes => ⟨_,known_exact hp yes⟩
  · rintro ⟨g,alternative⟩
    have thin := context_width (pair_width r.2 p)
    apply (test_means thin).mpr
    intro a base
    have solid : g.eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      exact (CNF.eval_eq_true_iff ..).mp base c (List.mem_append_left _ (earlier_basis_complete hp alternative hc))
    have original := (pair_projects hp a).mpr ((alternative.2.2 a).mp solid)
    exact (prepare_holds (projected r.2 p) a |>.mp original).2

theorem summarize_exact {r : Region} {g : CNF Nat} (found : summarize r = some g) : ExactBinary r g := by
  obtain ⟨d,hd,done⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp hd
  rw [← eq] at done
  unfold compress at done
  split at done
  · rename_i accepted
    cases done
    exact known_exact hq accepted
  · cases done

private theorem branch_ready {r : Region} (wide : narrow r.1.2 = true) {v : Nat}
    (h : Ready r.1 v) (b : Bool) :
    (branch (GatePhase.prepare r.1,r.2) (Native.source v,b)).isSome = true := by
  let t := GuardImplicationTable.build (board r.1)
  let p : Literal Nat := (Native.source v,b)
  have all : (r.1.1.map (GatePhase.inspect (t,p))).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact inspect_total (board_width wide) (h b p hp)
  change (if rejects (t,[p]) then some ([] :: marks r.2)
    else (plan (t,p) r.1.1).map (fun bits => body (board r.1) p bits ++ links p bits r.2)).isSome = true
  by_cases bad : rejects (t,[p]) = true
  · simp only [ite_eq_left bad,Option.isSome_some]
  · simp only [ite_eq_right bad,plan,readPlan,ite_eq_left all,Option.map_some,Option.isSome_some]

theorem phases_ready {r : Region} (wide : narrow r.1.2 = true)
    {v : Nat} (hv : v ∈ pivots r.1.1) (ready : Ready r.1 v) :
    (phases r).isSome = true := by
  obtain ⟨lo,l⟩ := Option.isSome_iff_exists.mp (branch_ready wide ready false)
  obtain ⟨hi,h⟩ := Option.isSome_iff_exists.mp (branch_ready wide ready true)
  have good : atPivot (GatePhase.prepare r.1,r.2) v = some (lo,hi) := by simp [atPivot,l,h]
  rw [phases,ite_eq_left wide]
  cases outcome : (pivots r.1.1).findSome? (atPivot (GatePhase.prepare r.1,r.2)) with
  | none =>
    have nope := (List.findSome?_eq_none_iff.mp outcome) v hv
    rw [good] at nope
    cases nope
  | some _ => rfl

theorem summarize_total {r : Region} (wide : narrow r.1.2 = true)
    {v : Nat} (hv : v ∈ pivots r.1.1) (ready : Ready r.1 v)
    (expressible : ∃ g,ExactBinary r g) : (summarize r).isSome = true := by
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp (phases_ready wide hv ready)
  have hit : analyze r = some (SharedProduct.prepare (projected r.2 q)) := by simp [analyze,hq]
  have accept := (test_exact hit).mpr expressible
  simp only [summarize,hit,Option.bind_some,compress,ite_eq_left accept,Option.isSome_some]

def reports (emit : Region → Option (CNF Nat)) (p : Interface.Prepared) : List (Option (CNF Nat)) :=
  (Interface.regions p).map emit

def summaries (p : Interface.Prepared) : List (Option (CNF Nat)) := reports summarize p

def assemble (emit : Region → Option (CNF Nat)) (p : Interface.Prepared) : Option (CNF Nat) :=
  let results := reports emit p
  if results.all Option.isSome then some (p.2.1 ++ results.flatMap (·.getD [])) else none

def gather (p : Interface.Prepared) : Option (CNF Nat) := assemble summarize p

def compile (q : Input) : Option (CNF Nat) :=
  if narrow q.2 then gather (Interface.prepare q) else none

def run (q : Input) : Option Bool := (compile q).map Cslib.Complexity.TwoSAT.solve

theorem assemble_exact {q : Input} {g : CNF Nat} {emit : Region → Option (CNF Nat)}
    {rowProperty : Clause Nat → Prop} (external : ∀ c ∈ (Interface.prepare q).2.1,rowProperty c)
    (localExact : ∀ r f,emit r = some f →
      (∀ c ∈ f,rowProperty c) ∧ ∀ a,f.eval a = true ↔ Projection r a)
    (found : assemble emit (Interface.prepare q) = some g) :
    (∀ c ∈ g,rowProperty c) ∧ ∀ a,g.eval a = true ↔ Interface.Extends q a := by
  let p := Interface.prepare q
  unfold assemble at found
  dsimp only at found
  split at found
  next ready =>
    ·
      cases found
      have localResult (b : Names) (hb : b ∈ p.2.2) :
          ∃ localCNF, emit (Interface.region p b) = some localCNF := by
        have used : emit (Interface.region p b) ∈ reports emit p :=
          List.mem_map_of_mem (List.mem_map_of_mem hb)
        exact Option.isSome_iff_exists.mp (List.all_eq_true.mp ready _ used)
      have fromTable (c : Clause Nat) (used : c ∈ (reports emit p).flatMap (·.getD [])) :
          ∃ b ∈ p.2.2, ∃ f, emit (Interface.region p b) = some f ∧ c ∈ f := by
        obtain ⟨opt,hopt,atRow⟩ := List.mem_flatMap.mp used
        obtain ⟨r,rr,rfl⟩ := List.mem_map.mp hopt
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp rr
        obtain ⟨f,hf⟩ := localResult b hb
        exact ⟨b,hb,f,hf,by simpa only [hf,Option.getD_some] using atRow⟩
      constructor
      · intro c hc
        rcases List.mem_append.mp hc with cross | localRow
        · exact external c cross
        · obtain ⟨b,_,f,hf,used⟩ := fromTable c localRow
          exact (localExact _ _ hf).1 c used
      · intro a
        simp only [CNF.eval_append,Bool.and_eq_true]
        constructor
        · rintro ⟨cross,all⟩
          apply Interface.combine_models cross
          intro b hb
          obtain ⟨f,hf⟩ := localResult b hb
          apply ((localExact _ _ hf).2 a).mp
          apply (CNF.eval_eq_true_iff ..).mpr
          intro c hc
          have used : emit (Interface.region p b) ∈ reports emit p :=
            List.mem_map_of_mem (List.mem_map_of_mem hb)
          exact (CNF.eval_eq_true_iff ..).mp all c
            (List.mem_flatMap.mpr ⟨_,used,by simpa only [hf,Option.getD_some] using hc⟩)
        · rintro ⟨w,m,agrees⟩
          have pass := (Components.model_slots q w).mp m |>.1
          constructor
          · apply (CNF.eval_eq_true_iff ..).mpr
            intro c hc
            apply (Clause.eval_congr (τ := w) (fun l hl => ?_)).trans
              ((CNF.eval_eq_true_iff ..).mp pass c (List.mem_filter.mp hc).1)
            exact (agrees l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩))).symm
          · apply (CNF.eval_eq_true_iff ..).mpr
            intro c hc
            obtain ⟨b,hb,f,hf,used⟩ := fromTable c hc
            obtain ⟨d,localGood,agree⟩ := Interface.local_model m hb
            have localMatch : Agrees (Interface.region p b).2 d a := by
              intro x hx
              have both := List.mem_filter.mp hx
              exact (agree x (List.contains_iff_mem.mp both.2)).trans (agrees x both.1)
            exact (CNF.eval_eq_true_iff ..).mp (((localExact _ _ hf).2 a).mpr ⟨d,localGood,localMatch⟩) c used
  next _ => cases found

theorem compile_exact {q : Input} {g : CNF Nat} (found : compile q = some g) :
    (∀ c ∈ g,c.length ≤ 2) ∧ ∀ a,g.eval a = true ↔ Interface.Extends q a := by
  unfold compile at found
  split at found
  · rename_i wide
    apply assemble_exact (emit := summarize) (rowProperty := fun c => c.length ≤ 2) ?_ ?_ found
    · exact fun c hc => (narrow_iff _).mp wide c (List.mem_filter.mp hc).1
    · intro r f hf
      exact ⟨(summarize_exact hf).1,(summarize_exact hf).2.2⟩
  · cases found

theorem run_exact {q : Input} {b : Bool} (hit : run q = some b) : b = true ↔ Feasible q := by
  obtain ⟨g,hg,bit⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨thin,correct⟩ := compile_exact hg
  rw [← bit,Cslib.Complexity.TwoSAT.solve_eq_true_iff_mem,Cslib.Complexity.mem_TwoSAT,and_iff_right thin]
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨d,good,_⟩ := (correct a).mp yes
    exact ⟨d,good⟩
  · rintro ⟨a,good⟩
    exact ⟨a,(correct a).mpr ⟨a,good,fun _ _ => rfl⟩⟩

theorem run_total {q : Input} (wide : narrow q.2 = true)
    (ready : ∀ r ∈ Interface.regions (Interface.prepare q), ∃ v ∈ pivots r.1.1, Ready r.1 v)
    (expressible : ∀ r ∈ Interface.regions (Interface.prepare q), ∃ g,ExactBinary r g) :
    (run q).isSome = true := by
  have shape : narrow (Interface.prepare q).1.2 = true :=
    (narrow_iff _).mpr (fun c hc => (narrow_iff _).mp wide c (List.mem_filter.mp hc).1)
  have all : (reports summarize (Interface.prepare q)).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro opt seen
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp seen
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨v,hv,live⟩ := ready _ hr
    exact summarize_total (Components.slice_width shape b) hv live (expressible _ hr)
  simp only [run,compile,ite_eq_left wide,gather,assemble,ite_eq_left all,Option.map_some,Option.isSome_some]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Symbolic

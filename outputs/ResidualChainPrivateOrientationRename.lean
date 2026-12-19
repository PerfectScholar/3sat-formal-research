
import ResidualChainPrivateOrientationImage

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation.Image

open Cslib.Logic.PL
open ConflictTransversal (Vertex actual)
open SignedPropagationSubstitution (signedValue tautology)

set_option maxHeartbeats 1550000
set_option maxRecDepth 11000

def BothPolarities (f : CNF Nat) : Prop :=
  ∀ v ∈ f.vars, ∀ b : Bool, ∃ r ∈ f, (v,b) ∈ r

def DistinctRows (f : CNF Nat) : Prop := ∀ r ∈ f, (r.map Prod.fst).Nodup

theorem actual_occurs {f : CNF Nat} {p : Vertex} {l : Literal Nat} (look : actual f p = some l) :
    ∃ r ∈ f, l ∈ r := by
  cases found : f[p.1]? with
  | none => simp [actual,found] at look
  | some r =>
    have slot : r[p.2]? = some l := by simpa [actual,found] using look
    exact ⟨r,List.mem_of_getElem? found,List.mem_of_getElem? slot⟩

theorem occurs_actual {f : CNF Nat} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ f) (hl : l ∈ r) : ∃ p, actual f p = some l := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hl
  exact ⟨(i,j),ticket_at_row hi hj⟩

theorem source_live {f : CNF Nat} (mix : BothPolarities f) {x : Nat} (live : x ∈ vertices (board f)) :
    HasOpposite f x := by
  obtain ⟨p,l,rfl,read⟩ := live_iff.mp live
  obtain ⟨r,hr,hl⟩ := actual_occurs read
  have inSource : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using hl⟩
  obtain ⟨s,hs,other⟩ := mix _ inSource (!l.2)
  obtain ⟨q,found⟩ := occurs_actual hs other
  have liveQ : ticketName q ∈ vertices (board f) := live_iff.mpr ⟨q,_,rfl,found⟩
  exact ⟨ticketName q,(source_adjacency live liveQ).mpr (by
    rw [original_at read,original_at found]
    cases l.2 <;> simp)⟩

private theorem active_name {f : CNF Nat} {x : Nat} (used : x ∈ f.vars) :
    ∃ p l, actual f p = some l ∧ l.1 = x := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨p,read⟩ := occurs_actual hr hl
  exact ⟨p,(x,b),read,rfl⟩

noncomputable def coordinate (f : CNF Nat) (x : Nat) : Nat × Bool := by
  classical
  exact if active : ∃ p l, actual f p = some l ∧ l.1 = x then
    let r := rootOf (board f) (ticketName (Classical.choose active))
    (2*r,!(originalLit f r).2)
  else (2*x+1,false)

theorem coordinate_reads {f : CNF Nat} (mix : BothPolarities f) {p : Vertex} {l : Literal Nat}
    (read : actual f p = some l) :
    coordinate f l.1 = (2*rootOf (board f) (ticketName p),!(originalLit f (rootOf (board f) (ticketName p))).2) := by
  classical
  have existsPort : ∃ p l', actual f p = some l' ∧ l'.1 = l.1 := ⟨p,l,read,rfl⟩
  rw [coordinate,dite_eq_left existsPort]
  let q := Classical.choose existsPort
  obtain ⟨m,hq,agree⟩ := Classical.choose_spec existsPort
  have first : ticketName q ∈ vertices (board f) := live_iff.mpr ⟨q,m,rfl,hq⟩
  have second : ticketName p ∈ vertices (board f) := live_iff.mpr ⟨p,l,rfl,read⟩
  have same : (originalLit f (ticketName q)).1 = (originalLit f (ticketName p)).1 := by
    rw [original_at hq,original_at read]
    exact agree
  have eq := roots_agree first second (source_live mix first) (source_live mix second) same
  change (2*rootOf (board f) (ticketName q),!(originalLit f (rootOf (board f) (ticketName q))).2) = _
  rw [eq]

theorem coordinate_inj {f : CNF Nat} (mix : BothPolarities f) {x y : Nat}
    (hx : x ∈ f.vars) (hy : y ∈ f.vars) (agree : (coordinate f x).1 = (coordinate f y).1) :
    x = y := by
  obtain ⟨p,l,ap,keyP⟩ := active_name hx
  obtain ⟨q,m,aq,keyQ⟩ := active_name hy
  have equality := agree
  rw [← keyP,← keyQ,coordinate_reads mix ap,coordinate_reads mix aq] at equality
  simp only at equality
  have equal : rootOf (board f) (ticketName p) = rootOf (board f) (ticketName q) := by omega
  have liveP : ticketName p ∈ vertices (board f) := live_iff.mpr ⟨p,l,rfl,ap⟩
  have liveQ : ticketName q ∈ vertices (board f) := live_iff.mpr ⟨q,m,rfl,aq⟩
  have name := roots_reflect liveP liveQ equal
  rw [original_at ap,original_at aq,keyP,keyQ] at name
  exact name

theorem rewrites_source {f : CNF Nat} (mix : BothPolarities f) {p : Vertex} {l : Literal Nat}
    (look : actual f p = some l) :
    rewriteLit (prepare (board f)) (ticketName p) = SignedPropagationSubstitution.rename (coordinate f) l := by
  have live : ticketName p ∈ vertices (board f) := live_iff.mpr ⟨p,l,rfl,look⟩
  have none : blocked (board f) (tags (board f)) = [] := by simpa only [prepare] using none_blocked f
  rw [rewritten live,none,side_reads live,original_at look,SignedPropagationSubstitution.rename,coordinate_reads mix look]
  simp only [List.not_mem_nil,ite_false]
  change (_, (l.2 == (originalLit f (rootOf (board f) (ticketName p))).2)) =
    (_, signedValue l.2 (!(originalLit f (rootOf (board f) (ticketName p))).2))
  cases l.2 <;> cases (originalLit f (rootOf (board f) (ticketName p))).2 <;> rfl

attribute [local irreducible] rewriteLit prepare coordinate rootOf sideOf

private theorem rewrite_nodup {f : CNF Nat} (mix : BothPolarities f) (distinct : DistinctRows f)
    {r : Clause Nat} (used : r ∈ f) :
    ((r.reverse.map (SignedPropagationSubstitution.rename (coordinate f))).map Prod.fst).Nodup := by
  let rho (v : Nat) := (coordinate f v).1
  have same : ((r.reverse.map (SignedPropagationSubstitution.rename (coordinate f))).map Prod.fst) =
      (r.reverse.map Prod.fst).map rho := by simp [SignedPropagationSubstitution.rename,rho,List.map_map,Function.comp_def]
  rw [same]
  have nd : (r.reverse.map Prod.fst).Nodup := by rw [List.map_reverse,List.nodup_reverse]; exact distinct r used
  apply (List.nodup_map_iff_inj_on nd).mpr
  intro a ha b hb eq
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hb
  exact coordinate_inj mix (CNF.mem_vars.mpr ⟨r,used,l.2,List.mem_reverse.mp hl⟩)
    (CNF.mem_vars.mpr ⟨r,used,m.2,List.mem_reverse.mp hm⟩) eq

private theorem no_tautology {r : Clause Nat} (distinct : (r.map Prod.fst).Nodup) :
    tautology r = false := by
  apply Bool.eq_false_iff.mpr
  intro both
  obtain ⟨l,hl,opposed⟩ := List.any_eq_true.mp both
  obtain ⟨i,hi,atI⟩ := List.mem_iff_getElem.mp hl
  obtain ⟨j,hj,atJ⟩ := List.mem_iff_getElem.mp (List.contains_iff_mem.mp opposed)
  have hi' : i < (r.map Prod.fst).length := by simpa only [List.length_map] using hi
  have hj' : j < (r.map Prod.fst).length := by simpa only [List.length_map] using hj
  have eq : i = j := distinct.eq_of_getElem_eq hi' hj' (by
    rw [List.getElem_map,List.getElem_map,atI,atJ]
    rfl)
  subst j
  have impossible := atI.symm.trans atJ
  rcases l with ⟨v,b⟩
  cases b <;> simp [PropagationRepair.opposite] at impossible

private theorem indexed_row {f : CNF Nat} (mix : BothPolarities f) (distinct : DistinctRows f)
    {i : Nat} (hi : i < f.length) :
    ((menu (lengths f) ticket i).map (rewriteLit (prepare (board f)))).dedup =
      f[i].reverse.map (SignedPropagationSubstitution.rename (coordinate f)) := by
  let rewrite := rewriteLit (prepare (board f))
  let r := f[i]
  have words : (List.range r.length).map (fun j => rewrite (ticket i j)) =
      r.map (SignedPropagationSubstitution.rename (coordinate f)) := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      have h : j < r.length := by simpa only [List.length_map] using h2
      simp only [List.getElem_map,List.getElem_range]
      change rewrite (ticket i j) = SignedPropagationSubstitution.rename (coordinate f) r[j]
      exact rewrites_source (p := (i,j)) (l := r[j]) mix (ticket_at_row hi h)
  have rowEq : (menu (lengths f) ticket i).map rewrite = r.reverse.map (SignedPropagationSubstitution.rename (coordinate f)) := by
    unfold menu
    rw [widths hi,List.map_reverse,List.map_map]
    change ((List.range r.length).map (fun j => rewrite (ticket i j))).reverse = _
    rw [words,List.map_reverse]
  change ((menu (lengths f) ticket i).map rewrite).dedup = _
  rw [rowEq,List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst (rewrite_nodup mix distinct (List.getElem_mem hi)))]

private theorem no_denial (f : CNF Nat) {e : Nat × Nat} (he : e ∈ (board f).2) :
    tautology [(rewriteLit (prepare (board f)) e.1).negate,(rewriteLit (prepare (board f)) e.2).negate] = true := by
  obtain ⟨left,right⟩ := vertices_of_edge he
  obtain ⟨same,sign⟩ := (image_pair_exact left right).mp (.inl he)
  have none : blocked (board f) (tags (board f)) = [] := by simpa only [prepare] using none_blocked f
  rw [rewritten left,rewritten right,none,same]
  simp only [List.not_mem_nil,ite_false]
  cases a : sideOf (board f) e.1 <;> cases b : sideOf (board f) e.2 <;>
    simp_all [tautology,PropagationRepair.opposite,Std.Sat.Literal.negate]

theorem compressed_signed_relabel {f : CNF Nat} (mix : BothPolarities f) (distinct : DistinctRows f) :
    compressed (compact f) = f.map (fun r => r.reverse.map (SignedPropagationSubstitution.rename (coordinate f))) := by
  let g := board f
  let rows : CNF Nat := g.1.map (fun r => (r.map (rewriteLit (prepare g))).dedup)
  let denials : CNF Nat := g.2.map (fun e => [(rewriteLit (prepare g) e.1).negate,(rewriteLit (prepare g) e.2).negate])
  have rowEq : rows = f.map (fun r => r.reverse.map (SignedPropagationSubstitution.rename (coordinate f))) := by
    change (g.1.map _) = _
    rw [show g.1 = (List.range (lengths f).length).map (menu (lengths f) ticket) from demands_image f]
    apply List.ext_getElem
    · simp [lengths]
    · intro i h1 h2
      have hi : i < f.length := by simpa only [List.length_map] using h2
      simp only [List.getElem_map,List.getElem_range]
      exact indexed_row mix distinct hi
  have keep : rows.filter (fun r => !tautology r) = rows := by
    rw [rowEq]
    apply List.filter_eq_self.mpr
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    rw [no_tautology (rewrite_nodup mix distinct hr)]
    rfl
  have drop : denials.filter (fun r => !tautology r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    change ¬(!tautology [(rewriteLit (prepare (board f)) e.1).negate,
      (rewriteLit (prepare (board f)) e.2).negate]) = true
    rw [no_denial f he]
    decide
  change ((rows ++ denials : CNF Nat).filter (fun r => !tautology r)) = _
  rw [List.filter_append,keep,drop,List.append_nil,rowEq]

theorem compressed_eval {f : CNF Nat} (mix : BothPolarities f) (distinct : DistinctRows f) (a : Nat → Bool) :
    (compressed (compact f)).eval a = f.eval (SignedPropagationSubstitution.restore (coordinate f) a) := by
  rw [compressed_signed_relabel mix distinct]
  have reverseEval (r : Clause Nat) :
      Clause.eval (SignedPropagationSubstitution.restore (coordinate f) a) r.reverse =
        r.eval (SignedPropagationSubstitution.restore (coordinate f) a) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval_eq_true_iff,List.mem_reverse]
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff,List.forall_mem_map,
    SignedPropagationSubstitution.eval_rename_clause,reverseEval]

#print axioms coordinate_inj
#print axioms rewrites_source
#print axioms compressed_signed_relabel
#print axioms compressed_eval

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation.Image

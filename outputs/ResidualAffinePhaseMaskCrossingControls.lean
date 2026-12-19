import ResidualAffinePhaseMaskCrossingScan

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Crossing.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn)
open Cofactor (Assignment)
open DenialRank (Entails value value_zero)

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

def graph (x z w : Nat) (sign : Bool) : CNF Nat :=
  [[(x,false),(z,true),(w,true)],[(x,false),(z,true),(w,false)],
   [(x,false),(z,false),(w,true)],[(x,sign),(z,false),(w,false)]]

def sample (sign : Bool) : CNF Nat := graph 1 3 4 true ++ graph 2 3 4 sign

def relation : Eqn := ⟨[1,2],false⟩

theorem relation_exact (a : Assignment) : relation.Holds a ↔ a 1 = a 2 := by
  cases h₁ : a 1 <;> cases h₂ : a 2 <;> simp [relation,AffineEquation.Holds,h₁,h₂,Bool.add_eq_xor]

theorem graph_exact (x z w : Nat) (a : Assignment) :
    (graph x z w true).eval a = true ↔ a x = (a z && a w) := by
  cases hx : a x <;> cases hz : a z <;> cases hw : a w <;>
    simp [graph,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx,hz,hw]

theorem sample_exact (a : Assignment) :
    (sample true).eval a = true ↔ a 1 = (a 3 && a 4) ∧ a 2 = (a 3 && a 4) := by
  have side (f g : CNF Nat) : (f ++ g).eval a = true ↔ f.eval a = true ∧ g.eval a = true := by
    simp only [CNF.eval_eq_true_iff,List.forall_mem_append]
  rw [sample,side,graph_exact,graph_exact]

theorem sample_satisfiable : (sample true).Satisfiable := ⟨fun _ => false,(sample_exact _).mpr ⟨rfl,rfl⟩⟩

theorem sample_entails : Entails [] (sample true) relation :=
  fun a _ yes => let ⟨h₁,h₂⟩ := (sample_exact a).mp yes; (relation_exact a).mpr (h₁.trans h₂.symm)

theorem sample_ready (b : Bool) : (sample b).all (fun c => Quartet.eligible ([],c)) = true := by
  cases b <;> decide +kernel

theorem sample_crossing (b : Bool) (c : Row) (used : c ∈ sample b) : Crosses [] relation c := by
  have checked : (sample b).all (fun d => crosses (([],relation),d)) = true := by cases b <;> decide +kernel
  exact (crosses_exact ..).mp (List.all_eq_true.mp checked c used)

theorem sample_no_confined (b : Bool) : ((sample b).filter (Pentad.confined [] relation)).isEmpty = true := by
  cases b <;> decide +kernel

theorem overlap_count (b : Bool) : (overlaps ([],sample b)).length = 4 := by cases b <;> decide +kernel

theorem relation_found : relation ∈ inspect ([],sample true) := by
  let q : Query := ([],sample true)
  let pivot : AffineClauseVolume.BoundedOverlap.Pair := ([(1,false),(3,true),(4,true)],[(2,false),(3,true),(4,true)])
  have table : (overlaps q).head? = some pivot := by decide +kernel
  have possible : relation ∈ candidates pivot := by decide +kernel
  have works : obeys ((q,overlaps q),relation) = true := by decide +kernel
  have ready : q.2.all (fun c => Quartet.eligible (q.1,c)) = true := sample_ready true
  have size : q.2.length = 8 := rfl
  change relation ∈ inspect q
  simpa only [inspect,ready,ite_true,inspectReady,size,beq_self_eq_true,scan,table] using
    (show relation ∈ (candidates pivot).filter (fun e => obeys ((q,overlaps q),e)) from List.mem_filter.mpr ⟨possible,works⟩)

theorem flipped_not_implied : ¬ Entails [] (sample false) relation := by
  intro law
  let a : Assignment := fun n => n != 2
  have yes : (sample false).eval a = true := by decide +kernel
  have no : ¬ relation.Holds a := by decide +kernel
  exact no (law a (by simp [AffineSystem.Holds]) yes)

theorem flipped_rejects_relation : relation ∉ inspect ([],sample false) :=
  fun found => flipped_not_implied (inspect_sound (q := ([],sample false)) found)

private def fit (a : Assignment) (z w : Bool) : Assignment :=
  fun i => if i = 1 ∨ i = 2 then z && w else if i = 3 then z else if i = 4 then w else a i

private theorem fit_model (a : Assignment) (z w : Bool) : (sample true).eval (fit a z w) = true := by
  apply (sample_exact _).mpr
  simp [fit]

/-- The nonlinear graph fills its equality hyperplane under ternary affine mixing. -/
theorem affine_hull (e : Eqn) (law : Entails [] (sample true) e) (a : Assignment) (equal : a 1 = a 2) : e.Holds a := by
  have any (z w : Bool) : e.Holds (fit a z w) := law _ (by simp [AffineSystem.Holds]) (fit_model a z w)
  by_cases direct : a 1 = (a 3 && a 4)
  · have same : fit a (a 3) (a 4) = a := by
      funext i
      by_cases one : i = 1
      · subst i
        simp [fit,direct]
      by_cases two : i = 2
      · subst i
        simp [fit,← equal,direct]
      by_cases three : i = 3
      · subst i
        simp [fit]
      by_cases four : i = 4
      · subst i
        simp [fit]
      simp [fit,one,two,three,four]
    simpa only [same] using any (a 3) (a 4)
  · let p := fit a (!a 3) (a 4)
    let q := fit a (a 3) (!a 4)
    let r := fit a (!a 3) (!a 4)
    have hv : (!(a 3 && a 4)) = a 1 := by
      cases h₃ : a 3 <;> cases h₄ : a 4 <;> cases h₁ : a 1 <;> simp_all
    have parity : (!a 3 && a 4) + (a 3 && !a 4) + (!a 3 && !a 4) = !(a 3 && a 4) := by
      cases a 3 <;> cases a 4 <;> decide
    have same : (fun i => p i + q i + r i) = a := by
      funext i
      by_cases one : i = 1
      · subst i
        simpa [p,q,r,fit] using parity.trans hv
      by_cases two : i = 2
      · subst i
        simpa [p,q,r,fit] using parity.trans (hv.trans equal)
      by_cases three : i = 3
      · subst i
        cases h : a 3 <;> simp [p,q,r,fit,Bool.add_eq_xor,h]
      by_cases four : i = 4
      · subst i
        cases h : a 4 <;> simp [p,q,r,fit,Bool.add_eq_xor,h]
      simp only [p,q,r,fit,one,two,three,four,or_self,ite_false]
      cases a i <;> decide
    apply (value_zero ..).mp
    rw [← same,DenialRank.value_mix,(value_zero e p).mpr (any _ _),
      (value_zero e q).mpr (any _ _),(value_zero e r).mpr (any _ _)]
    rfl

theorem unique_affine {e : Eqn} (law : Entails [] (sample true) e)
    (off : XORSAT.Satisfiable [AffineWidthTwo.negate e]) :
    ∀ a : Assignment, relation.Holds a ↔ e.Holds a := by
  let zero : Eqn := ⟨[],false⟩
  have empty (a : Assignment) : AffineSystem.Holds [] a := by simp [AffineSystem.Holds]
  have live : XORSAT.Satisfiable ([relation] ++ []) := ⟨fun _ => false,
    (PairHalf.holds_cons ..).mpr ⟨(relation_exact _).mpr rfl,empty _⟩⟩
  have h (a : Assignment) (_ : AffineSystem.Holds [] a) (r : AffineSystem.Holds [relation] a) : e.Holds a :=
    affine_hull e law a ((relation_exact a).mp (r _ List.mem_cons_self))
  obtain ⟨g,used,agrees⟩ := DenialRank.sums_represent live h
  have possibilities : g = zero ∨ g = DenialRank.xorRow relation zero := by simpa [DenialRank.sums,zero] using used
  have zeroValue (a : Assignment) : value zero a = false := rfl
  rcases possibilities with same | same
  · obtain ⟨a,model⟩ := off
    have no := (AffineWidthTwo.negate_exact ..).mp (model _ List.mem_cons_self)
    have eq := agrees a (empty a)
    rw [same,zeroValue] at eq
    exact (no ((value_zero ..).mp eq.symm)).elim
  · intro a
    have eq := agrees a (empty a)
    have unchanged : value relation a + false = value relation a := by cases value relation a <;> decide
    rw [same,DenialRank.value_xor,zeroValue,unchanged] at eq
    rw [← value_zero,← value_zero,eq]

theorem proper_subcollection {f : CNF Nat} {e : Eqn} (size : f.length ≤ 7) (uses : f ⊆ sample true)
    (off : XORSAT.Satisfiable [AffineWidthTwo.negate e]) : ¬ Entails [] f e := by
  intro law
  have subsetLaw : Entails [] (sample true) e := by
    intro a base full
    apply law a base
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp full c (uses hc)
  have targetLaw : Entails [] f relation := fun a base yes => (unique_affine subsetLaw off a).mpr (law a base yes)
  have sides : XORSAT.Satisfiable [relation] ∧ XORSAT.Satisfiable [AffineWidthTwo.negate relation] := by
    apply crosses_sides (c := (sample true).headD [])
    apply sample_crossing true
    decide +kernel
  have ranks (c : Row) (hc : c ∈ f) : DenialRank.RankAtLeast [] c 3 := fun _ =>
    ((Quartet.eligible_exact ..).mp (List.all_eq_true.mp (sample_ready true) c (uses hc))).2.2.ge
  have lower := Pentad.confinement_lower 2 sides.1 sides.2 ranks targetLaw
  have empty : f.filter (Pentad.confined [] relation) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨listed,conf⟩ := List.mem_filter.mp hc
    obtain ⟨a,ha⟩ := (sample_crossing true c (uses listed)).1
    obtain ⟨on,region⟩ := (PairHalf.holds_cons ..).mp ha
    obtain ⟨deny,base⟩ := (AffineRelativeBasis.holds_append ..).mp region
    exact (Pentad.confined_exact ..).mp conf a base ((AffineClauseVolume.deny_exact ..).mp deny) on
  simp only [empty,List.length_nil,Nat.add_zero] at lower
  omega

def rawInput : Query := MinimumClause.ofCNF (sample true)

local notation "fixture" => (([],sample true) : Query)

private theorem quartet_empty : Quartet.learned fixture = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨f,used,hit⟩ := List.mem_filterMap.mp he
  have ready := Quartet.groups_ready used
  have size : f.length = 4 := by
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp used
    rfl
  have law (a : Assignment) (on : AffineSystem.Holds [] a) : e.Holds a ↔ f.eval a = true :=
    Quartet.inspectReady_exact (q := ([],f)) (fun c hc => (ready c hc).2) hit a on
  have present : f.headD [] ∈ f := by
    cases h : f with
    | nil => simp [h] at size
    | cons => exact List.mem_cons_self
  have live := ((Quartet.eligible_exact ..).mp (ready _ present).2).2.1
  obtain ⟨a,ha⟩ := live
  obtain ⟨deny,base⟩ := (AffineRelativeBasis.holds_append ..).mp ha
  have no := (AffineClauseVolume.deny_exact ..).mp deny
  have outside : XORSAT.Satisfiable [AffineWidthTwo.negate e] := by
    refine ⟨a,(PairHalf.holds_cons ..).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr ?_,base⟩⟩
    intro yes
    exact Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp ((law a base).mp yes) _ present))
  exact proper_subcollection (e := e) (by omega) (fun _ hc => (ready _ hc).1) outside
    (fun a on yes => (law a on).mpr yes)

private theorem pentad_empty : Pentad.learned fixture = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨f,used,hit⟩ := List.mem_filterMap.mp he
  have ready := Pentad.groups_ready used
  have size := (Pentad.groups_exact.mp used).1
  have small (c : Row) (hc : c ∈ f) : c.length ≤ 3 := ((Quartet.eligible_exact ..).mp (ready c hc).2).1.le
  have checked : Pentad.check (([],f),e) = true := by
    apply List.find?_some (p := fun g => Pentad.check (([],f),g))
    simpa [Pentad.inspectReady,size] using hit
  obtain ⟨_,outside,law⟩ := (Pentad.check_exact (q := ([],f)) size.le small).mp checked
  exact proper_subcollection (e := e) (by omega) (fun _ hc => (ready _ hc).1) outside law

theorem preparation_learns :
    (Feedback.close (Pentad.prepare rawInput)).1 = [] ∧ relation ∈ (prepare rawInput).1 := by
  have entry : rawInput = fixture := by decide +kernel
  have fixed : Feedback.Fixed fixture := (Feedback.step_fixed _).mp (by decide +kernel)
  have closed : Feedback.close fixture = fixture := Feedback.close_at_fixed _ 0 (by omega) fixed
  have old4 : Quartet.prepare fixture = fixture :=
    by simp [Quartet.prepare,closed,Quartet.strengthen,quartet_empty]
  have old5 : Pentad.prepare fixture = fixture :=
    by simp [Pentad.prepare,old4,closed,Pentad.strengthen,pentad_empty]
  have pending : Quartet.pending fixture = sample true := by decide +kernel
  have group : sample true ∈ groups fixture := groups_exact.mpr ⟨rfl,pending.symm ▸ List.Sublist.refl _⟩
  have recognition : relation ∈ inspectReady fixture := by
    simpa [inspect,sample_ready true] using relation_found
  have fact : relation ∈ learned fixture := List.mem_flatMap.mpr ⟨sample true,group,recognition⟩
  exact ⟨by simp [entry,old5,closed],by simpa [entry,prepare,old5,closed,strengthen] using fact⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Crossing.Controls

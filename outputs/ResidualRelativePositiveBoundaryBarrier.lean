import ResidualRelativePositiveBoundary
import PvsNPNativeBridge

/-! Exact relative binary representability contains UNSAT, even over a positive matching. -/
namespace CanonicalResidual.RelativePositiveBoundary.Barrier

open Cslib.Logic.PL Cslib.Complexity
open PositiveBoundary (Packets)
open BoundaryStates (majority MajorityClosed)
open SameScopeTrim (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

abbrev Query := CNF Nat × Packets

def Models (q : Query) (a : Nat → Bool) : Prop :=
  q.1.eval a = true ∧ PositiveBoundary.Holds q.2 a

def HasSummary (q : Query) : Prop :=
  ∃ g : CNF Nat, ProjectedPins.Binary g ∧
    ∀ a, q.1.eval a = true → (g.eval a = true ↔ PositiveBoundary.Holds q.2 a)

def HasProjectedSummary (q : Query) : Prop :=
  ∃ g : CNF Nat, ProjectedPins.Binary g ∧ ∀ a, q.1.eval a = true →
    (GuardedCoreProjection.Projects g (q.1.vars ++ PositiveBoundary.names q.2) a ↔
      PositiveBoundary.Holds q.2 a)

def pos (v : Nat) : Nat := 4 * v + 4
def neg (v : Nat) : Nat := 4 * v + 5

def row (v : Nat) : Clause Nat := [(pos v,true),(neg v,true)]
def both (v : Nat) : Names := [pos v,neg v]

def opposite (l : Literal Nat) : Nat := if l.2 then neg l.1 else pos l.1

def frame (f : CNF Nat) : CNF Nat := f.distinctVars.map row

def flags : Packets := [[0],[1],[2]]

def demands (f : CNF Nat) : Packets :=
  flags ++ f.distinctVars.map both ++ f.map (List.map opposite)

def fromFormula (f : CNF Nat) : Query := (frame f,demands f)

def lift (a : Nat → Bool) (flag v : Nat) : Bool :=
  if v < 3 then v == flag else if v % 4 = 0 then a ((v-4)/4) else !a ((v-5)/4)

set_option maxHeartbeats 1800000

theorem frame_matching (f : CNF Nat) : ∀ c ∈ frame f,
    ∃ v ∈ f.vars, c = row v := by
  intro c used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
  exact ⟨v,CNF.mem_distinctVars.mp hv,rfl⟩

theorem matching_edge_disjoint {v w : Nat} (different : v ≠ w) :
    ∀ n ∈ both v,n ∉ both w := by
  intro n left right
  simp only [both,List.mem_cons,List.not_mem_nil,or_false,pos,neg] at left right
  omega

theorem frame_binary (f : CNF Nat) : ProjectedPins.Binary (frame f) := by
  intro c used
  obtain ⟨v,_,rfl⟩ := frame_matching f c used
  rfl

theorem demands_width {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    ∀ p ∈ demands f,p.length ≤ 3 := by
  intro p used
  rcases List.mem_append.mp used with first | last
  · rcases List.mem_append.mp first with flag | rails
    · simp only [flags,List.mem_cons,List.not_mem_nil,or_false] at flag
      rcases flag with rfl | rfl | rfl <;> decide
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp rails
      simp [both]
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp last
    simpa only [List.length_map] using width c hc

theorem lift_pos (a : Nat → Bool) (i v : Nat) : lift a i (pos v) = a v := by
  have large : ¬pos v < 3 := by unfold pos; omega
  have mod : pos v % 4 = 0 := by unfold pos; omega
  have div : (pos v-4)/4 = v := by unfold pos; omega
  simp [lift,large,mod,div]

theorem lift_neg (a : Nat → Bool) (i v : Nat) : lift a i (neg v) = !a v := by
  have large : ¬neg v < 3 := by unfold neg; omega
  have mod : neg v % 4 ≠ 0 := by unfold neg; omega
  have div : (neg v-5)/4 = v := by unfold neg; omega
  simp [lift,large,mod,div]

theorem flag_never_rail {v : Nat} : 3 ≤ pos v ∧ 3 ≤ neg v := by simp [pos,neg]

private theorem row_exact (a : Nat → Bool) (v : Nat) :
    (row v).eval a = true ↔ a (pos v) = true ∨ a (neg v) = true := by
  simp [row,Clause.eval_cons,Literal.eval,Bool.or_eq_true]

theorem lift_frame (f : CNF Nat) (a : Nat → Bool) (i : Nat) : (frame f).eval (lift a i) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨v,_,rfl⟩ := frame_matching f c used
  apply (row_exact ..).mpr
  cases bit : a v <;> simp [lift_pos,lift_neg,bit]

private theorem both_mem {f : CNF Nat} {v : Nat} (used : v ∈ f.vars) : both v ∈ demands f :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (CNF.mem_distinctVars.mpr used)))

private theorem drop_mem {f : CNF Nat} {c : Clause Nat} (used : c ∈ f) :
    c.map opposite ∈ demands f :=
  List.mem_append_right _ (List.mem_map_of_mem used)

private theorem active_models (f : CNF Nat) (a : Nat → Bool) {i : Nat} (small : i < 3) :
    Models (fromFormula f) (lift a i) := by
  have which : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have present : [i] ∈ flags := by
    rcases which with rfl | rfl | rfl <;> decide
  exact ⟨lift_frame f a i, [i],List.mem_append_left _ (List.mem_append_left _ present),by simp [lift,small]⟩

theorem majority_lifts (a : Nat → Bool) :
    (fun v => majority (lift a 0 v) (lift a 1 v) (lift a 2 v)) = lift a 3 := by
  funext v
  by_cases on : v < 3
  · obtain h | h | h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    all_goals subst v; rfl
  · simp only [lift,on,ite_false]
    cases (if v % 4 = 0 then a ((v-4)/4) else !a ((v-5)/4)) <;> rfl

private theorem opposite_in_lift (a : Nat → Bool) (i : Nat) (l : Literal Nat) :
    lift a i (opposite l) = !l.eval a := by
  rcases l with ⟨v,sign⟩
  cases sign <;> cases bit : a v <;> simp [opposite,lift_pos,lift_neg,Literal.eval,bit]

theorem sat_uncovered {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    ¬ PositiveBoundary.Holds (demands f) (lift a 3) := by
  rintro ⟨p,hp,all⟩
  rcases List.mem_append.mp hp with first | last
  · rcases List.mem_append.mp first with flag | pair
    · simp only [flags,List.mem_cons,List.not_mem_nil,or_false] at flag
      rcases flag with rfl | rfl | rfl <;> exact Bool.false_ne_true (all _ List.mem_cons_self)
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp pair
      have one : a v = true := (lift_pos a 3 v).symm.trans
        (all (pos v) (List.mem_cons_self : pos v ∈ both v))
      have two := all (neg v) (List.mem_cons_of_mem _ List.mem_cons_self : neg v ∈ both v)
      simp [lift_neg,one] at two
  · obtain ⟨c,used,rfl⟩ := List.mem_map.mp last
    obtain ⟨l,hl,trueLit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c used)
    have check := all (opposite l) (List.mem_map_of_mem hl)
    have yes := (Literal.eval_eq_true_iff a l).mpr trueLit
    rw [opposite_in_lift,yes] at check
    contradiction

theorem uncovered_sat {f : CNF Nat} {a : Nat → Bool} (valid : (frame f).eval a = true)
    (missed : ¬ PositiveBoundary.Holds (demands f) a) : f.eval (a ∘ pos) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  apply Bool.eq_true_of_not_eq_false
  intro bad
  apply missed
  refine ⟨c.map opposite,drop_mem used,?_⟩
  intro w hw
  obtain ⟨⟨v,sign⟩,seen,rfl⟩ := List.mem_map.mp hw
  have live : v ∈ f.vars := CNF.mem_vars.mpr ⟨c,used,sign,seen⟩
  have either := (row_exact a v).mp
    ((CNF.eval_eq_true_iff ..).mp valid _ (List.mem_map_of_mem (CNF.mem_distinctVars.mpr live)))
  have litBad : Literal.eval (a ∘ pos) (v,sign) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact Bool.false_ne_true (bad.symm.trans ((Clause.eval_eq_true_iff ..).mpr
      ⟨_,seen,(Literal.eval_eq_true_iff ..).mp yes⟩))
  cases sign
  · simpa [opposite,Literal.eval,Function.comp_def] using litBad
  · have off : a (pos v) = false := by simpa [Literal.eval,Function.comp_def] using litBad
    simpa [opposite,off] using either

theorem summary_majority {q : Query} (thin : ProjectedPins.Binary q.1) (has : HasSummary q) :
    MajorityClosed (Models q) := by
  obtain ⟨g,width,exactOn⟩ := has
  intro a b c x y z
  have exterior := BinaryCoreSummary.widthTwo_majority q.1 thin a b c x.1 y.1 z.1
  exact ⟨exterior,(exactOn _ exterior).mp (BinaryCoreSummary.widthTwo_majority g width a b c
    ((exactOn a x.1).mpr x.2) ((exactOn b y.1).mpr y.2) ((exactOn c z.1).mpr z.2))⟩

theorem projected_summary_majority {q : Query} (thin : ProjectedPins.Binary q.1)
    (has : HasProjectedSummary q) : MajorityClosed (Models q) := by
  obtain ⟨g,width,exactOn⟩ := has
  intro a b c x y z
  have exterior := BinaryCoreSummary.widthTwo_majority q.1 thin a b c x.1 y.1 z.1
  exact ⟨exterior,(exactOn _ exterior).mp (BinaryCoreSummary.projected_majority g _ width a b c
    ((exactOn a x.1).mpr x.2) ((exactOn b y.1).mpr y.2) ((exactOn c z.1).mpr z.2))⟩

theorem closed_implies_unsat {f : CNF Nat} (closed : MajorityClosed (Models (fromFormula f))) :
    ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  have good := closed _ _ _ (active_models f a (i := 0) (by decide))
    (active_models f a (i := 1) (by decide)) (active_models f a (i := 2) (by decide))
  rw [majority_lifts] at good
  exact sat_uncovered model good.2

theorem summary_iff_unsat (f : CNF Nat) : HasSummary (fromFormula f) ↔ ¬f.Satisfiable := by
  constructor
  · exact fun has => closed_implies_unsat (summary_majority (frame_binary f) has)
  · intro unsat
    refine ⟨[],(fun _ bad => (List.not_mem_nil bad).elim),fun a ha => ?_⟩
    have covered : PositiveBoundary.Holds (demands f) a := by
      by_contra no
      exact unsat ⟨a ∘ pos,uncovered_sat ha no⟩
    exact ⟨fun _ => covered,fun _ => rfl⟩

theorem projected_summary_iff_unsat (f : CNF Nat) :
    HasProjectedSummary (fromFormula f) ↔ ¬f.Satisfiable := by
  constructor
  · exact fun has => closed_implies_unsat (projected_summary_majority (frame_binary f) has)
  · intro unsat
    refine ⟨[],(fun _ bad => (List.not_mem_nil bad).elim),fun a ha => ?_⟩
    have covered : PositiveBoundary.Holds (demands f) a := by
      by_contra no
      exact unsat ⟨a ∘ pos,uncovered_sat ha no⟩
    exact ⟨fun _ => covered,fun _ => ⟨a,rfl,fun _ _ => rfl⟩⟩

theorem normalization_declines {f : CNF Nat} {v : Nat} (used : v ∈ f.vars) :
    normalize (frame f) (demands f) = none := by
  cases hit : normalize (frame f) (demands f) with
  | none => rfl
  | some qs =>
    exfalso
    have pass : (normalize (frame f) (demands f)).isSome = true := by simp [hit]
    have flag : [0] ∈ demands f :=
      List.mem_append_left _ (List.mem_append_left _ (show [0] ∈ flags by decide))
    have sample (a : Nat → Bool) : Realizes (frame f) [0] (lift a 0) :=
      ⟨lift_frame f a 0, by simp [lift]⟩
    obtain ⟨a,ha,minimum⟩ :=
      ((normalize_domain (frame_binary f) (demands f)).mp pass) [0] flag ⟨_,sample (fun _ => false)⟩
    have valid := (row_exact a v).mp ((CNF.eval_eq_true_iff ..).mp ha.1 _ <|
      List.mem_map_of_mem (CNF.mem_distinctVars.mpr used))
    have live (w : Nat) (inBoth : w ∈ both v) : w ∈ PositiveBoundary.names (demands f) :=
      List.mem_dedup.mpr (List.mem_flatten.mpr ⟨both v,both_mem used,inBoth⟩)
    rcases valid with left | right
    · have on := minimum (lift (fun _ => false) 0) (sample _) (pos v)
        (live _ List.mem_cons_self) left
      rw [lift_pos] at on
      contradiction
    · have on := minimum (lift (fun _ => true) 0) (sample _) (neg v)
        (live _ (List.mem_cons_of_mem _ List.mem_cons_self)) right
      rw [lift_neg] at on
      contradiction

theorem easy_model (f : CNF Nat) : Models (fromFormula f) (lift (fun _ => false) 0) :=
  active_models f _ (by decide)

end CanonicalResidual.RelativePositiveBoundary.Barrier

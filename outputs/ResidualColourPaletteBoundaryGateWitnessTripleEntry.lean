import ResidualColourPaletteBoundaryGateWitnessTriple

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessTriple

open Cslib.Logic.PL
open Support (Bank Scope Table Setup)
open WitnessSplit (Covered)
open WitnessPath (Edges Supported)
open WitnessSparse (Regular Links Marked)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev Test := (Edges × WitnessSparse.Graph) × ChoiceRow
abbrev Step := (Edges × Links) × WitnessSparse.Graph

def eligible (q : Test) : Bool :=
  let ns := WitnessSparse.neighbors (q.1.2,q.2)
  if ns.length ≤ 2 then true
  else if q.2.length ≤ 3 then !obstruction (q.1.1,slots q.2,ns)
  else false

def pick (q : Edges × WitnessSparse.Graph) : Option ChoiceRow :=
  q.2.1.find? fun r => eligible (q,r)

def advance (q : Step) : WitnessSparse.Graph :=
  (pick (q.1.1,q.2)).elim q.2 fun r => WitnessSparse.fill ((q.1.2,q.2),r)

def sweep (q : Edges × WitnessSparse.Graph) : WitnessSparse.Graph :=
  (fun g => advance ((q.1,WitnessSparse.links q.2.1),g))^[q.2.1.length] q.2

def finish (q : Scope × Edges) : Option Bool :=
  if WitnessPath.killed (q.1.2,q.2) then some false
  else if (sweep (q.2,WitnessSparse.graph q)).1.isEmpty then some true else none

def solve (s : Scope) : Option Bool := finish (s,WitnessPath.close (s.2,WitnessPath.initial s))

private theorem neighbor_mem {g : WitnessSparse.Graph} {r t : ChoiceRow} :
    t ∈ WitnessSparse.neighbors (g,r) ↔
      t ∈ g.1 ∧ t ≠ r ∧ WitnessSparse.adjacent (g.2,(r,t)) = true := by
  simp only [WitnessSparse.neighbors,List.mem_filter,Bool.and_eq_true,bne_iff_ne]

private theorem rest_mem {g : WitnessSparse.Graph} {r t : ChoiceRow} :
    t ∈ WitnessSparse.remaining (g,r) ↔ t ∈ g.1 ∧ t ≠ r := by
  simp only [WitnessSparse.remaining,List.mem_filter,bne_iff_ne]

private theorem reverse_adjacent (ls : Links) (r t : ChoiceRow) :
    WitnessSparse.adjacent (ls,(r,t)) = true ↔ WitnessSparse.adjacent (ls,(t,r)) = true := by
  simp only [WitnessSparse.adjacent_exact,or_comm]

private theorem fill_edge {whole : CNF Nat} {g : WitnessSparse.Graph} {r u v : ChoiceRow}
    (under : g.1 ⊆ whole) (hu : u ∈ g.1) (hv : v ∈ g.1) (uAway : u ≠ r) (vAway : v ≠ r)
    (apart : u ≠ v) (edge : WitnessSparse.adjacent (g.2,(u,v)) = true ∨
      (WitnessSparse.adjacent (g.2,(r,u)) = true ∧ WitnessSparse.adjacent (g.2,(r,v)) = true)) :
    WitnessSparse.adjacent ((WitnessSparse.fill ((WitnessSparse.links whole,g),r)).2,(u,v)) = true := by
  apply WitnessSparse.adjacent_exact.mpr
  apply Or.inl
  refine List.mem_filter.mpr ⟨WitnessSparse.links_exact.mpr ⟨under hu,under hv,apart.symm⟩,?_⟩
  simp only [WitnessSparse.keep,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne]
  tauto

theorem fill_lifts {es : Edges} {whole base : CNF Nat} {g : WitnessSparse.Graph} {r : ChoiceRow}
    (outer : g.1 ⊆ whole) (roots : g.1 ⊆ base)
    (live : ∀ t ∈ base,t ≠ []) (diags : ∀ t ∈ base,∀ p ∈ t,(p,p) ∈ es)
    (valid : Supported base es) (good : Regular es) (rt : r ∈ g.1)
    (gate : eligible ((es,g),r) = true)
    {a : ChoiceRow → Literal Nat} (marked : Marked es (WitnessSparse.fill ((WitnessSparse.links whole,g),r)) a) :
    ∃ assign,Marked es g assign := by
  let ns := WitnessSparse.neighbors (g,r)
  by_cases small : ns.length ≤ 2
  · exact WitnessSparse.fill_lifts outer roots live diags valid good rt small marked
  · have pass : (if r.length ≤ 3 then !obstruction (es,slots r,ns) else false) = true := by
      change (if ns.length ≤ 2 then true else if r.length ≤ 3 then !obstruction (es,slots r,ns) else false) = true at gate
      rwa [ite_eq_right small] at gate
    have shape : r.length ≤ 3 := by
      by_contra no
      simp only [ite_eq_right no,Bool.false_eq_true] at pass
    have noHit : obstruction (es,slots r,ns) = false := by
      rw [ite_eq_left shape] at pass
      cases h : obstruction (es,slots r,ns)
      · rfl
      · rw [h] at pass
        cases pass
    have base := roots rt
    have left {t : ChoiceRow} (used : t ∈ g.1) (away : t ≠ r) :
        t ∈ (WitnessSparse.fill ((WitnessSparse.links whole,g),r)).1 :=
      rest_mem.mpr ⟨used,away⟩
    have chosen (t : ChoiceRow) (used : t ∈ ns) : a t ∈ t :=
      (marked.1 t (left (neighbor_mem.mp used).1 (neighbor_mem.mp used).2.1)).1
    have paired (u : ChoiceRow) (hu : u ∈ ns) (v : ChoiceRow) (hv : v ∈ ns) : (a u,a v) ∈ es := by
      obtain ⟨uBase,uAway,uEdge⟩ := neighbor_mem.mp hu
      obtain ⟨vBase,vAway,vEdge⟩ := neighbor_mem.mp hv
      by_cases same : u = v
      · subst v
        exact (marked.1 u (left uBase uAway)).2
      · exact marked.2 u (left uBase uAway) v (left vBase vAway) same
          (fill_edge outer uBase vBase uAway vAway same (Or.inr ⟨uEdge,vEdge⟩))
    have support p q (used : (p,q) ∈ es) := valid (p,q) used r base
    obtain ⟨p,hp,fits⟩ := common_of_triangle_free (live r base) shape chosen paired support noHit
    have pp := diags r base p hp
    let assign (t : ChoiceRow) := if t = r then p else a t
    refine ⟨assign,?_,?_⟩
    · intro t ht
      by_cases eq : t = r
      · subst t
        simpa only [assign,ite_true] using And.intro hp pp
      · simpa only [assign,ite_eq_right eq] using marked.1 t (left ht eq)
    · intro u hu v hv different edge
      by_cases eqU : u = r
      · subst u
        have around : v ∈ ns := neighbor_mem.mpr ⟨hv,different.symm,edge⟩
        simpa only [assign,ite_true,ite_eq_right different.symm] using good.symm (fits v around)
      · by_cases eqV : v = r
        · subst v
          have around : u ∈ ns := neighbor_mem.mpr ⟨hu,eqU,(reverse_adjacent _ _ _).mp edge⟩
          simpa only [assign,ite_eq_right eqU,ite_true] using fits u around
        · have copied := fill_edge outer hu hv eqU eqV different (Or.inl edge)
          simpa only [assign,ite_eq_right eqU,ite_eq_right eqV] using
            marked.2 u (left hu eqU) v (left hv eqV) different copied

theorem advance_rows (q : Step) : (advance q).1.Sublist q.2.1 := by
  cases h : pick (q.1.1,q.2) with
  | none => simp [advance,h]
  | some r => simpa only [advance,h,Option.elim_some,WitnessSparse.fill,WitnessSparse.remaining] using
      (List.filter_sublist (l := q.2.1) (p := (· != r)))

theorem advance_links (q : Step) {budget : Links} (bounded : q.2.2.Sublist budget)
    (catalogued : q.1.2.Sublist budget) : (advance q).2.Sublist budget := by
  cases h : pick (q.1.1,q.2) with
  | none => simpa only [advance,h,Option.elim_none] using bounded
  | some r =>
    have pushed : (advance q).2.Sublist q.1.2 := by
      simpa only [advance,h,Option.elim_some,WitnessSparse.fill] using
        (List.filter_sublist (l := q.1.2) (p := fun e => WitnessSparse.keep ((q.2,r),e)))
    exact pushed.trans catalogued

theorem sweep_lifts {es : Edges} {g : WitnessSparse.Graph}
    (allLive : ∀ r ∈ g.1,r ≠ []) (diags : ∀ r ∈ g.1,∀ p ∈ r,(p,p) ∈ es)
    (valid : Supported g.1 es) (good : Regular es) (empty : (sweep (es,g)).1 = []) :
    ∃ a,Marked es g a := by
  let tick (w : WitnessSparse.Graph) := advance ((es,WitnessSparse.links g.1),w)
  have lift (n : Nat) (v : WitnessSparse.Graph) (subset : v.1 ⊆ g.1)
      (result : (tick^[n] v).1 = []) : ∃ a,Marked es v a := by
    induction n generalizing v with
    | zero => exact ⟨fun _ => (0,false),by simp only [Function.iterate_zero_apply] at result; simp [Marked,result]⟩
    | succ n ih =>
      have lower : (tick v).1 ⊆ g.1 := fun p hp => subset ((advance_rows _).subset hp)
      obtain ⟨a,ha⟩ := ih (tick v) lower (by rwa [Function.iterate_succ_apply] at result)
      cases h : pick (es,v) with
      | none => exact ⟨a,by simpa only [tick,advance,h,Option.elim_none] using ha⟩
      | some r =>
        have point : v.1.find? (fun r => eligible ((es,v),r)) = some r := h
        have passes := List.find?_some (p := fun r => eligible ((es,v),r)) point
        exact fill_lifts subset subset allLive diags valid good (List.mem_of_find?_eq_some point) passes
          (by simpa only [tick,advance,h,Option.elim_some] using ha)
  exact lift _ g (fun _ h => h) empty

theorem stalled_condition {q : Edges × WitnessSparse.Graph} (stalled : pick q = none) {r : ChoiceRow} (used : r ∈ q.2.1) :
    2 < (WitnessSparse.neighbors (q.2,r)).length ∧
      (3 < r.length ∨ Triangle (q.1,slots r,WitnessSparse.neighbors (q.2,r))) := by
  have denied := List.find?_eq_none.mp stalled r used
  let ns := WitnessSparse.neighbors (q.2,r)
  have small : ¬ ns.length ≤ 2 := by
    intro h
    apply denied
    change (if ns.length ≤ 2 then true else if r.length ≤ 3 then !obstruction (q.1,slots r,ns) else false) = true
    rw [ite_eq_left h]
  refine ⟨Nat.lt_of_not_ge small,?_⟩
  by_cases width : r.length ≤ 3
  · apply Or.inr
    apply (obstruction_exact _).mp
    cases h : obstruction (q.1,slots r,ns)
    · apply (denied ?_).elim
      change (if ns.length ≤ 2 then true else if r.length ≤ 3 then !obstruction (q.1,slots r,ns) else false) = true
      rw [ite_eq_right small,ite_eq_left width,h]
      rfl
    · rfl
  · exact Or.inl (Nat.lt_of_not_ge width)

private theorem marked_covers {s : Scope} {es : Edges} (original : es ⊆ WitnessPath.initial s)
    {a : ChoiceRow → Literal Nat} (mark : Marked es (WitnessSparse.graph (s,es)) a) : Covered s.1 s.2 := by
  let g := WitnessSparse.graph (s,es)
  have inGraph {r : ChoiceRow} (hr : r ∈ s.2) : WitnessSparse.liveRow (es,r) ∈ g.1 :=
    List.mem_dedup.mpr (List.mem_map_of_mem hr)
  have fromGraph {r : ChoiceRow} (hr : r ∈ g.1) : a r ∈ s.2.flatten := by
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
    exact List.mem_flatten.mpr ⟨old,ho,(WitnessSparse.liveRow_exact.mp (mark.1 _ hr).1).1⟩
  have allows {p q : Literal Nat} (used : (p,q) ∈ es) : Support.allowedPair s.1 p q = true :=
    (WitnessPairLearning.edges_exact.mp (original used)).2.2.2.2.1
  refine ⟨g.1.map a,?_,(Witness.clique_exact _).mpr ?_,?_⟩
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact fromGraph hr
  · intro p hp q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    by_cases eq : r = t
    · subst t
      exact allows (mark.1 r hr).2
    · by_cases joined : WitnessSparse.adjacent (g.2,(r,t)) = true
      · exact allows (mark.2 r hr t ht eq joined)
      · have noConflict : WitnessSparse.conflict (s.1,(r,t)) ≠ true := by
          intro bad
          have stored : (r,t) ∈ g.2 :=
            List.mem_filter.mpr ⟨WitnessSparse.links_exact.mpr ⟨hr,ht,fun reverse => eq reverse.symm⟩,bad⟩
          exact joined (WitnessSparse.adjacent_exact.mpr (Or.inl stored))
        have all : (r.all fun p => t.all fun l => WitnessSeparator.compatibleWith ((s.1,p),l)) = true := by
          cases h : r.all (fun p => t.all fun l => WitnessSeparator.compatibleWith ((s.1,p),l))
          · exact (noConflict (by unfold WitnessSparse.conflict; rw [h]; rfl)).elim
          · rfl
        have fit := List.all_eq_true.mp (List.all_eq_true.mp all _ (mark.1 r hr).1) _ (mark.1 t ht).1
        exact (Bool.and_eq_true_iff.mp fit).1
  · intro r hr
    let live := WitnessSparse.liveRow (es,r)
    have seen := inGraph hr
    exact ⟨a live,(WitnessSparse.liveRow_exact.mp (mark.1 live seen).1).1,List.mem_map_of_mem seen⟩

theorem solve_exact {s : Scope} {b : Bool} (hit : solve s = some b) : b = true ↔ Covered s.1 s.2 := by
  let p : WitnessPath.State := (s.2,WitnessPath.initial s)
  let es := WitnessPath.close p
  unfold solve finish at hit
  split at hit
  · rename_i bad
    cases hit
    exact ⟨Bool.noConfusion,fun yes => (WitnessPath.killed_refutes bad yes).elim⟩
  · rename_i live
    split at hit
    · rename_i empty
      cases hit
      have noRows : (sweep (es,WitnessSparse.graph (s,es))).1 = [] := List.isEmpty_iff.mp empty
      have good := WitnessSparse.close_regular (q := p) (WitnessSparse.initial_regular s)
      have sat := WitnessPath.close_supported p
      have defs : ∀ r ∈ (WitnessSparse.graph (s,es)).1,∀ x ∈ r,(x,x) ∈ es := by
        intro r hr x hx
        obtain ⟨old,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
        exact (WitnessSparse.liveRow_exact.mp hx).2
      obtain ⟨a,mark⟩ := sweep_lifts (es := es) (g := WitnessSparse.graph (s,es))
        (fun _ hr => WitnessSparse.live_nonempty live hr) defs (WitnessSparse.live_support good sat) good noRows
      have inside : es ⊆ WitnessPath.initial s := (WitnessPath.close_sublist p).subset
      exact ⟨fun _ => marked_covers (s := s) inside mark,fun _ => rfl⟩
    · cases hit

def direct (s : Scope) : Option Bool :=
  WitnessSeparator.meetAnswers ((WitnessSplit.components s).map fun g => solve (s.1,g))

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else direct (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessSparse.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

theorem direct_exact {s : Scope} {b : Bool} (hit : direct s = some b) :
    b = true ↔ ∀ g ∈ WitnessSplit.components s,Covered s.1 g := by
  unfold direct at hit
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    intro each
    obtain ⟨g,hg,bad⟩ := List.mem_map.mp (WitnessSeparator.meet_false hit)
    exact Bool.noConfusion ((solve_exact bad).mpr (each g hg))
  · exact ⟨fun _ g hg => (solve_exact
      (WitnessSeparator.meet_true hit _ (List.mem_map_of_mem hg))).mp rfl,fun _ => rfl⟩

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  classical
  unfold attempt at hit
  split at hit
  · rename_i no
    cases hit
    exact ⟨Bool.noConfusion,fun yes => ((WitnessSeparator.board_flag f).mp no)
      ((WitnessSplit.decomposition_exact f).mp yes).1 |>.elim⟩
  · rename_i live
    have sat : (Cones.board f).Satisfiable :=
      not_not.mp (fun no => live ((WitnessSeparator.board_flag f).mpr no))
    exact (direct_exact hit).trans ⟨fun each => (WitnessSplit.decomposition_exact f).mpr ⟨sat,each⟩,
      fun yes => ((WitnessSplit.decomposition_exact f).mp yes).2⟩

theorem run_bank_exact {b : Bank} {r : Bool} (hit : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  cases h : attempt (WitnessSplit.prepare b.flatten) with
  | none => exact WitnessSparse.run_bank_exact (by simpa [runBank,h] using hit)
  | some v =>
    have same : v = r := by simpa [runBank,h] using hit
    exact same ▸ attempt_exact h

theorem run_exact {q : Input} {r : Bool} (hit : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,hs,found⟩ := Option.bind_eq_some_iff.mp hit
  exact (run_bank_exact found).trans (Leaves.compile_exact hs)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessTriple

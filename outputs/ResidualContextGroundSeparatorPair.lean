import ResidualContextGroundSeparatorUnitsNative
import ResidualBinaryTorsoTwoCutNative

/-! A single mixed incidence cut supports all four phases of a two-name boundary. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin PhaseJoin.Cofactor BinaryTorsoPath
open TwoTerminal (bits localRows mem_local)
open TwoTerminal.SignedIncidence.Components (atSeed discover_mem seed_hit seed_catalogued catalogue_ready)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

abbrev Query := Mixed × TwoCut.Pins
abbrev Bits := TwoCut.Bits

set_option maxHeartbeats 1400000
attribute [local irreducible] Factor.ground Factor.collect Factor.pieces Feedback.Units.solveCNF Raw.decode

def graph (q : Query) : TwoCut.Query := (Factor.incidenceGraph q.1,q.2)

def scopes (q : Query) : List Names := TwoCut.regions (graph q)

def onPort (p : TwoCut.Pins) (v : Nat) : Bool := (v == p.1) || (v == p.2)

theorem on_port (p : TwoCut.Pins) (v : Nat) : onPort p v = true ↔ v = p.1 ∨ v = p.2 := by
  simp only [onPort,Bool.or_eq_true,beq_iff_eq]

def guard (q : Query) : Mixed :=
  (q.1.1.filter fun e => e.vars.all (onPort q.2),q.1.2.filter fun r => r.all fun l => onPort q.2 l.1)

def packets (q : Query) : List Mixed := guard q :: (scopes q).map (Factor.part q.1)

def Admits (q : Query) (b : Bits) : Prop := ∃ a,
  Feedback.Units.Model q.1 a ∧ a q.2.1 = b.1 ∧ a q.2.2 = b.2

def values (p : TwoCut.Pins) (b : Bits) : Clause Nat := [(p.1,b.1),(p.2,b.2)]

def condition (p : TwoCut.Pins) (b : Bits) (s : Mixed) : Mixed := ContextGround.rewrite s (values p b)

theorem condition_exact (q : Query) (b : Bits) : Satisfiable (condition q.2 b q.1) ↔ Admits q b := by
  apply exists_congr
  intro a
  exact (ContextGround.rewrite_exact q.1 (values q.2 b) a).trans (by
    simp only [Feedback.Units.Model,values,List.forall_mem_cons]
    constructor
    · rintro ⟨board,ordinary,left,right,_⟩
      exact ⟨⟨board,ordinary⟩,left,right⟩
    · rintro ⟨⟨board,ordinary⟩,left,right⟩
      exact ⟨board,ordinary,left,right,fun _ h => (List.not_mem_nil h).elim⟩)

private theorem affine_on_guard {q : Query} {e : AffineEquation Nat} :
    e ∈ (guard q).1 ↔ e ∈ q.1.1 ∧ ∀ v ∈ e.vars,v = q.2.1 ∨ v = q.2.2 := by
  simp only [guard,List.mem_filter,List.all_eq_true,on_port]

private theorem row_on_guard {q : Query} {r : Clause Nat} :
    r ∈ (guard q).2 ↔ r ∈ q.1.2 ∧ ∀ l ∈ r,l.1 = q.2.1 ∨ l.1 = q.2.2 := by
  simp only [guard,List.mem_filter,List.all_eq_true,on_port]

private theorem affine_in_graph {q : Query} {e : AffineEquation Nat} (used : e ∈ q.1.1) :
    incidenceRow e ∈ (graph q).1 := List.mem_append_left _ (List.mem_map_of_mem used)

private theorem row_in_graph {q : Query} {r : Clause Nat} (used : r ∈ q.1.2) :
    r ∈ (graph q).1 := List.mem_append_right _ used

private theorem covered {q : Query} {r : Clause Nat} {l : Lit} (used : r ∈ (graph q).1)
    (inside : l ∈ r) (off : l.1 ≠ q.2.1 ∧ l.1 ≠ q.2.2) : ∃ s ∈ scopes q,l.1 ∈ s := by
  let g := graph q
  have active : l.1 ∈ Blocks.active (TwoCut.hidden g) :=
    Blocks.mem_active.mpr ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,inside⟩),
      (TwoCut.hidden_exact g l.1).mpr ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,inside⟩),off⟩⟩
  exact ⟨atSeed (TwoCut.hidden g) l.1,discover_mem.mpr (seed_catalogued active),seed_hit active⟩

private theorem region_off {q : Query} {s : Names} (used : s ∈ scopes q) {v : Nat} (inside : v ∈ s) :
    v ≠ q.2.1 ∧ v ≠ q.2.2 :=
  ((TwoCut.hidden_exact (graph q) v).mp (Blocks.mem_active.mp (Blocks.block_scope
    (discover_mem.mp used) inside)).2).2

private theorem regions_agree {q : Query} {r s : Names} {v : Nat}
    (hr : r ∈ scopes q) (hs : s ∈ scopes q) (vr : v ∈ r) (vs : v ∈ s) : r = s :=
  Blocks.overlap_equal (catalogue_ready (TwoCut.hidden (graph q))) (discover_mem.mp hr) (discover_mem.mp hs) vr vs

private theorem affine_local {q : Query} {s : Names} {e : AffineEquation Nat}
    (h : e ∈ (Factor.part q.1 s).1) : incidenceRow e ∈ localRows (graph q).1 s := by
  obtain ⟨prior,seen⟩ := List.mem_filter.mp h
  obtain ⟨v,hv,atScope⟩ := List.any_eq_true.mp seen
  exact mem_local.mpr ⟨affine_in_graph prior,(v,true),List.mem_map_of_mem hv,List.contains_iff_mem.mp atScope⟩

private theorem affine_owner {q : Query} {e : AffineEquation Nat} (used : e ∈ q.1.1)
    {v : Nat} (seen : v ∈ e.vars) (off : v ≠ q.2.1 ∧ v ≠ q.2.2) : ∃ s ∈ scopes q,e ∈ (Factor.part q.1 s).1 := by
  obtain ⟨s,hs,there⟩ := covered (affine_in_graph used)
    (List.mem_map_of_mem (f := fun w => (w,true)) seen) off
  exact ⟨s,hs,List.mem_filter.mpr ⟨used,List.any_eq_true.mpr ⟨v,seen,List.contains_iff_mem.mpr there⟩⟩⟩

private theorem restrict_model {q : Query} {p : Mixed} (used : p ∈ packets q)
    {a : Nat → Bool} (model : Feedback.Units.Model q.1 a) : Feedback.Units.Model p a := by
  have valid := (CNF.eval_eq_true_iff ..).mp model.2
  rcases List.mem_cons.mp used with rfl | rest
  · exact ⟨fun e h => model.1 e (affine_on_guard.mp h).1,
      (CNF.eval_eq_true_iff ..).mpr (fun r h => valid r (row_on_guard.mp h).1)⟩
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp rest
    exact ⟨fun e h => model.1 e (List.mem_filter.mp h).1,
      (CNF.eval_eq_true_iff ..).mpr (fun r h => valid r (mem_local.mp h).1)⟩

theorem packets_exact (q : Query) (b : Bits) : Admits q b ↔ ∀ p ∈ packets q,Satisfiable (condition q.2 b p) := by
  constructor
  · rintro ⟨a,model,left,right⟩ p used
    exact (condition_exact (p,q.2) b).mpr ⟨a,restrict_model used model,left,right⟩
  · intro each
    classical
    obtain ⟨g,gModel,gLeft,gRight⟩ := (condition_exact (guard q,q.2) b).mp (each _ List.mem_cons_self)
    have localSat (s : Names) (hs : s ∈ scopes q) : Admits (Factor.part q.1 s,q.2) b :=
      (condition_exact (Factor.part q.1 s,q.2) b).mp
        (each _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hs)))
    let localModel (s : Names) (hs : s ∈ scopes q) := (localSat s hs).choose
    let located (v : Nat) := ∃ s ∈ scopes q,v ∈ s
    let joined (v : Nat) := if h : located v then localModel h.choose h.choose_spec.1 v else g v
    have exterior {v : Nat} (atPort : v = q.2.1 ∨ v = q.2.2) : joined v = g v := by
      have unseen : ¬ located v := fun ⟨s,hs,hv⟩ => atPort.elim (region_off hs hv).1 (region_off hs hv).2
      exact dite_eq_right unseen
    have left := (exterior (.inl rfl)).trans gLeft
    have right := (exterior (.inr rfl)).trans gRight
    have agrees (s : Names) (hs : s ∈ scopes q) (v : Nat) (where_ : v ∈ s ∨ v = q.2.1 ∨ v = q.2.2) :
        joined v = localModel s hs v := by
      rcases where_ with interior | rfl | rfl
      · have inside : located v := ⟨s,hs,interior⟩
        have same := regions_agree inside.choose_spec.1 hs inside.choose_spec.2 interior
        unfold joined
        rw [dite_eq_left inside]
        simp only [same]
      · exact left.trans (localSat s hs).choose_spec.2.1.symm
      · exact right.trans (localSat s hs).choose_spec.2.2.symm
    refine ⟨joined,⟨?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩,left,right⟩
    · intro e he
      by_cases all : ∀ v ∈ e.vars,v = q.2.1 ∨ v = q.2.2
      · have same : e.vars.map joined = e.vars.map g := List.map_congr_left (fun v hv => exterior (all v hv))
        simpa only [AffineEquation.Holds,same] using gModel.1 e (affine_on_guard.mpr ⟨he,all⟩)
      · push Not at all
        obtain ⟨v,hv,off⟩ := all
        obtain ⟨s,hs,owns⟩ := affine_owner he hv off
        have same : e.vars.map joined = e.vars.map (localModel s hs) := by
          apply List.map_congr_left
          intro x hx
          by_cases port : x = q.2.1 ∨ x = q.2.2
          · exact agrees s hs x (.inr port)
          · push Not at port
            exact agrees s hs x (.inl (TwoCut.region_closed hs (affine_local owns)
              (List.mem_map_of_mem (f := fun w => (w,true)) hx) port))
        simpa only [AffineEquation.Holds,same] using (localSat s hs).choose_spec.1.1 e owns
    · intro r hr
      by_cases all : ∀ l ∈ r,l.1 = q.2.1 ∨ l.1 = q.2.2
      · have found := (CNF.eval_eq_true_iff ..).mp gModel.2 r (row_on_guard.mpr ⟨hr,all⟩)
        obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp found
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(exterior (all l hl)).trans good⟩
      · push Not at all
        obtain ⟨l,hl,off⟩ := all
        obtain ⟨s,hs,there⟩ := covered (row_in_graph hr) hl off
        have owns : r ∈ (Factor.part q.1 s).2 := mem_local.mpr ⟨hr,l,hl,there⟩
        have localGraph : r ∈ localRows (graph q).1 s := mem_local.mpr ⟨row_in_graph hr,l,hl,there⟩
        have found := (CNF.eval_eq_true_iff ..).mp (localSat s hs).choose_spec.1.2 r owns
        obtain ⟨w,hw,good⟩ := (Clause.eval_eq_true_iff ..).mp found
        have same : joined w.1 = localModel s hs w.1 := by
          by_cases port : w.1 = q.2.1 ∨ w.1 = q.2.2
          · exact agrees s hs w.1 (.inr port)
          · push Not at port
            exact agrees s hs w.1 (.inl (TwoCut.region_closed hs localGraph hw port))
        exact (Clause.eval_eq_true_iff ..).mpr ⟨w,hw,same.trans good⟩

def pieces (p : TwoCut.Pins) (ps : List Mixed) (b : Bits) : List Mixed :=
  ps.flatMap fun x => Factor.pieces (Factor.ground (condition p b x))

theorem pieces_exact (q : Query) (b : Bits) :
    Admits q b ↔ ∀ p ∈ pieces q.2 (packets q) b,Satisfiable p := by
  rw [packets_exact]
  have grounded (p : Mixed) : Satisfiable (Factor.ground (condition q.2 b p)) ↔ Satisfiable (condition q.2 b p) :=
    exists_congr (Factor.ground_exact _)
  simp only [pieces,List.forall_mem_flatMap,←Factor.pieces_sat,grounded]

def side (rank cap held width : Nat) (p : TwoCut.Pins) (ps : List Mixed) (b : Bits) : Option Bool :=
  Factor.collect rank cap held width (pieces p ps b)

theorem side_exact {rank cap held width : Nat} {q : Query} {b : Bits} {answer : Bool}
    (hit : side rank cap held width q.2 (packets q) b = some answer) : answer = true ↔ Admits q b := by
  rw [pieces_exact]
  rw [side] at hit
  cases answer
  · obtain ⟨p,hp,rejected⟩ := (Factor.collect_false ..).mp hit
    exact iff_of_false (by decide) fun each => Bool.false_ne_true ((Factor.ask_exact rejected).mpr (each p hp))
  · exact iff_of_true rfl fun p hp => (Factor.ask_exact ((Factor.collect_true ..).mp hit p hp)).mp rfl

theorem side_decides_of_narrow {rank cap held width : Nat} {q : Query} {b : Bits}
    (fit : ∀ p ∈ packets q, AffineWidthTwo.Narrow (condition q.2 b p).1 ∧
      ProjectedPins.Binary (condition q.2 b p).2) :
    ∃ answer, side rank cap held width q.2 (packets q) b = some answer := by
  have ready : ∀ t ∈ pieces q.2 (packets q) b, ∃ answer, Factor.ask rank cap held width t = some answer := by
    intro t used
    obtain ⟨parent,fromPackets,below⟩ := List.mem_flatMap.mp used
    let x := condition q.2 b parent
    let p := Factor.ground x
    have localFit := fit parent fromPackets
    have narrow : AffineWidthTwo.Narrow p.1 := by
      change AffineWidthTwo.Narrow (Factor.ground x).1
      rw [Factor.ground]
      exact Split.rewrite_narrow_of_named fun e he => .inl (localFit.1 e he)
    have binary : ProjectedPins.Binary p.2 := by
      change ProjectedPins.Binary (Factor.ground x).2
      rw [Factor.ground]
      exact ContextGround.rewrite_binary localFit.2 _
    have inPieces : t ∈ Factor.pieces p := below
    rw [Factor.pieces] at inPieces
    have fromPieces : t.1 ⊆ p.1 ∧ t.2 ⊆ p.2 := by
      rcases List.mem_cons.mp inPieces with rfl | other
      · exact ⟨fun _ h => (List.mem_filter.mp h).1,fun _ h => (List.mem_filter.mp h).1⟩
      · obtain ⟨s,_,rfl⟩ := List.mem_map.mp other
        exact ⟨fun _ h => (List.mem_filter.mp h).1,fun _ h => (mem_local.mp h).1⟩
    obtain ⟨ans,hit⟩ := Option.isSome_iff_exists.mp ((Split.narrow_recognizes t).mpr
      ⟨fun e he => narrow e (fromPieces.1 he),fun r hr => binary r (fromPieces.2 hr)⟩)
    exact ⟨ans,by rw [Factor.ask,hit,Option.orElse_some]⟩
  rw [side]
  by_cases bad : ∃ p ∈ pieces q.2 (packets q) b,Factor.ask rank cap held width p = some false
  · exact ⟨false,(Factor.collect_false ..).mpr bad⟩
  · refine ⟨true,(Factor.collect_true ..).mpr fun p hp => ?_⟩
    obtain ⟨ans,h⟩ := ready p hp
    cases ans
    · exact (bad ⟨p,hp,h⟩).elim
    · exact h

def profile (rank cap held width : Nat) (q : Query) : TwoCut.Profile :=
  let ps := packets q
  TwoCut.tabulate (side rank cap held width q.2 ps)

theorem profile_exact {rank cap held width : Nat} {q : Query} {b : Bits} {answer : Bool}
    (hit : TwoCut.valueAt b (profile rank cap held width q) = some answer) : answer = true ↔ Admits q b := by
  rw [profile,TwoCut.value_tabulate] at hit
  exact side_exact hit

def deny (p : TwoCut.Pins) (b : Bits) : Clause Nat := [(p.1,!b.1),(p.2,!b.2)]

theorem deny_exact (p : TwoCut.Pins) (b : Bits) (a : Nat → Bool) :
    (deny p b).eval a = true ↔ ¬ (a p.1 = b.1 ∧ a p.2 = b.2) := by
  rcases b with ⟨low,high⟩
  cases low <;> cases high <;> cases h : a p.1 <;> cases k : a p.2 <;>
    simp [deny,Clause.eval_cons,Clause.eval_nil,Literal.eval,h,k]

def emit (p : TwoCut.Pins) (r : TwoCut.Profile) : CNF Nat :=
  (bits.filter fun b => TwoCut.valueAt b r == some false).map (deny p)

def observe (rank cap held width : Nat) (q : Query) : CNF Nat :=
  emit q.2 (profile rank cap held width q)

theorem observe_sound {rank cap held width : Nat} {q : Query} {r : Clause Nat} {a : Nat → Bool}
    (used : r ∈ observe rank cap held width q) (model : Feedback.Units.Model q.1 a) : r.eval a = true := by
  obtain ⟨b,good,rfl⟩ := List.mem_map.mp used
  have denied : TwoCut.valueAt b (profile rank cap held width q) = some false :=
    beq_iff_eq.mp (List.mem_filter.mp good).2
  exact (deny_exact ..).mpr fun ⟨left,right⟩ => Bool.false_ne_true ((profile_exact denied).mpr ⟨a,model,left,right⟩)

def orderedPairs (names : List Nat) : List TwoCut.Pins :=
  names.flatMap fun v => (names.filter fun w => Decidable.decide (v < w)).map (v,·)

theorem ordered_mem {names : List Nat} {p : TwoCut.Pins} : p ∈ orderedPairs names ↔
    p.1 ∈ names ∧ p.2 ∈ names ∧ p.1 < p.2 := by
  rcases p with ⟨v,w⟩
  constructor
  · intro used
    obtain ⟨x,hx,inner⟩ := List.mem_flatMap.mp used
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp inner
    cases eq
    exact ⟨hx,(List.mem_filter.mp hy).1,of_decide_eq_true (List.mem_filter.mp hy).2⟩
  · rintro ⟨hv,hw,less⟩
    exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,decide_eq_true less⟩,rfl⟩⟩

theorem ordered_size (names : List Nat) : (orderedPairs names).length ≤ names.length * names.length := by
  have bound (xs : List Nat) :
      (xs.flatMap fun v => (names.filter fun w => Decidable.decide (v < w)).map (v,·)).length ≤
        xs.length * names.length := by
    induction xs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add (List.length_filter_le ..) ih |>.trans_eq (Nat.add_comm ..)
  exact bound names

def learn (rank cap held width : Nat) (s : Mixed) : CNF Nat :=
  (orderedPairs (Split.candidates s)).flatMap fun p => observe rank cap held width (s,p)

theorem learn_exact (rank cap held width : Nat) (s : Mixed) (a : Nat → Bool) (model : Feedback.Units.Model s a) :
    (learn rank cap held width s).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨p,_,has⟩ := List.mem_flatMap.mp hr
  exact observe_sound (q := (s,p)) has model

theorem learned_binary (rank cap held width : Nat) (s : Mixed) (r : Clause Nat)
    (used : r ∈ learn rank cap held width s) : r.length = 2 := by
  obtain ⟨p,_,offered⟩ := List.mem_flatMap.mp used
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp offered
  rfl

theorem learned_count (rank cap held width : Nat) (s : Mixed) :
    (learn rank cap held width s).length ≤ (Split.candidates s).length * (Split.candidates s).length * 4 := by
  have bound (ps : List TwoCut.Pins) : (ps.flatMap fun p => observe rank cap held width (s,p)).length ≤
      ps.length * 4 := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have localBound : (observe rank cap held width (s,p)).length ≤ 4 := by
        rw [observe,emit,List.length_map]
        exact (List.length_filter_le ..).trans (by decide)
      exact (Nat.add_le_add localBound ih).trans_eq (Nat.add_comm ..)
  exact (bound (orderedPairs (Split.candidates s))).trans (Nat.mul_le_mul_right 4 (ordered_size _))

theorem learn_empty_of_four_sided (rank cap held width : Nat) (s : Mixed)
    (feasible : ∀ p ∈ orderedPairs (Split.candidates s),∀ b,Admits (s,p) b) : learn rank cap held width s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨p,hp,offer⟩ := List.mem_flatMap.mp used
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp offer
  obtain ⟨a,model,left,right⟩ := feasible p hp b
  exact (deny_exact p b a).mp (observe_sound (q := (s,p)) offer model) ⟨left,right⟩

def enrich (rank cap held width : Nat) (s : Mixed) : Mixed := (s.1,s.2 ++ learn rank cap held width s)

theorem enrich_exact (rank cap held width : Nat) (s : Mixed) (a : Nat → Bool) :
    Feedback.Units.Model (enrich rank cap held width s) a ↔ Feedback.Units.Model s a := by
  change s.1.Holds a ∧ (s.2 ++ learn rank cap held width s).eval a = true ↔ _
  rw [CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,learn_exact rank cap held width s a h⟩⟩

def attempt (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  Feedback.Units.attempt rank cap held width (enrich rank cap held width s)

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (Feedback.Units.solveCNF rank cap held width f).orElse fun _ => attempt rank cap held width (Raw.decode f)

theorem attempt_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (h : attempt rank cap held width s = some b) : b = true ↔ Satisfiable s :=
  (Feedback.Units.attempt_exact h).trans (exists_congr (enrich_exact rank cap held width s))

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at h
  cases old : Feedback.Units.solveCNF rank cap held width f with
  | none =>
    rw [old,Option.orElse_none] at h
    exact (attempt_exact h).trans (Raw.decode_sat f)
  | some a =>
    rw [old,Option.orElse_some,Option.some.injEq] at h
    subst a
    exact Feedback.Units.solve_cnf_exact old

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : Feedback.Units.solveCNF rank cap held width f = some b) : solveCNF rank cap held width f = some b := by
  rw [solveCNF,h,Option.orElse_some]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair

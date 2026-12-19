import ResidualColourPaletteBoundaryGateWitnessBinaryNative
import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverPairNative
import ResidualWideRelativeComponents

/-! A directed row link is useful when each source literal has at most one
compatible target literal. A single reachable root then activates a component
through a shared binary implication formula, even with other constraints. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open GuardImplicationTable (Oracle build precedes)
open Support (Table Scope Setup)
open WitnessSplit (Covered)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 2400000

abbrev Row := Clause Nat × Nat
abbrev Arc := Row × Row
abbrev Seed := Table × List Row

def support (q : (Table × Lit) × Clause Nat) : Clause Nat :=
  (q.2.filter (Support.allowedPair q.1.1 q.1.2)).dedup

def functional (q : (Table × Row) × Row) : Bool :=
  (q.1.2.2 != q.2.2) && q.1.2.1.all fun p => decide ((support ((q.1.1,p),q.2.1)).length ≤ 1)

def arcs (s : Seed) : List Arc :=
  s.2.flatMap fun u => (s.2.filter fun v => functional ((s.1,u),v)).map (u,·)

def topology (es : List Arc) : CNF Nat :=
  es.map fun e => [(e.1.2,false),(e.2.2,true)]

def force (q : (Table × Clause Nat) × Lit) : Clause Nat :=
  (WitnessBinary.name q.2,false) :: ((support ((q.1.1,q.2),q.1.2)).take 1).map WitnessBinary.offer

def links (q : Table × Arc) : CNF Nat := q.2.1.1.map fun p => force ((q.1,q.2.2.1),p)

def letters (s : Seed) : Clause Nat := WitnessBinary.alphabet (s.2.map Prod.fst)

def compiled (q : Seed × List Arc) : CNF Nat :=
  WitnessBinary.constraints (q.1.1,letters q.1) ++ q.2.flatMap fun e => links (q.1.1,e)

def root (q : List Row × Oracle) : Option Row :=
  q.1.find? fun u => q.1.all fun v => precedes q.2 (u.2,true) (v.2,true)

def possible (q : Oracle × Clause Nat) : Bool :=
  q.2.any fun p => !precedes q.1 (WitnessBinary.offer p) (WitnessBinary.name p,false)

def decideWith (q : Seed × List Arc) : Option Bool :=
  if q.1.2.isEmpty then some true else
  (root (q.1.2,build (topology q.2))).map fun u => possible (build (compiled q),u.1)

def decide (s : Scope) : Option Bool :=
  let indexed : Seed := (s.1,s.2.zipIdx)
  decideWith (indexed,arcs indexed)

theorem support_exact {q : (Table × Lit) × Clause Nat} {p : Lit} :
    p ∈ support q ↔ p ∈ q.2 ∧ Support.allowedPair q.1.1 q.1.2 p = true := by
  simp only [support,List.mem_dedup,List.mem_filter]

theorem arc_exact {s : Seed} {e : Arc} :
    e ∈ arcs s ↔ e.1 ∈ s.2 ∧ e.2 ∈ s.2 ∧ functional ((s.1,e.1),e.2) = true := by
  constructor
  · intro h
    obtain ⟨u,hu,part⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp part
    exact ⟨hu,(List.mem_filter.mp hv).1,(List.mem_filter.mp hv).2⟩
  · rintro ⟨hu,hv,h⟩
    exact List.mem_flatMap.mpr ⟨e.1,hu,List.mem_map.mpr ⟨e.2,List.mem_filter.mpr ⟨hv,h⟩,rfl⟩⟩

theorem topology_binary (es : List Arc) : Binary (topology es) := by
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  exact le_rfl

theorem compiled_binary (q : Seed × List Arc) : Binary (compiled q) := by
  intro r hr
  rcases List.mem_append.mp hr with collision | arrow
  · obtain ⟨p,_,listed⟩ := List.mem_flatMap.mp collision
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp listed
    exact le_rfl
  · obtain ⟨e,_,listed⟩ := List.mem_flatMap.mp arrow
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp listed
    simp [force,List.length_take]
    
private def flag (a : Nat → Bool) (r : Clause Nat) : Prop := ∃ l ∈ r,a (WitnessBinary.name l) = true

private theorem flag_exact (a : Nat → Bool) (r : Clause Nat) :
    Clause.eval a (r.map WitnessBinary.offer) = true ↔ flag a r := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨q,hq,on⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    exact ⟨l,hl,on⟩
  · rintro ⟨l,hl,on⟩
    exact ⟨WitnessBinary.offer l,List.mem_map_of_mem hl,on⟩

private theorem no_collision {t : Table} {ls : Clause Nat} {a : Nat → Bool}
    (model : (WitnessBinary.constraints (t,ls)).eval a = true)
    {p q : Lit} (hp : p ∈ ls) (hq : q ∈ ls)
    (onP : a (WitnessBinary.name p) = true) (onQ : a (WitnessBinary.name q) = true) :
    Support.allowedPair t p q = true := by
  by_contra bad
  have denied : WitnessBinary.forbid (p,q) ∈ WitnessBinary.constraints (t,ls) :=
    List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem (List.mem_filter.mpr ⟨hq,by simp [Bool.eq_false_iff.mpr bad]⟩)⟩
  have test := (CNF.eval_eq_true_iff ..).mp model _ denied
  simp [WitnessBinary.forbid,Clause.eval_cons,Clause.eval_nil,Literal.eval,onP,onQ] at test

private theorem in_letters {s : Seed} {u : Row} {l : Lit} (hu : u ∈ s.2) (hl : l ∈ u.1) : l ∈ letters s :=
  WitnessBinary.alphabet_mem.mpr (List.mem_flatten.mpr ⟨u.1,List.mem_map_of_mem hu,hl⟩)

private theorem force_on {q : (Table × Clause Nat) × Lit} {a : Nat → Bool}
    (on : a (WitnessBinary.name q.2) = true) (valid : (force q).eval a = true) :
    flag a q.1.2 := by
  obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp valid
  rcases List.mem_cons.mp hl with head | tail
  · subst l
    simp [on] at hit
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
    have used := (support_exact.mp (List.mem_of_mem_take hv)).1
    exact ⟨v,used,hit⟩

private theorem force_of_model {s : Seed} {e : Arc} (edge : e ∈ arcs s) {p : Lit} (pIn : p ∈ e.1.1)
    {a : Nat → Bool} (valid : (WitnessBinary.constraints (s.1,letters s)).eval a = true) (act : flag a e.2.1) :
    (force ((s.1,e.2.1),p)).eval a = true := by
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases on : a (WitnessBinary.name p) = true
  · obtain ⟨q,hq,value⟩ := act
    obtain ⟨src,dst,single⟩ := arc_exact.mp edge
    have pair := no_collision valid (in_letters src pIn) (in_letters dst hq) on value
    have found : q ∈ support ((s.1,p),e.2.1) := support_exact.mpr ⟨hq,pair⟩
    have one : (support ((s.1,p),e.2.1)).length ≤ 1 :=
      of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp single).2 p pIn)
    have kept : q ∈ (support ((s.1,p),e.2.1)).take 1 := by
      rw [List.take_of_length_le one]
      exact found
    exact ⟨WitnessBinary.offer q,List.mem_cons_of_mem _ (List.mem_map_of_mem kept),value⟩
  · exact ⟨(WitnessBinary.name p,false),List.mem_cons_self,Bool.eq_false_iff.mpr on⟩

private def activity (rs : List Row) (a : Nat → Bool) (i : Nat) : Bool :=
  rs.any fun u => (u.2 == i) && u.1.any (fun l => a (WitnessBinary.name l))

private theorem index_unique {rs : CNF Nat} {u v : Row} (hu : u ∈ rs.zipIdx) (hv : v ∈ rs.zipIdx)
    (same : u.2 = v.2) : u = v := by
  have h := List.mem_zipIdx_iff_getElem?.mp hu
  have k := List.mem_zipIdx_iff_getElem?.mp hv
  rw [same] at h
  exact Prod.ext (Option.some.inj (h.symm.trans k)) same

private theorem activity_exact {rs : CNF Nat} {u : Row} (used : u ∈ rs.zipIdx) (a : Nat → Bool) :
    activity rs.zipIdx a u.2 = true ↔ flag a u.1 := by
  constructor
  · intro live
    obtain ⟨v,hv,yes⟩ := List.any_eq_true.mp live
    obtain rfl := index_unique hv used (beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).1)
    exact List.any_eq_true.mp (Bool.and_eq_true_iff.mp yes).2
  · intro yes
    exact List.any_eq_true.mpr ⟨u,used,Bool.and_eq_true_iff.mpr ⟨by simp,List.any_eq_true.mpr yes⟩⟩

private theorem row_map (rs : CNF Nat) : rs.zipIdx.map Prod.fst = rs := by
  simp

private theorem activity_model {s : Scope} {a : Nat → Bool}
    (valid : (compiled ((s.1,s.2.zipIdx),arcs (s.1,s.2.zipIdx))).eval a = true) :
    (topology (arcs (s.1,s.2.zipIdx))).eval (activity s.2.zipIdx a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨left,right,_⟩ := arc_exact.mp he
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases on : activity s.2.zipIdx a e.1.2 = true
  · obtain ⟨p,hp,chosen⟩ := (activity_exact left a).mp on
    have forcedRow : force ((s.1,e.2.1),p) ∈ compiled ((s.1,s.2.zipIdx),arcs (s.1,s.2.zipIdx)) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,List.mem_map_of_mem hp⟩)
    have hit := force_on chosen ((CNF.eval_eq_true_iff ..).mp valid _ forcedRow)
    exact ⟨(e.2.2,true),by simp,(activity_exact right a).mpr hit⟩
  · exact ⟨(e.1.2,false),List.mem_cons_self,Bool.eq_false_iff.mpr on⟩

theorem root_exact {s : Scope} {u : Row}
    (found : root (s.2.zipIdx,build (topology (arcs (s.1,s.2.zipIdx)))) = some u) :
    u ∈ s.2.zipIdx ∧ ∀ v ∈ s.2.zipIdx,
      precedes (build (topology (arcs (s.1,s.2.zipIdx)))) (u.2,true) (v.2,true) = true := by
  let test (r : Row) := s.2.zipIdx.all fun v => precedes (build (topology (arcs (s.1,s.2.zipIdx)))) (r.2,true) (v.2,true)
  have search : s.2.zipIdx.find? test = some u := found
  have hit : test u = true := List.find?_some search
  exact ⟨List.mem_of_find?_eq_some search,List.all_eq_true.mp hit⟩

private theorem compiled_flags_exact (s : Scope) :
    (∃ a, (compiled ((s.1,s.2.zipIdx),arcs (s.1,s.2.zipIdx))).eval a = true ∧
      ∀ v ∈ s.2.zipIdx, flag a v.1) ↔ Covered s.1 s.2 := by
  let data : Seed := (s.1,s.2.zipIdx)
  let formula := compiled (data,arcs data)
  have aligned : letters data = WitnessBinary.alphabet s.2 := by simp [letters,data]
  constructor
  · rintro ⟨a,valid,all⟩
    apply (WitnessBinary.formula_exact s).mp
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with offers | collisions
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp offers
      obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp hd
      exact (flag_exact ..).mpr (all (d,i) (List.mem_zipIdx_iff_getElem?.mpr index))
    · have part : r ∈ formula := List.mem_append_left _ (by simpa only [aligned] using collisions)
      exact (CNF.eval_eq_true_iff ..).mp valid _ part
  · intro covered
    obtain ⟨a,model⟩ := (WitnessBinary.formula_exact s).mpr covered
    have collisions : (WitnessBinary.constraints (s.1,letters data)).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_right _ (by simpa [aligned] using hr))
    have selected (v : Row) (hv : v ∈ data.2) : flag a v.1 := by
      have inRows := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hv)
      exact (flag_exact ..).mp ((CNF.eval_eq_true_iff ..).mp model _
        (List.mem_append_left _ (List.mem_map_of_mem (f := List.map WitnessBinary.offer) inRows)))
    have valid : formula.eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      rcases List.mem_append.mp hr with binary | extra
      · exact (CNF.eval_eq_true_iff ..).mp collisions _ binary
      · obtain ⟨e,he,part⟩ := List.mem_flatMap.mp extra
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp part
        exact force_of_model he hp collisions (selected _ (arc_exact.mp he).2.1)
    exact ⟨a,valid,selected⟩

theorem compiled_implication_of_topology {s : Scope} {u v : Row}
    (hu : u ∈ s.2.zipIdx) (hv : v ∈ s.2.zipIdx)
    (path : precedes (build (topology (arcs (s.1,s.2.zipIdx)))) (u.2,true) (v.2,true) = true) :
    BinarySubclause.Entails
      (compiled ((s.1,s.2.zipIdx),arcs (s.1,s.2.zipIdx)) ++ [u.1.map WitnessBinary.offer])
      (v.1.map WitnessBinary.offer) := by
  intro a model
  obtain ⟨valid,requirement⟩ : (compiled ((s.1,s.2.zipIdx),arcs (s.1,s.2.zipIdx))).eval a = true ∧
      Clause.eval a (u.1.map WitnessBinary.offer) = true := by
    simpa [CNF.eval_append,CNF.eval_cons] using model
  have on := (activity_exact hu a).mpr ((flag_exact a u.1).mp requirement)
  exact (flag_exact a v.1).mpr ((activity_exact hv a).mp
    ((BinaryClauseMinimum.table_exact (topology_binary _) _ _).mp
      path (activity s.2.zipIdx a) (activity_model valid) on))

theorem compiled_demands_exact {s : Scope} {ds : List Row} (subset : ds ⊆ s.2.zipIdx)
    (cover : ∀ v ∈ s.2.zipIdx, ∃ u ∈ ds, BinarySubclause.Entails
      (compiled ((s.1,s.2.zipIdx),arcs (s.1,s.2.zipIdx)) ++ [u.1.map WitnessBinary.offer])
      (v.1.map WitnessBinary.offer)) :
    (compiled ((s.1,s.2.zipIdx),arcs (s.1,s.2.zipIdx)) ++
      ds.map (fun u => u.1.map WitnessBinary.offer)).Satisfiable ↔ Covered s.1 s.2 := by
  rw [← compiled_flags_exact]
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨valid,requirements⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)
    refine ⟨a,valid,?_⟩
    intro v hv
    obtain ⟨u,hu,edge⟩ := cover v hv
    have active := (CNF.eval_eq_true_iff ..).mp requirements _ (List.mem_map_of_mem hu)
    exact (flag_exact a v.1).mp (edge a (by simp [CNF.eval_append,CNF.eval_cons,valid,active]))
  · rintro ⟨a,valid,all⟩
    refine ⟨a,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨valid,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro d hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    exact (flag_exact a u.1).mpr (all u (subset hu))

theorem demands_exact {s : Scope} {ds : List Row} (subset : ds ⊆ s.2.zipIdx)
    (cover : ∀ v ∈ s.2.zipIdx, ∃ u ∈ ds,
      precedes (build (topology (arcs (s.1,s.2.zipIdx)))) (u.2,true) (v.2,true) = true) :
    (compiled ((s.1,s.2.zipIdx),arcs (s.1,s.2.zipIdx)) ++
      ds.map (fun u => u.1.map WitnessBinary.offer)).Satisfiable ↔ Covered s.1 s.2 := by
  apply compiled_demands_exact subset
  intro v hv
  obtain ⟨u,hu,edge⟩ := cover v hv
  exact ⟨u,hu,compiled_implication_of_topology (subset hu) hv edge⟩

theorem root_covers {s : Scope} {u : Row}
    (found : root (s.2.zipIdx,build (topology (arcs (s.1,s.2.zipIdx)))) = some u) :
    possible (build (compiled ((s.1,s.2.zipIdx),arcs (s.1,s.2.zipIdx))),u.1) = true ↔ Covered s.1 s.2 := by
  let data : Seed := (s.1,s.2.zipIdx)
  let formula := compiled (data,arcs data)
  have info := root_exact found
  rw [← compiled_flags_exact]
  constructor
  · intro yes
    obtain ⟨l,hl,live⟩ := List.any_eq_true.mp yes
    have survives : ¬ BinaryClauseMinimum.Entails formula (WitnessBinary.offer l) (WitnessBinary.offer l).negate := by
      intro bad
      have edge := (BinaryClauseMinimum.table_exact (compiled_binary _) _ _).mpr bad
      have missing : precedes (build formula) (WitnessBinary.offer l) (WitnessBinary.offer l).negate = false := by
        change precedes (build (compiled (data,arcs data))) (WitnessBinary.offer l) (WitnessBinary.name l,false) = false
        simpa only [Bool.not_eq_true'] using live
      exact Bool.false_ne_true (missing.symm.trans edge)
    obtain ⟨a,valid,pinned⟩ := BinaryClauseMinimum.literal_live.mpr survives
    have on : activity s.2.zipIdx a u.2 = true :=
      (activity_exact info.1 a).mpr ⟨l,hl,pinned _ List.mem_cons_self⟩
    have all (v : Row) (hv : v ∈ s.2.zipIdx) : flag a v.1 :=
      (activity_exact hv a).mp ((BinaryClauseMinimum.table_exact (topology_binary _) _ _).mp
        (info.2 v hv) (activity s.2.zipIdx a) (activity_model valid) on)
    exact ⟨a,valid,all⟩
  · rintro ⟨a,valid,selected⟩
    obtain ⟨l,hl,on⟩ := selected u info.1
    apply List.any_eq_true.mpr
    refine ⟨l,hl,?_⟩
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro edge
    have no := (BinaryClauseMinimum.table_exact (compiled_binary _) _ _).mp edge a valid on
    simp [on] at no

theorem decide_exact {s : Scope} {b : Bool} (hit : decide s = some b) : b = true ↔ Covered s.1 s.2 := by
  by_cases empty : s.2 = []
  · have eq : b = true := by simpa [decide,decideWith,empty] using hit.symm
    subst b
    exact iff_of_true rfl (by rw [empty]; exact ⟨[],by simp,rfl,by simp⟩)
  · have populated : s.2.zipIdx.isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      intro no
      have rows : s.2.zipIdx = [] := List.isEmpty_iff.mp no
      exact empty (by simpa [rows] using (row_map s.2).symm)
    cases chosen : root (s.2.zipIdx,build (topology (arcs (s.1,s.2.zipIdx)))) with
    | none => simp [decide,decideWith,populated,chosen] at hit
    | some u =>
      have eq := Option.some.inj (by simpa [decide,decideWith,populated,chosen] using hit :
        some (possible (build (compiled ((s.1,s.2.zipIdx),arcs (s.1,s.2.zipIdx))),u.1)) = some b)
      rw [← eq]
      exact root_covers chosen

open CanonicalResidual.WideRelativeCompletion.Components.Answers (mergeAnswers)

def attempt (s : Bool × Setup) : Option Bool :=
  if s.1 then some false else
    let t := s.2.1.1
    mergeAnswers ((WitnessSplit.components (t,WitnessSplit.trim s.2.1)).map fun rs => decide (t,rs))

def run (f : CNF Nat) : Option Bool :=
  (attempt (WitnessSplit.prepare f)).orElse (fun _ =>
    CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair.run ([],f))

private theorem board_flag (f : CNF Nat) : (WitnessSplit.prepare f).1 = true ↔ ¬ (Cones.board f).Satisfiable :=
  GuardImplicationTable.conflict_exact (fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2)

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  classical
  rw [WitnessSplit.decomposition_exact]
  by_cases dead : (WitnessSplit.prepare f).1 = true
  · have no := (board_flag f).mp dead
    have eq : false = b := by simpa [attempt,dead] using hit
    subst b
    exact iff_of_false (by decide) (fun h => no h.1)
  · have base : (Cones.board f).Satisfiable := not_not.mp (fun no => dead ((board_flag f).mpr no))
    have setup : (WitnessSplit.prepare f).2 = Support.setup f := rfl
    let s : Scope := ((Support.setup f).1.1,WitnessSplit.trim (Support.setup f).1)
    let replies := (WitnessSplit.components s).map fun rs => decide (s.1,rs)
    have done : mergeAnswers replies = some b := by simpa [attempt,dead,setup,s,replies] using hit
    unfold mergeAnswers at done
    split at done
    · rename_i no
      obtain rfl := Option.some.inj done
      obtain ⟨rs,hr,refutes⟩ := List.mem_map.mp (List.contains_iff_mem.mp no)
      refine iff_of_false (by decide) (fun cover => ?_)
      exact Bool.false_ne_true ((decide_exact refutes).mpr (cover.2 rs hr))
    · split at done
      · rename_i yes
        obtain rfl := Option.some.inj done
        refine ⟨fun _ => ⟨base,?_⟩,fun _ => rfl⟩
        intro rs hr
        exact (decide_exact (beq_iff_eq.mp (List.all_eq_true.mp yes _ (List.mem_map_of_mem hr)))).mp rfl
      · cases done

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_sound (fun _ seen => attempt_exact seen)
    (fun _ seen => CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair.run_exact seen) hit

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach

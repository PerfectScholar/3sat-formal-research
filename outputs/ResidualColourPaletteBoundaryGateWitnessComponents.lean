import ResidualColourPaletteBoundaryGateWitness
import ResidualProbeSharedSeedPairCoverAdditiveFactors

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSplit

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open Support (Bank Table Scope Setup)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverAdditive
  (parts parts_cover parts_separated Separated)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

abbrev Indexed := List (Clause Nat × Nat)
abbrev Arc := Nat × Nat
abbrev Groups := List (List Nat)
abbrev ArcTest := (Table × Clause Nat) × Clause Nat

def viable (q : Table × Clause Nat) : Clause Nat :=
  q.2.filter fun p => Support.allowedPair q.1 p p

def trim (s : Scope) : CNF Nat := s.2.map fun c => viable (s.1,c)

def across (q : ArcTest) : Bool :=
  q.1.2.all fun p =>
    let allowed := GuardImplicationTable.read q.1.1 p
    q.2.all allowed.contains

def coupled (q : (Table × (Clause Nat × Nat)) × (Clause Nat × Nat)) : Bool :=
  !(q.1.2.2 == q.2.2) && !(across ((q.1.1,q.1.2.1),q.2.1))

def links (q : Table × Indexed) : List Arc :=
  q.2.flatMap fun u =>
    (q.2.filter fun v => coupled ((q.1,u),v)).map fun v => (u.2,v.2)

def indexGroups (q : Table × Indexed) : Groups :=
  parts (links q) (q.2.map Prod.snd)

def piece (q : Indexed × List Nat) : CNF Nat :=
  (q.1.filter fun e => q.2.contains e.2).map Prod.fst

def groupRows (q : Table × Indexed) : List (CNF Nat) :=
  (indexGroups q).map fun ns => piece (q.2,ns)

def components (s : Scope) : List (CNF Nat) := groupRows (s.1,s.2.zipIdx)

def projectTable (q : Table × Clause Nat) : Table :=
  GuardImplicationTable.recordRows q.2 fun p =>
    let allowed := GuardImplicationTable.read q.1 p
    q.2.filter allowed.contains

def localSetup (s : Scope) : Setup :=
  let letters := s.2.flatten.dedup
  ((projectTable (s.1,letters),s.2),letters)

def localYes (q : Setup × CNF Nat) : Bool :=
  Witness.anySeed (localSetup (q.1.1.1,q.2))

def prepare (f : CNF Nat) : Bool × Setup :=
  let core := GuardImplicationTable.build (Cones.board f)
  let names := GuardImplicationTable.vertices f
  (core.1,((Support.cache (core,names),Cones.wide f),names))

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else
  let rows := trim q.2.1
  if rows.contains [] then some false
  else if (components (q.2.1.1,rows)).all (fun r => localYes (q.2,r)) then some true
  else none

def runBank (b : Bank) : Option Bool :=
  (attempt (prepare b.flatten)).orElse fun _ => Witness.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

theorem across_exact (q : ArcTest) :
    across q = true ↔ ∀ p ∈ q.1.2,∀ l ∈ q.2,Support.allowedPair q.1.1 p l = true := by
  simp only [across,Support.allowedPair,List.all_eq_true]

theorem project_pair_exact (q : Table × Clause Nat) (p l : Literal Nat) :
    Support.allowedPair (projectTable q) p l = true ↔
      p ∈ q.2 ∧ l ∈ q.2 ∧ Support.allowedPair q.1 p l = true := by
  unfold projectTable Support.allowedPair
  rw [GuardImplicationTable.read_records]
  split
  · rename_i has
    simp only [List.contains_iff_mem,List.mem_filter,has,true_and]
  · rename_i no
    simp [no]

theorem trim_flatten (s : Scope) : (trim s).flatten ⊆ s.2.flatten := by
  intro p hp
  obtain ⟨r,hr,used⟩ := List.mem_flatten.mp hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  exact List.mem_flatten.mpr ⟨c,hc,(List.mem_filter.mp used).1⟩

private theorem appears {f : CNF Nat} {p : Literal Nat} (used : p ∈ (Cones.wide f).flatten) :
    p ∈ (Support.setup f).2 := by
  obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp used
  exact (GuardImplicationTable.vertices_mem ..).mpr
    (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,p.2,hl⟩)

theorem trim_eval {f : CNF Nat} {a : Nat → Bool} (base : (Cones.board f).eval a = true) :
    (trim (Support.setup f).1).eval a = (Cones.wide f).eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro pass c hc
    have got := (Clause.eval_eq_true_iff ..).mp (pass _ (List.mem_map_of_mem hc))
    obtain ⟨l,hl,on⟩ := got
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,on⟩
  · intro pass c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    obtain ⟨p,hp,yes⟩ := (Clause.eval_eq_true_iff ..).mp (pass r hr)
    have used := appears (List.mem_flatten.mpr ⟨r,hr,hp⟩)
    have flags : UnitConsequences.Feasible (Cones.board f) [p,p] := by
      refine ⟨a,base,?_⟩
      intro l hl
      have eq : l = p := by simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using hl
      exact eq.symm ▸ yes
    exact (Clause.eval_eq_true_iff ..).mpr ⟨p,List.mem_filter.mpr
      ⟨hp,(Support.allowed_pair_exact used used).mpr flags⟩,yes⟩

private theorem edge_of_conflict {q : Table × Indexed} {u v : Clause Nat × Nat}
    (hu : u ∈ q.2) (hv : v ∈ q.2) (different : u.2 ≠ v.2)
    (bad : across ((q.1,u.1),v.1) = false) : (u.2,v.2) ∈ links q := by
  have cut : coupled ((q.1,u),v) = true := by simp [coupled,bad,different]
  exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,cut⟩,rfl⟩⟩

private theorem piece_mem {q : Indexed × List Nat} {c : Clause Nat} :
    c ∈ piece q ↔ ∃ e ∈ q.1, e.2 ∈ q.2 ∧ e.1 = c := by
  simp only [piece,List.mem_map,List.mem_filter,List.contains_iff_mem]
  exact ⟨fun ⟨e,⟨used,i⟩,eq⟩ => ⟨e,used,i,eq⟩,fun ⟨e,used,i,eq⟩ => ⟨e,⟨used,i⟩,eq⟩⟩

theorem components_cover (s : Scope) (c : Clause Nat) : c ∈ (components s).flatten ↔ c ∈ s.2 := by
  constructor
  · intro hc
    obtain ⟨b,hb,seen⟩ := List.mem_flatten.mp hc
    obtain ⟨ns,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨e,he,_,rfl⟩ := piece_mem.mp seen
    exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he)
  · intro hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    let e := (s.2[i],i)
    have listed : e ∈ s.2.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [e,hi])
    have idSeen : i ∈ (s.2.zipIdx.map Prod.snd) := List.mem_map_of_mem listed
    have hc : i ∈ (indexGroups (s.1,s.2.zipIdx)).flatten := by
      rw [← List.mem_toFinset,show (indexGroups (s.1,s.2.zipIdx)).flatten.toFinset = _ from
        parts_cover ..,List.mem_toFinset]
      exact idSeen
    obtain ⟨ns,hns,inside⟩ := List.mem_flatten.mp hc
    exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hns,piece_mem.mpr ⟨e,listed,inside,rfl⟩⟩

def Separate (t : Table) (a b : CNF Nat) : Prop :=
  ∀ p ∈ a.flatten, ∀ l ∈ b.flatten,
    Support.allowedPair t p l = true ∧ Support.allowedPair t l p = true

theorem components_separate (s : Scope) : (components s).Pairwise (Separate s.1) := by
  have unique : (s.2.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have apart : (indexGroups (s.1,s.2.zipIdx)).Pairwise
      (Separated (links (s.1,s.2.zipIdx))) := parts_separated unique
  refine List.pairwise_map.mpr (apart.imp fun {a b} separate => ?_)
  intro p hp r hr
  obtain ⟨c,hc,found⟩ := List.mem_flatten.mp hp
  obtain ⟨d,hd,used⟩ := List.mem_flatten.mp hr
  obtain ⟨u,hu,uSide,rfl⟩ := piece_mem.mp hc
  obtain ⟨v,hv,vSide,rfl⟩ := piece_mem.mp hd
  have distinct : u.2 ≠ v.2 := fun eq => (Finset.disjoint_left.mp separate.apart)
    (List.mem_toFinset.mpr uSide) (List.mem_toFinset.mpr (eq.symm ▸ vSide))
  have clearA : across ((s.1,u.1),v.1) = true := by
    cases h : across ((s.1,u.1),v.1)
    · exact (separate.uncoupled _ uSide _ vSide (Or.inl (edge_of_conflict hu hv distinct h))).elim
    · rfl
  have clearB : across ((s.1,v.1),u.1) = true := by
    cases h : across ((s.1,v.1),u.1)
    · exact (separate.uncoupled _ uSide _ vSide (Or.inr (edge_of_conflict hv hu distinct.symm h))).elim
    · rfl
  exact ⟨(across_exact _).mp clearA p found r used,(across_exact _).mp clearB r used p found⟩

def Covered (t : Table) (rs : CNF Nat) : Prop :=
  ∃ ps : Clause Nat, ps ⊆ rs.flatten ∧ Witness.clique (t,ps) = true ∧
    ∀ r ∈ rs, ∃ p ∈ r, p ∈ ps

private theorem covered_of_trial {q : Witness.Trial} (hit : Witness.certifies q = true) :
    Covered q.1.1.1 q.1.1.2 := by
  let ps := Witness.picks (q.2,q.1.1.2)
  have got : (ps.length == q.1.1.2.length) &&
      Witness.clique (q.1.1.1,(q.1.2 :: ps).dedup) = true := hit
  obtain ⟨full,pairs⟩ := Bool.and_eq_true_iff.mp got
  have fromRows : ps ⊆ q.1.1.2.flatten := by
    intro p hp
    obtain ⟨c,hc,found⟩ := List.mem_filterMap.mp hp
    exact List.mem_flatten.mpr ⟨c,hc,List.mem_of_find?_eq_some found⟩
  have inPins {p : Literal Nat} (hh : p ∈ ps) : p ∈ (q.1.2 :: ps).dedup :=
    List.mem_dedup.mpr (List.mem_cons_of_mem _ hh)
  exact ⟨ps,fromRows,(Witness.clique_exact _).mpr (fun p hp r hr =>
    (Witness.clique_exact _).mp pairs p (inPins hp) r (inPins hr)),
    fun _ hr => Witness.picks_cover (beq_iff_eq.mp full) hr⟩

theorem local_yes_covers {q : Setup × CNF Nat} (yes : localYes q = true) :
    Covered q.1.1.1 q.2 := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp yes
  obtain ⟨_,_,checked⟩ := List.any_eq_true.mp hit
  obtain ⟨ps,fromRows,pairs,full⟩ := covered_of_trial checked
  exact ⟨ps,fromRows,(Witness.clique_exact _).mpr (fun p hp l hl =>
      (project_pair_exact (q.1.1.1,q.2.flatten.dedup) p l).mp
        ((Witness.clique_exact _).mp pairs p hp l hl) |>.2.2),full⟩

theorem covered_join {t : Table} {gs : List (CNF Nat)}
    (apart : gs.Pairwise (Separate t)) (values : ∀ g ∈ gs,Covered t g) : Covered t gs.flatten := by
  induction gs with
  | nil => exact ⟨[],fun _ h => h,rfl,by simp⟩
  | cons g gs ih =>
    obtain ⟨p,pSub,pairs,pCover⟩ := values g List.mem_cons_self
    obtain ⟨q,qSub,other,qCover⟩ := ih (List.pairwise_cons.mp apart).2
      (fun b hb => values b (List.mem_cons_of_mem _ hb))
    have cross {x y : Literal Nat} (hx : x ∈ p) (hy : y ∈ q) :
        Support.allowedPair t x y = true ∧ Support.allowedPair t y x = true := by
      obtain ⟨r,hr,atR⟩ := List.mem_flatten.mp (qSub hy)
      obtain ⟨b,hb,inB⟩ := List.mem_flatten.mp hr
      exact (List.pairwise_cons.mp apart).1 b hb x (pSub hx) y (List.mem_flatten.mpr ⟨r,inB,atR⟩)
    refine ⟨p ++ q,?_,?_,?_⟩
    · intro x hx
      rw [List.flatten_cons,List.flatten_append]
      exact List.mem_append.mpr ((List.mem_append.mp hx).imp (fun h => pSub h) (fun h => qSub h))
    · apply (Witness.clique_exact _).mpr
      intro x hx y hy
      obtain px | qx := List.mem_append.mp hx <;> obtain py | qy := List.mem_append.mp hy
      · exact (Witness.clique_exact _).mp pairs x px y py
      · exact (cross px qy).1
      · exact (cross py qx).2
      · exact (Witness.clique_exact _).mp other x qx y qy
    · intro r hr
      rcases List.mem_append.mp hr with first | later
      · obtain ⟨x,hx,hit⟩ := pCover r first
        exact ⟨x,hx,List.mem_append_left _ hit⟩
      · obtain ⟨x,hx,hit⟩ := qCover r later
        exact ⟨x,hx,List.mem_append_right _ hit⟩

private theorem finish_sat {f : CNF Nat} (live : (Cones.board f).Satisfiable)
    (certified : Covered (Support.setup f).1.1 (components ((Support.setup f).1.1,trim (Support.setup f).1)).flatten) :
    f.Satisfiable := by
  obtain ⟨ps,fromRows,compatible,ready⟩ := certified
  have scope : ps ⊆ (Support.setup f).2 := by
    intro p hp
    obtain ⟨r,hr,used⟩ := List.mem_flatten.mp (fromRows hp)
    exact appears (trim_flatten _ (List.mem_flatten.mpr ⟨r,(components_cover ..).mp hr,used⟩))
  have data : UnitConsequences.Feasible (Cones.board f) ps := by
    by_cases empty : ps = []
    · obtain ⟨a,ha⟩ := live
      exact ⟨a,ha,fun p hp => (List.not_mem_nil (empty ▸ hp)).elim⟩
    · exact Witness.pins_extend empty scope compatible
  obtain ⟨a,base,held⟩ := data
  have wide : (Cones.wide f).eval a = true := (trim_eval base).symm.trans
    ((CNF.eval_eq_true_iff ..).mpr (fun r hr => by
      obtain ⟨p,hp,selected⟩ := ready r ((components_cover ..).mpr hr)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨p,hp,held p selected⟩))
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  by_cases short : Backbone.short r = true
  · exact (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mpr ⟨hr,short⟩)
  · exact (CNF.eval_eq_true_iff ..).mp wide r
      (List.mem_filter.mpr ⟨hr,by simp [Bool.eq_false_iff.mpr short]⟩)

theorem decomposition_exact (f : CNF Nat) :
    f.Satisfiable ↔ (Cones.board f).Satisfiable ∧
      ∀ g ∈ components ((Support.setup f).1.1,trim (Support.setup f).1),Covered (Support.setup f).1.1 g := by
  let s : Scope := ((Support.setup f).1.1,trim (Support.setup f).1)
  constructor
  · rintro ⟨a,model⟩
    have base : (Cones.board f).eval a = true := (CNF.eval_eq_true_iff ..).mpr
      (fun c hc => (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp hc).1)
    have wide : s.2.eval a = true := (trim_eval base).trans
      ((CNF.eval_eq_true_iff ..).mpr (fun c hc => (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp hc).1))
    refine ⟨⟨a,base⟩,?_⟩
    intro g hg
    let ps := g.flatten.filter fun p => a p.1 == p.2
    have actual {c : Clause Nat} (hc : c ∈ g) : c ∈ s.2 :=
      (components_cover s c).mp (List.mem_flatten.mpr ⟨g,hg,hc⟩)
    have known {p : Literal Nat} (hp : p ∈ ps) : p ∈ (Support.setup f).2 := by
      obtain ⟨c,hc,used⟩ := List.mem_flatten.mp (List.mem_filter.mp hp).1
      exact appears (trim_flatten _ (List.mem_flatten.mpr ⟨c,actual hc,used⟩))
    refine ⟨ps,(fun _ hp => (List.mem_filter.mp hp).1),?_,?_⟩
    · apply (Witness.clique_exact _).mpr
      intro p hp l hl
      refine (Support.allowed_pair_exact (known hp) (known hl)).mpr ⟨a,base,?_⟩
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact beq_iff_eq.mp (List.mem_filter.mp hp).2
      · exact beq_iff_eq.mp (List.mem_filter.mp hl).2
    · intro c hc
      obtain ⟨p,hp,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp wide c (actual hc))
      exact ⟨p,hp,List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨c,hc,hp⟩,beq_iff_eq.mpr on⟩⟩
  · rintro ⟨live,values⟩
    exact finish_sat live (covered_join (components_separate s) values)

private theorem board_flag (f : CNF Nat) : (prepare f).1 = true ↔ ¬ (Cones.board f).Satisfiable :=
  GuardImplicationTable.conflict_exact (fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2)

theorem attempt_exact {f : CNF Nat} {r : Bool} (done : attempt (prepare f) = some r) :
    r = true ↔ f.Satisfiable := by
  classical
  unfold attempt at done
  split at done
  · rename_i bad
    cases done
    have impossible := (board_flag f).mp bad
    exact ⟨Bool.noConfusion,fun ⟨a,yes⟩ => (impossible ⟨a,(CNF.eval_eq_true_iff ..).mpr
      (fun r hr => (CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mp hr).1)⟩).elim⟩
  · rename_i valid
    dsimp only at done
    split at done
    · rename_i empty
      cases done
      refine ⟨Bool.noConfusion,?_⟩
      rintro ⟨a,model⟩
      have base : (Cones.board f).eval a = true := (CNF.eval_eq_true_iff ..).mpr (fun c hc =>
        (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp hc).1)
      have wide : (Cones.wide f).eval a = true := (CNF.eval_eq_true_iff ..).mpr (fun c hc =>
        (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp hc).1)
      have yes := (CNF.eval_eq_true_iff ..).mp ((trim_eval base).trans wide) []
        (List.contains_iff_mem.mp empty)
      cases yes
    · split at done
      · rename_i good
        cases done
        refine ⟨fun _ => (decomposition_exact f).mpr ⟨not_not.mp
          (fun h => valid ((board_flag f).mpr h)),?_⟩,fun _ => rfl⟩
        exact fun _ hr => local_yes_covers (List.all_eq_true.mp good _ hr)
      · cases done

theorem run_bank_exact {b : Bank} {r : Bool} (done : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  cases h : attempt (prepare b.flatten) with
  | none => exact Witness.run_bank_exact (by simpa [runBank,h] using done)
  | some v =>
    have eq : v = r := by simpa [runBank,h] using done
    exact eq ▸ attempt_exact h

theorem run_exact {q : Input} {r : Bool} (done : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,h,hit⟩ := Option.bind_eq_some_iff.mp done
  exact (run_bank_exact hit).trans (Leaves.compile_exact h)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSplit

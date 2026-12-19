import ResidualAffineReadoutSeparation

/-! Take components of the reduced affine supports and the ordinary clause
supports together. No list of candidate unions needs to be enumerated. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (atSeed discover_mem seed_catalogued seed_hit)
open Readout (Localizes)

local notation "CD" => ClosedComponentSqueeze.components

def tag (ns : Names) : Row := ns.map fun v => (v,true)

def scaffold (q : Query) : CNF Nat := q.2 ++ q.1.map (fun e => tag e.vars)

def groups (q : Query) : Blocks := CD (scaffold q)

def normalized (q : Query) : Query := (Readout.board q.1,q.2)

theorem normalized_sat (q : Query) : Satisfiable (normalized q) ↔ Satisfiable q := by
  apply exists_congr
  exact fun a => and_congr_left fun _ => Readout.board_exact q.1 a

def Respects (f : CNF Nat) (B : Names) : Prop := ∀ r ∈ f, Localizes (r.map Prod.fst) B

theorem scaffold_cut (q : Query) (live : XORSAT.Satisfiable q.1) (B : Names) :
    Respects (scaffold (normalized q)) B ↔ Respects q.2 B ∧ Independent q.1 B := by
  simp only [Respects,scaffold,normalized,List.forall_mem_append,List.forall_mem_map,tag,List.map_map,
    Function.comp_def,List.map_id_fun',id_eq]
  exact and_congr_right fun _ => (Readout.detects_all_cuts live B).symm

private def groupAt (f : CNF Nat) (v : Nat) : Names := atSeed (ClosedComponentSqueeze.allNames f) v

private theorem groupAt_spec {f : CNF Nat} {v : Nat} (live : v ∈ f.vars) :
    groupAt f v ∈ CD f ∧ v ∈ groupAt f v := by
  have seen := CNF.mem_distinctVars.mpr live
  have active : v ∈ Cofactor.Blocks.active (ClosedComponentSqueeze.allNames f) :=
    List.mem_filter.mpr ⟨seen,List.contains_iff_mem.mpr seen⟩
  exact ⟨discover_mem.mpr (seed_catalogued active),seed_hit active⟩

theorem groups_cover (q : Query) {v : Nat} (used : v ∈ (scaffold q).vars) : ∃ G ∈ groups q, v ∈ G :=
  ⟨_,(groupAt_spec used).1,(groupAt_spec used).2⟩

theorem group_respects {q : Query} {G : Names} (listed : G ∈ groups q) : Respects (scaffold q) G := by
  intro r hr v hv w hw inside
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
  exact ClosedComponentSqueeze.components_closed listed (mem_local.mpr ⟨hr,l,hl,inside⟩) hm

theorem groups_safe (q : Query) (live : XORSAT.Satisfiable q.1) {G : Names}
    (listed : G ∈ groups (normalized q)) : Respects q.2 G ∧ Independent q.1 G :=
  (scaffold_cut q live G).mp (group_respects listed)

theorem groups_finest (q : Query) (live : XORSAT.Satisfiable q.1) {B G : Names}
    (ordinary : Respects q.2 B) (affine : Independent q.1 B) (listed : G ∈ groups (normalized q))
    {v : Nat} (inGroup : v ∈ G) (inCut : v ∈ B) : G ⊆ B := by
  let f := scaffold (normalized q)
  have seen : v ∈ f.distinctVars := by
    have found := Cofactor.Blocks.block_scope (discover_mem.mp listed) inGroup
    exact (List.mem_filter.mp found).1
  have separated := (scaffold_cut q live B).mpr ⟨ordinary,affine⟩
  have closed : ∀ r ∈ TwoTerminal.localRows f B, ∀ l ∈ r, l.1 ∈ B := by
    intro r hr l hl
    obtain ⟨used,w,hw,hit⟩ := mem_local.mp hr
    exact separated r used w.1 (List.mem_map_of_mem hw) l.1 (List.mem_map_of_mem hl) hit
  obtain ⟨C,hC,inside,contained,_⟩ := ClosedComponentSqueeze.component_within seen inCut closed
  exact (overlapping_components listed hC inGroup inside).symm ▸ contained

private theorem tagged {q : Query} {e : AffineRows.Eqn} (used : e ∈ q.1) : tag e.vars ∈ scaffold q :=
  List.mem_append_right _ (List.mem_map_of_mem used)

private theorem original {q : Query} {r : Row} (used : r ∈ q.2) : r ∈ scaffold q :=
  List.mem_append_left _ used

def packet (q : Query) (B : Names) : Query :=
  (q.1.filter (fun e => e.vars.any B.contains),TwoTerminal.localRows q.2 B)

def nullary (q : Query) : Query := (q.1.filter (fun e => e.vars.isEmpty),q.2.filter List.isEmpty)

def split (q : Query) : List Query := nullary q :: (groups q).map (packet q)

theorem split_clause {q p : Query} (taken : p ∈ split q) {r : Row} (used : r ∈ p.2) : r ∈ q.2 := by
  rcases List.mem_cons.mp taken with rfl | grouped
  · exact (List.mem_filter.mp used).1
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp grouped
    exact (mem_local.mp used).1

theorem split_sat (q : Query) : Satisfiable q ↔ ∀ p ∈ split q, Satisfiable p := by
  constructor
  · rintro ⟨a,board,formula⟩ p hp
    have rows : p.1 ⊆ q.1 := by
      intro e he
      rcases List.mem_cons.mp hp with rfl | rest
      · exact (List.mem_filter.mp he).1
      · obtain ⟨b,_,rfl⟩ := List.mem_map.mp rest
        exact (List.mem_filter.mp he).1
    exact ⟨a,fun e he => board e (rows he),
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp formula r (split_clause hp hr)⟩
  · intro solved
    classical
    let f := scaffold q
    have one (B : Names) (used : B ∈ groups q) : Satisfiable (packet q B) :=
      solved _ (List.mem_cons_of_mem _ (List.mem_map_of_mem used))
    let w (B : Names) : Assignment := if hit : B ∈ groups q then Classical.choose (one B hit) else fun _ => false
    let a : Assignment := fun v => w (groupAt f v) v
    have on_group {B : Names} (hb : B ∈ groups q) {v : Nat} (hv : v ∈ B) (on : v ∈ f.vars) : a v = w B v := by
      obtain ⟨here,root⟩ := groupAt_spec on
      have eq := overlapping_components here hb root hv
      simp only [a,eq]
    have packetModel (B : Names) (hb : B ∈ groups q) :
        (packet q B).1.Holds (w B) ∧ (packet q B).2.eval (w B) = true := by
      simpa only [w,dite_eq_left hb] using Classical.choose_spec (one B hb)
    obtain ⟨base,atoms,empty⟩ := solved (nullary q) List.mem_cons_self
    refine ⟨a,?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    · intro e he
      cases vals : e.vars with
      | nil =>
        have rule := atoms e (List.mem_filter.mpr ⟨he,by simp [vals]⟩)
        simpa [AffineEquation.Holds,vals] using rule
      | cons v vs =>
        have first : v ∈ e.vars := by rw [vals]; exact List.mem_cons_self
        have inF := tagged he
        have active (x : Nat) (hx : x ∈ e.vars) : x ∈ f.vars :=
          CNF.mem_vars.mpr ⟨_,inF,true,List.mem_map_of_mem hx⟩
        obtain ⟨hg,root⟩ := groupAt_spec (active v first)
        let B := groupAt f v
        have localTag : tag e.vars ∈ TwoTerminal.localRows f B :=
          mem_local.mpr ⟨inF,(v,true),List.mem_map_of_mem first,root⟩
        have stays (x : Nat) (hx : x ∈ e.vars) : x ∈ B :=
          ClosedComponentSqueeze.components_closed hg localTag (List.mem_map_of_mem hx)
        have hasEq : e ∈ (packet q B).1 := List.mem_filter.mpr
          ⟨he,List.any_eq_true.mpr ⟨v,first,List.contains_iff_mem.mpr root⟩⟩
        change ((e.vars.map a).sum : Bool) = e.rhs
        rw [List.map_congr_left (g := w B) (fun x hx => on_group hg (stays x hx) (active x hx))]
        exact (packetModel B hg).1 e hasEq
    · intro r hr
      cases r with
      | nil => exact (CNF.eval_eq_true_iff ..).mp empty [] (List.mem_filter.mpr ⟨hr,rfl⟩)
      | cons l ls =>
        let r : Row := l :: ls
        have inF := original hr
        have active (p : Literal Nat) (hp : p ∈ r) : p.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,inF,p.2,hp⟩
        obtain ⟨hg,root⟩ := groupAt_spec (active l List.mem_cons_self)
        let B := groupAt f l.1
        have localRow : r ∈ TwoTerminal.localRows f B := mem_local.mpr ⟨inF,l,List.mem_cons_self,root⟩
        have stays (p : Literal Nat) (hp : p ∈ r) : p.1 ∈ B :=
          ClosedComponentSqueeze.components_closed hg localRow hp
        have hasRow : r ∈ (packet q B).2 := mem_local.mpr ⟨hr,l,List.mem_cons_self,root⟩
        have eq : r.eval a = r.eval (w B) := Clause.eval_congr fun p hp =>
          on_group hg (stays p hp) (active p hp)
        exact eq.trans ((CNF.eval_eq_true_iff ..).mp (packetModel B hg).2 r hasRow)

def packets (q : Query) : List Query := split (normalized (observed q))

theorem packets_sat (q : Query) : Satisfiable q ↔ ∀ p ∈ packets q, Satisfiable p :=
  (observed_sat q).symm.trans ((normalized_sat (observed q)).symm.trans (split_sat _))

theorem packets_clause {q p : Query} (taken : p ∈ packets q) {r : Row} (used : r ∈ p.2) : r ∈ q.2 :=
  split_clause taken used

local notation "collect" => CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect

def direct (q : Query) : Option Bool := collect ((packets q).map AffineClauseVolume.BoundedOverlap.solve)

theorem direct_exact {q : Query} {b : Bool} (out : direct q = some b) : b = true ↔ Satisfiable q := by
  unfold direct CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect at out
  let rs := (packets q).map AffineClauseVolume.BoundedOverlap.solve
  by_cases no : rs.any (· == some false) = true
  · have bit : false = b := by simpa [rs,no] using out
    obtain ⟨o,listed,bad⟩ := List.any_eq_true.mp no
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp listed
    have absent : ¬ Satisfiable q := fun sat => Bool.false_ne_true
      ((AffineClauseVolume.BoundedOverlap.solve_exact (beq_iff_eq.mp bad)).mpr ((packets_sat q).mp sat p used))
    simp [← bit,absent]
  · by_cases yes : rs.all (· == some true) = true
    · have bit : true = b := by simpa [rs,no,yes] using out
      have present : Satisfiable q := (packets_sat q).mpr fun p used =>
        (AffineClauseVolume.BoundedOverlap.solve_exact
          (beq_iff_eq.mp (List.all_eq_true.mp yes _ (List.mem_map_of_mem used)))).mp rfl
      simp [← bit,present]
    · simp [rs,no,yes] at out

theorem direct_ready (q : Query) (small : ∀ p ∈ packets q, p.2.length ≤ 2)
    (width : ∀ r ∈ q.2, r.length ≤ 3) : (direct q).isSome = true := by
  unfold direct CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect
  let rs := (packets q).map AffineClauseVolume.BoundedOverlap.solve
  by_cases no : rs.any (· == some false) = true
  · simp [rs,no]
  · have yes : rs.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro o listed
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp listed
      have ready := short_packet_ready p (small p hp) (fun _ hr => width _ (packets_clause hp hr))
      cases answer : AffineClauseVolume.BoundedOverlap.solve p with
      | none => simp [answer] at ready
      | some bit =>
        cases bit with
        | true => simp
        | false =>
          exact (no (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem hp,by simp [answer]⟩)).elim
    simp [rs,no,yes]

def solve (q : Query) : Option Bool := (direct q).orElse fun _ => Factors.solve q

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases h : direct q with
  | none => exact Factors.solve_exact (by simpa [solve,h] using hit)
  | some a =>
    have eq : a = b := by simpa [solve,h] using hit
    exact eq ▸ direct_exact h

theorem solve_retains {q : Query} {b : Bool} (seen : Factors.solve q = some b) : solve q = some b := by
  cases h : direct q with
  | none => simpa [solve,h] using seen
  | some a =>
    have eq : a = b := Bool.eq_iff_iff.mpr ((direct_exact h).trans (Factors.solve_exact seen).symm)
    simp [solve,h,eq]

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

theorem tryMask_ready (p : Probe) (small : ∀ q ∈ packets (compileMixed p), q.2.length ≤ 2) :
    (tryMask p).isSome = true := by
  have ready := direct_ready (compileMixed p) small (fun r hr => (compileMixed_binary p r hr).trans (by decide))
  cases hit : direct (compileMixed p) with
  | none => simp [hit] at ready
  | some b => simp [tryMask,solve,hit]

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  obtain ⟨q,v,b⟩ := p
  unfold prune
  split
  · rename_i test
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp test)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint

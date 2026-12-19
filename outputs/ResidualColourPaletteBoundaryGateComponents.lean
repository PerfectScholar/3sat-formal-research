import ResidualColourPaletteBoundaryGatePhaseNative
import ResidualSignedIncidenceProjectionNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Components

open Cslib.Logic.PL
open HeadBudget (Packet blockRows blockEquation compilePackets)
open SharedHead (gateRows gateEquation fans gate_exact)
open CanonicalResidual.PhaseJoin.Cofactor
open CanonicalResidual.TwoTerminal (localRows mem_local)
open CanonicalResidual.TwoTerminal.SignedIncidence.Components
  (discover_mem discover_nodup discover_count seed_catalogued seed_hit catalogue_closed catalogue_ready)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.UnitConsequences
  (Forces)

set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

abbrev Names := List Nat

def supportOf (k : Packet × Nat) : Clause Nat :=
  [(Native.left k.2,true),(Native.right k.2,true),Native.carry k.1.1.1,Native.carry k.1.1.2] ++
    k.1.2.map Native.carry

def support (q : Input) : CNF Nat := q.1.zipIdx.map supportOf ++ q.2

def discoveryInput (q : Input) : Trim.Query := (support q,(support q).distinctVars)

def sites (q : Input) : List Names := TwoTerminal.SignedIncidence.Components.discover (discoveryInput q)

private theorem support_active (q : Input) : Blocks.active (discoveryInput q) = (support q).distinctVars :=
  List.filter_eq_self.mpr (fun _ hv => List.contains_iff_mem.mpr hv)

theorem sites_count (q : Input) : (sites q).Nodup ∧ (sites q).length ≤ (support q).numVars := by
  refine ⟨discover_nodup _,?_⟩
  simpa only [sites,support_active,CNF.length_distinctVars] using discover_count (discoveryInput q)

theorem site_scope {q : Input} {b : Names} (seen : b ∈ sites q)
    {c : Clause Nat} (hc : c ∈ support q) {l : Literal Nat} (hl : l ∈ c) (inside : l.1 ∈ b)
    (t : Literal Nat) (ht : t ∈ c) : t.1 ∈ b := by
  have live : t.1 ∈ (discoveryInput q).2 :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,t.2,ht⟩)
  exact catalogue_closed (q := discoveryInput q) (discover_mem.mp seen) c
    (mem_local.mpr ⟨hc,l,hl,inside⟩) t ht live

theorem site_member {q : Input} {c : Clause Nat} (hc : c ∈ support q)
    {l : Literal Nat} (hl : l ∈ c) : ∃ b ∈ sites q, l.1 ∈ b := by
  have live : l.1 ∈ Blocks.active (discoveryInput q) := by
    rw [support_active]
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩)
  exact ⟨_,discover_mem.mpr (seed_catalogued live),seed_hit live⟩

theorem sites_same {q : Input} {b c : Names} (hb : b ∈ sites q) (hc : c ∈ sites q)
    {x : Nat} (inB : x ∈ b) (inC : x ∈ c) : b = c :=
  Blocks.overlap_equal (catalogue_ready (discoveryInput q))
    (discover_mem.mp hb) (discover_mem.mp hc) inB inC

def keep (b : Names) (k : Packet × Nat) : Bool := b.contains (Native.left k.2)

def trimPacket (b : Names) (k : Packet × Nat) : Packet :=
  if keep b k then k.1 else (k.1.1,[])

def positive (k : Packet × Nat) : Literal Nat := (Native.source k.1.1.1.1,true)

def guards (b : Names) (ps : List (Packet × Nat)) : CNF Nat :=
  (ps.filter fun k => !keep b k).map fun k => [positive k]

def slice (q : Input) (b : Names) : Input :=
  (q.1.zipIdx.map (trimPacket b),localRows q.2 b ++ guards b q.1.zipIdx)

def Slot (k : Packet × Nat) (a : Nat → Bool) : Prop :=
  let l := (Native.carry k.1.1.1).eval a
  let r := (Native.carry k.1.1.2).eval a
  a (Native.left k.2) = (l || r) ∧
  a (Native.right k.2) = (a (Native.left k.2) ^^ l ^^ r) ∧
  ∀ t ∈ k.1.2, (a (Native.left k.2) || (Native.carry t).eval a) = true

private theorem slot_exact (k : Packet × Nat) (a : Nat → Bool) :
    Slot k a ↔ (blockRows k).eval a = true ∧ (blockEquation k).Holds a := by
  have fan : (fans k.2 k.1.2).eval a = true ↔
      ∀ t ∈ k.1.2, (a (Native.left k.2) || (Native.carry t).eval a) = true := by
    simp [fans,CNF.eval_map_eq_true_iff,Clause.eval_cons,Literal.eval]
  have gate := gate_exact k.2 k.1.1 a
  have align (x : Literal Nat) : x.eval (a ∘ Native.source) = (Native.carry x).eval a := by
    rcases x with ⟨_,_⟩
    rfl
  rw [align,align] at gate
  simp only [Slot,blockRows,blockEquation,CNF.eval_append,Bool.and_eq_true,fan,← and_assoc,← gate]
  tauto

theorem model_slots (q : Input) (a : Nat → Bool) :
    Model q a ↔ q.2.eval a = true ∧ ∀ k ∈ q.1.zipIdx, Slot k a := by
  simp only [Model,board,compilePackets,CNF.eval_append,Bool.and_eq_true,
    CNF.eval_flatMap_eq_true_iff,AffineSystem.Holds,List.forall_mem_map,slot_exact]
  constructor
  · rintro ⟨⟨rows,ctx⟩,equations⟩
    exact ⟨ctx,fun k hk => ⟨rows k hk,equations k hk⟩⟩
  · rintro ⟨ctx,blocks⟩
    exact ⟨⟨fun k hk => (blocks k hk).1,ctx⟩,fun k hk => (blocks k hk).2⟩

private theorem carried_congr {a d : Nat → Bool} (t : Literal Nat)
    (same : a (Native.source t.1) = d (Native.source t.1)) :
    (Native.carry t).eval a = (Native.carry t).eval d := by
  simp only [Literal.eval,Native.carry,same]

theorem slot_congr (k : Packet × Nat) {a d : Nat → Bool}
    (agree : ∀ t ∈ supportOf k, a t.1 = d t.1) : Slot k a ↔ Slot k d := by
  have left : a (Native.left k.2) = d (Native.left k.2) := agree (Native.left k.2,true) (by simp [supportOf])
  have right : a (Native.right k.2) = d (Native.right k.2) := agree (Native.right k.2,true) (by simp [supportOf])
  have p := carried_congr k.1.1.1 (agree (Native.carry k.1.1.1) (by simp [supportOf]))
  have r := carried_congr k.1.1.2 (agree (Native.carry k.1.1.2) (by simp [supportOf]))
  simp only [Slot,left,right,p,r]
  constructor <;> rintro ⟨h₁,h₂,tail⟩ <;> refine ⟨h₁,h₂,?_⟩
  · intro t ht
    have h := carried_congr t (agree (Native.carry t) (List.mem_append_right _ (List.mem_map_of_mem ht)))
    rw [← h]
    exact tail t ht
  · intro t ht
    have h := carried_congr t (agree (Native.carry t) (List.mem_append_right _ (List.mem_map_of_mem ht)))
    rw [h]
    exact tail t ht

private theorem support_slot {q : Input} {k : Packet × Nat} (hk : k ∈ q.1.zipIdx) :
    supportOf k ∈ support q := List.mem_append_left _ (List.mem_map_of_mem hk)

private theorem support_ctx {q : Input} {c : Clause Nat} (hc : c ∈ q.2) :
    c ∈ support q := List.mem_append_right _ hc

theorem slot_scope {q : Input} {b : Names} (bSite : b ∈ sites q)
    {k : Packet × Nat} (hk : k ∈ q.1.zipIdx) {t : Literal Nat} (ht : t ∈ supportOf k) :
    t.1 ∈ b ↔ keep b k = true := by
  have left : (Native.left k.2,true) ∈ supportOf k := by simp [supportOf]
  constructor
  · intro seen
    exact List.contains_iff_mem.mpr (site_scope bSite (support_slot hk) ht seen _ left)
  · intro yes
    exact site_scope bSite (support_slot hk) left (List.contains_iff_mem.mp yes) t ht

theorem kept_slot {q : Input} {b : Names} {k : Packet × Nat} (hk : k ∈ q.1.zipIdx) :
    (trimPacket b k,k.2) ∈ (slice q b).1.zipIdx := by
  have hit := List.mem_zipIdx_iff_getElem?.mp hk
  apply List.mem_zipIdx_iff_getElem?.mpr
  simp [slice,List.getElem?_map,List.getElem?_zipIdx,hit]

theorem slice_slot {q : Input} {b : Names} {k : Packet × Nat} (hk : k ∈ (slice q b).1.zipIdx) :
    ∃ j ∈ q.1.zipIdx, k = (trimPacket b j,j.2) := by
  have hit := List.mem_zipIdx_iff_getElem?.mp hk
  change ((q.1.zipIdx.map (trimPacket b))[k.2]?) = some k.1 at hit
  rw [List.getElem?_map,List.getElem?_zipIdx] at hit
  cases h : q.1[k.2]? with
  | none => simp [h] at hit
  | some p =>
    have eq : trimPacket b (p,k.2) = k.1 := by simpa [h] using hit
    refine ⟨(p,k.2),List.mem_zipIdx_iff_getElem?.mpr h,?_⟩
    exact Prod.ext eq.symm rfl

private def neutral (ps : List Packet) (x : Nat) : Bool :=
  if x % 2 = 0 then true else
    let k := (ps.getD (x/4) (HeadBudget.anchored 0,[])).1
    let l := k.1.2
    let r := k.2.2
    if x % 4 = 1 then l || r else (l || r) ^^ l ^^ r

private theorem neutral_source (ps : List Packet) (v : Nat) :
    neutral ps (Native.source v) = true := by
  have even : Native.source v % 2 = 0 := by unfold Native.source; omega
  simp [neutral,even]

private theorem neutral_slot {ps : List Packet} {k : Packet × Nat} (hk : k ∈ ps.zipIdx) :
    Slot ((k.1.1,[]),k.2) (neutral ps) := by
  have src := List.mem_zipIdx_iff_getElem?.mp hk
  have l₂ : Native.left k.2 % 2 ≠ 0 := by unfold Native.left; omega
  have r₂ : Native.right k.2 % 2 ≠ 0 := by unfold Native.right; omega
  have l₄ : Native.left k.2 % 4 = 1 := by unfold Native.left; omega
  have r₄ : Native.right k.2 % 4 ≠ 1 := by unfold Native.right; omega
  have li : Native.left k.2 / 4 = k.2 := by unfold Native.left; omega
  have ri : Native.right k.2 / 4 = k.2 := by unfold Native.right; omega
  have right : neutral ps (Native.right k.2) = ((k.1.1.1.2 || k.1.1.2.2) ^^ k.1.1.1.2 ^^ k.1.1.2.2) := by
    simp [neutral,r₂,r₄,ri,List.getD_eq_getElem?_getD,src]
  have left : neutral ps (Native.left k.2) = (k.1.1.1.2 || k.1.1.2.2) := by
    simp [neutral,l₂,l₄,li,List.getD_eq_getElem?_getD,src]
  simp [Slot,Literal.eval,Native.carry,neutral_source,left,right]

theorem slice_agrees {q : Input} {b : Names} {a : Nat → Bool}
    (closedSlots : ∀ k ∈ q.1.zipIdx, ∀ t ∈ supportOf k,t.1 ∈ b ↔ keep b k = true)
    (closedRows : ∀ c ∈ localRows q.2 b, ∀ l ∈ c,l.1 ∈ b) (model : Model q a) :
    ∃ d, Model (slice q b) d ∧ ∀ x ∈ b,d x = a x := by
  obtain ⟨ctx,blocks⟩ := (model_slots q a).mp model
  let d (x : Nat) := if x ∈ b then a x else neutral q.1 x
  refine ⟨d,(model_slots (slice q b) d).mpr ⟨?_,?_⟩,fun x hx => by simp [d,hx]⟩
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    rcases List.mem_append.mp hc with part | padding
    · have orig := (mem_local.mp part).1
      have same := closedRows c part
      apply (Clause.eval_congr (τ := a) (fun x hx => ?_)).trans ((CNF.eval_eq_true_iff ..).mp ctx c orig)
      simp [d,same x hx]
    · obtain ⟨k,hs,rfl⟩ := List.mem_map.mp padding
      obtain ⟨hk,off⟩ := List.mem_filter.mp hs
      have lit : Native.carry k.1.1.1 ∈ supportOf k := by simp [supportOf]
      have out : Native.source k.1.1.1.1 ∉ b := fun seen => by
        have yes := (closedSlots k hk _ lit).mp seen
        simp [yes] at off
      simp [positive,Clause.eval_cons,Literal.eval,d,out,neutral_source]
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := slice_slot hk
    by_cases use : keep b j = true
    · rw [trimPacket,ite_eq_left use]
      exact (slot_congr j (fun t ht => by simp [d,(closedSlots j hj t ht).mpr use])).mpr (blocks j hj)
    · rw [trimPacket,ite_eq_right use]
      apply (slot_congr ((j.1.1,[]),j.2) ?_).mpr (neutral_slot hj)
      intro t ht
      have old : t ∈ supportOf j := by
        simp only [supportOf,List.map_nil,List.append_nil] at ht
        exact List.mem_append_left _ ht
      have outside : t.1 ∉ b := fun inside => use ((closedSlots j hj t old).mp inside)
      simp [d,outside]

theorem slice_feasible {q : Input} {b : Names} (bSite : b ∈ sites q) :
    Feasible q → Feasible (slice q b) := by
  rintro ⟨a,model⟩
  have closedRows (c : Clause Nat) (here : c ∈ localRows q.2 b) (l : Literal Nat) (seen : l ∈ c) : l.1 ∈ b := by
    obtain ⟨orig,t,ht,inB⟩ := mem_local.mp here
    exact site_scope bSite (support_ctx orig) ht inB l seen
  obtain ⟨d,pass,_⟩ := slice_agrees (fun _ hk _ ht => slot_scope bSite hk ht) closedRows model
  exact ⟨d,pass⟩

theorem limits_exact (q : Input) :
    Feasible q ↔ [] ∉ q.2 ∧ ∀ b ∈ sites q, Feasible (slice q b) := by
  classical
  constructor
  · rintro ⟨a,model⟩
    exact ⟨fun empty => Bool.noConfusion ((CNF.eval_eq_true_iff ..).mp
      ((model_slots q a).mp model).1 [] empty),fun _ bSite => slice_feasible bSite ⟨a,model⟩⟩
  · rintro ⟨nonempty,all⟩
    choose witness obey using all
    let owned (x : Nat) := ∃ b ∈ sites q, x ∈ b
    let a (x : Nat) := if h : owned x then witness h.choose h.choose_spec.1 x else false
    have agrees {b : Names} (bSite : b ∈ sites q) {x : Nat} (here : x ∈ b) :
        a x = witness b bSite x := by
      have existsOwner : owned x := ⟨b,bSite,here⟩
      have same := sites_same existsOwner.choose_spec.1 bSite existsOwner.choose_spec.2 here
      simp only [a,dite_eq_left existsOwner]
      congr 1
    refine ⟨a,(model_slots q a).mpr ⟨?_,?_⟩⟩
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      rcases c with _ | ⟨head,tail⟩
      · exact False.elim (nonempty hc)
      have ht : head ∈ head::tail := List.mem_cons_self
      obtain ⟨b,bSite,hb⟩ := site_member (support_ctx hc) ht
      have hc' : head::tail ∈ (slice q b).2 :=
        List.mem_append_left _ (mem_local.mpr ⟨hc,head,ht,hb⟩)
      have pass := (CNF.eval_eq_true_iff ..).mp ((model_slots (slice q b) _).mp (obey b bSite)).1 _ hc'
      apply (Clause.eval_congr (τ := witness b bSite) (fun x hx => ?_)).trans pass
      exact agrees bSite (site_scope bSite (support_ctx hc) ht hb x hx)
    · intro k hk
      have left : (Native.left k.2,true) ∈ supportOf k := by simp [supportOf]
      obtain ⟨b,bSite,hb⟩ := site_member (support_slot hk) left
      have use : keep b k = true := List.contains_iff_mem.mpr hb
      have member : k ∈ (slice q b).1.zipIdx := by
        simpa [trimPacket,use] using kept_slot (b := b) hk
      have pass := (model_slots (slice q b) _).mp (obey b bSite)
      exact (slot_congr k (fun t ht => agrees bSite ((slot_scope bSite hk ht).mpr use))).mpr (pass.2 k member)

theorem slice_width {q : Input} (h : narrow q.2 = true) (b : Names) :
    narrow (slice q b).2 = true := by
  apply (narrow_iff _).mpr
  intro c hc
  rcases List.mem_append.mp hc with old | pad
  · exact (narrow_iff _).mp h c (mem_local.mp old).1
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp pad
    exact Nat.le_succ 1

private theorem omitted_determined {q : Input} {b : Names} {k : Packet × Nat} (hk : k ∈ q.1.zipIdx)
    (off : keep b k ≠ true) (pin : Literal Nat) :
    Determined (board (slice q b)) pin (Native.carry k.1.1.1) := by
  have unitRow : [positive k] ∈ board (slice q b) := by
    apply List.mem_append_right
    apply List.mem_append_right
    apply List.mem_map_of_mem
    exact List.mem_filter.mpr ⟨hk,by simp [Bool.eq_false_iff.mpr off]⟩
  have positiveHeld : Forces (board (slice q b)) [pin] (positive k) := by
    intro a pass _
    apply (Literal.eval_eq_true_iff ..).mp
    simpa [Clause.eval_cons] using (CNF.eval_eq_true_iff ..).mp pass _ unitRow
  rcases sign : k.1.1.1 with ⟨x,s⟩
  cases s
  · exact Or.inr (by simpa [positive,Native.carry,flip,sign] using positiveHeld)
  · exact Or.inl (by simpa [positive,Native.carry,sign] using positiveHeld)

theorem ready_from_live {q : Input} {b : Names} {v : Nat}
    (live : ∀ (value : Bool) (k : Packet × Nat), k ∈ q.1.zipIdx → keep b k = true →
      Determined (board (slice q b)) (Native.source v,value) (Native.carry k.1.1.1) ∨
      Determined (board (slice q b)) (Native.source v,value) (Native.carry k.1.1.2)) :
    Ready (slice q b) v := by
  intro value p hp
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
  have indexed : (p,i) ∈ (slice q b).1.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hi
  obtain ⟨k,hk,same⟩ := slice_slot indexed
  have shape : p = trimPacket b k := congrArg Prod.fst same
  by_cases use : keep b k = true
  · simpa only [shape,trimPacket,ite_eq_left use] using live value k hk use
  · rw [shape,trimPacket,ite_eq_right use]
    exact Or.inl (omitted_determined hk use _)

theorem single_site_ready {q : Input} {b : Names}
    (one : ∀ j ∈ q.1.zipIdx, ∀ k ∈ q.1.zipIdx, keep b j = true → keep b k = true → j = k) :
    ∃ v ∈ pivots (slice q b).1,Ready (slice q b) v := by
  classical
  by_cases present : ∃ k ∈ q.1.zipIdx, keep b k = true
  · obtain ⟨k,hk,used⟩ := present
    rcases head : k.1.1.1 with ⟨x,sign⟩
    have slot : k ∈ (slice q b).1.zipIdx := by simpa [trimPacket,used] using kept_slot (b := b) hk
    have listed : k.1 ∈ (slice q b).1 := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp slot)
    have pivot : x ∈ pivots (slice q b).1 := by
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k.1,listed,?_⟩)
      simp [head]
    refine ⟨x,pivot,?_⟩
    apply ready_from_live
    intro value j hj hit
    rcases one j hj k hk hit used with rfl
    left
    have self (c : Bool) : Forces (board (slice q b)) [(Native.source x,c)] (Native.source x,c) :=
      fun _ _ guardsHeld => guardsHeld _ List.mem_cons_self
    cases value <;> cases sign
    · exact Or.inl (by simpa [head,Native.carry] using self false)
    · exact Or.inr (by simpa [head,Native.carry,flip] using self false)
    · exact Or.inr (by simpa [head,Native.carry,flip] using self true)
    · exact Or.inl (by simpa [head,Native.carry] using self true)
  · refine ⟨0,List.mem_cons_self,?_⟩
    apply ready_from_live
    intro _ k hk use
    exact False.elim (present ⟨k,hk,use⟩)

theorem single_site_total {q : Input} {b : Names} (width : narrow q.2 = true)
    (one : ∀ j ∈ q.1.zipIdx, ∀ k ∈ q.1.zipIdx, keep b j = true → keep b k = true → j = k) :
    (solve (slice q b)).isSome = true := by
  obtain ⟨v,listed,ready⟩ := single_site_ready one
  exact ready_has_verdict (slice_width width b) listed ready

def combine (values : List (Option Bool)) : Option Bool :=
  if values.contains (some false) then some false
  else if values.all (· == some true) then some true else none

def solveBySites (q : Input) : Option Bool :=
  if q.2.contains [] then some false
  else combine ((sites q).map (fun b => solve (slice q b)))

theorem solve_by_sites_exact {q : Input} {v : Bool} (hit : solveBySites q = some v) :
    v = true ↔ Feasible q := by
  unfold solveBySites combine at hit
  split at hit
  next empty =>
    cases hit
    exact ⟨Bool.noConfusion,fun h => False.elim
      ((limits_exact _).mp h |>.1 (List.contains_iff_mem.mp empty))⟩
  next nonempty =>
    have noEmpty : [] ∉ q.2 := fun used => nonempty (List.contains_iff_mem.mpr used)
    split at hit
    next failure =>
      cases hit
      obtain ⟨b,seen,off⟩ := List.mem_map.mp (List.contains_iff_mem.mp failure)
      exact ⟨Bool.noConfusion,fun h => Bool.noConfusion
        ((solve_exact off).mpr (((limits_exact _).mp h).2 b seen))⟩
    next _ =>
      split at hit
      next all =>
        cases hit
        refine ⟨fun _ => ?_,fun _ => rfl⟩
        apply (limits_exact _).mpr
        refine ⟨noEmpty,fun b hb => ?_⟩
        have yes := List.all_eq_true.mp all _ (List.mem_map_of_mem hb)
        exact (solve_exact (beq_iff_eq.mp yes)).mp rfl
      next _ => cases hit

theorem solve_by_sites_total {q : Input}
    (localTotal : ∀ b ∈ sites q, (solve (slice q b)).isSome = true) :
    (solveBySites q).isSome = true := by
  have values : ∀ v ∈ (sites q).map (fun b => solve (slice q b)), v.isSome = true := by
    intro v used
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
    exact localTotal b hb
  unfold solveBySites combine
  by_cases empty : q.2.contains [] = true
  · simp only [ite_eq_left empty,Option.isSome_some]
  by_cases no : ((sites q).map (fun b => solve (slice q b))).contains (some false) = true
  · simp only [ite_eq_right empty,ite_eq_left no,Option.isSome_some]
  have all : ((sites q).map (fun b => solve (slice q b))).all (· == some true) = true := by
    apply List.all_eq_true.mpr
    intro v used
    obtain ⟨x,rfl⟩ := Option.isSome_iff_exists.mp (values v used)
    cases x
    · exact False.elim (no (List.contains_iff_mem.mpr used))
    · rfl
  simp only [ite_eq_right empty,ite_eq_right no,ite_eq_left all,Option.isSome_some]

theorem single_gate_components_total {q : Input} (width : narrow q.2 = true)
    (one : ∀ b ∈ sites q, ∀ j ∈ q.1.zipIdx, ∀ k ∈ q.1.zipIdx,
      keep b j = true → keep b k = true → j = k) :
    (solveBySites q).isSome = true :=
  solve_by_sites_total (fun b hb => single_site_total width (one b hb))

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Components

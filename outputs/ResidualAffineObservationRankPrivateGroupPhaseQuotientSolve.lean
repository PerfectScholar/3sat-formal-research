import ResidualAffineObservationRankPrivateGroupPhaseQuotient

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases.Quotient

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Satisfiable)
open AffineRelativeBasis (holds_append)
open PrivateGroupMass (locked locked_exact remainder mem_remainder dropGroup)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)

set_option maxHeartbeats 1700000
set_option maxRecDepth 16500

abbrev Key := List Bool
abbrev Mark := Key × Bool
abbrev Frame := (Query × List Nat) × Equations

def headBit (r : Mark) : Bool := r.1.headD false

def strip (r : Mark) : Mark := (r.1.tail,r.2)

def splitKeys (flag : Bool) (table : List Mark) : List Mark :=
  (table.filter (fun r => headBit r == flag)).map strip

def Missing (table : List Mark) (key : Key) : Prop :=
  ∀ r ∈ table, r.1 = key → r.2 = false

def HasMissing (table : List Mark) : Prop :=
  ∃ r ∈ table, Missing table r.1

private theorem same_key_of_head_tail {a b : Key} (size : a.length = b.length)
    (head : a.headD false = b.headD false) (tail : a.tail = b.tail) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem split_missing (table : List Mark) (flag : Bool) {width : Nat}
    (sizes : ∀ r ∈ table, r.1.length = width) :
    HasMissing (splitKeys flag table) ↔
      ∃ r ∈ table, headBit r = flag ∧ Missing table r.1 := by
  have locate (r : Mark) : r ∈ splitKeys flag table ↔
      ∃ s ∈ table, headBit s = flag ∧ strip s = r := by
    simp [splitKeys,List.mem_map,List.mem_filter,and_assoc]
  constructor
  · rintro ⟨r,hr,absent⟩
    obtain ⟨s,hs,sg,rfl⟩ := (locate r).mp hr
    refine ⟨s,hs,sg,fun u hu e => ?_⟩
    have head : headBit u = flag := congrArg (fun k : Key => k.headD false) e |>.trans sg
    exact absent (strip u) ((locate _).mpr ⟨u,hu,head,rfl⟩) (congrArg List.tail e)
  · rintro ⟨s,hs,sg,absent⟩
    refine ⟨strip s,(locate _).mpr ⟨s,hs,sg,rfl⟩,fun r hr agree => ?_⟩
    obtain ⟨u,hu,ug,rfl⟩ := (locate r).mp hr
    exact absent u hu (same_key_of_head_tail ((sizes u hu).trans (sizes s hs).symm) (ug.trans sg.symm) agree)

/-- Partition by one signature bit at a time. At each level, a mark belongs
to exactly one child, so no pairwise comparison between phases is needed. -/
def missingKeys : Nat → List Mark → Bool
  | 0, ps => !ps.isEmpty && !ps.any Prod.snd
  | depth+1, ps =>
    if ps.isEmpty then false else
      missingKeys depth (splitKeys false ps) || missingKeys depth (splitKeys true ps)

theorem missingKeys_exact {depth width : Nat} {ts : List Mark} (fits : width ≤ depth)
    (sizes : ∀ r ∈ ts, r.1.length = width) : missingKeys depth ts = true ↔ HasMissing ts := by
  induction depth generalizing width ts with
  | zero =>
    have keys (r : Mark) (hr : r ∈ ts) : r.1 = [] :=
      List.length_eq_zero_iff.mp ((sizes r hr).trans (Nat.eq_zero_of_le_zero fits))
    simp only [missingKeys,Bool.and_eq_true,Bool.not_eq_true']
    constructor
    · rintro ⟨someRow,noneGood⟩
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil ts (fun e => by simp [e] at someRow)
      exact ⟨r,hr,fun s hs _ => Bool.eq_false_iff.mpr fun yes =>
        Bool.false_ne_true (noneGood.symm.trans (List.any_eq_true.mpr ⟨s,hs,yes⟩))⟩
    · rintro ⟨r,hr,absent⟩
      refine ⟨?_,Bool.eq_false_iff.mpr ?_⟩
      · cases ts with
        | nil => simp at hr
        | cons _ _ => rfl
      · intro any
        obtain ⟨s,hs,good⟩ := List.any_eq_true.mp any
        exact Bool.false_ne_true ((absent s hs ((keys s hs).trans (keys r hr).symm)).symm.trans good)
  | succ d ih =>
    by_cases empty : ts.isEmpty = true
    · simp [missingKeys,List.isEmpty_iff.mp empty,HasMissing]
    · have childSizes (flag : Bool) : ∀ r ∈ splitKeys flag ts, r.1.length = width - 1 := by
        intro r hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        have size := sizes s (List.mem_filter.mp hs).1
        simp [strip,List.length_tail,size]
      have childFit : width - 1 ≤ d := by omega
      rw [show missingKeys (d+1) ts = (missingKeys d (splitKeys false ts) || missingKeys d (splitKeys true ts)) by
        simp only [missingKeys,ite_eq_right empty]]
      simp only [Bool.or_eq_true,ih childFit (childSizes false),ih childFit (childSizes true),
        split_missing ts false sizes,split_missing ts true sizes]
      constructor
      · rintro (⟨r,hr,_,blocked⟩ | ⟨r,hr,_,blocked⟩) <;> exact ⟨r,hr,blocked⟩
      · rintro ⟨r,hr,blocked⟩
        cases h : headBit r
        · exact Or.inl ⟨r,hr,h,blocked⟩
        · exact Or.inr ⟨r,hr,h,blocked⟩

theorem splitKeys_counts (table : List Mark) :
    (splitKeys false table).length + (splitKeys true table).length = table.length := by
  induction table with
  | nil => rfl
  | cons r rs ih =>
    cases h : headBit r <;> simp [splitKeys,h] at ih ⊢ <;> omega

/-- Account for one visit per mark at each nonempty level of the partition. -/
def markVisits : Nat → List Mark → Nat
  | 0, ts => ts.length
  | n+1, ts => ts.length + markVisits n (splitKeys false ts) + markVisits n (splitKeys true ts)

theorem markVisits_le (depth : Nat) (ts : List Mark) :
    markVisits depth ts ≤ (depth+1)*ts.length := by
  induction depth generalizing ts with
  | zero => simp [markVisits]
  | succ d ih =>
    have child := Nat.add_le_add (ih (splitKeys false ts)) (ih (splitKeys true ts))
    rw [← Nat.mul_add,splitKeys_counts,Nat.add_mul,Nat.one_mul] at child
    simp only [markVisits,Nat.succ_mul]
    omega

def prepare (p : Input) : Frame :=
  let ns := basis p
  (((p.1.1,p.2),ns),rows p.1.1 p.1.2 ns)

def mark (f : Frame) (w : List Bool) : Mark :=
  (signature f.2 f.1.2 w,phaseAccept (phaseBoard f.1.1 f.1.2 w) f.1.1.2)

def marks (cap : Nat) (f : Frame) : List Mark :=
  (words cap f.1.2).map (mark f)

theorem marked_count {cap : Nat} {p : Input} (fits : (basis p).length ≤ cap) :
    (marks cap (prepare p)).length = 2^(basis p).length := by
  simpa only [marks,prepare,tags,List.length_map] using Phases.tags_count fits

def Blocked (p : Input) : Prop :=
  ∃ a : Assignment, p.1.1.Holds a ∧ ¬ Satisfiable (locked p.1.1 p.1.2 a,p.2)

theorem marked_missing_exact {cap : Nat} {p : Input} (fits : (basis p).length ≤ cap)
    (live : XORSAT.Satisfiable p.1.1) :
    HasMissing (marks cap (prepare p)) ↔ Blocked p := by
  unfold Blocked
  rw [← Phases.blocker_exact fits]
  simp only [HasMissing,Phases.blockerIn,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  have same (u v : List Bool) (hu : u ∈ words cap (basis p)) (hv : v ∈ words cap (basis p)) :
      (mark (prepare p) u).1 = (mark (prepare p) v).1 ↔
        overlaps (tag p u) (tag p v) = true := by
    rw [words_of_fits fits] at hu hv
    exact (signature_iff_overlap live ((mem_bitWords ..).mp hu) ((mem_bitWords ..).mp hv)).trans
      (XORSAT.solve_eq_true_iff _).symm
  have phaseLive (u : List Bool) (hu : u ∈ words cap (basis p)) :
      XORSAT.solve (tag p u).1 = true := by
    rw [words_of_fits fits] at hu
    obtain ⟨a,ha⟩ := phase_realizes (q := (p.1.1,p.2)) live p.2.distinctVars ((mem_bitWords ..).mp hu)
    exact (XORSAT.solve_eq_true_iff _).mpr ⟨a,(image_exact ..).mpr ⟨a,ha,fun _ _ => rfl⟩⟩
  constructor
  · rintro ⟨r,hr,no⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    have bad : (tag p u).2 = false := no _ (List.mem_map_of_mem hu) rfl
    refine ⟨tag p u,List.mem_map_of_mem hu,⟨bad,phaseLive u hu⟩,Bool.eq_false_iff.mpr ?_⟩
    intro someGood
    obtain ⟨s,hs,overlap⟩ := List.any_eq_true.mp someGood
    obtain ⟨tagged,good⟩ := List.mem_filter.mp hs
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tagged
    have rejected := no (mark (prepare p) v) (List.mem_map_of_mem hv) ((same u v hu hv).mpr overlap).symm
    exact Bool.false_ne_true (rejected.symm.trans good)
  · rintro ⟨r,hr,_,noneGood⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    refine ⟨mark (prepare p) u,List.mem_map_of_mem hu,fun s hs equal => Bool.eq_false_iff.mpr ?_⟩
    intro good
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
    have present : hasRepair ((tags cap p).filter Prod.snd) (tag p u) = true :=
      List.any_eq_true.mpr ⟨tag p v,List.mem_filter.mpr ⟨List.mem_map_of_mem hv,good⟩,
        (same u v hu hv).mp equal.symm⟩
    exact Bool.false_ne_true (noneGood.symm.trans present)

def blocker (cap : Nat) (p : Input) : Bool :=
  XORSAT.solve p.1.1 && missingKeys cap (marks cap (prepare p))

theorem blocker_exact {cap : Nat} {p : Input} (fits : (basis p).length ≤ cap) :
    blocker cap p = true ↔ Blocked p := by
  have width (r : Mark) (used : r ∈ marks cap (prepare p)) :
      r.1.length = (rows p.1.1 p.1.2 (basis p)).length := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp used
    exact signature_length .. 
  have narrow := (rows_length_le p.1.1 p.1.2 (basis p)).trans fits
  simp only [blocker,Bool.and_eq_true,XORSAT.solve_eq_true_iff,missingKeys_exact narrow width]
  exact ⟨fun ⟨base,blocked⟩ => (marked_missing_exact fits base).mp blocked,
    fun blocked => have base : XORSAT.Satisfiable p.1.1 := blocked.elim fun a ha => ⟨a,ha.1⟩
      ⟨base,(marked_missing_exact fits base).mpr blocked⟩⟩

def decideBlock (cap : Nat) (p : Input) : Option Bool :=
  if (basis p).length ≤ cap then some (blocker cap p) else none

theorem decideBlock_agrees (cap : Nat) (p : Input) : decideBlock cap p = Phases.decideBlock cap p := by
  by_cases fits : (basis p).length ≤ cap
  · have same : blocker cap p = Phases.blockerIn (tags cap p) :=
      Bool.eq_iff_iff.mpr ((blocker_exact fits).trans (Phases.blocker_exact fits).symm)
    simp [decideBlock,Phases.decideBlock,fits,same]
  · simp [decideBlock,Phases.decideBlock,fits]

def eligible (cap : Nat) (q : Query) (g : CNF Nat) : Bool :=
  decideBlock cap ((q.1,(remainder q.2 g).distinctVars),g) == some false

def offer (cap : Nat) (q : Query) (g : CNF Nat) : Option Query :=
  if eligible cap q g then some (dropGroup q g) else none

theorem offer_agrees (cap : Nat) (q : Query) (g : CNF Nat) :
    offer cap q g = Phases.offer cap q g := by
  have same : eligible cap q g = Phases.eligible cap q g := by
    simp only [eligible,Phases.eligible,decideBlock_agrees]
  by_cases hit : Phases.eligible cap q g = true <;> simp [offer,Phases.offer,same,hit]

theorem offer_exact {cap : Nat} {q t : Query} {g : CNF Nat} (hit : offer cap q g = some t) :
    Satisfiable t ↔ Satisfiable q :=
  Phases.offer_exact ((offer_agrees cap q g).symm.trans hit)

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases.Quotient


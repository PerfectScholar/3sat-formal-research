import ResidualAffineCoverGuardResynthesize
import ResidualAffinePhaseMaskQuartetScan

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append select select_exact)
open DistinctSupports (support)
open Linear (Nonzero query make_pins)
open AffineCoverLeaf (Query)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make relative)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank
  (sums xorRow sums_represent value_zero sums_count)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (cross)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (same same_exact)

set_option maxRecDepth 12800
set_option maxHeartbeats 3000000

abbrev ParentPair := Clause Nat × Clause Nat

def mentions (p : ParentPair) : List Nat :=
  ((p.1.take 3 ++ p.2.take 3).map Prod.fst).eraseDups

def inventory (p : ParentPair) : Equations :=
  let basic := sums (pinList (mentions p) (fun _ => false))
  basic ++ basic.map AffineWidthTwo.negate

def trials (p : ParentPair) : List Equations :=
  let rows := inventory p
  (cross rows).flatMap fun pair => rows.map fun r => [pair.1,pair.2,r]

def Certified (q : Query) (h : Equations) : Prop :=
  rank [] h = 3 ∧ XORSAT.Satisfiable h ∧ impossible q h = true ∧
    ∀ d ∈ q.2, ¬ (∀ a : Assignment,h.Holds a ↔ d.Holds a)

def certify (q : Query) (h : Equations) : Bool :=
  (rank [] h == 3) && XORSAT.solve h && impossible q h && q.2.all (fun d => !same h d)

def tryPair (q : Query) (p : ParentPair) : Option Equations :=
  if (mentions p).length == 5 then (trials p).find? (certify q) else none

def find (f : CNF Nat) : Option Equations := (cross f).findSome? (tryPair (query f))

def add (f : CNF Nat) : Query :=
  let q := query f
  (find f).elim q fun h => (q.1,h :: q.2)

theorem mentions_support {c d : Clause Nat} (hc : c.IsExactThreeDistinct)
    (hd : d.IsExactThreeDistinct) :
    (mentions (c,d)).toFinset = support c ∪ support d := by
  ext x
  simp [mentions,List.take_of_length_le hc.1.le,List.take_of_length_le hd.1.le,support]

private theorem vars_from_zero (xs : List Nat) (a : Assignment) {e : Eqn}
    (used : e ∈ sums (pinList xs a)) :
    ∃ r ∈ sums (pinList xs (fun _ => false)),r.vars = e.vars := by
  induction xs generalizing e with
  | nil =>
    rw [pinList,List.map_nil,sums] at used
    obtain rfl := List.mem_singleton.mp used
    exact ⟨_,by simp [pinList,sums],rfl⟩
  | cons v rest ih =>
    change e ∈ sums (⟨[0,v],relative a v⟩ :: pinList rest a) at used
    rw [sums] at used
    change ∃ r ∈ sums (⟨[0,v],relative (fun _ => false) v⟩ :: pinList rest (fun _ => false)),r.vars = e.vars
    simp only [sums]
    rcases List.mem_append.mp used with before | after
    · obtain ⟨r,hr,eq⟩ := ih before
      exact ⟨r,List.mem_append_left _ hr,eq⟩
    · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp after
      obtain ⟨r,used,eq⟩ := ih hr
      exact ⟨xorRow ⟨[0,v],relative (fun _ => false) v⟩ r,
        List.mem_append_right _ (List.mem_map_of_mem used),by simp [xorRow,eq]⟩

private theorem mem_inventory {p : ParentPair} {a : Assignment} {e : Eqn}
    (used : e ∈ sums (pinList (mentions p) a)) : e ∈ inventory p := by
  obtain ⟨r,hr,eq⟩ := vars_from_zero _ a used
  by_cases sign : r.rhs = e.rhs
  · have same : r = e := by cases r; cases e; congr
    exact List.mem_append_left _ (same ▸ hr)
  · have diff : (!r.rhs) = e.rhs := by
      have flip : ∀ x y : Bool, x ≠ y → (!x) = y := by decide
      exact flip _ _ sign
    have same : AffineWidthTwo.negate r = e := by
      cases r
      cases e
      simp [AffineWidthTwo.negate] at eq diff ⊢
      exact ⟨eq,diff⟩
    exact List.mem_append_right _ (same ▸ List.mem_map_of_mem (f := AffineWidthTwo.negate) hr)

private theorem representative_list (pool source : Equations)
    (each : ∀ e ∈ source, ∃ r ∈ pool, ∀ a : Assignment,r.Holds a ↔ e.Holds a) :
    ∃ g : Equations,g.length = source.length ∧ g ⊆ pool ∧
      ∀ a : Assignment,g.Holds a ↔ source.Holds a := by
  induction source with
  | nil => exact ⟨[],rfl,by simp,fun _ => Iff.rfl⟩
  | cons e rest ih =>
    obtain ⟨r,hr,law⟩ := each e (by simp)
    obtain ⟨g,count,scope,exact⟩ := ih (fun x hx => each x (by simp [hx]))
    refine ⟨r::g,by simp [count],?_,fun a => ?_⟩
    · intro x xUsed
      rcases List.mem_cons.mp xUsed with rfl | tail
      · exact hr
      · exact scope tail
    · simp only [AffineSystem.Holds,List.forall_mem_cons]
      exact (law a).and (exact a)

theorem mem_trials {p : ParentPair} {g : Equations} (len : g.length = 3)
    (inside : g ⊆ inventory p) : g ∈ trials p := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp len
  have xOn := inside (by simp : x ∈ [x,y,z])
  have yOn := inside (by simp : y ∈ [x,y,z])
  have zOn := inside (by simp : z ∈ [x,y,z])
  have pair : (x,y) ∈ cross (inventory p) := by
    exact List.mem_flatMap.mpr ⟨x,xOn,List.mem_map_of_mem yOn⟩
  exact List.mem_flatMap.mpr ⟨(x,y),pair,List.mem_map_of_mem zOn⟩

private theorem reconstruct_pair {p : ParentPair} {h : Equations}
    (supporting : ∃ a : Assignment, Entails (pinList (mentions p) a) h)
    (size : rank [] h = 3) :
    ∃ g ∈ trials p, ∀ a : Assignment,g.Holds a ↔ h.Holds a := by
  obtain ⟨a,has⟩ := supporting
  let pins := pinList (mentions p) a
  have live : XORSAT.Satisfiable (pins ++ []) := by
    refine ⟨a,?_⟩
    rw [List.append_nil]
    exact (pinList_exact ..).mpr (fun _ _ => rfl)
  have each (e : Eqn) (used : e ∈ select [] h) :
      ∃ r ∈ inventory p,∀ a : Assignment,r.Holds a ↔ e.Holds a := by
    have knows (b : Assignment) (_ : AffineSystem.Holds [] b) (on : pins.Holds b) : e.Holds b :=
      ((select_exact [] h b (by simp [AffineSystem.Holds])).mpr (has b on)) e used
    obtain ⟨r,hr,law⟩ := sums_represent live knows
    exact ⟨r,mem_inventory hr,fun b =>
      by
        rw [← value_zero r b,← value_zero e b,law b (by simp [AffineSystem.Holds])]⟩
  obtain ⟨g,len,scope,law⟩ := representative_list _ _ each
  exact ⟨g,mem_trials (len.trans size) scope,fun a =>
    (law a).trans (select_exact [] h a (by simp [AffineSystem.Holds]))⟩

theorem candidate_complete {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    {h : Equations} (valid : Certified (query f) h) :
    ∃ p ∈ cross f,(mentions p).length = 5 ∧
      ∃ g ∈ trials p,∀ a : Assignment,g.Holds a ↔ h.Holds a := by
  obtain ⟨size,live,refuted,fresh⟩ := valid
  rcases reconstruction_scope linear nz size live refuted with first | second
  · obtain ⟨c,hc,same⟩ := first
    exact (fresh (make c) (List.mem_map_of_mem hc) same).elim
  · obtain ⟨c,hc,d,hd,_,inter,a,_,_,knows⟩ := second
    have cShape := CoveredPivot.Linear.exact_three linear c hc
    have dShape := CoveredPivot.Linear.exact_three linear d hd
    have supports := mentions_support cShape dShape
    have count := (List.toFinset_card_of_nodup (List.nodup_eraseDups
      (((c,d).1.take 3 ++ (c,d).2.take 3).map Prod.fst))).symm
    change (mentions (c,d)).length = (mentions (c,d)).toFinset.card at count
    rw [supports] at count
    have unionEq := Finset.card_union_add_card_inter (support c) (support d)
    have cWidth := (linear.1 c hc).2
    have dWidth := (linear.1 d hd).2
    have width : (mentions (c,d)).length = 5 := by omega
    have scopeProof : Entails (pinList (mentions (c,d)) a) h := by
      intro b bOn
      have pins := (pinList_exact ..).mp bOn
      rw [supports] at pins
      exact knows b ((pinRows_exact ..).mpr pins)
    exact ⟨(c,d),List.mem_flatMap.mpr ⟨c,hc,List.mem_map_of_mem hd⟩,width,
      reconstruct_pair ⟨a,scopeProof⟩ size⟩

theorem impossible_congr (q : Query) {h g : Equations}
    (related : ∀ a : Assignment,h.Holds a ↔ g.Holds a) : impossible q h = impossible q g := by
  let first : Query := (h ++ q.1,q.2)
  let second : Query := (g ++ q.1,q.2)
  have board (a : Assignment) : first.1.Holds a ↔ second.1.Holds a :=
    (holds_append ..).trans (((related a).and Iff.rfl).trans (holds_append ..).symm)
  have lr : AffineCoverClosure.Within (AffineCoverClosure.close first).1 second.1 := fun a on =>
    (board a).mp ((AffineCoverClosure.round_invariants first first.2.length).1 a on)
  have rl : AffineCoverClosure.Within (AffineCoverClosure.close second).1 first.1 := fun a on =>
    (board a).mpr ((AffineCoverClosure.round_invariants second second.2.length).1 a on)
  have lives : XORSAT.Satisfiable (AffineCoverClosure.close first).1 ↔
      XORSAT.Satisfiable (AffineCoverClosure.close second).1 := by
    constructor
    · rintro ⟨a,on⟩
      exact ⟨a,AffineCoverClosure.close_greatest second lr (AffineCoverClosure.close_stable first) a on⟩
    · rintro ⟨a,on⟩
      exact ⟨a,AffineCoverClosure.close_greatest first rl (AffineCoverClosure.close_stable second) a on⟩
  have eq : XORSAT.solve (AffineCoverClosure.close first).1 =
      XORSAT.solve (AffineCoverClosure.close second).1 := by
    rw [Bool.eq_iff_iff,XORSAT.solve_eq_true_iff,XORSAT.solve_eq_true_iff]
    exact lives
  exact congrArg Bool.not eq

theorem certify_exact (q : Query) (h : Equations) :
    certify q h = true ↔ Certified q h := by
  simp only [certify,Certified,Bool.and_eq_true,beq_iff_eq,XORSAT.solve_eq_true_iff,List.all_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,same_exact,and_assoc]

theorem find_exact {f : CNF Nat} {h : Equations} (found : find f = some h) :
    Certified (query f) h := by
  obtain ⟨p,used,answer⟩ := List.exists_of_findSome?_eq_some found
  change tryPair (query f) p = some h at answer
  unfold tryPair at answer
  split at answer
  · exact (certify_exact ..).mp (List.find?_some answer)
  · contradiction

theorem find_complete {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    {h : Equations} (valid : Certified (query f) h) : ∃ g,find f = some g := by
  obtain ⟨p,hp,width,g,hg,law⟩ := candidate_complete linear nz valid
  obtain ⟨size,live,refuted,fresh⟩ := valid
  have gLive : XORSAT.Satisfiable g := by
    obtain ⟨a,on⟩ := live
    exact ⟨a,(law a).mpr on⟩
  have ready : certify (query f) g = true := (certify_exact ..).mpr
    ⟨(rank_equivalent gLive law).trans size,gLive,(impossible_congr _ law).trans refuted,
      fun d hd same => fresh d hd fun a => (law a).symm.trans (same a)⟩
  cases found : find f with
  | some g => exact ⟨g,rfl⟩
  | none =>
    have empty : tryPair (query f) p = none := (List.findSome?_eq_none_iff.mp found) p hp
    have emptyTrials : (trials p).find? (certify (query f)) = none := by
      simpa [tryPair,width] using empty
    have misses := List.find?_eq_none.mp emptyTrials g hg
    exact (misses ready).elim

theorem add_exact (f : CNF Nat) (a : Assignment) :
    AffineCoverClosure.Holds (add f) a ↔ AffineCoverClosure.Holds (query f) a := by
  cases found : find f with
  | none => simp [add,found]
  | some h =>
    have proves := (find_exact found).2.2.1
    have avoid : AffineCoverClosure.Holds (query f) a → ¬ h.Holds a := fun on => impossible_sound proves on
    simp only [add,found,Option.elim_some,AffineCoverClosure.Holds,List.forall_mem_cons]
    exact ⟨fun ⟨base,_,rest⟩ => ⟨base,rest⟩,fun on => ⟨on.1,avoid on,on.2⟩⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

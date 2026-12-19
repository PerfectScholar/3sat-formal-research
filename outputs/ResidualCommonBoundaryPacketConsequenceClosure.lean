import ResidualCommonBoundaryPacketConsequences
import ModThreeMixedFeedbackNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.PacketConsequenceClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open PacketSharing (Packet Binary Independent fits)
open PacketConsequences (Entails learnOne)
open CanonicalResidual.ModThreeDense.MixedMasks.Relative.Feedback (absorb absorb_poly)

set_option maxHeartbeats 1500000

abbrev Problem := PacketSharing.Input
abbrev Setup := CNF Nat × Problem
abbrev State := Bool × CNF Nat
abbrev Oracle := GuardImplicationTable.Oracle

def setup (p : Problem) : Setup := ((PacketConsequences.pool (PacketConsequences.support p)).dedup,p)

def frame (q : Setup) (s : CNF Nat) : Problem := (q.2.1 ++ s,q.2.2)

def additions (q : Setup) (s : CNF Nat) : CNF Nat :=
  let b := (frame q s).1
  let table := GuardImplicationTable.build b
  q.2.2.flatMap (learnOne b table q.1)

def tick (q : Setup) (s : State) : State :=
  if s.1 then s else
    let extra := additions q s.2
    if extra.isEmpty then (true,s.2) else (false,absorb q.1 s.2 extra)

def stateAt (q : Setup) (n : Nat) : State := (tick q)^[n] (false,[])

def close (p : Problem) : Problem :=
  let q := setup p
  frame q (stateAt q (q.1.length+1)).2

private theorem binary_append {b s : CNF Nat} (hb : Binary b) (hs : Binary s) : Binary (b ++ s) :=
  fun r hr => (List.mem_append.mp hr).elim (hb r) (hs r)

private theorem catalog_binary (p : Problem) : Binary (setup p).1 :=
  fun r hr => PacketConsequences.pool_width _ r (List.mem_dedup.mp hr)

private theorem catalog_nodup (p : Problem) : (setup p).1.Nodup := List.nodup_dedup _

private theorem frame_fits {p : Problem} (small : fits p = true) {s : CNF Nat}
    (shape : s.Sublist (setup p).1) : fits (frame (setup p) s) = true := by
  obtain ⟨base,groups⟩ := (PacketSharing.fits_iff ..).mp small
  exact (PacketSharing.fits_iff ..).mpr ⟨binary_append base (fun r hr => catalog_binary p r (shape.subset hr)),groups⟩

private theorem absorb_mem {cat old extra : CNF Nat} {r : Clause Nat} :
    r ∈ absorb cat old extra ↔ r ∈ cat ∧ (r ∈ old ∨ r ∈ extra) := by
  simp only [absorb,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem]

theorem addition_spec {q : Setup} {s : CNF Nat} (small : fits (frame q s) = true) {r : Clause Nat} :
    r ∈ additions q s ↔ r ∈ q.1 ∧
      (∃ a, (frame q s).1.eval a = true ∧ r.eval a = false) ∧
      ∃ g ∈ q.2.2, Entails (frame q s).1 g r := by
  obtain ⟨base,groups⟩ := (PacketSharing.fits_iff ..).mp small
  constructor
  · intro used
    obtain ⟨g,hg,inG⟩ := List.mem_flatMap.mp used
    obtain ⟨inPool,check⟩ := List.mem_filter.mp inG
    have two := groups g hg
    have fact := (PacketConsequences.consequence_exact base two.1 two.2 r).mp check
    exact ⟨inPool,fact.1,g,hg,fact.2⟩
  · rintro ⟨inPool,new,g,hg,forced⟩
    have two := groups g hg
    exact List.mem_flatMap.mpr ⟨g,hg,List.mem_filter.mpr ⟨inPool,
      (PacketConsequences.consequence_exact base two.1 two.2 r).mpr ⟨new,forced⟩⟩⟩

private theorem tick_sublist (q : Setup) (s : State) (old : s.2.Sublist q.1) :
    (tick q s).2.Sublist q.1 := by
  unfold tick
  split
  · exact old
  · dsimp only
    split
    · exact old
    · exact List.filter_sublist

theorem round_sublist (q : Setup) (n : Nat) : (stateAt q n).2.Sublist q.1 := by
  induction n with
  | zero => exact List.nil_sublist _
  | succ n ih =>
    unfold stateAt
    rw [Function.iterate_succ_apply']
    exact tick_sublist _ _ ih

private theorem before_mem {q : Setup} {s : State} (small : s.2.Sublist q.1) :
    s.2 ⊆ (tick q s).2 := by
  intro r used
  unfold tick
  split
  · exact used
  · dsimp only
    split
    · exact used
    · exact absorb_mem.mpr ⟨small.subset used,.inl used⟩

private theorem after_mem {q : Setup} {s : State} {r : Clause Nat} (used : r ∈ (tick q s).2) :
    r ∈ s.2 ∨ r ∈ additions q s.2 := by
  unfold tick at used
  split at used
  · exact .inl used
  · dsimp only at used
    split at used
    · exact .inl used
    · exact (absorb_mem.mp used).2

private theorem tick_exact (p : Problem) (small : fits p = true) (s : State)
    (shape : s.2.Sublist (setup p).1) (a : Nat → Bool) :
    Independent (frame (setup p) (tick (setup p) s).2) a ↔ Independent (frame (setup p) s.2) a := by
  have fit := frame_fits small shape
  constructor
  · rintro ⟨base,all⟩
    have parts := Bool.and_eq_true_iff.mp (show (p.1.eval a && (tick (setup p) s).2.eval a) = true by
      simpa only [frame,setup,CNF.eval_append] using base)
    refine ⟨?_,all⟩
    simp only [frame,setup,CNF.eval_append,Bool.and_eq_true]
    exact ⟨parts.1,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp parts.2 r (before_mem shape hr))⟩
  · rintro ⟨base,all⟩
    have parts := Bool.and_eq_true_iff.mp (show (p.1.eval a && s.2.eval a) = true by
      simpa only [frame,setup,CNF.eval_append] using base)
    refine ⟨?_,all⟩
    simp only [frame,setup,CNF.eval_append,Bool.and_eq_true]
    refine ⟨parts.1,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases after_mem hr with old | new
    · exact (CNF.eval_eq_true_iff ..).mp parts.2 r old
    · obtain ⟨_,_,g,used,forced⟩ := (addition_spec fit).mp new
      exact forced a base (all g used)

theorem round_exact {p : Problem} (small : fits p = true) (n : Nat) (a : Nat → Bool) :
    Independent (frame (setup p) (stateAt (setup p) n).2) a ↔ Independent p a := by
  induction n with
  | zero => simp [stateAt,frame,setup,Independent]
  | succ n ih =>
    have one := tick_exact p small (stateAt (setup p) n) (round_sublist _ n) a
    rw [← ih]
    simpa only [stateAt,Function.iterate_succ_apply'] using one

private theorem stopped_iterate (q : Setup) {s : State} (stopped : s.1 = true) (n : Nat) :
    (tick q)^[n] s = s :=
  Function.iterate_fixed (show tick q s = s by simp [tick,stopped]) n

private theorem progress {p : Problem} (small : fits p = true) (s : State)
    (shape : s.2.Sublist (setup p).1) (active : s.1 = false)
    (next : (tick (setup p) s).1 = false) : s.2.length < (tick (setup p) s).2.length := by
  have notEmpty : (additions (setup p) s.2).isEmpty = false := by
    cases empty : (additions (setup p) s.2).isEmpty
    · rfl
    · simp [tick,active,empty] at next
  rcases eq : additions (setup p) s.2 with _ | ⟨r,rs⟩
  · simp [eq] at notEmpty
  · have hit : r ∈ additions (setup p) s.2 := by simp [eq]
    obtain ⟨inCatalog,⟨a,base,off⟩,_⟩ := (addition_spec (frame_fits small shape)).mp hit
    have fresh : r ∉ s.2 := by
      intro old
      exact Bool.false_ne_true (off.symm.trans
        ((CNF.eval_eq_true_iff ..).mp base _ (List.mem_append_right _ old)))
    have unique : (r :: s.2).Nodup := List.nodup_cons.mpr ⟨fresh,shape.nodup (catalog_nodup p)⟩
    have incl : r :: s.2 ⊆ (tick (setup p) s).2 := by
      intro c used
      rcases List.mem_cons.mp used with rfl | old
      · simp only [tick,active,notEmpty]
        exact absorb_mem.mpr ⟨inCatalog,.inr hit⟩
      · exact before_mem shape old
    exact unique.length_le_of_subset incl

theorem enough_rounds {p : Problem} (small : fits p = true) (n : Nat) (s : State)
    (shape : s.2.Sublist (setup p).1) (quota : (setup p).1.length + 1 ≤ s.2.length + n) :
    ((tick (setup p))^[n] s).1 = true := by
  induction n generalizing s with
  | zero => have limit := shape.length_le; omega
  | succ n ih =>
    cases active : s.1
    · rw [Function.iterate_succ_apply]
      cases stopped : (tick (setup p) s).1
      · have growth := progress small s shape active stopped
        exact ih _ (tick_sublist _ _ shape) (by omega)
      · rw [stopped_iterate _ stopped n]
        exact stopped
    · rw [stopped_iterate _ active (n+1)]
      exact active

theorem close_stops {p : Problem} (small : fits p = true) :
    (stateAt (setup p) ((setup p).1.length+1)).1 = true :=
  enough_rounds small _ (false,[]) (List.nil_sublist _) (by simp)

private theorem round_stopped_sound (q : Setup) (n : Nat)
    (stopped : (stateAt q n).1 = true) : additions q (stateAt q n).2 = [] := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [show stateAt q (n+1) = tick q (stateAt q n) by
      simp only [stateAt,Function.iterate_succ_apply']]
    rw [show stateAt q (n+1) = tick q (stateAt q n) by
      simp only [stateAt,Function.iterate_succ_apply']] at stopped
    cases last : (stateAt q n).1
    · by_cases empty : (additions q (stateAt q n).2).isEmpty = true
      · simpa [tick,last,empty] using List.isEmpty_iff.mp empty
      · simp [tick,last,empty] at stopped
    · simpa [tick,last] using ih last

theorem close_no_more {p : Problem} (small : fits p = true) :
    additions (setup p) (stateAt (setup p) ((setup p).1.length+1)).2 = [] :=
  round_stopped_sound _ _ (close_stops small)

theorem close_fits {p : Problem} (small : fits p = true) : fits (close p) = true :=
  frame_fits small (round_sublist _ _)

theorem close_exact {p : Problem} (small : fits p = true) (a : Nat → Bool) :
    Independent (close p) a ↔ Independent p a := round_exact small _ a

theorem close_count (p : Problem) :
    (stateAt (setup p) ((setup p).1.length+1)).2.length ≤
      1 + 2 * (PacketConsequences.support p).length + 4 * (PacketConsequences.support p).length^2 := by
  rw [← BinaryCoreSummary.catalog_length]
  exact (round_sublist (setup p) _).length_le.trans (List.dedup_sublist _).length_le

def ClosedFrame (q : Setup) (b : CNF Nat) : Prop :=
  ∀ g ∈ q.2.2, ∀ r ∈ q.1, Entails b g r → ∀ a, b.eval a = true → r.eval a = true

theorem closed_iff {q : Setup} {s : CNF Nat} (small : fits (frame q s) = true) :
    additions q s = [] ↔ ClosedFrame q (frame q s).1 := by
  constructor
  · intro no g used r candidate forced a base
    by_contra bad
    have hit := (addition_spec small).mpr ⟨candidate,⟨a,base,Bool.eq_false_iff.mpr bad⟩,g,used,forced⟩
    simp only [no,List.not_mem_nil] at hit
  · intro closed
    by_contra nonempty
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨candidate,⟨a,base,off⟩,g,used,forced⟩ := (addition_spec small).mp hr
    exact Bool.false_ne_true (off.symm.trans (closed g used r candidate forced a base))

theorem close_is_closed {p : Problem} (small : fits p = true) : ClosedFrame (setup p) (close p).1 :=
  (closed_iff (close_fits small)).mp (close_no_more small)

theorem close_least {p : Problem} (small : fits p = true) {b : CNF Nat}
    (extendsBase : ∀ a, b.eval a = true → p.1.eval a = true)
    (closed : ClosedFrame (setup p) b) (a : Nat → Bool) (model : b.eval a = true) :
    (close p).1.eval a = true := by
  have all (n : Nat) (w : Nat → Bool) (live : b.eval w = true) :
      (frame (setup p) (stateAt (setup p) n).2).1.eval w = true := by
    induction n generalizing w with
    | zero => simpa [stateAt,frame,setup] using extendsBase w live
    | succ n ih =>
      rw [show stateAt (setup p) (n+1) = tick (setup p) (stateAt (setup p) n) by
        simp only [stateAt,Function.iterate_succ_apply']]
      simp only [frame,setup,CNF.eval_append,Bool.and_eq_true]
      refine ⟨extendsBase w live,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro r hr
      rcases after_mem hr with was | new
      · exact (CNF.eval_eq_true_iff ..).mp (ih w live) r (List.mem_append_right _ was)
      · have fit := frame_fits small (round_sublist (setup p) n)
        obtain ⟨idx,_,g,hg,forces⟩ := (addition_spec fit).mp new
        exact closed g hg r idx (fun x hx choice => forces x (ih x hx) choice) w live
  exact all _ a model

def run (p : Problem) : Option Bool := if fits p then PacketConsequences.finish (close p) else none

theorem run_correct {p : Problem} {result : Bool} (out : run p = some result) :
    result = true ↔ ∃ a, Independent p a := by
  unfold run at out
  split at out
  · rename_i small
    have thin := ((PacketSharing.fits_iff ..).mp (close_fits small)).1
    exact (PacketConsequences.finish_correct thin out).trans (exists_congr (close_exact small))
  · contradiction

def raw (f : CNF Nat) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then
    let p := RawPacketEntry.splitRows f
    let c := RawPacketEntry.chart p
    if PacketCachedChecks.solve c then run (PacketCachedChecks.extract p c) else none
  else none

theorem raw_correct {f : CNF Nat} {result : Bool} (out : raw f = some result) :
    result = true ↔ f.Satisfiable := by
  unfold raw at out
  split at out
  · dsimp only at out
    split at out
    · rename_i yes
      rw [PacketCachedChecks.solve_eq] at yes
      have model := TwoSAT.eval_assignment_of_mem ((TwoSAT.solve_eq_true_iff_mem ..).mp yes)
      have equivalent := RawPacketEntry.organize_sat model
      have partition : ((RawPacketEntry.splitRows f).1 ++ (RawPacketEntry.splitRows f).2).Perm f :=
        List.filter_append_perm _ _
      have framed : ((RawPacketEntry.splitRows f).1 ++ (RawPacketEntry.splitRows f).2).Satisfiable ↔
          f.Satisfiable := by
        simp only [CNF.Satisfiable,CNF.eval_eq_true_iff,partition.mem_iff]
      exact (run_correct out).trans (equivalent.symm.trans framed)
    · contradiction
  · contradiction

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev R := encList (encPair N B)
private abbrev C := encCNF
private abbrev G := encPair C C
private abbrev GS := encList G
private abbrev I := PacketSharing.encInput
private abbrev O := GuardImplicationTable.encOracle
private abbrev Q := encPair C I
private abbrev S := encPair B C
private abbrev D := encPair Q C
private abbrev Prep := encPair (encPair (encPair C O) C) GS

attribute [local irreducible] ComputableInPolyTime

private theorem setup_poly : ComputableInPolyTime setup I Q :=
  ((AutarkyProfile.dedup_poly R).comp (PacketConsequences.pool_poly.comp PacketConsequences.support_poly)).prod id'

private theorem frame_poly : ComputableInPolyTime (fun p : Setup × CNF Nat => frame p.1 p.2) D I :=
  (listAppend' (fst Q C).snd'.fst' (snd Q C)).prod (fst Q C).snd'.snd'

attribute [local irreducible] learnOne GuardImplicationTable.build in
theorem additions_poly :
    ComputableInPolyTime (fun p : Setup × CNF Nat => additions p.1 p.2) D C := by
  let before := encPair (encPair C O) C
  let base := frame_poly.fst'
  let rows := (fst Q C).fst'
  let table := GuardImplicationTable.build_poly.comp base
  have pre : ComputableInPolyTime (fun p : Setup × CNF Nat =>
    ((((frame p.1 p.2).1,GuardImplicationTable.build (frame p.1 p.2).1),p.1.1),p.1.2.2))
    D Prep := ((base.prod table).prod rows).prod frame_poly.snd'
  let args := (fst Prep G).fst'.prod (snd Prep G)
  have one : ComputableInPolyTime
    (fun p : (((CNF Nat × Oracle) × CNF Nat) × List Packet) × Packet =>
      learnOne p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2) (encPair Prep G) C :=
    (PacketConsequences.learnOne_poly.comp args).of_enc_eq (fun _ => rfl)
  have scan := flatMapWithInput (f := fun (p : ((CNF Nat × Oracle) × CNF Nat) × List Packet) g =>
    learnOne p.1.1.1 p.1.1.2 p.1.2 g) (snd before GS) one
  exact (scan.comp pre).of_enc_eq (fun _ => by unfold additions; rfl)

private theorem empty_poly : ComputableInPolyTime (List.isEmpty (α := Clause Nat)) C B :=
  (decide_eq' (length_list R) (const (encOut := U) 0)).of_enc_eq
    (fun f => by cases f <;> rfl)

private theorem install_poly :
    ComputableInPolyTime (fun p : (Setup × State) × CNF Nat =>
      if p.2.isEmpty then (true,p.1.2.2) else (false,absorb p.1.1.1 p.1.2.2 p.2))
      (encPair (encPair Q S) C) S := by
  let ctx := fst (encPair Q S) C
  let add := snd (encPair Q S) C
  let old := ctx.snd'.snd'
  let merged := absorb_poly.comp (ctx.fst'.fst'.prod (old.prod add))
  exact (empty_poly.comp add).ite ((const (encOut := B) true).prod old)
    ((const (encOut := B) false).prod merged)

theorem tick_poly : ComputableInPolyTime (fun p : Setup × State => tick p.1 p.2) (encPair Q S) S := by
  let status := snd Q S
  let extra := additions_poly.comp ((fst Q S).prod status.snd')
  exact status.fst'.ite status (install_poly.comp (id'.prod extra))

private theorem state_bits (q : Setup) (n : Nat) :
    (S (stateAt q n)).length ≤ (Q q).length + 3 := by
  have rowBits := (length_encList_sublist R (round_sublist q n)).trans
    (length_le_encPair_left C I q)
  change (C (stateAt q n).2).length ≤ (Q q).length at rowBits
  calc
    (S (stateAt q n)).length = (C (stateAt q n).2).length + 3 := by
      change (encPair B C (stateAt q n)).length = _
      simp only [length_encPair,encBool_apply,List.length_singleton]
      omega
    _ ≤ (Q q).length + 3 := Nat.add_le_add_right rowBits 3

theorem closure_state_poly :
    ComputableInPolyTime (fun q : Setup => stateAt q (q.1.length+1)) Q S := by
  let fuel := unary_add' ((length_list R).comp (fst C I)) (const (encOut := U) 1)
  exact iterateWith (par := id) (step := tick) id' fuel (const (false,[])) tick_poly
    (PolyBounded.self.add (.const 3)) (fun q n _ => state_bits q n)

theorem close_poly : ComputableInPolyTime close I I :=
  (frame_poly.comp (id'.prod closure_state_poly.snd')).comp setup_poly

private theorem fits_poly : ComputableInPolyTime fits I B := by
  let thin := computableInPolyTime_all_length_le 2
  let ok := bool_and' (thin.comp (fst C C)) (thin.comp (snd C C))
  exact bool_and' (thin.comp (fst C GS)) (allWithInput (snd C GS) (ok.comp (snd I G)))

theorem run_poly : ComputableInPolyTime run I (encOption B) :=
  fits_poly.ite (PacketConsequences.finish_poly.comp close_poly) (const none)

theorem raw_poly : ComputableInPolyTime raw C (encOption B) := by
  let P := encPair C C
  let short : ComputableInPolyTime RawPacketEntry.short R B :=
    unary_le' (length_list (encPair N B)) (const 2)
  have split : ComputableInPolyTime RawPacketEntry.splitRows C P :=
    (filter short).prod (filter (bool_not.comp short))
  have emit : ComputableInPolyTime (fun p : RawPacketEntry.Parts × CNF Nat => PacketCachedChecks.extract p.1 p.2)
      (encPair P C) I := RawPacketEntry.extract_poly.of_enc_eq (fun q => by rw [PacketCachedChecks.extract_eq])
  have gate : ComputableInPolyTime (fun p : RawPacketEntry.Parts × CNF Nat =>
      if PacketCachedChecks.solve p.2 then run (PacketCachedChecks.extract p.1 p.2) else none)
      (encPair P C) (encOption B) :=
    (PacketCachedChecks.solve_poly.comp (snd P C)).ite (run_poly.comp emit) (const none)
  exact (computableInPolyTime_all_length_le 3).ite
    (gate.comp ((id'.prod RawPacketEntry.chart_poly).comp split)) (const none)

private def bitPacket (v : Nat) : Packet := ([[(v,true)]],[[(v,false)]])
private def gateOff : CNF Nat := [[(2,false)]]
private def gated : Packet :=
  ([[(2,true),(0,true)],[(2,true),(1,false)]],
   [[(2,true),(0,false)],[(2,true),(1,true)]])

private def needsAnotherRound : Problem := ([],[bitPacket 0,bitPacket 1,(gateOff,gateOff),gated])

theorem control_sat : ∃ a, Independent needsAnotherRound a := by
  refine ⟨fun v => v == 0,?_⟩
  simp [Independent,needsAnotherRound,bitPacket,gateOff,gated,Literal.eval]

def splitClause (r : Clause Nat) : Packet := ([r.take 1],[r.drop 1])

def splitSource (f : CNF Nat) : Problem := ([],f.map splitClause)

private theorem splitClause_eval (r : Clause Nat) (a : Nat → Bool) :
    ((splitClause r).1.eval a = true ∨ (splitClause r).2.eval a = true) ↔ r.eval a = true := by
  have merged : r.eval a =
      (Clause.eval a (r.take 1) || Clause.eval a (r.drop 1)) := by
    conv_lhs => rw [← List.take_append_drop 1 r]
    simp only [Clause.eval,List.any_append]
  simp only [splitClause,CNF.eval_cons,CNF.eval_nil,Bool.and_true,merged,Bool.or_eq_true]

theorem splitSource_exact (f : CNF Nat) (a : Nat → Bool) :
    Independent (splitSource f) a ↔ f.eval a = true := by
  simp only [Independent,splitSource,CNF.eval_nil,true_and,List.forall_mem_map,splitClause_eval]
  exact (CNF.eval_eq_true_iff ..).symm

private theorem splitSource_fits {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    fits (splitSource f) = true := by
  refine (PacketSharing.fits_iff ..).mpr ⟨by simp [Binary,splitSource],?_⟩
  intro p used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  have limit := width r hr
  simp [splitClause,Binary]
  omega

private theorem repair_ternary {r t : Clause Nat} (thin : r.length ≤ 2)
    (three : t.IsExactThreeDistinct) (a : Nat → Bool) :
    ∃ b, r.eval b = r.eval a ∧ t.eval b = true := by
  obtain ⟨x,y,z,rfl,xy,xz,yz⟩ := Clause.isExactThreeDistinct_iff.mp three
  have fresh : ∃ k ∈ ([x,y,z] : Clause Nat), k.1 ∉ r.map Prod.fst := by
    classical
    by_contra missed
    have covers : [x.1,y.1,z.1] ⊆ r.map Prod.fst := by
      intro v hv
      rcases (show v = x.1 ∨ v = y.1 ∨ v = z.1 by simpa using hv) with rfl | rfl | rfl
      · by_contra off
        exact missed ⟨x,by simp,off⟩
      · by_contra off
        exact missed ⟨y,by simp,off⟩
      · by_contra off
        exact missed ⟨z,by simp,off⟩
    have unique : [x.1,y.1,z.1].Nodup := by simp [xy,xz,yz]
    have count := unique.length_le_of_subset covers
    simp only [List.length_cons,List.length_nil,List.length_map] at count
    omega
  obtain ⟨k,hk,unused⟩ := fresh
  let b := Function.update a k.1 k.2
  refine ⟨b,Clause.eval_congr (fun l hl => ?_),
    (Clause.eval_eq_true_iff ..).mpr ⟨k,hk,Function.update_self ..⟩⟩
  have away : l.1 ≠ k.1 := by
    intro eq
    apply unused
    have read : l.1 ∈ r.map Prod.fst := List.mem_map_of_mem hl
    simpa only [eq] using read
  exact Function.update_of_ne away k.2 a

/-- A distinct ternary clause allows every pattern on any two visible variables. -/
theorem splitSource_no_first_learning {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    additions (setup (splitSource f)) [] = [] := by
  have width (r : Clause Nat) (hr : r ∈ f) : r.length ≤ 3 := by
    obtain ⟨x,y,z,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp (shape r hr)
    simp
  have fit : fits (frame (setup (splitSource f)) []) = true := splitSource_fits width
  by_contra nonempty
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨inCat,⟨a,_,off⟩,g,gmem,entails⟩ := (addition_spec fit).mp hr
  obtain ⟨t,used,rfl⟩ := List.mem_map.mp gmem
  obtain ⟨b,agrees,yes⟩ := repair_ternary (catalog_binary _ r inCat) (shape t used) a
  have covered := entails b rfl ((splitClause_eval t b).mpr yes)
  exact Bool.false_ne_true (off.symm.trans (agrees.symm.trans covered))

theorem splitSource_stops_without_changes {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    close (splitSource f) = splitSource f := by
  let q := setup (splitSource f)
  have halt : tick q (false,[]) = (true,[]) := by
    simp [tick,q,splitSource_no_first_learning shape]
  have flag : ((true,[]) : State).1 = true := rfl
  change frame q ((tick q)^[q.1.length+1] (false,[])).2 = splitSource f
  rw [Function.iterate_succ_apply,halt,stopped_iterate q flag]
  rfl

#print axioms addition_spec
#print axioms round_exact
#print axioms close_stops
#print axioms close_no_more
#print axioms close_count
#print axioms close_is_closed
#print axioms close_least
#print axioms run_correct
#print axioms raw_correct
#print axioms tick_poly
#print axioms closure_state_poly
#print axioms raw_poly
#print axioms control_sat
#print axioms splitSource_exact
#print axioms splitSource_stops_without_changes

#eval
  let q := setup needsAnotherRound
  let r : Clause Nat := [(0,true),(1,true)]
  ((stateAt q 1).2.contains r,(stateAt q 2).2.contains r,
    PacketConsequences.run needsAnotherRound,run needsAnotherRound)

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.PacketConsequenceClosure

import ResidualGuardedParityDelayed
import ResidualGuardedParityStreamsNative

namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encInstruction := encPair encNat (encPair encBool (encPair encBool encBool))
private abbrev encEvent := encPair encBool encInstruction
abbrev encSchedule := encList encEvent
private abbrev encNames := encList encNat
private abbrev encBits := encList encBool
abbrev encStage := encPair encEvent (encPair encNames encNames)
abbrev encStages := encList encStage
private abbrev encState := encPair encBool encBool
private abbrev encJoint := encPair encState encState
private abbrev encPacket := encPair encJoint encBits
private abbrev encPackets := encList encPacket
private abbrev encLook := encPair (encPair encNames encBits) encNat

private theorem lookup_as_find (pairs : List (Nat × Bool)) (v : Nat) :
    List.lookup v pairs = (pairs.find? (fun p => decide (p.1 = v))).map Prod.snd := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨w,b⟩
    by_cases h : w = v
    · subst w
      simp
    · have no : (v == w) = false := Bool.eq_false_iff.mpr (fun eq => h (beq_iff_eq.mp eq).symm)
      simp [List.lookup,List.find?,h,no,ih]

private theorem lookup_poly :
    ComputableInPolyTime (fun p : (List Nat × List Bool) × Nat => lookup p.1.1 p.1.2 p.2)
      encLook (encOption encBool) := by
  let cell := encPair encNat encBool
  let pair := snd encLook cell
  let v := (fst encLook cell).snd'
  let items := (zip encNat encBool).comp (fst (encPair encNames encBits) encNat)
  have found := findWithInput (test := fun (p : (List Nat × List Bool) × Nat) c => decide (c.1 = p.2))
    items (decide_eq' pair.fst' v)
  have machine := optionMapWithInput (f := fun (_ : (List Nat × List Bool) × Nat) c => c.2)
    found pair.snd'
  exact machine.of_enc_eq (fun p => by
    simp only [lookup,lookup_as_find,Function.comp_apply])

theorem step_poly :
    ComputableInPolyTime (fun p : (Event × Joint) × Bool => step p.1.1 p.1.2 p.2)
      (encPair (encPair encEvent encJoint) encBool) encJoint := by
  let before := fst (encPair encEvent encJoint) encBool
  let instr := before.fst'.snd'
  let current := before.snd'
  let bit := snd (encPair encEvent encJoint) encBool
  exact before.fst'.fst'.ite
    (current.fst'.prod (takeBit_poly.comp ((instr.prod current.snd').prod bit)))
    ((takeBit_poly.comp ((instr.prod current.fst').prod bit)).prod current.snd')

private abbrev encEmit := encPair (encPair encStage encPacket) encBool

private theorem emit_poly :
    ComputableInPolyTime (fun p : (Stage × Packet) × Bool => emit p.1.1 p.1.2 p.2)
      encEmit encPacket := by
  let args := fst (encPair encStage encPacket) encBool
  let phase := args.fst'
  let bit := snd (encPair encStage encPacket) encBool
  let event := phase.fst'
  let state := args.snd'
  let wit := fst encEmit encNat
  let v := snd encEmit encNat
  have test := decide_eq' v (event.snd'.fst'.comp wit)
  have saved := lookup_poly.comp ((((phase.snd'.fst'.prod state.snd').comp wit)).prod v)
  have val := optionGetDWithInput saved (const false)
  have values := mapWithInput
    (f := fun (p : (Stage × Packet) × Bool) w =>
      if w = p.1.1.1.2.1 then p.2 else (lookup p.1.1.2.1 p.1.2.2 w).getD false)
    phase.snd'.snd' (ite_decide test (bit.comp wit) val)
  exact (step_poly.comp ((event.prod state.fst').prod bit)).prod values

private theorem choices_poly :
    ComputableInPolyTime (fun p : Stage × Packet => choices p.1 p.2)
      (encPair encStage encPacket) encPackets := by
  let s := fst encStage encPacket
  let q := snd encStage encPacket
  let test := lookup_poly.comp ((s.snd'.fst'.prod q.snd').prod s.fst'.snd'.fst')
  let no := cons' (emit_poly.comp (id'.prod (const false)))
    (cons' (emit_poly.comp (id'.prod (const true))) (const ([] : List Packet)))
  let yes := cons' emit_poly (const ([] : List Packet))
  have machine := optionElimWithInput (body := fun (p : Stage × Packet) b => [emit p.1 p.2 b]) test no yes
  exact machine.of_enc_eq (fun p => by
    simp only [choices,Function.comp_apply]
    cases lookup p.1.2.1 p.2.2 p.1.1.2.1 <;> rfl)

private theorem advance_poly :
    ComputableInPolyTime (fun p : List Packet × Stage => advance p.2 p.1)
      (encPair encPackets encStage) encPackets := by
  let ctx := encPair encPackets encStage
  have items := flatMapWithInput (f := fun (p : List Packet × Stage) s => choices p.2 s)
    (fst encPackets encStage)
    (choices_poly.comp ((fst ctx encPacket).snd'.prod (snd ctx encPacket)))
  exact (AutarkyProfile.dedup_poly encPacket).comp items

def within (k : Nat) (p : Stage) : Bool := decide (p.2.2.length ≤ k)

private theorem within_poly (k : Nat) : ComputableInPolyTime (within k) encStage encBool := by
  let next := (snd encEvent (encPair encNames encNames)).snd'
  exact unary_le' ((length_list encNat).comp next) (const k)

def limitAdvance (k : Nat) (seen : List Packet) (p : Stage) : List Packet :=
  if within k p then advance p seen else []

private theorem limit_poly (k : Nat) :
    ComputableInPolyTime (fun p : List Packet × Stage => limitAdvance k p.1 p.2)
      (encPair encPackets encStage) encPackets :=
  ((within_poly k).comp (snd encPackets encStage)).ite advance_poly (const [])

private def Fits (k : Nat) (xs : List Packet) : Prop :=
  xs.length ≤ 16 * 2^k ∧ ∀ p ∈ xs, p.2.length ≤ k

private theorem limit_fits (k : Nat) (xs : List Packet) (p : Stage) : Fits k (limitAdvance k xs p) := by
  by_cases h : within k p = true
  · have fit : p.2.2.length ≤ k := of_decide_eq_true h
    rw [limitAdvance,ite_eq_left h]
    exact ⟨(advance_count p xs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) fit)),
      fun q hq => (packet_width_in_advance hq).trans_le fit⟩
  · simp [limitAdvance,h,Fits]

private theorem bits_len (xs : List Bool) : (encBits xs).length ≤ 4*xs.length := by
  induction xs with
  | nil => decide
  | cons b rest ih =>
    have hb : (encBool b).length = 1 := by cases b <;> decide
    simp only [encBits,encList_cons,List.length_append,length_frame,List.length_cons,hb] at ih ⊢
    omega

private theorem joint_len (s : Joint) : (encJoint s).length ≤ 30 := by
  rcases s with ⟨⟨a,b⟩,⟨c,d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem packets_len (k : Nat) (xs : List Packet) (width : ∀ p ∈ xs, p.2.length ≤ k) :
    (encPackets xs).length ≤ (128+8*k)*xs.length := by
  induction xs with
  | nil => simp [encPackets,encList_nil]
  | cons p rest ih =>
    have here := (bits_len p.2).trans (Nat.mul_le_mul_left 4 (width p List.mem_cons_self))
    have prefixBits := joint_len p.1
    have tail := ih (fun q hq => width q (List.mem_cons_of_mem _ hq))
    have headWidth : (encPacket p).length ≤ 61+4*k := by
      change (encPair encJoint encBits p).length ≤ _
      rw [length_encPair]
      omega
    simp only [encPackets,encList_cons,List.length_append,length_frame,List.length_cons,
      Nat.mul_succ] at tail ⊢
    omega

def bounded (k : Nat) (ps : List Stage) : Option Bool :=
  if ps.all (within k) then some
    ((ps.foldl (limitAdvance k) [((start,start),[])]).any (fun p => accepts p.1)) else none

private theorem loop_poly (k : Nat) :
    ComputableInPolyTime (fun ps : List Stage => ps.foldl (limitAdvance k) [((start,start),[])])
      encStages encPackets := by
  let inv (_ : List Stage) (_ : List Stage) (xs : List Packet) := Fits k xs
  have init : Fits k [((start,start),[])] := by
    have h : 0 < 2^k := Nat.pow_pos (by decide)
    constructor
    · simp only [List.length_cons,List.length_nil,Nat.zero_add]
      omega
    · simp
  have machine := foldl_spec (step := limitAdvance k) (id' (encIn := encStages))
    (const ([((start,start),[])] : List Packet)) (limit_poly k) inv
    (fun _ => init) (fun _ _ cur p _ _ => limit_fits k cur p)
    (PolyBounded.const ((128+8*k)*(16*2^k)))
    (fun _ _ xs _ h => (packets_len k xs h.2).trans (Nat.mul_le_mul_left _ h.1))
  exact machine.1

theorem bounded_poly (k : Nat) : ComputableInPolyTime (bounded k) encStages (encOption encBool) := by
  let s := (snd encStages encPacket).fst'
  have test : ComputableInPolyTime (fun p : List Stage × Packet => accepts p.2.1)
      (encPair encStages encPacket) encBool := bool_and' s.fst'.fst' s.snd'.fst'
  have result := (optionSome encBool).comp
    (anyWithInput (test := fun (_ : List Stage) p => accepts p.1) (loop_poly k) test)
  have guard := allWithInput (test := fun (_ : List Stage) p => within k p)
    (id' (encIn := encStages)) ((within_poly k).comp (snd encStages encStage))
  exact guard.ite result (const none)

private theorem fold_within {k : Nat} {ps : List Stage} (ok : ps.all (within k) = true) (cur : List Packet) :
    ps.foldl (limitAdvance k) cur = ps.foldl (fun q p => advance p q) cur := by
  induction ps generalizing cur with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨small,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [List.all_cons] using ok)
    simp only [List.foldl_cons,limitAdvance,ite_eq_left small]
    exact ih tail _

theorem bounded_exact (k : Nat) (schedule : List Event)
    (small : (stages [] schedule).all (within k) = true) :
    bounded k (stages [] schedule) = some (solve schedule) := by
  rw [bounded,ite_eq_left small,fold_within small,solve,reached]

private def stageAt (p : List Event × Nat) : Stage :=
  stage (p.1.take p.2) (p.1.getD p.2 (false,0,false,false,false)) (p.1.drop (p.2+1))

def annotate (s : List Event) : List Stage := (List.range s.length).map fun i => stageAt (s,i)

theorem annotate_eq (s : List Event) : annotate s = stages [] s := by
  apply List.ext_getElem
  · simp [annotate,stages_length]
  · intro i hi hj
    rw [stages_at [] s i (by simpa [stages_length] using hj)]
    simp only [annotate,List.getElem_map,List.getElem_range,stageAt,List.nil_append]
    have bound : i < s.length := by simpa [stages_length] using hj
    rw [List.getD_eq_getElem _ _ bound]

private theorem names_poly : ComputableInPolyTime names encSchedule encNames :=
  map (snd encBool encInstruction).fst'

private theorem pending_poly :
    ComputableInPolyTime (fun p : List Event × List Event => pending p.1 p.2)
      (encPair encSchedule encSchedule) encNames := by
  let ctx := encPair encSchedule encSchedule
  let left := names_poly.comp (fst encSchedule encSchedule)
  let right := names_poly.comp (snd encSchedule encSchedule)
  let found := contains (right.comp (fst ctx encNat)) (snd ctx encNat)
  exact filterWithInput ((AutarkyProfile.dedup_poly encNat).comp left) found

private theorem stageAt_poly :
    ComputableInPolyTime stageAt (encPair encSchedule encUnary) encStage := by
  let xs := fst encSchedule encUnary
  let atIdx := snd encSchedule encUnary
  let after := unary_succ.comp atIdx
  let prior := listTakeWithInput xs atIdx
  let rest := listDropWithInput xs after
  let current := listGetDWithInput xs atIdx (false,0,false,false,false)
  let prefixNext := listAppend' prior (cons' current (const ([] : List Event)))
  exact current.prod ((pending_poly.comp (prior.prod (cons' current rest))).prod
    (pending_poly.comp (prefixNext.prod rest)))

theorem annotate_poly : ComputableInPolyTime annotate encSchedule encStages := by
  have indices := unary_range' (length_list encEvent)
  exact mapWithInput (f := fun (s : List Event) i => stageAt (s,i)) indices stageAt_poly

def checkSchedule (k : Nat) (s : List Event) : Option Bool := bounded k (annotate s)

theorem checkSchedule_poly (k : Nat) :
    ComputableInPolyTime (checkSchedule k) encSchedule (encOption encBool) :=
  (bounded_poly k).comp annotate_poly

theorem checkSchedule_exact (k : Nat) (s : List Event)
    (bound : ∀ pre post, pre++post = s → (pending pre post).length ≤ k) :
    checkSchedule k s = some (solve s) := by
  rw [checkSchedule,annotate_eq]
  apply bounded_exact
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  have h : i < s.length := by simpa [stages_length] using hi
  rw [stages_at [] s i h]
  apply decide_eq_true
  change (pending (s.take i ++ [s[i]]) (s.drop (i+1))).length ≤ k
  rw [← List.take_succ_eq_append_getElem h]
  exact bound _ _ (List.take_append_drop _ _)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.bounded_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.bounded_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.checkSchedule_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.checkSchedule_exact

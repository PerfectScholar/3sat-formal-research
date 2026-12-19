import ResidualCommonBoundaryPacketConsequenceClosure

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.PacketPairConsequences

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open PacketSharing (Packet Binary Independent fits)
open PacketConsequences (Oracle Entails learnOne)

set_option maxHeartbeats 1500000

abbrev Problem := PacketSharing.Input

def Pays (g : Packet) (a : Nat → Bool) : Prop := g.1.eval a = true ∨ g.2.eval a = true

def multiply (g : CNF Nat) (h : Packet) : Packet := (g ++ h.1,g ++ h.2)

def learnPair (b : CNF Nat) (o : Oracle) (rows : CNF Nat) (g h : Packet) : CNF Nat :=
  let first := learnOne b o rows (multiply g.1 h)
  if first.isEmpty then [] else learnOne b o first (multiply g.2 h)

def learned (p : Problem) : CNF Nat :=
  let o := GuardImplicationTable.build p.1
  let rows := PacketConsequences.pool (PacketConsequences.support p)
  (p.2.flatMap fun g => p.2.flatMap (learnPair p.1 o rows g)).dedup

def tighten (p : Problem) : Problem := (p.1 ++ learned p,p.2)

def JointEntails (b : CNF Nat) (g h : Packet) (r : Clause Nat) : Prop :=
  ∀ a, b.eval a = true → Pays g a → Pays h a → r.eval a = true

private theorem binary_append {l r : CNF Nat} (hl : Binary l) (hr : Binary r) : Binary (l ++ r) :=
  fun c hc => (List.mem_append.mp hc).elim (hl c) (hr c)

theorem multiply_eval (g : CNF Nat) (h : Packet) (a : Nat → Bool) :
    Pays (multiply g h) a ↔ g.eval a = true ∧ Pays h a := by
  simp only [Pays,multiply,CNF.eval_append,Bool.and_eq_true]
  tauto

private theorem learnOne_mem {b rows : CNF Nat} {g : Packet} {r : Clause Nat}
    (hb : Binary b) (hg : Binary g.1 ∧ Binary g.2) :
    r ∈ learnOne b (GuardImplicationTable.build b) rows g ↔
      r ∈ rows ∧ (∃ a, b.eval a = true ∧ r.eval a = false) ∧ Entails b g r := by
  exact List.mem_filter.trans (and_congr_right fun _ =>
    PacketConsequences.consequence_exact hb hg.1 hg.2 r)

theorem learnPair_mem {b rows : CNF Nat} {g h : Packet} {r : Clause Nat}
    (hb : Binary b) (hg : Binary g.1 ∧ Binary g.2) (hh : Binary h.1 ∧ Binary h.2) :
    r ∈ learnPair b (GuardImplicationTable.build b) rows g h ↔
      r ∈ rows ∧ (∃ a, b.eval a = true ∧ r.eval a = false) ∧ JointEntails b g h r := by
  have left : Binary (multiply g.1 h).1 ∧ Binary (multiply g.1 h).2 :=
    ⟨binary_append hg.1 hh.1,binary_append hg.1 hh.2⟩
  have right : Binary (multiply g.2 h).1 ∧ Binary (multiply g.2 h).2 :=
    ⟨binary_append hg.2 hh.1,binary_append hg.2 hh.2⟩
  let first := learnOne b (GuardImplicationTable.build b) rows (multiply g.1 h)
  have stage : r ∈ first ↔
      r ∈ rows ∧ (∃ a, b.eval a = true ∧ r.eval a = false) ∧ Entails b (multiply g.1 h) r :=
    learnOne_mem hb left
  change (r ∈ if first.isEmpty then [] else learnOne b (GuardImplicationTable.build b) first
    (multiply g.2 h)) ↔ _
  constructor
  · intro used
    have passed : r ∈ learnOne b (GuardImplicationTable.build b) first (multiply g.2 h) := by
      by_cases empty : first.isEmpty = true
      · simp [empty] at used
      · simpa [empty] using used
    obtain ⟨winner,_,onlyRight⟩ := (learnOne_mem hb right).mp passed
    obtain ⟨inRows,new,onlyLeft⟩ := stage.mp winner
    refine ⟨inRows,new,fun a model payG payH => ?_⟩
    exact payG.elim
      (fun paid => onlyLeft a model ((multiply_eval ..).mpr ⟨paid,payH⟩))
      (fun paid => onlyRight a model ((multiply_eval ..).mpr ⟨paid,payH⟩))
  · rintro ⟨inRows,new,together⟩
    have bothL : Entails b (multiply g.1 h) r := by
      intro a model paid
      obtain ⟨x,y⟩ := (multiply_eval ..).mp paid
      exact together a model (.inl x) y
    have bothR : Entails b (multiply g.2 h) r := by
      intro a model paid
      obtain ⟨x,y⟩ := (multiply_eval ..).mp paid
      exact together a model (.inr x) y
    have seen := stage.mpr ⟨inRows,new,bothL⟩
    have no : first.isEmpty ≠ true := fun empty =>
      List.not_mem_nil ((List.isEmpty_iff.mp empty) ▸ seen)
    rw [ite_eq_right no]
    exact (learnOne_mem hb right).mpr ⟨seen,new,bothR⟩

theorem learned_mem {p : Problem} (small : fits p = true) {r : Clause Nat} :
    r ∈ learned p ↔ r ∈ PacketConsequences.pool (PacketConsequences.support p) ∧
      (∃ a, p.1.eval a = true ∧ r.eval a = false) ∧
      ∃ g ∈ p.2, ∃ h ∈ p.2, JointEntails p.1 g h r := by
  obtain ⟨base,packets⟩ := (PacketSharing.fits_iff ..).mp small
  simp only [learned,List.mem_dedup,List.mem_flatMap]
  constructor
  · rintro ⟨g,used,h,seen,which⟩
    obtain ⟨inside,fresh,trueOn⟩ := (learnPair_mem base (packets g used) (packets h seen)).mp which
    exact ⟨inside,fresh,g,used,h,seen,trueOn⟩
  · rintro ⟨inside,fresh,g,used,h,seen,trueOn⟩
    exact ⟨g,used,h,seen,(learnPair_mem base (packets g used) (packets h seen)).mpr
      ⟨inside,fresh,trueOn⟩⟩

theorem learned_count {p : Problem} (small : fits p = true) :
    (learned p).length ≤ 1 + 2 * (PacketConsequences.support p).length +
      4 * (PacketConsequences.support p).length^2 := by
  rw [← BinaryCoreSummary.catalog_length]
  apply (List.nodup_dedup _).length_le_of_subset
  exact fun _ used => ((learned_mem small).mp used).1

theorem includes_single {p : Problem} (small : fits p = true) :
    PacketConsequences.learned p ⊆ learned p := by
  obtain ⟨base,groups⟩ := (PacketSharing.fits_iff ..).mp small
  intro r used
  obtain ⟨g,seen,granted⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  obtain ⟨rows,new,single⟩ := (learnOne_mem base (groups g seen)).mp granted
  exact (learned_mem small).mpr ⟨rows,new,g,seen,g,seen,fun a model paid _ => single a model paid⟩

theorem tighten_fits {p : Problem} (small : fits p = true) : fits (tighten p) = true := by
  obtain ⟨base,groups⟩ := (PacketSharing.fits_iff ..).mp small
  have extra : Binary (learned p) := fun r hr =>
    PacketConsequences.pool_width _ r ((learned_mem small).mp hr).1
  exact (PacketSharing.fits_iff ..).mpr ⟨binary_append base extra,groups⟩

theorem tighten_exact {p : Problem} (small : fits p = true) (a : Nat → Bool) :
    Independent (tighten p) a ↔ Independent p a := by
  constructor
  · rintro ⟨model,all⟩
    have base : p.1.eval a = true ∧ (learned p).eval a = true := by
      simpa only [tighten,CNF.eval_append,Bool.and_eq_true] using model
    exact ⟨base.1,all⟩
  · rintro ⟨base,all⟩
    refine ⟨?_,all⟩
    simp only [tighten,CNF.eval_append,Bool.and_eq_true]
    refine ⟨base,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨_,_,g,hg,h,hh,entails⟩ := (learned_mem small).mp hr
    exact entails a base (all g hg) (all h hh)

def BinaryPairCover (p : Problem) : Prop :=
  ∀ g ∈ p.2, ∃ h ∈ p.2, ∃ f : CNF Nat, Binary f ∧
    (∀ r ∈ f, ∀ l ∈ r, l.1 ∈ PacketConsequences.support p) ∧
    ∀ a, p.1.eval a = true → (f.eval a = true ↔ Pays g a ∧ Pays h a)

theorem include_individually_binary {p : Problem} (given : PacketConsequences.IndividuallyBinary p) :
    BinaryPairCover p := by
  intro g used
  obtain ⟨f,thin,scope,same⟩ := given g used
  refine ⟨g,used,f,thin,scope,fun a model => ?_⟩
  exact (same a model).trans ⟨fun z => ⟨z,z⟩,And.left⟩

theorem tightened_cover_exact {p : Problem} (small : fits p = true)
    (cover : BinaryPairCover p) (a : Nat → Bool) :
    (tighten p).1.eval a = true ↔ Independent p a := by
  refine ⟨?_,fun h => ((tighten_exact small a).mpr h).1⟩
  intro frame
  have both : p.1.eval a = true ∧ (learned p).eval a = true := by
    simpa only [tighten,CNF.eval_append,Bool.and_eq_true] using frame
  refine ⟨both.1,fun g hg => ?_⟩
  obtain ⟨h,hh,f,thin,scope,rep⟩ := cover g hg
  have all : f.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    by_contra off
    have granted : JointEntails p.1 g h r := fun b base pg ph =>
      (CNF.eval_eq_true_iff ..).mp ((rep b base).mpr ⟨pg,ph⟩) r used
    have row := (learned_mem small).mpr
      ⟨PacketConsequences.pool_covers (thin r used) (scope r used),
        ⟨a,both.1,Bool.eq_false_iff.mpr off⟩,g,hg,h,hh,granted⟩
    exact off ((CNF.eval_eq_true_iff ..).mp both.2 r row)
  exact ((rep a both.1).mp all).1

def run (p : Problem) : Option Bool :=
  if fits p then
    (PacketConsequenceClosure.run (tighten p)).orElse fun _ => PacketConsequenceClosure.run p
  else none

theorem run_correct {p : Problem} {result : Bool} (out : run p = some result) :
    result = true ↔ ∃ a, Independent p a := by
  unfold run at out
  split at out
  · rename_i small
    cases hit : PacketConsequenceClosure.run (tighten p) with
    | none =>
      exact PacketConsequenceClosure.run_correct (by simpa [hit] using out)
    | some val =>
      have eq : val = result := by simpa [hit] using out
      subst result
      exact (PacketConsequenceClosure.run_correct hit).trans (exists_congr (tighten_exact small))
  · contradiction

theorem retains_prior {p : Problem} {b : Bool} (hit : PacketConsequenceClosure.run p = some b) :
    run p = some b := by
  have small : fits p = true := by
    by_contra no
    simp [PacketConsequenceClosure.run,no] at hit
  cases current : PacketConsequenceClosure.run (tighten p) with
  | none => simp [run,small,current,hit]
  | some val =>
    have agrees : val = b := Bool.eq_iff_iff.mpr
      ((run_correct (show run p = some val by simp [run,small,current])).trans
        (PacketConsequenceClosure.run_correct hit).symm)
    simp [run,small,current,agrees]

theorem decides_binary_pair_cover {p : Problem} (small : fits p = true) (cover : BinaryPairCover p) :
    ∃ result, run p = some result := by
  let q := tighten p
  let closed := PacketConsequenceClosure.close q
  let ts := TwoSAT.chosenLiterals closed.1
  have inside (a : Nat → Bool) (uses : closed.1.eval a = true) : Independent closed a := by
    have paid : (q.1 ++ (PacketConsequenceClosure.stateAt (PacketConsequenceClosure.setup q)
        ((PacketConsequenceClosure.setup q).1.length+1)).2).eval a = true := uses
    have kept : q.1.eval a = true :=
      (Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using paid)).1
    exact (PacketConsequenceClosure.close_exact (tighten_fits small) a).mpr
      ((tighten_exact small a).mpr ((tightened_cover_exact small cover a).mp kept))
  have gate : PacketConsequenceClosure.run q = PacketConsequences.finish closed := by
    simp only [PacketConsequenceClosure.run,tighten_fits small,ite_true,closed,q]
  have out : ∃ ans, PacketConsequences.finish closed = some ans := by
    by_cases yes : PacketCachedChecks.holds ts closed.1 = true
    · have model := inside (fun v => ts.contains (v,true)) yes
      have all : PacketConsequences.pays ts closed = true :=
        List.all_eq_true.mpr (fun g used => Bool.or_eq_true_iff.mpr (model.2 g used))
      refine ⟨true,?_⟩
      change (if PacketCachedChecks.holds ts closed.1 then
        if PacketConsequences.pays ts closed then some true else PacketCachedChecks.run closed
        else some false) = _
      simp [yes,all]
    · refine ⟨false,?_⟩
      change (if PacketCachedChecks.holds ts closed.1 then
        if PacketConsequences.pays ts closed then some true else PacketCachedChecks.run closed
        else some false) = _
      simp [yes]
  obtain ⟨ans,done⟩ := out
  exact ⟨ans,by simp [run,small,show PacketConsequenceClosure.run (tighten p) = some ans from gate.trans done]⟩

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
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev G := encPair C C
private abbrev GS := encList G
private abbrev I := PacketSharing.encInput
private abbrev O := GuardImplicationTable.encOracle
private abbrev Frame := encPair (encPair C O) C
private abbrev Both := encPair G G
private abbrev Query := encPair Frame Both
private abbrev Batch := encPair Frame GS
private abbrev Outer := encPair Batch G

attribute [local irreducible] ComputableInPolyTime

private theorem multiply_poly :
    ComputableInPolyTime (fun p : CNF Nat × Packet => multiply p.1 p.2) (encPair C G) G := by
  let g := fst C G
  let h := snd C G
  exact (listAppend' g h.fst').prod (listAppend' g h.snd')

private theorem noRows_poly : ComputableInPolyTime (List.isEmpty (α := Clause Nat)) C B :=
  (decide_eq' (length_list R) (const (encOut := U) 0)).of_enc_eq
    (fun f => by cases f <;> rfl)

attribute [local irreducible] learnOne multiply in
theorem learnPair_poly :
    ComputableInPolyTime (fun p : ((CNF Nat × Oracle) × CNF Nat) × (Packet × Packet) =>
      learnPair p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) Query C := by
  let src := fst Frame Both
  let packet := snd Frame Both
  let firstPacket := multiply_poly.comp (packet.fst'.fst'.prod packet.snd')
  let afterPacket := multiply_poly.comp (packet.fst'.snd'.prod packet.snd')
  have first : ComputableInPolyTime (fun p : ((CNF Nat × Oracle) × CNF Nat) × (Packet × Packet) =>
      learnOne p.1.1.1 p.1.1.2 p.1.2 (multiply p.2.1.1 p.2.2)) Query C :=
    (PacketConsequences.learnOne_poly.comp (src.prod firstPacket)).of_enc_eq (fun _ => rfl)
  let E := encPair Query C
  let saved := snd Query C
  let current := (fst Query C).fst'.fst'.prod saved
  have next : ComputableInPolyTime
      (fun p : (((CNF Nat × Oracle) × CNF Nat) × (Packet × Packet)) × CNF Nat =>
        learnOne p.1.1.1.1 p.1.1.1.2 p.2 (multiply p.1.2.1.2 p.1.2.2)) E C :=
    (PacketConsequences.learnOne_poly.comp (current.prod (afterPacket.comp (fst Query C)))).of_enc_eq
      (fun _ => rfl)
  exact (((noRows_poly.comp saved).ite (const []) next).comp (id'.prod first)).of_enc_eq
    (fun _ => by unfold learnPair; rfl)

attribute [local irreducible] learnPair GuardImplicationTable.build in
theorem learned_poly : ComputableInPolyTime learned I C := by
  let base := fst C GS
  let table := GuardImplicationTable.build_poly.comp base
  let rows := PacketConsequences.pool_poly.comp PacketConsequences.support_poly
  let frame := ((base.prod table).prod rows).prod (snd C GS)
  let ctx := fst Outer G
  let args := ctx.fst'.fst'.prod (ctx.snd'.prod (snd Outer G))
  have applyPair : ComputableInPolyTime
      (fun q : ((((CNF Nat × Oracle) × CNF Nat) × List Packet) × Packet) × Packet =>
        learnPair q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2)
      (encPair Outer G) C :=
    (learnPair_poly.comp args).of_enc_eq (fun _ => rfl)
  have inner := flatMapWithInput
    (f := fun (q : (((CNF Nat × Oracle) × CNF Nat) × List Packet) × Packet) h =>
      learnPair q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 h) (fst Batch G).snd' applyPair
  have outer := flatMapWithInput
    (f := fun (q : ((CNF Nat × Oracle) × CNF Nat) × List Packet) g =>
      q.2.flatMap (learnPair q.1.1.1 q.1.1.2 q.1.2 g)) (snd Frame GS) inner
  exact ((AutarkyProfile.dedup_poly R).comp (outer.comp frame)).of_enc_eq (fun _ => by unfold learned; rfl)

theorem tighten_poly : ComputableInPolyTime tighten I I :=
  (listAppend' (fst C GS) learned_poly).prod (snd C GS)

private theorem fits_poly : ComputableInPolyTime fits I B := by
  let thin := computableInPolyTime_all_length_le 2
  let ok := bool_and' (thin.comp (fst C C)) (thin.comp (snd C C))
  exact bool_and' (thin.comp (fst C GS)) (allWithInput (snd C GS) (ok.comp (snd I G)))

theorem run_poly : ComputableInPolyTime run I (encOption B) := by
  let first := PacketConsequenceClosure.run_poly.comp tighten_poly
  let second := PacketConsequenceClosure.run_poly
  let keep := (optionSome B).comp (snd I B)
  have tryBoth := optionElimWithInput (body := fun (_ : Problem) b => some b) first second keep
  have next : ComputableInPolyTime (fun p =>
      (PacketConsequenceClosure.run (tighten p)).orElse fun _ => PacketConsequenceClosure.run p)
      I (encOption B) := tryBoth.of_enc_eq (fun p => by
        dsimp only [Function.comp_def]
        cases PacketConsequenceClosure.run (tighten p) <;> rfl)
  exact fits_poly.ite next (const none)

theorem raw_poly : ComputableInPolyTime raw C (encOption B) := by
  let P := encPair C C
  let short : ComputableInPolyTime RawPacketEntry.short R B := unary_le' (length_list L) (const 2)
  have split : ComputableInPolyTime RawPacketEntry.splitRows C P :=
    (filter short).prod (filter (bool_not.comp short))
  have emit : ComputableInPolyTime (fun p : RawPacketEntry.Parts × CNF Nat => PacketCachedChecks.extract p.1 p.2)
      (encPair P C) I := RawPacketEntry.extract_poly.of_enc_eq
        (fun q => by rw [PacketCachedChecks.extract_eq])
  have gate : ComputableInPolyTime (fun p : RawPacketEntry.Parts × CNF Nat =>
      if PacketCachedChecks.solve p.2 then run (PacketCachedChecks.extract p.1 p.2) else none)
      (encPair P C) (encOption B) :=
    (PacketCachedChecks.solve_poly.comp (snd P C)).ite (run_poly.comp emit) (const none)
  exact (computableInPolyTime_all_length_le 3).ite
    (gate.comp ((id'.prod RawPacketEntry.chart_poly).comp split)) (const none)

private def cube : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(1,true),(0,false),(2,false)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,false),(2,false)],[(0,false),(1,true),(2,true)],
   [(0,false),(1,false),(2,true)],[(0,false),(1,false),(2,false)]]

private def cubeInput : Problem := PacketConsequenceClosure.splitSource cube

private theorem cube_unsat : ¬ cube.Satisfiable := by
  rintro ⟨a,model⟩
  let blocked : Clause Nat := if a 0 && !a 1 && a 2 then [(1,true),(0,false),(2,false)]
    else [(0,!a 0),(1,!a 1),(2,!a 2)]
  have present : blocked ∈ cube := by
    cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;> simp [blocked,cube,x,y,z]
  have yes := (CNF.eval_eq_true_iff ..).mp model blocked present
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp [blocked,Literal.eval,x,y,z] at yes

private theorem cube_no_model : ¬ ∃ a, Independent cubeInput a := by
  rintro ⟨a,yes⟩
  exact cube_unsat ⟨a,(PacketConsequenceClosure.splitSource_exact cube a).mp yes⟩

private theorem cube_local_chart_fails : TwoSAT.solve (PacketOrientation.chart cubeInput) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨w,ok⟩ := (PacketOrientation.chart_solve_iff cubeInput).mp yes
  have fit : fits cubeInput = true := by decide
  let g : Packet := ([[(0,true)]],[[(1,true),(2,true)]])
  let h : Packet := ([[(1,true)]],[[(0,false),(2,false)]])
  have iSeen : (0 : Nat) ∈ PacketOrientation.indices cubeInput := by decide
  have jSeen : (1 : Nat) ∈ PacketOrientation.indices cubeInput := by decide
  have gMem : PacketOrientation.orient g (w 0) ∈ (PacketOrientation.shifted cubeInput w).2 :=
    List.mem_map_of_mem iSeen
  have hMem : PacketOrientation.orient h (w 1) ∈ (PacketOrientation.shifted cubeInput w).2 :=
    List.mem_map_of_mem jSeen
  have scan := (PacketSharing.compatible_iff (PacketOrientation.shifted_fits fit w)).mp ok
  have frame : (PacketOrientation.shifted cubeInput w).1 = ([] : CNF Nat) := rfl
  let offThenOn : Nat → Bool := fun v => v == 0
  let onThenOn : Nat → Bool := fun v => v == 2
  cases wg : w 0 <;> cases wh : w 1
  · apply scan _ hMem _ gMem offThenOn
    simp [PacketSharing.Disagreement,PacketOrientation.orient,offThenOn,g,h,wg,wh,Literal.eval,frame]
  · apply scan _ gMem _ hMem onThenOn
    simp [PacketSharing.Disagreement,PacketOrientation.orient,onThenOn,g,h,wg,wh,Literal.eval,frame]
  · apply scan _ hMem _ gMem onThenOn
    simp [PacketSharing.Disagreement,PacketOrientation.orient,onThenOn,g,h,wg,wh,Literal.eval,frame]
  · apply scan _ gMem _ hMem offThenOn
    simp [PacketSharing.Disagreement,PacketOrientation.orient,offThenOn,g,h,wg,wh,Literal.eval,frame]

theorem cube_prior_undecided : PacketConsequenceClosure.run cubeInput = none := by
  have shape : cube.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp rfl
  have fit : fits cubeInput = true := by decide
  have kept : PacketConsequenceClosure.close cubeInput = cubeInput :=
    PacketConsequenceClosure.splitSource_stops_without_changes shape
  have rejected : PacketCachedChecks.solve (PacketCachedChecks.chart cubeInput) = false := by
    rw [PacketCachedChecks.solve_eq,PacketCachedChecks.chart_eq fit]
    exact cube_local_chart_fails
  have noPanel : PacketCachedChecks.panelSat cubeInput = false := by
    rw [PacketCachedChecks.panelSat_eq]
    apply Bool.eq_false_iff.mpr
    intro paid
    obtain ⟨a,shared⟩ := (PacketSharing.panelSat_iff fit).mp paid
    exact cube_no_model ⟨a,PacketSharing.shared_sound shared⟩
  have start : PacketCachedChecks.holds (TwoSAT.chosenLiterals cubeInput.1) cubeInput.1 = true := rfl
  have check : PacketConsequences.pays (TwoSAT.chosenLiterals cubeInput.1) cubeInput = false := by decide
  simp [PacketConsequenceClosure.run,fit,kept,PacketConsequences.finish,start,check,
    PacketCachedChecks.run,rejected,noPanel]

#print axioms learnPair_mem
#print axioms learned_mem
#print axioms learned_count
#print axioms includes_single
#print axioms tighten_exact
#print axioms tightened_cover_exact
#print axioms decides_binary_pair_cover
#print axioms retains_prior
#print axioms raw_correct
#print axioms learned_poly
#print axioms raw_poly
#print axioms cube_unsat
#print axioms cube_prior_undecided

#eval run cubeInput

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.PacketPairConsequences

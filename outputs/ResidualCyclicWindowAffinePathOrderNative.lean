import ResidualCyclicWindowAffinePathOrderSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PathOrder

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open TwoTerminal (Names)

set_option maxHeartbeats 1600000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev F := encCNF
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev O := encOption B
private abbrev A := encPair K G
private abbrev As := encList A
private abbrev P := encPair (encPair K K) G
private abbrev Ps := encList P
private abbrev W := encPair Ks Ks

attribute [local irreducible] Marginal.layout Marginal.projectTo in
theorem charts_poly : ComputableInPolyTime charts S As := by
  let g := snd S K
  let source := (fst S K).fst'
  let one := g.prod (Marginal.projectTo_poly.comp (source.prod g))
  exact mapWithInput (f := fun (s : State) g => (g,Marginal.projectTo s.1 g))
    Marginal.layout_poly one

attribute [local irreducible] Marginal.projectTo AffineRelativeBasis.select in
theorem packet_poly :
    ComputableInPolyTime (fun p : Rows × (Chart × Chart) => packet p.1 p.2.1 p.2.2)
      (encPair G (encPair A A)) P := by
  let p := snd G (encPair A A)
  let locals := listAppend' p.fst'.snd' p.snd'.snd'
  let both := listAppend' p.fst'.fst' p.snd'.fst'
  let joint := Marginal.projectTo_poly.comp ((fst G (encPair A A)).prod both)
  exact (p.fst'.fst'.prod p.snd'.fst').prod (AffineRelativeBasis.select_poly.comp (locals.prod joint))

attribute [local irreducible] packet in
theorem packets_poly :
    ComputableInPolyTime (fun p : Rows × List Chart => packets p.1 p.2) (encPair G As) Ps := by
  let base := encPair G As
  let tagged := encPair A U
  let input := encPair base tagged
  let job := fst base tagged
  let c := snd base tagged
  let later := listDropWithInput job.snd' (unary_add' c.snd' (const 1))
  let frame := fst input A
  let h := snd input A
  let one := packet_poly.comp (frame.fst'.fst'.prod (frame.snd'.fst'.prod h))
  let group := mapWithInput (f := fun (p : (Rows × List Chart) × (Chart × Nat)) h =>
    packet p.1.1 p.2.1 h) later one
  unfold packets
  exact flatMapWithInput (f := fun (p : Rows × List Chart) (c,i) =>
    (p.2.drop (i+1)).map (packet p.1 c)) ((zipIdx A).comp (snd G As)) group

attribute [local irreducible] packets in
theorem links_poly :
    ComputableInPolyTime (fun p : Rows × List Chart => links p.1 p.2) (encPair G As) Ps :=
  (filter (bool_not.comp ((listIsEmpty' E).comp (snd (encPair K K) G)))).comp packets_poly

theorem reconstruction_poly :
    ComputableInPolyTime (fun p : List Chart × List Packet => reconstruction p.1 p.2)
      (encPair As Ps) G := by
  let one := flatMapWithInput (f := fun (_ : List Chart) c => c.2) id' (snd As A).snd'
  let two := flatMapWithInput (f := fun (_ : List Packet) p => p.2) id' (snd Ps P).snd'
  exact listAppend' (one.comp (fst As Ps)) (two.comp (snd As Ps))

theorem covers_poly :
    ComputableInPolyTime (fun p : Rows × Rows => covers p.1 p.2) (encPair G G) B := by
  let a := fst (encPair G G) E
  let e := snd (encPair G G) E
  let test := AffineWidthTwo.implies_poly.comp (a.snd'.prod e)
  exact allWithInput (test := fun (p : Rows × Rows) e => AffineWidthTwo.implies (p.2,e)) (fst G G) test

theorem adjacent_poly :
    ComputableInPolyTime (fun p : List Packet × (Names × Names) => adjacent p.1 p.2.1 p.2.2)
      (encPair Ps (encPair K K)) B := by
  let arg := encPair Ps (encPair K K)
  let ab := (fst arg P).snd'
  let pair := (snd arg P).fst'
  let direct := bool_and' (beq pair.fst' ab.fst') (beq pair.snd' ab.snd')
  let swapped := bool_and' (beq pair.fst' ab.snd') (beq pair.snd' ab.fst')
  exact anyWithInput (test := fun (p : List Packet × (Names × Names)) e =>
    ((e.1.1 == p.2.1) && (e.1.2 == p.2.2)) || ((e.1.1 == p.2.2) && (e.1.2 == p.2.1)))
    (fst Ps (encPair K K)) (bool_or' direct swapped)

attribute [local irreducible] adjacent in
theorem choose_poly :
    ComputableInPolyTime (fun p : List Packet × Walk => choose p.1 p.2) (encPair Ps W) (encOption K) := by
  let arg := encPair Ps W
  let free := (snd Ps W).fst'
  let left := fst arg K
  let g := snd arg K
  let last := (headD (encA := K) (encL := Ks) []).comp (left.snd'.snd')
  let next := adjacent_poly.comp (left.fst'.prod (last.prod g))
  let first := findWithInput (test := fun (p : List Packet × Walk) g =>
    adjacent p.1 (p.2.2.headD []) g) free next
  let here := fst (encPair arg K) K
  let there := snd (encPair arg K) K
  let links := here.fst'.fst'
  let adj := adjacent_poly.comp (links.prod (here.snd'.prod there))
  let neighbors := filterWithInput (test := fun (p : (List Packet × Walk) × Names) h =>
    adjacent p.1.1 p.2 h) left.snd'.fst' adj
  let low := unary_le' ((length_list K).comp neighbors) (const 1)
  let root := findWithInput (test := fun (p : List Packet × Walk) g =>
    decide ((p.2.1.filter (adjacent p.1 g)).length ≤ 1)) free low
  let out := optionElimWithInput (body := fun (_ : List Packet × Walk) g => some g)
    first root ((optionSome K).comp (snd arg K))
  exact out.of_enc_eq (fun p => by
    dsimp only [choose]
    cases p.2.1.find? (fun g => adjacent p.1 (p.2.2.headD []) g) <;> rfl)

attribute [local irreducible] choose in
theorem peel_poly :
    ComputableInPolyTime (fun p : List Packet × Walk => peel p.1 p.2) (encPair Ps W) W := by
  let arg := encPair Ps W
  let input := encPair arg K
  let base := fst arg K
  let g := snd arg K
  let keep := bool_not.comp (beq (snd input K) (fst input K).snd')
  let rest := filterWithInput (test := fun (p : (List Packet × Walk) × Names) h =>
    h != p.2) base.snd'.fst' keep
  let update := rest.prod (cons' g base.snd'.snd')
  let out := optionElimWithInput (body := fun (p : List Packet × Walk) g =>
    (p.2.1.filter (· != g),g :: p.2.2)) choose_poly (snd Ps W) update
  exact out.of_enc_eq (fun p => by unfold peel; cases choose p.1 p.2 <;> rfl)

private theorem frame_loss {gs : Blocks} {g : Names} (chosen : g ∈ gs) :
    (Ks (gs.filter (· != g))).length + (2 * (K g).length + 1) ≤ (Ks gs).length := by
  change ((encList K) (gs.filter (· != g))).length + (2 * (K g).length + 1) ≤ ((encList K) gs).length
  induction gs with
  | nil => exact (List.not_mem_nil chosen).elim
  | cons a gs ih =>
    by_cases eq : a = g
    · subst a
      have small : ((encList K) (gs.filter (fun x => x != g))).length ≤ ((encList K) gs).length :=
        length_encList_sublist K List.filter_sublist
      simp only [List.filter_cons,bne_self_eq_false,Bool.false_eq_true,ite_false,
        encList_cons,List.length_append,length_frame]
      omega
    · have use : g ∈ gs := (List.mem_cons.mp chosen).resolve_left (Ne.symm eq)
      have bound := ih use
      have keep : a != g := bne_iff_ne.mpr eq
      simp only [List.filter_cons,keep,ite_true,encList_cons,List.length_append,length_frame]
      omega

private theorem peel_size (ls : List Packet) (w : Walk) : (W (peel ls w)).length ≤ (W w).length := by
  cases selected : choose ls w with
  | none => simp [peel,selected]
  | some g =>
    have loss := frame_loss (choose_used selected)
    change ((encList K) (w.1.filter (· != g))).length + (2 * (K g).length + 1) ≤ ((encList K) w.1).length at loss
    simp only [peel,selected,length_encPair,encList_cons,List.length_append,length_frame]
    change 2 * ((encList K) (w.1.filter (· != g))).length + 1 +
        (2 * (K g).length + 1 + ((encList K) w.2).length) ≤
      2 * ((encList K) w.1).length + 1 + ((encList K) w.2).length
    omega

attribute [local irreducible] peel in
theorem walk_poly :
    ComputableInPolyTime (fun p : Blocks × List Packet => walk p.1 p.2) (encPair Ks Ps) W := by
  let arg := encPair Ks Ps
  let loc := fst (encPair arg W) K
  let step := peel_poly.comp (loc.fst'.snd'.prod loc.snd')
  let start := (fst Ks Ps).prod (const (encOut := Ks) [])
  exact foldlWithInput_of_bounded_growth (encA := K) (encL := Ks) (encB := W)
    (list := Prod.fst) (step := fun p w _ => peel p.2 w)
    (growth := fun _ => 0) start
    ⟨fst Ks Ps,step,inferInstance,inferInstance⟩
    ⟨PolyBounded.const 0,fun p w _ _ => by simpa only [Nat.add_zero] using peel_size p.2 w⟩

attribute [local irreducible] walk in
theorem order_poly :
    ComputableInPolyTime (fun p : Blocks × List Packet => order p.1 p.2)
      (encPair Ks Ps) (encOption Ks) := by
  let empty := (listIsEmpty' K).comp (fst Ks Ks)
  let back := (optionSome Ks).comp ((listReverse K).comp (snd Ks Ks))
  exact (empty.ite back (const none)).comp walk_poly

attribute [local irreducible] charts links reconstruction covers order in
theorem suggest_poly : ComputableInPolyTime suggest S (encOption Ks) := by
  let phase := charts_poly.prod id'
  let as := fst As S
  let source := (snd As S).fst'
  let pair := (links_poly.comp (source.prod as)).prod id'
  let link := fst Ps (encPair As S)
  let context := snd Ps (encPair As S)
  let all := reconstruction_poly.comp (context.fst'.prod link)
  let exactCoverage := covers_poly.comp (context.snd'.fst'.prod all)
  let roster := (map (fst K G)).comp context.fst'
  let run := order_poly.comp (roster.prod link)
  exact ((exactCoverage.ite run (const none)).comp pair).comp phase

attribute [local irreducible] suggest CutStream.rejects CutStream.runOn CutStream.finish in
theorem solveResidual_poly (cap : Nat) : ComputableInPolyTime (solveResidual cap) S O := by
  let orderInput := encPair S Ks
  let stage := CutStream.runOn_poly cap
  let resume := optionElimWithInput (body := fun (_ : State × Blocks) c => CutStream.finish c)
    stage (const (encOut := O) none) (CutStream.finish_poly.comp (snd orderInput _))
  let attempt := optionElimWithInput (body := fun (s : State) gs =>
    (CutStream.runOn cap s gs).bind CutStream.finish)
    suggest_poly (const (encOut := O) none)
      (resume.of_enc_eq (fun p => by cases CutStream.runOn cap p.1 p.2 <;> rfl))
  exact (CutStream.rejects_poly.ite (const (some false)) attempt).of_enc_eq (fun s => by
    unfold solveResidual
    cases CutStream.rejects s <;> cases suggest s <;> rfl)

attribute [local irreducible] solveResidual Orientation.reduced in
private theorem branch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch cap p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) O :=
  (solveResidual_poly cap).comp Orientation.reduced_poly

private theorem merge_poly : ComputableInPolyTime merge (encPair O O) O :=
  ComputableInPolyTime.of_finite _

private theorem header_poly : ComputableInPolyTime Boundary.header S U :=
  unary_div' (unary_sub' ((length_list BatchBinary.encRow).comp (snd G F)) (const 2)) (const 3)

attribute [local irreducible] recognized Boundary.header branch merge in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  let n := fst U G
  let rows := snd U G
  let scan (phase : Bool) := (branch_poly cap).comp ((n.prod (const (encOut := B) phase)).prod rows)
  let execute := merge_poly.comp ((scan false).prod (scan true))
  exact recognized_poly.ite (execute.comp (header_poly.prod (fst G F))) (const none)

attribute [local irreducible] attempt CutStream.solveMixed in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (CutStream.solveMixed_poly cap)

attribute [local irreducible] solveMixed TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp TwoEdgePaths.image_poly

#print axioms charts_poly
#print axioms packet_poly
#print axioms packets_poly
#print axioms links_poly
#print axioms reconstruction_poly
#print axioms covers_poly
#print axioms adjacent_poly
#print axioms choose_poly
#print axioms peel_poly
#print axioms walk_poly
#print axioms order_poly
#print axioms suggest_poly
#print axioms solveResidual_poly
#print axioms attempt_poly
#print axioms solveMixed_poly
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PathOrder

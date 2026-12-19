import ResidualCyclicWindowAffineExteriorGateNative
import ResidualClosedComponentWords

/-! Join two partial decisions on the same relative affine cut without compiling a
complete relation on either side. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PartialJoin

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open AffineRelativeBasis (holds_append)
open TwoTerminal (Names outsideRows mem_outside)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors (outsideNames)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (bitWords mem_bitWords)

set_option maxHeartbeats 2500000
set_option maxRecDepth 17000

abbrev Word := List Bool

def coordinate (right : Bool) (g : Names) (a : Nat → Bool) (e : Eqn) : Bool :=
  if right then e.rhs + parity (TwoBitContraction.rim g e) a else parity (mask e g) a

def signature (g : Names) (es : Rows) (a : Nat → Bool) : Word :=
  es.map (coordinate false g a)

def cell (right : Bool) (g : Names) (e : Eqn) (b : Bool) : Eqn :=
  if right then ⟨TwoBitContraction.rim g e,e.rhs + b⟩ else OneBitBranch.pin g e b

def pins (right : Bool) (g : Names) (es : Rows) (w : Word) : Rows :=
  es.zipIdx.map fun p => cell right g p.1 (w.getD p.2 false)

theorem cell_exact (right : Bool) (g : Names) (e : Eqn) (b : Bool) (a : Nat → Bool) :
    (cell right g e b).Holds a ↔ coordinate right g a e = b := by
  cases right
  · rfl
  · change parity (TwoBitContraction.rim g e) a = e.rhs + b ↔
      e.rhs + parity (TwoBitContraction.rim g e) a = b
    generalize parity (TwoBitContraction.rim g e) a = x
    generalize e.rhs = r
    cases r <;> cases x <;> cases b <;> decide

theorem pins_exact (right : Bool) (g : Names) (es : Rows) (w : Word) (a : Nat → Bool)
    (fits : w.length = es.length) :
    (pins right g es w).Holds a ↔ es.map (coordinate right g a) = w := by
  constructor
  · intro h
    apply List.ext_getElem (by simpa using fits.symm)
    intro i hi hw
    have here : i < es.length := by simpa using hi
    have entry : (es[i],i) ∈ es.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem here)
    have out := (cell_exact right g es[i] (w.getD i false) a).mp
      (h _ (List.mem_map_of_mem entry))
    simpa only [List.getElem_map,List.getD_eq_getElem _ _ hw] using out
  · intro h q hq
    obtain ⟨⟨e,i⟩,entry,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hi,atIndex⟩ :=
      List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp entry)
    have hw : i < w.length := fits.symm ▸ hi
    exact (cell_exact right g e (w.getD i false) a).mpr (by
      rw [List.getD_eq_getElem _ _ hw,← atIndex]
      have get := congrArg (fun xs : Word => xs[i]?) h
      simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,
        List.getElem?_eq_getElem hw,Option.some.injEq] using get)

private theorem parity_congr (vs : Names) {a b : Nat → Bool} (agree : ∀ v ∈ vs,a v = b v) :
    parity vs a = parity vs b := by
  unfold parity
  rw [List.map_congr_left agree]

private theorem inside_coordinate {g : Names} {a b : Nat → Bool} (agree : ∀ v ∈ g,a v = b v)
    (e : Eqn) : coordinate false g a e = coordinate false g b e := by
  change parity (mask e g) a = parity (mask e g) b
  exact parity_congr _ fun v hv => agree v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2)

private theorem outside_coordinate {g : Names} {a b : Nat → Bool} (agree : Cofactor.AgreesOutside g a b)
    (e : Eqn) : coordinate true g a e = coordinate true g b e := by
  change e.rhs + parity (TwoBitContraction.rim g e) a = e.rhs + parity (TwoBitContraction.rim g e) b
  rw [parity_congr _ (fun v hv => agree v (by
    simpa [TwoBitContraction.rim] using (List.mem_filter.mp hv).2))]

private theorem outside_clause {f : CNF Nat} {g : Names} {a b : Nat → Bool}
    (agree : Cofactor.AgreesOutside g a b) : (outsideRows f g).eval a = (outsideRows f g).eval b := by
  apply CNF.eval_congr
  intro v hv
  obtain ⟨c,hc,l,hl⟩ := CNF.mem_vars.mp hv
  exact agree v ((mem_outside.mp hc).2 (v,l) hl)

private theorem inside_eq_outside (g : Names) {a : Nat → Bool} {e : Eqn} (he : e.Holds a) :
    coordinate true g a e = coordinate false g a e := by
  have fixed : CutStream.splice g a a = a := by funext v; simp [CutStream.splice]
  change parity e.vars a = e.rhs at he
  rw [← fixed,ThreeBitBranch.splice_parity] at he
  change parity (mask e g) a + parity (TwoBitContraction.rim g e) a = e.rhs at he
  change e.rhs + parity (TwoBitContraction.rim g e) a = parity (mask e g) a
  rw [← he]
  generalize parity (mask e g) a = x
  generalize parity (TwoBitContraction.rim g e) a = y
  cases x <;> cases y <;> decide

private theorem cut_coordinates {es : Rows} {g : Names} {a : Nat → Bool} (valid : es.Holds a) :
    (CutStream.cutRows es g).map (coordinate true g a) = signature g (CutStream.cutRows es g) a := by
  apply List.map_congr_left
  intro e he
  apply inside_eq_outside
  exact valid _ (List.mem_reverse.mp ((AffineRelativeBasis.select_sublist (CutStream.cutBoard es g) es).subset he))

def rightBase (s : State) (g : Names) : State := (AffineRows.project s.1 g,outsideRows s.2 g)

def query (right : Bool) (base : State) (g : Names) (es : Rows) (w : Word) : State :=
  (base.1 ++ pins right g es w,base.2)

def Left (s : State) (g : Names) (w : Word) : Prop :=
  ∃ a,s.1.Holds a ∧ (TwoTerminal.localRows s.2 g).eval a = true ∧ signature g (CutStream.cutRows s.1 g) a = w

def Right (s : State) (g : Names) (w : Word) : Prop :=
  ∃ a,s.1.Holds a ∧ (outsideRows s.2 g).eval a = true ∧ signature g (CutStream.cutRows s.1 g) a = w

theorem left_exact (s : State) {g : Names} {w : Word}
    (locality : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g) (fits : w.length = (CutStream.cutRows s.1 g).length) :
    Satisfiable (query false (TwoBitContraction.localBase s g) g (CutStream.cutRows s.1 g) w) ↔ Left s g w := by
  constructor
  · rintro ⟨a,ha,clauses⟩
    obtain ⟨only,withWord⟩ := (holds_append ..).mp ha
    obtain ⟨b,agree,valid⟩ := (AffineRows.project_exact ..).mp only
    have same (v : Nat) (hv : v ∈ g) : b v = a v := agree v (by simp [outsideNames,hv])
    have evalEq : (TwoTerminal.localRows s.2 g).eval b = (TwoTerminal.localRows s.2 g).eval a :=
      CNF.eval_congr fun v hv => same v (locality hv)
    have wordEq := List.map_congr_left (l := CutStream.cutRows s.1 g)
      (fun e _ => inside_coordinate same e)
    exact ⟨b,valid,evalEq.trans clauses,wordEq.trans ((pins_exact _ _ _ _ _ fits).mp withWord)⟩
  · rintro ⟨a,valid,clauses,word⟩
    exact ⟨a,(holds_append ..).mpr ⟨(AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,valid⟩,
      (pins_exact _ _ _ _ _ fits).mpr word⟩,clauses⟩

theorem right_exact (s : State) (g : Names) {w : Word} (fits : w.length = (CutStream.cutRows s.1 g).length) :
    Satisfiable (query true (rightBase s g) g (CutStream.cutRows s.1 g) w) ↔ Right s g w := by
  constructor
  · rintro ⟨a,ha,clauses⟩
    obtain ⟨only,withWord⟩ := (holds_append ..).mp ha
    obtain ⟨b,agree,valid⟩ := (AffineRows.project_exact ..).mp only
    have wordEq := List.map_congr_left (l := CutStream.cutRows s.1 g)
      (fun e _ => outside_coordinate agree e)
    exact ⟨b,valid,(outside_clause agree).trans clauses,
      (cut_coordinates valid).symm.trans (wordEq.trans ((pins_exact _ _ _ _ _ fits).mp withWord))⟩
  · rintro ⟨a,valid,clauses,word⟩
    exact ⟨a,(holds_append ..).mpr ⟨(AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,valid⟩,
      (pins_exact _ _ _ _ _ fits).mpr ((cut_coordinates valid).trans word)⟩,clauses⟩

theorem cut_exact (s : State) {g : Names} (locality : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g) :
    Satisfiable s ↔ ∃ w ∈ bitWords (CutStream.cutRows s.1 g).length, Left s g w ∧ Right s g w := by
  constructor
  · rintro ⟨a,valid,body⟩
    have both : (TwoTerminal.localRows s.2 g).eval a = true ∧ (outsideRows s.2 g).eval a = true := by
      simpa only [LeafContraction.ordinary_join s.2 g a,Bool.and_eq_true] using body
    exact ⟨signature g (CutStream.cutRows s.1 g) a,by simp [mem_bitWords,signature],
      ⟨a,valid,both.1,rfl⟩,⟨a,valid,both.2,rfl⟩⟩
  · rintro ⟨w,_,⟨a,ha,la,wa⟩,⟨b,hb,rb,wb⟩⟩
    let c := CutStream.splice g a b
    have aff : s.1.Holds c := by
      apply ThreeBitBranch.splice_cut ha hb
      intro e he
      obtain ⟨i,here,atIndex⟩ := List.getElem_of_mem he
      have words := congrArg (fun xs : Word => xs[i]?) (wa.trans wb.symm)
      simpa [signature,List.getElem?_map,List.getElem?_eq_getElem here,atIndex,coordinate] using words
    have localEq : (TwoTerminal.localRows s.2 g).eval c = (TwoTerminal.localRows s.2 g).eval a :=
      CNF.eval_congr fun v hv => by simp [c,CutStream.splice,locality hv]
    have outsideEq : (outsideRows s.2 g).eval c = (outsideRows s.2 g).eval b :=
      outside_clause (fun v hv => by simp [c,CutStream.splice,hv])
    refine ⟨c,aff,?_⟩
    rw [LeafContraction.ordinary_join s.2 g c,localEq,outsideEq,la,rb]
    rfl

#print axioms pins_exact
#print axioms left_exact
#print axioms right_exact
#print axioms cut_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PartialJoin

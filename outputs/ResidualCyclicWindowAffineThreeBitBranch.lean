import ResidualCyclicWindowAffineBranchClosureNative
import ResidualJointParityTripleProfileNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ThreeBitBranch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open AffineRelativeBasis (holds_append)
open TwoTerminal (Names outsideRows mem_outside)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors (outsideNames)
open TernaryMixedRelation (Point Table points pointOf)
open TwoBitContraction (rim readout)

namespace Encoding
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleProfile
  (Ports complete complete_poly admitted admitted_poly compile compile_exact compile_shape compile_poly)
end Encoding

set_option maxHeartbeats 3200000
set_option maxRecDepth 17000

abbrev Axes := Eqn × Eqn × Eqn
abbrev Ports := Encoding.Ports

def rows (p : Axes) : Rows := [p.1,p.2.1,p.2.2]

def pack (rs : Rows) : Option Axes :=
  if rs.length = 3 then some (rs.headD Pair.pad,rs.tail.headD Pair.pad,rs.tail.tail.headD Pair.pad) else none

def axes (es : Rows) (g : Names) : Option Axes := pack (CutStream.cutRows es g)

theorem axes_rows {es : Rows} {g : Names} {p : Axes} (hit : axes es g = some p) :
    CutStream.cutRows es g = rows p := by
  unfold axes at hit
  generalize CutStream.cutRows es g = raw at hit ⊢
  rcases raw with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨z,rest⟩⟩⟩⟩ <;> simp [pack] at hit
  obtain ⟨rfl,rfl,rfl⟩ := hit
  rfl

def signature (g : Names) (p : Axes) (a : Nat → Bool) : Point :=
  (parity (mask p.1 g) a,parity (mask p.2.1 g) a,parity (mask p.2.2 g) a)

private theorem projected_on (es : Rows) (g : Names) {a : Nat → Bool} (valid : es.Holds a) :
    (Marginal.projectTo es g).Holds a :=
  (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,valid⟩

private theorem cut_base (es : Rows) (g : Names) {a : Nat → Bool} (valid : es.Holds a) :
    (CutStream.cutBoard es g).Holds a :=
  (holds_append ..).mpr ⟨projected_on es g valid,projected_on es _ valid⟩

theorem source_rows {es : Rows} {g : Names} {p : Axes} (built : axes es g = some p)
    {a : Nat → Bool} (valid : es.Holds a) : (rows p).Holds a := by
  rw [← axes_rows built]
  exact (AffineRelativeBasis.select_exact (CutStream.cutBoard es g) es a (cut_base es g valid)).mpr valid

theorem splice_parity (g vs : Names) (a b : Nat → Bool) :
    parity vs (CutStream.splice g a b) = parity (vs.filter g.contains) a +
      parity (vs.filter fun v => !g.contains v) b := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases inside : v ∈ g
    · simp [parity,List.map_cons,List.sum_cons,CutStream.splice,inside] at ih ⊢
      rw [ih,add_assoc]
    · simp [parity,List.map_cons,List.sum_cons,CutStream.splice,inside] at ih ⊢
      rw [ih]
      ac_rfl

theorem splice_cut {es : Rows} {g : Names} {a b : Nat → Bool}
    (ha : es.Holds a) (hb : es.Holds b)
    (agree : ∀ e ∈ CutStream.cutRows es g, parity (mask e g) a = parity (mask e g) b) :
    es.Holds (CutStream.splice g a b) := by
  let c := CutStream.splice g a b
  have carry (g' : Names) (d : Nat → Bool) (model : es.Holds d) (same : ∀ v ∈ g', c v = d v) :
      (Marginal.projectTo es g').Holds c := by
    intro e used
    have keep := projected_on es g' model e used
    have support := Marginal.projectTo_scope used
    unfold AffineEquation.Holds at keep ⊢
    rwa [List.map_congr_left (fun v hv => same v (support hv))]
  have left := carry g a ha (fun v hv => by simp [c,CutStream.splice,hv])
  have right := carry (outsideNames es g) b hb (fun v hv => by
    have off := (List.mem_filter.mp hv).2
    cases h : g.contains v <;> simp_all [c,CutStream.splice])
  have base : (CutStream.cutBoard es g).Holds c := (holds_append ..).mpr ⟨left,right⟩
  apply (AffineRelativeBasis.select_exact (CutStream.cutBoard es g) es c base).mp
  intro e he
  have onB := (AffineRelativeBasis.select_exact (CutStream.cutBoard es g) es b (cut_base es g hb)).mpr hb e he
  have same : CutStream.splice g b b = b := by funext v; simp [CutStream.splice]
  change parity e.vars b = e.rhs at onB
  rw [← same,splice_parity] at onB
  change parity e.vars (CutStream.splice g a b) = e.rhs
  rw [splice_parity]
  exact (agree e he) ▸ onB

theorem splice_three {es : Rows} {g : Names} {p : Axes} {a b : Nat → Bool} (built : axes es g = some p)
    (ha : es.Holds a) (hb : es.Holds b) (agree : signature g p a = signature g p b) :
    es.Holds (CutStream.splice g a b) := by
  apply splice_cut ha hb
  intro e used
  rw [axes_rows built] at used
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact congrArg Prod.fst agree
  · exact congrArg (fun x : Point => x.2.1) agree
  · exact congrArg (fun x : Point => x.2.2) agree

def pins (g : Names) (p : Axes) (w : Point) : Rows :=
  [OneBitBranch.pin g p.1 w.1,OneBitBranch.pin g p.2.1 w.2.1,OneBitBranch.pin g p.2.2 w.2.2]

theorem pins_exact (g : Names) (p : Axes) (w : Point) (a : Nat → Bool) :
    (pins g p w).Holds a ↔ signature g p a = w := by
  rcases w with ⟨x,y,z⟩
  simp [pins,signature,OneBitBranch.pin,AffineSystem.Holds,AffineEquation.Holds,parity]

def query (base : State) (g : Names) (p : Axes) (w : Point) : State := (base.1 ++ pins g p w,base.2)

def Feasible (s : State) (g : Names) (p : Axes) (w : Point) : Prop :=
  ∃ a,s.1.Holds a ∧ (TwoTerminal.localRows s.2 g).eval a = true ∧ signature g p a = w

theorem query_exact (s : State) {g : Names} (p : Axes) (w : Point)
    (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g) :
    Satisfiable (query (TwoBitContraction.localBase s g) g p w) ↔ Feasible s g p w := by
  constructor
  · rintro ⟨a,ha,clauses⟩
    change ((Marginal.projectTo s.1 g ++ pins g p w) : Rows).Holds a at ha
    obtain ⟨board,word⟩ := (holds_append ..).mp ha
    obtain ⟨b,agree,valid⟩ := (AffineRows.project_exact ..).mp board
    have same (v : Nat) (hv : v ∈ g) : b v = a v := agree v (by simp [outsideNames,hv])
    have evalEq : (TwoTerminal.localRows s.2 g).eval b = (TwoTerminal.localRows s.2 g).eval a :=
      CNF.eval_congr fun v hv => same v (inside hv)
    have maskEq (e : Eqn) : parity (mask e g) b = parity (mask e g) a := by
      unfold parity
      congr 1
      exact List.map_congr_left fun v hv => same v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2)
    have wordEq : signature g p b = signature g p a :=
      Prod.ext (maskEq p.1) (Prod.ext (maskEq p.2.1) (maskEq p.2.2))
    exact ⟨b,valid,evalEq.trans clauses,wordEq.trans ((pins_exact ..).mp word)⟩
  · rintro ⟨a,valid,clauses,word⟩
    exact ⟨a,(holds_append ..).mpr ⟨projected_on s.1 g valid,(pins_exact ..).mpr word⟩,clauses⟩

def prune (outside incoming : CNF Nat) : CNF Nat :=
  incoming.filter fun r => !(outside.any fun c => WidthThreeProjection.subsumes (c,r))

theorem prune_exact (outside incoming : CNF Nat) (a : Nat → Bool) :
    (outside ++ prune outside incoming).eval a = true ↔
      outside.eval a = true ∧ incoming.eval a = true := by
  simp only [CNF.eval_append,Bool.and_eq_true]
  refine and_congr_right fun satisfied => ?_
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro okay r listed
    by_cases h : outside.any (fun c => WidthThreeProjection.subsumes (c,r)) = true
    · obtain ⟨c,used,sub⟩ := List.any_eq_true.mp h
      have holds := (CNF.eval_eq_true_iff ..).mp satisfied c used
      obtain ⟨l,hl,eval⟩ := (Clause.eval_eq_true_iff ..).mp holds
      have found := List.all_eq_true.mp sub l hl
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.contains_iff_mem.mp found,eval⟩
    · exact okay r (List.mem_filter.mpr ⟨listed,by simp [Bool.eq_false_iff.mpr h]⟩)
  · exact fun all r hr => all r (List.mem_filter.mp hr).1

def replace (s : State) (g : Names) (summary : State) : State :=
  let outer := outsideRows s.2 g
  ((AffineRows.project s.1 g ++ summary.1),outer ++ prune outer summary.2)

structure Summary (es : Rows) (g : Names) (p : Axes) (t : Table) (out : State) : Prop where
  reads : ∀ {a b}, es.Holds b → Cofactor.AgreesOutside g b a →
    out.1.Holds a → out.2.eval a = true → t.contains (signature g p b) = true
  realizes : ∀ b,es.Holds b → t.contains (signature g p b) = true →
    ∃ a,Cofactor.AgreesOutside g b a ∧ out.1.Holds a ∧ out.2.eval a = true

theorem replace_exact {s : State} {g : Names} {p : Axes} {t : Table} {out : State}
    (built : axes s.1 g = some p) (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g)
    (solved : ∀ w,t.contains w = true ↔ Feasible s g p w)
    (summary : Summary s.1 g p t out) : Satisfiable (replace s g out) ↔ Satisfiable s := by
  have preserves {a b : Nat → Bool} (agree : Cofactor.AgreesOutside g b a) :
      (outsideRows s.2 g).eval b = (outsideRows s.2 g).eval a := by
    apply CNF.eval_congr
    intro v hv
    obtain ⟨c,hc,l,hl⟩ := CNF.mem_vars.mp hv
    exact agree v ((mem_outside.mp hc).2 (v,l) hl)
  constructor
  · rintro ⟨a,board,body⟩
    obtain ⟨proj,extra⟩ := (holds_append ..).mp board
    obtain ⟨seen,allowed⟩ := (prune_exact ..).mp body
    obtain ⟨b,agree,valid⟩ := (AffineRows.project_exact ..).mp proj
    obtain ⟨w,leafBoard,leaf,matchWord⟩ := (solved _).mp (summary.reads valid agree extra allowed)
    let c := CutStream.splice g w b
    have aff := splice_three built leafBoard valid matchWord
    have localEq : (TwoTerminal.localRows s.2 g).eval c = (TwoTerminal.localRows s.2 g).eval w :=
      CNF.eval_congr fun v hv => by simp [c,CutStream.splice,inside hv]
    have outerEq : (outsideRows s.2 g).eval c = (outsideRows s.2 g).eval a :=
      preserves (fun v hv => by simpa [c,CutStream.splice,hv] using agree v hv)
    refine ⟨c,aff,?_⟩
    rw [LeafContraction.ordinary_join s.2 g c,localEq,outerEq]
    exact (Bool.and_eq_true _ _).mpr ⟨leaf,seen⟩
  · rintro ⟨b,valid,body⟩
    have clauses : (TwoTerminal.localRows s.2 g).eval b = true ∧ (outsideRows s.2 g).eval b = true := by
      simpa only [LeafContraction.ordinary_join s.2 g b,Bool.and_eq_true] using body
    obtain ⟨a,agree,extra,allowed⟩ := summary.realizes b valid ((solved _).mpr ⟨b,valid,clauses.1,rfl⟩)
    exact ⟨a,(holds_append ..).mpr ⟨(AffineRows.project_exact ..).mpr ⟨b,agree,valid⟩,extra⟩,
      (prune_exact ..).mpr ⟨(preserves agree).symm.trans clauses.2,allowed⟩⟩

#print axioms axes_rows
#print axioms splice_cut
#print axioms splice_three
#print axioms query_exact
#print axioms prune_exact
#print axioms replace_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ThreeBitBranch

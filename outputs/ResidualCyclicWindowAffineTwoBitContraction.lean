import ResidualCyclicWindowAffineLeafContractionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.TwoBitContraction

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open TwoTerminal (Names outsideRows mem_outside)
open AffineRelativeBasis (holds_append)
open Pair (Axes Word)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 3100000
set_option maxRecDepth 16500

abbrev Table := Bool × Bool × Bool × Bool
abbrev RowForm := List Bool × Bool
abbrev ClauseForm := List (Bool × Bool)
abbrev Template := List RowForm × List ClauseForm

def allows (t : Table) : Word → Bool
  | (false,false) => t.1
  | (false,true) => t.2.1
  | (true,false) => t.2.2.1
  | (true,true) => t.2.2.2

/-- Three allowed words require one binary clause. The other fifteen tables are affine. -/
def template : Table → Template
  | (false,false,false,false) => ([([],true)],[])
  | (true,false,false,false) => ([([false],false),([true],false)],[])
  | (false,true,false,false) => ([([false],false),([true],true)],[])
  | (false,false,true,false) => ([([false],true),([true],false)],[])
  | (false,false,false,true) => ([([false],true),([true],true)],[])
  | (true,true,false,false) => ([([false],false)],[])
  | (true,false,true,false) => ([([true],false)],[])
  | (true,false,false,true) => ([([false,true],false)],[])
  | (false,true,true,false) => ([([false,true],true)],[])
  | (false,true,false,true) => ([([true],true)],[])
  | (false,false,true,true) => ([([false],true)],[])
  | (false,true,true,true) => ([],[[(false,true),(true,true)]])
  | (true,false,true,true) => ([],[[(false,true),(true,false)]])
  | (true,true,false,true) => ([],[[(false,false),(true,true)]])
  | (true,true,true,false) => ([],[[(false,false),(true,false)]])
  | (true,true,true,true) => ([],[])

def name (xy : Nat × Nat) (b : Bool) : Nat := if b then xy.2 else xy.1

def row (xy : Nat × Nat) (r : RowForm) : Eqn := ⟨r.1.map (name xy),r.2⟩

def clause (xy : Nat × Nat) (c : ClauseForm) : Clause Nat :=
  c.map fun p => (name xy p.1,p.2)

def menu (xy : Nat × Nat) (t : Table) : State :=
  let f := template t
  (f.1.map (row xy),f.2.map (clause xy))

theorem menu_exact (xy : Nat × Nat) (t : Table) (a : Nat → Bool) :
    (menu xy t).1.Holds a ∧ (menu xy t).2.eval a = true ↔
      allows t (a xy.1,a xy.2) = true := by
  rcases t with ⟨p,q,r,s⟩
  cases p <;> cases q <;> cases r <;> cases s <;>
    cases hx : a xy.1 <;> cases hy : a xy.2 <;>
    simp [menu,template,row,clause,name,allows,AffineSystem.Holds,AffineEquation.Holds,
      Clause.eval_cons,Literal.eval,hx,hy,Bool.zero_eq_false] <;> decide

theorem menu_size (xy : Nat × Nat) (t : Table) :
    (menu xy t).1.length ≤ 2 ∧ (menu xy t).2.length ≤ 1 ∧
      ∀ c ∈ (menu xy t).2,c.length ≤ 2 := by
  rcases t with ⟨p,q,r,s⟩
  cases p <;> cases q <;> cases r <;> cases s <;> simp [menu,template,clause]

def rim (g : Names) (e : Eqn) : Names := e.vars.filter fun v => !g.contains v

def readout (g : Names) (e : Eqn) (n : Nat) : Eqn := ⟨n :: rim g e,e.rhs⟩

def readouts (g : Names) (p : Axes) (xy : Nat × Nat) : Rows :=
  [readout g p.1 xy.1,readout g p.2 xy.2]

private theorem split_parity (g vs : Names) (a : Nat → Bool) :
    parity vs a = parity (vs.filter g.contains) a +
      parity (vs.filter fun v => !g.contains v) a := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : v ∈ g
    · simp [parity,List.map_cons,List.sum_cons,hv] at ih ⊢
      rw [ih,add_assoc]
    · simp [parity,List.map_cons,List.sum_cons,hv] at ih ⊢
      rw [ih]
      ac_rfl

theorem readout_exact {g : Names} {e : Eqn} {a b : Nat → Bool} (valid : e.Holds b)
    (same : Cofactor.AgreesOutside g b a) (n : Nat) :
    (readout g e n).Holds a ↔ a n = parity (mask e g) b := by
  have onRim : parity (rim g e) b = parity (rim g e) a := by
    unfold parity
    congr 1
    exact List.map_congr_left fun v hv => same v (by
      simpa [rim] using (List.mem_filter.mp hv).2)
  change parity e.vars b = e.rhs at valid
  change a n + parity (rim g e) a = e.rhs ↔ _
  rw [split_parity g e.vars b] at valid
  change parity (mask e g) b + parity (rim g e) b = e.rhs at valid
  rw [onRim] at valid
  rw [← valid]
  exact add_right_cancel_iff

theorem export_exact {es : Rows} {g : Names} {p : Axes} {a b : Nat → Bool}
    (built : CutStream.axes es g = some p) (valid : es.Holds b)
    (same : Cofactor.AgreesOutside g b a) (xy : Nat × Nat) :
    (readouts g p xy).Holds a ↔ (a xy.1,a xy.2) = CutStream.signature g p b := by
  obtain ⟨l,r⟩ := CutStream.source_axes built valid
  simp [readouts,AffineSystem.Holds,CutStream.signature,readout_exact l same xy.1,readout_exact r same xy.2]

def Feasible (s : State) (g : Names) (axes : Axes) (w : Word) : Prop :=
  ∃ a,s.1.Holds a ∧ (TwoTerminal.localRows s.2 g).eval a = true ∧
    CutStream.signature g axes a = w

def localBase (s : State) (g : Names) : State :=
  (Marginal.projectTo s.1 g,TwoTerminal.localRows s.2 g)

def query (base : State) (g : Names) (p : Axes) (w : Word) : State :=
  (base.1 ++ CutStream.pins g p w,base.2)

theorem query_exact (s : State) {g : Names} (axes : Axes) (w : Word)
    (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g) :
    Satisfiable (query (localBase s g) g axes w) ↔ Feasible s g axes w := by
  have freezes {a b : Nat → Bool}
      (agree : Cofactor.AgreesOutside (outsideNames s.1 g) b a) :
      ∀ v ∈ g,b v = a v := fun v hv => agree v (by simp [outsideNames,hv])
  constructor
  · rintro ⟨a,ha,clauses⟩
    change ((Marginal.projectTo s.1 g ++ CutStream.pins g axes w) : Rows).Holds a at ha
    obtain ⟨board,word⟩ := (holds_append ..).mp ha
    obtain ⟨b,agree,valid⟩ := (AffineRows.project_exact ..).mp board
    have same := freezes agree
    have evalEq : (TwoTerminal.localRows s.2 g).eval b = (TwoTerminal.localRows s.2 g).eval a :=
      CNF.eval_congr fun v hv => same v (inside hv)
    have maskEq (e : Eqn) : parity (mask e g) b = parity (mask e g) a := by
      unfold parity
      congr 1
      exact List.map_congr_left fun v hv => same v (List.contains_iff_mem.mp (List.mem_filter.mp hv).2)
    exact ⟨b,valid,evalEq.trans clauses,(Prod.ext (maskEq axes.1) (maskEq axes.2)).trans
      ((CutStream.pins_exact ..).mp word)⟩
  · rintro ⟨a,valid,clauses,word⟩
    exact ⟨a,(holds_append ..).mpr ⟨(AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,valid⟩,
      (CutStream.pins_exact ..).mpr word⟩,clauses⟩

def contract (s : State) (g : Names) (p : Axes) (xy : Nat × Nat) (t : Table) : State :=
  let m := menu xy t
  (AffineRows.project s.1 g ++ readouts g p xy ++ m.1,outsideRows s.2 g ++ m.2)

theorem contract_exact {s : State} {g : Names} {p : Axes} {xy : Nat × Nat} {t : Table}
    (built : CutStream.axes s.1 g = some p)
    (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g)
    (reuse : xy.1 ∈ g ∧ xy.2 ∈ g ∧ xy.1 ≠ xy.2)
    (decided : ∀ w, allows t w = true ↔ Feasible s g p w) :
    Satisfiable (contract s g p xy t) ↔ Satisfiable s := by
  have outside (a b : Nat → Bool) (same : Cofactor.AgreesOutside g b a) :
      (outsideRows s.2 g).eval b = (outsideRows s.2 g).eval a := by
    apply CNF.eval_congr
    intro v hv
    obtain ⟨c,hc,l,hl⟩ := CNF.mem_vars.mp hv
    exact same v ((mem_outside.mp hc).2 (v,l) hl)
  let project := fun a => AffineRows.project_exact s.1 g a
  constructor
  · rintro ⟨a,board,body⟩
    change ((AffineRows.project s.1 g ++ readouts g p xy ++ (menu xy t).1) : Rows).Holds a at board
    change (outsideRows s.2 g ++ (menu xy t).2).eval a = true at body
    obtain ⟨head,menuRows⟩ := (holds_append ..).mp board
    obtain ⟨proj,read⟩ := (holds_append ..).mp head
    have cb := (Bool.and_eq_true _ _).mp (by simpa only [CNF.eval_append] using body)
    obtain ⟨b,agree,valid⟩ := (project a).mp proj
    have reads := (export_exact built valid agree xy).mp read
    have allowed := (menu_exact xy t a).mp ⟨menuRows,cb.2⟩
    rw [reads] at allowed
    obtain ⟨leaf,leafBoard,leafBody,word⟩ := (decided _).mp allowed
    let c := CutStream.splice g leaf b
    have cbBoard := (CutStream.splice_exact built leafBoard valid).mpr word
    have localEq : (TwoTerminal.localRows s.2 g).eval c = (TwoTerminal.localRows s.2 g).eval leaf :=
      CNF.eval_congr fun v hv => by simp [c,CutStream.splice,inside hv]
    have outsideEq : (outsideRows s.2 g).eval c = (outsideRows s.2 g).eval a :=
      outside a c (fun v hv => by simpa [c,CutStream.splice,hv] using agree v hv)
    refine ⟨c,cbBoard,?_⟩
    rw [LeafContraction.ordinary_join s.2 g c,localEq,outsideEq]
    exact (Bool.and_eq_true _ _).mpr ⟨leafBody,cb.1⟩
  · rintro ⟨a,valid,body⟩
    have parts : (TwoTerminal.localRows s.2 g).eval a = true ∧ (outsideRows s.2 g).eval a = true := by
      simpa only [LeafContraction.ordinary_join s.2 g a,Bool.and_eq_true] using body
    let w := CutStream.signature g p a
    let b := fun v => if v = xy.1 then w.1 else if v = xy.2 then w.2 else a v
    have agree : Cofactor.AgreesOutside g a b := by
      intro v hv
      have one : v ≠ xy.1 := fun h => hv (h.symm ▸ reuse.1)
      have two : v ≠ xy.2 := fun h => hv (h.symm ▸ reuse.2.1)
      simp [b,one,two]
    have bits : (b xy.1,b xy.2) = w := by
      simp [b,Ne.symm reuse.2.2]
    have good := (decided w).mpr ⟨a,valid,parts.1,rfl⟩
    have marked := (menu_exact xy t b).mpr (bits.symm ▸ good)
    have checked := (export_exact built valid agree xy).mpr bits
    refine ⟨b,?_,?_⟩
    · exact (holds_append ..).mpr ⟨(holds_append ..).mpr ⟨(project b).mpr ⟨a,agree,valid⟩,checked⟩,marked.1⟩
    · change (outsideRows s.2 g ++ (menu xy t).2).eval b = true
      rw [CNF.eval_append,← outside b a agree]
      exact (Bool.and_eq_true _ _).mpr ⟨parts.2,marked.2⟩

def exteriorPair (g : Names) (p : Axes) : Option (Nat × Nat) :=
  match rim g p.1,rim g p.2 with
  | [x],[y] => some (x,y)
  | _,_ => none

def shift (rhs : Word) (t : Table) : Table :=
  (allows t (false + rhs.1,false + rhs.2),allows t (false + rhs.1,true + rhs.2),
    allows t (true + rhs.1,false + rhs.2),allows t (true + rhs.1,true + rhs.2))

theorem shift_exact (r : Word) (t : Table) (x y : Bool) :
    allows (shift r t) (x,y) = allows t (x + r.1,y + r.2) := by
  cases x <;> cases y <;> rfl

def contractDirect (s : State) (g : Names) (p : Axes) (xy : Nat × Nat) (t : Table) : State :=
  let m := menu xy (shift (p.1.rhs,p.2.rhs) t)
  (AffineRows.project s.1 g ++ m.1,outsideRows s.2 g ++ m.2)

theorem contractDirect_exact {s : State} {g : Names} {p : Axes} {xy : Nat × Nat} {t : Table}
    (built : CutStream.axes s.1 g = some p)
    (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g)
    (chosen : exteriorPair g p = some xy)
    (decided : ∀ w, allows t w = true ↔ Feasible s g p w) :
    Satisfiable (contractDirect s g p xy t) ↔ Satisfiable s := by
  have parts : rim g p.1 = [xy.1] ∧ rim g p.2 = [xy.2] := by
    unfold exteriorPair at chosen
    cases hx : rim g p.1 with
    | nil => simp [hx] at chosen
    | cons x xs =>
      cases xs with
      | cons z zs => simp [hx] at chosen
      | nil =>
        cases hy : rim g p.2 with
        | nil => simp [hx,hy] at chosen
        | cons y ys =>
          cases ys with
          | nil =>
            have same : (x,y) = xy := by simpa [hx,hy] using chosen
            subst xy
            exact ⟨rfl,rfl⟩
          | cons z zs => simp [hx,hy] at chosen
  have visible (e : Eqn) {v : Nat} (hv : v ∈ rim g e) : v ∉ g := by
    simpa using (List.mem_filter.mp hv).2
  have identity {a b : Nat → Bool} (valid : s.1.Holds b) (same : Cofactor.AgreesOutside g b a) :
      (a xy.1 + p.1.rhs,a xy.2 + p.2.rhs) = CutStream.signature g p b := by
    obtain ⟨l,r⟩ := CutStream.source_axes built valid
    have bit (e : Eqn) (v : Nat) (hp : rim g e = [v]) (h : e.Holds b) :
        a v + e.rhs = parity (mask e g) b := by
      have absent := visible e (hp ▸ List.mem_singleton_self v)
      have left : parity (mask e g) b + a v = e.rhs := by
        have hs : parity e.vars b = e.rhs := h
        rw [split_parity g e.vars b] at hs
        change parity (mask e g) b + parity (rim g e) b = e.rhs at hs
        simpa [hp,parity,same v absent] using hs
      rw [← left]
      cases a v <;> cases parity (mask e g) b <;> rfl
    exact Prod.ext (bit p.1 xy.1 parts.1 l) (bit p.2 xy.2 parts.2 r)
  let m := menu xy (shift (p.1.rhs,p.2.rhs) t)
  constructor
  · rintro ⟨a,board,body⟩
    change ((AffineRows.project s.1 g ++ m.1) : Rows).Holds a at board
    change (outsideRows s.2 g ++ m.2).eval a = true at body
    obtain ⟨proj,encoded⟩ := (holds_append ..).mp board
    have clauses : (outsideRows s.2 g).eval a = true ∧ m.2.eval a = true := by
      simpa only [CNF.eval_append,Bool.and_eq_true] using body
    obtain ⟨b,agree,valid⟩ := (AffineRows.project_exact ..).mp proj
    have allowed := (menu_exact xy _ a).mp ⟨encoded,clauses.2⟩
    rw [shift_exact,identity valid agree] at allowed
    obtain ⟨w,holds,leaf,word⟩ := (decided _).mp allowed
    let c := CutStream.splice g w b
    refine ⟨c,(CutStream.splice_exact built holds valid).mpr word,?_⟩
    have localEq : (TwoTerminal.localRows s.2 g).eval c = (TwoTerminal.localRows s.2 g).eval w :=
      CNF.eval_congr fun v hv => by simp [c,CutStream.splice,inside hv]
    have outerEq : (outsideRows s.2 g).eval c = (outsideRows s.2 g).eval a := by
      apply CNF.eval_congr
      intro v hv
      obtain ⟨cl,hcl,l,hl⟩ := CNF.mem_vars.mp hv
      have hv := (mem_outside.mp hcl).2 (v,l) hl
      simpa [c,CutStream.splice,hv] using agree v hv
    rw [LeafContraction.ordinary_join s.2 g c,localEq,outerEq]
    exact (Bool.and_eq_true _ _).mpr ⟨leaf,clauses.1⟩
  · rintro ⟨a,valid,body⟩
    have clauses : (TwoTerminal.localRows s.2 g).eval a = true ∧ (outsideRows s.2 g).eval a = true := by
      simpa only [LeafContraction.ordinary_join s.2 g a,Bool.and_eq_true] using body
    have allowed : allows (shift (p.1.rhs,p.2.rhs) t) (a xy.1,a xy.2) = true := by
      rw [shift_exact,identity valid (fun _ _ => rfl)]
      exact (decided _).mpr ⟨a,valid,clauses.1,rfl⟩
    have encoded := (menu_exact xy _ a).mpr allowed
    refine ⟨a,(holds_append ..).mpr ⟨(AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,valid⟩,encoded.1⟩,?_⟩
    change (outsideRows s.2 g ++ m.2).eval a = true
    rw [CNF.eval_append]
    exact (Bool.and_eq_true _ _).mpr ⟨clauses.2,encoded.2⟩

#print axioms menu_exact
#print axioms menu_size
#print axioms readout_exact
#print axioms export_exact
#print axioms query_exact
#print axioms contract_exact
#print axioms shift_exact
#print axioms contractDirect_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.TwoBitContraction

import ResidualCommonBoundaryPacketSharing

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.PacketOrientation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PacketSharing (Packet Input Binary Independent Shared fits compatible bad)

def orient (g : Packet) (bit : Bool) : Packet :=
  if bit then (g.2,g.1) else g

def lookup (p : Input) (i : Nat) : Packet := p.2.getD i ([],[])

def indices (p : Input) : List Nat := List.range p.2.length

def shifted (p : Input) (a : Nat → Bool) : Input :=
  (p.1,(indices p).map fun i => orient (lookup p i) (a i))

private def bits : List Bool := [false,true]

/-- This clause forbids one orientation pair when it admits a disagreement witness. -/
def forbid (i j : Nat) (left right : Bool) : Clause Nat := [(i,!left),(j,!right)]

def entry (p : Input) (i j : Nat) (left right : Bool) : CNF Nat :=
  if bad p.1 (orient (lookup p i) left) (orient (lookup p j) right) then
    [forbid i j left right] else []

def edge (p : Input) (i j : Nat) : CNF Nat :=
  bits.flatMap fun left => bits.flatMap fun right => entry p i j left right

def chart (p : Input) : CNF Nat :=
  (indices p).flatMap fun i => (indices p).flatMap fun j => edge p i j

def realign (p : Input) (c : CNF Nat) : Input := shifted p (TwoSAT.assignment c)

def run (p : Input) : Option Bool :=
  if fits p then
    let c := chart p
    if TwoSAT.solve c then some (PacketSharing.panelSat (realign p c)) else PacketSharing.run p
  else none

private theorem lookup_mem {p : Input} {i : Nat} (hi : i ∈ indices p) : lookup p i ∈ p.2 := by
  have h : i < p.2.length := List.mem_range.mp hi
  simp [lookup,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]

private theorem exists_lookup {p : Input} {g : Packet} (hg : g ∈ p.2) :
    ∃ i ∈ indices p, lookup p i = g := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hg
  exact ⟨i,List.mem_range.mpr hi,by simpa [lookup,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] using eq⟩

theorem shifted_fits {p : Input} (small : fits p = true) (a : Nat → Bool) :
    fits (shifted p a) = true := by
  obtain ⟨base,packets⟩ := (PacketSharing.fits_iff p).mp small
  refine (PacketSharing.fits_iff ..).mpr ⟨base,?_⟩
  intro g used
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
  have rows := packets (lookup p i) (lookup_mem hi)
  cases ai : a i
  · simpa [orient,ai] using rows
  · simpa [orient,ai] using rows.symm

theorem shifted_independent (p : Input) (a w : Nat → Bool) :
    Independent (shifted p a) w ↔ Independent p w := by
  constructor
  · rintro ⟨base,all⟩
    refine ⟨base,fun g used => ?_⟩
    obtain ⟨i,hi,eq⟩ := exists_lookup used
    have valid := all _ (List.mem_map_of_mem hi)
    cases ai : a i
    · simpa [orient,ai,eq] using valid
    · simpa [orient,ai,eq] using valid.symm
  · rintro ⟨base,all⟩
    refine ⟨base,fun g used => ?_⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    have valid := all _ (lookup_mem hi)
    cases ai : a i
    · simpa [orient,ai] using valid
    · simpa [orient,ai] using valid.symm

private theorem forbid_eval (w : Nat → Bool) (i j : Nat) (left right : Bool) :
    (forbid i j left right).eval w = true ↔ w i ≠ left ∨ w j ≠ right := by
  cases left <;> cases right <;>
    simp [forbid,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_true]

private theorem edge_eval (p : Input) (w : Nat → Bool) (i j : Nat) :
    (edge p i j).eval w = true ↔
      bad p.1 (orient (lookup p i) (w i)) (orient (lookup p j) (w j)) = false := by
  have bit_mem (b : Bool) : b ∈ bits := by cases b <;> decide
  constructor
  · intro model
    by_contra no
    have hit : bad p.1 (orient (lookup p i) (w i)) (orient (lookup p j) (w j)) = true := by
      simpa using no
    have used : forbid i j (w i) (w j) ∈ edge p i j :=
      List.mem_flatMap.mpr ⟨w i,bit_mem _,List.mem_flatMap.mpr
        ⟨w j,bit_mem _,by simp [entry,hit]⟩⟩
    simpa [forbid_eval] using (CNF.eval_eq_true_iff ..).mp model _ used
  · intro no
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨left,_,hl⟩ := List.mem_flatMap.mp hr
    obtain ⟨right,_,hin⟩ := List.mem_flatMap.mp hl
    unfold entry at hin
    split at hin
    · rename_i hit
      obtain rfl := List.mem_singleton.mp hin
      apply (forbid_eval ..).mpr
      by_cases same : w i = left
      · refine .inr (fun eq => ?_)
        rw [← same,← eq,no] at hit
        contradiction
      · exact .inl same
    · contradiction

theorem chart_binary (p : Input) : Binary (chart p) := by
  intro r used
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp used
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨left,_,hl⟩ := List.mem_flatMap.mp hj
  obtain ⟨right,_,hr⟩ := List.mem_flatMap.mp hl
  unfold entry at hr
  split at hr
  · obtain rfl := List.mem_singleton.mp hr
    simp [forbid]
  · contradiction

theorem chart_exact (p : Input) (w : Nat → Bool) :
    (chart p).eval w = true ↔ compatible (shifted p w) = true := by
  have all : (chart p).eval w = true ↔ ∀ i ∈ indices p, ∀ j ∈ indices p, (edge p i j).eval w = true := by
    simp only [chart,CNF.eval_eq_true_iff,List.forall_mem_flatMap]
  rw [all]
  simp only [edge_eval,compatible,shifted,List.all_eq_true,List.forall_mem_map,Bool.not_eq_true']

theorem chart_solve_iff (p : Input) :
    TwoSAT.solve (chart p) = true ↔ ∃ w : Nat → Bool, compatible (shifted p w) = true := by
  rw [TwoSAT.solve_eq_true_iff]
  exact ⟨fun yes => let ⟨w,model⟩ := yes.2; ⟨w,(chart_exact p w).mp model⟩,
    fun ⟨w,ok⟩ => ⟨chart_binary p,w,(chart_exact p w).mpr ok⟩⟩

theorem chart_covers_fixed {p : Input} (fixed : compatible p = true) :
    TwoSAT.solve (chart p) = true := by
  refine (chart_solve_iff p).mpr ⟨fun _ => false,?_⟩
  simp only [compatible,List.all_eq_true,Bool.not_eq_true'] at fixed ⊢
  simp only [shifted,List.forall_mem_map,orient]
  exact fun i hi j hj => fixed _ (lookup_mem hi) _ (lookup_mem hj)

theorem two_packet_orientation_exact {b : CNF Nat} {g h : Packet}
    (small : fits (b,[g,h]) = true) : TwoSAT.solve (chart (b,[g,h])) = true ↔
      ∃ w : Nat → Bool, ∀ a, Independent (b,[g,h]) a ↔ Shared (shifted (b,[g,h]) w) a := by
  have shape (w : Nat → Bool) : shifted (b,[g,h]) w = (b,[orient g (w 0),orient h (w 1)]) := by
    simp [shifted,indices,lookup,List.range_succ]
  rw [chart_solve_iff]
  apply exists_congr
  intro w
  have exactTwo := PacketSharing.two_packets_exact (by
    rw [← shape w]
    exact shifted_fits small w)
  rw [← shape w] at exactTwo
  exact exactTwo.trans (forall_congr' fun a =>
    iff_congr (shifted_independent _ w a) Iff.rfl)

theorem realign_compatible {p : Input} (hit : TwoSAT.solve (chart p) = true) :
    compatible (realign p (chart p)) = true :=
  (chart_exact ..).mp (TwoSAT.eval_assignment_of_mem ((TwoSAT.solve_eq_true_iff_mem ..).mp hit))

theorem outside_two_panels_of_chart {p : Input} (small : fits p = true)
    (hit : TwoSAT.solve (chart p) = true) (outside : CNF Nat) :
    (∃ a, outside.eval a = true ∧ Independent p a) ↔
      (outside ++ PacketSharing.panel (realign p (chart p)) false).Satisfiable ∨
      (outside ++ PacketSharing.panel (realign p (chart p)) true).Satisfiable := by
  simpa only [realign,shifted_independent] using
    PacketSharing.outside_two_panels (p := realign p (chart p)) (shifted_fits small _)
      (realign_compatible hit) outside

theorem run_correct {p : Input} {answer : Bool} (out : run p = some answer) :
    answer = true ↔ ∃ a, Independent p a := by
  unfold run at out
  split at out
  · rename_i small
    dsimp only at out
    split at out
    · rename_i hit
      let q := realign p (chart p)
      have fitsQ : fits q = true := shifted_fits small _
      have compatibleQ : compatible q = true := realign_compatible hit
      have pointwise (a : Nat → Bool) : Shared q a ↔ Independent p a :=
        (PacketSharing.shared_exact fitsQ compatibleQ a).symm.trans
          (shifted_independent p (TwoSAT.assignment (chart p)) a)
      rw [← Option.some.inj out]
      exact (PacketSharing.panelSat_iff fitsQ).trans (exists_congr pointwise)
    · exact PacketSharing.run_correct out
  · contradiction

theorem run_decides_on_chart {p : Input} (small : fits p = true)
    (hit : TwoSAT.solve (chart p) = true) :
    run p = some (PacketSharing.panelSat (realign p (chart p))) := by
  simp [run,small,hit]

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev G := encPair C C
private abbrev I := PacketSharing.encInput
private abbrev Q := encPair I U
private abbrev IJ := encPair Q U
private abbrev IJL := encPair IJ B
private abbrev IJLR := encPair IJL B
private abbrev E := encPair I C

attribute [local irreducible] ComputableInPolyTime

private theorem fits_poly : ComputableInPolyTime fits I B := by
  let thin := computableInPolyTime_all_length_le 2
  let ok := bool_and' (thin.comp (fst C C)) (thin.comp (snd C C))
  exact bool_and' (thin.comp (fst C (encList G)))
    (allWithInput (snd C (encList G)) (ok.comp (snd I G)))

private theorem indices_poly : ComputableInPolyTime indices I (encList U) :=
  unary_range' ((length_list G).comp (snd C (encList G)))

private theorem lookup_poly : ComputableInPolyTime (fun q : Input × Nat => lookup q.1 q.2) Q G :=
  listGetDWithInput (fst I U).snd' (snd I U) ([],[])

private theorem orient_poly :
    ComputableInPolyTime (fun q : Packet × Bool => orient q.1 q.2) (encPair G B) G := by
  let original := fst G B
  exact (snd G B).ite (original.snd'.prod original.fst') original

private theorem entry_poly :
    ComputableInPolyTime (fun q : (((Input × Nat) × Nat) × Bool) × Bool =>
      entry q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) IJLR C := by
  let ctx := fst IJL B
  let ij := ctx.fst'
  let q := ij.fst'
  let left := orient_poly.comp ((lookup_poly.comp q).prod ctx.snd')
  let right := orient_poly.comp ((lookup_poly.comp (q.fst'.prod ij.snd')).prod (snd IJL B))
  let blocked := PacketSharing.bad_poly.comp (q.fst'.fst'.prod (left.prod right))
  let li := (unary_to_binary.comp q.snd').prod (bool_not.comp ctx.snd')
  let lj := (unary_to_binary.comp ij.snd').prod (bool_not.comp (snd IJL B))
  let row := cons' li (cons' lj (const []))
  exact blocked.ite (cons' row (const [])) (const [])

private theorem edge_poly :
    ComputableInPolyTime (fun q : (Input × Nat) × Nat => edge q.1.1 q.1.2 q.2) IJ C := by
  have right := flatMapWithInput (f := fun (q : ((Input × Nat) × Nat) × Bool) r =>
    entry q.1.1.1 q.1.1.2 q.1.2 q.2 r) (const (encOut := encList B) bits) entry_poly
  exact flatMapWithInput (const (encOut := encList B) bits) right

theorem chart_poly : ComputableInPolyTime chart I C := by
  have right := flatMapWithInput (f := fun (q : Input × Nat) j => edge q.1 q.2 j)
    (indices_poly.comp (fst I U)) edge_poly
  exact flatMapWithInput indices_poly right

theorem realign_poly :
    ComputableInPolyTime (fun q : Input × CNF Nat => realign q.1 q.2) E I := by
  let ctx := fst E U
  let idx := snd E U
  let select := lookup_poly.comp (ctx.fst'.prod idx)
  let bit := TwoSAT.computableInPolyTime_assignment.comp
    (ctx.snd'.prod (unary_to_binary.comp idx))
  let step := orient_poly.comp (select.prod bit)
  have packets := mapWithInput (f := fun (q : Input × CNF Nat) i =>
    orient (lookup q.1 i) (TwoSAT.assignment q.2 i)) (indices_poly.comp (fst I C)) step
  exact (fst I C).fst'.prod packets

private theorem panel_poly (bit : Bool) :
    ComputableInPolyTime (fun p => PacketSharing.panel p bit) I C := by
  cases bit
  · exact listAppend' (fst C (encList G)) (((flatten R).comp (map (fst C C))).comp (snd C (encList G)))
  · exact listAppend' (fst C (encList G)) (((flatten R).comp (map (snd C C))).comp (snd C (encList G)))

set_option maxHeartbeats 1200000 in
theorem run_poly : ComputableInPolyTime run I (encOption B) := by
  let term := id'.prod chart_poly
  let good := TwoSAT.computableInPolyTime_solve.comp (snd I C)
  have solvePanels : ComputableInPolyTime PacketSharing.panelSat I B :=
    bool_or' (TwoSAT.computableInPolyTime_solve.comp (panel_poly false))
      (TwoSAT.computableInPolyTime_solve.comp (panel_poly true))
  let oriented := (optionSome B).comp (solvePanels.comp realign_poly)
  let fixed := PacketSharing.run_poly.comp (fst I C)
  have fromChart : ComputableInPolyTime (fun q : Input × CNF Nat =>
    if TwoSAT.solve q.2 then some (PacketSharing.panelSat (realign q.1 q.2))
    else PacketSharing.run q.1) E (encOption B) := good.ite oriented fixed
  exact fits_poly.ite (fromChart.comp term) (const none)

private def positive (i : Nat) : CNF Nat := [[(i,true)]]
private def negative (i : Nat) : CNF Nat := [[(i,false)]]

private def reversed : Input :=
  ([],[(positive 0,negative 0),(negative 0,positive 0)])

private def independentBits : Input :=
  ([],[(positive 0,negative 0),(positive 1,negative 1)])

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2500000 in
theorem opposite_controls :
    PacketSharing.run reversed = none ∧ TwoSAT.solve (chart reversed) = true ∧
    run reversed = some true ∧ TwoSAT.solve (chart independentBits) = false ∧
    run independentBits = some true := by
  exact ⟨by decide,by decide,by decide,by decide,by decide⟩

#print axioms shifted_fits
#print axioms shifted_independent
#print axioms chart_binary
#print axioms chart_exact
#print axioms chart_solve_iff
#print axioms chart_covers_fixed
#print axioms two_packet_orientation_exact
#print axioms outside_two_panels_of_chart
#print axioms run_correct
#print axioms run_decides_on_chart
#print axioms chart_poly
#print axioms realign_poly
#print axioms run_poly
#print axioms opposite_controls

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.PacketOrientation

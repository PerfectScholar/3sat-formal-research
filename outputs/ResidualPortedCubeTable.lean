import ResidualPortedLinearPadding

/-! The three axes and one diagonal direction of the ternary cube. -/
namespace CanonicalResidual.PortedCube

open Cslib.Logic.PL Finset DistinctSupports

private def trits := List.range 3
private def point (x y z : Nat) := x + 3*y + 9*z

private def lineX (y z : Nat) : Clause Nat := trits.map fun x => (point x y z,true)
private def lineY (x z : Nat) : Clause Nat := trits.map fun y => (point x y z,false)
private def lineZ (x y : Nat) : Clause Nat := trits.map fun z => (point x y z,true)
private def diagonal (x y : Nat) : Clause Nat :=
  trits.map fun z => (point ((x+z)%3) ((y+z)%3) z,false)

private def parallel (line : Nat → Nat → Clause Nat) : CNF Nat :=
  trits.flatMap fun u => trits.map (line u)

def table : CNF Nat := parallel lineX ++ parallel lineY ++ parallel lineZ ++ parallel diagonal

theorem table_size : table.length = 36 := by decide +kernel

private theorem table_width (r : Clause Nat) (hr : r ∈ table) :
    r.length = 3 ∧ (support r).card = 3 := by
  have checked : table.all (fun r => decide (r.length = 3 ∧ (support r).card = 3)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r hr)

private theorem table_linear : HornPair.LinearThree table := by
  refine ⟨table_width,?_⟩
  intro r hr q hq ne
  have checked : table.all (fun r => table.all (fun q =>
      decide (r = q ∨ ((support r) ∩ (support q)).card ≤ 1))) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) q hq)).resolve_left ne

theorem table_range {k : Nat} (hk : k ∈ table.vars) : k < 27 := by
  have checked : table.vars.all (fun v => decide (v < 27)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked k hk)

theorem table_live {k : Nat} (hk : k < 27) : k ∈ table.vars := by
  have checked : (List.range 27).all (fun v => table.vars.contains v) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp checked k (List.mem_range.mpr hk))

private theorem table_dense : CNFPinHall.Dense table := by
  intro k hk
  have checked : (List.range 27).all (fun k =>
      decide (4 ≤ (table.toFinset.filter fun r => k ∈ support r).card)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr (table_range hk)))

private def monoRow (k : Nat) (b : Bool) (r : Clause Nat) : Bool :=
  r.contains (k,b) && r.all (fun l => l.2 == b)

private theorem table_signs : UniformAutarky.MonochromaticOccurrences table := by
  intro k used b
  have checked (b : Bool) : (List.range 27).all (fun k => table.any (monoRow k b)) = true := by
    cases b <;> decide +kernel
  obtain ⟨r,hr,hit⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (checked b) k (List.mem_range.mpr (table_range used)))
  obtain ⟨on,plain⟩ := Bool.and_eq_true_iff.mp hit
  exact ⟨r,hr,List.contains_iff_mem.mp on,fun l hl => beq_iff_eq.mp (List.all_eq_true.mp plain l hl)⟩

theorem template : PortedLinearPadding.Template 32 table :=
  ⟨by decide,table_linear,table_live (by decide),fun _ h => (table_range h).trans (by decide),
    table_dense,table_signs⟩

def model (root : Bool) (v : Nat) : Bool :=
  (v % 3 + v / 3 % 3 + 2*(v/9)) % 3 == (if root then 0 else 1)

theorem root_phase (b : Bool) : model b 0 = b := by cases b <;> decide +kernel

theorem phase_model (b : Bool) : table.eval (model b) = true := by cases b <;> decide +kernel

private def linked (v w : Nat) : Bool :=
  table.any (fun row => row.any (fun l => l.1 == v) && row.any (fun l => l.1 == w))

def Linked (v w : Nat) : Prop :=
  ∃ r ∈ table, ∃ b c : Bool, (v,b) ∈ r ∧ (w,c) ∈ r

private theorem linked_iff {v w : Nat} : linked v w = true ↔ Linked v w := by
  simp only [linked,Linked,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨r,hr,⟨⟨x,b⟩,hx,rfl⟩,⟨⟨y,c⟩,hy,rfl⟩⟩
    exact ⟨r,hr,b,c,hx,hy⟩
  · rintro ⟨r,hr,b,c,hv,hw⟩
    exact ⟨r,hr,⟨(v,b),hv,rfl⟩,⟨(w,c),hw,rfl⟩⟩

private theorem link_symm {v w : Nat} (h : Linked v w) : Linked w v := by
  obtain ⟨r,hr,b,c,hv,hw⟩ := h
  exact ⟨r,hr,c,b,hw,hv⟩

private def axisAway (hole : Nat) : Nat := if hole % 3 = 0 then 1 else 0

private def pathCheck (hole v : Nat) : Bool :=
  let hub := axisAway hole
  let mid := point hub (v/3%3) 0
  let plane := point hub (v/3%3) (v/9)
  (v == hole) || (decide (hub ≠ hole ∧ mid ≠ hole ∧ plane ≠ hole) &&
    linked hub mid && linked mid plane && linked plane v)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private theorem paths_checked :
    (List.range 27).all (fun hole => (List.range 27).all (pathCheck hole)) = true := by
  decide +kernel

private theorem via_hub {hole v : Nat} (hd : hole < 27) (hv : v < 27) (away : v ≠ hole) :
    let hub := axisAway hole
    ∃ mid plane, hub ≠ hole ∧ mid ≠ hole ∧ plane ≠ hole ∧
      Linked hub mid ∧ Linked mid plane ∧ Linked plane v := by
  have yes := List.all_eq_true.mp (List.all_eq_true.mp paths_checked hole (List.mem_range.mpr hd))
    v (List.mem_range.mpr hv)
  simp only [pathCheck,Bool.or_eq_true,beq_iff_eq,away,false_or,Bool.and_eq_true,
    decide_eq_true_eq,linked_iff,and_assoc] at yes
  obtain ⟨dh,dm,dp,first,second,third⟩ := yes
  exact ⟨_,_,dh,dm,dp,first,second,third⟩

theorem connected_away {hole seed : Nat} (hd : hole < 27) (hs : seed < 27) (different : seed ≠ hole)
    {selected : Nat → Prop} (initial : selected seed)
    (spread : ∀ v w, v ≠ hole → w ≠ hole → Linked v w → selected v → selected w) :
    ∀ v < 27, v ≠ hole → selected v := by
  obtain ⟨m,p,dh,dm,dp,first,second,third⟩ := via_hub hd hs different
  have atHub := spread m (axisAway hole) dm dh (link_symm first)
    (spread p m dp dm (link_symm second) (spread seed p different dp (link_symm third) initial))
  intro v hv away
  obtain ⟨m',p',_,dm',dp',first',second',third'⟩ := via_hub hd hv away
  exact spread p' v dp' away third' (spread m' p' dm' dp' second' (spread _ m' dh dm' first' atHub))

end CanonicalResidual.PortedCube

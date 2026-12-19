import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignScopeClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Iteration
set_option maxHeartbeats 3500000

def mixedWires (ns : List Nat) (u : Nat) : Charges :=
  if ns.contains u then [(2*u,2)] else [(2*u,1),(2*u+1,-1)]

def mixedInduced (ns : List Nat) (a : Nat→Bool) (u : Nat) : Int :=
  if ns.contains u then signOfBool a (2*u) else induced a u

def wireValue (a : Nat→Bool) (ws : Charges) : Int :=
  (ws.map fun w=>w.2*signOfBool a w.1).sum

theorem mixed_induced_valid (ns : List Nat) (a : Nat→Bool) :
    Ternary (mixedInduced ns a) ∧ signScopeHolds ns (mixedInduced ns a) := by
  constructor
  · intro u
    by_cases h : u∈ns
    · simpa [mixedInduced,h] using sign_ternary (sign_of_bool_valid a) (2*u)
    · simpa [mixedInduced,h] using induced_valid a u
  · intro u um
    rcases sign_of_bool_valid a (2*u) with z|z <;> simp [mixedInduced,um,z]

theorem mixed_induced_encode (ns : List Nat) {s : Nat→Int} (valid : Ternary s) (scope : signScopeHolds ns s) :
    mixedInduced ns (encodeSpins s)=s := by
  funext u
  by_cases h : u∈ns
  · have nz := scope u h
    have even : 2*u%2=0 := by omega
    have half : 2*u/2=u := by omega
    rw [mixedInduced,ite_eq_left (List.contains_iff_mem.mpr h)]
    rcases valid u with z|z|z
    · simp [signOfBool,encodeSpins,even,half,z]
    · exact (nz z).elim
    · simp [signOfBool,encodeSpins,even,half,z]
  · rw [mixedInduced,ite_eq_right (by simpa [List.contains_iff_mem] using h),induced_encode s valid]

theorem mixed_wires_read (ns : List Nat) (a : Nat→Bool) (u : Nat) :
    wireValue a (mixedWires ns u)=2*mixedInduced ns a u := by
  by_cases h : u∈ns
  · simp [wireValue,mixedWires,mixedInduced,h]
  · cases x : a (2*u) <;> cases y : a (2*u+1) <;>
      norm_num [wireValue,mixedWires,mixedInduced,h,signOfBool,induced,difference,pairOf,x,y]

def mixedUnaryRows (ns : List Nat) (d : Nat×Int) : List Coupling :=
  if ns.contains d.1 then [] else [((2*d.1,2*d.1+1),-2*d.2)]

def mixedUnaryConstant (ns : List Nat) (d : Nat×Int) : Int :=
  if ns.contains d.1 then 4*d.2 else 2*d.2

def mixedCrossRows (w : Int) (ls rs : Charges) : List Coupling :=
  ls.flatMap fun l=>rs.map fun r=>((l.1,r.1),w*l.2*r.2)

def mixedBondRows (ns : List Nat) (w : Coupling) : List Coupling :=
  mixedCrossRows w.2 (mixedWires ns w.1.1) (mixedWires ns w.1.2)

def mixedCompile (ns : List Nat) (m : Model) : List Coupling :=
  m.1.flatMap (mixedUnaryRows ns)++m.2.flatMap (mixedBondRows ns)

def mixedConstant (ns : List Nat) (bs : Charges) : Int :=
  (bs.map (mixedUnaryConstant ns)).sum

def mixedEnergy (ns : List Nat) (p : ThresholdModel) : Energy :=
  (4*p.2-mixedConstant ns p.1.1-1,mixedCompile ns p.1)

private theorem mixed_eval_append (a : Nat→Bool) (xs ys : List Coupling) :
    evalInteger (xs++ys) a=evalInteger xs a+evalInteger ys a := by
  simp [evalInteger,List.map_append,List.sum_append]

theorem mixed_unary_row_cost (ns : List Nat) (d : Nat×Int) (a : Nat→Bool) :
    evalInteger (mixedUnaryRows ns d) a+mixedUnaryConstant ns d=4*unary (mixedInduced ns a) d := by
  by_cases h : d.1∈ns
  · cases x : a (2*d.1) <;>
      norm_num [mixedUnaryRows,mixedUnaryConstant,mixedInduced,h,evalInteger,unary,signOfBool,x]
  · cases x : a (2*d.1) <;> cases y : a (2*d.1+1) <;>
      norm_num [mixedUnaryRows,mixedUnaryConstant,mixedInduced,h,evalInteger,unary,intSpin,induced,difference,pairOf,x,y] <;> ring

private theorem mixed_bond_read (w : Int) (l r : Nat×Int) (a : Nat→Bool) :
    intSpin (a l.1==a r.1) (w*l.2*r.2)=w*(l.2*signOfBool a l.1)*(r.2*signOfBool a r.1) := by
  cases h : a l.1 <;> cases k : a r.1 <;> simp [intSpin,signOfBool,h,k]

private theorem mixed_cross_one (w : Int) (l : Nat×Int) (rs : Charges) (a : Nat→Bool) :
    evalInteger (rs.map fun r=>((l.1,r.1),w*l.2*r.2)) a=w*(l.2*signOfBool a l.1)*wireValue a rs := by
  induction rs with
  | nil => simp [evalInteger,wireValue]
  | cons r rs ih =>
    change intSpin (a l.1==a r.1) (w*l.2*r.2)+evalInteger (rs.map fun r=>((l.1,r.1),w*l.2*r.2)) a=_
    rw [ih,mixed_bond_read]
    simp only [wireValue,List.map_cons,List.sum_cons]
    ring

theorem mixed_cross_cost (w : Int) (ls rs : Charges) (a : Nat→Bool) :
    evalInteger (mixedCrossRows w ls rs) a=w*wireValue a ls*wireValue a rs := by
  induction ls with
  | nil => simp [mixedCrossRows,wireValue,evalInteger]
  | cons l ls ih =>
    change evalInteger ((rs.map fun r=>((l.1,r.1),w*l.2*r.2))++mixedCrossRows w ls rs) a=_
    rw [mixed_eval_append,mixed_cross_one,ih]
    simp only [wireValue,List.map_cons,List.sum_cons]
    ring

theorem mixed_bond_row_cost (ns : List Nat) (w : Coupling) (a : Nat→Bool) :
    evalInteger (mixedBondRows ns w) a=4*bond (mixedInduced ns a) w := by
  rw [mixedBondRows,mixed_cross_cost,mixed_wires_read,mixed_wires_read]
  unfold bond
  ring

theorem mixed_compile_cost (ns : List Nat) (m : Model) (a : Nat→Bool) :
    evalInteger (mixedCompile ns m) a+mixedConstant ns m.1=4*energy m (mixedInduced ns a) := by
  have units (bs : Charges) : evalInteger (bs.flatMap (mixedUnaryRows ns)) a+mixedConstant ns bs=
      4*(bs.map (unary (mixedInduced ns a))).sum := by
    induction bs with
    | nil => rfl
    | cons d bs ih =>
      have row := mixed_unary_row_cost ns d a
      rw [List.flatMap_cons,mixed_eval_append]
      simp only [mixedConstant,List.map_cons,List.sum_cons] at ih ⊢
      linarith only [row,ih]
  have links (ws : List Coupling) : evalInteger (ws.flatMap (mixedBondRows ns)) a=
      4*(ws.map (bond (mixedInduced ns a))).sum := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.flatMap_cons,mixed_eval_append,mixed_bond_row_cost,ih,List.map_cons,List.sum_cons]
      ring
  rw [mixedCompile,mixed_eval_append,links,energy]
  linarith only [units m.1]

theorem mixed_energy_exact (ns : List Nat) (p : ThresholdModel) :
    Feasible (mixedEnergy ns p)↔scopedFeasible p ns := by
  constructor
  · rintro ⟨a,h⟩
    rw [← evalInteger_exact] at h
    have paid : evalInteger (mixedCompile ns p.1) a≤4*p.2-mixedConstant ns p.1.1-1 := by
      exact_mod_cast h
    have read := mixed_compile_cost ns p.1 a
    have valid := mixed_induced_valid ns a
    exact ⟨mixedInduced ns a,valid.1,valid.2,by omega⟩
  · rintro ⟨s,valid,scope,paid⟩
    let a := encodeSpins s
    have read := mixed_compile_cost ns p.1 a
    have eq : mixedInduced ns a=s := mixed_induced_encode ns valid scope
    rw [eq] at read
    refine ⟨a,?_⟩
    rw [← evalInteger_exact]
    exact_mod_cast (show evalInteger (mixedCompile ns p.1) a≤4*p.2-mixedConstant ns p.1.1-1 by omega)

theorem mixed_closure_energy_exact (p : ThresholdModel) :
    Feasible (mixedEnergy (scopeClosure p.1) p)↔
      ∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2 :=
  (mixed_energy_exact _ _).trans (scope_closure_feasible p)

theorem mixed_wire_no_second {ns : List Nat} {u : Nat} (um : u∈ns) {v : Nat} {r : Nat×Int}
    (mem : r∈mixedWires ns v) : r.1≠2*u+1 := by
  by_cases h : v∈ns
  · have eq : r=(2*v,2) := by simpa [mixedWires,h] using mem
    rw [eq]
    omega
  · have eq : r=(2*v,1)∨r=(2*v+1,-1) := by simpa [mixedWires,h] using mem
    rcases eq with rfl|rfl
    · omega
    · intro same
      have vu : v=u := by omega
      exact h (vu ▸ um)

theorem mixed_compile_no_second {ns : List Nat} {u : Nat} (um : u∈ns) {m : Model} {w : Coupling}
    (mem : w∈mixedCompile ns m) : w.1.1≠2*u+1 ∧ w.1.2≠2*u+1 := by
  rcases List.mem_append.mp mem with unit|edge
  · obtain ⟨d,_,hit⟩ := List.mem_flatMap.mp unit
    by_cases h : d.1∈ns
    · simp [mixedUnaryRows,h] at hit
    · have eq : w=((2*d.1,2*d.1+1),-2*d.2) := by simpa [mixedUnaryRows,h] using hit
      rw [eq]
      change 2*d.1≠2*u+1 ∧ 2*d.1+1≠2*u+1
      refine ⟨by omega,?_⟩
      intro same
      have du : d.1=u := by omega
      exact h (du ▸ um)
  · obtain ⟨b,_,hit⟩ := List.mem_flatMap.mp edge
    obtain ⟨l,lm,lr⟩ := List.mem_flatMap.mp hit
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp lr
    exact ⟨mixed_wire_no_second um lm,mixed_wire_no_second um rm⟩

theorem mixed_compile_live_no_second {ns : List Nat} {u : Nat} (um : u∈ns) (m : Model) :
    2*u+1∉liveNames (mixedCompile ns m) := by
  intro hit
  obtain ⟨w,wm,eq⟩ := Iteration.live_hit.mp hit
  obtain ⟨l,r⟩ := mixed_compile_no_second um wm
  exact eq.elim (fun e=>l e.symm) (fun e=>r e.symm)

theorem mixed_bond_rows_length (ns : List Nat) (w : Coupling) :
    (mixedBondRows ns w).length=(mixedWires ns w.1.1).length*(mixedWires ns w.1.2).length := by
  unfold mixedBondRows
  generalize mixedWires ns w.1.1=ls
  generalize mixedWires ns w.1.2=rs
  induction ls with
  | nil => simp [mixedCrossRows]
  | cons d ls ih =>
    simp only [mixedCrossRows,List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    change (rs.length+(mixedCrossRows w.2 ls rs).length)=_
    rw [ih]
    simp [Nat.add_mul,Nat.add_comm]

def mixedPartialControl : Model := ([(1,10)],[((0,1),3)])

theorem mixed_partial_control : scopeClosure mixedPartialControl=[0] ∧
    (mixedCompile (scopeClosure mixedPartialControl) mixedPartialControl).length=3 ∧
    (compile mixedPartialControl).length=5 := by decide

#print axioms mixed_induced_encode
#print axioms mixed_compile_cost
#print axioms mixed_closure_energy_exact
#print axioms mixed_compile_live_no_second
#print axioms mixed_bond_rows_length
#print axioms mixed_partial_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

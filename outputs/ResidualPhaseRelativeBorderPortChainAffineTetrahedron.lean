import ResidualPhaseRelativeBorderPortChainAffineFrame

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.AffineFrame

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Cslib.BitString

def parityTable (ns : List Nat) (b : Bool) : Constraint Table Nat :=
  ⟨⟨3,(bitWords 3).filter (fun w => wordParity w==b)⟩,ns⟩

def tetrahedron (charge : Bool) : Tables :=
  [parityTable [0,1,2] false,parityTable [0,3,4] false,parityTable [1,3,5] false,
    parityTable [2,4,5] charge]

private theorem parity_law {ns : List Nat} (len : ns.length=3) (b : Bool) :
    ⟨ns,b⟩∈block (parityTable ns b) := by
  have width : (parityTable ns b).scope.length≤3 := len.le
  have formed : (parityTable ns b).rel.wellFormed=true := by
    apply Table.wellFormed_eq_true.mpr
    intro w hw
    exact (mem_bitWords 3 w).mp (List.mem_filter.mp hw).1
  apply full_law width formed len.symm
  intro w hw
  exact beq_iff_eq.mp (List.mem_filter.mp hw).2

private theorem even_occurrences (a b c d e f : Bool)
    (t0 : a+b+c=false) (t1 : a+d+e=false) (t2 : b+d+f=false) (t3 : c+e+f=true) : False := by
  have rule : ∀ a b c d e f : Bool, a+b+c=false → a+d+e=false → b+d+f=false →
      c+e+f=true → False := by decide
  exact rule a b c d e f t0 t1 t2 t3

theorem tetrahedron_odd_board : ¬ XORSAT.Satisfiable (board (tetrahedron true)) := by
  rintro ⟨a,model⟩
  have take {ns : List Nat} (len : ns.length=3) {b : Bool} (used : parityTable ns b∈tetrahedron true) :
      (AffineEquation.mk ns b).Holds a :=
    model _ (List.mem_flatMap.mpr ⟨_,used,parity_law len b⟩)
  have t0 := take (ns := [0,1,2]) rfl (b := false) (by simp [tetrahedron])
  have t1 := take (ns := [0,3,4]) rfl (b := false) (by simp [tetrahedron])
  have t2 := take (ns := [1,3,5]) rfl (b := false) (by simp [tetrahedron])
  have t3 := take (ns := [2,4,5]) rfl (b := true) (by simp [tetrahedron])
  simp only [AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at t0 t1 t2 t3
  exact even_occurrences _ _ _ _ _ _ (by simpa only [add_assoc] using t0)
    (by simpa only [add_assoc] using t1) (by simpa only [add_assoc] using t2)
    (by simpa only [add_assoc] using t3)

theorem tetrahedron_odd_rejected : direct (tetrahedron true)=some false := by
  apply direct_rejects_board
  exact Bool.eq_false_iff.mpr (fun live => tetrahedron_odd_board ((XORSAT.solve_eq_true_iff _).mp live))

theorem tetrahedron_even_accepted : direct (tetrahedron false)=some true := by
  have witness : (tetrahedron false).eval Table.sem (fun _ => false)=true := by decide
  exact direct_accepts_board ((XORSAT.solve_eq_true_iff _).mpr ⟨_,board_sound witness⟩) (by decide)

private def frame (q : CNF Nat) (charge : Bool) : RowPair.Framed := (q,tetrahedron charge)

private def atTable (b : Bool) (i : Fin 4) : RowPair.IndexedTable :=
  ⟨(tetrahedron b)[i.val]'(i.isLt),i.val⟩

private theorem indexed (b : Bool) (i : Fin 4) : atTable b i∈(tetrahedron b).zipIdx := by
  apply List.mk_mem_zipIdx_iff_getElem?.mpr
  exact List.getElem?_eq_some_iff.mpr ⟨i.isLt,rfl⟩

private theorem indexed_cases {b : Bool} {t : RowPair.IndexedTable} (used : t∈(tetrahedron b).zipIdx) :
    ∃ i : Fin 4, t=atTable b i := by
  obtain ⟨c,j⟩ := t
  obtain ⟨bound,value⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp used)
  exact ⟨⟨j,by simpa [tetrahedron] using bound⟩,Prod.ext value.symm rfl⟩

private def conflict (c d : Constraint Table Nat) : Bool :=
  c.rel.rows.zipIdx.any fun w => d.rel.rows.zipIdx.any fun z =>
    (c.scope.zip w.1).any (fun p => (d.scope.zip z.1).contains (p.1,!p.2))

set_option maxHeartbeats 650000 in
private theorem some_conflict (b : Bool) (i j : Fin 4) (different : i≠j) :
    conflict (atTable b i).1 (atTable b j).1=true := by
  cases b <;> fin_cases i <;> fin_cases j <;> (first | exact (different rfl).elim | decide)

set_option maxHeartbeats 700000 in
private theorem touch {q : CNF Nat} (binary : ProjectedPins.Binary q)
    (b : Bool) (i j : Fin 4) (different : i≠j) :
    ChoicePair.touches (RowPair.compile (frame q b)).2 (RowPair.domain (atTable b i))
      (RowPair.domain (atTable b j))=true := by
  let c := atTable b i
  let d := atTable b j
  have found := some_conflict b i j different
  obtain ⟨⟨w,k⟩,ha,rest⟩ := List.any_eq_true.mp found
  obtain ⟨⟨z,l⟩,hb,hs⟩ := List.any_eq_true.mp rest
  obtain ⟨⟨v,x⟩,left,right⟩ := List.any_eq_true.mp hs
  have included (t : RowPair.IndexedTable) {w : List Bool} {k : Nat}
      (used : (w,k)∈t.1.rel.rows.zipIdx) : (k,true)∈(RowPair.domain t).1 :=
    List.mem_map_of_mem (f := fun x => (x.2,true)) used
  apply List.any_eq_true.mpr
  refine ⟨(k,true),included c ha,List.any_eq_true.mpr ⟨(l,true),included d hb,?_⟩⟩
  have e := RowPair.offer_mem_pool (indexed b i) (l := (k,true)) (List.mk_mem_zipIdx_iff_getElem?.mp ha) rfl
  have g := RowPair.offer_mem_pool (indexed b j) (l := (l,true)) (List.mk_mem_zipIdx_iff_getElem?.mp hb) rfl
  have denied : ChoicePair.allowed (RowPair.compile (frame q b)).2
      (ChoicePair.offer (RowPair.domain c) (k,true)) (ChoicePair.offer (RowPair.domain d) (l,true))=false := by
    apply Bool.eq_false_iff.mpr
    intro allows
    have viable := (RowPair.allowed_exact (p := frame q b) binary e g).mp allows
    obtain ⟨a,_,holds⟩ :=
      (ProjectedPins.viable_exact binary (c.1.scope.zip w++d.1.scope.zip z)).mp viable
    have hx : a v=x := holds (v,x) (List.mem_append_left _ left)
    have hn : a v= !x := holds (v,!x) (List.mem_append_right _ (List.contains_iff_mem.mp right))
    cases x <;> simp_all
  simpa [c,d] using denied

private theorem all_domains {q : CNF Nat} {b : Bool} {r : ChoicePair.Domain}
    (used : r∈(RowPair.compile (frame q b)).1) :
    ∃ i : Fin 4, r=RowPair.domain (atTable b i) := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
  obtain ⟨i,rfl⟩ := indexed_cases ht
  exact ⟨i,rfl⟩

private theorem framed_declines {q : CNF Nat} (binary : ProjectedPins.Binary q) (sat : q.Satisfiable)
    (b : Bool) : RowPair.execute (frame q b)=none := by
  let s := RowPair.compile (frame q b)
  have allNeighbors (r : ChoicePair.Domain) (used : r∈s.1) :
      ChoicePair.neighbors s.2 r (ChoicePair.others s.1 r)=ChoicePair.others s.1 r := by
    apply List.filter_eq_self.mpr
    intro d hd
    obtain ⟨live,different⟩ := List.mem_filter.mp hd
    obtain ⟨i,rfl⟩ := all_domains used
    obtain ⟨j,rfl⟩ := all_domains live
    exact touch binary b i j (fun h => (bne_iff_ne.mp different) (by rw [h]))
  have otherCount (r : ChoicePair.Domain) (used : r∈s.1) : (ChoicePair.others s.1 r).length=3 := by
    obtain ⟨i,rfl⟩ := all_domains used
    change (ChoicePair.others ((tetrahedron b).zipIdx.map RowPair.domain) (RowPair.domain (atTable b i))).length=3
    cases b <;> fin_cases i <;> decide
  have stop : ChoicePair.pick s=none := by
    apply List.find?_eq_none.mpr
    intro r used
    unfold ChoicePair.eligible
    rw [allNeighbors r used,otherCount r used]
    decide
  have unchanged : ChoicePair.advance s=s := by simp [ChoicePair.advance,stop]
  have iterates (n : Nat) : ChoicePair.advance^[n] s=s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,unchanged]
  have sweep : ChoicePair.sweep s=s := iterates _
  have nonempty : ChoicePair.emptyDomain s=false := by
    change ((tetrahedron b).zipIdx.map RowPair.domain).any (fun r => r.1.isEmpty)=false
    cases b <;> decide
  have still : s.1.isEmpty=false := by
    change ((tetrahedron b).zipIdx.map RowPair.domain).isEmpty=false
    cases b <;> decide
  have yes : TwoSAT.solve (frame q b).1=true := (TwoSAT.solve_eq_true_iff _).mpr ⟨binary,sat⟩
  change (if TwoSAT.solve (frame q b).1 then (ChoicePair.decideResidual (ChoicePair.sweep s)).map (!·)
    else some false)=none
  simp [yes,sweep,ChoicePair.decideResidual,nonempty,still]

private def tautAt (v : Nat) : CNF Nat := [[(v,true),(v,false)],[(v,false),(v,true)]]

private theorem shadow_all (charge : Bool) (a : Nat → Bool) :
    (ProjectedPins.shadow (tetrahedron charge)).eval a=true := by
  have terms : ProjectedPins.shadow (tetrahedron charge)=(tetrahedron charge).vars.flatMap tautAt := by
    cases charge <;> decide
  rw [terms]
  apply (CNF.eval_flatMap_eq_true_iff ..).mpr
  intro v _
  cases bit : a v <;> simp [tautAt,Clause.eval_cons,bit]

attribute [local irreducible] BinaryInterface.exterior

private theorem boundary_all (charge : Bool) (a : Nat → Bool) :
    (BinaryInterface.boundary (tetrahedron charge)).eval a=true :=
  (BinaryInterface.exterior_exact (ProjectedPins.shadow_binary _) _ a).mpr
    ⟨a,shadow_all charge a,fun _ _ => rfl⟩

private theorem word_realized {names : List Nat} {w : List Bool} (distinct : names.Nodup)
    (len : w.length=names.length) : ∃ a : Nat → Bool, names.zip w=names.map (fun v => (v,a v)) := by
  induction names generalizing w with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons v vs ih =>
    cases w with
    | nil => simp at len
    | cons b bs =>
      obtain ⟨outside,unique⟩ := List.nodup_cons.mp distinct
      obtain ⟨a,eq⟩ := ih unique (Nat.succ.inj len)
      let x := Function.update a v b
      have rest : vs.map (fun u => (u,x u))=vs.map (fun u => (u,a u)) := by
        apply List.map_congr_left
        intro u hu
        have other : u≠v := by intro same; exact outside (by simpa only [same] using hu)
        exact congrArg (u,·) (Function.update_of_ne other _ _)
      refine ⟨x,?_⟩
      change (v,b)::(vs.zip bs)=(v,x v)::(vs.map (fun u => (u,x u)))
      rw [eq,rest]
      simp [x]

theorem tetrahedron_rows_survive (charge : Bool) : (BinaryInterface.prepare (tetrahedron charge)).2=tetrahedron charge := by
  let f := tetrahedron charge
  let q := BinaryInterface.boundary f
  have residue : BinaryInterface.hard f=f := by cases charge <;> decide
  have valid (c : Constraint Table Nat) (hc : c∈f) :
      c.scope.Nodup ∧ c.rel.wellFormed=true ∧ c.rel.arity=c.scope.length := by
    change c∈tetrahedron charge at hc
    simp only [tetrahedron,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> cases charge <;> decide
  have keep (c : Constraint Table Nat) (hc : c∈f) (w : List Bool) (hw : w∈c.rel.rows) :
      BinaryInterface.trimRow q c w=true := by
    obtain ⟨different,formed,arity⟩ := valid c hc
    have length := (Table.wellFormed_eq_true.mp formed w hw).trans arity
    obtain ⟨a,eq⟩ := word_realized different length
    apply (ProjectedPins.viable_exact (q := q) (BinaryInterface.prepare_binary f) (c.scope.zip w)).mpr
    refine ⟨a,boundary_all charge a,?_⟩
    intro l hl
    rw [eq] at hl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    rfl
  change (BinaryInterface.hard f).map (BinaryInterface.trimTable q)=f
  rw [residue]
  have stays (c : Constraint Table Nat) (hc : c∈f) : BinaryInterface.trimTable q c=id c := by
    have rows := List.filter_eq_self.mpr (fun w hw => keep c hc w hw)
    obtain ⟨⟨arity,ws⟩,scope⟩ := c
    unfold BinaryInterface.trimTable
    rw [rows]
    rfl
  exact (List.map_congr_left stays).trans (List.map_id _)

theorem tetrahedron_pair_route_declines (charge : Bool) :
    RowPair.execute (BinaryInterface.prepare (tetrahedron charge))=none := by
  have eq : BinaryInterface.prepare (tetrahedron charge)=
      frame (BinaryInterface.boundary (tetrahedron charge)) charge :=
    Prod.ext rfl (tetrahedron_rows_survive charge)
  rw [eq]
  exact framed_declines (BinaryInterface.prepare_binary _) ⟨fun _ => false,boundary_all charge _⟩ charge

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.AffineFrame

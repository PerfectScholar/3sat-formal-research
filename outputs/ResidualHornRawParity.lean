import ResidualHornCliqueRowsBounds

/-! Encode each affine row by ternary parity gates between consecutive prefixParity
readings. Endpoints remain ordinary unit clauses. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.RawParity

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)

set_option maxHeartbeats 2600000
set_option maxRecDepth 17000

def evenName (v : Nat) : Nat := 2*v

def stride (F : Equations) : Nat := (F.flatMap AffineEquation.vars).length+1

def carry (F : Equations) (i j : Nat) : Nat := 2*(i*stride F+j)+1

def ordinary (f : CNF Nat) : CNF Nat :=
  f.map fun r => r.map fun l => (evenName l.1,l.2)

def gate (F : Equations) (i : Nat) (p : Nat × Nat) : AffineCertificate.Gate :=
  (evenName p.1,carry F i p.2,carry F i (p.2+1),false)

def rowGates (F : Equations) (p : Eqn × Nat) : CNF Nat :=
  p.1.vars.zipIdx.flatMap fun v => AffineCertificate.rows (gate F p.2 v)

def gates (F : Equations) : CNF Nat :=
  F.zipIdx.flatMap (rowGates F)

def rowPins (F : Equations) (p : Eqn × Nat) : CNF Nat :=
  [[(carry F p.2 0,false)],[(carry F p.2 p.1.vars.length,p.1.rhs)]]

def pins (F : Equations) : CNF Nat := F.zipIdx.flatMap (rowPins F)

def raw (q : Mixed) : CNF Nat := gates q.1 ++ (pins q.1 ++ ordinary q.2)

def prefixParity (e : Eqn) (a : Assignment) (j : Nat) : Bool :=
  ((e.vars.take j).map fun v => a (evenName v)).sum

def summaryRow (F : Equations) (p : Eqn × Nat) : Eqn :=
  ⟨p.1.vars.map evenName ++ [carry F p.2 0,carry F p.2 p.1.vars.length],false⟩

def summary (F : Equations) : Equations := F.zipIdx.map (summaryRow F)

def Exposed (F : Equations) (v : Nat) : Prop :=
  v % 2 = 0 ∨ ∃ (i : Nat) (hi : i < F.length),
    v = carry F i 0 ∨ v = carry F i F[i].vars.length

def restore (F : Equations) (a : Assignment) : Assignment := fun v =>
  if v % 2 = 0 then a v else
    let i := (v/2)/stride F
    let j := (v/2)%stride F
    a (carry F i 0) + prefixParity ((F[i]?).getD ⟨[],false⟩) a j

theorem stride_pos (F : Equations) : 0 < stride F := by simp [stride]

private theorem vars_length {F : Equations} {e : Eqn} (he : e ∈ F) :
    e.vars.length ≤ (F.flatMap AffineEquation.vars).length := by
  induction F with
  | nil => simp at he
  | cons f F ih =>
    rcases List.mem_cons.mp he with rfl | h
    · simp
    · simp only [List.flatMap_cons,List.length_append]
      exact (ih h).trans (Nat.le_add_left _ _)

theorem row_inside (F : Equations) (i : Nat) (hi : i < F.length) :
    F[i].vars.length < stride F := by
  exact Nat.lt_succ_of_le (vars_length (List.getElem_mem hi))

private theorem indexed {α : Type} {xs : List α} {p : α × Nat} (hp : p ∈ xs.zipIdx) :
    ∃ hi : p.2 < xs.length, xs[p.2] = p.1 :=
  List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)

private theorem indexed_at {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    (xs[i],i) ∈ xs.zipIdx :=
  List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)

theorem restore_even (F : Equations) (a : Assignment) (v : Nat) :
    restore F a (evenName v) = a (evenName v) := by simp [restore,evenName]

theorem restore_carry (F : Equations) (a : Assignment) {i j : Nat}
    (hi : i < F.length) (hj : j < stride F) :
    restore F a (carry F i j) = a (carry F i 0) + prefixParity F[i] a j := by
  have half : carry F i j / 2 = i*stride F+j := by unfold carry; omega
  have odd : carry F i j % 2 ≠ 0 := by unfold carry; omega
  have left : (i*stride F+j)/stride F = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div (stride_pos F),Nat.div_eq_of_lt hj,Nat.add_zero]
  have right : (i*stride F+j)%stride F = j := by
    simp [Nat.add_mod,Nat.mul_mod_left,Nat.mod_eq_of_lt hj]
  simp [restore,odd,half,left,right,List.getElem?_eq_getElem hi]

private theorem prefix_succ (e : Eqn) (a : Assignment) {j : Nat} (hj : j < e.vars.length) :
    prefixParity e a (j+1) = prefixParity e a j + a (evenName e.vars[j]) := by
  simp only [prefixParity,List.take_succ_eq_append_getElem hj,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

private theorem step_iff (F : Equations) (i v j : Nat) (a : Assignment) :
    (AffineCertificate.rows (gate F i (v,j))).eval a = true ↔
      a (carry F i (j+1)) = a (carry F i j) + a (evenName v) := by
  rw [AffineCertificate.rows_equation]
  change a (evenName v) + (a (carry F i j) + (a (carry F i (j+1)) + 0)) = false ↔ _
  generalize a (evenName v) = l
  generalize a (carry F i j) = x
  generalize a (carry F i (j+1)) = y
  cases l <;> cases x <;> cases y <;> decide

theorem gates_exact (F : Equations) (a : Assignment) :
    (gates F).eval a = true ↔ ∀ (i : Nat) (hi : i < F.length) (j : Nat) (hj : j < F[i].vars.length),
      a (carry F i (j+1)) = a (carry F i j) + a (evenName F[i].vars[j]) := by
  constructor
  · intro g i hi j hj
    apply (step_iff F i _ j a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    exact (CNF.eval_eq_true_iff ..).mp g c
      (List.mem_flatMap.mpr ⟨(F[i],i),indexed_at F hi,
        List.mem_flatMap.mpr ⟨(F[i].vars[j],j),indexed_at F[i].vars hj,hc⟩⟩)
  · intro steps
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨⟨e,i⟩,he,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨hi,eq⟩ := indexed he
    dsimp only at eq
    rw [← eq] at hc
    obtain ⟨⟨v,j⟩,hv,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨hj,eq⟩ := indexed hv
    dsimp only at eq
    rw [← eq] at hc
    exact (CNF.eval_eq_true_iff ..).mp ((step_iff F i _ j a).mpr (steps i hi j hj)) c hc

theorem restore_gates (F : Equations) (a : Assignment) : (gates F).eval (restore F a) = true := by
  apply (gates_exact F _).mpr
  intro i hi j hj
  have next : j+1 < stride F := (Nat.succ_le_of_lt hj).trans_lt (row_inside F i hi)
  rw [restore_carry F a hi next,restore_carry F a hi (by omega),restore_even,prefix_succ _ _ hj,add_assoc]

theorem gates_prefix {F : Equations} {a : Assignment} (hg : (gates F).eval a = true)
    {i : Nat} (hi : i < F.length) (j : Nat) (hj : j ≤ F[i].vars.length) :
    a (carry F i j) = a (carry F i 0) + prefixParity F[i] a j := by
  induction j with
  | zero => simp [prefixParity]
  | succ j ih =>
    have prev : j < F[i].vars.length := by omega
    rw [(gates_exact F a).mp hg i hi j prev,ih (by omega),prefix_succ _ _ prev,add_assoc]

theorem summary_exact (F : Equations) (a : Assignment) :
    (summary F).Holds a ↔ ∀ (i : Nat) (hi : i < F.length),
      a (carry F i F[i].vars.length) = a (carry F i 0) + prefixParity F[i] a F[i].vars.length := by
  have one (i : Nat) (hi : i < F.length) : (summaryRow F (F[i],i)).Holds a ↔
      a (carry F i F[i].vars.length) = a (carry F i 0) + prefixParity F[i] a F[i].vars.length := by
    simp only [summaryRow,AffineEquation.Holds,List.map_append,List.map_map,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,prefixParity,List.take_length]
    have algebra (x y z : Bool) : x + (z + y) = false ↔ y = z + x := by
      cases x <;> cases y <;> cases z <;> decide
    exact algebra _ _ _
  constructor
  · intro rows i hi
    exact (one i hi).mp (rows _ (List.mem_map_of_mem (indexed_at F hi)))
  · intro ends e he
    obtain ⟨⟨r,i⟩,hr,rfl⟩ := List.mem_map.mp he
    obtain ⟨hi,eq⟩ := indexed hr
    dsimp only at eq
    rw [← eq]
    exact (one i hi).mpr (ends i hi)

theorem gates_summary {F : Equations} {a : Assignment} (hg : (gates F).eval a = true) :
    (summary F).Holds a :=
  (summary_exact F a).mpr fun _i hi => gates_prefix hg hi _ le_rfl

theorem restore_exposed {F : Equations} {a : Assignment} (model : (summary F).Holds a)
    {v : Nat} (exterior : Exposed F v) : restore F a v = a v := by
  rcases exterior with front | ⟨i,hi,atStart | atEnd⟩
  · simp [restore,front]
  · rw [atStart,restore_carry F a hi (stride_pos F)]
    simp [prefixParity]
  · rw [atEnd,restore_carry F a hi (row_inside F i hi)]
    exact ((summary_exact F a).mp model i hi).symm

theorem pins_exact (F : Equations) (a : Assignment) :
    (pins F).eval a = true ↔ ∀ (i : Nat) (hi : i < F.length),
      a (carry F i 0) = false ∧ a (carry F i F[i].vars.length) = F[i].rhs := by
  rw [CNF.eval_eq_true_iff]
  simp only [pins,List.forall_mem_flatMap,rowPins,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_mk,beq_iff_eq]
  constructor
  · intro tested i hi
    exact tested (F[i],i) (indexed_at F hi)
  · intro tested p hp
    obtain ⟨e,i⟩ := p
    obtain ⟨hi,eq⟩ := indexed hp
    dsimp only at eq
    rw [← eq]
    exact tested i hi

theorem ordinary_exact (f : CNF Nat) (a : Assignment) :
    (ordinary f).eval a = f.eval (fun v => a (evenName v)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ordinary,CNF.eval_eq_true_iff,List.forall_mem_map,Clause.eval_eq_true_iff]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨l,hl,hit⟩
    obtain ⟨lit,listed,rfl⟩ := List.mem_map.mp hl
    exact ⟨lit,listed,hit⟩
  · rintro ⟨l,hl,hit⟩
    exact ⟨(evenName l.1,l.2),List.mem_map_of_mem hl,hit⟩

theorem raw_exact (p : Mixed) : (raw p).Satisfiable ↔ ∃ a,MixedHolds p a := by
  constructor
  · rintro ⟨b,hb⟩
    simp only [raw,CNF.eval_append,Bool.and_eq_true,pins_exact,ordinary_exact] at hb
    refine ⟨fun v => b (evenName v),?_ ,hb.2.2⟩
    intro r hr
    obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp loc
    subst r
    obtain ⟨start,stop⟩ := hb.2.1 i hi
    have chain := gates_prefix hb.1 hi p.1[i].vars.length (le_refl _)
    rw [start,stop,← Bool.zero_eq_false,zero_add] at chain
    simpa [prefixParity,AffineEquation.Holds] using chain.symm
  · rintro ⟨a,affine,ordinaryHolds⟩
    let b : Assignment := fun v => if v%2 = 0 then a (v/2) else false
    have reads (v : Nat) : b (evenName v) = a v := by simp [b,evenName]
    refine ⟨restore p.1 b,?_⟩
    simp only [raw,CNF.eval_append,Bool.and_eq_true,pins_exact,ordinary_exact,restore_even,reads]
    refine ⟨restore_gates ..,?_,ordinaryHolds⟩
    intro i hi
    have start : b (carry p.1 i 0) = false := by
      have odd : carry p.1 i 0 % 2 ≠ 0 := by unfold carry; omega
      simp [b,odd]
    have rhs := affine p.1[i] (List.getElem_mem hi)
    rw [restore_carry p.1 b hi (stride_pos _),restore_carry p.1 b hi (row_inside _ _ hi),start]
    refine ⟨rfl,?_⟩
    simpa [prefixParity,AffineEquation.Holds,← Bool.zero_eq_false,reads] using rhs

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.RawParity

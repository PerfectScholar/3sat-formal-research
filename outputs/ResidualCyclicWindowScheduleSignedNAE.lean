import ResidualCyclicWindowSchedulePaddingBarrier

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleSignedNAE

open Cslib.Logic.PL
open CommonNeighbors (adjacent adjacent_iff)
open CanonicalResidual.NAE.LowOccurrence (Formula)

set_option maxHeartbeats 8000000

def names3 (i : Nat) : List Nat := [i,i+1,i+2]

def sign (flip b : Bool) (v : Nat) : Bool :=
  if flip && (v % 3 == 0) then !b else b

def row (flip b : Bool) (i : Nat) : Clause Nat :=
  (names3 i).map fun v => (v,sign flip b v)

def pair (flip : Bool) (i : Nat) : Formula := [row flip true i,row flip false i]

def sweep (flip : Bool) (n : Nat) : Formula := (List.range (n-2)).flatMap (pair flip)

def family (k : Nat) : Formula := sweep false (3*k) ++ sweep true (3*k)

def input (k : Nat) : CopyQuery := (family k,List.range (3*k),[])

private theorem adjacent_slots (i : Nat) :
    (i%3=0 ∧ (i+1)%3=1 ∧ (i+2)%3=2) ∨
    (i%3=1 ∧ (i+1)%3=2 ∧ (i+2)%3=0) ∨
    (i%3=2 ∧ (i+1)%3=0 ∧ (i+2)%3=1) := by omega

theorem row_mem {n i : Nat} (hi : i+2<n) (flip b : Bool) : row flip b i ∈ sweep flip n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),by cases b <;> simp [pair]⟩

theorem sweep_row {n : Nat} {flip : Bool} {c : Clause Nat} (hc : c ∈ sweep flip n) :
    ∃ i b, i+2<n ∧ c = row flip b i := by
  obtain ⟨i,hi,used⟩ := List.mem_flatMap.mp hc
  have within := List.mem_range.mp hi
  rcases (show c = row flip true i ∨ c = row flip false i by simpa [pair] using used) with h | h
  · exact ⟨i,true,by omega,h⟩
  · exact ⟨i,false,by omega,h⟩

theorem family_row {k : Nat} {c : Clause Nat} (hc : c ∈ family k) :
    ∃ i flip b, i+2<3*k ∧ c = row flip b i := by
  rcases List.mem_append.mp hc with left | right
  · obtain ⟨i,b,hi,e⟩ := sweep_row left
    exact ⟨i,false,b,hi,e⟩
  · obtain ⟨i,b,hi,e⟩ := sweep_row right
    exact ⟨i,true,b,hi,e⟩

theorem row_letter {i x : Nat} {flip b value : Bool} (hx : (x,value) ∈ row flip b i) :
    i ≤ x ∧ x ≤ i+2 := by
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hx
  have same : v = x := congrArg Prod.fst eq
  simp [names3] at hv
  omega

theorem letter_mem {i x : Nat} (lo : i ≤ x) (hi : x ≤ i+2) (flip b : Bool) :
    (x,sign flip b x) ∈ row flip b i := by
  apply List.mem_map_of_mem
  simp only [names3,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem sweep_vars {n : Nat} (enough : 3 ≤ n) (flip : Bool) (x : Nat) :
    x ∈ (sweep flip n).vars ↔ x<n := by
  constructor
  · intro h
    obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp h
    obtain ⟨i,b',last,rfl⟩ := sweep_row hc
    have := row_letter hb
    omega
  · intro hx
    let i := min x (n-3)
    have h1 : i≤x := by omega
    have h2 : x ≤ i+2 := by omega
    have h3 : i+2<n := by omega
    exact CNF.mem_vars.mpr ⟨row flip true i,row_mem h3 _ _,sign flip true x,letter_mem h1 h2 _ _⟩

theorem family_vars {k : Nat} (enough : 2 ≤ k) (x : Nat) :
    x ∈ (family k).vars ↔ x < 3*k := by
  simp only [family,CNF.vars_append,List.mem_append,sweep_vars (n := 3*k) (by omega),or_self]

theorem family_numVars {k : Nat} (enough : 2 ≤ k) : (family k).numVars = 3*k := by
  rw [← CNF.length_distinctVars]
  have support (x : Nat) : x ∈ (family k).distinctVars ↔ x ∈ List.range (3*k) := by
    rw [CNF.mem_distinctVars,family_vars enough,List.mem_range]
  calc
    _ = (List.range (3*k)).length := Nat.le_antisymm
      ((CNF.nodup_distinctVars _).length_le_of_subset fun x => (support x).mp)
      (List.nodup_range.length_le_of_subset fun x => (support x).mpr)
    _ = 3*k := List.length_range

def independent {k : Nat} (bits : Fin k → Bool) (v : Nat) : Bool :=
  if v % 3 = 1 then false else if v % 3 = 2 then true else
    if h : v/3 < k then bits ⟨v/3,h⟩ else false

theorem independent_read {k : Nat} (bits : Fin k → Bool) (i : Fin k) :
    independent bits (3*i.val) = bits i := by
  have index : (3*i.val)/3 = i.val := by omega
  have residue : 3*i.val % 3 = 0 := by omega
  simp only [independent,index,residue,Nat.reduceEqDiff,ite_false,dite_eq_left i.isLt]

private theorem fixed_in_triple (i : Nat) (b : Bool) :
    ∃ v, i ≤ v ∧ v ≤ i+2 ∧ v%3 = (if b then 2 else 1) := by
  rcases adjacent_slots i with r | r | r <;> cases b
  · exact ⟨i+1,by omega,by omega,r.2.1⟩
  · exact ⟨i+2,by omega,by omega,r.2.2⟩
  · exact ⟨i,by omega,by omega,r.1⟩
  · exact ⟨i+1,by omega,by omega,r.2.1⟩
  · exact ⟨i+2,by omega,by omega,r.2.2⟩
  · exact ⟨i,by omega,by omega,r.1⟩

theorem row_model {k : Nat} (bits : Fin k → Bool) (flip b : Bool) (i : Nat) :
    (row flip b i).eval (independent bits) = true := by
  obtain ⟨v,lo,hi,res⟩ := fixed_in_triple i b
  exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,sign flip b v),letter_mem lo hi _ _,by
    cases b <;> simp [independent,sign,res]⟩

theorem sweep_model {k n : Nat} (bits : Fin k → Bool) (flip : Bool) :
    (sweep flip n).eval (independent bits) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,b,_,rfl⟩ := sweep_row hr
  exact row_model bits flip b i

theorem family_model {k : Nat} (bits : Fin k → Bool) : (family k).eval (independent bits) = true := by
  simp [family,sweep_model]

private theorem row_window {n i : Nat} (hi : i+2<n) (flip b : Bool) :
    contained (bagAt (List.range n) i) (row flip b i) = true := by
  have named (j : Nat) (hj : j<n) : nameAt (List.range n) j = j := by
    rw [nameAt,List.length_range,Nat.mod_eq_of_lt hj,List.getD_eq_getElem _ _ (by simpa using hj)]
    exact List.getElem_range _
  have slot0 := named i (by omega)
  have slot1 := named (i+1) (by omega)
  have slot2 := named (i+2) hi
  simp [contained,row,names3,bagAt,names,slot0,slot1,slot2]

private theorem nearby {k x y : Nat} (h : adjacent (family k) x y = true) :
    y ∈ [x-2,x-1,x+1,x+2] := by
  obtain ⟨different,c,hc,⟨a,ha⟩,⟨b,hb⟩⟩ := adjacent_iff.mp h
  obtain ⟨i,flip,c',_,rfl⟩ := family_row hc
  have xNear := row_letter ha
  have yNear := row_letter hb
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem input_certificate {k : Nat} (enough : 2 ≤ k) : copyCertificate (input k) = true := by
  have wide : ((family k).all (fun r => decide (r.length ≤ 3))) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨i,flip,b,_,rfl⟩ := family_row hr
    rfl
  have cover : covers (family k) (List.range (3*k)) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨i,flip,b,hi,rfl⟩ := family_row hr
    exact List.any_eq_true.mpr ⟨_,List.mem_map_of_mem (List.mem_range.mpr (by
      rw [List.length_range]
      omega)),row_window hi _ _⟩
  have localOrder : valid (family k) (List.range (3*k)) = true := by
    have counter : 4 ≤ 3*k := by omega
    have nd : (List.range (3*k)).dedup = List.range (3*k) := List.dedup_eq_self.mpr List.nodup_range
    simp [valid,List.length_range,counter,cover,nd]
  have degree : ((family k).distinctVars.all (fun v => decide ((neighborNames (family k) v).length ≤ 4))) = true := by
    apply List.all_eq_true.mpr
    intro u _
    apply decide_eq_true
    have nd : (neighborNames (family k) u).Nodup := (CNF.nodup_distinctVars _).filter _
    exact nd.length_le_of_subset (fun _ hz => nearby (List.mem_filter.mp hz).2)
  simp [copyCertificate,input,wiredFormula,cycleWires,wide,localOrder,degree]

theorem input_yes {k : Nat} (enough : 2 ≤ k) : input k ∈ cyclicWiredSAT :=
  ⟨input_certificate enough,independent (fun _ => false),
    by simpa [input,wiredFormula,cycleWires] using family_model (k := k) (fun _ => false)⟩

theorem input_quotient (k : Nat) : wireQuotient (input k) = family k := CNF.relabel_id _

#print axioms family_numVars
#print axioms independent_read
#print axioms family_model
#print axioms input_yes
#print axioms input_quotient

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleSignedNAE

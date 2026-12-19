
import ResidualChainPrivateMatchingCover
import ResidualChainPrivateOccurrenceBridge

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MatchingCover.Realization

open Cslib.Logic.PL

set_option maxHeartbeats 1650000

def row (v : Port k) : Nat := 3 * v.1.val + v.2.val

theorem row_injective : Function.Injective (row (k := k)) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ eq
  change 3 * i.val + j.val = 3 * a.val + b.val at eq
  have hj := j.isLt
  have hb := b.isLt
  have sameI : i.val = a.val := by omega
  have sameJ : j.val = b.val := by omega
  exact Prod.ext (Fin.ext sameI) (Fin.ext sameJ)

def name (v : Port k) : Nat := ticket (row v) 0

theorem name_injective : Function.Injective (name (k := k)) := by
  intro v w eq
  have coord : ((row v,0) : ConflictTransversal.Vertex) = (row w,0) := ticketName_injective eq
  exact row_injective (congrArg Prod.fst coord)

def sizes (k : Nat) : Lengths :=
  lengths (List.replicate (3*k) [(0,true),(0,false)])

def pair (v w : Port k) : Clause Nat := [(name v,false),(name w,false)]

def bank (k : Nat) : CNF Nat :=
  (List.finRange k).flatMap fun i => [pair (center i) (left i),pair (center i) (right i)]

def raw (k : Nat) : CNF Nat := formula (sizes k) flag ticket (bank k)

private def allPorts (k : Nat) : List (Port k) :=
  (List.finRange k).flatMap (fun i => (List.finRange 3).map (fun j => (i,j)))

def selectedPorts (pins : Finset (Port k)) : List (Port k) :=
  (allPorts k).filter (fun v => decide (v ∈ pins))

theorem selected_ports_mem (p : Port k) (pins : Finset (Port k)) : p ∈ selectedPorts pins ↔ p ∈ pins := by
  have present : p ∈ allPorts k := by
    apply List.mem_flatMap.mpr
    exact ⟨p.1,by simp,List.mem_map.mpr ⟨p.2,by simp,Prod.eta _⟩⟩
  simp [selectedPorts,present]

def query (pins : Finset (Port k)) : CNF Nat :=
  raw k ++ (selectedPorts pins).map (fun v => [(name v,true)])

private theorem sizes_eq (k : Nat) : sizes k = List.replicate (3*k) 2 := by
  simp [sizes,lengths,List.map_replicate]

private theorem row_bound (v : Port k) : row v < (sizes k).length := by
  rw [sizes_eq,List.length_replicate]
  have hi := v.1.isLt
  have hj := v.2.isLt
  unfold row
  omega

private theorem width_two {k i : Nat} (hi : i < (sizes k).length) : Width (sizes k) i = 2 := by
  change (sizes k).getD i 0 = 2
  rw [sizes_eq,List.getD_eq_getElem _ _ (by simpa only [sizes_eq] using hi),List.getElem_replicate]

private theorem two_rows (i : Fin k) :
    center i ≠ left i ∧ center i ≠ right i := by
  constructor
  · intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.snd h)
  · intro h
    exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.snd h)

private theorem mem_bank {r : Clause Nat} :
    r ∈ bank k ↔ ∃ i : Fin k, r = pair (center i) (left i) ∨ r = pair (center i) (right i) := by
  simp only [bank,List.mem_flatMap,List.mem_finRange,true_and,List.mem_cons,List.not_mem_nil,or_false]

private theorem pair_rows_and_cross (k : Nat) :
    PairRows (sizes k) ticket (bank k) ∧ CrossRows ticket (bank k) := by
  have form {v w : Port k} (other : v ≠ w) :
      ∃ i j a b, i < (sizes k).length ∧ j < Width (sizes k) i ∧
        a < (sizes k).length ∧ b < Width (sizes k) a ∧ i ≠ a ∧
        pair v w = [(ticket i j,false),(ticket a b,false)] := by
    refine ⟨row v,0,row w,0,row_bound v,?_,row_bound w,?_,fun eq => other (row_injective eq),rfl⟩
    · rw [width_two (row_bound v)]; decide
    · rw [width_two (row_bound w)]; decide
  have every (r : Clause Nat) (used : r ∈ bank k) :
      ∃ i j a b, i < (sizes k).length ∧ j < Width (sizes k) i ∧
        a < (sizes k).length ∧ b < Width (sizes k) a ∧ i ≠ a ∧
        r = [(ticket i j,false),(ticket a b,false)] := by
    obtain ⟨i,picked | picked⟩ := mem_bank.mp used
    · rw [picked]; exact form (two_rows i).1
    · rw [picked]; exact form (two_rows i).2
  constructor
  · intro r used
    obtain ⟨i,j,a,b,hi,hj,ha,hb,apart,eq⟩ := every r used
    exact ⟨i,hi,j,hj,a,ha,b,hb,.inl apart,eq⟩
  · intro r used
    obtain ⟨i,j,a,b,_,_,_,_,apart,eq⟩ := every r used
    exact ⟨i,j,a,b,apart,eq⟩

private theorem only_bank {x y : Nat} (used : [(x,false),(y,false)] ∈ raw k) :
    [(x,false),(y,false)] ∈ bank k := by
  rcases List.mem_append.mp used with before | hit
  · rcases List.mem_append.mp before with ends | steps
    · rcases List.mem_append.mp ends with roots | stops
      · obtain ⟨i,_,eq⟩ := List.mem_map.mp roots
        have len := congrArg List.length eq
        simp at len
      · obtain ⟨i,_,eq⟩ := List.mem_map.mp stops
        have len := congrArg List.length eq
        simp at len
    · obtain ⟨e,_,eq⟩ := List.mem_map.mp steps
      have len := congrArg List.length eq
      simp [sourceClause] at len
  · exact hit

private def block (i : Fin k) : List Nat :=
  [name (center i),name (left i),name (right i)]

private theorem block_index {i j : Fin k} {x : Nat} (atI : x ∈ block i) (atJ : x ∈ block j) : i = j := by
  obtain ⟨u,hu,eqU⟩ := List.mem_map.mp (show x ∈ ([center i,left i,right i].map name) from atI)
  obtain ⟨v,hv,eqV⟩ := List.mem_map.mp (show x ∈ ([center j,left j,right j].map name) from atJ)
  have coord := congrArg Prod.fst (name_injective (eqU.trans eqV.symm))
  have read {s : Fin k} {w : Port k} (h : w ∈ [center s,left s,right s]) : w.1 = s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
  exact (read hu).symm.trans (coord.trans (read hv))

private theorem clash_block {x y : Nat} (adj : clash (raw k) x y = true) :
    ∃ i : Fin k, x ∈ block i ∧ y ∈ block i := by
  have forward {u v : Nat} (used : [(u,false),(v,false)] ∈ raw k) :
      ∃ i : Fin k, u ∈ block i ∧ v ∈ block i := by
    obtain ⟨i,h | h⟩ := mem_bank.mp (only_bank used)
    · simp only [pair,List.cons.injEq,Prod.mk.injEq,and_true] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨i,by simp [block],by simp [block]⟩
    · simp only [pair,List.cons.injEq,Prod.mk.injEq,and_true] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨i,by simp [block],by simp [block]⟩
  rcases Bool.or_eq_true_iff.mp adj with a | b
  · exact forward (List.contains_iff_mem.mp a)
  · obtain ⟨i,hy,hx⟩ := forward (List.contains_iff_mem.mp b)
    exact ⟨i,hx,hy⟩

theorem raw_shape (k : Nat) : Shape (raw k) := by
  obtain ⟨pairRows,cross⟩ := pair_rows_and_cross k
  refine ⟨sizes k,flag,ticket,bank k,rfl,distinct_names _,pairRows,cross,?_,?_⟩
  · intro i hi
    rw [width_two hi]
    decide
  · intro x
    by_cases someBlock : ∃ i : Fin k, x ∈ block i
    · obtain ⟨i,hx⟩ := someBlock
      refine ⟨block i,hx,by simp [block],?_⟩
      intro y hy z adjacent
      obtain ⟨j,atJ,seen⟩ := clash_block adjacent
      have eq := block_index hy atJ
      exact eq.symm ▸ seen
    · refine ⟨[x],by simp,by simp,?_⟩
      intro y hy z adjacent
      obtain rfl := List.mem_singleton.mp hy
      obtain ⟨i,hit,_⟩ := clash_block adjacent
      exact (someBlock ⟨i,hit⟩).elim

def model (pins : Finset (Port k)) (n : Nat) : Bool :=
  let p := (n / 2).unpair
  if n % 2 = 0 then decide (p.2 < 2) else
    (p.2 == 1) || decide (p.1 ∈ pins.image row)

private theorem flag_value (pins : Finset (Port k)) (i j : Nat) :
    model pins (flag i j) = decide (j < 2) := by
  have coord : flag i j / 2 = Nat.pair i j := by unfold flag; omega
  have even : flag i j % 2 = 0 := by unfold flag; omega
  simp only [model,ite_eq_left even,coord,Nat.unpair_pair]

private theorem slot_value (pins : Finset (Port k)) (i j : Nat) :
    model pins (ticket i j) = ((j == 1) || decide (i ∈ pins.image row)) := by
  have coord : ticket i j / 2 = Nat.pair i j := by unfold ticket; omega
  have odd : ticket i j % 2 ≠ 0 := by unfold ticket; omega
  simp only [model,ite_eq_right odd,coord,Nat.unpair_pair]

private theorem name_value (pins : Finset (Port k)) (v : Port k) :
    model pins (name v) = decide (v ∈ pins) := by
  have eq : row v ∈ pins.image row ↔ v ∈ pins := by
    simp [Finset.mem_image,row_injective.eq_iff]
  simp [name,slot_value,eq]

private theorem raw_model {pins : Finset (Port k)} (fits : Feasible pins) :
    (raw k).eval (model pins) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_append.mp hr with before | denies
  · rcases List.mem_append.mp before with ends | steps
    · rcases List.mem_append.mp ends with roots | stops
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp roots
        simp [Clause.eval_cons,Literal.eval,flag_value]
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp stops
        have two := width_two (List.mem_range.mp hi)
        rw [two]
        simp [Clause.eval_cons,Literal.eval,flag_value]
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp steps
      obtain ⟨i,hi,j,hj,rfl⟩ := edge_origin he
      rw [width_two hi] at hj
      have slots : j = 0 ∨ j = 1 := by omega
      rcases slots with rfl | rfl <;> simp [sourceClause,Clause.eval_cons,Literal.eval,flag_value,slot_value]
  · obtain ⟨i,same | same⟩ := mem_bank.mp denies
    · rw [same]
      by_cases c : center i ∈ pins
      · simp [pair,Clause.eval_cons,Literal.eval,name_value,(fits i c).1]
      · simp [pair,Clause.eval_cons,Literal.eval,name_value,c]
    · rw [same]
      by_cases c : center i ∈ pins
      · simp [pair,Clause.eval_cons,Literal.eval,name_value,(fits i c).2]
      · simp [pair,Clause.eval_cons,Literal.eval,name_value,c]

theorem query_exact (pins : Finset (Port k)) : (query pins).Satisfiable ↔ Feasible pins := by
  constructor
  · rintro ⟨a,sat⟩
    rw [query,CNF.eval_append,Bool.and_eq_true] at sat
    obtain ⟨board,units⟩ := sat
    have chosen {v : Port k} (use : v ∈ pins) : a (name v) = true := by
      have atRow := List.mem_map_of_mem (f := fun w => [(name w,true)]) ((selected_ports_mem ..).mpr use)
      simpa [Clause.eval_cons,Literal.eval] using (CNF.eval_eq_true_iff ..).mp units _ atRow
    intro i hc
    have no {v : Port k} (hit : pair (center i) v ∈ bank k) : v ∉ pins := by
      intro on
      have inRaw : pair (center i) v ∈ raw k := List.mem_append_right _ hit
      have yes := (CNF.eval_eq_true_iff ..).mp board _ inRaw
      simp [pair,Clause.eval_cons,Literal.eval,chosen hc,chosen on] at yes
    exact ⟨no (mem_bank.mpr ⟨i,.inl rfl⟩),no (mem_bank.mpr ⟨i,.inr rfl⟩)⟩
  · intro fits
    refine ⟨model pins,?_⟩
    rw [query,CNF.eval_append,Bool.and_eq_true]
    refine ⟨raw_model fits,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    simp [Clause.eval_cons,Literal.eval,name_value,(selected_ports_mem ..).mp hv]

theorem raw_query_cover_bound {n : Nat} (charts : Fin n → Chart k)
    (exactOn : ∀ pins, (query pins).Satisfiable ↔ ∃ j, Accept (charts j) pins) : 2^k ≤ n :=
  exact_cover_lower_bound charts fun pins => (query_exact pins).symm.trans (exactOn pins)

theorem raw_query_optimum (k : Nat) :
    ∃ charts : Fin (2^k) → Chart k, ∀ pins, (query pins).Satisfiable ↔ ∃ j, Accept (charts j) pins := by
  obtain ⟨charts,exactOn⟩ := exact_cover_upper_bound k
  exact ⟨charts,fun pins => (query_exact pins).trans (exactOn pins)⟩


private theorem flat_count {A B : Type} (xs : List A) (emit : A → List B) (n : Nat)
    (fixed : ∀ x ∈ xs, (emit x).length = n) : (xs.flatMap emit).length = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := fixed x (List.mem_cons_self)
    have rest := ih (fun y hy => fixed y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,first,rest,Nat.mul_succ]
    omega

theorem raw_length (k : Nat) : (raw k).length = 14 * k := by
  have stepCount : (edges (sizes k) flag ticket).length = 2 * (sizes k).length := by
    unfold edges
    have total := flat_count (List.range (sizes k).length)
      (fun i => (List.range (Width (sizes k) i)).map
        (fun j => (flag i j,ticket i j,flag i (j+1)))) 2
      (fun i seen => by simp only [List.length_map,List.length_range,width_two (List.mem_range.mp seen)])
    simpa only [List.length_range] using total
  have denyCount : (bank k).length = 2 * k := by
    unfold bank
    simpa using flat_count (List.finRange k) (fun i => [pair (center i) (left i),pair (center i) (right i)])
      2 (fun _ _ => rfl)
  simp only [raw,formula,rooted,stopped,List.length_append,List.length_map,List.length_range,stepCount,denyCount]
  rw [sizes_eq,List.length_replicate]
  omega

theorem query_length {k : Nat} (pins : Finset (Port k)) : (query pins).length ≤ 17 * k := by
  have choices : (allPorts k).length = 3 * k := by
    unfold allPorts
    simpa using flat_count (List.finRange k) (fun i => (List.finRange 3).map fun j => (i,j))
      3 (fun _ _ => by simp)
  have used : (selectedPorts pins).length ≤ (allPorts k).length := List.filter_sublist.length_le
  simp only [query,List.length_append,List.length_map,raw_length]
  omega

#print axioms raw_shape
#print axioms raw_length
#print axioms query_length
#print axioms query_exact
#print axioms raw_query_cover_bound
#print axioms raw_query_optimum

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MatchingCover.Realization

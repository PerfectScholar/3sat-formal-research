import ResidualChoiceFrontierMajorityOrderedNative

/-! Cover the words absent from an explicit relation by its first missing prefixes. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Wide

def hasPrefix (rs : List Word) (w : Word) : Bool :=
  rs.any fun r => r.take w.length == w

theorem hasPrefix_iff {rs : List Word} {w : Word} :
    hasPrefix rs w = true ↔ ∃ r ∈ rs,r.take w.length = w := by
  simp [hasPrefix,List.any_eq_true]

def parents (rs : List Word) (n : Nat) : List Word :=
  (rs.flatMap fun r => (List.range n).map fun i => r.take i).dedup

def children (w : Word) : List Word := palette.map fun x => w ++ [x]

def missing (rs : List Word) (n : Nat) : List Word :=
  ([] :: (parents rs n).flatMap children).filter fun w => !hasPrefix rs w

theorem missing_absent {rs : List Word} {n : Nat} {w : Word} (used : w ∈ missing rs n) :
    ¬ ∃ r ∈ rs,r.take w.length = w := by
  have h := (List.mem_filter.mp used).2
  simpa [← hasPrefix_iff] using h

theorem missing_length_le {rs : List Word} {n : Nat} {w : Word} (used : w ∈ missing rs n) :
    w.length ≤ n := by
  rcases List.mem_cons.mp (List.mem_filter.mp used).1 with rfl | child
  · simp
  obtain ⟨front,hp,step⟩ := List.mem_flatMap.mp child
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp step
  obtain ⟨r,_,listed⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hp)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp listed
  have small := List.mem_range.mp hi
  have len := List.length_take_le i r
  simp only [List.length_append,List.length_singleton]
  omega

theorem missing_parent_present {rs : List Word} {n : Nat} {w : Word}
    (used : w ∈ missing rs n) (nonempty : w ≠ []) :
    hasPrefix rs (w.take (w.length-1)) = true := by
  rcases List.mem_cons.mp (List.mem_filter.mp used).1 with rfl | child
  · exact (nonempty rfl).elim
  obtain ⟨front,hp,step⟩ := List.mem_flatMap.mp child
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp step
  obtain ⟨r,hr,listed⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hp)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
  have size : (r.take i ++ [x]).length-1 = (r.take i).length := by simp
  rw [size,List.take_append_of_le_length le_rfl,List.take_length,hasPrefix_iff]
  refine ⟨r,hr,?_⟩
  have own : (r.take i).take (r.take i).length = r.take i := List.take_length
  rwa [List.take_take,Nat.min_eq_left (List.length_take_le i r)] at own

theorem missing_prefix_free {rs : List Word} {n : Nat} {p q : Word}
    (hp : p ∈ missing rs n) (hq : q ∈ missing rs n) (fits : q.take p.length = p) : p = q := by
  have small : p.length ≤ q.length := by
    have bound := List.length_take_le' p.length q
    simpa only [fits] using bound
  by_cases equal : p.length = q.length
  · rw [equal,List.take_length] at fits
    exact fits.symm
  · have notRoot : q ≠ [] := by
      intro empty
      have zero : q.length = 0 := by simp [empty]
      omega
    obtain ⟨r,hr,seen⟩ := hasPrefix_iff.mp (missing_parent_present hq notRoot)
    have enough : p.length ≤ q.length-1 := by omega
    have depth : (q.take (q.length-1)).length = q.length-1 := by
      simp [List.length_take]
    rw [depth] at seen
    have smallSeen := congrArg (List.take p.length) seen
    rw [List.take_take,List.take_take,Nat.min_eq_left enough,fits] at smallSeen
    exact (missing_absent hp ⟨r,hr,smallSeen⟩).elim

theorem missing_count_le (rs : List Word) (n : Nat) :
    (missing rs n).length ≤ 1 + 3*n*rs.length := by
  have np : (parents rs n).length ≤ n*rs.length := by
    refine (List.dedup_sublist _).length_le.trans ?_
    simp [List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]
  have choices : palette.length = 3 := rfl
  have many : ((parents rs n).flatMap children).length = 3*(parents rs n).length := by
    simp [children,List.length_flatMap,choices,List.map_const',List.sum_replicate,Nat.mul_comm]
  calc
    _ ≤ ([] :: (parents rs n).flatMap children).length := List.length_filter_le ..
    _ = 1 + 3*(parents rs n).length := by rw [List.length_cons,many,Nat.add_comm]
    _ ≤ _ := Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 3 np) 1

private theorem all_values (x : Value) : x ∈ palette := by
  rcases x with _ | (_ | _) <;> decide

theorem missing_covers {rs : List Word} {target : Word}
    (sized : ∀ r ∈ rs,r.length = target.length) (absent : target ∉ rs) :
    ∃ w ∈ missing rs target.length,target.take w.length = w := by
  classical
  let lost (i : Nat) := hasPrefix rs (target.take i) = false
  have full : lost target.length := by
    change hasPrefix rs (target.take target.length) = false
    rw [List.take_length]
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨r,used,eq⟩ := hasPrefix_iff.mp found
    rw [← sized r used,List.take_length] at eq
    exact absent (eq ▸ used)
  let j := Nat.find (show ∃ i,lost i from ⟨target.length,full⟩)
  have off : lost j := Nat.find_spec (show ∃ i,lost i from ⟨target.length,full⟩)
  have bound : j ≤ target.length :=
    Nat.find_min' (show ∃ i,lost i from ⟨target.length,full⟩) full
  let w := target.take j
  have length : w.length = j := by simp [w,List.length_take,Nat.min_eq_left bound]
  refine ⟨w,List.mem_filter.mpr ⟨?_,by simp [show hasPrefix rs w = false from off]⟩,?_⟩
  · rcases Nat.eq_zero_or_pos j with zero | pos
    · simp [w,zero]
    · let i := j-1
      have prev : i < j := by omega
      have online : hasPrefix rs (target.take i) = true := by
        have h : ¬ lost i :=
          Nat.find_min (show ∃ i,lost i from ⟨target.length,full⟩) prev
        exact Bool.eq_true_of_not_eq_false h
      obtain ⟨r,used,seen⟩ := hasPrefix_iff.mp online
      have ib : i < target.length := prev.trans_le bound
      have len : (target.take i).length = i := by simp [List.length_take,Nat.min_eq_left ib.le]
      have parent : target.take i ∈ parents rs target.length := by
        rw [len] at seen
        exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,used,
          List.mem_map.mpr ⟨i,List.mem_range.mpr ib,seen⟩⟩)
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨target.take i,parent,List.mem_map.mpr ⟨target[i],all_values _,?_⟩⟩
      have step : i+1 = j := by omega
      change target.take i ++ [target[i]] = target.take j
      rw [← step,List.take_succ_eq_append_getElem ib]
  · rw [length]

def pin (p : Nat × Value) : Table := ([p.1],[[p.2]])

def pins (ns : List Nat) (w : Word) : Network := (ns.zip w).map pin

theorem pin_exact (p : Nat × Value) (a : Assignment) :
    eval (pin p) a = true ↔ a p.1 = p.2 := by
  simp [pin,eval,eq_comm]

theorem pin_closed (op : Operations) (p : Nat × Value) : TableClosedBy op (pin p) := by
  intro a b c ha hb hc
  apply (pin_exact p _).mpr
  simp [combineBy,(pin_exact _ _).mp ha,(pin_exact _ _).mp hb,(pin_exact _ _).mp hc,op.left]

private theorem holds_cons (t : Table) (ts : Network) (a : Assignment) :
    Holds (t::ts) a ↔ eval t a = true ∧ Holds ts a := by
  constructor
  · exact fun h => ⟨h _ List.mem_cons_self,fun q hq => h q (List.mem_cons_of_mem _ hq)⟩
  · rintro ⟨ht,all⟩ q used
    rcases List.mem_cons.mp used with rfl | later
    · exact ht
    · exact all q later

theorem pins_exact {w : Word} {ns : List Nat} (small : w.length ≤ ns.length) (a : Assignment) :
    Holds (pins ns w) a ↔ (ns.map a).take w.length = w := by
  induction w generalizing ns with
  | nil => simp [pins,Holds]
  | cons x tail ih =>
    cases ns with
    | nil => simp at small
    | cons v later =>
      have n : tail.length ≤ later.length := by simpa using small
      change Holds (pin (v,x) :: pins later tail) a ↔
        ((v :: later).map a).take (tail.length + 1) = x :: tail
      rw [holds_cons,pin_exact,ih n]
      simp

theorem pins_closed {w : Word} {ns : List Nat} (op : Operations) :
    ∀ t ∈ pins ns w,TableClosedBy op t := by
  intro t used
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  exact pin_closed op p

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Wide

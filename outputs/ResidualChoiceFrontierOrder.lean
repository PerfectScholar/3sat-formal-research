import ResidualChoiceFrontierTables

/-! Construct width-one table orders using only the scopes of the remaining factors. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Order

abbrev State := Network × Network

def live (done waiting : Network) : List Nat := (names done).filter (names waiting).contains

theorem mem_live {done waiting : Network} {v : Nat} :
    v ∈ live done waiting ↔ v ∈ names done ∧ v ∈ names waiting := by
  simp [live]

private theorem live_nodup (done waiting : Network) : (live done waiting).Nodup :=
  (List.nodup_dedup _).filter _

private theorem names_mono {a b : Network} (sub : a ⊆ b) : names a ⊆ names b := by
  intro v hv
  obtain ⟨t,ht,seen⟩ := mem_names.mp hv
  exact mem_names.mpr ⟨t,sub ht,seen⟩

private theorem names_cons {v : Nat} {t : Table} {ts : Network} :
    v ∈ names (t::ts) ↔ v ∈ t.1 ∨ v ∈ names ts := by
  constructor
  · intro h
    obtain ⟨s,hs,hv⟩ := mem_names.mp h
    rcases List.mem_cons.mp hs with rfl | older
    · exact Or.inl hv
    · exact Or.inr (mem_names.mpr ⟨s,older,hv⟩)
  · rintro (here | older)
    · exact mem_names.mpr ⟨t,List.mem_cons_self,here⟩
    · exact names_mono (fun _ h => List.mem_cons_of_mem _ h) older

private theorem empty_names : names [] = [] := rfl

abbrev Width (cap : Nat) (s : State) : Prop := (live s.1 s.2).length ≤ cap

/-- Each cut after a table is within the cap. The starting cut is checked separately. -/
inductive Narrow (cap : Nat) : Network → Network → Prop
  | nil (done : Network) : Narrow cap done []
  | cons {done : Network} {t : Table} {ts : Network} :
      Width cap (t::done,ts) → Narrow cap (t::done) ts → Narrow cap done (t::ts)

theorem narrow_sublist {cap : Nat} {done old newDone short : Network}
    (order : Narrow cap done old) (sub : short.Sublist old)
    (seen : ∀ v ∈ names short, v ∈ names newDone → v ∈ names done) :
    Narrow cap newDone short := by
  induction sub generalizing done newDone with
  | slnil => exact .nil _
  | @cons short old t sub ih =>
    cases order with
    | cons _ onward =>
      exact ih onward (fun v hv h => names_cons.mpr (Or.inr (seen v hv h)))
  | @cons_cons short old t sub ih =>
    cases order with
    | cons fit onward =>
      have inside (v : Nat) (hv : v ∈ names short) (h : v ∈ names (t::newDone)) :
          v ∈ names (t::done) := by
        rcases names_cons.mp h with here | earlier
        · exact names_cons.mpr (Or.inl here)
        · exact names_cons.mpr (Or.inr (seen v (names_cons.mpr (Or.inr hv)) earlier))
      have smaller : live (t::newDone) short ⊆ live (t::done) old := by
        intro v hv
        have ⟨first,last⟩ := mem_live.mp hv
        exact mem_live.mpr ⟨inside v last first,names_mono sub.subset last⟩
      exact .cons (((live_nodup ..).length_le_of_subset smaller).trans fit) (ih onward inside)

def Feasible (cap : Nat) (s : State) : Prop := ∃ order, order.Perm s.2 ∧ Narrow cap s.1 order

def move (s : State) (t : Table) : State := (t::s.1,s.2.erase t)

def passive (s : State) (t : Table) : Bool :=
  (live (move s t).1 (move s t).2).all (live s.1 s.2).contains

private theorem passive_iff {s : State} {t : Table} :
    passive s t = true ↔ live (move s t).1 (move s t).2 ⊆ live s.1 s.2 := by
  simp [passive,List.all_eq_true,List.subset_def]

theorem passive_preserves {cap : Nat} {s : State} {t : Table}
    (safe : passive s t = true) (possible : Feasible cap s) : Feasible cap (move s t) := by
  obtain ⟨order,perm,valid⟩ := possible
  have same := perm.erase t
  refine ⟨order.erase t,same,narrow_sublist valid (List.erase_sublist (a := t)) ?_⟩
  intro v future past
  have next : v ∈ live (move s t).1 (move s t).2 :=
    mem_live.mpr ⟨past,names_mono (fun _ h => same.mem_iff.mp h) future⟩
  exact (mem_live.mp (passive_iff.mp safe next)).1

def fits (s : State) : Bool := decide (Width 1 s)

def idle (s : State) : Bool := (live s.1 s.2).isEmpty

private theorem idle_iff {s : State} : idle s = true ↔ live s.1 s.2 = [] := by
  simp [idle]

theorem forced_move {s : State} {a b : Table} (active : idle s = false)
    (noA : passive s a = false) (noB : passive s b = false)
    (fitA : fits (move s a) = true) (fitB : fits (move s b) = true) : a = b := by
  obtain ⟨v,old⟩ := List.exists_mem_of_ne_nil (l := live s.1 s.2)
    (fun h => by simp [idle,h] at active)
  have remove (t : Table) (no : passive s t = false) (fit : fits (move s t) = true) :
      v ∉ names (s.2.erase t) := by
    have missing : ¬(live (move s t).1 (move s t).2 ⊆ live s.1 s.2) := by
      intro h
      have yes := passive_iff.mpr h
      simp [no] at yes
    have excess : ∃ w ∈ live (move s t).1 (move s t).2,w ∉ live s.1 s.2 := by
      classical
      by_contra noExcess
      push Not at noExcess
      exact missing noExcess
    obtain ⟨w,hw,fresh⟩ := excess
    intro survives
    have still : v ∈ live (move s t).1 (move s t).2 :=
      mem_live.mpr ⟨names_cons.mpr (Or.inr (mem_live.mp old).1),survives⟩
    have small : (live (move s t).1 (move s t).2).length ≤ 1 := of_decide_eq_true fit
    have apart : w ≠ v := fun eq => fresh (eq.symm ▸ old)
    have all : [w,v] ⊆ live (move s t).1 (move s t).2 := by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact hw
      · exact still
    have two : (2 : Nat) ≤ (live (move s t).1 (move s t).2).length :=
      (show [w,v].Nodup by simp [apart]).length_le_of_subset all
    omega
  obtain ⟨t,used,present⟩ := mem_names.mp (mem_live.mp old).2
  have hit (x : Table) (gone : v ∉ names (s.2.erase x)) : t = x := by
    by_contra different
    exact gone (mem_names.mpr ⟨t,(List.mem_erase_of_ne different).mpr used,present⟩)
  exact (hit a (remove a noA fitA)).symm.trans (hit b (remove b noB fitB))

theorem start_move {cap : Nat} {s : State} {t : Table} {tail : Network}
    (same : (t::tail).Perm s.2) (order : Narrow cap s.1 (t::tail)) :
    t ∈ s.2 ∧ Width cap (move s t) ∧ Feasible cap (move s t) := by
  have rest : tail.Perm (s.2.erase t) := by simpa using same.erase t
  cases order with
  | cons fit onward =>
    have incl : live (t::s.1) (s.2.erase t) ⊆ live (t::s.1) tail := by
      intro v hv
      exact mem_live.mpr ⟨(mem_live.mp hv).1,names_mono (fun _ h => rest.mem_iff.mpr h) (mem_live.mp hv).2⟩
    exact ⟨same.mem_iff.mp List.mem_cons_self,((live_nodup ..).length_le_of_subset incl).trans fit,
      ⟨tail,rest,onward⟩⟩

def choose (s : State) : Option Table :=
  (s.2.find? (passive s)).orElse (fun _ => s.2.find? (fun t => fits (move s t)))

private theorem choose_mem_fit {s : State} {t : Table} (fit : Width 1 s) (found : choose s = some t) :
    t ∈ s.2 ∧ fits (move s t) = true := by
  cases first : s.2.find? (passive s) with
  | none =>
    have hit : s.2.find? (fun u => fits (move s u)) = some t := by simpa [choose,first] using found
    exact ⟨List.mem_of_find?_eq_some hit,List.find?_some (p := fun u => fits (move s u)) hit⟩
  | some a =>
    have eq : a = t := by simpa [choose,first] using found
    subst t
    have sub := passive_iff.mp (List.find?_some first)
    exact ⟨List.mem_of_find?_eq_some first,decide_eq_true (((live_nodup ..).length_le_of_subset sub).trans fit)⟩

theorem choose_preserves {s : State} (active : idle s = false) (fit : Width 1 s)
    (possible : Feasible 1 s) :
    ∃ t, choose s = some t ∧ t ∈ s.2 ∧ fits (move s t) = true ∧ Feasible 1 (move s t) := by
  cases first : s.2.find? (passive s) with
  | some t =>
    have found : choose s = some t := by simp [choose,first]
    obtain ⟨used,next⟩ := choose_mem_fit fit found
    exact ⟨t,found,used,next,passive_preserves (List.find?_some first) possible⟩
  | none =>
    obtain ⟨order,perm,valid⟩ := possible
    cases order with
    | nil =>
      have empty := perm.nil_eq.symm
      simp [idle,live,empty,empty_names] at active
    | cons t tail =>
      obtain ⟨used,fitT,remains⟩ := start_move perm valid
      have any : ∃ a, s.2.find? (fun u => fits (move s u)) = some a := by
        cases h : s.2.find? (fun u => fits (move s u)) with
        | none => exact ((List.find?_eq_none.mp h) t used (decide_eq_true fitT)).elim
        | some a => exact ⟨a,rfl⟩
      obtain ⟨a,hit⟩ := any
      have fail (x : Table) (member : x ∈ s.2) : passive s x = false :=
        Bool.eq_false_of_not_eq_true (List.find?_eq_none.mp first x member)
      have eq := forced_move active (fail a (List.mem_of_find?_eq_some hit)) (fail t used)
        (List.find?_some (p := fun u => fits (move s u)) hit) (decide_eq_true fitT)
      subst a
      exact ⟨t,by simp [choose,first,hit],used,decide_eq_true fitT,remains⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Order

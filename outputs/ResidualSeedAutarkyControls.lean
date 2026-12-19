import ResidualSeedAutarkyNative
import ResidualColourPaletteBoundaryGateCones

namespace CanonicalResidual.SeedAutarky

open Cslib.Logic.PL
open AutarkyWidth (Autarky)
open PinSummary.ExteriorScope.GuardImplicationTable (vertices vertices_mem)
open ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

set_option maxHeartbeats 760000

def matched (flip : Bool) : CNF Nat :=
  [[(0,!flip),(2,false)],[(0,true),(1,true),(3,true)],[(1,true),(2,true),(3,false)],
    [(0,false),(2,true)],[(0,false),(1,false),(2,false)]]

theorem matched_same_support :
    (matched false).map (List.map Prod.fst) = (matched true).map (List.map Prod.fst) := rfl

theorem matched_old_stall :
    ReciprocalAutarky.step (matched false) = matched false ∧
      Cones.accepted (Cones.setup (matched false)) = [] := by decide +kernel

theorem matched_forces_extra :
    (1,false) ∈ trace (matched false) (0,true) ∧
      (1,false) ∉ trace ((matched false).filter (fun r => r.length ≤ 2)) (0,true) ∧
      step (matched false) = [] ∧ step (matched true) = matched true := by decide +kernel

theorem matched_answer : process (matched false) = some true := by decide +kernel

theorem pairs_complement_trace :
    let f : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]
    ReciprocalAutarky.step f = [] ∧ step f = f := by decide +kernel

def chainName (i : Nat) : Nat := i + 2

def link (u v : Nat) : Clause Nat := [(u,false),(v,true)]

def tailRows (k : Nat) : CNF Nat :=
  [[(chainName 0,true),(0,true),(1,true)],[(0,true),(chainName (k+1),true),(1,false)],
    [(chainName 0,false),(0,false),(chainName (k+1),false)]]

def chain (k : Nat) : CNF Nat :=
  (List.range (k+1)).map (fun i => link (chainName i) (chainName (i+1))) ++
    link (chainName (k+1)) (chainName 0) :: tailRows k

private theorem link_mem {k i : Nat} (hi : i < k+1) :
    link (chainName i) (chainName (i+1)) ∈ chain k :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hi))

private theorem forced_in_trace {f : CNF Nat} {p l : Lit} {r : Clause Nat}
    (hr : r ∈ f) (rule : picks (trace f p) l r = true) : l ∈ trace f p := by
  rw [← trace_fixed f p]
  have used := (picks_exact.mp rule).1
  exact grow_mem.mpr ⟨(vertices_mem f l).mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,used⟩),
    Or.inr ⟨r,hr,rule⟩⟩

def chainTrace (k : Nat) : Marks := trace (chain k) (chainName 0,true)

private theorem seed_live (k : Nat) : chainName 0 ∈ (chain k).vars :=
  CNF.mem_vars.mpr ⟨_,link_mem (Nat.zero_lt_succ k),false,by simp [link]⟩

theorem chain_trace {k i : Nat} (bound : i ≤ k+1) : (chainName i,true) ∈ chainTrace k := by
  induction i with
  | zero => exact seed_in_trace (seed_live k)
  | succ i ih =>
    have previous := ih (by omega)
    apply forced_in_trace (link_mem (by omega : i < k+1))
    have fired : trigger (chainTrace k) (link (chainName i) (chainName (i+1))) = true :=
      trigger_exact.mpr ⟨(chainName i,false),by simp [link],previous⟩
    refine picks_exact.mpr ⟨by simp [link],fired,?_⟩
    intro q h
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact Or.inr previous
    · exact Or.inl rfl

private theorem extra_trace (k : Nat) : (0,false) ∈ chainTrace k := by
  let row : Clause Nat := [(chainName 0,false),(0,false),(chainName (k+1),false)]
  have h : row ∈ chain k := List.mem_append_right _ (by simp [tailRows,row])
  have p := chain_trace (k := k) (i := 0) (by omega)
  have q := chain_trace (k := k) (i := k+1) le_rfl
  apply forced_in_trace h
  refine picks_exact.mpr ⟨by simp [row],trigger_exact.mpr ⟨(chainName 0,false),by simp [row],p⟩,?_⟩
  intro l seen
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl
  · exact Or.inr p
  · exact Or.inl rfl
  · exact Or.inr q

private theorem chain_paid (k : Nat) : ∀ r ∈ chain k, pays (chainTrace k) r = true := by
  intro r h
  rcases List.mem_append.mp h with along | tail
  · obtain ⟨i,ih,rfl⟩ := List.mem_map.mp along
    exact List.any_eq_true.mpr ⟨(chainName (i+1),true),by simp [link],
      List.contains_iff_mem.mpr (chain_trace (by have := List.mem_range.mp ih; omega))⟩
  · have p := chain_trace (k := k) (i := 0) (by omega)
    have q := chain_trace (k := k) (i := k+1) le_rfl
    simp only [tailRows,List.mem_cons,List.not_mem_nil,or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl
    · exact List.any_eq_true.mpr ⟨(chainName 0,true),by simp [link],List.contains_iff_mem.mpr p⟩
    · exact List.any_eq_true.mpr ⟨(chainName 0,true),by simp,List.contains_iff_mem.mpr p⟩
    · exact List.any_eq_true.mpr ⟨(chainName (k+1),true),by simp,List.contains_iff_mem.mpr q⟩
    · exact List.any_eq_true.mpr ⟨(0,false),by simp,List.contains_iff_mem.mpr (extra_trace k)⟩

private theorem model_chain (k : Nat) : Autarky (chain k) (chain k).vars.toFinset (fun v => v != 0) := by
  intro r hr _
  have pick (l : Lit) (hl : l ∈ r) (b : (l.1 != 0) = l.2) :
      ∃ l ∈ r, l.1 ∈ (chain k).vars.toFinset ∧ (l.1 != 0) = l.2 :=
    ⟨l,hl,List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩),b⟩
  rcases List.mem_append.mp hr with along | tail
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp along
    exact pick (chainName (i+1),true) (by simp [link]) (by simp [chainName])
  · simp only [tailRows,List.mem_cons,List.not_mem_nil,or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl
    · exact pick (chainName 0,true) (by simp [link]) (by decide)
    · exact pick (chainName 0,true) (by simp) (by decide)
    · exact pick (chainName (k+1),true) (by simp) (by simp [chainName])
    · exact pick (0,false) (by simp) (by decide)

theorem chain_erased (k : Nat) : step (chain k) = [] := by
  have proof := model_chain k
  have showSign : (chainName 0 != 0) = true := by decide
  have no : clash (chainTrace k) = false := by
    by_contra! h
    exact clash_excludes (Bool.eq_true_of_not_eq_false h) proof (List.mem_toFinset.mpr (seed_live k)) showSign
  have done : settled (chain k) (chainTrace k) = true :=
    List.all_eq_true.mpr (fun r h => by simp [chain_paid k r h])
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (chain_paid k r hr)
  have seeded : l.1 ∈ markNames (chainTrace k) := List.mem_map_of_mem (List.contains_iff_mem.mp hit)
  have used : l.1 ∈ domain (chain k) := domain_exact.mpr
    ⟨(chainName 0,true),(vertices_mem ..).mpr (seed_live k),seeded,no,done⟩
  have touched := (UniformAutarky.touches_iff ..).mpr ⟨l,hl,List.mem_toFinset.mpr used⟩
  simp [touched]

theorem chain_seed_support {k : Nat} {d : Finset Nat} {a : Nat → Bool}
    (valid : Autarky (chain k) d a) (uses : chainName 0 ∈ d) (positive : a (chainName 0) = true) :
    k+3 ≤ d.card := by
  have keeps := trace_admits (p := (chainName 0,true)) valid uses positive
  let backbone := (Finset.range (k+2)).image chainName
  have inj : Function.Injective chainName := by
    intro i j sum
    unfold chainName at sum
    omega
  have count : backbone.card = k+2 := by
    simp [backbone,Finset.card_image_of_injective _ inj]
  have off : 0 ∉ backbone := by
    simp [backbone,chainName]
  have sub : insert 0 backbone ⊆ d := by
    intro v h
    rcases Finset.mem_insert.mp h with rfl | rest
    · exact (keeps (0,false) (extra_trace k)).1
    · obtain ⟨i,range,rfl⟩ := Finset.mem_image.mp rest
      exact (keeps (chainName i,true) (chain_trace (by have := Finset.mem_range.mp range; omega))).1
  have wide := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem off,count] at wide
  exact wide

private theorem link_forces {f : CNF Nat} {d : Finset Nat} {a : Nat → Bool} {u v : Nat}
    (safe : Autarky f d a) (hr : link u v ∈ f) :
    (u ∈ d ∧ a u = true → v ∈ d ∧ a v = true) ∧
      (v ∈ d ∧ a v = false → u ∈ d ∧ a u = false) := by
  constructor
  · rintro ⟨used,sign⟩
    obtain ⟨l,hl,chosen,good⟩ := safe _ hr ⟨(u,false),by simp [link],used⟩
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · simp [sign] at good
    · exact ⟨chosen,good⟩
  · rintro ⟨used,sign⟩
    obtain ⟨l,hl,chosen,good⟩ := safe _ hr ⟨(v,true),by simp [link],used⟩
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨chosen,good⟩
    · simp [sign] at good

private theorem all_backbone {k : Nat} {d : Finset Nat} {a : Nat → Bool}
    (safe : Autarky (chain k) d a) {i : Nat} (inside : i ≤ k+1) (used : chainName i ∈ d) :
    ∀ j ≤ k+1, chainName j ∈ d := by
  let signed (j : Nat) (b : Bool) : Prop := chainName j ∈ d ∧ a (chainName j) = b
  have line (j : Nat) (hj : j < k+1) :
      (signed j true → signed (j+1) true) ∧ (signed (j+1) false → signed j false) :=
    link_forces safe (link_mem hj)
  have wrap : (signed (k+1) true → signed 0 true) ∧ (signed 0 false → signed (k+1) false) :=
    link_forces safe (List.mem_append_right _ List.mem_cons_self)
  have move (start n : Nat) (endWithin : start+n ≤ k+1) :
      (signed start true → signed (start+n) true) ∧ (signed (start+n) false → signed start false) := by
    induction n with
    | zero => exact ⟨id,id⟩
    | succ n ih =>
      have prior := ih (by omega)
      have next := line (start+n) (by omega)
      exact ⟨next.1 ∘ prior.1,prior.2 ∘ next.2⟩
  intro j hj
  cases sign : a (chainName i)
  · have startFalse := (move 0 i (by omega)).2 (show signed (0+i) false by simpa only [Nat.zero_add] using
      (show signed i false from ⟨used,sign⟩))
    have endFalse := wrap.2 startFalse
    have he : j + (k+1-j) = k+1 := by omega
    exact ((move j (k+1-j) (by omega)).2 (he.symm ▸ endFalse)).1
  · have he : i + (k+1-i) = k+1 := by omega
    have endTrue := he ▸ ((move i (k+1-i) (by omega)).1 (show signed i true from ⟨used,sign⟩))
    have startTrue := wrap.1 endTrue
    simpa only [Nat.zero_add] using ((move 0 j (by omega)).1 startTrue).1

private theorem chain_name {k v : Nat} (h : v ∈ (chain k).vars) :
    v = 0 ∨ v = 1 ∨ ∃ i ≤ k+1, v = chainName i := by
  obtain ⟨r,hr,b,l⟩ := CNF.mem_vars.mp h
  rcases List.mem_append.mp hr with along | tail
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp along
    have ib := List.mem_range.mp hi
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with eq | eq
    · exact Or.inr (Or.inr ⟨i,by omega,(Prod.mk.inj eq).1⟩)
    · exact Or.inr (Or.inr ⟨i+1,by omega,(Prod.mk.inj eq).1⟩)
  · simp only [tailRows,List.mem_cons,List.not_mem_nil,or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl
    · simp only [link,List.mem_cons,List.not_mem_nil,or_false] at l
      rcases l with eq | eq
      · exact Or.inr (Or.inr ⟨k+1,le_rfl,congrArg Prod.fst eq⟩)
      · exact Or.inr (Or.inr ⟨0,by omega,congrArg Prod.fst eq⟩)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at l
      rcases l with eq | eq | eq
      · exact Or.inr (Or.inr ⟨0,by omega,congrArg Prod.fst eq⟩)
      · exact Or.inl (congrArg Prod.fst eq)
      · exact Or.inr (Or.inl (congrArg Prod.fst eq))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at l
      rcases l with eq | eq | eq
      · exact Or.inl (congrArg Prod.fst eq)
      · exact Or.inr (Or.inr ⟨k+1,le_rfl,congrArg Prod.fst eq⟩)
      · exact Or.inr (Or.inl (congrArg Prod.fst eq))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at l
      rcases l with eq | eq | eq
      · exact Or.inr (Or.inr ⟨0,by omega,congrArg Prod.fst eq⟩)
      · exact Or.inl (congrArg Prod.fst eq)
      · exact Or.inr (Or.inr ⟨k+1,le_rfl,congrArg Prod.fst eq⟩)

theorem chain_support {k : Nat} {d : Finset Nat} {a : Nat → Bool}
    (safe : Autarky (chain k) d a) (live : d ⊆ (chain k).vars.toFinset) (used : d.Nonempty) :
    k+2 ≤ d.card := by
  have one : ∃ i ≤ k+1, chainName i ∈ d := by
    by_contra! absent
    obtain ⟨v,hv⟩ := used
    have extra : v = 0 ∨ v = 1 := by
      rcases chain_name (List.mem_toFinset.mp (live hv)) with small | small | ⟨i,hi,rfl⟩
      · exact Or.inl small
      · exact Or.inr small
      · exact (absent i hi hv).elim
    have small (s : Bool) : ∃ l ∈ [(0,true),(1,s)], l.1 ∈ d ∧ a l.1 = l.2 := by
      let r : Clause Nat := if s then [(chainName 0,true),(0,true),(1,true)]
        else [(0,true),(chainName (k+1),true),(1,false)]
      have hr : r ∈ chain k := by
        cases s <;> exact List.mem_append_right _ (by simp [r,tailRows])
      have ht : (v,if v = 0 then true else s) ∈ r := by
        rcases extra with rfl | rfl <;> cases s <;> simp [r]
      have view (l : Lit) : l ∈ r ↔
          l = (0,true) ∨ l = (1,s) ∨ l = (chainName (if s then 0 else k+1),true) := by
        cases s <;> simp [r,or_comm,or_assoc]
      obtain ⟨l,hl,chosen,good⟩ := safe r hr ⟨_,ht,hv⟩
      rcases (view l).mp hl with rfl | rfl | rfl
      · exact ⟨_,by simp,chosen,good⟩
      · exact ⟨_,by simp,chosen,good⟩
      · exact (absent _ (by cases s <;> simp) chosen).elim
    have pos : 0 ∈ d ∧ a 0 = true := by
      obtain ⟨l,hl,lused,lsign⟩ := small true
      obtain ⟨r,hr,rused,rsign⟩ := small false
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl hr
      rcases hl with rfl | rfl <;> rcases hr with rfl | rfl
      · exact ⟨lused,lsign⟩
      · exact ⟨lused,lsign⟩
      · exact ⟨rused,rsign⟩
      · simp_all
    let r : Clause Nat := [(chainName 0,false),(0,false),(chainName (k+1),false)]
    have hr : r ∈ chain k := List.mem_append_right _ (by simp [r,tailRows])
    obtain ⟨l,h,chosen,sign⟩ := safe r hr ⟨(0,false),by simp [r],pos.1⟩
    simp only [r,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact absent 0 (by omega) chosen
    · simp [pos.2] at sign
    · exact absent (k+1) le_rfl chosen
  obtain ⟨i,hi,hit⟩ := one
  have both := all_backbone safe hi hit
  have covered : (Finset.range (k+2)).image chainName ⊆ d := by
    intro v h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact both j (by have := Finset.mem_range.mp hj; omega)
  have count := Finset.card_le_card covered
  rw [Finset.card_image_of_injective _ (by intro i j eq; unfold chainName at eq; omega),
    Finset.card_range] at count
  exact count

theorem chain_pair_stall {k : Nat} (large : 1 ≤ k) :
    ReciprocalAutarky.step (chain k) = chain k := by
  apply (ReciprocalAutarky.step_eq_iff _).mpr
  by_contra! nonempty
  obtain ⟨v,h⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨ds,value,hit,within,small,safe⟩ := ReciprocalAutarky.domain_certificate h
  have live : ds.toFinset ⊆ (chain k).vars.toFinset := by
    intro u hu
    exact List.mem_toFinset.mpr (ReciprocalAutarky.domain_live (within (List.mem_toFinset.mp hu)))
  have lower := chain_support safe live ⟨v,List.mem_toFinset.mpr hit⟩
  have upper := List.toFinset_card_le ds
  omega

end CanonicalResidual.SeedAutarky

import ResidualChainResourceLifting

/-! Each source clause is a private chain. The only conflicts are between opposite literals. -/
namespace CanonicalResidual.ChainMatching.Resources.Lifting.Hardness

open Cslib.Logic.PL

set_option maxHeartbeats 700000

def flag (i j : Nat) : Nat := 2 * Nat.pair i j

def ticket (l : Literal Nat) : Nat := 2 * Nat.pair l.1 (if l.2 then 1 else 0) + 1

def endpoints (b : Bool) (f : CNF Nat) : List Nat :=
  f.zipIdx.map fun p => flag p.2 (if b then 0 else p.1.length)

def arc (i : Nat) (p : Literal Nat × Nat) : Edge :=
  (flag i p.2,ticket p.1,flag i (p.2+1))

def links (f : CNF Nat) : List Edge := f.zipIdx.flatMap fun p => p.1.zipIdx.map (arc p.2)

def conflict (x : Nat) : Clause Nat := [(ticket (x,false),false),(ticket (x,true),false)]

def conflicts (f : CNF Nat) : CNF Nat := f.distinctVars.map conflict

def encode (f : CNF Nat) : CNF Nat :=
  (endpoints true f).map (fun v => [(v,true)]) ++ (endpoints false f).map (fun v => [(v,false)]) ++
    (links f).map sourceClause ++ conflicts f

theorem flag_eq {i j k m : Nat} (h : flag i j = flag k m) : i = k ∧ j = m := by
  have code : Nat.pair i j = Nat.pair k m := by unfold flag at h; omega
  simpa only [Nat.unpair_pair,Prod.mk.injEq] using congrArg Nat.unpair code

theorem ticket_eq {x y : Literal Nat} (h : ticket x = ticket y) : x = y := by
  rcases x with ⟨x,b⟩
  rcases y with ⟨y,c⟩
  have code : Nat.pair x (if b then 1 else 0) = Nat.pair y (if c then 1 else 0) := by
    simp only [ticket] at h
    omega
  have eq := congrArg Nat.unpair code
  cases b <;> cases c <;> simp_all [Nat.unpair_pair]

private theorem at_index {A : Type} {xs : List A} {x y : A} {i : Nat}
    (a : (x,i) ∈ xs.zipIdx) (b : (y,i) ∈ xs.zipIdx) : x = y :=
  Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp a).symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp b))

theorem roots_encode (f : CNF Nat) : roots (encode f) = endpoints true f := by
  simp [roots,encode,conflicts,conflict,List.filterMap_append,List.filterMap_map,
    Function.comp_def,readUnit,sourceClause]

theorem network_encode (f : CNF Nat) : network (encode f) = (links f,endpoints false f) := by
  apply Prod.ext
  · simp [network,encode,conflicts,conflict,List.filterMap_append,List.filterMap_map,
      Function.comp_def,readEdge,sourceClause]
  · simp [network,encode,conflicts,conflict,List.filterMap_append,List.filterMap_map,
      Function.comp_def,readUnit,sourceClause]

private theorem opposite_ne (x : Nat) : ticket (x,false) ≠ ticket (x,true) := by
  intro h
  exact Bool.false_ne_true (congrArg Prod.snd (ticket_eq h))

theorem table_encode (f : CNF Nat) : collisionTable (encode f) = conflicts f := by
  have pass (x : Nat) : (ticket (x,false) != ticket (x,true)) = true := bne_iff_ne.mpr (opposite_ne x)
  simp [collisionTable,encode,conflicts,conflict,List.filter_append,List.filter_map,Function.comp_def,
    negativePair,sourceClause,pass]

theorem private_link {f : CNF Nat} {e : Edge} (used : e ∈ (network (encode f)).1) :
    ∃ r i l j, (r,i) ∈ f.zipIdx ∧ (l,j) ∈ r.zipIdx ∧ e = arc i (l,j) := by
  rw [network_encode] at used
  obtain ⟨⟨r,i⟩,hr,inside⟩ := List.mem_flatMap.mp used
  obtain ⟨⟨l,j⟩,hl,eq⟩ := List.mem_map.mp inside
  exact ⟨r,i,l,j,hr,hl,eq.symm⟩

private theorem functional_encode (f : CNF Nat) : functional (network (encode f)).1 = true := by
  apply (functional_exact _).mpr
  intro e he d hd first
  obtain ⟨r,i,l,j,hr,hl,rfl⟩ := private_link he
  obtain ⟨s,k,m,n,hs,hm,rfl⟩ := private_link hd
  change flag i j = flag k n at first
  obtain ⟨rfl,rfl⟩ := flag_eq first
  have same_row : r = s := at_index hr hs
  subst s
  have same_literal : l = m := at_index hl hm
  subst m
  rfl

private theorem carrier_even {f : CNF Nat} {v : Nat} (used : v ∈ carriers (encode f)) : v % 2 = 0 := by
  simp only [carriers,roots_encode,network_encode,List.mem_append] at used
  rcases used with root | sink | before | after
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp root
    simp [flag]
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp sink
    simp [flag]
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp before
    obtain ⟨r,i,l,j,_,_,rfl⟩ := private_link (by simpa only [network_encode] using he)
    simp [arc,flag]
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp after
    obtain ⟨r,i,l,j,_,_,rfl⟩ := private_link (by simpa only [network_encode] using he)
    simp [arc,flag]

private theorem ticket_odd {f : CNF Nat} {v : Nat} (used : v ∈ tickets (encode f)) : v % 2 = 1 := by
  rw [tickets,List.mem_append] at used
  rcases used with step | pair
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp step
    obtain ⟨r,i,l,j,_,_,rfl⟩ := private_link he
    simp [arc,ticket]
  · rw [table_encode] at pair
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pair
    obtain ⟨row,hr,hit⟩ := List.mem_flatten.mp hl
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    simp only [conflict,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl <;> simp [ticket]

private theorem cover_encode (f : CNF Nat) : (encode f).all coversClause = true := by
  simp [encode,conflicts,conflict,List.all_append,List.all_map,Function.comp_def,coversClause,
    readUnit,readEdge,sourceClause,negativePair,opposite_ne]

theorem checked_encode (f : CNF Nat) : checked (encode f) = true := by
  have apart : separated (encode f) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    cases yes : (tickets (encode f)).contains v
    · rfl
    · exfalso
      have even := carrier_even hv
      have odd := ticket_odd (List.contains_iff_mem.mp yes)
      omega
  simp [checked,cover_encode,functional_encode,apart]

theorem width_encode (f : CNF Nat) (r : Clause Nat) (used : r ∈ encode f) : r.length ≤ 3 := by
  simp only [encode,List.mem_append] at used
  rcases used with ((start | stop) | step) | pair
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp start
    simp
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp stop
    simp
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp step
    simp [sourceClause]
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp pair
    simp [conflict]

private theorem next_on_link {f : CNF Nat} {e : Edge} (used : e ∈ (network (encode f)).1) :
    next (network (encode f)) e.1 = some e := by
  unfold next
  cases h : (network (encode f)).1.find? (fun d => d.1 == e.1) with
  | none => exact ((List.find?_eq_none.mp h) e used (beq_self_eq_true _)).elim
  | some d =>
    have key : (d.1 == e.1) = true := List.find?_some (p := fun d : Edge => d.1 == e.1) h
    exact congrArg some ((functional_exact _).mp (functional_encode f) _ (List.mem_of_find?_eq_some h)
      _ used (beq_iff_eq.mp key))

private theorem terminal {f : CNF Nat} {r : Clause Nat} {i : Nat} (row : (r,i) ∈ f.zipIdx) :
    (network (encode f)).2.contains (flag i r.length) = true := by
  rw [List.contains_iff_mem,network_encode]
  exact List.mem_map_of_mem row

private theorem advance {f : CNF Nat} {r : Clause Nat} {i j : Nat} (row : (r,i) ∈ f.zipIdx)
    (hj : j < r.length) (xs : List Nat) :
    walkStep (network (encode f)) (flag i j,xs) = (flag i (j+1),ticket r[j] :: xs) := by
  have nonterminal : (network (encode f)).2.contains (flag i j) = false := by
    apply Bool.eq_false_of_not_eq_true
    rw [List.contains_iff_mem,network_encode]
    rintro present
    obtain ⟨⟨s,k⟩,hs,eq⟩ := List.mem_map.mp present
    change flag k s.length = flag i j at eq
    obtain ⟨rfl,same⟩ := flag_eq eq
    have same_row : r = s := at_index row hs
    subst s
    omega
  have link : arc i (r[j],j) ∈ (network (encode f)).1 := by
    rw [network_encode]
    exact List.mem_flatMap.mpr ⟨(r,i),row,List.mem_map_of_mem
      (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj))⟩
  have step := next_on_link link
  simp only [walkStep,nonterminal,Bool.false_eq_true,ite_false]
  simpa only [arc,Option.map_some,Option.getD_some] using congrArg (fun found : Option Edge =>
    (found.map fun e => (e.2.2,e.2.1 :: xs)).getD (flag i j,xs)) step

private theorem iterate_stops (ns : Network) (s : Walk) (stop : ns.2.contains s.1 = true) (k : Nat) :
    (walkStep ns)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; simp only [walkStep,stop,ite_true]

theorem demand_encode {f : CNF Nat} {r : Clause Nat} {i : Nat} (row : (r,i) ∈ f.zipIdx) :
    demandOf (network (encode f)) (flag i 0) = some (r.map ticket).reverse := by
  let ns := network (encode f)
  let endState : Walk := (flag i r.length,(r.map ticket).reverse)
  have at_step (j : Nat) (hj : j ≤ r.length) :
      (walkStep ns)^[j] (flag i 0,[]) = (flag i j,((r.take j).map ticket).reverse) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have atRow : j < r.length := by omega
      rw [Function.iterate_succ_apply',ih atRow.le,advance row atRow]
      have grow := congrArg (fun q : Clause Nat => (q.map ticket).reverse) (List.take_succ_eq_append_getElem atRow)
      apply Prod.ext
      · rfl
      · simpa only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_singleton,
          List.singleton_append] using grow.symm
  have endpoint : (walkStep ns)^[r.length] (flag i 0,[]) = endState := by
    simpa [endState] using at_step r.length le_rfl
  have stop : ns.2.contains endState.1 = true := terminal row
  have final : walk ns (flag i 0) = endState := by
    change (walkStep ns)^[ns.1.length] (flag i 0,[]) = _
    rcases Nat.le_total r.length ns.1.length with le | le
    · rw [← Nat.sub_add_cancel le,Function.iterate_add_apply,endpoint,iterate_stops ns endState stop]
    · have hit : ((walkStep ns)^[r.length] (flag i 0,[])).1 ∈ ns.2 :=
        endpoint.symm ▸ List.contains_iff_mem.mp stop
      have fixed : ns.2.contains (walk ns (flag i 0)).1 = true :=
        List.contains_iff_mem.mpr (sink_within_fuel hit)
      rw [← Nat.sub_add_cancel le,Function.iterate_add_apply] at endpoint
      exact (iterate_stops ns _ fixed _).symm.trans endpoint
  change (if ns.2.contains (walk ns (flag i 0)).1 then some (walk ns (flag i 0)).2 else none) = _
  rw [final,stop]
  rfl

theorem demands_encode (f : CNF Nat) : demands (encode f) = f.map fun r => (r.map ticket).reverse := by
  rw [demands,roots_encode,endpoints,List.filterMap_map]
  simp only [ite_true,Function.comp_def]
  rw [List.filterMap_eq_map_iff_forall_eq_some.mpr (fun p hp => demand_encode hp)]
  calc
    _ = (f.zipIdx.map Prod.fst).map (fun r => (r.map ticket).reverse) := List.map_map.symm
    _ = _ := by rw [List.zipIdx_map_fst]

end CanonicalResidual.ChainMatching.Resources.Lifting.Hardness

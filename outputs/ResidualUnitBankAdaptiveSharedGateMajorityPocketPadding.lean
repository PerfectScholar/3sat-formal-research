import ResidualUnitBankAdaptiveSharedGateMajorityPocket

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket

open Cslib.Logic.PL Finset DistinctSupports
open TwoTerminal (Names localRows touches mem_local)
open DenseLinearPadding (home localName)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel)
open LinearBarrier

set_option maxHeartbeats 750000
set_option maxRecDepth 2400

def padded (name : Nat → Nat) (f : CNF Nat) : CNF Nat := (Padding.pad f).relabel name
def tagged (name : Nat → Nat) (v : Nat) : CNF Nat := (Padding.gadget v).relabel name

private theorem count_relabel (name : Nat → Nat) (inj : Function.Injective name)
    (f : CNF Nat) (v : Nat) (b : Bool) : count (f.relabel name).flatten (name v) b = count f.flatten v b := by
  have rename : (f.relabel name).flatten = f.flatten.map (Prod.map name id) := by
    induction f with
    | nil => rfl
    | cons c tail ih =>
      change c.relabel name ++ (CNF.relabel name tail).flatten = (c ++ tail.flatten).map (Prod.map name id)
      rw [List.map_append,ih]
      rfl
  rw [count,count,rename,List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  rintro ⟨x,a⟩ _
  apply Bool.eq_iff_iff.mpr
  change ((name x,a) == (name v,b)) = true ↔ ((x,a) == (v,b)) = true
  simp only [beq_iff_eq,Prod.mk.injEq]
  exact ⟨fun h => ⟨inj h.1,h.2⟩,fun h => ⟨congrArg name h.1,h.2⟩⟩

theorem favor_relabel (name : Nat → Nat) (inj : Function.Injective name)
    (f : CNF Nat) (v : Nat) : favor (f.relabel name).flatten (name v) = favor f.flatten v := by
  unfold favor
  rw [count_relabel name inj,count_relabel name inj]

private theorem table_favor {k : Nat} (within : k < 15) :
    favor Padding.table.flatten k = Padding.bit k := by
  have checked : (List.range 15).all (fun j => favor Padding.table.flatten j == Padding.bit j) = true :=
    by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp checked k (List.mem_range.mpr within))

private theorem table_has_vote {r : Clause Nat} (listed : r ∈ Padding.table) :
    ∃ k < 15,0 < k ∧ (k,Padding.bit k) ∈ r := by
  have checked : Padding.table.all (fun r => r.any (fun l =>
    decide (l.1 < 15 ∧ 0 < l.1 ∧ l.2 = Padding.bit l.1))) = true := by decide +kernel
  obtain ⟨l,hl,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked r listed)
  obtain ⟨small,pos,sign⟩ := of_decide_eq_true good
  exact ⟨l.1,small,pos,show (l.1,Padding.bit l.1) ∈ r from sign ▸ hl⟩

private theorem block_witness {name : Nat → Nat} {v : Nat} {r : Clause Nat} (used : r ∈ tagged name v) :
    ∃ k < 15,0 < k ∧ (name (localName v k),Padding.bit k) ∈ r := by
  obtain ⟨outer,hm,rfl⟩ := List.mem_map.mp used
  obtain ⟨inner,ht,rfl⟩ := List.mem_map.mp hm
  obtain ⟨k,small,pos,h⟩ := table_has_vote ht
  exact ⟨k,small,pos,List.mem_map_of_mem (f := Prod.map name id)
    (List.mem_map_of_mem (f := Prod.map (localName v) id) h)⟩

private theorem unmap_lit {name : Nat → Nat} (inj : Function.Injective name) {r : Clause Nat}
    {v : Nat} {b : Bool} (used : (name v,b) ∈ r.relabel name) : (v,b) ∈ r := by
  obtain ⟨⟨x,c⟩,present,eq⟩ := List.mem_map.mp used
  change (name x,c) = (name v,b) at eq
  obtain ⟨ids,sign⟩ := Prod.mk.inj eq
  exact (inj ids) ▸ (sign ▸ present)

private theorem joint_in_gadget {v k : Nat} (small : k < 15) :
    ∃ r ∈ Padding.gadget v,localName v 1 ∈ support r ∧ localName v k ∈ support r := by
  by_cases same : k = 1
  · subst k
    obtain ⟨r,listed,knew,_⟩ := Padding.gadget_clique (v := v) (j := 1) (k := 0)
      (by decide) (by decide) (by decide)
    exact ⟨r,listed,knew,knew⟩
  · exact Padding.gadget_clique (by decide) small (Ne.symm same)

private theorem gadget_live {f : CNF Nat} {v : Nat} (seen : v ∈ f.distinctVars)
    (name : Nat → Nat) {k : Nat} (small : k < 15) : name (localName v k) ∈ (padded name f).distinctVars := by
  obtain ⟨r,hr,_,atK⟩ := joint_in_gadget small
  obtain ⟨⟨x,b⟩,hl,eq⟩ := support_mem.mp atK
  change x = localName v k at eq
  subst x
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r.relabel name,
    List.mem_map_of_mem (Padding.gadget_subset seen hr),b,
    List.mem_map_of_mem (f := Prod.map name id) hl⟩)

private theorem tagged_neighbors {f : CNF Nat} {v : Nat} (seen : v ∈ f.distinctVars)
    (name : Nat → Nat) (inj : Function.Injective name) (w : Nat) :
    w ∈ NeutralPart.neighbors (padded name f) (name (localName v 1)) ↔
    ∃ k < 15,w = name (localName v k) := by
  constructor
  · intro neighbor
    obtain ⟨c,hc,a,b,ls,lw⟩ := NeutralPart.mem_neighbors.mp neighbor
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have block := Padding.private_row hr (by decide : 0 < 1) (by decide : 1 < 15)
      (support_mem.mpr ⟨_,unmap_lit inj ls,rfl⟩)
    obtain ⟨⟨x,bit⟩,history,eq⟩ := List.mem_map.mp lw
    obtain ⟨k,small,address⟩ := Padding.gadget_names block (support_mem.mpr ⟨_,history,rfl⟩)
    have label : name x = w := congrArg Prod.fst eq
    exact ⟨k,small,label.symm.trans (congrArg name address)⟩
  · rintro ⟨k,small,rfl⟩
    obtain ⟨r,hr,left,right⟩ := joint_in_gadget small
    obtain ⟨⟨x,a⟩,hA,eA⟩ := support_mem.mp left
    obtain ⟨⟨y,b⟩,hB,eB⟩ := support_mem.mp right
    change x = localName v 1 at eA
    change y = localName v k at eB
    subst x
    subst y
    exact NeutralPart.mem_neighbors.mpr ⟨r.relabel name,List.mem_map_of_mem (Padding.gadget_subset seen hr),
      a,b,List.mem_map_of_mem (f := Prod.map name id) hA,List.mem_map_of_mem (f := Prod.map name id) hB⟩

def privateNames (f : CNF Nat) (name : Nat → Nat) (v : Nat) : Names :=
  pocket ((padded name f,name (home v)),name (localName v 1))

theorem private_names_exact {f : CNF Nat} {v : Nat} (seen : v ∈ f.distinctVars)
    (name : Nat → Nat) (inj : Function.Injective name) (w : Nat) :
    w ∈ privateNames f name v ↔ ∃ k < 15,0 < k ∧ w = name (localName v k) := by
  rw [privateNames,pocket,List.mem_filter,tagged_neighbors seen name inj]
  constructor
  · rintro ⟨⟨k,small,rfl⟩,away⟩
    have off := bne_iff_ne.mp away
    refine ⟨k,small,?_ ,rfl⟩
    by_contra! zero
    have kZero : k = 0 := by omega
    exact off (by simp [localName,kZero])
  · rintro ⟨k,small,pos,rfl⟩
    refine ⟨⟨k,small,rfl⟩,bne_iff_ne.mpr ?_⟩
    intro eq
    have same := inj eq
    unfold localName at same
    omega

private theorem map_touches {name : Nat → Nat} {area : Names} {c : Clause Nat}
    (seen : touches area (c.relabel name) = true) :
    ∃ l ∈ c,name l.1 ∈ area := by
  obtain ⟨l,hl,inside⟩ := (TwoTerminal.touches_iff ..).mp seen
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
  exact ⟨q,hq,inside⟩

private theorem own_attachment {name : Nat → Nat} (inj : Function.Injective name)
    {f : CNF Nat} {v u : Nat} (seen : v ∈ f.distinctVars) {r : Clause Nat}
    (rInBlock : r ∈ Padding.gadget u) (touch : touches (privateNames f name v) (r.relabel name) = true) :
    u = v := by
  obtain ⟨l,hl,h⟩ := map_touches touch
  obtain ⟨k,hk,_,equal⟩ := (private_names_exact seen name inj _).mp h
  obtain ⟨j,hj,other⟩ := Padding.gadget_names rInBlock (support_mem.mpr ⟨l,hl,rfl⟩)
  have determined := (inj equal).symm.trans other
  unfold localName home at determined
  omega

private theorem one_group {α β : Type} {xs : List α} (unique : xs.Nodup)
    {q : α} (listed : q ∈ xs) (g : α → List β)
    (absent : ∀ x ∈ xs,x ≠ q → g x = []) : xs.flatMap g = g q := by
  induction xs with
  | nil => exact (List.not_mem_nil listed).elim
  | cons x xs ih =>
    obtain ⟨noHead,nodup⟩ := List.nodup_cons.mp unique
    by_cases eq : x = q
    · subst x
      have tail : xs.flatMap g = [] := List.flatMap_eq_nil_iff.mpr fun v hv =>
        absent v (List.mem_cons_of_mem _ hv) (fun eq => noHead (eq ▸ hv))
      simp [tail]
    · have hx := (List.mem_cons.mp listed).resolve_left (Ne.symm eq)
      simp [absent x List.mem_cons_self eq,ih nodup hx (fun v hv => absent v (List.mem_cons_of_mem _ hv))]

theorem local_gadget {f : CNF Nat} {v : Nat} (seen : v ∈ f.distinctVars)
    (name : Nat → Nat) (inj : Function.Injective name) :
    localRows (padded name f) (privateNames f name v) = tagged name v := by
  let inside := privateNames f name v
  let rows := fun u => (tagged name u).filter (touches inside)
  change (((f.relabel home ++ f.distinctVars.flatMap Padding.gadget).map (Clause.relabel name)).filter
    (touches inside)) = tagged name v
  rw [List.map_append,List.filter_append,List.map_flatMap,List.filter_flatMap]
  have payload : ((f.relabel home).map (Clause.relabel name)).filter (touches inside) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc hits
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    obtain ⟨base,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,hl,inScope⟩ := map_touches hits
    obtain ⟨j,_,pos,eq⟩ := (private_names_exact seen name inj _).mp inScope
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    have names : home b.1 = localName v j := inj eq
    simp only [localName,home] at names
    omega
  rw [payload,List.nil_append]
  change f.distinctVars.flatMap rows = tagged name v
  have only : ∀ u ∈ f.distinctVars,u ≠ v → rows u = [] := by
    intro u _ neq
    apply List.filter_eq_nil_iff.mpr
    intro c hc hits
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    exact neq (own_attachment inj seen hr hits)
  have all : rows v = tagged name v := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨k,small,pos,lit⟩ := block_witness hr
    exact (TwoTerminal.touches_iff ..).mpr ⟨_,lit,
      (private_names_exact seen name inj _).mpr ⟨k,small,pos,rfl⟩⟩
  exact (one_group (CNF.nodup_distinctVars _) seen rows only).trans all

private theorem certified_gadget {f : CNF Nat} {v : Nat} (seen : v ∈ f.distinctVars)
    (name : Nat → Nat) (inj : Function.Injective name) :
    certify (padded name f) (privateNames f name v) = true := by
  rw [certify,local_gadget seen name inj]
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨k,small,pos,lit⟩ := block_witness hc
  have inside : name (localName v k) ∈ privateNames f name v :=
    (private_names_exact seen name inj _).mpr ⟨k,small,pos,rfl⟩
  have live : name (localName v k) ∈ (tagged name v).distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,Padding.bit k,lit⟩)
  have eq : (majority (tagged name v)).contains (name (localName v k)) = Padding.bit k := by
    rw [votes_exact live]
    change favor ((Padding.table.relabel (localName v)).relabel name).flatten (name (localName v k)) = Padding.bit k
    rw [favor_relabel name inj,favor_relabel (localName v) (Padding.local_inj v)]
    exact table_favor small
  exact List.any_eq_true.mpr ⟨_,lit,Bool.and_eq_true_iff.mpr
    ⟨List.contains_iff_mem.mpr inside,beq_iff_eq.mpr eq⟩⟩

theorem gadget_selected {f : CNF Nat} {v : Nat} (seen : v ∈ f.distinctVars)
    (name : Nat → Nat) (inj : Function.Injective name) :
    privateNames f name v ∈ areas (padded name f) := by
  have root := gadget_live seen name (k := 0) (by decide)
  have seed := gadget_live seen name (k := 1) (by decide)
  exact certified_listed (root := name (home v)) (seed := name (localName v 1))
    root seed (certified_gadget seen name inj)

theorem contract_sublist_payload (f : CNF Nat) (name : Nat → Nat) (inj : Function.Injective name) :
    (contract (padded name f)).Sublist ((f.relabel home).relabel name) := by
  let removed := (areas (padded name f)).flatten
  change ((((f.relabel home ++ f.distinctVars.flatMap Padding.gadget).map (Clause.relabel name)).filter
    (fun r => !touches removed r))).Sublist ((f.relabel home).relabel name)
  rw [List.map_append,List.filter_append,List.map_flatMap,List.filter_flatMap]
  have dead (v : Nat) (seen : v ∈ f.distinctVars) :
      ((tagged name v).filter (fun r => !touches removed r)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    obtain ⟨k,small,pos,lit⟩ := block_witness hc
    have inside := (private_names_exact seen name inj _).mpr ⟨k,small,pos,rfl⟩
    have erased : name (localName v k) ∈ removed :=
      List.mem_flatten.mpr ⟨privateNames f name v,gadget_selected seen name inj,inside⟩
    have yes := (TwoTerminal.touches_iff removed c).mpr ⟨_,lit,erased⟩
    simp [yes]
  have gone : (f.distinctVars.flatMap fun v => (tagged name v).filter (fun r => !touches removed r)) = [] :=
    List.flatMap_eq_nil_iff.mpr dead
  change ((((f.relabel home).relabel name).filter (fun r => !touches removed r)) ++
    f.distinctVars.flatMap (fun v => (tagged name v).filter (fun r => !touches removed r))).Sublist _
  rw [gone,List.append_nil]
  exact List.filter_sublist

theorem contract_padded_sat (f : CNF Nat) (name : Nat → Nat) (inj : Function.Injective name) :
    (contract (padded name f)).Satisfiable ↔ f.Satisfiable := by
  rw [contract_sat,padded,CNF.satisfiable_relabel inj,Padding.pad_sat]

theorem row_bound (f : CNF Nat) (name : Nat → Nat) (inj : Function.Injective name) :
    (contract (padded name f)).length ≤ f.length :=
  (contract_sublist_payload f name inj).length_le.trans_eq (by simp [CNF.relabel])

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket

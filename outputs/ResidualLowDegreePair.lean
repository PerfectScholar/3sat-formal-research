import ResidualLowDegreeScheduleNative

/-! At a singleton fixed point, every two-name two-port region is witnessed by a degree-three edge. -/
namespace CanonicalResidual.LowDegreePair

open Cslib.Logic.PL DistinctSupports
open SingletonScope (neighbors neighbors_mem low)
open TwoTerminal (Names Ends Region Allowed Closed valid valid_iff)

def ports (ns : Names) (w : Nat) : Names := ns.filter (· != w)

def proposal (v : Nat) (ns : Names) (w : Nat) : Region :=
  let ps := ports ns w
  ((ps.getD 0 0,ps.getD 1 0),[v,w])

def offers (v : Nat) (ns : Names) : List Region :=
  if ns.length == 3 then ns.map (proposal v ns) else []

def candidates (f : CNF Nat) : List Region :=
  f.distinctVars.flatMap fun v => offers v (neighbors f v)

def first (f : CNF Nat) : Option Region := (candidates f).find? (valid 2 f)

private theorem neighbors_nodup (f : CNF Nat) (v : Nat) : (neighbors f v).Nodup :=
  (CNF.nodup_distinctVars _).filter _

private theorem live_neighbor {f : CNF Nat} {v w : Nat} (h : w ∈ neighbors f v) :
    w ∈ f.distinctVars := by
  obtain ⟨_,r,hr,_,hit⟩ := neighbors_mem.mp h
  obtain ⟨⟨y,b⟩,hl,eq⟩ := support_mem.mp hit
  change y = w at eq
  subst y
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩)

private theorem near_symm {f : CNF Nat} {v w : Nat} (h : w ∈ neighbors f v) : v ∈ neighbors f w := by
  obtain ⟨apart,r,hr,vIn,wIn⟩ := neighbors_mem.mp h
  exact neighbors_mem.mpr ⟨apart.symm,r,hr,wIn,vIn⟩

private theorem offers_length (v : Nat) (ns : Names) : (offers v ns).length ≤ 3 := by
  by_cases size : ns.length = 3 <;> simp [offers,size]

theorem candidates_length (f : CNF Nat) : (candidates f).length ≤ 3 * f.numVars := by
  have bound (vs : Names) : (vs.flatMap (fun v => offers v (neighbors f v))).length ≤ 3 * vs.length := by
    induction vs with
    | nil => simp
    | cons v tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have each := offers_length v (neighbors f v)
      omega
  simpa only [candidates,CNF.length_distinctVars] using bound f.distinctVars

private theorem listed {f : CNF Nat} {q : Region} (h : q ∈ candidates f) :
    ∃ v ∈ f.distinctVars, ∃ w ∈ neighbors f v,
      (neighbors f v).length = 3 ∧ q = proposal v (neighbors f v) w := by
  obtain ⟨v,live,hv⟩ := List.mem_flatMap.mp h
  by_cases size : (neighbors f v).length = 3
  · obtain ⟨w,near,rfl⟩ := List.mem_map.mp (by simpa [offers,size] using hv)
    exact ⟨v,live,w,near,size,rfl⟩
  · simp [offers,size] at hv

private theorem mem_ports {v : Nat} {ns : Names} {w : Nat} :
    v ∈ ports ns w ↔ v ∈ ns ∧ v ≠ w := by simp [ports]

private theorem ports_pair {ns : Names} {w : Nat} (unique : ns.Nodup)
    (size : ns.length = 3) (near : w ∈ ns) :
    ports ns w = [(ports ns w).getD 0 0,(ports ns w).getD 1 0] := by
  have eq : (ports ns w).toFinset = ns.toFinset.erase w := by
    ext n
    simp only [List.mem_toFinset,mem_ports,Finset.mem_erase]
    tauto
  have two : (ports ns w).length = 2 := by
    have portUnique : (ports ns w).Nodup := unique.filter _
    rw [← List.toFinset_card_of_nodup portUnique,eq,
      Finset.card_erase_of_mem (List.mem_toFinset.mpr near),List.toFinset_card_of_nodup unique,size]
  obtain ⟨x,y,h⟩ : ∃ x y, ports ns w = [x,y] := by
    cases ps : ports ns w with
    | nil => simp [ps] at two
    | cons x ys =>
      cases ys with
      | nil => simp [ps] at two
      | cons y zs =>
        have zero : zs.length = 0 := by simp only [ps,List.length_cons] at two; omega
        cases List.length_eq_zero_iff.mp zero
        exact ⟨x,y,rfl⟩
  rw [h]
  rfl

theorem first_spec {f : CNF Nat} {q : Region} (found : first f = some q) :
    Allowed f 2 q.1 q.2 ∧ q.1.1 ∈ f.distinctVars ∧ q.1.2 ∈ f.distinctVars := by
  have pass := (valid_iff 2 f q).mp (List.find?_some (p := valid 2 f) found)
  obtain ⟨v,_,w,near,size,rfl⟩ := listed (List.mem_of_find?_eq_some found)
  have names := ports_pair (neighbors_nodup f v) size near
  have left : (ports (neighbors f v) w).getD 0 0 ∈ ports (neighbors f v) w := by
    rw [names] at *
    simp [List.getD]
  have right : (ports (neighbors f v) w).getD 1 0 ∈ ports (neighbors f v) w := by
    rw [names] at *
    simp [List.getD]
  exact ⟨pass,live_neighbor (mem_ports.mp left).1,live_neighbor (mem_ports.mp right).1⟩

private theorem closed_neighbors {f : CNF Nat} {v : Nat} {inside : Names} {border : Ends}
    (closed : Closed f border inside) (whereV : v ∈ inside) {w : Nat} (near : w ∈ neighbors f v) :
    w ∈ inside ∨ w = border.1 ∨ w = border.2 := by
  obtain ⟨_,r,hr,onV,onW⟩ := neighbors_mem.mp near
  obtain ⟨l,hl,name⟩ := support_mem.mp onV
  obtain ⟨m,hm,target⟩ := support_mem.mp onW
  have present : r ∈ TwoTerminal.localRows f inside :=
    TwoTerminal.mem_local.mpr ⟨hr,l,hl,name.symm ▸ whereV⟩
  exact target ▸ closed r present m hm

private theorem tight {f : CNF Nat} {v w : Nat} {border : Ends}
    (atLeast : 3 ≤ (neighbors f v).length) (closed : Closed f border [v,w]) :
    (neighbors f v).length = 3 ∧ ∀ u, u ∈ neighbors f v ↔ u ∈ [w,border.1,border.2] := by
  let target : Names := [w,border.1,border.2]
  have sub : neighbors f v ⊆ target := by
    intro u hu
    have diff := (neighbors_mem.mp hu).1
    rcases closed_neighbors closed (by simp : v ∈ [v,w]) hu with h | h | h
    · exact List.mem_cons.mpr (.inl (by simpa [diff] using h))
    · simp [target,h]
    · simp [target,h]
  have fsSub : (neighbors f v).toFinset ⊆ target.toFinset := by
    intro n hn
    exact List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hn))
  have upper := List.toFinset_card_le target
  have lower : 3 ≤ (neighbors f v).toFinset.card := by
    rw [List.toFinset_card_of_nodup (neighbors_nodup f v)]
    exact atLeast
  have cards := Finset.card_le_card fsSub
  have targetLen : target.length = 3 := rfl
  have same : (neighbors f v).toFinset = target.toFinset :=
    Finset.eq_of_subset_of_card_le fsSub (by omega)
  refine ⟨by rw [← List.toFinset_card_of_nodup (neighbors_nodup f v)]; omega,?_⟩
  intro u
  rw [← List.mem_toFinset,← List.mem_toFinset, same]

theorem fixed_pair_ports {f : CNF Nat} {v w : Nat} {border : Ends}
    (fixed : LowDegreeProjection.pick f = none)
    (ok : Allowed f 2 border [v,w]) :
    (neighbors f v).length = 3 ∧ (neighbors f w).length = 3 ∧
    (∀ u, u ∈ neighbors f v ↔ u ∈ [w,border.1,border.2]) ∧
    (∀ u, u ∈ neighbors f w ↔ u ∈ [v,border.1,border.2]) := by
  have high (a : Nat) (live : a ∈ f.distinctVars) : 3 ≤ (neighbors f a).length := by
    have no := List.find?_eq_none.mp fixed a live
    by_contra! small
    exact no (show low f a = true from decide_eq_true (by omega : (neighbors f a).length ≤ 2))
  have active := ok.2.2.2.2.1
  have closure := ok.2.2.2.2.2.2
  obtain ⟨firstSize,firstNames⟩ := tight (high v (active (by simp))) closure
  have swapped : Closed f border [w,v] := by
    intro r hr l hl
    have original : r ∈ TwoTerminal.localRows f [v,w] := by
      obtain ⟨source,m,hm,name⟩ := TwoTerminal.mem_local.mp hr
      exact TwoTerminal.mem_local.mpr ⟨source,m,hm,by simpa [List.mem_cons,or_comm] using name⟩
    have old := closure r original l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at old ⊢
    tauto
  obtain ⟨secondSize,secondNames⟩ := tight (high w (active (by simp))) swapped
  exact ⟨firstSize,secondSize,firstNames,secondNames⟩

theorem first_complete {f : CNF Nat} {v w : Nat} {border : Ends}
    (fixed : LowDegreeProjection.pick f = none)
    (ok : Allowed f 2 border [v,w]) : ∃ q, first f = some q := by
  obtain ⟨size,_,areNeighbors,_⟩ := fixed_pair_ports fixed ok
  have live : v ∈ f.distinctVars := ok.2.2.2.2.1 (by simp)
  have near : w ∈ neighbors f v := (areNeighbors w).mpr (by simp)
  let ns := neighbors f v
  let q := proposal v ns w
  have hq : q ∈ candidates f := List.mem_flatMap.mpr ⟨v,live,by
    simp only [offers,size,beq_self_eq_true,ite_true]
    exact List.mem_map_of_mem near⟩
  have ps := ports_pair (neighbors_nodup f v) size near
  have chosen (u : Nat) : u = q.1.1 ∨ u = q.1.2 ↔ u = border.1 ∨ u = border.2 := by
    change u = (ports ns w).getD 0 0 ∨ u = (ports ns w).getD 1 0 ↔ _
    have displayed : u ∈ ports ns w ↔ u = (ports ns w).getD 0 0 ∨ u = (ports ns w).getD 1 0 := by
      conv_lhs => rw [ps]
      simp [ns]
    rw [← displayed,mem_ports,show u ∈ ns ↔ _ from areNeighbors u]
    have noLeft : border.1 ≠ w := fun h => ok.2.1 (by simp [h])
    have noRight : border.2 ≠ w := fun h => ok.2.2.1 (by simp [h])
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    grind
  have hvalid : valid 2 f q = true := (valid_iff 2 f q).mpr (by
    change Allowed f 2 q.1 [v,w]
    have a := (chosen q.1.1).mp (.inl rfl)
    have b := (chosen q.1.2).mp (.inr rfl)
    have apart : q.1.1 ≠ q.1.2 := by
      intro eq
      have x := (chosen border.1).mpr (.inl rfl)
      have y := (chosen border.2).mpr (.inr rfl)
      grind [ok.1]
    refine ⟨apart,?_,?_,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1,?_⟩
    · exact a.elim (fun h => h.symm ▸ ok.2.1) (fun h => h.symm ▸ ok.2.2.1)
    · exact b.elim (fun h => h.symm ▸ ok.2.1) (fun h => h.symm ▸ ok.2.2.1)
    · intro r hr l hl
      exact (ok.2.2.2.2.2.2 r hr l hl).imp_right (chosen l.1).mpr)
  cases result : first f with
  | none => exact (List.find?_eq_none.mp result q hq hvalid).elim
  | some found => exact ⟨found,rfl⟩

end CanonicalResidual.LowDegreePair

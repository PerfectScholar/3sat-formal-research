import ResidualFanoOverlapComponentNative
import ResidualSemanticSupportChoiceMatchingNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Capacity

open Cslib.Logic.PL
open Projection (inside ports packet triangles boundary)
open SemanticSupport.ChoiceMatching (Choice Lists decideMatch decideMatch_exact)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

set_option maxHeartbeats 1450000

abbrev Indexed := Located × Nat
abbrev Roster := List Indexed
abbrev Hosts := List (Nat × Nat)

def hosts (q : Roster × Nat) : Hosts :=
  (q.1.filter fun p => (inside p.1.1).contains q.2).map (fun p => (p.2,p.1.2))

def owner (hs : Hosts) : Nat := (hs.headD (0,0)).2

def uniform (hs : Hosts) : Bool := hs.all (fun p => p.2 == owner hs)

def otherHosts (q : Hosts × Nat) : Hosts := q.1.filter fun p => p.1 != q.2

def exceptions (hs : Hosts) : Hosts := hs.filter fun p => uniform (otherHosts (hs,p.1))

def eligible (hs : Hosts) : Bool := uniform hs || !(exceptions hs).isEmpty

def candidates (q : (CNF Nat × List Site) × Roster) : List Nat :=
  (hiddenBy q.1).filter fun x => eligible (hosts (q.2,x))

def reserves (q : Roster × List Nat) : List Nat :=
  (q.1.filter fun p => (inside p.1.1).all q.2.contains).map Prod.snd

def freeCode (x : Nat) : Choice := (1,x,false)
def paidCode (i : Nat) : Choice := (0,i,false)

def offers (q : (Roster × List Nat) × Nat) : List Choice :=
  let hs := hosts (q.1.1,q.2)
  if uniform hs then [freeCode q.2] else
    ((exceptions hs).filter fun p => q.1.2.contains p.1).map fun p => paidCode p.1

def menus (q : (Roster × List Nat) × List Nat) : Lists := q.2.map fun x => offers (q.1,x)

def requests (q : Roster × List Nat) : List Nat := q.2.filter fun x => !(uniform (hosts (q.1,x)))

def canHide (q : Roster × List Nat) : Bool := decideMatch (menus ((q.1,reserves q),requests q))

private theorem host_mem {ls : List Located} {p : Indexed} (hp : p ∈ ls.zipIdx) {x : Nat}
    (hx : x ∈ inside p.1.1) : (p.2,p.1.2) ∈ hosts (ls.zipIdx,x) :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨hp,List.contains_iff_mem.mpr hx⟩)

private theorem reserved {ls : List Located} {h : List Nat} {p : Indexed} (hp : p ∈ ls.zipIdx)
    (hit : p.2 ∈ reserves (ls.zipIdx,h)) : ∀ x ∈ inside p.1.1,x ∈ h := by
  obtain ⟨t,seen,eq⟩ := List.mem_map.mp hit
  have tt : t ∈ ls.zipIdx := (List.mem_filter.mp seen).1
  have at1 := List.mem_zipIdx_iff_getElem?.mp tt
  have at2 := List.mem_zipIdx_iff_getElem?.mp hp
  have same : t.1 = p.1 := by
    rw [eq] at at1
    exact Option.some.inj (at1.symm.trans at2)
  have every := (List.mem_filter.mp seen).2
  intro x hx
  exact List.contains_iff_mem.mp (List.all_eq_true.mp every x (by simpa only [same] using hx))

private theorem owner_eq {hs : Hosts} (same : uniform hs = true) {p : Nat × Nat} (hit : p ∈ hs) :
    p.2 = owner hs := beq_iff_eq.mp (List.all_eq_true.mp same p hit)

private theorem opposite_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide

theorem uniform_iff_always_avoidable (hs : Hosts) : uniform hs = true ↔
    ∀ a : Nat → Bool, ∃ b : Bool, ∀ p ∈ hs,b ≠ a p.2 := by
  constructor
  · intro same a
    exact ⟨!a (owner hs),fun p used => by rw [owner_eq same used]; exact opposite_ne _⟩
  · intro all
    cases hs with
    | nil => rfl
    | cons h tail =>
      apply List.all_eq_true.mpr
      intro p used
      apply beq_iff_eq.mpr
      change p.2 = h.2
      by_contra apart
      obtain ⟨b,misses⟩ := all (fun x => decide (x = h.2))
      have missTrue := misses h List.mem_cons_self
      have missFalse := misses p used
      simp only [decide_true,apart,decide_false] at missTrue missFalse
      cases b <;> contradiction

private theorem offer_paid {ls : List Located} {h : List Nat} {x : Nat} {c : Choice}
    (seen : c ∈ offers ((ls.zipIdx,reserves (ls.zipIdx,h)),x)) (diff : uniform (hosts (ls.zipIdx,x)) ≠ true) :
    ∃ p ∈ hosts (ls.zipIdx,x), c = paidCode p.1 ∧
      uniform (otherHosts (hosts (ls.zipIdx,x),p.1)) = true ∧ p.1 ∈ reserves (ls.zipIdx,h) := by
  simp only [offers,diff] at seen
  obtain ⟨p,live,chosen⟩ := List.mem_map.mp seen
  obtain ⟨tag,free⟩ := List.mem_filter.mp live
  obtain ⟨before,agrees⟩ := List.mem_filter.mp tag
  exact ⟨p,before,chosen.symm,agrees,List.contains_iff_mem.mp free⟩

private theorem chooseMenus {q : Roster × List Nat} {h : List Nat} (pass : decideMatch (menus (q,h)) = true) :
    ∃ pick : Nat → Choice,
      (∀ x ∈ h, pick x ∈ offers (q,x)) ∧
      (∀ x ∈ h,∀ y ∈ h,pick x = pick y → x = y) := by
  classical
  let rows := menus (q,h)
  obtain ⟨choose,unique,valid⟩ := (decideMatch_exact rows).mp pass
  have find (x : Nat) (hx : x ∈ h) : ∃ i : Fin h.length,h[i.val] = x := by
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨i,hi⟩,eq⟩
  let index (x : Nat) (hx : x ∈ h) := Classical.choose (find x hx)
  have key (x : Nat) (hx : x ∈ h) : h[(index x hx).val] = x := Classical.choose_spec (find x hx)
  let castRow : Fin h.length ≃ Fin rows.length := finCongr (List.length_map _).symm
  let pick (x : Nat) : Choice := if hx : x ∈ h then choose (castRow (index x hx)) else freeCode x
  have chosen (x : Nat) (hx : x ∈ h) : pick x = choose (castRow (index x hx)) := by simp [pick,hx]
  refine ⟨pick,?_,?_⟩
  · intro x hx
    rw [chosen x hx]
    have on := valid (castRow (index x hx))
    simp only [rows,menus,List.getElem_map] at on
    change choose (castRow (index x hx)) ∈ offers (q,h[(index x hx).val]) at on
    rwa [key x hx] at on
  · intro x hx y hy eq
    rw [chosen x hx,chosen y hy] at eq
    have idx := castRow.injective (unique eq)
    exact (key x hx).symm.trans ((congrArg (fun i : Fin h.length => h[i.val]) idx).trans (key y hy))

theorem hasPlan {ls : List Located} {h : List Nat} (pass : canHide (ls.zipIdx,h) = true) :
    ∃ pick : Nat → Choice,
      (∀ x ∈ h, pick x ∈ offers ((ls.zipIdx,reserves (ls.zipIdx,h)),x)) ∧
      (∀ x ∈ h,∀ y ∈ h,pick x = pick y → x = y) := by
  let ds := requests (ls.zipIdx,h)
  obtain ⟨select,available,unique⟩ := chooseMenus (h := ds) pass
  let pick (x : Nat) : Choice := if x ∈ ds then select x else freeCode x
  have needs (x : Nat) (used : x ∈ ds) : uniform (hosts (ls.zipIdx,x)) ≠ true := by
    intro same
    have h := (List.mem_filter.mp used).2
    simp [same] at h
  have bypass (x : Nat) (used : x ∈ h) (omitted : x ∉ ds) : uniform (hosts (ls.zipIdx,x)) = true := by
    cases same : uniform (hosts (ls.zipIdx,x))
    · exact (omitted (List.mem_filter.mpr ⟨used,by simp [same]⟩)).elim
    · rfl
  have tag (x : Nat) (used : x ∈ ds) : (select x).1 = 0 := by
    obtain ⟨p,_,selected,_,_⟩ := offer_paid (available x used) (needs x used)
    rw [selected]
    rfl
  refine ⟨pick,?_,?_⟩
  · intro x hx
    by_cases listed : x ∈ ds
    · simpa only [pick,ite_eq_left listed] using available x listed
    · simp [pick,listed,offers,bypass x hx listed]
  · intro x hx y hy same
    by_cases one : x ∈ ds <;> by_cases two : y ∈ ds
    · exact unique x one y two (by simpa [pick,one,two] using same)
    · have bad : (select x).1 = 1 := by simpa [pick,one,two,freeCode] using congrArg Prod.fst same
      exact (Nat.zero_ne_one ((tag x one).symm.trans bad)).elim
    · have bad : 1 = (select y).1 := by simpa [pick,one,two,freeCode] using congrArg Prod.fst same
      exact (Nat.one_ne_zero (bad.trans (tag y two))).elim
    · simpa [pick,one,two,freeCode] using congrArg (fun c : Choice => c.2.1) same

def hiddenValue (ls : List Located) (pick : Nat → Choice) (a : Nat → Bool) (x : Nat) : Bool :=
  let hs := hosts (ls.zipIdx,x)
  if uniform hs then !a (owner hs) else !a (owner (otherHosts (hs,(pick x).2.1)))

private theorem charge {ls : List Located} {h : List Nat} {a : Nat → Bool}
    {pick : Nat → Choice} {x : Nat} {p : Indexed} (hp : p ∈ ls.zipIdx) (hx : x ∈ inside p.1.1)
    (allowed : pick x ∈ offers ((ls.zipIdx,reserves (ls.zipIdx,h)),x))
    (on : hiddenValue ls pick a x = a p.1.2) :
    pick x = paidCode p.2 ∧ ∀ z ∈ inside p.1.1,z ∈ h := by
  let hs := hosts (ls.zipIdx,x)
  have occurs : (p.2,p.1.2) ∈ hs := host_mem hp hx
  change (if uniform hs then !a (owner hs) else !a (owner (otherHosts (hs,(pick x).2.1)))) = a p.1.2 at on
  by_cases same : uniform hs = true
  · rw [ite_eq_left same,← owner_eq same occurs] at on
    exact (opposite_ne _ on).elim
  · obtain ⟨t,_,mark,one,free⟩ := offer_paid allowed same
    have seat : p.2 = t.1 := by
      by_contra aside
      have other : (p.2,p.1.2) ∈ otherHosts (hs,t.1) :=
        List.mem_filter.mpr ⟨occurs,bne_iff_ne.mpr aside⟩
      have agreed := owner_eq one other
      rw [ite_eq_right same,mark] at on
      change (!a (owner (otherHosts (hs,t.1)))) = a p.1.2 at on
      rw [← agreed] at on
      exact opposite_ne _ on
    exact ⟨seat.symm ▸ mark,reserved hp (seat.symm ▸ free)⟩

private theorem triangle_internal {s : Site} {t : Triple} (seen : t ∈ triangles s) :
    t.2.1 ∈ inside s ∧ t.2.2 ∈ inside s := by
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inside]

private theorem pair_distinct {s : Site} (simple : (inside s).Nodup) {t : Triple} (seen : t ∈ triangles s) :
    t.2.1 ≠ t.2.2 := by
  simp only [inside,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
    not_or,and_true] at simple
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

theorem catalog_simple {f : CNF Nat} {s : Site} (seen : s ∈ catalog f) : (inside s).Nodup := by
  obtain ⟨seed,checked,hit⟩ := List.mem_flatMap.mp seen
  obtain ⟨member,last⟩ := List.mem_filter.mp hit
  have equal : s.1 = seed := (mem_group.mp member).1
  have tag := (List.mem_filter.mp checked).2
  change increasingSeed seed = true at tag
  have shape : s.1.1 < s.1.2.1 ∧ s.1.2.1 < s.1.2.2 := by
    rw [← equal] at tag
    simpa [increasingSeed] using tag
  have final : s.1.2.2 < s.2.1 := of_decide_eq_true last
  obtain ⟨first,second⟩ := shape
  have ac := first.trans second
  have bd := second.trans final
  have ad := ac.trans final
  simp [inside,Nat.ne_of_lt first,Nat.ne_of_lt second,Nat.ne_of_lt final,
    Nat.ne_of_lt ac,Nat.ne_of_lt bd,Nat.ne_of_lt ad]

theorem matched_fragments_exact (ss : List Site) (h : List Nat) (a : Nat → Bool)
    (simple : ∀ s ∈ ss,(inside s).Nodup) (openPorts : ∀ x ∈ portBank ss,x ∉ h)
    (pass : canHide ((locate ss).zipIdx,h) = true) :
    (fragments (locate ss,h)).eval a = true ↔
      ∃ b : Nat → Bool, (∀ x ∉ h,b x = a x) ∧ ∀ s ∈ ss,(packet s).eval b = true := by
  simp only [fragments,CNF.eval_flatMap_eq_true_iff,CNF.eval_append,Bool.and_eq_true,link_exact]
  have preserved {s : Site} (mem : s ∈ ss) {x : Nat} (hx : x ∈ ports s) : x ∉ h :=
    openPorts x (List.mem_flatMap.mpr ⟨s,mem,hx⟩)
  constructor
  · intro source
    let ls := locate ss
    obtain ⟨pick,offered,injective⟩ := hasPlan pass
    let b (x : Nat) := if x ∈ h then hiddenValue ls pick a x else a x
    have unchanged (x : Nat) (miss : x ∉ h) : b x = a x := by simp [b,miss]
    refine ⟨b,unchanged,?_⟩
    intro s hs
    let rep := Batch.representative (network ss) (anchor s)
    have located : (s,rep) ∈ ls := located_iff.mpr ⟨hs,rfl⟩
    obtain ⟨j,hj,same⟩ := List.mem_iff_getElem.mp located
    let p : Indexed := ((s,rep),j)
    have here : p ∈ ls.zipIdx := List.mem_zipIdx_iff_getElem?.mpr
      ((List.getElem?_eq_getElem hj).trans (congrArg some same))
    obtain ⟨linked,rest⟩ := source _ located
    obtain ⟨equalities,pairs⟩ := (Projection.boundary_pairs s h a).mp rest
    have root := unchanged (anchor s) (preserved hs (by simp [ports]))
    have second := unchanged s.2.2.2.1 (preserved hs (by simp [ports]))
    have third := unchanged s.2.2.2.2 (preserved hs (by simp [ports]))
    have tied := (Projection.equations_exact s a).mp equalities
    apply (packet_pairs s b).mpr
    refine ⟨(Projection.equations_exact _ _).mpr
      ⟨root.trans (tied.1.trans second.symm),root.trans (tied.2.trans third.symm)⟩,?_⟩
    intro t ht
    have members := triangle_internal ht
    by_contra blocked
    have failure := not_or.mp blocked
    have on1 : b t.2.1 = b (anchor s) := not_not.mp failure.1
    have on2 : b t.2.2 = b (anchor s) := not_not.mp failure.2
    have matchesOwner {x : Nat} (hx : x ∈ h) (insideSite : x ∈ inside s)
        (equal : b x = b (anchor s)) : pick x = paidCode j ∧ ∀ y ∈ inside s,y ∈ h := by
      have equalOwner : hiddenValue ls pick a x = a rep := by
        simpa only [b,hx,ite_true,root,linked] using equal
      exact charge here insideSite (offered x hx) equalOwner
    have contradictionPair {x y : Nat} (hx : x ∈ h) (atX : x ∈ inside s) (atY : y ∈ inside s)
        (sameX : b x = b (anchor s)) (sameY : b y = b (anchor s)) (distinct : x ≠ y) : False := by
      obtain ⟨seat,free⟩ := matchesOwner hx atX sameX
      have hy := free y atY
      have both := (matchesOwner hy atY sameY).1
      exact distinct (injective x hx y hy (seat.trans both.symm))
    by_cases hx : t.2.1 ∈ h
    · exact contradictionPair hx members.1 members.2 on1 on2 (pair_distinct (simple s hs) ht)
    by_cases hy : t.2.2 ∈ h
    · exact contradictionPair hy members.2 members.1 on2 on1 (pair_distinct (simple s hs) ht).symm
    have live : t ∈ Projection.survivors (s,h) := List.mem_filter.mpr ⟨ht,by simp [hx,hy]⟩
    rw [unchanged _ hx,root] at on1
    rw [unchanged _ hy,root] at on2
    exact (pairs t live).elim (fun no => no on1) (fun no => no on2)
  · rintro ⟨b,agree,models⟩ p hp
    have hs := (located_iff.mp hp).1
    have linked := located_sound hp models
    have first := agree p.2 (openPorts _ (located_port hp))
    have second := agree (anchor p.1) (preserved hs (by simp [ports]))
    exact ⟨first.symm.trans (linked.symm.trans second),
      (Projection.boundary_exact _ _ _ (fun _ => preserved hs)).mpr ⟨b,agree,models _ hs⟩⟩

def compile (q : (CNF Nat × List Site) × List Located) : CNF Nat :=
  let exterior := Overlap.exterior q.1
  let ps := q.2.zipIdx
  let h := candidates ((exterior,q.1.2),ps)
  if canHide (ps,h) then exterior ++ fragments (q.2,h) else Components.replaceAll q.1

def prepare (f : CNF Nat) : CNF Nat :=
  let ss := catalog f
  compile ((f,ss),locate ss)

private theorem candidate_private {q : (CNF Nat × List Site) × Roster} {x : Nat}
    (used : x ∈ candidates q) : x ∉ q.1.1.vars ∧ x ∉ portBank q.1.2 := by
  have h := (List.mem_filter.mp (List.mem_filter.mp used).1).2
  have ⟨p,v⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨by simpa using v,by simpa using p⟩

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  let ss := catalog f
  let outer := Overlap.exterior (f,ss)
  let ps := (locate ss).zipIdx
  let h := candidates ((outer,ss),ps)
  have checked : ∀ s ∈ ss,valid (index (GlobalCut.recover f),s) = true := fun _ => catalog_checked
  change (if canHide (ps,h) then outer ++ fragments (locate ss,h) else Components.replaceAll (f,ss)).Satisfiable ↔ _
  by_cases gate : canHide (ps,h) = true
  · rw [ite_eq_left gate]
    have stay (x : Nat) (shown : x ∈ portBank ss) : x ∉ h := fun hidden => (candidate_private hidden).2 shown
    have view (a : Nat → Bool) := matched_fragments_exact ss h a (fun _ => catalog_simple) stay gate
    have outerEq {a b : Nat → Bool} (agree : ∀ x ∉ h,b x = a x) : outer.eval b = outer.eval a :=
      CNF.eval_congr (fun x hx => agree x (fun selected => (candidate_private selected).1 hx))
    constructor
    · rintro ⟨a,source⟩
      obtain ⟨last,pass⟩ := Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using source)
      obtain ⟨b,agree,packets⟩ := (view a).mp pass
      exact ⟨b,(Overlap.split_exact checked _).mpr ⟨(outerEq agree).trans last,packets⟩⟩
    · rintro ⟨a,source⟩
      obtain ⟨tail,packets⟩ := (Overlap.split_exact checked a).mp source
      exact ⟨a,by rw [CNF.eval_append,Bool.and_eq_true]; exact ⟨tail,(view a).mpr ⟨a,fun _ _ => rfl,packets⟩⟩⟩
  · rw [ite_eq_right gate]
    exact Components.prepare_sat f

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Capacity

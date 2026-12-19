import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsTernaryProjection

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Ternary

open SignedSharing (Form Triple)
open Merge (Edges Arc)

def graph (f : Form) (p : Triple) : Edges :=
  Branch.withoutVertex (Ports.interiorGraph f (p.1,p.2.1)) p.2.2

def interior (f : Form) (p : Triple) : Names :=
  ((Pivot.names f).filter fun x => !(ThreePortEdges.names p).contains x).dedup

theorem interior_exact {f : Form} {p : Triple} {x : Nat} :
    x ∈ interior f p ↔ x ∈ Pivot.names f ∧ x ∉ ThreePortEdges.names p := by simp [interior]

def parts (f : Form) (p : Triple) : List Names :=
  let keys := interior f p
  (keys.map (Ports.flood (graph f p) keys)).dedup

theorem parts_exact {f : Form} {p : Triple} {c : Names} :
    c ∈ parts f p ↔ ∃ x ∈ interior f p, Ports.flood (graph f p) (interior f p) x = c := by
  simp [parts]

theorem parts_disjoint {f : Form} {p : Triple} {c d : Names} {x : Nat}
    (hc : c ∈ parts f p) (hd : d ∈ parts f p) (xc : x ∈ c) (xd : x ∈ d) : c = d := by
  obtain ⟨u,_,rfl⟩ := parts_exact.mp hc
  obtain ⟨v,_,rfl⟩ := parts_exact.mp hd
  exact Ports.flood_same ((Ports.flood_exact.mp xc).2.trans (walk_reverse (Ports.flood_exact.mp xd).2))

theorem parts_off {f : Form} {p : Triple} {c : Names} (hc : c ∈ parts f p) :
    ∀ x ∈ ThreePortEdges.names p, x ∉ c := by
  obtain ⟨u,_,rfl⟩ := parts_exact.mp hc
  exact fun _ atPort localName => (interior_exact.mp (Ports.flood_exact.mp localName).1).2 atPort

private theorem cut_arc {f : Form} {p : Triple} {r : Triple} {x y : Nat} (inForm : r ∈ f)
    (xRow : x ∈ Pivot.rowNames r) (yRow : y ∈ Pivot.rowNames r) (different : x ≠ y)
    (xOff : x ∉ ThreePortEdges.names p) (yOff : y ∉ ThreePortEdges.names p) : Arc (graph f p) x y := by
  have off {z : Nat} (outside : z ∉ ThreePortEdges.names p) : z ≠ p.1 ∧ z ≠ p.2.1 ∧ z ≠ p.2.2 := by
    simpa [ThreePortEdges.names,not_or] using outside
  obtain ⟨x1,x2,x3⟩ := off xOff
  obtain ⟨y1,y2,y3⟩ := off yOff
  refine (Ports.primal_link inForm xRow yRow different).imp (fun edge => ?_) (fun edge => ?_)
  · exact Branch.mem_withoutVertex.mpr ⟨Branch.mem_withoutVertex.mpr ⟨Branch.mem_withoutVertex.mpr
      ⟨edge,x1,y1⟩,x2,y2⟩,x3,y3⟩
  · exact Branch.mem_withoutVertex.mpr ⟨Branch.mem_withoutVertex.mpr ⟨Branch.mem_withoutVertex.mpr
      ⟨edge,y1,x1⟩,y2,x2⟩,y3,x3⟩

theorem parts_closed {f : Form} {p : Triple} {c : Names} (hc : c ∈ parts f p) : Closed f p c := by
  intro r hr y hy
  by_cases port : y ∈ ThreePortEdges.names p
  · exact .inr port
  obtain ⟨inForm,mark⟩ := List.mem_filter.mp hr
  obtain ⟨x,hx,inside⟩ := (Ports.touches_exact ..).mp mark
  by_cases same : x = y
  · exact .inl (same ▸ inside)
  have link := cut_arc inForm hx hy same (fun h => parts_off hc _ h inside) port
  obtain ⟨u,_,rfl⟩ := parts_exact.mp hc
  exact .inl (Ports.flood_exact.mpr ⟨interior_exact.mpr ⟨List.mem_flatMap.mpr ⟨r,inForm,hy⟩,port⟩,
    (Ports.flood_exact.mp inside).2.tail link⟩)

def selected (cap : Nat) (q : Query) (p : Triple) : List Names :=
  (parts q.1 p).filter fun c => !(c.contains q.2.1) && !(c.contains q.2.2) && Decidable.decide (c.length ≤ cap)

theorem selected_exact {cap : Nat} {q : Query} {p : Triple} {c : Names} :
    c ∈ selected cap q p ↔ c ∈ parts q.1 p ∧ q.2.1 ∉ c ∧ q.2.2 ∉ c ∧ c.length ≤ cap := by
  simp [selected,and_assoc]

private theorem flatten_off {p : Triple} {regions : List Names}
    (off : ∀ c ∈ regions, ∀ x ∈ ThreePortEdges.names p, x ∉ c) :
    ∀ x ∈ ThreePortEdges.names p, x ∉ regions.flatten := by
  rintro x port used
  obtain ⟨c,known,inside⟩ := List.mem_flatten.mp used
  exact off c known x port inside

theorem flatten_closed {f : Form} {p : Triple} {regions : List Names}
    (closed : ∀ c ∈ regions, Closed f p c) : Closed f p regions.flatten := by
  intro r hr x hx
  obtain ⟨source,touches⟩ := List.mem_filter.mp hr
  obtain ⟨y,hy,here⟩ := (Ports.touches_exact ..).mp touches
  obtain ⟨c,known,mark⟩ := List.mem_flatten.mp here
  have localRow := List.mem_filter.mpr ⟨source,(Ports.touches_exact c r).mpr ⟨y,hy,mark⟩⟩
  exact (closed c known r localRow x hx).imp (fun xIn => List.mem_flatten.mpr ⟨c,known,xIn⟩) id

theorem pooled_fiber {f : Form} {p : Triple} {regions : List Names}
    (different : Distinct p) (part : ∀ c ∈ regions,c ∈ parts f p) (v : Phase) :
    Fiber (Ports.body f regions.flatten) p v ↔ ∀ c ∈ regions, Fiber (Ports.body f c) p v := by
  classical
  constructor
  · rintro ⟨a,model,phase⟩ c known
    have sub : c ⊆ regions.flatten := fun _ hx => List.mem_flatten.mpr ⟨c,known,hx⟩
    exact ⟨a,fun r hr => model r (Ports.Bundle.body_mono sub hr),phase⟩
  · intro models
    choose color works phase using models
    let default := assignment p v [] []
    let owner (x : Nat) := ∃ c ∈ regions, x ∈ c
    let a (x : Nat) := if h : owner x then color h.choose h.choose_spec.1 x else default x
    have agrees (c : Names) (hc : c ∈ regions) (x : Nat) (hx : x ∈ c) : a x = color c hc x := by
      have seen : owner x := ⟨c,hc,hx⟩
      have same := parts_disjoint (part _ seen.choose_spec.1) (part _ hc) seen.choose_spec.2 hx
      simp only [a,dite_eq_left seen]
      congr 1
    have atPort (x : Nat) (port : x ∈ ThreePortEdges.names p) : a x = default x := by
      have outside : ¬ owner x := by
        rintro ⟨c,hc,mark⟩
        exact parts_off (part _ hc) x port mark
      simp [a,outside]
    have aPhase : ThreePortEdges.view p a = v := by
      have eq : ThreePortEdges.view p a = ThreePortEdges.view p default := by
        unfold ThreePortEdges.view
        rw [atPort p.1 (by simp [ThreePortEdges.names]),atPort p.2.1 (by simp [ThreePortEdges.names]),
          atPort p.2.2 (by simp [ThreePortEdges.names])]
      exact eq.trans (assigned_phase different v [] [])
    refine ⟨a,fun r hr => ?_,aPhase⟩
    obtain ⟨source,touches⟩ := List.mem_filter.mp hr
    obtain ⟨x,hx,here⟩ := (Ports.touches_exact ..).mp touches
    obtain ⟨c,hc,mark⟩ := List.mem_flatten.mp here
    have row : r ∈ Ports.body f c := List.mem_filter.mpr ⟨source,(Ports.touches_exact ..).mpr ⟨x,hx,mark⟩⟩
    apply (Ports.row_congr (a := a) (b := color c hc) ?_).mpr (works c hc r row)
    intro y hy
    rcases parts_closed (part c hc) r row y hy with localName | port
    · exact agrees c hc y localName
    · have same := aPhase.trans (phase c hc).symm
      simp only [ThreePortEdges.names,List.mem_cons,List.not_mem_nil,or_false] at port
      rcases port with rfl | rfl | rfl
      · exact congrArg Prod.fst same
      · exact congrArg (fun t => t.2.1) same
      · exact congrArg (fun t => t.2.2) same

def combine (tables : List Phase) : Phase :=
  (tables.all Prod.fst,tables.all (fun t => t.2.1),tables.all (fun t => t.2.2))

def pooled (cap : Nat) (f : Form) (p : Triple) (regions : List Names) : Phase :=
  combine (regions.map fun c => profile cap (Ports.body f c,p,c))

theorem pooled_exact {cap : Nat} {f : Form} {p : Triple} {regions : List Names}
    (different : Distinct p) (partsKnown : ∀ c ∈ regions,c ∈ parts f p) (small : ∀ c ∈ regions,c.length ≤ cap) :
    Exact (Ports.body f regions.flatten) p (pooled cap f p regions) := by
  have profiles (c : Names) (known : c ∈ regions) : Exact (Ports.body f c) p (profile cap (Ports.body f c,p,c)) :=
    profile_exact different (small _ known) (parts_closed (partsKnown _ known))
  have cell (read : Phase → Bool) (v : Phase)
      (valid : ∀ c ∈ regions, read (profile cap (Ports.body f c,p,c)) = true ↔ Fiber (Ports.body f c) p v) :
      ((regions.map fun c => profile cap (Ports.body f c,p,c)).all read = true) ↔ Fiber (Ports.body f regions.flatten) p v := by
    rw [pooled_fiber different partsKnown,List.all_eq_true]
    constructor
    · exact fun truth c hc => (valid c hc).mp (truth _ (List.mem_map_of_mem hc))
    · intro truth value given
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp given
      exact (valid c hc).mpr (truth c hc)
  exact ⟨cell _ _ (fun c hc => (profiles c hc).1),cell _ _ (fun c hc => (profiles c hc).2.1),
    cell _ _ (fun c hc => (profiles c hc).2.2)⟩

def offer (cap : Nat) (q : Query) (p : Triple) : Option Query :=
  let scopes := selected cap q p
  let bits := pooled cap q.1 p scopes
  let kept := replace q p scopes.flatten bits
  if (summary p bits).length < (Ports.body q.1 scopes.flatten).length then some kept else none

theorem offer_pinned {cap : Nat} {q out : Query} {p : Triple}
    (apart : Distinct p) (hit : offer cap q p = some out) : Pinned out ↔ Pinned q := by
  let scopes := selected cap q p
  have region (c : Names) (hc : c ∈ scopes) := selected_exact.mp hc
  have pins (x : Nat) (off : ∀ c ∈ scopes, x ∉ c) : x ∉ scopes.flatten := by
    rintro used
    obtain ⟨c,hc,inside⟩ := List.mem_flatten.mp used
    exact off c hc inside
  have eq : replace q p scopes.flatten (pooled cap q.1 p scopes) = out := by
    unfold offer at hit
    dsimp only at hit
    split at hit
    · exact Option.some.inj hit
    · cases hit
  rw [← eq]
  exact replace_pinned (flatten_closed (fun c hc => parts_closed (region c hc).1))
    (flatten_off (fun c hc => parts_off (region c hc).1))
    (pins _ (fun c hc => (region c hc).2.1)) (pins _ (fun c hc => (region c hc).2.2.1))
    (pooled_exact apart (fun c hc => (region c hc).1) (fun c hc => (region c hc).2.2.2))

private theorem partition_count (f : Form) (c : Names) :
    (Ports.exterior f c).length+(Ports.body f c).length = f.length := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    cases h : Ports.touches c r <;>
      simp [Ports.exterior,Ports.body,h] at ih ⊢ <;> omega

theorem offer_shrinks {cap : Nat} {q out : Query} {p : Triple} (hit : offer cap q p = some out) :
    out.1.length < q.1.length := by
  unfold offer at hit
  dsimp only at hit
  split at hit
  · rename_i fewer
    rw [← Option.some.inj hit]
    rw [show (replace q p (selected cap q p).flatten (pooled cap q.1 p (selected cap q p))).1.length =
      (Ports.exterior q.1 (selected cap q p).flatten).length +
      (summary p (pooled cap q.1 p (selected cap q p))).length by simp [replace]]
    have exactCount := partition_count q.1 (selected cap q p).flatten
    omega
  · cases hit

def triples (q : Query) : List Triple :=
  let keys := Ports.Closure.keys q
  (Ports.Closure.pairs keys).flatMap fun p => (keys.filter fun z => p.2 < z).map fun z => (p.1,p.2,z)

theorem triples_exact {q : Query} {p : Triple} :
    p ∈ triples q ↔ p.1 ∈ Ports.Closure.keys q ∧ p.2.1 ∈ Ports.Closure.keys q ∧
      p.2.2 ∈ Ports.Closure.keys q ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 := by
  obtain ⟨x,y,z⟩ := p
  constructor
  · intro used
    obtain ⟨⟨a,b⟩,pair,rest⟩ := List.mem_flatMap.mp used
    obtain ⟨c,hc,equal⟩ := List.mem_map.mp rest
    cases equal
    obtain ⟨ha,hb,order⟩ := Ports.Closure.pairs_exact.mp pair
    exact ⟨ha,hb,(List.mem_filter.mp hc).1,order,of_decide_eq_true (List.mem_filter.mp hc).2⟩
  · rintro ⟨hx,hy,hz,xy,yz⟩
    exact List.mem_flatMap.mpr ⟨(x,y),Ports.Closure.pairs_exact.mpr ⟨hx,hy,xy⟩,
      List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,decide_eq_true yz⟩,rfl⟩⟩

def select (cap : Nat) (q : Query) : Option Query :=
  Ports.Closure.firstAvailable ((triples q).map (offer cap q))

theorem select_pinned {cap : Nat} {q out : Query} (hit : select cap q = some out) : Pinned out ↔ Pinned q := by
  obtain ⟨p,listed,ok⟩ := List.mem_map.mp (Ports.Closure.firstAvailable_some hit)
  have order := (triples_exact.mp listed).2.2.2
  exact offer_pinned ⟨ne_of_lt order.1,ne_of_lt (order.1.trans order.2),ne_of_lt order.2⟩ ok

def reduce (cap : Nat) (q : Query) : Query := (select cap q).getD q

theorem reduce_pinned (cap : Nat) (q : Query) : Pinned (reduce cap q) ↔ Pinned q := by
  unfold reduce
  cases h : select cap q
  · rfl
  · exact select_pinned h

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Ternary

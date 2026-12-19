import ResidualHornSharedProductFactoredTransversalTriangleForestDecision

/-! Recover a validated forest order by peeling a vertex that has at most
    one still pending neighbour. The state contains only the recovered rows. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule

open Cslib.Logic.PL Cslib.Complexity
open Fans (Adj)

set_option maxRecDepth 19500
set_option maxHeartbeats 5000000

abbrev Scope := List Nat
abbrev Input := Fans.Graph × Scope

def groupEdges (g : Fans.Graph) : Fans.Graph :=
  g.map fun p => (p.1/3,p.2/3)

def remaining (ns : Scope) (done : Plan) : Scope :=
  ns.filter (fun v => !(groups done).contains v)

def without (ns : Scope) (v : Nat) : Scope := ns.filter (· != v)

def nearby (g : Fans.Graph) (ns : Scope) (v : Nat) : Scope :=
  ns.filter (fun u => (u != v) && Fans.adjacent g v u)

def offer (g : Fans.Graph) (ns : Scope) (v : Nat) : Option PlanRow :=
  match nearby g ns v with
  | [] => some (v,none)
  | [u] => some (v,some u)
  | _ => none

def firstLeaf (g : Fans.Graph) (ns : Scope) : Option PlanRow := ns.findSome? (offer g ns)

def step (p : Input) (done : Plan) : Plan :=
  (firstLeaf p.1 (remaining p.2 done)).elim done (fun e => e::done)

def propose (p : Input) : Plan :=
  p.2.foldl (fun old _ => step p old) []

def schedule (p : Input) : Option Plan :=
  let done := propose p
  if (remaining p.2 done).isEmpty then some done.reverse else none

def Cover (g : Fans.Graph) (ns : Scope) (s : Plan) : Prop :=
  ∀ e ∈ g,e.1 ∈ ns → e.2 ∈ ns → e.1 ≠ e.2 →
    (e.1,some e.2) ∈ s ∨ (e.2,some e.1) ∈ s

def Certifies (g : Fans.Graph) (ns : Scope) (s : Plan) : Prop :=
  Ordered s ∧ (∀ v,v ∈ groups s ↔ v ∈ ns) ∧ Cover g ns s

theorem mem_without {ns : Scope} {x v : Nat} :
    x ∈ without ns v ↔ x ∈ ns ∧ x ≠ v := by simp [without]

theorem remaining_cons (ns : Scope) (e : PlanRow) (s : Plan) :
    remaining ns (e::s) = without (remaining ns s) e.1 := by
  simp only [remaining,without,groups,List.map_cons,List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  have miss (ys : List Nat) : (!ys.contains x) = true ↔ x ∉ ys := by simp
  simp only [Bool.and_eq_true,miss,bne_iff_ne,List.mem_cons,not_or]

theorem mem_nearby {g : Fans.Graph} {ns : Scope} {u v : Nat} :
    u ∈ nearby g ns v ↔ u ∈ ns ∧ u ≠ v ∧ Adj g v u := by
  simp [nearby,Fans.adjacent,Adj]

theorem leaf_specs {g : Fans.Graph} {ns : Scope} {e : PlanRow} (hit : firstLeaf g ns = some e) :
    e.1 ∈ ns ∧ (∀ u,e.2 = some u → u ∈ without ns e.1) ∧
    ∀ u ∈ nearby g ns e.1,e.2 = some u := by
  obtain ⟨v,hv,offered⟩ := List.exists_of_findSome?_eq_some hit
  cases h : nearby g ns v with
  | nil =>
    have eq : e = (v,none) := (Option.some.inj (by simpa [offer,h] using offered)).symm
    subst e
    exact ⟨hv,by simp,by simp [h]⟩
  | cons u rest =>
    cases rest with
    | nil =>
      have eq : e = (v,some u) := (Option.some.inj (by simpa [offer,h] using offered)).symm
      subst e
      have used : u ∈ nearby g ns v := by simp [h]
      have ext := mem_nearby.mp used
      exact ⟨hv,fun w eq => Option.some.inj eq ▸ mem_without.mpr ⟨ext.1,ext.2.1⟩,
        fun w hw => congrArg some ((List.mem_singleton.mp (h ▸ hw)).symm)⟩
    | cons w rest => simp [offer,h] at offered

private def compute (g : Fans.Graph) : Nat → Scope → Option Plan
  | 0,ns => if ns.isEmpty then some [] else none
  | n+1,ns =>
    (firstLeaf g ns).elim (if ns.isEmpty then some [] else none)
      fun e => (compute g n (without ns e.1)).map (e::·)

private theorem make_plan {g : Fans.Graph} {n : Nat} {ns : Scope} {s : Plan}
    (hit : compute g n ns = some s) : Certifies g ns s := by
  have empty (ns : Scope) {s : Plan} (hit : (if ns.isEmpty then some [] else none) = some s) :
      Certifies g ns s := by
    by_cases nil_ : ns.isEmpty = true
    · have out : [] = s := by simpa only [nil_,ite_true,Option.some.injEq] using hit
      have nodes := List.isEmpty_iff.mp nil_
      subst ns
      subst s
      exact ⟨trivial,fun _ => Iff.rfl,by simp [Cover]⟩
    · simp [nil_] at hit
  induction n generalizing ns s with
  | zero => exact empty ns hit
  | succ n ih =>
    cases get : firstLeaf g ns with
    | none => exact empty ns (by simpa only [compute,get,Option.elim_none] using hit)
    | some e =>
      cases next : compute g n (without ns e.1) with
      | none => simp [compute,get,next] at hit
      | some more =>
        have eq : e::more = s := by simpa only [compute,get,Option.elim_some,next,Option.map_some,Option.some.injEq] using hit
        subst s
        have rest := ih next
        obtain ⟨inNS,parent,leaf⟩ := leaf_specs get
        have order : Ordered (e::more) :=
          ⟨fun h => (mem_without.mp ((rest.2.1 e.1).mp h)).2 rfl,
            fun _ eq => (rest.2.1 _).mpr (parent _ eq),rest.1⟩
        have scope (v : Nat) : v ∈ groups (e::more) ↔ v ∈ ns := by
          simp only [groups,List.map_cons,List.mem_cons]
          change v = e.1 ∨ v ∈ groups more ↔ v ∈ ns
          rw [rest.2.1,mem_without]
          exact ⟨fun h => h.elim (fun eq => eq.symm ▸ inNS) And.left,
            fun h => or_iff_not_imp_left.mpr (fun eq => ⟨h,eq⟩)⟩
        refine ⟨order,scope,?_⟩
        rintro ⟨u,v⟩ linked hu hv different
        by_cases uHere : u = e.1
        · have used := mem_nearby.mpr ⟨hv,fun eq => different (uHere.trans eq.symm),.inl (uHere ▸ linked)⟩
          have p := leaf _ used
          exact .inl (List.mem_cons.mpr (.inl (Prod.ext uHere p.symm)))
        · by_cases vHere : v = e.1
          · have used := mem_nearby.mpr ⟨hu,fun eq => different (eq.trans vHere.symm),.inr (vHere ▸ linked)⟩
            have p := leaf _ used
            exact .inr (List.mem_cons.mpr (.inl (Prod.ext vHere p.symm)))
          · exact (rest.2.2 (u,v) linked (mem_without.mpr ⟨hu,uHere⟩) (mem_without.mpr ⟨hv,vHere⟩) different).elim
              (fun a => .inl (List.mem_cons_of_mem _ a)) (fun b => .inr (List.mem_cons_of_mem _ b))

private theorem end_result (p : Input) (n : Nat) (done : Plan) :
    let new := (step p)^[n] done
    (if (remaining p.2 new).isEmpty then some new.reverse else none) =
      (compute p.1 n (remaining p.2 done)).map (fun rest => done.reverse ++ rest) := by
  induction n generalizing done with
  | zero =>
    by_cases dry : (remaining p.2 done).isEmpty = true <;> simp [compute,dry]
  | succ n ih =>
    cases h : firstLeaf p.1 (remaining p.2 done) with
    | none =>
      have stuck : step p done = done := by simp [step,h]
      rw [Function.iterate_fixed stuck]
      by_cases empty : (remaining p.2 done).isEmpty = true <;> simp [compute,h,empty]
    | some e =>
      have next : step p done = e::done := by simp [step,h]
      rw [Function.iterate_succ_apply,next]
      dsimp only
      rw [ih (e::done)]
      cases res : compute p.1 n (without (remaining p.2 done) e.1) <;>
        simp [compute,h,remaining_cons,res,List.append_assoc]

theorem schedule_spec (p : Input) : schedule p = compute p.1 p.2.length p.2 := by
  have fold (ns : Scope) (acc : Plan) :
      ns.foldl (fun old _ => step p old) acc = (step p)^[ns.length] acc := by
    induction ns generalizing acc with
    | nil => rfl
    | cons v ns ih => rw [List.foldl_cons,ih,List.length_cons,Function.iterate_succ_apply]
  unfold schedule propose
  rw [fold,end_result]
  have same : remaining p.2 [] = p.2 := by simp [remaining,groups]
  cases h : compute p.1 p.2.length p.2 <;> simp [same,h]

theorem schedule_sound {p : Input} {s : Plan} (hit : schedule p = some s) :
    Certifies p.1 p.2 s := make_plan ((schedule_spec p).symm ▸ hit)

private def keepParent (v : Nat) (e : PlanRow) : PlanRow :=
  (e.1, if e.2 = some v then none else e.2)

private def eraseNode (v : Nat) (s : Plan) : Plan :=
  (s.filter fun e => e.1 != v).map (keepParent v)

private theorem node_erased {s : Plan} {u v : Nat} :
    u ∈ groups (eraseNode v s) ↔ u ∈ groups s ∧ u ≠ v := by
  simp only [groups,eraseNode,List.map_map,Function.comp_def,keepParent,List.mem_map,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨e,⟨used,different⟩,rfl⟩
    exact ⟨⟨e,used,rfl⟩,different⟩
  · rintro ⟨⟨e,used,rfl⟩,different⟩
    exact ⟨e,⟨used,different⟩,rfl⟩

private theorem erase_ordered {s : Plan} (order : Ordered s) (v : Nat) :
    Ordered (eraseNode v s) := by
  induction s with
  | nil => trivial
  | cons e s ih =>
    by_cases eq : e.1 = v
    · simpa [eraseNode,eq,beq_iff_eq] using ih order.2.2
    · have plan : eraseNode v (e::s) = keepParent v e :: eraseNode v s := by
        simp [eraseNode,eq]
      rw [plan]
      refine ⟨fun got => order.1 (node_erased.mp got).1,?_,ih order.2.2⟩
      intro u hu
      by_cases h : e.2 = some v
      · simp [keepParent,h] at hu
      · have orig : e.2 = some u := by simpa [keepParent,h] using hu
        exact node_erased.mpr ⟨order.2.1 u orig,fun eq => h (eq ▸ orig)⟩

theorem restrict_certifies {g : Fans.Graph} {ns : Scope} {s : Plan}
    (cert : Certifies g ns s) (v : Nat) :
    ∃ more,Certifies g (without ns v) more := by
  refine ⟨eraseNode v s,erase_ordered cert.1 v,?_,?_⟩
  · intro u
    rw [node_erased,mem_without,cert.2.1]
  · rintro ⟨u,w⟩ edgeUsed hu hw apart
    obtain ⟨uIn,uOff⟩ := mem_without.mp hu
    obtain ⟨wIn,wOff⟩ := mem_without.mp hw
    have copied {x y : Nat} (used : (x,some y) ∈ s) (xOff : x ≠ v) (yOff : y ≠ v) :
        (x,some y) ∈ eraseNode v s := by
      apply List.mem_map.mpr
      exact ⟨(x,some y),List.mem_filter.mpr ⟨used,bne_iff_ne.mpr xOff⟩,by simp [keepParent,yOff]⟩
    rcases cert.2.2 (u,w) edgeUsed uIn wIn apart with h | h
    · exact .inl (copied h uOff wOff)
    · exact .inr (copied h wOff uOff)

private theorem head_neighbour {g : Fans.Graph} {ns : Scope} {e : PlanRow} {s : Plan}
    (cert : Certifies g ns (e::s)) {u : Nat} (used : u ∈ nearby g ns e.1) :
    e.2 = some u := by
  obtain ⟨uScope,distinct,linked⟩ := mem_nearby.mp used
  have headScope : e.1 ∈ ns := (cert.2.1 _).mp (List.mem_map_of_mem List.mem_cons_self)
  have impossible (back : (u,some e.1) ∈ e::s) : False := by
    rcases List.mem_cons.mp back with on | tail
    · exact distinct (congrArg Prod.fst on)
    · exact cert.1.1 (parent_in_groups cert.1.2.2 tail rfl)
  have atHead (on : (e.1,some u) ∈ e::s) : e.2 = some u := by
    rcases List.mem_cons.mp on with h | tail
    · exact (congrArg Prod.snd h).symm
    · have used : e.1 ∈ groups s := List.mem_map.mpr ⟨(e.1,some u),tail,rfl⟩
      exact (cert.1.1 used).elim
  rcases linked with h | h
  · exact atHead ((cert.2.2 (e.1,u) h headScope uScope distinct.symm).resolve_right impossible)
  · exact atHead ((cert.2.2 (u,e.1) h uScope headScope distinct).resolve_left impossible)

private theorem leaf_exists {g : Fans.Graph} {ns : Scope} (unique : ns.Nodup)
    {e : PlanRow} {s : Plan} (cert : Certifies g ns (e::s)) :
    ∃ row,firstLeaf g ns = some row := by
  have headScope : e.1 ∈ ns := (cert.2.1 _).mp (List.mem_map_of_mem List.mem_cons_self)
  have checkHead : ∃ row,offer g ns e.1 = some row := by
    cases h : nearby g ns e.1 with
    | nil => exact ⟨(e.1,none),by simp [offer,h]⟩
    | cons u rest =>
      cases rest with
      | nil => exact ⟨(e.1,some u),by simp [offer,h]⟩
      | cons v more =>
        have left : u ∈ nearby g ns e.1 := h.symm ▸ List.mem_cons_self
        have right : v ∈ nearby g ns e.1 := h.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
        have same := Option.some.inj ((head_neighbour cert left).symm.trans (head_neighbour cert right))
        subst v
        have noDup : (u::u::more).Nodup := h ▸ unique.filter _
        exact ((List.nodup_cons.mp noDup).1 List.mem_cons_self).elim
  obtain ⟨r,h⟩ := checkHead
  cases first : firstLeaf g ns with
  | none =>
    have absent : offer g ns e.1 = none := List.findSome?_eq_none_iff.mp first e.1 headScope
    rw [h] at absent
    contradiction
  | some p => exact ⟨p,rfl⟩

private theorem complete_compute {g : Fans.Graph} {ns : Scope} {k : Nat} (room : ns.length ≤ k)
    (unique : ns.Nodup) {s : Plan} (cert : Certifies g ns s) : ∃ more,compute g k ns = some more := by
  induction k generalizing ns s with
  | zero =>
    have nil_ : ns = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[],by simp [nil_,compute]⟩
  | succ k ih =>
    cases s with
    | nil =>
      have nil_ : ns = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro v hv
        exact List.not_mem_nil ((cert.2.1 v).mpr hv)
      exact ⟨[],by simp [nil_,compute,firstLeaf]⟩
    | cons row s =>
      obtain ⟨picked,offer_⟩ := leaf_exists unique cert
      have hit := (leaf_specs offer_).1
      have short : (without ns picked.1).length < ns.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨_,hit,by simp⟩
      obtain ⟨rest,good⟩ := restrict_certifies cert picked.1
      obtain ⟨out,found⟩ := ih (ns := without ns picked.1) (by omega) (unique.filter _) good
      exact ⟨picked::out,by simp [compute,offer_,found]⟩

theorem schedule_complete {g : Fans.Graph} {ns : Scope} (unique : ns.Nodup)
    (ready : ∃ s,Certifies g ns s) : ∃ s,schedule (g,ns) = some s := by
  obtain ⟨s,cert⟩ := ready
  rw [schedule_spec]
  exact complete_compute le_rfl unique cert

theorem schedule_valid {f : CNF Nat} {g : Fans.Graph} {ns : Scope} {s : Plan}
    (live : ∀ v ∈ ns,v < f.length+1) (hit : schedule (groupEdges g,ns) = some s) :
    Valid ((f,g),s) ∧ ∀ v,v ∈ groups s ↔ v ∈ ns := by
  have ready := schedule_sound hit
  refine ⟨⟨ready.1,fun v used => live v ((ready.2.1 v).mp used),?_⟩,ready.2.1⟩
  intro e used left right different
  exact ready.2.2 (e.1/3,e.2/3) (List.mem_map_of_mem used)
    ((ready.2.1 _).mp left) ((ready.2.1 _).mp right) different

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule

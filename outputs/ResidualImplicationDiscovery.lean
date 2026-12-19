import ResidualSharedImplicationNative

/-! Discover complete implication blocks by equal outgoing neighborhoods. -/
namespace CanonicalResidual.ImplicationDiscovery

open Cslib.Logic.PL SharedImplication

abbrev Query := CNF Nat × Nat

def orient (p : Literal Nat × Literal Nat) : Option Edge :=
  if p.1.2 == p.2.2 then none
  else if p.1.2 then some (p.2.1,p.1.1) else some (p.1.1,p.2.1)

def identify : Clause Nat → Option Edge
  | [l,r] => orient (l,r)
  | _ => none

def read (f : CNF Nat) : Edges := f.flatMap fun r => (identify r).toList

def successors (p : Edges × Nat) : List Nat :=
  targets (p.1.filter fun e => e.1 == p.2)

def sameSet (p : List Nat × List Nat) : Bool :=
  p.1.all p.2.contains && p.2.all p.1.contains

def grouped (es : Edges) (u : Nat) (e : Edge) : Bool :=
  sameSet (successors (es,e.1),successors (es,u))

def marked (test : Edge → Bool) (r : Clause Nat) : Bool :=
  (identify r).elim false test

def splitPlan (f : CNF Nat) (test : Edge → Bool) (z : Nat) : SharedImplication.Input :=
  (f.filter (fun r => !(marked test r)),(read (f.filter (marked test)),z))

def selected (p : Query) (r : Clause Nat) : Bool :=
  marked (grouped (read p.1) p.2) r

def frame (p : Query) : CNF Nat := p.1.filter fun r => !(selected p r)

def block (p : Query) : Edges := read (p.1.filter (selected p))

def good (p : Query) : Bool := saves (block p)

def pick (f : CNF Nat) : Option Nat := (sources (read f)).find? fun u => good (f,u)

def plan (p : Query) (z : Nat) : SharedImplication.Input := (frame p,(block p,z))

theorem identify_perm {r : Clause Nat} {e : Edge} (seen : identify r = some e) : (row e).Perm r := by
  rcases r with _ | ⟨⟨u,b⟩,_ | ⟨⟨v,c⟩,_ | ⟨q,tail⟩⟩⟩
  · simp [identify] at seen
  · simp [identify] at seen
  · cases b <;> cases c <;> simp [identify,orient] at seen
    · subst e
      exact List.Perm.refl _
    · subst e
      exact List.Perm.swap _ _ []
  · simp [identify] at seen

private theorem marked_decodes {test : Edge → Bool} {r : Clause Nat} (seen : marked test r = true) :
    ∃ e, identify r = some e := by
  cases h : identify r with
  | none => simp [marked,h] at seen
  | some e => exact ⟨e,rfl⟩

private theorem decoded_align (xs : CNF Nat) (hasCode : ∀ r ∈ xs, ∃ e, identify r = some e) :
    List.Forall₂ List.Perm (rows (read xs)) xs := by
  induction xs with
  | nil => exact .nil
  | cons r rest ih =>
    obtain ⟨e,code⟩ := hasCode r (by simp)
    simp only [read,List.flatMap_cons,code,Option.toList_some,List.singleton_append,rows,List.map_cons]
    exact .cons (identify_perm code) (ih fun q hq => hasCode q (by simp [hq]))

private theorem align_refl (f : CNF Nat) : List.Forall₂ List.Perm f f := by
  induction f with
  | nil => exact .nil
  | cons r rest ih => exact .cons (List.Perm.refl _) ih

private theorem aligned_matches {f g : CNF Nat} (h : List.Forall₂ List.Perm f g) :
    (∀ r ∈ f, ∃ q ∈ g, r.Perm q) ∧ (∀ q ∈ g, ∃ r ∈ f, r.Perm q) := by
  induction h with
  | nil => simp
  | @cons r q left right h₀ h₁ ih =>
    constructor
    · intro x member
      rcases List.mem_cons.mp member with rfl | inside
      · exact ⟨q,by simp,h₀⟩
      · obtain ⟨y,hy,perm⟩ := ih.1 x inside
        exact ⟨y,by simp [hy],perm⟩
    · intro y member
      rcases List.mem_cons.mp member with rfl | inside
      · exact ⟨r,by simp,h₀⟩
      · obtain ⟨x,hx,perm⟩ := ih.2 y inside
        exact ⟨x,by simp [hx],perm⟩

private theorem split_align (f : CNF Nat) (test : Edge → Bool) (z : Nat) :
    ∃ reordered : CNF Nat, reordered.Perm f ∧
      List.Forall₂ List.Perm (original (splitPlan f test z)) reordered := by
  let frame := f.filter fun r => !(marked test r)
  refine ⟨frame ++ f.filter (marked test),?_,?_⟩
  · exact List.perm_append_comm.trans (List.filter_append_perm (marked test) f)
  · have second := decoded_align (f.filter (marked test)) (fun _ hr =>
      marked_decodes (List.mem_filter.mp hr).2)
    exact List.rel_append (align_refl frame) second

theorem split_length (f : CNF Nat) (test : Edge → Bool) (z : Nat) :
    (original (splitPlan f test z)).length = f.length := by
  obtain ⟨_,order,align⟩ := split_align f test z
  exact align.length_eq.trans order.length_eq

theorem split_matches (f : CNF Nat) (test : Edge → Bool) (z : Nat) :
    (∀ r ∈ original (splitPlan f test z), ∃ q ∈ f, r.Perm q) ∧
    (∀ q ∈ f, ∃ r ∈ original (splitPlan f test z), r.Perm q) := by
  obtain ⟨_,order,align⟩ := split_align f test z
  obtain ⟨forward,back⟩ := aligned_matches align
  exact ⟨fun r hr => let ⟨q,hq,same⟩ := forward r hr; ⟨q,order.mem_iff.mp hq,same⟩,
    fun q hq => back q (order.mem_iff.mpr hq)⟩

theorem split_eval (f : CNF Nat) (test : Edge → Bool) (z : Nat) (a : Nat → Bool) :
    (original (splitPlan f test z)).eval a = f.eval a := by
  obtain ⟨fwd,rev⟩ := split_matches f test z
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · intro yes q hq
    obtain ⟨r,hr,perm⟩ := rev q hq
    obtain ⟨l,hl,on⟩ := yes r hr
    exact ⟨l,perm.mem_iff.mp hl,on⟩
  · intro yes r hr
    obtain ⟨q,hq,perm⟩ := fwd r hr
    obtain ⟨l,hl,on⟩ := yes q hq
    exact ⟨l,perm.mem_iff.mpr hl,on⟩

theorem split_vars (f : CNF Nat) (test : Edge → Bool) (z : Nat) :
    (original (splitPlan f test z)).vars.toFinset = f.vars.toFinset := by
  obtain ⟨fwd,rev⟩ := split_matches f test z
  ext v
  simp only [List.mem_toFinset,CNF.mem_vars]
  constructor
  · rintro ⟨r,hr,b,on⟩
    obtain ⟨q,hq,perm⟩ := fwd r hr
    exact ⟨q,hq,b,perm.mem_iff.mp on⟩
  · rintro ⟨q,hq,b,on⟩
    obtain ⟨r,hr,perm⟩ := rev q hq
    exact ⟨r,hr,b,perm.mem_iff.mpr on⟩

theorem split_potential (f : CNF Nat) (test : Edge → Bool) (z : Nat) :
    potential (original (splitPlan f test z)) = potential f := by
  simp only [potential,split_vars,split_length]

theorem split_ancestry (f : CNF Nat) (test : Edge → Bool) (z : Nat) {seed : CNF Nat}
    (old : ∀ q ∈ f, q.Subperm seed.flatten) :
    ∀ r ∈ original (splitPlan f test z), r.Subperm seed.flatten := by
  intro r hr
  obtain ⟨q,hq,perm⟩ := (split_matches f test z).1 r hr
  exact perm.subperm.trans (old q hq)

theorem original_length (p : Query) (z : Nat) : (original (plan p z)).length = p.1.length :=
  split_length p.1 (grouped (read p.1) p.2) z

theorem original_matches (p : Query) (z : Nat) :
    (∀ r ∈ original (plan p z), ∃ q ∈ p.1, r.Perm q) ∧
    (∀ q ∈ p.1, ∃ r ∈ original (plan p z), r.Perm q) :=
  split_matches p.1 (grouped (read p.1) p.2) z

theorem original_eval (p : Query) (z : Nat) (a : Nat → Bool) :
    (original (plan p z)).eval a = p.1.eval a :=
  split_eval p.1 (grouped (read p.1) p.2) z a

theorem original_vars (p : Query) (z : Nat) :
    (original (plan p z)).vars.toFinset = p.1.vars.toFinset :=
  split_vars p.1 (grouped (read p.1) p.2) z

theorem original_potential (p : Query) (z : Nat) : potential (original (plan p z)) = potential p.1 :=
  split_potential p.1 (grouped (read p.1) p.2) z

theorem original_ancestry (p : Query) (z : Nat) {seed : CNF Nat}
    (old : ∀ q ∈ p.1, q.Subperm seed.flatten) : ∀ r ∈ original (plan p z), r.Subperm seed.flatten :=
  split_ancestry p.1 (grouped (read p.1) p.2) z old

theorem mem_read {f : CNF Nat} {e : Edge} : e ∈ read f ↔ ∃ r ∈ f, identify r = some e := by
  simp only [read,List.mem_flatMap,Option.mem_toList]

theorem mem_split_block (f : CNF Nat) (test : Edge → Bool) (z : Nat) (e : Edge) :
    e ∈ (splitPlan f test z).2.1 ↔ e ∈ read f ∧ test e = true := by
  constructor
  · intro h
    obtain ⟨r,hr,code⟩ := mem_read.mp h
    obtain ⟨seen,chosen⟩ := List.mem_filter.mp hr
    exact ⟨mem_read.mpr ⟨r,seen,code⟩,by simpa [marked,code] using chosen⟩
  · rintro ⟨h,chosen⟩
    obtain ⟨r,hr,code⟩ := mem_read.mp h
    exact mem_read.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simpa [marked,code] using chosen⟩,code⟩

theorem mem_block {p : Query} {e : Edge} :
    e ∈ block p ↔ e ∈ read p.1 ∧ grouped (read p.1) p.2 e = true :=
  mem_split_block p.1 (grouped (read p.1) p.2) 0 e

theorem mem_successors {es : Edges} {u v : Nat} : v ∈ successors (es,u) ↔ (u,v) ∈ es := by
  simp only [successors,targets,List.mem_dedup,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨e,⟨he,l⟩,r⟩
    exact (Prod.ext l r : e = (u,v)) ▸ he
  · intro h
    exact ⟨(u,v),⟨h,rfl⟩,rfl⟩

theorem sameSet_spec (xs ys : List Nat) :
    sameSet (xs,ys) = true ↔ ∀ v, v ∈ xs ↔ v ∈ ys := by
  simp only [sameSet,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun h v => ⟨h.1 v,h.2 v⟩,fun h => ⟨fun v => (h v).mp,fun v => (h v).mpr⟩⟩

theorem block_complete (p : Query) : complete (block p) = true := by
  let es := block p
  have allEdges (x y : Nat) (hx : x ∈ sources es) (hy : y ∈ targets es) : (x,y) ∈ es := by
    obtain ⟨l,hl,hx⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
    obtain ⟨r,hr,hy⟩ := List.mem_map.mp (List.mem_dedup.mp hy)
    have left := mem_block.mp hl
    have right := mem_block.mp hr
    have fitsL := (sameSet_spec _ _).mp left.2 y
    have fitsR := (sameSet_spec _ _).mp right.2 y
    have atRight : y ∈ successors (read p.1,r.1) := by
      apply mem_successors.mpr
      rw [← hy]
      exact right.1
    have atLeft := fitsL.mpr (fitsR.mp atRight)
    have edge := mem_successors.mp atLeft
    apply mem_block.mpr
    rw [hx] at edge
    exact ⟨edge,by simpa [grouped,← hx] using left.2⟩
  have set_eq : es.toFinset = (sources es).toFinset ×ˢ (targets es).toFinset := by
    ext e
    simp only [Finset.mem_product,List.mem_toFinset]
    refine ⟨fun h => ⟨List.mem_dedup.mpr (List.mem_map_of_mem h),
      List.mem_dedup.mpr (List.mem_map_of_mem h)⟩,?_⟩
    rintro ⟨hx,hy⟩
    exact allEdges _ _ hx hy
  have count := congrArg Finset.card set_eq
  have sx : (sources es).Nodup := List.nodup_dedup _
  have sy : (targets es).Nodup := List.nodup_dedup _
  rw [List.card_toFinset,Finset.card_product,List.toFinset_card_of_nodup sx,
    List.toFinset_card_of_nodup sy] at count
  exact decide_eq_true count

theorem pick_spec {f : CNF Nat} {u : Nat} (h : pick f = some u) :
    complete (block (f,u)) = true ∧ saves (block (f,u)) = true :=
  ⟨block_complete _,List.find?_some (p := fun x => good (f,x)) h⟩

theorem pick_none (f : CNF Nat) :
    pick f = none ↔ ∀ u ∈ sources (read f), saves (block (f,u)) ≠ true := List.find?_eq_none

end CanonicalResidual.ImplicationDiscovery

#print axioms CanonicalResidual.ImplicationDiscovery.original_eval
#print axioms CanonicalResidual.ImplicationDiscovery.original_potential
#print axioms CanonicalResidual.ImplicationDiscovery.original_ancestry
#print axioms CanonicalResidual.ImplicationDiscovery.block_complete

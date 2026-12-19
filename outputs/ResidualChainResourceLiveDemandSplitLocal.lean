import ResidualChainResourceLiveDemandSplit

namespace CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand.Split

open Cslib.Logic.PL

set_option maxHeartbeats 760000

def menu (r : Clause Nat) : List Nat := (r.map Hardness.ticket).reverse

def localWitnesses (g : CNF Nat) : Prop := ∀ t ∈ g, ∃ a : Nat → Bool,
  t.eval a = false ∧ ∀ r ∈ g,r ≠ t → (BinaryDemand.outside (menu t) (menu r)).length ≤ 2 → r.eval a = true

private theorem narrow_overlap {r t : Clause Nat} (width : r.length = 3)
    (narrow : (BinaryDemand.outside (menu t) (menu r)).length ≤ 2) : ∃ l ∈ r,l ∈ t := by
  classical
  by_contra off
  have unchanged : BinaryDemand.outside (menu t) (menu r) = menu r := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    have at_false : (menu t).contains (Hardness.ticket l) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro inT
      obtain ⟨m,hm,eq⟩ := List.mem_map.mp (List.mem_reverse.mp (List.contains_iff_mem.mp inT))
      cases Hardness.ticket_eq eq
      exact off ⟨l,hl,hm⟩
    exact congrArg Bool.not at_false
  rw [unchanged] at narrow
  simp [menu,width] at narrow

private theorem sites_nodup (f : CNF Nat) (well : f.IsExactThreeDistinct) : (sites f).Nodup := by
  unfold sites
  apply List.nodup_flatMap.mpr
  constructor
  · intro p hp
    have unique := (well p.1 (List.fst_mem_of_mem_zipIdx hp)).2
    simpa only [List.map_map,Function.comp_def] using unique.map
      (f := fun v => (p.2,v)) (fun _ _ eq => congrArg Prod.snd eq)
  · have separate := List.nodup_zipIdx_map_snd f
    change ((f.zipIdx.map Prod.snd).Pairwise (· ≠ ·)) at separate
    rw [List.pairwise_map] at separate
    apply separate.imp
    intro p q no
    apply List.disjoint_left.mpr
    intro s hp hq
    obtain ⟨l,_,fromP⟩ := List.mem_map.mp hp
    obtain ⟨m,_,fromQ⟩ := List.mem_map.mp hq
    exact no (congrArg Prod.fst (fromP.trans fromQ.symm))

private theorem bodies_nodup (f : CNF Nat) (well : f.IsExactThreeDistinct) : (f.zipIdx.map body).Nodup := by
  have names : f.zipIdx.Nodup := List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd f)
  apply (List.nodup_map_iff_inj_on names).mpr
  rintro ⟨r,i⟩ hr ⟨s,j⟩ hs eq
  have shape := well r (List.fst_mem_of_mem_zipIdx hr)
  obtain ⟨x,y,z,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp shape
  have hit : copyLit i x ∈ body ([x,y,z],i) := List.mem_map_of_mem (by simp)
  rw [eq] at hit
  obtain ⟨l,_,same⟩ := List.mem_map.mp hit
  have index : j = i := (copy_eq (congrArg Prod.fst same)).1
  subst j
  exact congrArg (fun p => (p,i)) (zip_at_eq hr hs)

private theorem wire_inj (b : Bool) : Function.Injective (wire b) := by
  intro p q eq
  have read (s : Nat × Nat) : ((wire b s).getD (if b then 1 else 0) (0,false)).1 = copy s.1 s.2 := by
    cases b <;> rfl
  have same := congrArg (fun r : Clause Nat => (r.getD (if b then 1 else 0) (0,false)).1) eq
  rw [read p,read q] at same
  obtain ⟨first,second⟩ := copy_eq same
  exact Prod.ext first second

theorem split_nodup (f : CNF Nat) (well : f.IsExactThreeDistinct) : (split f).Nodup := by
  have separate (b : Bool) : List.Disjoint (f.zipIdx.map body) ((sites f).map (wire b)) := by
    apply List.disjoint_left.mpr
    intro row hb hw
    obtain ⟨⟨r,i⟩,hr,rfl⟩ := List.mem_map.mp hb
    obtain ⟨s,_,eq⟩ := List.mem_map.mp hw
    have len := congrArg List.length eq
    have three := (well r (List.fst_mem_of_mem_zipIdx hr)).1
    cases b <;> simp [wire,body,three] at len
  have directions : List.Disjoint ((sites f).map (wire true)) ((sites f).map (wire false)) := by
    apply List.disjoint_left.mpr
    intro r a b
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨q,_,eq⟩ := List.mem_map.mp b
    have same := congrArg (fun row : Clause Nat => (row.getD 0 (0,false)).1) eq
    exact hub_ne_copy _ _ _ same.symm
  have bodyUnique := bodies_nodup f well
  have wireUnique (b : Bool) := (sites_nodup f well).map (wire_inj b)
  exact (bodyUnique.append (wireUnique true) (separate true)).append (wireUnique false)
    (List.disjoint_left.mpr fun r hr h => (List.mem_append.mp hr).elim
      (fun p => List.disjoint_left.mp (separate false) p h) (fun p => List.disjoint_left.mp directions p h))

private theorem bodies_share_index {r s : Clause Nat} {i j : Nat} {l : Literal Nat}
    (a : l ∈ body (r,i)) (b : l ∈ body (s,j)) : i = j := by
  obtain ⟨x,_,first⟩ := List.mem_map.mp a
  obtain ⟨y,_,second⟩ := List.mem_map.mp b
  exact (copy_eq (congrArg Prod.fst (first.trans second.symm))).1

private theorem wire_body_share_index {r : Clause Nat} {i j v : Nat} {b : Bool} {l : Literal Nat}
    (a : l ∈ body (r,i)) (edge : l ∈ wire b (j,v)) : i = j := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
  have names : copy i x.1 = hub v ∨ copy i x.1 = copy j v := by
    cases b <;> simp [wire,copyLit] at edge <;>
      rcases edge with hit | hit <;> first | exact .inl hit.1 | exact .inr hit.1
  exact (copy_eq (names.resolve_left fun eq => hub_ne_copy _ _ _ eq.symm)).1

private theorem falsifiable {r : Clause Nat} (shape : r.IsExactThreeDistinct) : ∃ a : Nat → Bool,r.eval a = false := by
  obtain ⟨x,y,z,rfl,xy,xz,yz⟩ := Clause.isExactThreeDistinct_iff.mp shape
  rcases x with ⟨x,bx⟩
  rcases y with ⟨y,byy⟩
  rcases z with ⟨z,bz⟩
  change x ≠ y at xy
  change x ≠ z at xz
  change y ≠ z at yz
  let a (v : Nat) := if v = x then !bx else if v = y then !byy else !bz
  refine ⟨a,?_⟩
  cases bx <;> cases byy <;> cases bz <;>
    simp [a,Clause.eval_cons,Literal.eval,Ne.symm xy,Ne.symm xz,Ne.symm yz]

private theorem other_var {r : Clause Nat} (shape : r.IsExactThreeDistinct) (v : Nat) : ∃ l ∈ r,l.1 ≠ v := by
  obtain ⟨x,y,z,rfl,xy,_,_⟩ := Clause.isExactThreeDistinct_iff.mp shape
  by_cases eq : x.1 = v
  · exact ⟨y,by simp,fun same => xy (eq.trans same.symm)⟩
  · exact ⟨x,by simp,eq⟩

private def breakCopy (a : Nat → Bool) (p : Nat × Nat) (x : Nat) : Bool :=
  if x = copy p.1 p.2 then !a p.2 else lift a x

private theorem break_hub (a : Nat → Bool) (p : Nat × Nat) (v : Nat) : breakCopy a p (hub v) = a v := by
  simp [breakCopy,hub_ne_copy,lift_hub]

private theorem break_copy_other (a : Nat → Bool) {p q : Nat × Nat} (different : q ≠ p) :
    breakCopy a p (copy q.1 q.2) = a q.2 := by
  have h : copy q.1 q.2 ≠ copy p.1 p.2 := fun eq => by
    obtain ⟨i,v⟩ := copy_eq eq
    exact different (Prod.ext i v)
  simp [breakCopy,h,lift_copy]

private theorem break_wire (a : Nat → Bool) (p : Nat × Nat) (b : Bool) (sign : a p.2 = b) :
    (wire b p).eval (breakCopy a p) = false := by
  rw [wire_eval,break_hub]
  have atCopy : breakCopy a p (copy p.1 p.2) = !b := by simp [breakCopy,sign]
  rw [atCopy,sign]
  cases b <;> rfl

private theorem other_wire (a : Nat → Bool) (p q : Nat × Nat) {b : Bool} (sign : a p.2 = b)
    (c : Bool) (different : wire c q ≠ wire b p) : (wire c q).eval (breakCopy a p) = true := by
  rw [wire_eval,break_hub]
  by_cases site : q = p
  · subst q
    have other : c ≠ b := fun same => different (same ▸ rfl)
    have atCopy : breakCopy a p (copy p.1 p.2) = !b := by simp [breakCopy,sign]
    rw [atCopy,sign]
    cases c <;> cases b <;> simp_all
  · rw [break_copy_other a site]
    cases c <;> cases a q.2 <;> rfl

theorem split_local (f : CNF Nat) (well : f.IsExactThreeDistinct) : localWitnesses (split f) := by
  intro t ht
  rcases split_row_iff.mp ht with ⟨⟨r,i⟩,target,rfl⟩ | ⟨⟨i,v⟩,site,b,rfl⟩
  · obtain ⟨a,denied⟩ := falsifiable (well r (List.fst_mem_of_mem_zipIdx target))
    refine ⟨lift a,(body_eval_lift ..).trans denied,?_⟩
    intro q hq other narrow
    rcases split_row_iff.mp hq with ⟨⟨s,j⟩,row,rfl⟩ | ⟨p,_,value,rfl⟩
    · have len : (body (s,j)).length = 3 := by simpa [body] using (well s (List.fst_mem_of_mem_zipIdx row)).1
      obtain ⟨l,hl,toTarget⟩ := narrow_overlap len narrow
      have ij : j = i := bodies_share_index hl toTarget
      subst j
      exact (other (congrArg (fun c => body (c,i)) (zip_at_eq row target))).elim
    · rw [wire_eval,lift_hub,lift_copy]
      cases value <;> cases a p.2 <;> rfl
  · obtain ⟨r,atSite,used⟩ := site_iff.mp site
    obtain ⟨l,hl,different⟩ := other_var (well r (List.fst_mem_of_mem_zipIdx atSite)) v
    let a (x : Nat) := if x = v then b else l.2
    have hubSign : a v = b := by simp [a]
    refine ⟨breakCopy a (i,v),break_wire a (i,v) b hubSign,?_⟩
    intro q hq other narrow
    rcases split_row_iff.mp hq with ⟨⟨s,j⟩,row,rfl⟩ | ⟨p,_,c,rfl⟩
    · have len : (body (s,j)).length = 3 := by simpa [body] using (well s (List.fst_mem_of_mem_zipIdx row)).1
      obtain ⟨m,mem,hit⟩ := narrow_overlap len narrow
      have ij : j = i := wire_body_share_index mem hit
      subst j
      have eq := zip_at_eq row atSite
      subst s
      have apart : (i,l.1) ≠ (i,v) := fun h => different (congrArg Prod.snd h)
      have value := break_copy_other a apart
      apply (Clause.eval_eq_true_iff ..).mpr
      exact ⟨copyLit i l,List.mem_map_of_mem hl,by simpa [copyLit,a,different] using value⟩
    · exact other_wire a (i,v) p hubSign c other

end CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand.Split

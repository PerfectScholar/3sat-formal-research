import ResidualPhaseRelativeBorderNeutralCycle

/-! A path of paired NAE gates can preserve exactly one disjunctive boundary constraint. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain

open Cslib.Logic.PL
open NeutralCycle (Gate Mix Walk)

def read (a : Nat → Bool) : Nat → Bool
  | 0 => false
  | 1 => true
  | v+2 => a v

def chunk (l : Literal Nat) : List Nat :=
  if l.2 then [l.1+2,1] else [0,l.1+2]

def word (r : Clause Nat) : List Nat :=
  if r.isEmpty then [0,1] else r.flatMap chunk

private theorem append_walk (ps qs : List Bool) (x y : Bool) :
    Walk (ps++qs) x y ↔ ∃ b, Walk ps x b ∧ Walk qs b y := by
  induction ps generalizing x with
  | nil =>
    simp only [List.nil_append,Walk]
    exact ⟨fun route => ⟨x,rfl,route⟩,fun ⟨_,same,route⟩ => same.symm ▸ route⟩
  | cons p ps ih =>
    constructor
    · rintro ⟨q,first,tail⟩
      obtain ⟨b,mid,last⟩ := (ih q).mp tail
      exact ⟨b,⟨q,first,mid⟩,last⟩
    · rintro ⟨b,⟨q,first,mid⟩,last⟩
      exact ⟨q,first,(ih q).mpr ⟨b,mid,last⟩⟩

private theorem chunk_walk (a : Nat → Bool) (l : Literal Nat) (x y : Bool) :
    Walk ((chunk l).map (read a)) x y ↔ a l.1=l.2 ∨ x=true ∨ y=false := by
  obtain ⟨v,s⟩ := l
  cases x <;> cases y <;> cases s <;> cases bit : a v <;>
    simp [chunk,read,Walk,Mix,bit]

private theorem join_step (P Q : Prop) (x z : Bool) :
    (∃ y : Bool, (P ∨ x=true ∨ y=false) ∧ (Q ∨ y=true ∨ z=false)) ↔
      P ∨ Q ∨ x=true ∨ z=false := by
  cases x <;> cases z <;> simp

private theorem nonempty_walk (r : Clause Nat) (h : r≠[]) (a : Nat → Bool) (x y : Bool) :
    Walk ((r.flatMap chunk).map (read a)) x y ↔ r.eval a=true ∨ x=true ∨ y=false := by
  induction r generalizing x y with
  | nil => contradiction
  | cons l tail ih =>
    cases tail with
    | nil =>
      simpa [List.flatMap_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval] using chunk_walk a l x y
    | cons p ps =>
      rw [List.flatMap_cons,List.map_append,append_walk]
      simp only [chunk_walk,ih (by simp)]
      have eval : Clause.eval a (l::p::ps)=true ↔ a l.1=l.2 ∨ Clause.eval a (p::ps)=true := by
        simp [Clause.eval_cons,Literal.eval]
      rw [eval]
      simpa only [or_assoc] using join_step (a l.1=l.2) (Clause.eval a (p::ps)=true) x y

theorem word_walk (r : Clause Nat) (a : Nat → Bool) :
    Walk ((word r).map (read a)) false true ↔ r.eval a=true := by
  cases r with
  | nil => simp [word,read,Walk,Mix,Clause.eval_nil]
  | cons l ls =>
    simpa [word] using nonempty_walk (l::ls) (by simp) a false true

theorem word_nonempty (r : Clause Nat) : (word r).length>0 := by
  cases r with
  | nil => decide
  | cons l ls =>
    have full : (chunk l).length=2 := by cases h : l.2 <;> simp [chunk,h]
    simp [word,List.flatMap_cons,List.length_append,full]

def holds (a b : Nat → Bool) (g : Gate) : Prop :=
  Mix (b g.1) (b g.2.1) (read a g.2.2)

def region (a : Nat → Bool) (gs : List Gate) : Prop :=
  ∃ b : Nat → Bool, ∀ g ∈ gs, holds a b g

def chainFrom (j : Nat) (ps : List Nat) : List Gate :=
  (ps.zipIdx j).map fun p => (p.2,p.2+1,p.1)

theorem chainFrom_cons (j p : Nat) (ps : List Nat) :
    chainFrom j (p::ps)=(j,j+1,p)::chainFrom (j+1) ps := rfl

private theorem chain_walk (a b : Nat → Bool) (j : Nat) (ps : List Nat)
    (valid : ∀ g∈chainFrom j ps, holds a b g) :
    Walk (ps.map (read a)) (b j) (b (j+ps.length)) := by
  induction ps generalizing j with
  | nil => rfl
  | cons p ps ih =>
    have first := valid (j,j+1,p) (by simp [chainFrom_cons])
    have later := ih (j+1) (fun g hg => valid g (List.mem_cons_of_mem _ hg))
    have last : j+ps.length+1 = j+1+ps.length := by omega
    rw [List.length_cons,← Nat.add_assoc,last]
    exact ⟨b (j+1),first,later⟩

private theorem state_list (ps : List Bool) (x y : Bool) (path : Walk ps x y) :
    ∃ bs : List Bool, bs.length=ps.length+1 ∧ bs.getD 0 false=x ∧ bs.getD ps.length false=y ∧
      ∀ i<ps.length, Mix (bs.getD i false) (bs.getD (i+1) false) (ps.getD i false) := by
  induction ps generalizing x with
  | nil =>
    change x=y at path
    exact ⟨[x],rfl,rfl,path,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | cons p ps ih =>
    obtain ⟨mid,first,tail⟩ := path
    obtain ⟨bs,count,start,last,model⟩ := ih mid tail
    refine ⟨x::bs,by simp [count],rfl,last,?_⟩
    intro i hi
    cases i with
    | zero =>
      change Mix x (bs.getD 0 false) p
      rw [start]
      exact first
    | succ i =>
      exact model i (Nat.lt_of_succ_lt_succ hi)

def low (n : Nat) : List Gate := [(0,n+1,1),(0,n+2,1),(n+1,n+2,0)]
def high (n : Nat) : List Gate := [(n,n+3,0),(n,n+4,0),(n+3,n+4,1)]

def bundle (r : Clause Nat) : List Gate :=
  let ps := word r
  (chainFrom 0 ps ++ low ps.length) ++ high ps.length

private theorem low_forces {a b : Nat → Bool} {n : Nat}
    (valid : ∀ g∈low n, holds a b g) : b 0=false := by
  have one : b 0=false ∨ b (n+1)=false := by simpa [holds,Mix,read] using valid (0,n+1,1) (by simp [low])
  have two : b 0=false ∨ b (n+2)=false := by simpa [holds,Mix,read] using valid (0,n+2,1) (by simp [low])
  have both : b (n+1)=true ∨ b (n+2)=true := by
    simpa [holds,Mix,read] using valid (n+1,n+2,0) (by simp [low])
  by_contra nope
  simp [one.resolve_left nope,two.resolve_left nope] at both

private theorem high_forces {a b : Nat → Bool} {n : Nat}
    (valid : ∀ g∈high n, holds a b g) : b n=true := by
  have one : b n=true ∨ b (n+3)=true := by simpa [holds,Mix,read] using valid (n,n+3,0) (by simp [high])
  have two : b n=true ∨ b (n+4)=true := by simpa [holds,Mix,read] using valid (n,n+4,0) (by simp [high])
  have both : b (n+3)=false ∨ b (n+4)=false := by
    simpa [holds,Mix,read] using valid (n+3,n+4,1) (by simp [high])
  by_contra nope
  simp [one.resolve_left nope,two.resolve_left nope] at both

theorem bundle_exact (r : Clause Nat) (a : Nat → Bool) :
    region a (bundle r) ↔ r.eval a=true := by
  let ps := word r
  let n := ps.length
  constructor
  · rintro ⟨b,model⟩
    have lowBit : b 0=false := low_forces (n := n) fun g hg =>
      model g (List.mem_append_left _ (List.mem_append_right _ hg))
    have highBit : b n=true := high_forces fun g hg => model g (List.mem_append_right _ hg)
    have route := chain_walk a b 0 ps (fun g hg => model g (List.mem_append_left _ (List.mem_append_left _ hg)))
    simp only [Nat.zero_add] at route
    change Walk (ps.map (read a)) (b 0) (b n) at route
    rw [lowBit,highBit] at route
    exact (word_walk r a).mp route
  · intro satisfied
    obtain ⟨bs,count,start,finish,ok⟩ := state_list (ps.map (read a)) false true ((word_walk r a).mpr satisfied)
    let b (j : Nat) := if j≤n then bs.getD j false else decide (j=n+1 ∨ j=n+3)
    have lo : b 0=false := by simp only [b,Nat.zero_le,ite_true,start]
    have finish' : bs.getD n false=true := by simpa only [List.length_map] using finish
    have hi : b n=true := by simp only [b,le_rfl,ite_true,finish']
    have pad1 : b (n+1)=true := by simp [b]
    have pad2 : b (n+2)=false := by
      have beyond : ¬ n+2≤n := by omega
      simp [b,beyond]
    have pad3 : b (n+3)=true := by
      have beyond : ¬ n+3≤n := by omega
      simp [b,beyond]
    have pad4 : b (n+4)=false := by
      have beyond : ¬ n+4≤n := by omega
      simp [b,beyond]
    refine ⟨b,?_⟩
    intro g used
    change g∈(chainFrom 0 ps ++ low n) ++ high n at used
    rcases List.mem_append.mp used with first | upper
    · rcases List.mem_append.mp first with step | lower
      · obtain ⟨⟨v,i⟩,ht,rfl⟩ := List.mem_map.mp step
        have small : i<n := List.snd_lt_of_mem_zipIdx ht
        have eq : ps[i]?=some v := List.mk_mem_zipIdx_iff_getElem?.mp ht
        have portVal : (ps.map (read a)).getD i false=read a v := by
          change ((ps.map (read a))[i]?.getD false)=read a v
          simp only [List.getElem?_map,eq,Option.map_some,Option.getD_some]
        change Mix (b i) (b (i+1)) (read a v)
        simp only [b,ite_eq_left small.le,ite_eq_left (Nat.succ_le_of_lt small),← portVal]
        exact ok i (by simpa using small)
      · simp only [low,List.mem_cons,List.not_mem_nil,or_false] at lower
        rcases lower with rfl | rfl | rfl <;> simp [holds,Mix,read,lo,pad1,pad2]
    · simp only [high,List.mem_cons,List.not_mem_nil,or_false] at upper
      rcases upper with rfl | rfl | rfl <;> simp [holds,Mix,read,hi,pad3,pad4]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain

import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel

open Cslib Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
set_option maxHeartbeats 3500000

abbrev Context := List Nat×Words

def related (bs : Words) (i j : Nat) : Bool := same bs i j || opposite bs i j

theorem related_exact (bs : Words) (i j : Nat) :
    related bs i j=true↔
      (∀ w∈bs,coord w i=coord w j) ∨ (∀ w∈bs,coord w i= -coord w j) := by
  simp [related,same,opposite,linearRelation,List.all_eq_true]

theorem related_refl (bs : Words) (i : Nat) : related bs i i=true :=
  (related_exact bs i i).mpr (.inl (fun _ _=>rfl))

theorem related_symm (bs : Words) (i j : Nat) (h : related bs i j=true) : related bs j i=true := by
  apply (related_exact bs j i).mpr
  rcases (related_exact bs i j).mp h with eq|neg
  · exact .inl (fun w wm=>(eq w wm).symm)
  · exact .inr (fun w wm=>by have := neg w wm; linarith)

theorem related_trans (bs : Words) (i j k : Nat) (h : related bs i j=true) (h' : related bs j k=true) :
    related bs i k=true := by
  apply (related_exact bs i k).mpr
  rcases (related_exact bs i j).mp h with eq|neg <;> rcases (related_exact bs j k).mp h' with eq'|neg'
  · exact .inl (fun w wm=>(eq w wm).trans (eq' w wm))
  · exact .inr (fun w wm=>(eq w wm).trans (neg' w wm))
  · exact .inr (fun w wm=>by rw [neg w wm,eq' w wm])
  · exact .inl (fun w wm=>by rw [neg w wm,neg' w wm,neg_neg])

def representative (bs : Words) (n i : Nat) : Nat×Bool :=
  let j := ((List.range n).find? (related bs i)).getD i
  (j,!(same bs i j))

theorem representative_sound (bs : Words) (n i : Nat) (hi : i<n) :
    (representative bs n i).1<n ∧
      (if (representative bs n i).2 then opposite bs i (representative bs n i).1
        else same bs i (representative bs n i).1)=true := by
  unfold representative
  cases h : (List.range n).find? (related bs i) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp h i (List.mem_range.mpr hi)) (related_refl bs i))
  | some j =>
    have jm := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have yes := List.find?_some (p:=related bs i) h
    simp only [Option.getD_some]
    refine ⟨jm,?_⟩
    cases heq : same bs i j
    · have opp : opposite bs i j=true := by simpa [related,heq] using yes
      simp [opp]
    · simp

theorem representative_shared (bs : Words) (n i j : Nat) (hi : i<n) (rel : related bs i j=true) :
    (representative bs n i).1=(representative bs n j).1 := by
  have pred : related bs i=related bs j := by
    funext k
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h=>related_trans bs j i k (related_symm bs i j rel) h,fun h=>related_trans bs i j k rel h⟩
  unfold representative
  rw [pred]
  cases h : (List.range n).find? (related bs j) with
  | none =>
    have miss := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
    exact False.elim (miss (related_symm bs i j rel))
  | some k => rfl

def binding (ctx : Context) (x : Nat) : Nat×Bool :=
  representative ctx.2 ctx.1.length (ctx.1.idxOf x)

def lift (ctx : Context) (a : Nat→Bool) (x : Nat) : Bool :=
  let p := binding ctx x
  if p.2 then !(a p.1) else a p.1

def moved (ctx : Context) (w : Weight) : Weight :=
  let p := binding ctx w.1
  (p.1,if p.2 then -w.2 else w.2)

def rekey (ctx : Context) (v : Vector) : Vector := v.map (moved ctx)

theorem rekey_read (ctx : Context) (a : Nat→Bool) (v : Vector) :
    Gram.read a (rekey ctx v)=Gram.read (lift ctx a) v := by
  induction v with
  | nil => rfl
  | cons w ws ih =>
    change Gram.entryValue a (moved ctx w)+Gram.read a (rekey ctx ws)=
      Gram.entryValue (lift ctx a) w+Gram.read (lift ctx a) ws
    rw [ih]
    cases flip : (binding ctx w.1).2 <;> cases chosen : a (binding ctx w.1).1 <;>
      simp [moved,lift,Gram.entryValue,Gram.spinVal,flip,chosen]

theorem lift_solution (vs : System) (a : Nat→Bool) (fit : Satisfies vs a) (x : Nat) (xm : x∈names vs) :
    lift (names vs,basis vs) (fun j=>a ((names vs).getD j 0)) x=a x := by
  let i := (names vs).idxOf x
  have ilt : i<(names vs).length := List.idxOf_lt_length_of_mem xm
  have ix : (names vs)[i]=x := List.getElem_idxOf ilt
  let p := representative (basis vs) (names vs).length i
  have rule := representative_sound (basis vs) (names vs).length i ilt
  have jlt : p.1<(names vs).length := rule.1
  have rel : (if p.2 then opposite (basis vs) i p.1 else same (basis vs) i p.1)=true := rule.2
  have live := (kernel_exact vs a).mpr fit
  change (if p.2 then !(a ((names vs).getD p.1 0)) else a ((names vs).getD p.1 0))=a x
  rw [List.getD_eq_getElem _ _ jlt,←ix]
  cases flip : p.2
  · have eq := (relation_exact vs ⟨i,ilt⟩ ⟨p.1,jlt⟩ 1 1).mp
      (by simpa [same,flip] using rel) _ live
    change (1:ℚ)*(Gram.spinVal (a (names vs)[i]):ℚ)=1*(Gram.spinVal (a (names vs)[p.1]):ℚ) at eq
    cases hi : a (names vs)[i] <;> cases hj : a (names vs)[p.1] <;>
      simp [Gram.spinVal,hi,hj] at eq ⊢ <;> norm_num at eq
  · have eq := (relation_exact vs ⟨i,ilt⟩ ⟨p.1,jlt⟩ 1 (-1)).mp
      (by simpa [opposite,flip] using rel) _ live
    change (1:ℚ)*(Gram.spinVal (a (names vs)[i]):ℚ)=(-1)*(Gram.spinVal (a (names vs)[p.1]):ℚ) at eq
    cases hi : a (names vs)[i] <;> cases hj : a (names vs)[p.1] <;>
      simp [Gram.spinVal,hi,hj] at eq ⊢ <;> norm_num at eq

def nonzero (v : Vector) : Vector := v.filter fun w=>w.2 != 0

theorem nonzero_read (v : Vector) (a : Nat→Bool) : Gram.read a (nonzero v)=Gram.read a v := by
  induction v with
  | nil => rfl
  | cons w ws ih =>
    by_cases zero : w.2=0
    · have eq : nonzero (w::ws)=nonzero ws := by simp [nonzero,zero]
      rw [eq,ih]
      change Gram.read a ws=Gram.entryValue a w+Gram.read a ws
      simp [Gram.entryValue,zero]
    · have eq : nonzero (w::ws)=w::nonzero ws := by simp [nonzero,zero]
      rw [eq]
      change Gram.entryValue a w+Gram.read a (nonzero ws)=Gram.entryValue a w+Gram.read a ws
      rw [ih]

def canonical (v : Vector) : Vector :=
  nonzero ((TallyProject.names v).dedup.map fun x=>(x,JointReach.coeffAt v x))

theorem canonical_read (v : Vector) (a : Nat→Bool) : Gram.read a (canonical v)=Gram.read a v := by
  unfold canonical
  rw [nonzero_read]
  simp only [Gram.read,Gram.entryValue,List.map_map,Function.comp_def]
  exact JointReach.read_reindex v (TallyProject.names v).dedup (List.nodup_dedup _)
    (fun x xm=>List.mem_dedup.mpr xm) a

def compressed (ctx : Context) (vs : System) : System := vs.map fun v=>canonical (rekey ctx v)

theorem compressed_exact (vs : System) :
    (∃ a,Satisfies (compressed (names vs,basis vs) vs) a)↔∃ a,Satisfies vs a := by
  let ctx := (names vs,basis vs)
  constructor
  · rintro ⟨a,fit⟩
    refine ⟨lift ctx a,?_⟩
    intro v vm
    rw [←rekey_read ctx a v,←canonical_read]
    exact fit _ (List.mem_map_of_mem vm)
  · rintro ⟨a,fit⟩
    let b : Nat→Bool := fun j=>a ((names vs).getD j 0)
    refine ⟨b,?_⟩
    intro v vm
    obtain ⟨old,om,rfl⟩ := List.mem_map.mp vm
    rw [canonical_read,rekey_read]
    have agree : Gram.read (lift ctx b) old=Gram.read a old := by
      apply TallyProject.read_agree
      intro p pm
      exact lift_solution vs a fit p.1 (names_cover vs old om (List.mem_map_of_mem pm))
    exact agree.trans (fit old om)

#print axioms representative_sound
#print axioms representative_shared
#print axioms rekey_read
#print axioms lift_solution
#print axioms canonical_read
#print axioms compressed_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel


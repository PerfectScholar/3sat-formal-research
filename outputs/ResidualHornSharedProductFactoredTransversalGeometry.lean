import ResidualHornSharedProductFactoredTransversal

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open AffineClauseLearning (pin)
open AffineClauseVolume (deny deny_exact pin_holds)

set_option maxRecDepth 19000
set_option maxHeartbeats 4200000

theorem ordinary_shape {f : CNF Nat} {c : Clause Nat} (used : c ∈ ordinary f) :
    ∃ u v, u ≠ v ∧ c = edge u v := by
  simp only [ordinary,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with ((rfl | rfl) | attached) | conflict
  · exact ⟨0,1,by decide,rfl⟩
  · exact ⟨0,2,by decide,rfl⟩
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp attached
    exact ⟨0,l.1,by have := mark_lower hl; omega,rfl⟩
  · obtain ⟨l,_,r,_,test,rfl⟩ := conflict_mem.mp conflict
    have distinct := (Bool.and_eq_true_iff.mp test).1
    exact ⟨l.1,r.1,by simpa [bne_iff_ne] using distinct,rfl⟩

theorem thin (f : CNF Nat) : Thin (encode f).1 := by
  intro c hc
  obtain ⟨u,v,_,rfl⟩ := ordinary_shape hc
  simp [edge]

theorem one_affine (f : CNF Nat) : (board f).Holds (fun _ => true) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact (row_exact ..).mpr rfl

theorem zero_ordinary (f : CNF Nat) : (ordinary f).eval (fun _ => false) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨u,v,_,rfl⟩ := ordinary_shape hc
  exact (edge_exact ..).mpr (by simp)

theorem one_falsifies {f : CNF Nat} {c : Clause Nat} (hit : c ∈ ordinary f) :
    c.eval (fun _ => true) = false := by
  obtain ⟨u,v,_,rfl⟩ := ordinary_shape hit
  rfl

private def spare (u v i : Nat) : Nat :=
  if slot i 0 = u ∨ slot i 0 = v then
    if slot i 1 = u ∨ slot i 1 = v then 2 else 1
  else 0

private theorem spare_small (u v i : Nat) : spare u v i < 3 := by
  unfold spare
  split <;> (try split) <;> decide

private theorem spare_free (u v i : Nat) : slot i (spare u v i) ≠ u ∧ slot i (spare u v i) ≠ v := by
  unfold spare
  split
  · split
    · rename_i h0 h1
      simp only [slot] at *
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> omega
    · tauto
  · tauto

private def prescribed (u v : Nat) (b c : Bool) (w : Nat) : Bool :=
  if w = u then b else if w = v then c else true

private def fill (u v : Nat) (b c : Bool) (w : Nat) : Bool :=
  let i := w/3
  let j := spare u v i
  let bits := prescribed u v b c
  if w = slot i j then
    if j = 0 then !(bits (slot i 1) ^^ bits (slot i 2))
    else if j = 1 then !(bits (slot i 0) ^^ bits (slot i 2))
    else !(bits (slot i 0) ^^ bits (slot i 1))
  else bits w

private theorem fill_row (u v i : Nat) (b c : Bool) : (row i).Holds (fill u v b c) := by
  have d0 : slot i 0 / 3 = i := by dsimp [slot]; omega
  have d1 : slot i 1 / 3 = i := by dsimp [slot]; omega
  have d2 : slot i 2 / 3 = i := by dsimp [slot]; omega
  have small := spare_small u v i
  have casesJ : spare u v i = 0 ∨ spare u v i = 1 ∨ spare u v i = 2 := by omega
  apply (row_exact ..).mpr
  simp only [fill,d0,d1,d2]
  rcases casesJ with h | h | h
  · simp [h,slot]
  · simp [h,slot]
  · simp [h,slot]
    cases prescribed u v b c (3*i) <;> cases prescribed u v b c (3*i+1) <;> rfl

theorem pair_realizable (f : CNF Nat) {u v : Nat} (distinct : u ≠ v) (b c : Bool) :
    ∃ a : Assignment, (board f).Holds a ∧ a u = b ∧ a v = c := by
  refine ⟨fill u v b c,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact fill_row u v i b c
  · simp [fill,prescribed,(spare_free u v (u/3)).1.symm]
  · simp [fill,prescribed,distinct.symm,(spare_free u v (v/3)).2.symm]

theorem separated (f : CNF Nat) : AliasQuotient.Separated (board f) := by
  constructor
  · intro u _ b
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,on,read,_⟩ := pair_realizable f (Nat.ne_of_lt (Nat.lt_succ_self u)) (!b) false
    have held := (pin_holds a (u,b)).mp ((AffineWidthTwo.implies_exact ..).mp yes a on)
    rw [read] at held
    cases b <;> contradiction
  · intro u _ v _ distinct
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨b,rule⟩ := (AliasQuotient.class_exact ..).mp yes
    obtain ⟨a,on,ux,vx⟩ := pair_realizable f distinct false (!b)
    have eq := rule a on
    rw [ux,vx,show false = (0 : Bool) from rfl,zero_add] at eq
    cases b <;> contradiction

theorem denial_rank_two (f : CNF Nat) {u v : Nat} (distinct : u ≠ v) :
    AffineCoverGuard.Restriction.rank (board f) (deny (edge u v)) = 2 := by
  have x : AffineWidthTwo.implies (board f,pin (u,true)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,on,read,_⟩ := pair_realizable f distinct false false
    exact Bool.false_ne_true (read.symm.trans
      ((pin_holds a (u,true)).mp ((AffineWidthTwo.implies_exact ..).mp yes a on)))
  have y : AffineWidthTwo.implies (pin (u,true) :: board f,pin (v,true)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,on,ux,vx⟩ := pair_realizable f distinct true false
    have base : AffineSystem.Holds ([pin (u,true)] ++ board f) a := (holds_append ..).mpr
      ⟨fun e he => (List.mem_singleton.mp he).symm ▸ (pin_holds a (u,true)).mpr ux,on⟩
    exact Bool.false_ne_true (vx.symm.trans
      ((pin_holds a (v,true)).mp ((AffineWidthTwo.implies_exact ..).mp yes a base)))
  change (AffineRelativeBasis.select (board f) [pin (u,true),pin (v,true)]).length = 2
  simp [AffineRelativeBasis.select,AffineRelativeBasis.step,x,y]

theorem denial_realized_by_one {f : CNF Nat} {d : Equations} (used : d ∈ (source (encode f)).2) :
    d.Holds (fun _ => true) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  exact (deny_exact ..).mpr (one_falsifies hc)

theorem pair_closure_stopped (f : CNF Nat) : AffineCoverPairClosure.Stopped (source (encode f)) := by
  let q := source (encode f)
  have common (d : Equations) (used : d ∈ q.2) : d.Holds (fun _ => true) :=
    denial_realized_by_one used
  have base : q.1.Holds (fun _ => true) := one_affine f
  have large (d : Equations) (used : d ∈ q.2) : 1 < AffineCoverGuard.Restriction.rank q.1 d := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    obtain ⟨u,v,distinct,rfl⟩ := ordinary_shape hc
    change 1 < AffineCoverGuard.Restriction.rank (board f) (deny (edge u v))
    rw [denial_rank_two f distinct]
    decide
  apply (AffineCoverPairClosure.stopped_iff_pairStable q).mpr
  refine ⟨fun d hd => ⟨_,(holds_append ..).mpr ⟨common d hd,base⟩⟩,
    fun d hd _ => large d hd,?_⟩
  rintro c hc d hd cLive dLive ⟨e,union⟩
  exact (AffineCoverGuard.Restriction.stable_union_ranks cLive dLive (large c hc) (large d hd) union).2.2.1
    ⟨_,(holds_append ..).mpr ⟨(holds_append ..).mpr ⟨common c hc,common d hd⟩,base⟩⟩

theorem factored_fixed (f : CNF Nat) : reduce (encode f) = encode f := by
  let q := source (encode f)
  have stop : AffineCoverPairClosure.Stopped q := pair_closure_stopped f
  have step : AffineCoverPairClosure.step q = q := by
    simp [AffineCoverPairClosure.step,stop.1,stop.2]
  have iter (n : Nat) : (AffineCoverPairClosure.step^[n]) q = q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,step]
  unfold reduce AffineCoverPairClosure.close
  change readBack (encode f) ((AffineCoverPairClosure.step^[q.2.length]) q) = encode f
  rw [iter]
  have retain : (ordinary f).filter (fun c => q.2.contains (deny c)) = ordinary f :=
    List.filter_eq_self.mpr (fun c hc => List.contains_iff_mem.mpr (List.mem_map_of_mem hc))
  exact congrArg (fun cs => (cs,board f)) retain

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal

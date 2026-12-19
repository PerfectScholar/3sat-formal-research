import ResidualAffineHornPropagated

namespace CanonicalResidual.PhaseJoin.AffineUnitPropagation.Fixture

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineDenialFusion (Query)
open AffineClauseLearning (pin pin_exact)
open AffineCollectiveFusion (active restricted)

def pinPrefix : Nat → Equations
  | 0 => []
  | k+1 => pin (k,true) :: pinPrefix k

private theorem prefix_exact (n : Nat) (a : Assignment) : (pinPrefix n).Holds a ↔ ∀ k < n, a k = true := by
  induction n with
  | zero => simp [pinPrefix,AffineSystem.Holds]
  | succ n ih =>
    rw [pinPrefix,AffineClauseVolume.cons_holds,ih]
    constructor
    · rintro ⟨last,prior⟩ k hk
      by_cases eq : k = n
      · exact eq ▸ last
      · exact prior k (by omega)
    · intro all
      exact ⟨all n (by omega),fun k hk => all k (by omega)⟩

private theorem prefix_pos_live (k i : Nat) :
    (!AffineWidthTwo.implies (pinPrefix k,pin (i,false))) = true := by
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro forced
  have board : (pinPrefix k).Holds (fun _ => true) := (prefix_exact k _).mpr fun _ _ => rfl
  have wrong := (AffineWidthTwo.implies_exact _ _).mp forced _ board
  exact Bool.noConfusion ((AffineClauseVolume.pin_holds _ _).mp wrong)

private theorem prefix_neg_live {k i : Nat} (beyond : k ≤ i) :
    (!AffineWidthTwo.implies (pinPrefix k,pin (i,true))) = true := by
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro forced
  let a : Assignment := fun v => decide (v < k)
  have board : (pinPrefix k).Holds a := (prefix_exact k a).mpr fun v hv => by simp [a,hv]
  have wrong := (AffineClauseVolume.pin_holds _ _).mp ((AffineWidthTwo.implies_exact _ _).mp forced a board)
  simp [a,show ¬ i < k from by omega] at wrong

private theorem prefix_neg_dead {k i : Nat} (inside : i < k) :
    (!AffineWidthTwo.implies (pinPrefix k,pin (i,true))) = false := by
  have forced : AffineWidthTwo.implies (pinPrefix k,pin (i,true)) = true :=
    (AffineWidthTwo.implies_exact _ _).mpr fun a h =>
    (AffineClauseVolume.pin_holds _ _).mpr ((prefix_exact k a).mp h i inside)
  simp [forced]

def edge (i : Nat) : Clause Nat := [(i,false),(i+1,true)]

def links (start : Nat) : Nat → CNF Nat
  | 0 => []
  | k+1 => edge start :: links (start+1) k

private theorem active_edge {k i : Nat} : active (pinPrefix k,edge i) =
    if i < k then [(i+1,true)] else edge i := by
  have pos := prefix_pos_live k (i+1)
  let test : Literal Nat → Bool := fun l => !AffineWidthTwo.implies (pinPrefix k,pin (AffineClauseVolume.opposite l))
  change [(i,false),(i+1,true)].filter test = _
  have pos' : test (i+1,true) = true := pos
  by_cases inside : i < k
  · have no : test (i,false) = false := prefix_neg_dead inside
    simp [inside,no,pos']
  · have yes : test (i,false) = true := prefix_neg_live (by omega)
    simp [inside,yes,pos',edge]

private theorem links_indices {start n : Nat} {c : Clause Nat} (h : c ∈ links start n) :
    ∃ i ≥ start, c = edge i := by
  induction n generalizing start with
  | zero => simp [links] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with eq | later
    · exact ⟨start,le_rfl,eq⟩
    · obtain ⟨i,low,eq⟩ := ih later
      exact ⟨i,by omega,eq⟩

private theorem chain_step (start n : Nat) :
    step (pinPrefix (start+1),links start (n+1)) = (pinPrefix (start+2),links (start+1) n) := by
  have one : active (pinPrefix (start+1),edge start) = [(start+1,true)] := by
    rw [active_edge,ite_eq_left (by omega)]
  have accepts : ready (pinPrefix (start+1),edge start) = true := by simp [ready,one]
  have later : ∀ c ∈ links (start+1) n, ready (pinPrefix (start+1),c) = false := by
    intro c hc
    obtain ⟨i,low,rfl⟩ := links_indices hc
    rw [ready,active_edge,ite_eq_right (by omega)]
    rfl
  have none : ((links (start+1) n).filter fun c => ready (pinPrefix (start+1),c)) = [] :=
    List.filter_eq_nil_iff.mpr (by simpa only [Bool.eq_false_iff] using later)
  have all : ((links (start+1) n).filter fun c => !ready (pinPrefix (start+1),c)) = links (start+1) n :=
    List.filter_eq_self.mpr (fun c hc => by simp [later c hc])
  simp only [step,extracted,pending,links,accepts,List.filter_cons,Bool.not_true,ite_true,
    none,all,List.map_cons,List.map_nil,List.cons_append,List.nil_append,one]
  rfl

theorem chain_iterations (fuel start remaining : Nat) (enough : fuel ≤ remaining) :
    step^[fuel] (pinPrefix (start+1),links start remaining) =
      (pinPrefix (start+fuel+1),links (start+fuel) (remaining-fuel)) := by
  induction fuel generalizing start remaining with
  | zero => simp
  | succ fuel ih =>
    cases remaining with
    | zero => omega
    | succ remaining =>
      rw [Function.iterate_succ_apply,chain_step,ih (start+1) remaining (by omega)]
      have offset : start + 1 + fuel = start + (fuel+1) := by omega
      rw [offset,Nat.succ_sub_succ_eq_sub]

private theorem links_length (i n : Nat) : (links i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [links,ih]

theorem needs_n_rounds (n k : Nat) (short : k < n) :
    step (step^[k] (pinPrefix 1,links 0 n)) ≠ step^[k] (pinPrefix 1,links 0 n) := by
  rw [chain_iterations k 0 n short.le]
  have size : 0 < n-k := by omega
  obtain ⟨r,succ⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt size)
  rw [succ,chain_step]
  intro yes
  have clash := congrArg (fun q : Query => q.2.length) yes
  simp only [links_length] at clash
  omega

def board : Equations := [⟨[0,1,2],false⟩]

def gated : Query := (board,[[(4,true),(0,true)],[(4,true),(1,true)],
  [(4,true),(2,true),(3,true)],[(4,true),(3,false)]])

def target : Clause Nat := [(4,true)]

theorem needs_propagation : AffineCollectiveFusion.fuses (gated,target) = false ∧
    fuses (gated,target) = true ∧ solve gated = some true := by decide +kernel

private theorem active_semantic {F G : Equations} (eq : AffineWidthTwo.Equivalent F G) (c : Clause Nat) :
    active (F,c) = active (G,c) := by
  unfold active
  apply congrArg (fun test => c.filter test)
  funext l
  apply congrArg (!·)
  apply Bool.eq_iff_iff.mpr
  simp only [AffineWidthTwo.implies_exact]
  exact ⟨fun h a m => h a ((eq a).mpr m),fun h a m => h a ((eq a).mp m)⟩

theorem one_round_declines : AffineCollectiveFusion.solve gated = none := by
  have notSmall : AffineCollectiveFusion.small (restricted (gated,target)) = false := by decide +kernel
  have hit : fuses (gated,target) = true := needs_propagation.2.1
  cases h : AffineCollectiveFusion.findTarget gated with
  | none => simp [AffineCollectiveFusion.solve,h]
  | some t =>
    have accepted := List.find?_some (p := fun r => AffineCollectiveFusion.fuses (gated,r)) h
    have short : AffineCollectiveFusion.small (restricted (gated,t)) = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
    have same : AffineWidthTwo.Equivalent (restricted (gated,target)).1 (restricted (gated,t)).1 := by
      intro a
      have eq (ha : gated.1.Holds a) : target.eval a = t.eval a :=
        (fuses_sound hit a ha).trans (AffineCollectiveFusion.fuses_sound accepted a ha).symm
      have slice (r : Clause Nat) : (restricted (gated,r)).1.Holds a ↔ r.eval a = false ∧ gated.1.Holds a := by
        have parts : (restricted (gated,r)).1.Holds a ↔ (AffineClauseVolume.deny r).Holds a ∧ gated.1.Holds a := by
          simp only [restricted,AffineSystem.Holds,List.forall_mem_append]
        rw [parts,AffineClauseVolume.deny_exact]
      rw [slice,slice]
      exact ⟨fun h => ⟨(eq h.2).symm.trans h.1,h.2⟩,fun h => ⟨(eq h.2).trans h.1,h.2⟩⟩
    have cannot : AffineCollectiveFusion.small (restricted (gated,target)) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      have len := List.all_eq_true.mp short c hc
      change decide ((active ((restricted (gated,target)).1,c)).length ≤ 1) = true
      rw [active_semantic same c]
      exact len
    simp [notSmall] at cannot

theorem new_contradiction_in_second_round :
    XORSAT.solve (step (restricted (gated,target))).1 = true ∧
    XORSAT.solve (step (step (restricted (gated,target)))).1 = false := by decide +kernel

def stalled : Query := ([],[[(0,true),(1,true)],[(0,false),(1,true)],[(0,true),(1,false)],[(0,false),(1,false)]])

theorem stalled_inconsistent : step stalled = stalled ∧ refute stalled = false ∧
    ¬ AffineClauseVolume.Satisfiable stalled := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨a,_,model⟩
  cases x : a 0 <;> cases y : a 1 <;> simp [stalled,x,y] at model

def source : Cofactor.HornBlock.Query := (AffineCertificate.rows (0,1,2,false) ++ gated.2,[0,1,2,3])

theorem projects_guard (b : Bool) :
    Cofactor.AffineHorn.evaluateCNFPropagated (source,if b then [4] else []) = some b := by
  cases b <;> decide +kernel

end CanonicalResidual.PhaseJoin.AffineUnitPropagation.Fixture

#print axioms CanonicalResidual.PhaseJoin.AffineUnitPropagation.Fixture.needs_n_rounds
#print axioms CanonicalResidual.PhaseJoin.AffineUnitPropagation.Fixture.needs_propagation
#print axioms CanonicalResidual.PhaseJoin.AffineUnitPropagation.Fixture.one_round_declines
#print axioms CanonicalResidual.PhaseJoin.AffineUnitPropagation.Fixture.stalled_inconsistent
#print axioms CanonicalResidual.PhaseJoin.AffineUnitPropagation.Fixture.projects_guard

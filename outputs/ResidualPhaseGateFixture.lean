import ResidualPhaseGateDecision
import ResidualPhaseAliasFixture

/-! A chain of ternary definitions and the distinction between a forced value and a safe choice. -/
namespace CanonicalResidual.PhaseJoin.Gate

open Cslib.Logic.PL

def truthRows (v u w : Nat) (f : Bool → Bool → Bool) : CNF Nat :=
  [(false,false),(false,true),(true,false),(true,true)].map fun (x,y) => [(v,f x y),(u,!x),(w,!y)]

def xorRows (v u w : Nat) : CNF Nat := truthRows v u w (· ^^ ·)

private theorem truthRow_mem (v u w : Nat) (f : Bool → Bool → Bool) (x y : Bool) :
    [(v,f x y),(u,!x),(w,!y)] ∈ truthRows v u w f := by
  cases x <;> cases y <;> simp [truthRows]

theorem explicit_gate_detected {net : Network} {v u w : Nat} (f : Bool → Bool → Bool)
    (ordered : u < w) (below : w < v) (source : ∀ r ∈ truthRows v u w f, r ∈ Alias.frames net) :
    accepted ((net,v),(u,w)) = true := by
  have excluded (x y : Bool) : blocked ((net,v),(u,w)) x y (!f x y) = true := by
    apply List.any_eq_true.mpr
    refine ⟨_,source _ (truthRow_mem v u w f x y),?_⟩
    simp [blocksLit,Bool.not_not]
  have covers (x y : Bool) : complete ((net,v),(u,w)) x y = true := by
    have bad := excluded x y
    cases out : f x y <;> simp [complete,out] at bad ⊢
    · exact Or.inr bad
    · exact Or.inl bad
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨ordered,below⟩,⟨covers false false,covers false true⟩,⟨covers true false,covers true true⟩⟩

def ladder (n : Nat) : CNF Nat := (List.range n).flatMap fun i => xorRows (i+2) i (i+1)

private theorem input_has_name {f : CNF Nat} {r : Clause Nat} {l : Literal Nat}
    (row : r ∈ f) (used : l ∈ r) : l.1 ∈ Bucket.names (Alias.ofCNF f) := by
  apply Bucket.mem_names.mpr
  refine ⟨Alias.frameOfRow r,List.mem_map_of_mem row,List.mem_append_left _ ?_⟩
  exact CNF.mem_vars.mpr ⟨r,List.mem_singleton_self r,l.2,used⟩

theorem ladder_discovers {n i : Nat} (active : i < n) :
    i+2 ∈ writes (discover (Alias.ofCNF (ladder n))) := by
  let net := Alias.ofCNF (ladder n)
  have listed (r : Clause Nat) (localRow : r ∈ xorRows (i+2) i (i+1)) : r ∈ ladder n :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr active,localRow⟩
  have localProof : accepted ((net,i+2),(i,i+1)) = true := by
    apply explicit_gate_detected (· ^^ ·) (by omega) (by omega)
    intro r haveRow
    exact List.mem_flatMap.mpr ⟨Alias.frameOfRow r,List.mem_map_of_mem (listed r haveRow),by simp [Alias.frameOfRow]⟩
  have sample := listed _ (truthRow_mem (i+2) i (i+1) (· ^^ ·) false false)
  have pivot : i+2 ∈ Bucket.names net := input_has_name (l := (i+2,false)) sample (by simp)
  have left : i ∈ Bucket.names net := input_has_name (l := (i,true)) sample (by simp)
  have right : i+1 ∈ Bucket.names net := input_has_name (l := (i+1,true)) sample (by simp)
  have paired : (i,i+1) ∈ pairs (Bucket.names net) :=
    List.mem_flatMap.mpr ⟨i,left,List.mem_map_of_mem right⟩
  cases h : choose (net,i+2) with
  | none =>
    exact ((List.find?_eq_none.mp h) _ paired localProof).elim
  | some p =>
    have offered : binding ((net,i+2),p) ∈ offer (net,i+2) := by simp [offer,h]
    apply List.mem_map.mpr
    exact ⟨binding ((net,i+2),p),List.mem_flatMap.mpr
      ⟨i+2,(List.mem_insertionSort _).mpr pivot,offered⟩,rfl⟩

private theorem ladder_names_bound {n v : Nat} (active : v ∈ Bucket.names (Alias.ofCNF (ladder n))) : v < n+2 := by
  obtain ⟨f,present,hv⟩ := Bucket.mem_names.mp active
  obtain ⟨r,row,rfl⟩ := List.mem_map.mp present
  have used : v ∈ CNF.vars [r] := by
    simpa [Bucket.factorNames,Alias.frameOfRow,CNF.vars] using hv
  obtain ⟨r',eq,b,lit⟩ := CNF.mem_vars.mp used
  obtain rfl := List.mem_singleton.mp eq
  obtain ⟨i,hi,localRows⟩ := List.mem_flatMap.mp row
  have index := List.mem_range.mp hi
  obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp localRows
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
  rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega

theorem ladder_at_most_two (n : Nat) : (remaining (Alias.ofCNF (ladder n))).length ≤ 2 := by
  let net := Alias.ofCNF (ladder n)
  have inside : (remaining net).toFinset ⊆ Finset.range 2 := by
    intro v seen
    obtain ⟨active,off⟩ := mem_remaining.mp (List.mem_toFinset.mp seen)
    have limit := ladder_names_bound active
    by_cases small : v < 2
    · exact Finset.mem_range.mpr small
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ v by omega)
      exact (off (by simpa only [Nat.add_comm] using ladder_discovers (n := n) (i := i) (by omega))).elim
  have uniq : (remaining net).Nodup := (List.nodup_dedup _).filter _
  have count := Finset.card_le_card inside
  rwa [List.toFinset_card_of_nodup uniq,Finset.card_range] at count

theorem ladder_decided (n : Nat) : (solveCNF 2 (ladder n)).isSome = true := by
  simp [solveCNF,solve,ladder_at_most_two n]

set_option maxHeartbeats 4000000 in
theorem ladder_bindings : (discover (Alias.ofCNF (ladder 5))).length = 5 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem ladder_retained : (remaining (Alias.ofCNF (ladder 5))).toFinset = ({0,1} : Finset Nat) := by
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem ladder_sat : solveCNF 2 (ladder 5) = some true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem ladder_unsat : solveCNF 2 ([(0,false)] :: [(1,false)] :: [(6,true)] :: ladder 5) = some false := by
  decide +kernel

theorem clique_no_forced {n v : Nat} {f : (Nat → Bool) → Bool}
    (depends : ∀ a b, (∀ w, w ≠ v → a w = b w) → f a = f b) :
    ¬ ∀ a, eval (Bucket.clique n) a = true → a v = f a := by
  intro law
  have zero := law _ (Bucket.clique_all_false n)
  have one := law _ (Alias.clique_singleton_model n v)
  have same := depends (fun w => w == v) (fun _ => false) (fun w off => by simp [off])
  rw [same,← zero] at one
  simp at one

theorem clique_no_bindings (n : Nat) : discover (Bucket.clique n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro g found
  obtain ⟨lo,hi,law⟩ := discover_valid found
  have independent : ∀ a b, (∀ w, w ≠ g.1 → a w = b w) → value g a = value g b := by
    intro a b same
    simp only [value,same _ lo.ne,same _ hi.ne]
  exact clique_no_forced independent law

theorem clique_false_safe (n v : Nat) (a : Nat → Bool) :
    (∃ bit : Bool, eval (Bucket.clique n) (Function.update a v bit) = true) ↔
      eval (Bucket.clique n) (Function.update a v false) = true := by
  constructor
  · rintro ⟨bit,model⟩
    have keeps (w : Nat) (old : Function.update a v bit w = false) :
        Function.update a v false w = false := by
      by_cases same : w = v
      · simp [same]
      · simpa only [Function.update_of_ne same] using old
    apply List.all_eq_true.mpr
    intro g present
    have pass := List.all_eq_true.mp model g present
    obtain ⟨i,_,atI⟩ := List.mem_flatMap.mp present
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp atI
    change evalFactor (Alias.frameOfRow [(i,false),(j,false)]) (Function.update a v bit) = true at pass
    change evalFactor (Alias.frameOfRow [(i,false),(j,false)]) (Function.update a v false) = true
    have old : Function.update a v bit i = false ∨ Function.update a v bit j = false := by
      simpa [evalFactor,Alias.frameOfRow,CNF.eval,Clause.eval,Literal.eval,Bool.or_eq_true] using pass
    have lower := Or.imp (keeps i) (keeps j) old
    simpa [evalFactor,Alias.frameOfRow,CNF.eval,Clause.eval,Literal.eval,Bool.or_eq_true] using lower
  · exact fun h => ⟨false,h⟩

end CanonicalResidual.PhaseJoin.Gate

#print axioms CanonicalResidual.PhaseJoin.Gate.ladder_bindings
#print axioms CanonicalResidual.PhaseJoin.Gate.explicit_gate_detected
#print axioms CanonicalResidual.PhaseJoin.Gate.ladder_decided
#print axioms CanonicalResidual.PhaseJoin.Gate.ladder_sat
#print axioms CanonicalResidual.PhaseJoin.Gate.ladder_unsat
#print axioms CanonicalResidual.PhaseJoin.Gate.clique_no_bindings
#print axioms CanonicalResidual.PhaseJoin.Gate.clique_false_safe

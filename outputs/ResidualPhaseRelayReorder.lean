import ResidualPhaseRelayChainCoverage

namespace CanonicalResidual.ProjectionWidth.RelayReorder

open Cslib.Logic.PL
open BinaryAffine (Lit)
open RelayUnion (Arm Plan names internal boundary block)
open SharedRelay (touches touches_iff)

def root (p : Plan) : Clause Nat := p.map fun e => e.1.1

def sameRow (r s : Clause Nat) : Bool :=
  r.all (fun l => r.count l == s.count l) && s.all (fun l => r.count l == s.count l)

theorem sameRow_iff {r s : Clause Nat} : sameRow r s = true ↔ r.Perm s := by
  simp only [sameRow,Bool.and_eq_true_iff,List.all_eq_true,beq_iff_eq,List.perm_iff_count]
  constructor
  · rintro ⟨left,right⟩ l
    by_cases hr : l ∈ r
    · exact left l hr
    by_cases hs : l ∈ s
    · exact right l hs
    · rw [List.count_eq_zero_of_not_mem hr,List.count_eq_zero_of_not_mem hs]
  · exact fun each => ⟨fun l _ => each l,fun l _ => each l⟩

def readTail (f : CNF Nat) (l : Lit) : Clause Nat :=
  ((f.find? (fun r => r.contains (Unate.flip l))).getD []).filter (fun k => k != Unate.flip l)

def readArm (f : CNF Nat) (x : Lit) : Arm :=
  let y := (readTail f x).headD (0,false)
  ((x,y), readTail f y)

def candidate (f : CNF Nat) (r : Clause Nat) : Plan := r.map (readArm f)

def alignRow (p : Plan) (r : Clause Nat) : Clause Nat :=
  ((block p).find? (fun s => sameRow s r)).getD r

def align (f : CNF Nat) (p : Plan) : CNF Nat := f.map (alignRow p)

theorem alignRow_perm (p : Plan) (r : Clause Nat) : (alignRow p r).Perm r := by
  unfold alignRow
  cases chosen : (block p).find? (fun s => sameRow s r) with
  | none => exact .refl _
  | some s => exact sameRow_iff.mp (List.find?_some (p := fun s => sameRow s r) chosen)

theorem align_eval (f : CNF Nat) (p : Plan) (a : Nat → Bool) : (align f p).eval a = f.eval a := by
  have row (r : Clause Nat) : (alignRow p r).eval a = r.eval a := by
    rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
    simp only [(alignRow_perm p r).mem_iff]
  rw [Bool.eq_iff_iff,align,CNF.eval_map_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [row]

theorem align_width {f : CNF Nat} (p : Plan) (wide : ∀ r ∈ f, r.length ≤ 3) :
    ∀ s ∈ align f p, s.length ≤ 3 := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  rw [(alignRow_perm p r).length_eq]
  exact wide r hr

def ok (f : CNF Nat) (r : Clause Nat) : Bool :=
  let p := candidate f r
  RelayChain.admissible (align f p) p

def contract (f : CNF Nat) (r : Clause Nat) : CNF Nat :=
  let p := candidate f r
  RelayChain.output (align f p) p

def pick (f : CNF Nat) : Option (Clause Nat) := f.find? (ok f)
def advance (f : CNF Nat) : CNF Nat := (pick f).elim f (contract f)
def sweep (f : CNF Nat) : CNF Nat := advance^[f.length] f
def refute (f : CNF Nat) : Option Bool := RelayChain.refute (sweep f)

theorem picked_ok {f : CNF Nat} {r : Clause Nat} (found : pick f = some r) : ok f r = true :=
  List.find?_some (p := ok f) found

theorem contract_exact {f : CNF Nat} {r : Clause Nat} (pass : ok f r = true) :
    (contract f r).Satisfiable ↔ f.Satisfiable := by
  exact (RelayChain.output_sat pass).trans
    (exists_congr (fun a => by rw [align_eval]))

theorem contract_width {f : CNF Nat} {r : Clause Nat} (pass : ok f r = true)
    (wide : ∀ row ∈ f, row.length ≤ 3) : ∀ s ∈ contract f r, s.length ≤ 3 :=
  RelayChain.output_width pass (align_width _ wide)

theorem contract_decreases {f : CNF Nat} {r : Clause Nat} (pass : ok f r = true) :
    (contract f r).length < f.length := by
  have shorter := (RelayChain.admissible_spec pass).2.2
  rw [show (align f (candidate f r)).length = f.length from List.length_map ..] at shorter
  exact shorter

theorem advance_exact (f : CNF Nat) : (advance f).Satisfiable ↔ f.Satisfiable := by
  cases h : pick f with
  | none => simp [advance,h]
  | some r => simpa only [advance,h,Option.elim_some] using contract_exact (picked_ok h)

theorem advance_decreases {f : CNF Nat} (work : pick f ≠ none) : (advance f).length < f.length := by
  cases h : pick f with
  | none => exact (work h).elim
  | some r => simpa only [advance,h,Option.elim_some] using contract_decreases (picked_ok h)

theorem sweep_exact (f : CNF Nat) : (sweep f).Satisfiable ↔ f.Satisfiable := by
  have loop (n : Nat) : (advance^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_exact,ih]
  exact loop _

theorem refute_exact {f : CNF Nat} {b : Bool} (answer : refute f = some b) :
    b = true ↔ ¬ f.Satisfiable :=
  (RelayChain.refute_exact answer).trans (not_congr (sweep_exact f))

structure IsolatedModulo (f : CNF Nat) (p : Plan) : Prop where
  live : p ≠ []
  unique : (names p).Nodup
  separated : touches (names p) (boundary p) = false
  present : ∀ s ∈ block p, ∃ r ∈ f, r.Perm s
  covered : ∀ r ∈ f, touches (names p) r = true → ∃ s ∈ block p, r.Perm s

private theorem block_align {p : Plan} {r s : Clause Nat} (hs : s ∈ block p) (perm : r.Perm s)
    (unique : ∀ x ∈ block p, ∀ y ∈ block p, x.Perm y → x = y) :
    alignRow p r = s := by
  unfold alignRow
  cases found : (block p).find? (fun t => sameRow t r) with
  | none =>
    have misses := List.find?_eq_none.mp found s hs
    rw [sameRow_iff.mpr perm.symm] at misses
    contradiction
  | some t =>
    have same := sameRow_iff.mp (List.find?_some (p := fun t => sameRow t r) found)
    exact unique t (List.mem_of_find?_eq_some found) s hs (same.trans perm)

theorem align_isolated {f : CNF Nat} {p : Plan} (plan : IsolatedModulo f p)
    (unique : ∀ x ∈ block p, ∀ y ∈ block p, x.Perm y → x = y) :
    RelayChain.isolated (align f p) p = true := by
  have live : p.isEmpty = false := List.isEmpty_eq_false_iff.mpr plan.live
  have namesOk := List.nodup_iff_length_dedup_eq.mp plan.unique
  have listed : (block p).all (align f p).contains = true := by
    apply List.all_eq_true.mpr
    intro s hs
    obtain ⟨r,hr,perm⟩ := plan.present s hs
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨r,hr,block_align hs perm unique⟩)
  have covered : (align f p).all (fun r => !touches (names p) r || (block p).contains r) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    cases touch : touches (names p) s with
    | false =>
      have untouched : touches (names p) (alignRow p s) = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨l,hl,tag⟩ := touches_iff.mp yes
        exact Bool.false_ne_true (touch.symm.trans (touches_iff.mpr ⟨l,(alignRow_perm p s).mem_iff.mp hl,tag⟩))
      simp [untouched]
    | true =>
      obtain ⟨t,ht,perm⟩ := plan.covered s hs touch
      rw [block_align ht perm unique]
      simp [ht]
  simp only [RelayChain.isolated,live,Bool.not_false,namesOk,beq_self_eq_true,plan.separated,listed,
    covered,Bool.and_self]

end CanonicalResidual.ProjectionWidth.RelayReorder

#print axioms CanonicalResidual.ProjectionWidth.RelayReorder.align_eval
#print axioms CanonicalResidual.ProjectionWidth.RelayReorder.refute_exact

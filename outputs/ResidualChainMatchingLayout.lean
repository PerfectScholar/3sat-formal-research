import ResidualOrientedLinkReduction
import ResidualChainMatching

/-! A carrier is proposed by a negative literal of a triple or by a unit.
Clause reordering is checked on the signed literal sets before matching. -/
namespace CanonicalResidual.ChainMatching.Layout

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 920000
set_option maxRecDepth 20000

def units (f : CNF Nat) : Clause Nat := (f.filter fun r => r.length == 1).flatten

def keep (ls : Clause Nat) (r : Clause Nat) : Bool :=
  decide (r.length ≤ 1) || !(r.any ls.contains)

def clean (f : CNF Nat) : CNF Nat := f.filter (keep (units f))

theorem cleaned_subset (f : CNF Nat) : clean f ⊆ f := fun _ h => (List.mem_filter.mp h).1

theorem units_exact {f : CNF Nat} {l : Literal Nat} : l ∈ units f ↔ [l] ∈ f := by
  constructor
  · intro used
    obtain ⟨r,hr,there⟩ := List.mem_flatten.mp used
    obtain ⟨source,size⟩ := List.mem_filter.mp hr
    have len : r.length = 1 := beq_iff_eq.mp size
    match r, len with
    | [k],_ => exact (List.mem_singleton.mp there).symm ▸ source
  · intro used
    exact List.mem_flatten.mpr ⟨[l],List.mem_filter.mpr ⟨used,rfl⟩,List.mem_singleton_self _⟩

theorem clean_exact (f : CNF Nat) (a : Nat → Bool) : (clean f).eval a = true ↔ f.eval a = true := by
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    cases retained : keep (units f) r
    · have covered : r.any (units f).contains = true := by
        apply Bool.eq_true_of_not_eq_false
        intro no
        simp [keep,no] at retained
      obtain ⟨l,hl,witness⟩ := List.any_eq_true.mp covered
      have unit := units_exact.mp (List.contains_iff_mem.mp witness)
      have here : [l] ∈ clean f := List.mem_filter.mpr ⟨unit,by simp [keep]⟩
      obtain ⟨k,hk,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ here)
      have same := List.mem_singleton.mp hk
      subst k
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,yes⟩
    · exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mpr ⟨used,retained⟩)
  · intro model
    exact (CNF.eval_eq_true_iff ..).mpr fun r used => (CNF.eval_eq_true_iff ..).mp model r (cleaned_subset f used)

def flags (f : CNF Nat) : List Nat :=
  (units f ++ ((f.filter fun r => r.length == 3).flatten.filter fun l => !l.2)).map Prod.fst

theorem flags_exact {f : CNF Nat} {v : Nat} :
    v ∈ flags f ↔ (∃ b, [(v,b)] ∈ f) ∨ ∃ r ∈ f, r.length = 3 ∧ (v,false) ∈ r := by
  constructor
  · intro used
    obtain ⟨⟨w,b⟩,there,same⟩ := List.mem_map.mp used
    change w = v at same
    subst w
    rcases List.mem_append.mp there with unit | step
    · exact .inl ⟨b,units_exact.mp unit⟩
    · obtain ⟨flat,off⟩ := List.mem_filter.mp step
      obtain ⟨r,size,member⟩ := List.mem_flatten.mp flat
      obtain ⟨inside,eq⟩ := List.mem_filter.mp size
      have sign : b = false := by simpa using off
      exact .inr ⟨r,inside,beq_iff_eq.mp eq,sign ▸ member⟩
  · rintro (⟨b,used⟩ | ⟨r,inside,size,used⟩)
    · exact List.mem_map.mpr ⟨(v,b),List.mem_append_left _ (units_exact.mpr used),rfl⟩
    · exact List.mem_map.mpr ⟨(v,false),List.mem_append_right _ (List.mem_filter.mpr
        ⟨List.mem_flatten.mpr ⟨r,List.mem_filter.mpr ⟨inside,beq_iff_eq.mpr size⟩,used⟩,rfl⟩),rfl⟩

def readLeft (r : Clause Nat) : Literal Nat := (r.find? fun l => !l.2).getD (0,false)
def readTicket (ns : List Nat) (r : Clause Nat) : Literal Nat :=
  (r.find? fun l => l.2 && !ns.contains l.1).getD (0,false)
def readFlag (ns : List Nat) (r : Clause Nat) : Literal Nat :=
  (r.find? fun l => l.2 && ns.contains l.1).getD (0,false)

def ordered (ns : List Nat) (r : Clause Nat) : Clause Nat := [readLeft r,readTicket ns r,readFlag ns r]

def sameLits (p q : Clause Nat) : Bool := (p.all q.contains) && (q.all p.contains)

theorem sameLits_exact (p q : Clause Nat) : sameLits p q = true ↔ p ⊆ q ∧ q ⊆ p := by
  simp [sameLits,Bool.and_eq_true,List.all_eq_true,List.subset_def]

def orient (ns : List Nat) (r : Clause Nat) : Clause Nat :=
  let c := ordered ns r
  if (r.length == 3) && sameLits r c then c else r

theorem orient_exact (ns : List Nat) (r : Clause Nat) (a : Nat → Bool) : (orient ns r).eval a = r.eval a := by
  simp only [orient]
  split
  · rename_i yes
    obtain ⟨before,after⟩ := (sameLits_exact ..).mp (Bool.and_eq_true_iff.mp yes).2
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval_eq_true_iff]
    exact ⟨fun ⟨l,used,v⟩ => ⟨l,after used,v⟩,fun ⟨l,used,v⟩ => ⟨l,before used,v⟩⟩
  · rfl

theorem orient_short (ns : List Nat) {r : Clause Nat} (size : r.length ≠ 3) : orient ns r = r := by
  simp [orient,size]

private theorem find_unique {l : Clause Nat} {test : Literal Nat → Bool} {c : Literal Nat}
    (used : c ∈ l) (yes : test c = true) (unique : ∀ s ∈ l,test s = true → s = c) : l.find? test = some c := by
  cases found : l.find? test with
  | none => exact ((List.find?_eq_none.mp found c used) yes).elim
  | some s => rw [unique s (List.mem_of_find?_eq_some found) (List.find?_some found)]

theorem orient_edge {ns : List Nat} {e : Edge} {r : Clause Nat} (permutation : r.Perm (sourceClause e))
    (hasFlag : e.2.2 ∈ ns) (notTicket : e.2.1 ∉ ns) : orient ns r = sourceClause e := by
  obtain ⟨u,x,v⟩ := e
  change r.Perm [(u,false),(x,true),(v,true)] at permutation
  have leftHit : r.find? (fun l => !l.2) = some (u,false) := by
    apply find_unique (permutation.mem_iff.mpr (by simp)) rfl
    intro l used off
    have location := permutation.mem_iff.mp used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at location
    rcases location with rfl | rfl | rfl <;> simp_all
  have ticketHit : r.find? (fun l => l.2 && !ns.contains l.1) = some (x,true) := by
    apply find_unique (permutation.mem_iff.mpr (by simp)) (by simp [notTicket])
    intro l used on
    have location := permutation.mem_iff.mp used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at location
    rcases location with rfl | rfl | rfl <;> simp_all
  have flagHit : r.find? (fun l => l.2 && ns.contains l.1) = some (v,true) := by
    apply find_unique (permutation.mem_iff.mpr (by simp)) (by simp [hasFlag])
    intro l used on
    have location := permutation.mem_iff.mp used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at location
    rcases location with rfl | rfl | rfl <;> simp_all
  have orderedEq : ordered ns r = sourceClause (u,x,v) := by
    simp only [ordered,readLeft,readTicket,readFlag,leftHit,ticketHit,flagHit,Option.getD_some,sourceClause]
  have eqSet := (sameLits_exact r (sourceClause (u,x,v))).mpr ⟨permutation.subset,permutation.symm.subset⟩
  have size : r.length = 3 := permutation.length_eq
  simp [orient,orderedEq,eqSet,size]

def layout (f : CNF Nat) : CNF Nat := f.map (orient (flags f))

theorem layout_exact (f : CNF Nat) (a : Nat → Bool) : (layout f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [layout,CNF.eval_eq_true_iff,List.forall_mem_map,orient_exact]

def prepare (f : CNF Nat) : CNF Nat := layout (clean (OrientedLinkBatch.Reduction.prepare f))

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  unfold prepare CNF.Satisfiable
  simp only [layout_exact,clean_exact]
  exact OrientedLinkBatch.Reduction.prepare_sat f

def run (f : CNF Nat) : Option Bool :=
  if ChainMatching.reject (prepare f) then some false else OrientedLinkBatch.Reduction.run f

theorem run_exact {f : CNF Nat} {b : Bool} (found : run f = some b) : b = true ↔ f.Satisfiable := by
  cases hit : ChainMatching.reject (prepare f)
  · exact OrientedLinkBatch.Reduction.run_exact (by simpa [run,hit] using found)
  · have bad : ¬ f.Satisfiable := fun model => reject_sound hit ((prepare_sat f).mpr model)
    have eq : b = false := (Option.some.inj (by simpa [run,hit] using found)).symm
    simp [eq,bad]

end CanonicalResidual.ChainMatching.Layout

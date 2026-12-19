import ResidualNeighborhoodFreeBatch
import AffineConditionalSyndromeMatchedFibreNative

/-! A clause can use a distinct internal name when each sign of a name has at most one owner. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence

open Cslib.Logic.PL
open OneTerminalBatch (Free)
open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (matched matched_exact)

set_option maxHeartbeats 850000

abbrev Row := Clause Nat

def eligible (f : CNF Nat) (v : Nat) : Bool :=
  (AutarkyProfile.occurrences f (v,false) == 1) && (AutarkyProfile.occurrences f (v,true) == 1)

def inside (f : CNF Nat) : Names := f.distinctVars.filter (eligible f)
def restricted (ns : Names) (r : Clause Nat) : Clause Nat := r.filter (fun l => ns.contains l.1)
def board (f : CNF Nat) (ns : Names) : CNF Nat := f.dedup.map (restricted ns)

def ConsistentOwners (f : CNF Nat) (ns : Names) : Prop :=
  ∀ l : Literal Nat, l.1 ∈ ns → ∀ r ∈ f,∀ s ∈ f,l ∈ r → l ∈ s → r = s

theorem matching_lift {f : CNF Nat} {ns : Names} (yes : matched (board f ns) = true) (a : Nat → Bool) :
    ∃ b : Nat → Bool,(∀ v ∉ ns,b v = a v) ∧
      ∀ r ∈ f,∃ l ∈ r,l.1 ∈ ns ∧ b l.1 = l.2 := by
  classical
  obtain ⟨m,injective,onBoard⟩ := (matched_exact (board f ns)).mp yes
  let rs := f.dedup
  have len : (board f ns).length = rs.length := List.length_map _
  let embed (i : Fin rs.length) := i.cast len.symm
  have promised (i : Fin rs.length) : ∃ l ∈ rs[i.val],l.1 ∈ ns ∧ l.1 = m (embed i) := by
    have h := onBoard (embed i)
    change m (embed i) ∈ ((rs.map (restricted ns))[i.val]).map Prod.fst at h
    rw [List.getElem_map] at h
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp h
    obtain ⟨used,inside⟩ := List.mem_filter.mp hl
    exact ⟨l,used,List.contains_iff_mem.mp inside,eq⟩
  choose pick onRow internal names using promised
  let b (v : Nat) := if h : ∃ i : Fin rs.length,(pick i).1 = v then (pick (Classical.choose h)).2 else a v
  refine ⟨b,?_,?_⟩
  · intro v outside
    have no : ¬ ∃ i : Fin rs.length,(pick i).1 = v := fun ⟨i,eq⟩ => outside (eq ▸ internal i)
    simp [b,no]
  · intro r hr
    obtain ⟨k,read⟩ := List.mem_iff_getElem?.mp (List.mem_dedup.mpr hr)
    obtain ⟨bound,same⟩ := List.getElem?_eq_some_iff.mp read
    let i : Fin rs.length := ⟨k,bound⟩
    refine ⟨pick i,same ▸ onRow i,internal i,?_⟩
    have hit : ∃ j : Fin rs.length,(pick j).1 = (pick i).1 := ⟨i,rfl⟩
    change (if h : ∃ j : Fin rs.length,(pick j).1 = (pick i).1 then (pick (Classical.choose h)).2
      else a (pick i).1) = (pick i).2
    rw [dite_eq_left hit]
    have chooseName : m (embed (Classical.choose hit)) = m (embed i) :=
      (names (Classical.choose hit)).symm.trans ((Classical.choose_spec hit).trans (names i))
    have eq := injective chooseName
    exact congrArg (fun j => (pick j).2) (Fin.ext (congrArg (fun j : Fin (board f ns).length => j.val) eq))

theorem matching_of_internal_model {f : CNF Nat} {ns : Names} {b : Nat → Bool}
    (owners : ConsistentOwners f ns)
    (model : ∀ r ∈ f,∃ l ∈ r,l.1 ∈ ns ∧ b l.1 = l.2) : matched (board f ns) = true := by
  classical
  apply (matched_exact _).mpr
  let rs := f.dedup
  have len : (board f ns).length = rs.length := List.length_map _
  let iOf (i : Fin (board f ns).length) := i.cast len
  have promised (i : Fin (board f ns).length) :
      ∃ l ∈ rs[(iOf i).val],l.1 ∈ ns ∧ b l.1 = l.2 := by
    exact model _ (List.mem_dedup.mp (List.getElem_mem (iOf i).isLt))
  choose pick onRow included truth using promised
  refine ⟨fun i => (pick i).1,?_,?_⟩
  · intro i j eq
    have signs : (pick i).2 = (pick j).2 := (truth i).symm.trans ((congrArg b eq).trans (truth j))
    have same : pick i = pick j := Prod.ext eq signs
    have rowI := List.mem_dedup.mp (List.getElem_mem (iOf i).isLt)
    have rowJ := List.mem_dedup.mp (List.getElem_mem (iOf j).isLt)
    have eqRow := owners (pick i) (included i) _ rowI _ rowJ (onRow i) (same.symm ▸ onRow j)
    have nd : rs.Nodup := List.nodup_dedup _
    have co := (List.nodup_iff_injective_get.mp nd) (show rs.get (iOf i) = rs.get (iOf j) from eqRow)
    exact Fin.ext (congrArg (fun k : Fin rs.length => k.val) co)
  · intro i
    change (pick i).1 ∈ ((rs.map (restricted ns))[i.val]).map Prod.fst
    rw [List.getElem_map]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨onRow i,List.contains_iff_mem.mpr (included i)⟩)

theorem inside_eligible {f : CNF Nat} {v : Nat} (used : v ∈ inside f) (bit : Bool) :
    AutarkyProfile.occurrences f (v,bit) = 1 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp used).2
  cases bit
  · exact beq_iff_eq.mp a
  · exact beq_iff_eq.mp b

theorem occurrence_unique {f : CNF Nat} {l : Literal Nat} (one : AutarkyProfile.occurrences f l = 1)
    {r s : Row} (hr : r ∈ f) (hs : s ∈ f) (hasR : l ∈ r) (hasS : l ∈ s) : r = s := by
  let found := f.filter (fun r => r.contains l)
  have count : found.length = 1 := one
  obtain ⟨row,eq⟩ := List.length_eq_one_iff.mp count
  have a : r ∈ found := List.mem_filter.mpr ⟨hr,List.contains_iff_mem.mpr hasR⟩
  have b : s ∈ found := List.mem_filter.mpr ⟨hs,List.contains_iff_mem.mpr hasS⟩
  rw [eq] at a b
  exact (List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm

theorem owners_of_subset {f g : CNF Nat} (sub : g ⊆ f) : ConsistentOwners g (inside f) := by
  intro l hl r hr s hs a b
  exact occurrence_unique (inside_eligible hl l.2) (sub hr) (sub hs) a b

def leavesUnsatisfied (ns : Names) (a : Nat → Bool) (r : Clause Nat) : Bool :=
  !(r.any (fun l => !ns.contains l.1 && (a l.1 == l.2)))

def pending (f : CNF Nat) (ns : Names) (a : Nat → Bool) : CNF Nat :=
  (localRows f ns).filter (leavesUnsatisfied ns a)

theorem exterior_matching_exact {f : CNF Nat} (a : Nat → Bool) :
    matched (board (pending f (inside f) a) (inside f)) = true ↔
    ∃ b : Nat → Bool,(∀ v ∉ inside f,b v = a v) ∧ (localRows f (inside f)).eval b = true := by
  let ns := inside f
  have exterior (r : Row) : leavesUnsatisfied ns a r = false ↔
      ∃ l ∈ r,l.1 ∉ ns ∧ a l.1 = l.2 := by
    simp [leavesUnsatisfied,List.any_eq_true]
  constructor
  · intro yes
    obtain ⟨b,agrees,model⟩ := matching_lift yes a
    refine ⟨b,agrees,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    apply (Clause.eval_eq_true_iff ..).mpr
    cases hit : leavesUnsatisfied ns a r
    · obtain ⟨l,hl,away,eq⟩ := (exterior r).mp hit
      exact ⟨l,hl,(agrees _ away).trans eq⟩
    · obtain ⟨l,hl,_,eq⟩ := model r (List.mem_filter.mpr ⟨hr,hit⟩)
      exact ⟨l,hl,eq⟩
  · rintro ⟨b,agrees,model⟩
    apply matching_of_internal_model (b := b)
    · exact owners_of_subset (fun r hr => (mem_local.mp (List.mem_filter.mp hr).1).1)
    · intro r hr
      obtain ⟨present,notServed⟩ := List.mem_filter.mp hr
      have localSat := (CNF.eval_eq_true_iff ..).mp model r present
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp localSat
      refine ⟨l,hl,?_,value⟩
      by_contra no
      have outside := (exterior r).mpr ⟨l,hl,no,(agrees _ no).symm.trans value⟩
      rw [outside] at notServed
      contradiction

def exteriorCheck (f : CNF Nat) (trueNames : Names) : Bool :=
  matched (board (pending f (inside f) trueNames.contains) (inside f))

theorem exteriorCheck_exact (f : CNF Nat) (trueNames : Names) :
    exteriorCheck f trueNames = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ inside f,b v = trueNames.contains v) ∧ (localRows f (inside f)).eval b = true :=
  exterior_matching_exact trueNames.contains

def checkOn (f : CNF Nat) (ns : Names) : Bool := matched (board (localRows f ns) ns)
def check (f : CNF Nat) : Bool := checkOn f (inside f)

def removed (f : CNF Nat) : Names :=
  let ns := inside f
  if checkOn f ns then ns else []
def run (f : CNF Nat) : CNF Nat := outsideRows f (removed f)

theorem check_free {f : CNF Nat} (yes : check f = true) : Free f (inside f) := by
  intro a
  obtain ⟨b,agree,model⟩ := matching_lift yes a
  refine ⟨b,agree,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨l,hl,_,truth⟩ := model r hr
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,truth⟩

theorem run_exact (f : CNF Nat) (a : Nat → Bool) : (run f).eval a = true ↔
    ∃ b : Nat → Bool,(∀ v ∉ removed f,b v = a v) ∧ f.eval b = true := by
  have safe : Free f (removed f) := by
    by_cases yes : check f = true
    · have h := check_free yes
      change checkOn f (inside f) = true at yes
      simpa [removed,yes] using h
    · have noChange : Free f [] := by
        intro valuation
        refine ⟨valuation,fun _ _ => rfl,(CNF.eval_eq_true_iff ..).mpr ?_⟩
        intro r hr
        obtain ⟨_,_,_,absurd⟩ := mem_local.mp hr
        exact (List.not_mem_nil absurd).elim
      change checkOn f (inside f) ≠ true at yes
      simpa [removed,yes] using noChange
  exact OneTerminalBatch.erase_exact safe a

theorem run_sat (f : CNF Nat) : (run f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,yes⟩ := (run_exact f a).mp h
    exact ⟨b,yes⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(run_exact f a).mpr ⟨a,fun _ _ => rfl,h⟩⟩

end CanonicalResidual.TwoTerminal.SignedIncidence

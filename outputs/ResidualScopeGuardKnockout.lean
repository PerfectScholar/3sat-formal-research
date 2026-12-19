import ResidualScopeGuardComparableNative

/-! Recover at most two minimal guard conflicts from simultaneous deletions. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardKnockout

open Cslib.Logic.PL Cslib.Complexity
open GuardComponents (Block Query keys guards)
open GuardComparable (narrow)

abbrev Pair := Clause Nat × Clause Nat
abbrev Probe := Pair × Bool
abbrev Conflicts := List (CNF Nat)

def good (b : Block) (s : CNF Nat) : Bool := TwoSAT.solve (guards b s)

def cut (ks : CNF Nat) (a c : Clause Nat) : CNF Nat :=
  ks.filter fun k => (k != a) && (k != c)

def records (b : Block) (ks : CNF Nat) : List Probe :=
  ks.flatMap fun a => ks.map fun c => ((a,c),good b (cut ks a c))

def hit (rs : List Probe) (a c : Clause Nat) : Bool := rs.contains ((a,c),true)

def forced (ks : CNF Nat) (rs : List Probe) : CNF Nat := ks.filter fun k => hit rs k k

def around (ks : CNF Nat) (rs : List Probe) (a : Clause Nat) : CNF Nat :=
  ks.filter fun k => hit rs k k || hit rs k a

def crosses (rs : List Probe) (p : Probe) : Bool :=
  p.2 && !(hit rs p.1.1 p.1.1) && !(hit rs p.1.2 p.1.2)

def checkPair (b : Block) (rs : List Probe) (a c : CNF Nat) : Bool :=
  !(good b a) && !(good b c) && a.all (fun p => c.all (hit rs p))

def recover (b : Block) (ks : CNF Nat) (rs : List Probe) (p : Probe) : Option Conflicts :=
  let a := around ks rs p.1.2
  let c := around ks rs p.1.1
  if checkPair b rs a c then some [a,c] else none

def finish (b : Block) (ks : CNF Nat) (rs : List Probe) : Option Conflicts :=
  let must := forced ks rs
  if good b must then (rs.find? (crosses rs)).elim none (recover b ks rs)
  else some [must]

def classify (b : Block) : Option Conflicts :=
  if narrow b then
    let ks := keys b
    if good b ks then some [] else finish b ks (records b ks)
  else none

def Exact (b : Block) (ks : CNF Nat) (cs : Conflicts) : Prop :=
  ∀ s ⊆ ks, good b s = false ↔ ∃ c ∈ cs, c ⊆ s

theorem cut_mem {ks : CNF Nat} {a c k : Clause Nat} :
    k ∈ cut ks a c ↔ k ∈ ks ∧ k ≠ a ∧ k ≠ c := by
  simp [cut]

theorem hit_exact (b : Block) (ks : CNF Nat) (a c : Clause Nat) :
    hit (records b ks) a c = true ↔ a ∈ ks ∧ c ∈ ks ∧ good b (cut ks a c) = true := by
  constructor
  · intro yes
    have listed := List.contains_iff_mem.mp yes
    obtain ⟨p,hp,rest⟩ := List.mem_flatMap.mp listed
    obtain ⟨q,hq,found⟩ := List.mem_map.mp rest
    obtain ⟨key,bit⟩ := Prod.mk.inj found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj key
    exact ⟨hp,hq,bit⟩
  · rintro ⟨hp,hq,yes⟩
    exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨a,hp,List.mem_map.mpr ⟨c,hq,by simp [yes]⟩⟩)

theorem good_exact {b : Block} (short : narrow b = true) (s : CNF Nat) :
    good b s = true ↔ (guards b s).Satisfiable := by
  apply (TwoSAT.solve_eq_true_iff_mem _).trans
  apply and_iff_right
  intro r listed
  obtain ⟨p,seen,rfl⟩ := List.mem_map.mp listed
  exact (GuardGroups.guardNarrow_exact _).mp short _ (List.mem_map_of_mem (List.mem_filter.mp seen).1)

theorem good_down {b : Block} (short : narrow b = true) {s t : CNF Nat} (hs : s ⊆ t) :
    good b t = true → good b s = true := by
  intro yes
  obtain ⟨a,model⟩ := (good_exact short t).mp yes
  apply (good_exact short s).mpr
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r listed => ?_⟩
  apply (CNF.eval_eq_true_iff ..).mp model r
  obtain ⟨p,keep,rfl⟩ := List.mem_map.mp listed
  obtain ⟨used,active⟩ := List.mem_filter.mp keep
  have choose : p.1.isEmpty = true ∨ p.1 ∈ s := by simpa using active
  exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨used,by simpa using choose.imp id (fun h => hs h)⟩,rfl⟩

private theorem no_or_good {b : Block} {ks s : CNF Nat} (short : narrow b = true)
    (sub : s ⊆ ks) {a c : Clause Nat} (outsideA : a ∉ s) (outsideC : c ∉ s)
    (safe : hit (records b ks) a c = true) : good b s = true := by
  have keep : s ⊆ cut ks a c := fun k seen => cut_mem.mpr ⟨sub seen,
    fun same => outsideA (same ▸ seen),fun same => outsideC (same ▸ seen)⟩
  exact good_down short keep ((hit_exact b ks a c).mp safe).2.2

theorem forced_in_conflict {b : Block} {ks s : CNF Nat} (short : narrow b = true)
    (sub : s ⊆ ks) (bad : good b s = false) : forced ks (records b ks) ⊆ s := by
  intro k found
  by_contra no
  have yes := no_or_good short sub no no (List.mem_filter.mp found).2
  simp [bad] at yes

theorem pair_exact {b : Block} {ks a c : CNF Nat} (short : narrow b = true)
    (pass : checkPair b (records b ks) a c = true) : Exact b ks [a,c] := by
  have data : (good b a = false ∧ good b c = false) ∧
      ∀ p ∈ a, ∀ q ∈ c, hit (records b ks) p q = true := by
    simpa only [checkPair,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] using pass
  intro s sub
  constructor
  · intro bad
    by_cases first : a ⊆ s
    · exact ⟨a,by simp,first⟩
    · by_cases second : c ⊆ s
      · exact ⟨c,by simp,second⟩
      · classical
        have outA : ∃ p ∈ a, p ∉ s := by by_contra! no; exact first no
        have outC : ∃ q ∈ c, q ∉ s := by by_contra! no; exact second no
        obtain ⟨p,pa,ps⟩ := outA
        obtain ⟨q,qc,qs⟩ := outC
        have yes := no_or_good short sub ps qs (data.2 p pa q qc)
        simp [bad] at yes
  · rintro ⟨w,listed,contained⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl
    · exact Bool.eq_false_of_not_eq_true (fun yes => by
        have against := good_down short contained yes
        simp [data.1.1] at against)
    · exact Bool.eq_false_of_not_eq_true (fun yes => by
        have against := good_down short contained yes
        simp [data.1.2] at against)

theorem classify_exact {b : Block} {cs : Conflicts} (found : classify b = some cs) : Exact b (keys b) cs := by
  by_cases short : narrow b = true
  · let ks := keys b
    let rs := records b ks
    by_cases every : good b ks = true
    · have eq : cs = [] := by simpa [classify,short,ks,every] using found.symm
      subst cs
      intro s sub
      simp [good_down short sub every]
    · have h : finish b ks rs = some cs := by simpa [classify,short,every,ks,rs] using found
      let i := forced ks rs
      cases cutOK : good b i with
      | false =>
        have eq : [i] = cs := by simpa [finish,i,cutOK] using h
        rw [← eq]
        intro s sub
        simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left]
        refine ⟨forced_in_conflict short sub,fun keep => Bool.eq_false_of_not_eq_true (fun yes => ?_)⟩
        have against := good_down short keep yes
        simp [cutOK] at against
      | true =>
        have got : (rs.find? (crosses rs)).elim none (recover b ks rs) = some cs :=
          by simpa [finish,i,cutOK] using h
        cases atCross : rs.find? (crosses rs) with
        | none => simp [atCross] at got
        | some p =>
          let a := around ks rs p.1.2
          let c := around ks rs p.1.1
          by_cases accepted : checkPair b rs a c = true
          · have eq : [a,c] = cs := by simpa [recover,atCross,a,c,accepted] using got
            rw [← eq]
            exact pair_exact short accepted
          · simp [recover,atCross,a,c,accepted] at got
  · simp [classify,short] at found

end CanonicalResidual.PinSummary.ExteriorScope.GuardKnockout

import ResidualNonGrowingPivotModeInterfaces
import ResidualNonGrowingPivotPairModesRaw

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces

open Cslib.Logic.PL Cslib.Complexity
open TwoShared (arm)

set_option maxHeartbeats 1500000

def edgeNames (e : Edge) : List Nat :=
  [e.1.1.1,e.1.2.1,e.2.1.1,e.2.2.1]

def names (g : Bank) : List Nat := (g.flatMap edgeNames).dedup

def exported (gs : List Bank) (g : Bank) : List Nat :=
  (names g).filter fun n => gs.any fun q => q != g && (names q).contains n

theorem exported_exact {gs : List Bank} {g : Bank} {n : Nat} : n ∈ exported gs g ↔
    n ∈ names g ∧ ∃ q ∈ gs, q ≠ g ∧ n ∈ names q := by
  simp [exported,List.any_eq_true]

private theorem once {gs : List Bank} {g q : Bank} {n : Nat} (gIn : g ∈ gs)
    (seen : n ∈ names g) (inside : n ∈ names q) (privateQ : n ∉ exported gs q) : g = q := by
  by_contra different
  exact privateQ (exported_exact.mpr ⟨inside,g,gIn,different,seen⟩)

private theorem encode_agrees {g : Bank} {a b : Nat → Bool}
    (agree : ∀ n ∈ names g, a n = b n) (sat : (encode g).eval a = true) :
    (encode g).eval b = true := by
  apply (encode_exact g b).mpr
  intro e used
  have hasName (v : Nat) (hv : v ∈ edgeNames e) : a v = b v :=
    agree v (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨e,used,hv⟩))
  have h := (encode_exact g a).mp sat e used
  rw [arm,packet_count] at h ⊢
  unfold Literal.eval at h ⊢
  rw [hasName e.1.1.1 (by simp [edgeNames]),hasName e.1.2.1 (by simp [edgeNames]),
    hasName e.2.1.1 (by simp [edgeNames]),hasName e.2.2.1 (by simp [edgeNames])] at h
  exact h

theorem assemble {gs : List Bank} {a : Nat → Bool}
    (models : ∀ g ∈ gs, ∃ w : Nat → Bool, Phase g w ∧ (∀ v ∈ exported gs g,w v = a v)) :
    ∃ c : Nat → Bool,∀ g ∈ gs,(encode g).eval c = true := by
  classical
  have available (g : Bank) : ∃ w : Nat → Bool,
      g ∈ gs → Phase g w ∧ ∀ v ∈ exported gs g,w v = a v := by
    by_cases here : g ∈ gs
    · obtain ⟨w,ok,agree⟩ := models g here
      exact ⟨w,fun _ => ⟨ok,agree⟩⟩
    · exact ⟨a,fun bad => (here bad).elim⟩
  choose w good using available
  let owner (v : Nat) := ∃ g ∈ gs,v ∈ names g ∧ v ∉ exported gs g
  let c (v : Nat) := if h : owner v then w h.choose v else a v
  refine ⟨c,?_⟩
  intro g hg
  apply encode_agrees ?_ (good g hg).1.1
  intro v hv
  by_cases shared : v ∈ exported gs g
  · have unowned : ¬ owner v := by
      rintro ⟨q,_,qIn,qPriv⟩
      have same := once hg hv qIn qPriv
      exact qPriv (same ▸ shared)
    exact ((good g hg).2 v shared).trans (by simp [c,unowned])
  · have ownerHere : owner v := ⟨g,hg,hv,shared⟩
    have same := once hg hv ownerHere.choose_spec.2.1 ownerHere.choose_spec.2.2
    simp [c,ownerHere,← same]

abbrev Ported := Bank × List Nat

def interfaces (b : Bank) : List Ported :=
  let gs := regions b
  gs.map fun g => (g,exported gs g)

def narrow (pieces : List Ported) : Bool := pieces.all fun p => p.2.length ≤ 2

def board (pieces : List Ported) : XORSAT.System :=
  pieces.flatMap fun p => summarize p.1 p.2

theorem board_exact {b : Bank} (fits : narrow (interfaces b) = true) :
    XORSAT.Satisfiable (board (interfaces b)) ↔ (encode b).Satisfiable := by
  have localWidth (g : Bank) (hg : g ∈ regions b) : (exported (regions b) g).length ≤ 2 := by
    have q : (g,exported (regions b) g) ∈ interfaces b := List.mem_map.mpr ⟨g,hg,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp fits _ q)
  have localRows (a : Nat → Bool) : (board (interfaces b)).Holds a ↔
      ∀ g ∈ regions b,(summarize g (exported (regions b) g)).Holds a := by
    simp only [board,AffineSystem.Holds,List.forall_mem_flatMap,interfaces,List.forall_mem_map]
  constructor
  · rintro ⟨a,accepted⟩
    have one (g : Bank) (hg : g ∈ regions b) :
        ∃ w : Nat → Bool,Phase g w ∧ (∀ v ∈ exported (regions b) g,w v = a v) :=
      (summary_extension g _ (localWidth g hg) a).mp ((localRows a).mp accepted g hg)
    obtain ⟨c,hc⟩ := assemble one
    refine ⟨c,(encode_exact ..).mpr ?_⟩
    intro e he
    obtain ⟨g,hg,placed⟩ := region_covers he
    exact (encode_exact ..).mp (hc g hg) e placed
  · rintro ⟨a,model⟩
    refine ⟨a,(localRows a).mpr ?_⟩
    intro g hg
    exact (summary_extension g _ (localWidth g hg) a).mpr
      ⟨a,region_phase hg model,fun _ _ => rfl⟩

def finishBank (b : Bank) (pieces : List Ported) : Option Bool :=
  if narrow pieces then some (XORSAT.solve (board pieces)) else PairModes.solve b

def solve (b : Bank) : Option Bool := finishBank b (interfaces b)

theorem solve_narrow {b : Bank} (fits : narrow (interfaces b) = true) :
    solve b = some (XORSAT.solve (board (interfaces b))) := by simp [solve,finishBank,fits]

theorem solve_exact {b : Bank} {value : Bool} (h : solve b = some value) :
    value = true ↔ (encode b).Satisfiable := by
  by_cases fits : narrow (interfaces b) = true
  · have answer := Option.some.inj ((solve_narrow fits).symm.trans h)
    rw [← answer,XORSAT.solve_eq_true_iff]
    exact board_exact fits
  · have verdict : PairModes.solve b = some value := by simpa [solve,finishBank,fits] using h
    exact PairModes.solve_exact verdict

def finishCNF (f : CNF Nat) (b : Bank) : Option Bool :=
  (solve b).elim none fun v =>
    if v then if covered (encode b) f then some true else none else some false

def attemptCNF (f : CNF Nat) : Option Bool := finishCNF f (extract f)

attribute [local irreducible] solve extract encode in
theorem attemptCNF_exact {f : CNF Nat} {v : Bool} (h : attemptCNF f = some v) :
    v = true ↔ f.Satisfiable := by
  unfold attemptCNF finishCNF at h
  cases found : solve (extract f) with
  | none => rw [found,Option.elim_none] at h; cases h
  | some ans =>
    rw [found,Option.elim_some] at h
    cases ans with
    | false =>
      have verdictEq : v = false := (Option.some.inj (show some false = some v from h)).symm
      rw [verdictEq]
      constructor
      · intro absent
        exact Bool.noConfusion absent
      · rintro ⟨a,mod⟩
        exact (solve_exact found).mpr ⟨a,extract_sound f mod⟩
    | true =>
      by_cases cover : covered (encode (extract f)) f = true
      · have returned : some true = some v := by simpa only [cover,ite_true] using h
        rw [← Option.some.inj returned]
        constructor
        · intro _
          obtain ⟨a,mod⟩ := (solve_exact found).mp rfl
          exact ⟨a,covered_exact cover mod⟩
        · intro _
          rfl
      · have impossible : (none : Option Bool) = some v := by
          simpa only [cover,Bool.false_eq_true,ite_true,ite_false] using h
        cases impossible

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces

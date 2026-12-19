import ResidualTwoWideBinaryClosure

/-! Factor two-wide learning into a compatibility table, compatible choices
for each pair of wide clauses, and one live-literal set per denial. -/
namespace CanonicalResidual.TwoWideBinaryClosure.Cached

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle Rows read recordRows)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoClauseConsequences (denial learns blockedPartners available compatiblePair)

set_option maxHeartbeats 1750000
set_option maxRecDepth 14500

abbrev Lit := Literal Nat
abbrev Support := Lit × Lit
abbrev Family := List Support
abbrev Families := List Family
abbrev Cache := (Bool × Rows) × Clause Nat × Families

def letters (wide : CNF Nat) : Clause Nat := wide.flatten.dedup

def allNames (wide deck : CNF Nat) : Clause Nat :=
  (letters wide ++ deck.flatten.map Std.Sat.Literal.negate).dedup

def matrix (o : Oracle) (names : Clause Nat) : Rows :=
  recordRows names fun l => names.filter (ProjectedPins.Shared.compatible o l)

def compatible (matrix : Rows) (l r : Lit) : Bool := (read matrix l).contains r

theorem compatible_exact {o : Oracle} {names : Clause Nat} {l r : Lit}
    (hl : l ∈ names) (hr : r ∈ names) :
    compatible (matrix o names) l r = ProjectedPins.Shared.compatible o l r := by
  rw [compatible,matrix,GuardImplicationTable.read_records,ite_eq_left hl,Bool.eq_iff_iff,
    List.contains_iff_mem,List.mem_filter]
  simp [hr]

def pairs (t : Rows) (r s : Clause Nat) : Family :=
  r.flatMap fun l =>
    let partners := read t l
    (s.filter partners.contains).map fun m => (l,m)

def families (t : Rows) (wide : CNF Nat) : Families :=
  (wide.flatMap fun r => wide.map (pairs t r)).dedup

def compile (o : Oracle) (wide deck : CNF Nat) : Cache :=
  let t := matrix o (allNames wide deck)
  ((o.1,t),letters wide,families t wide)

def checkPins (d : Bool × Rows) (pins : Clause Nat) : Bool :=
  !d.1 && pins.all (fun l => let partners := read d.2 l; pins.all partners.contains)

def survives (t : Rows) (pins : Clause Nat) (l : Lit) : Bool :=
  let partners := read t l
  partners.contains l && pins.all partners.contains

def live (t : Rows) (alphabet pins : Clause Nat) : Clause Nat :=
  alphabet.filter (survives t pins)

def admits (openLits : Clause Nat) (family : Family) : Bool :=
  family.any fun e => openLits.contains e.1 && openLits.contains e.2

def report (k : Cache) (q : Clause Nat) : Bool :=
  let pins := denial q
  checkPins k.1 pins &&
    let openLits := live k.1.2 k.2.1 pins
    k.2.2.any fun family => !admits openLits family

private theorem all_eq_on {xs : List α} {p q : α → Bool}
    (agree : ∀ a ∈ xs,p a = q a) : xs.all p = xs.all q := by
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  exact forall_congr' fun a => imp_congr_right fun h => by rw [agree a h]

theorem checkPins_eq {o : Oracle} {names pins : Clause Nat} (scope : pins ⊆ names) :
    checkPins (o.1,matrix o names) pins = ProjectedPins.Shared.check o pins := by
  have tail : (pins.all fun l => pins.all (compatible (matrix o names) l)) =
      (pins.all fun l => pins.all (ProjectedPins.Shared.compatible o l)) := by
    apply all_eq_on
    intro l hl
    apply all_eq_on
    intro r hr
    exact compatible_exact (scope hl) (scope hr)
  exact congrArg (fun b => !o.1 && b) tail

theorem survives_eq {o : Oracle} {names pins : Clause Nat} {l : Lit}
    (scope : pins ⊆ names) (hl : l ∈ names) :
    survives (matrix o names) pins l = ProjectedPins.Shared.extend o l pins := by
  have tail : pins.all (compatible (matrix o names) l) = pins.all (ProjectedPins.Shared.compatible o l) := by
    apply all_eq_on
    intro r hr
    exact compatible_exact hl (scope hr)
  change (compatible (matrix o names) l l && pins.all (compatible (matrix o names) l)) = _
  rw [compatible_exact hl hl,tail]
  rfl

theorem letters_mem {wide : CNF Nat} {l : Lit} :
    l ∈ letters wide ↔ ∃ r ∈ wide,l ∈ r := by
  simp only [letters,List.mem_dedup,List.mem_flatten]

theorem letters_universe (wide deck : CNF Nat) : letters wide ⊆ allNames wide deck :=
  fun _ h => List.mem_dedup.mpr (List.mem_append_left _ h)

theorem pins_universe {wide deck : CNF Nat} {q : Clause Nat} (offered : q ∈ deck) :
    denial q ⊆ allNames wide deck := by
  intro l used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  exact List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map_of_mem
    (List.mem_flatten.mpr ⟨q,offered,hr⟩)))

theorem live_mem {o : Oracle} {wide deck : CNF Nat} {q : Clause Nat} (offered : q ∈ deck) {l : Lit} :
    l ∈ live (matrix o (allNames wide deck)) (letters wide) (denial q) ↔
      l ∈ letters wide ∧ ProjectedPins.Shared.extend o l (denial q) = true := by
  rw [live,List.mem_filter]
  exact and_congr_right (fun seen => by
    rw [survives_eq (pins_universe offered) (letters_universe wide deck seen)])

theorem pair_mem {t : Rows} {r s : Clause Nat} {e : Support} :
    e ∈ pairs t r s ↔ e.1 ∈ r ∧ e.2 ∈ s ∧ compatible t e.1 e.2 = true := by
  rcases e with ⟨l,m⟩
  constructor
  · intro h
    obtain ⟨v,hv,placed⟩ := List.mem_flatMap.mp h
    obtain ⟨w,allowed,eq⟩ := List.mem_map.mp placed
    have found := List.mem_filter.mp allowed
    rcases Prod.mk.inj eq with ⟨rfl,rfl⟩
    exact ⟨hv,found.1,found.2⟩
  · rintro ⟨hl,hm,test⟩
    exact List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨hm,test⟩,rfl⟩⟩

theorem family_mem {t : Rows} {wide : CNF Nat} {g : Family} :
    g ∈ families t wide ↔ ∃ r ∈ wide,∃ s ∈ wide,g = pairs t r s := by
  simp only [families,List.mem_dedup,List.mem_flatMap,List.mem_map,eq_comm]

theorem families_length (t : Rows) (wide : CNF Nat) : (families t wide).length ≤ wide.length^2 := by
  refine (List.dedup_sublist _).length_le.trans_eq ?_
  simp [List.length_flatMap,pow_two]

theorem admits_eq {o : Oracle} {wide deck : CNF Nat} {q r s : Clause Nat}
    (offered : q ∈ deck) (hr : r ∈ wide) (hs : s ∈ wide) :
    admits (live (matrix o (allNames wide deck)) (letters wide) (denial q))
        (pairs (matrix o (allNames wide deck)) r s) =
      compatiblePair o (available o (denial q) r) (available o (denial q) s) := by
  rw [Bool.eq_iff_iff]
  simp only [admits,compatiblePair,List.any_eq_true,available,List.mem_filter,
    Bool.and_eq_true,List.contains_iff_mem,pair_mem,live_mem offered]
  have forR {l : Lit} (found : l ∈ r) : l ∈ letters wide := letters_mem.mpr ⟨r,hr,found⟩
  have forS {l : Lit} (found : l ∈ s) : l ∈ letters wide := letters_mem.mpr ⟨s,hs,found⟩
  constructor
  · rintro ⟨⟨l,m⟩,⟨hl,hm,ok⟩,⟨_,outL⟩,⟨_,outM⟩⟩
    have eq := compatible_exact (o := o) (letters_universe wide deck (forR hl)) (letters_universe wide deck (forS hm))
    exact ⟨l,⟨hl,outL⟩,m,⟨hm,outM⟩,eq ▸ ok⟩
  · rintro ⟨l,⟨hl,outL⟩,m,⟨hm,outM⟩,ok⟩
    have eq := compatible_exact (o := o) (letters_universe wide deck (forR hl)) (letters_universe wide deck (forS hm))
    exact ⟨(l,m),⟨hl,hm,eq.symm ▸ ok⟩,⟨forR hl,outL⟩,⟨forS hm,outM⟩⟩

theorem report_eq {o : Oracle} {wide deck : CNF Nat} {q : Clause Nat} (offered : q ∈ deck) :
    report (compile o wide deck) q = learns o wide q := by
  unfold report compile learns
  dsimp only
  rw [checkPins_eq (pins_universe offered)]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [blockedPartners,List.any_eq_true,family_mem]
  constructor
  · rintro ⟨g,⟨r,hr,s,hs,rfl⟩,bad⟩
    rw [admits_eq offered hr hs] at bad
    exact ⟨available o (denial q) r,List.mem_map_of_mem hr,available o (denial q) s,List.mem_map_of_mem hs,bad⟩
  · rintro ⟨r,hr,s,hs,bad⟩
    obtain ⟨origR,usedR,rfl⟩ := List.mem_map.mp hr
    obtain ⟨origS,usedS,rfl⟩ := List.mem_map.mp hs
    exact ⟨_,⟨origR,usedR,origS,usedS,rfl⟩,by rwa [admits_eq offered usedR usedS]⟩

/-- Each of the u outer table rows performs one full u-literal scan. -/
def compatibilityChecks (names : Clause Nat) : Nat := (names.map (fun _ => names.length)).sum

theorem compatibilityChecks_count (names : Clause Nat) :
    compatibilityChecks names = names.length^2 := by
  simp [compatibilityChecks,pow_two]

theorem universe_scope (f : CNF Nat) :
    allNames (TwoClauseConsequences.wideRows f) (TwoClauseConsequences.candidates f) ⊆ GuardImplicationTable.vertices f := by
  intro l h
  rcases List.mem_append.mp (List.mem_dedup.mp h) with fromWide | fromDeck
  · obtain ⟨r,used,inRow⟩ := letters_mem.mp fromWide
    exact (GuardImplicationTable.vertices_mem f l).mpr
      (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp used).1,l.2,inRow⟩)
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp fromDeck
    obtain ⟨r,used,inRow⟩ := List.mem_flatten.mp hm
    exact (GuardImplicationTable.vertices_mem f m.negate).mpr ((TwoClauseConsequences.candidates_exact.mp used).2 m inRow)

theorem raw_compatibilityChecks_bound (f : CNF Nat) :
    compatibilityChecks (allNames (TwoClauseConsequences.wideRows f) (TwoClauseConsequences.candidates f)) ≤
      (f.numVars + f.numVars)^2 := by
  rw [compatibilityChecks_count,← GuardImplicationTable.vertices_size]
  exact Nat.pow_le_pow_left (List.Nodup.length_le_of_subset (List.nodup_dedup _) (universe_scope f)) 2

def step (p : Problem) (learned : CNF Nat) : CNF Nat :=
  let o := GuardImplicationTable.build (frame p learned)
  if o.1 then p.2.2.filter learned.contains else
    let data := compile o p.2.1 p.2.2
    p.2.2.filter fun q => learned.contains q || report data q

theorem step_eq (p : Problem) (learned : CNF Nat) :
    step p learned = TwoWideBinaryClosure.step p learned := by
  unfold step TwoWideBinaryClosure.step
  dsimp only
  split
  · rename_i dead
    have falseEvery (q : Clause Nat) :
        learns (GuardImplicationTable.build (frame p learned)) p.2.1 q = false := by
      simp [learns,ProjectedPins.Shared.check,dead]
    simp only [falseEvery,Bool.or_false]
  · apply List.filter_congr
    intro q inDeck
    rw [report_eq inDeck]

def tick (p : Problem) (w : Work) : Work :=
  if w.1 then w else let next := step p w.2; (next == w.2,next)

theorem tick_eq (p : Problem) (w : Work) :
    tick p w = TwoWideBinaryClosure.tick p w := by
  simp only [tick,TwoWideBinaryClosure.tick,step_eq]

theorem tick_valid {p : Problem} {w : Work} (h : Valid p w) : Valid p (tick p w) :=
  (tick_eq p w).symm ▸ (tick_spec h).1

def close (p : Problem) : CNF Nat := ((tick p)^[p.2.2.length] (false,[])).2

private theorem iterate_agrees (p : Problem) (i : Nat) :
    let w := (tick p)^[i] (false,[])
    Valid p w ∧ w = (TwoWideBinaryClosure.tick p)^[i] (false,[]) := by
  induction i with
  | zero => exact ⟨⟨List.nil_sublist _,by simp⟩,rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨tick_valid ih.1,(tick_eq p _).trans (congrArg (TwoWideBinaryClosure.tick p) ih.2)⟩

theorem close_eq (p : Problem) : close p = TwoWideBinaryClosure.close p :=
  congrArg Prod.snd (iterate_agrees p p.2.2.length).2

def tryClosed (k cap : Nat) (f : CNF Nat) : Option Bool :=
  let p := prepare f
  finish k cap p f (close p)

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (tryClosed k cap f).orElse fun _ => Prior.decideCNF k cap f

theorem decideCNF_eq (k cap : Nat) (f : CNF Nat) :
    decideCNF k cap f = TwoWideBinaryClosure.decideCNF k cap f := by
  simp only [decideCNF,tryClosed,close_eq,TwoWideBinaryClosure.decideCNF,TwoWideBinaryClosure.tryClosed]

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (h : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := TwoWideBinaryClosure.decideCNF_exact ((decideCNF_eq k cap f).symm.trans h)

end CanonicalResidual.TwoWideBinaryClosure.Cached

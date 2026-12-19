import ResidualColourPaletteBoundaryGateSupport

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Witness

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open Support (Bank Table Scope Setup Probe)

set_option maxRecDepth 6500
set_option maxHeartbeats 1450000

abbrev Selection := Clause Nat × CNF Nat
abbrev Trial := (Scope × Literal Nat) × Clause Nat

def rawNeighborhoods (q : Probe) : List (Clause Nat) :=
  let pool := Support.close q
  pool.map fun l => Support.liveNeighbors ((q.1.1,pool),l)

def neighborhoods (q : Probe) : List (Clause Nat) := (rawNeighborhoods q).dedup

def picks (q : Selection) : Clause Nat :=
  q.2.filterMap fun r => r.find? q.1.contains

def clique (q : Table × Clause Nat) : Bool :=
  q.2.all fun l =>
    let row := GuardImplicationTable.read q.1 l
    q.2.all row.contains

def certifies (q : Trial) : Bool :=
  let chosen := picks (q.2,q.1.1.2)
  (chosen.length == q.1.1.2.length) && clique (q.1.1.1,(q.1.2 :: chosen).dedup)

def confirms (q : Probe) : Bool :=
  (neighborhoods q).any fun n => certifies ((q.1.1,q.2),n)

def anySeed (s : Setup) : Bool := s.2.any fun p => confirms (s,p)

def runBank (b : Bank) : Option Bool :=
  if anySeed (Support.setup b.flatten) then some true else Support.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

theorem neighborhoods_length (q : Probe) : (neighborhoods q).length ≤ (Support.close q).length := by
  have bound := (List.dedup_sublist (rawNeighborhoods q)).length_le
  simpa [neighborhoods,rawNeighborhoods] using bound

theorem merge_exact (q : Probe) :
    confirms q = (rawNeighborhoods q).any (fun n => certifies ((q.1.1,q.2),n)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [confirms,List.any_eq_true,neighborhoods,List.mem_dedup]

theorem clique_exact (q : Table × Clause Nat) :
    clique q = true ↔ ∀ l ∈ q.2,∀ r ∈ q.2,Support.allowedPair q.1 l r = true := by
  simp only [clique,Support.allowedPair,List.all_eq_true]

private theorem picked_subset (q : Selection) : picks q ⊆ q.1 := by
  intro l hl
  obtain ⟨r,_,found⟩ := List.mem_filterMap.mp hl
  exact List.contains_iff_mem.mp (List.find?_some found)

private theorem picks_length (n : Clause Nat) (rows : CNF Nat) :
    (picks (n,rows)).length = rows.length ↔ ∀ r ∈ rows, ∃ l ∈ r,l ∈ n := by
  induction rows with
  | nil => simp [picks]
  | cons r rows ih =>
    cases h : r.find? n.contains with
    | none =>
      have pickRow : picks (n,r :: rows) = picks (n,rows) := by
        unfold picks
        rw [List.filterMap_cons,h]
      constructor
      · intro len
        have small := List.length_filterMap_le (fun c : Clause Nat => c.find? n.contains) rows
        have impossible : (picks (n,rows)).length = rows.length + 1 := by
          simpa only [pickRow,List.length_cons] using len
        exact False.elim (by change (picks (n,rows)).length ≤ rows.length at small; omega)
      · intro each
        obtain ⟨l,hl,active⟩ := each r List.mem_cons_self
        exact ((List.find?_eq_none.mp h) l hl (List.contains_iff_mem.mpr active)).elim
    | some l =>
      have pickRow : picks (n,r :: rows) = l :: picks (n,rows) := by
        unfold picks
        rw [List.filterMap_cons,h]
      have cover : ∃ p ∈ r,p ∈ n :=
        ⟨l,List.mem_of_find?_eq_some h,List.contains_iff_mem.mp (List.find?_some h)⟩
      rw [pickRow]
      constructor
      · intro len c hc
        rcases List.mem_cons.mp hc with rfl | tail
        · exact cover
        · exact ih.mp (Nat.add_right_cancel len) c tail
      · intro checks
        have tail := ih.mpr (fun c hc => checks c (List.mem_cons_of_mem _ hc))
        exact congrArg (· + 1) tail

theorem picks_cover {n : Clause Nat} {rows : CNF Nat} (full : (picks (n,rows)).length = rows.length)
    {r : Clause Nat} (seen : r ∈ rows) : ∃ l ∈ r, l ∈ picks (n,rows) := by
  obtain ⟨l,hl,live⟩ := (picks_length ..).mp full r seen
  cases h : r.find? n.contains with
  | none => exact ((List.find?_eq_none.mp h) l hl (List.contains_iff_mem.mpr live)).elim
  | some chosen =>
    exact ⟨chosen,List.mem_of_find?_eq_some h,List.mem_filterMap.mpr ⟨r,seen,h⟩⟩

private theorem extend_subset {b : CNF Nat} {xs ys : Clause Nat}
    (sub : xs ⊆ ys) (live : UnitConsequences.Feasible b ys) : UnitConsequences.Feasible b xs := by
  obtain ⟨a,model,held⟩ := live
  exact ⟨a,model,fun l hl => held l (sub hl)⟩

theorem pins_extend {f : CNF Nat} {ps : Clause Nat} (nonempty : ps ≠ [])
    (visible : ps ⊆ (Support.setup f).2)
    (compatible : clique ((Support.setup f).1.1,ps) = true) :
    UnitConsequences.Feasible (Cones.board f) ps := by
  have thin : ∀ r ∈ Cones.board f,r.length ≤ 2 := fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
  have pair (p q : Literal Nat) (hp : p ∈ ps) (hq : q ∈ ps) :
      UnitConsequences.Feasible (Cones.board f) [p,q] :=
    (Support.allowed_pair_exact (visible hp) (visible hq)).mp
      ((clique_exact _).mp compatible p hp q hq)
  apply (UnitConsequences.local_extension_iff thin ps).mpr
  intro c small sub
  rcases c with _ | ⟨p,_ | ⟨q,_ | ⟨r,tail⟩⟩⟩
  · cases h : ps with
    | nil => exact (nonempty h).elim
    | cons x rest =>
      have hx : x ∈ ps := h.symm ▸ List.mem_cons_self
      exact extend_subset (List.nil_subset _) (pair x x hx hx)
  · have hp := sub List.mem_cons_self
    exact extend_subset (List.cons_subset.mpr ⟨List.mem_cons_self,List.nil_subset _⟩) (pair p p hp hp)
  · exact pair p q (sub List.mem_cons_self) (sub (List.mem_cons_of_mem _ List.mem_cons_self))
  · simp at small

private theorem certifies_sound {f : CNF Nat} {p : Literal Nat} {n : Clause Nat}
    (pUsed : p ∈ (Support.setup f).2) (visible : n ⊆ (Support.setup f).2)
    (yes : certifies (((Support.setup f).1,p),n) = true) :
    UnitConsequences.Feasible f [p] := by
  let chosen := picks (n,Cones.wide f)
  have check : (chosen.length == (Cones.wide f).length) &&
      clique ((Support.setup f).1.1,(p :: chosen).dedup) = true := yes
  obtain ⟨length,good⟩ := Bool.and_eq_true_iff.mp check
  have sub : p :: chosen ⊆ (Support.setup f).2 := List.cons_subset.mpr ⟨pUsed,
    fun _ h => visible (picked_subset _ h)⟩
  have head : p ∈ (p :: chosen).dedup := List.mem_dedup.mpr List.mem_cons_self
  have nonempty : (p :: chosen).dedup ≠ [] := fun h => List.not_mem_nil (h ▸ head)
  obtain ⟨a,base,held⟩ := pins_extend nonempty (fun _ h => sub (List.mem_dedup.mp h)) good
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,fun l hl => held l (by
    obtain rfl := List.mem_singleton.mp hl
    exact head)⟩
  intro c hc
  by_cases short : Backbone.short c = true
  · exact (CNF.eval_eq_true_iff ..).mp base c (List.mem_filter.mpr ⟨hc,short⟩)
  · have wide : c ∈ Cones.wide f := List.mem_filter.mpr ⟨hc,by simp [Bool.eq_false_iff.mpr short]⟩
    obtain ⟨l,hl,inPick⟩ := picks_cover (beq_iff_eq.mp length) wide
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨l,hl,held l (List.mem_dedup.mpr (List.mem_cons_of_mem _ inPick))⟩

theorem close_subset (q : Probe) : Support.close q ⊆ Support.initial q := by
  have keep (i : Nat) : (fun w => Support.step (q.1.1,w))^[i] (Support.initial q) ⊆ Support.initial q := by
    induction i with
    | zero => exact fun _ h => h
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ h => ih ((Support.step_sublist _).subset h)
  exact keep _

private theorem close_visible {f : CNF Nat} {p : Literal Nat} (used : p ∈ (Support.setup f).2) :
    Support.close (Support.setup f,p) ⊆ (Support.setup f).2 := by
  intro l hl
  have initial := close_subset (Support.setup f,p) hl
  change l ∈ GuardImplicationTable.read (Support.cache
    (GuardImplicationTable.build (Cones.board f),GuardImplicationTable.vertices f)) p at initial
  change p ∈ GuardImplicationTable.vertices f at used
  unfold Support.cache at initial
  rw [GuardImplicationTable.read_records,ite_eq_left used] at initial
  exact (List.mem_filter.mp initial).1

theorem confirms_sound {f : CNF Nat} {p : Literal Nat} (used : p ∈ (Support.setup f).2)
    (found : confirms (Support.setup f,p) = true) : UnitConsequences.Feasible f [p] := by
  obtain ⟨n,present,good⟩ := List.any_eq_true.mp found
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp present)
  exact certifies_sound used (fun _ hl => close_visible used (List.mem_filter.mp hl).1) good

theorem confirms_of_neighborhood_clique {f : CNF Nat} {p l : Literal Nat}
    (live : l ∈ Support.close (Support.setup f,p))
    (good : clique ((Support.setup f).1.1,p :: Support.liveNeighbors
      (((Support.setup f).1,Support.close (Support.setup f,p)),l)) = true) :
    confirms (Support.setup f,p) = true := by
  let pool := Support.close (Support.setup f,p)
  let n := Support.liveNeighbors (((Support.setup f).1,pool),l)
  have full : (picks (n,Cones.wide f)).length = (Cones.wide f).length :=
    (picks_length ..).mpr (fun c hc => by
      obtain ⟨v,hv,active,compatible⟩ := Support.close_supported f p l live c hc
      exact ⟨v,hv,List.mem_filter.mpr ⟨active,compatible⟩⟩)
  have sub : p :: picks (n,Cones.wide f) ⊆ p :: n := List.cons_subset.mpr
    ⟨List.mem_cons_self,fun _ hl => List.mem_cons_of_mem _ (picked_subset _ hl)⟩
  refine List.any_eq_true.mpr ⟨n,List.mem_dedup.mpr (List.mem_map_of_mem live),?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr full,
    (clique_exact _).mpr (fun u hu v hv => (clique_exact _).mp good
      u (sub (List.mem_dedup.mp hu)) v (sub (List.mem_dedup.mp hv)))⟩

theorem any_seed_sound {f : CNF Nat} (yes : anySeed (Support.setup f) = true) :
    f.Satisfiable := by
  obtain ⟨p,hp,good⟩ := List.any_eq_true.mp yes
  obtain ⟨a,model,_⟩ := confirms_sound hp good
  exact ⟨a,model⟩

theorem run_bank_exact {b : Bank} {r : Bool} (found : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  unfold runBank at found
  split at found
  · rename_i yes
    cases found
    exact ⟨fun _ => any_seed_sound yes,fun _ => rfl⟩
  · exact Support.run_bank_exact found

theorem run_exact {q : Input} {r : Bool} (found : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,made,done⟩ := Option.bind_eq_some_iff.mp found
  exact (run_bank_exact done).trans (Leaves.compile_exact made)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Witness

import ResidualAffineCoverProjectedTriangleSharedPhases
import ResidualPhaseHullSplitNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SplitCover

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

abbrev Names := SourceBackdoor.Names

def HasCover (f : CNF Nat) : Prop :=
  ∃ xs : Names, SourceBackdoor.Cover (SourceBackdoor.supports f) xs ∧ xs.length ≤ 4

def choose (f : CNF Nat) : Option Names := SourceBackdoor.search (SourceBackdoor.supports f) 4

def words (xs : Names) : List (List Bool) := enumList (min xs.length 4)

def phases (f : CNF Nat) (xs : Names) : Bool :=
  (words xs).any (SourceBackdoor.branchCheck f xs)

theorem phases_exact {f : CNF Nat} {xs : Names}
    (width : ∀ r ∈ f,r.length ≤ 3) (covers : SourceBackdoor.Cover (SourceBackdoor.supports f) xs)
    (fits : xs.length ≤ 4) : phases f xs = true ↔ f.Satisfiable := by
  unfold phases words
  rw [min_eq_left fits]
  have test {bits : List Bool} (listed : bits ∈ enumList xs.length) :
      SourceBackdoor.branchCheck f xs bits = true ↔ (SourceBackdoor.branch f xs bits).Satisfiable := by
    have enough := (mem_enumList.mp listed).ge
    exact (TwoSAT.solve_eq_true_iff _).trans (and_iff_right (SourceBackdoor.branch_binary width covers enough))
  constructor
  · intro yes
    obtain ⟨bits,listed,ok⟩ := List.any_eq_true.mp yes
    obtain ⟨a,model⟩ := (test listed).mp ok
    exact ⟨CNF.applyAssignList (xs.zip bits) a,by simpa only [SourceBackdoor.branch,CNF.eval_restrictList] using model⟩
  · rintro ⟨a,model⟩
    have listed : xs.map a ∈ enumList xs.length := mem_enumList.mpr (by simp)
    have pair : xs.zip (xs.map a) = xs.map (fun v => (v,a v)) := by
      simpa only [List.append_nil] using SourceBackdoor.model_zip xs a []
    have fixed : CNF.applyAssignList (xs.zip (xs.map a)) a = a := by
      apply SourceBackdoor.assignment_fixes
      rw [pair]
      intro l hl
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
      rfl
    have yes : (SourceBackdoor.branch f xs (xs.map a)).Satisfiable :=
      ⟨a,by simpa only [SourceBackdoor.branch,CNF.eval_restrictList,fixed] using model⟩
    exact List.any_eq_true.mpr ⟨_,listed,(test listed).mpr yes⟩

def leaf (f : CNF Nat) : Option Bool :=
  if SourceBackdoor.narrow f then (choose f).map (phases f) else none

theorem leaf_exact {f : CNF Nat} {b : Bool} (hit : leaf f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold leaf at hit
  split at hit
  · rename_i ok
    obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp hit
    have cover := SourceBackdoor.search_sound h
    exact phases_exact ((SourceBackdoor.narrow_iff f).mp ok) cover.1 cover.2
  · contradiction

theorem leaf_total {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (has : HasCover f) :
    ∃ b,leaf f = some b := by
  have valid := (SourceBackdoor.narrow_iff f).mpr width
  cases chosen : choose f with
  | none => exact False.elim (((SourceBackdoor.search_none_iff _ _).mp chosen) has)
  | some xs => exact ⟨phases f xs,by simp [leaf,valid,chosen]⟩

def component (f : CNF Nat) : Option Bool :=
  if f.contains [] then some false else HullSplit.meet ((HullSplit.pieces f).map fun p => leaf p.2)

def CoveredParts (f : CNF Nat) : Prop := ∀ p ∈ HullSplit.pieces f, HasCover p.2

private theorem monochrome_model {α : Type} [DecidableEq α] {f : CNF Nat} (owner : Nat → α)
    (same : ∀ r ∈ f,∀ a ∈ r,∀ b ∈ r,owner a.1 = owner b.1) (key : α) :
    (Component.links f).eval (fun v => decide (owner v = key)) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨source,hs,inside⟩ := List.mem_flatMap.mp used
  cases source with
  | nil => simp [Component.rowLinks] at inside
  | cons l tail =>
    obtain ⟨m,hm,edge⟩ := List.mem_flatMap.mp inside
    have eq := same (l::tail) hs l List.mem_cons_self m (List.mem_cons_of_mem _ hm)
    let a (v : Nat) := decide (owner v = key)
    have model : (Component.equalityRows l.1 m.1).eval a = true :=
      (Component.equalityRows_eval ..).mpr (by simp [a,eq])
    exact (CNF.eval_eq_true_iff ..).mp model r edge

theorem covered_of_owners {α : Type} [DecidableEq α] {f : CNF Nat} (owner : Nat → α) (keys : α → Names)
    (small : ∀ i,(keys i).length ≤ 4)
    (same : ∀ r ∈ f,∀ a ∈ r,∀ b ∈ r,owner a.1 = owner b.1)
    (hits : ∀ r ∈ f,r.length = 3 → ∀ a ∈ r,∃ b ∈ r,b.1 ∈ keys (owner a.1)) : CoveredParts f := by
  intro p seen
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp seen
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  refine ⟨keys (owner u),?_,small _⟩
  intro scope used
  obtain ⟨r,hr,width,rfl⟩ := SourceBackdoor.supports_mem.mp used
  obtain ⟨source,l,hl,inside⟩ := TwoTerminal.mem_local.mp hr
  have matched := (Component.zone_mem.mp inside).2 _ (monochrome_model owner same (owner u))
  have agree : owner l.1 = owner u := by simpa using matched.symm
  obtain ⟨m,hm,chosen⟩ := hits r source width l hl
  exact ⟨m.1,List.mem_map_of_mem hm,agree ▸ chosen⟩

theorem component_exact {f : CNF Nat} {b : Bool} (hit : component f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold component at hit
  split at hit
  · rename_i present
    cases hit
    have no : ¬ f.Satisfiable := by
      rintro ⟨a,model⟩
      have bad := (CNF.eval_eq_true_iff ..).mp model [] (List.contains_iff_mem.mp present)
      contradiction
    simp [no]
  · rename_i absent
    have fact := HullSplit.pieces_exact (f := f) (fun h => absent (List.contains_iff_mem.mpr h))
    unfold HullSplit.meet at hit
    split at hit
    · rename_i rejected
      cases hit
      obtain ⟨p,hp,failed⟩ := List.mem_map.mp (List.contains_iff_mem.mp rejected)
      have no : ¬ f.Satisfiable := by
        intro model
        exact Bool.false_ne_true ((leaf_exact failed).mpr (fact.mp model p hp))
      simp [no]
    · split at hit
      · rename_i every
        cases hit
        have yes := fact.mpr fun p hp =>
          (leaf_exact (beq_iff_eq.mp (List.all_eq_true.mp every _ (List.mem_map_of_mem hp)))).mp rfl
        simp [yes]
      · contradiction

theorem component_total {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (good : CoveredParts f) :
    ∃ b,component f = some b := by
  unfold component
  split
  · exact ⟨false,rfl⟩
  have answers (p : HullSplit.Piece) (used : p ∈ HullSplit.pieces f) : ∃ b,leaf p.2 = some b := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    exact leaf_total (fun r hr => width r (TwoTerminal.mem_local.mp hr).1) (good _ (List.mem_map_of_mem hs))
  unfold HullSplit.meet
  split
  · exact ⟨false,rfl⟩
  · rename_i never
    have yes : ((HullSplit.pieces f).map fun p => leaf p.2).all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro _ used
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
      obtain ⟨b,hb⟩ := answers p hp
      cases b
      · exact (never (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p,hp,hb⟩))).elim
      · simp [hb]
    exact ⟨true,by rw [ite_eq_left yes]⟩

def trial (f : CNF Nat) (v : Nat) : Option Bool :=
  HullSplit.joinBits (component (f.restrict v false)) (component (f.restrict v true))

private theorem restrict_sat (f : CNF Nat) (v : Nat) :
    (f.restrict v false).Satisfiable ∨ (f.restrict v true).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro (⟨a,ha⟩ | ⟨a,ha⟩)
    · exact ⟨_,(CNF.eval_restrict ..).symm.trans ha⟩
    · exact ⟨_,(CNF.eval_restrict ..).symm.trans ha⟩
  · rintro ⟨a,ha⟩
    cases h : a v
    · exact .inl ⟨a,(CNF.eval_restrict_of_eq h).trans ha⟩
    · exact .inr ⟨a,(CNF.eval_restrict_of_eq h).trans ha⟩

theorem join_exact {x y : Option Bool} {P Q : Prop} {b : Bool}
    (hx : ∀ c,x = some c → (c = true ↔ P))
    (hy : ∀ c,y = some c → (c = true ↔ Q))
    (got : HullSplit.joinBits x y = some b) : b = true ↔ P ∨ Q := by
  cases b <;> rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
    simp_all [HullSplit.joinBits]

theorem trial_exact {f : CNF Nat} {v : Nat} {b : Bool} (hit : trial f v = some b) :
    b = true ↔ f.Satisfiable :=
  (join_exact (fun _ => component_exact) (fun _ => component_exact) hit).trans (restrict_sat f v)

private theorem restrict_width {f : CNF Nat} {v : Nat} {b : Bool} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ f.restrict v b,r.length ≤ 3 := by
  intro r used
  obtain ⟨base,h,_,rfl⟩ := CNF.mem_restrict.mp used
  exact (List.length_filter_le ..).trans (width base h)

theorem trial_total {f : CNF Nat} {v : Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (left : CoveredParts (f.restrict v false)) (right : CoveredParts (f.restrict v true)) :
    ∃ b,trial f v = some b := by
  obtain ⟨p,hp⟩ := component_total (restrict_width width) left
  obtain ⟨q,hq⟩ := component_total (restrict_width width) right
  exact ⟨p || q,by cases p <;> cases q <;> simp [trial,hp,hq,HullSplit.joinBits]⟩

def scan (f : CNF Nat) : Option Bool := f.distinctVars.findSome? (trial f)

theorem scan_exact {f : CNF Nat} {b : Bool} (hit : scan f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨_,_,found⟩ := List.exists_of_findSome?_eq_some hit
  exact trial_exact found

theorem scan_total {f : CNF Nat} {v : Nat} (used : v ∈ f.distinctVars)
    (width : ∀ r ∈ f,r.length ≤ 3) (left : CoveredParts (f.restrict v false))
    (right : CoveredParts (f.restrict v true)) : ∃ b,scan f = some b := by
  cases out : scan f with
  | some b => exact ⟨b,rfl⟩
  | none =>
    obtain ⟨b,h⟩ := trial_total width left right
    have missed := (List.findSome?_eq_none_iff.mp out) v used
    rw [missed] at h
    contradiction

def run (f : CNF Nat) : Option Bool :=
  (component f).orElse (fun _ => (scan f).orElse (fun _ => SharedPhases.run f))

theorem run_exact {f : CNF Nat} {b : Bool} (out : run f = some b) :
    b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => component_exact)
    (fun _ => BinaryTorsoPath.Mixed.orElse_sound (fun _ => scan_exact) (fun _ => SharedPhases.run_exact)) out

theorem run_preserves {f : CNF Nat} {b : Bool} (old : SharedPhases.run f = some b) : run f = some b := by
  obtain ⟨a,h⟩ := BinaryTorsoPath.Mixed.orElse_later
    (a := component f) (BinaryTorsoPath.Mixed.orElse_later (a := scan f) ⟨b,old⟩)
  have eq : a = b := Bool.eq_iff_iff.mpr ((run_exact h).trans (SharedPhases.run_exact old).symm)
  exact eq ▸ h

theorem run_of_split {f : CNF Nat} {v : Nat} (used : v ∈ f.distinctVars) (width : ∀ r ∈ f,r.length ≤ 3)
    (left : CoveredParts (f.restrict v false)) (right : CoveredParts (f.restrict v true)) :
    ∃ b,run f = some b := by
  obtain ⟨b,found⟩ := scan_total used width left right
  exact BinaryTorsoPath.Mixed.orElse_later ⟨b,by simp [found]⟩


private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev V := encList N
private abbrev S := encList V
private abbrev J := encPair V S
private abbrev Js := encList J
private abbrev K := encPair C V

theorem frontier_four_bound (f : CNF Nat) :
    (SourceBackdoor.frontier (SourceBackdoor.supports f) 4).length ≤ 81 :=
  SourceBackdoor.frontier_count (SourceBackdoor.supports_width f) 4

theorem phase_count (xs : Names) : (words xs).length ≤ 16 := by
  rw [words,length_enumList]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)

theorem choose_poly : ComputableInPolyTime choose C (encOption V) := by
  have initial : ComputableInPolyTime (fun f => SourceBackdoor.root (SourceBackdoor.supports f)) C Js :=
    cons' ((const ([] : Names)).prod SourceBackdoor.supports_poly) (const [])
  let step := SourceBackdoor.advance_poly
  have reached : ComputableInPolyTime (fun f => SourceBackdoor.frontier (SourceBackdoor.supports f) 4) C Js :=
    step.comp (step.comp (step.comp (step.comp initial)))
  have empty : ComputableInPolyTime (fun p : CNF Nat × SourceBackdoor.Node => p.2.2.isEmpty) (encPair C J) B :=
    (beq (snd C J).snd' (const ([] : SourceBackdoor.Scopes))).of_enc_eq (fun p => by cases p.2.2 <;> rfl)
  have pick := findWithInput (test := fun (_ : CNF Nat) n => n.2.isEmpty) reached empty
  exact optionMapWithInput (f := fun (_ : CNF Nat) (n : SourceBackdoor.Node) => n.1) pick (snd C J).fst'

attribute [local irreducible] SourceBackdoor.branchCheck in
theorem phases_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => phases p.1 p.2) K B := by
  have size := unary_min' ((length_list N).comp (snd C V)) (const 4)
  have bound : PolyBounded (fun p : CNF Nat × Names => (K p).length) (fun p => 2 ^ min p.2.length 4) :=
    (PolyBounded.const 16).mono fun p => Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)
  have branches := bitsEnumList_of_polyBounded size bound
  exact anyWithInput (test := fun (p : CNF Nat × Names) bits => SourceBackdoor.branchCheck p.1 p.2 bits)
    branches SourceBackdoor.branch_check_poly

attribute [local irreducible] choose phases in
theorem leaf_poly : ComputableInPolyTime leaf C O := by
  have out := optionMapWithInput (f := phases) choose_poly phases_poly
  exact ((computableInPolyTime_all_length_le 3).ite out (const none)).of_enc_eq (fun _ => rfl)

theorem component_poly : ComputableInPolyTime component C O := by
  have empty := contains (id' (encIn := C)) (const ([] : Clause Nat))
  have answers := (map (leaf_poly.comp (snd V C))).comp HullSplit.pieces_poly
  exact empty.ite (const (some false)) (BinaryTorsoPath.Mixed.meet_poly.comp answers)

theorem join_poly : ComputableInPolyTime (fun p : Option Bool × Option Bool => HullSplit.joinBits p.1 p.2)
    (encPair O O) O := by
  let x := fst O O
  let y := snd O O
  let yes := bool_or' (beq x (const (some true))) (beq y (const (some true)))
  let no := bool_and' (beq x (const (some false))) (beq y (const (some false)))
  exact yes.ite (const (some true)) (no.ite (const (some false)) (const none))

theorem trial_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => trial p.1 p.2) (encPair C N) O := by
  have side (b : Bool) := component_poly.comp
    (TwoTerminal.restrict_poly.comp ((fst C N).prod ((snd C N).prod (const b))))
  exact join_poly.comp ((side false).prod (side true))

theorem scan_poly : ComputableInPolyTime scan C O :=
  findSome_poly (offer := trial) (CNF.computableInPolyTime_distinctVars N) trial_poly

theorem run_poly : ComputableInPolyTime run C O :=
  BinaryTorsoPath.Mixed.orElse_poly component_poly
    (BinaryTorsoPath.Mixed.orElse_poly scan_poly SharedPhases.run_poly)


end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SplitCover

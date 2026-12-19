import ResidualAffineCoverProjectedTriangleSplitCover
import ResidualGuardedLayerBankBranchSeparatorNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SharedSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure
open CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Separator (outside)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

abbrev Names := SplitCover.Names
abbrev Memo := Names × Option Names
abbrev Verdict := Option Bool
abbrev Table := Verdict × Verdict
abbrev Arms := CNF Nat × CNF Nat
abbrev Request := CNF Nat × Nat
abbrev Prepared := Arms × List Memo

def keep (v : Nat) (r : Clause Nat) : Bool :=
  !(r.contains (v,false) && r.contains (v,true))

def layout (f : CNF Nat) (v : Nat) : CNF Nat :=
  (f.filter (keep v)).map (outside v)

private theorem strip_retained {r : Clause Nat} {v : Nat} {b : Bool} (keep : (v,b) ∉ r) :
    r.filter (· != (v,!b)) = outside v r := by
  apply List.filter_congr
  rintro ⟨u,c⟩ inRow
  change (((u,c) : Literal Nat) != (v,!b)) = !(([v] : Names).contains u)
  by_cases eq : u = v
  · subst u
    have diff : c ≠ b := by
      intro same
      subst c
      exact keep inRow
    cases c <;> cases b <;> simp_all
  · simp [eq]

theorem mem_restrict_strip {f : CNF Nat} {v : Nat} {b : Bool} {r : Clause Nat} :
    r ∈ f.restrict v b ↔ ∃ old ∈ f,(v,b) ∉ old ∧ r = outside v old := by
  constructor
  · intro used
    obtain ⟨old,found,absent,rfl⟩ := CNF.mem_restrict.mp used
    exact ⟨old,found,absent,strip_retained absent⟩
  · rintro ⟨old,found,absent,rfl⟩
    exact CNF.mem_restrict.mpr ⟨old,found,absent,strip_retained absent⟩

private theorem keep_iff (v : Nat) (r : Clause Nat) :
    keep v r = true ↔ (v,false) ∉ r ∨ (v,true) ∉ r := by
  simp [keep]

theorem layout_union {f : CNF Nat} {v : Nat} {r : Clause Nat} :
    r ∈ layout f v ↔ r ∈ f.restrict v false ∨ r ∈ f.restrict v true := by
  constructor
  · intro seen
    obtain ⟨old,h,rfl⟩ := List.mem_map.mp seen
    obtain ⟨used,keepRow⟩ := List.mem_filter.mp h
    exact ((keep_iff _ _).mp keepRow).imp
      (fun lack => mem_restrict_strip.mpr ⟨old,used,lack,rfl⟩)
      (fun lack => mem_restrict_strip.mpr ⟨old,used,lack,rfl⟩)
  · rintro (seen | seen)
    · obtain ⟨old,used,lack,rfl⟩ := mem_restrict_strip.mp seen
      exact List.mem_map.mpr ⟨old,List.mem_filter.mpr ⟨used,(keep_iff _ _).mpr (.inl lack)⟩,rfl⟩
    · obtain ⟨old,used,lack,rfl⟩ := mem_restrict_strip.mp seen
      exact List.mem_map.mpr ⟨old,List.mem_filter.mpr ⟨used,(keep_iff _ _).mpr (.inr lack)⟩,rfl⟩

theorem cofactor_subset (f : CNF Nat) (v : Nat) (b : Bool) : f.restrict v b ⊆ layout f v := by
  intro r used
  apply layout_union.mpr
  cases b
  · exact .inl used
  · exact .inr used

theorem layout_eq_low {f : CNF Nat} {v : Nat}
    (never : ∀ r ∈ f,(v,false) ∉ r) : layout f v = f.restrict v false := by
  have left : f.filter (keep v) = f :=
    List.filter_eq_self.mpr fun r hr => (keep_iff _ _).mpr (.inl (never r hr))
  have right : f.filter (fun r => decide ((v,false) ∉ r)) = f :=
    List.filter_eq_self.mpr fun r hr => decide_eq_true_eq.mpr (never r hr)
  unfold layout CNF.restrict
  rw [left,right]
  exact List.map_congr_left fun r hr => (strip_retained (never r hr)).symm

theorem shared_partition_iff {α : Type} (owner : Nat → α) (f : CNF Nat) (v : Nat) :
    (∀ r ∈ layout f v,∀ l ∈ r,∀ m ∈ r,owner l.1 = owner m.1) ↔
    ∀ b : Bool,∀ r ∈ f.restrict v b,∀ l ∈ r,∀ m ∈ r,owner l.1 = owner m.1 := by
  constructor
  · intro h b r used
    exact h r (cofactor_subset f v b used)
  · intro h r used
    rcases layout_union.mp used with low | high
    · exact h false r low
    · exact h true r high

private theorem zone_origin {f : CNF Nat} {s : Names} (seen : s ∈ Component.zones f) :
    ∃ v ∈ f.distinctVars,Component.zone f (Component.links f) v = s :=
  List.mem_map.mp (List.mem_dedup.mp seen)

private theorem zones_overlap {f : CNF Nat} {s t : Names} (hs : s ∈ Component.zones f) (ht : t ∈ Component.zones f)
    {v : Nat} (hv : v ∈ s) (hw : v ∈ t) : s = t := by
  obtain ⟨_,_,rfl⟩ := zone_origin hs
  obtain ⟨_,_,rfl⟩ := zone_origin ht
  exact Component.zone_eq_on_overlap hv hw

theorem sat_subpieces {g space : CNF Nat} (sub : g ⊆ space) (noEmpty : [] ∉ g) :
    g.Satisfiable ↔ ∀ p ∈ HullSplit.pieces space,(TwoTerminal.localRows g p.1).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩ p _
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (TwoTerminal.mem_local.mp hr).1⟩
  · intro all
    classical
    have possible (s : Names) (h : s ∈ Component.zones space) : (TwoTerminal.localRows g s).Satisfiable :=
      all _ (List.mem_map_of_mem h)
    let picks (s : Names) : Nat → Bool :=
      if h : s ∈ Component.zones space then (possible s h).choose else fun _ => false
    let a (v : Nat) :=
      ((Component.zones space).find? (fun s => s.contains v)).elim false fun s => picks s v
    have same_at {s : Names} (h : s ∈ Component.zones space) {v : Nat} (hv : v ∈ s) : a v = picks s v := by
      cases eq : (Component.zones space).find? (fun s => s.contains v) with
      | none => exact (List.find?_eq_none.mp eq s h (List.contains_iff_mem.mpr hv)).elim
      | some t =>
        have ht := List.mem_of_find?_eq_some eq
        have hit := List.find?_some (p := fun s : Names => s.contains v) eq
        have same := zones_overlap h ht hv (List.contains_iff_mem.mp hit)
        subst t
        simp only [a,eq,Option.elim_some]
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (fun eq => noEmpty (eq ▸ hr))
    have active := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,sub hr,l.2,hl⟩)
    let s := Component.zone space (Component.links space) l.1
    have hs : s ∈ Component.zones space := Component.zone_in_zones active
    have seed : l.1 ∈ s := Component.zone_seed active
    have inPart : r ∈ TwoTerminal.localRows g s := TwoTerminal.mem_local.mpr ⟨hr,l,hl,seed⟩
    have model : (TwoTerminal.localRows g s).eval (picks s) = true :=
      by simpa only [picks,dite_eq_left hs] using (possible s hs).choose_spec
    obtain ⟨m,hm,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r inPart)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨m,hm,
      (same_at hs (Component.zone_holds_row (sub hr) hl hm seed)).trans yes⟩

def memo (p : HullSplit.Piece) : Memo := (p.1,SplitCover.choose p.2)

def prepare (f : CNF Nat) (v : Nat) : List Memo := (HullSplit.pieces (layout f v)).map memo

theorem prepare_count (f : CNF Nat) (v : Nat) :
    (prepare f v).length = (Component.zones (layout f v)).length := by
  simp [prepare,HullSplit.pieces]

def cofactors (p : Request) : Arms := (p.1.restrict p.2 false,p.1.restrict p.2 true)

def collectInput (p : Request) : Prepared := (cofactors p,prepare p.1 p.2)

def part (gs : Arms) (xs : Names) : Arms :=
  (TwoTerminal.localRows gs.1 xs,TwoTerminal.localRows gs.2 xs)

def solvePair (gs : Arms) (xs : Names) : Table :=
  let lo := some (SplitCover.phases gs.1 xs)
  if gs.1 == gs.2 then (lo,lo) else (lo,some (SplitCover.phases gs.2 xs))

def reply (gs : Arms) (p : Memo) : Table :=
  p.2.elim (none,none) (solvePair (part gs p.1))

def pick {A : Type} (ab : A × A) (b : Bool) : A := if b then ab.2 else ab.1

theorem phase_lookup (gs : Arms) (p : Memo) (bit : Bool) :
    pick (reply gs p) bit = p.2.map (SplitCover.phases (TwoTerminal.localRows (pick gs bit) p.1)) := by
  cases hit : p.2 with
  | none => cases bit <;> simp [reply,hit,pick]
  | some xs =>
    by_cases eq : TwoTerminal.localRows gs.1 p.1 = TwoTerminal.localRows gs.2 p.1
    · cases bit <;> simp [reply,hit,pick,solvePair,part,eq]
    · cases bit <;> simp [reply,hit,pick,solvePair,part,eq]

def phase (g : CNF Nat) (replies : List Verdict) : Verdict :=
  if g.contains [] then some false else HullSplit.meet replies

def phasePair (gs : Arms) (rs : List Table) : Table :=
  (phase gs.1 (rs.map Prod.fst),phase gs.2 (rs.map Prod.snd))

def assess (p : Prepared) : Verdict :=
  let rs := p.2.map (reply p.1)
  let pair := phasePair p.1 rs
  HullSplit.joinBits pair.1 pair.2

def trial (f : CNF Nat) (v : Nat) : Verdict :=
  if SourceBackdoor.narrow f then assess (collectInput (f,v)) else none

private theorem restrict_width {f : CNF Nat} {v : Nat} {b : Bool} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ f.restrict v b,r.length ≤ 3 := by
  intro r used
  obtain ⟨base,hs,_,rfl⟩ := CNF.mem_restrict.mp used
  exact (List.length_filter_le ..).trans (width base hs)

private theorem cover_slice {g space : CNF Nat} {p : HullSplit.Piece} {xs : Names}
    (used : p ∈ HullSplit.pieces space) (sub : g ⊆ space)
    (cover : SourceBackdoor.Cover (SourceBackdoor.supports p.2) xs) :
    SourceBackdoor.Cover (SourceBackdoor.supports (TwoTerminal.localRows g p.1)) xs := by
  intro scope seen
  obtain ⟨r,hr,wide,rfl⟩ := SourceBackdoor.supports_mem.mp seen
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
  obtain ⟨here,l,hl,inSet⟩ := TwoTerminal.mem_local.mp hr
  exact cover _ (SourceBackdoor.supports_mem.mpr ⟨r,TwoTerminal.mem_local.mpr ⟨sub here,l,hl,inSet⟩,wide,rfl⟩)

theorem common_cover_iff {f : CNF Nat} {v : Nat} {p : HullSplit.Piece}
    (used : p ∈ HullSplit.pieces (layout f v)) (xs : Names) :
    SourceBackdoor.Cover (SourceBackdoor.supports p.2) xs ↔
      ∀ b,SourceBackdoor.Cover (SourceBackdoor.supports (TwoTerminal.localRows (f.restrict v b) p.1)) xs := by
  constructor
  · intro h b
    exact cover_slice used (cofactor_subset f v b) h
  · intro h scope seen
    obtain ⟨r,hr,width,rfl⟩ := SourceBackdoor.supports_mem.mp seen
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
    obtain ⟨here,l,hl,inSet⟩ := TwoTerminal.mem_local.mp hr
    rcases layout_union.mp here with lo | hi
    · exact h false _ (SourceBackdoor.supports_mem.mpr ⟨r,TwoTerminal.mem_local.mpr ⟨lo,l,hl,inSet⟩,width,rfl⟩)
    · exact h true _ (SourceBackdoor.supports_mem.mpr ⟨r,TwoTerminal.mem_local.mpr ⟨hi,l,hl,inSet⟩,width,rfl⟩)

private theorem answer_exact {g space : CNF Nat} {p : HullSplit.Piece} {b : Bool}
    (used : p ∈ HullSplit.pieces space) (sub : g ⊆ space) (width : ∀ r ∈ g,r.length ≤ 3)
    (hit : (memo p).2.map (SplitCover.phases (TwoTerminal.localRows g p.1)) = some b) :
    b = true ↔ (TwoTerminal.localRows g p.1).Satisfiable := by
  obtain ⟨xs,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have evidence := SourceBackdoor.search_sound found
  exact SplitCover.phases_exact (fun r hr => width r (TwoTerminal.mem_local.mp hr).1)
    (cover_slice used sub evidence.1) evidence.2

private theorem phase_exact {g space : CNF Nat} (sub : g ⊆ space) (width : ∀ r ∈ g,r.length ≤ 3)
    {b : Bool} (hit : phase g ((HullSplit.pieces space).map fun p =>
      (memo p).2.map (SplitCover.phases (TwoTerminal.localRows g p.1))) = some b) : b = true ↔ g.Satisfiable := by
  unfold phase at hit
  split at hit
  · rename_i empty
    cases hit
    have no : ¬ g.Satisfiable := by
      rintro ⟨a,model⟩
      have bad := (CNF.eval_eq_true_iff ..).mp model [] (List.contains_iff_mem.mp empty)
      exact Bool.false_ne_true bad
    simp [no]
  · rename_i absent
    have glues := sat_subpieces sub (fun h => absent (List.contains_iff_mem.mpr h))
    unfold HullSplit.meet at hit
    split at hit
    · rename_i miss
      cases hit
      obtain ⟨p,hp,reject⟩ := List.mem_map.mp (List.contains_iff_mem.mp miss)
      have no : ¬ g.Satisfiable := fun live =>
        Bool.false_ne_true ((answer_exact hp sub width reject).mpr (glues.mp live p hp))
      simp [no]
    · split at hit
      · rename_i seen
        cases hit
        have yes := glues.mpr fun p hp => (answer_exact hp sub width
          (beq_iff_eq.mp (List.all_eq_true.mp seen _ (List.mem_map_of_mem hp)))).mp rfl
        simp [yes]
      · contradiction

theorem phase_pair (f : CNF Nat) (v : Nat) (bit : Bool) :
    pick (phasePair (cofactors (f,v)) ((prepare f v).map (reply (cofactors (f,v))))) bit =
    phase (f.restrict v bit) ((HullSplit.pieces (layout f v)).map fun p =>
      (memo p).2.map (SplitCover.phases (TwoTerminal.localRows (f.restrict v bit) p.1))) := by
  have projected : pick (cofactors (f,v)) bit = f.restrict v bit := by cases bit <;> rfl
  have join (gs : Arms) (rs : List Table) :
      pick (phasePair gs rs) bit = phase (pick gs bit) (rs.map (fun r => pick r bit)) := by cases bit <;> rfl
  rw [join,projected]
  congr 1
  simp only [prepare,List.map_map]
  apply List.map_congr_left
  intro p _
  simpa only [Function.comp_apply,projected,memo] using phase_lookup (cofactors (f,v)) (memo p) bit

private theorem sat_cofactors (f : CNF Nat) (v : Nat) :
    (f.restrict v false).Satisfiable ∨ (f.restrict v true).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro (⟨a,ha⟩ | ⟨a,ha⟩)
    · exact ⟨_,(CNF.eval_restrict ..).symm.trans ha⟩
    · exact ⟨_,(CNF.eval_restrict ..).symm.trans ha⟩
  · rintro ⟨a,ha⟩
    cases h : a v
    · exact .inl ⟨a,(CNF.eval_restrict_of_eq h).trans ha⟩
    · exact .inr ⟨a,(CNF.eval_restrict_of_eq h).trans ha⟩

theorem trial_exact {f : CNF Nat} {v : Nat} {b : Bool} (hit : trial f v = some b) :
    b = true ↔ f.Satisfiable := by
  unfold trial at hit
  split at hit
  · rename_i ok
    let tab := phasePair (cofactors (f,v)) ((prepare f v).map (reply (cofactors (f,v))))
    have each (bit c : Bool) (out : pick tab bit = some c) :
        c = true ↔ (f.restrict v bit).Satisfiable := by
      rw [show tab = _ from rfl,phase_pair] at out
      exact phase_exact (cofactor_subset f v bit) (restrict_width ((SourceBackdoor.narrow_iff f).mp ok)) out
    exact (SplitCover.join_exact (each false) (each true) hit).trans (sat_cofactors f v)
  · contradiction

theorem trial_total {f : CNF Nat} {v : Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (covered : SplitCover.CoveredParts (layout f v)) : ∃ b,trial f v = some b := by
  have known (p : HullSplit.Piece) (used : p ∈ HullSplit.pieces (layout f v)) :
      ∃ xs,(memo p).2 = some xs := by
    cases chosen : SplitCover.choose p.2 with
    | none => exact False.elim (((SourceBackdoor.search_none_iff ..).mp chosen) (covered p used))
    | some xs => exact ⟨xs,chosen⟩
  let tab := phasePair (cofactors (f,v)) ((prepare f v).map (reply (cofactors (f,v))))
  have total (bit : Bool) : ∃ c,pick tab bit = some c := by
    rw [show tab = _ from rfl,phase_pair]
    unfold phase
    split
    · exact ⟨false,rfl⟩
    unfold HullSplit.meet
    split
    · exact ⟨false,rfl⟩
    · rename_i refuse
      have all : (((HullSplit.pieces (layout f v)).map fun p =>
          (memo p).2.map (SplitCover.phases (TwoTerminal.localRows (f.restrict v bit) p.1))).all
          (· == some true)) = true := by
        apply List.all_eq_true.mpr
        intro _ seen
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp seen
        obtain ⟨xs,hxs⟩ := known p hp
        cases eq : SplitCover.phases (TwoTerminal.localRows (f.restrict v bit) p.1) xs
        · have hit : some false ∈ (HullSplit.pieces (layout f v)).map (fun p =>
              (memo p).2.map (SplitCover.phases (TwoTerminal.localRows (f.restrict v bit) p.1))) :=
            List.mem_map.mpr ⟨p,hp,by simp [hxs,eq]⟩
          exact (refuse (List.contains_iff_mem.mpr hit)).elim
        · simp [hxs,eq]
      exact ⟨true,by rw [ite_eq_left all]⟩
  obtain ⟨lo,hlo⟩ := total false
  obtain ⟨hi,hhi⟩ := total true
  have ok := (SourceBackdoor.narrow_iff f).mpr width
  change tab.1 = some lo at hlo
  change tab.2 = some hi at hhi
  refine ⟨lo || hi,?_⟩
  rw [trial,ite_eq_left ok,show assess (collectInput (f,v)) = HullSplit.joinBits tab.1 tab.2 from rfl,hlo,hhi]
  cases lo <;> cases hi <;> rfl

def scan (f : CNF Nat) : Verdict := f.distinctVars.findSome? (trial f)

theorem scan_exact {f : CNF Nat} {b : Bool} (hit : scan f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨_,_,seen⟩ := List.exists_of_findSome?_eq_some hit
  exact trial_exact seen

def run (f : CNF Nat) : Verdict :=
  (SplitCover.component f).orElse (fun _ =>
    (scan f).orElse (fun _ => (SplitCover.scan f).orElse (fun _ => SharedPhases.run f)))

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => SplitCover.component_exact)
    (fun _ => BinaryTorsoPath.Mixed.orElse_sound (fun _ => scan_exact)
      (fun _ => BinaryTorsoPath.Mixed.orElse_sound (fun _ => SplitCover.scan_exact)
        (fun _ => SharedPhases.run_exact))) hit

theorem run_preserves {f : CNF Nat} {b : Bool} (hit : SplitCover.run f = some b) : run f = some b := by
  cases first : SplitCover.component f with
  | some a => simpa only [run,SplitCover.run,first,Option.orElse_some] using hit
  | none =>
    cases scanHit : scan f with
    | none => simpa only [run,SplitCover.run,first,scanHit,Option.orElse_none] using hit
    | some a =>
      have eq : a = b := Bool.eq_iff_iff.mpr ((scan_exact scanHit).trans (SplitCover.run_exact hit).symm)
      simp [run,first,scanHit,eq]


private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encList N
private abbrev O := encOption B
private abbrev E := encPair O O
private abbrev Es := encList E
private abbrev A := encPair C C
private abbrev P := encPair C N
private abbrev M := encPair V (encOption V)
private abbrev Ms := encList M
private abbrev Q := encPair A Ms

private theorem keep_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => keep p.1 p.2) (encPair N R) B := by
  let r := snd N R
  let v := fst N R
  have has (b : Bool) := contains r (v.prod (const b))
  exact bool_not.comp (bool_and' (has false) (has true))

private theorem outside_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => outside p.1 p.2) (encPair N R) R := by
  let v := cons' (fst (encPair N R) L).fst' (const ([] : Names) (encOut := V))
  let l := (snd (encPair N R) L).fst'
  exact filterWithInput (test := fun (p : Nat × Clause Nat) q => !(([p.1] : Names).contains q.1))
    (snd N R) (bool_not.comp (contains v l))

theorem layout_poly : ComputableInPolyTime (fun p : Request => layout p.1 p.2) P C := by
  let node := (fst P R).snd'.prod (snd P R)
  have kept := filterWithInput (test := fun (p : Request) r => keep p.2 r) (fst C N) (keep_poly.comp node)
  exact mapWithInput (f := fun (p : Request) r => outside p.2 r) kept (outside_poly.comp node)

private theorem memo_poly : ComputableInPolyTime memo (encPair V C) M :=
  (fst V C).prod (SplitCover.choose_poly.comp (snd V C))

theorem prepare_poly : ComputableInPolyTime (fun p : Request => prepare p.1 p.2) P Ms :=
  (map memo_poly).comp (HullSplit.pieces_poly.comp layout_poly)

theorem cofactors_poly : ComputableInPolyTime cofactors P A := by
  have atBit (b : Bool) := TwoTerminal.restrict_poly.comp ((fst C N).prod ((snd C N).prod (const b)))
  exact (atBit false).prod (atBit true)

private theorem part_poly : ComputableInPolyTime (fun p : Arms × Names => part p.1 p.2) (encPair A V) A := by
  let g := fst A V
  let keys := snd A V
  exact (TwoTerminal.localRows_poly.comp (g.fst'.prod keys)).prod
    (TwoTerminal.localRows_poly.comp (g.snd'.prod keys))

attribute [local irreducible] SplitCover.choose SplitCover.phases in
theorem solvePair_poly : ComputableInPolyTime (fun p : Arms × Names => solvePair p.1 p.2) (encPair A V) E := by
  let K := encPair A V
  let p := fst A V
  let pins := snd A V
  have lo := (optionSome B).comp (SplitCover.phases_poly.comp (p.fst'.prod pins))
  have hi := (optionSome B).comp (SplitCover.phases_poly.comp (p.snd'.prod pins))
  let cache := snd K O
  let args := fst K O
  let test := (beq p.fst' p.snd').comp args
  let ready := (cache.prod cache)
  let mixed := cache.prod (hi.comp args)
  exact (test.ite ready mixed).comp ((id' (encIn := K)).prod lo)

private theorem reply_poly : ComputableInPolyTime (fun p : Arms × Memo => reply p.1 p.2) (encPair A M) E := by
  let K := encPair A M
  let args := fst K V
  let keys := snd K V
  have picked := (snd A M).snd'
  have formed := part_poly.comp (args.fst'.prod args.snd'.fst')
  have solve := solvePair_poly.comp (formed.prod keys)
  exact optionElimWithInput (body := fun (p : Arms × Memo) xs => solvePair (part p.1 p.2.1) xs)
    picked (const (none,none)) solve

private theorem phase_poly : ComputableInPolyTime (fun p : CNF Nat × List Verdict => phase p.1 p.2)
    (encPair C (encList O)) O := by
  let F := encList O
  have bad := contains (fst C F) (const ([] : Clause Nat))
  exact bad.ite (const (some false)) (BinaryTorsoPath.Mixed.meet_poly.comp (snd C F))

private theorem phasePair_poly : ComputableInPolyTime (fun p : Arms × List Table => phasePair p.1 p.2)
    (encPair A Es) E := by
  let g := fst A Es
  let rs := snd A Es
  have lo := phase_poly.comp (g.fst'.prod ((map (fst O O)).comp rs))
  have hi := phase_poly.comp (g.snd'.prod ((map (snd O O)).comp rs))
  exact lo.prod hi

theorem assess_poly : ComputableInPolyTime assess Q O := by
  let pieces := snd A Ms
  let arms := fst A Ms
  have one := reply_poly.comp ((fst Q M).fst'.prod (snd Q M))
  have all := mapWithInput (f := fun (p : Prepared) m => reply p.1 m) pieces one
  exact SplitCover.join_poly.comp (phasePair_poly.comp (arms.prod all))

theorem trial_poly : ComputableInPolyTime (fun p : Request => trial p.1 p.2) P O := by
  have shape := (computableInPolyTime_all_length_le 3).comp (fst C N)
  exact shape.ite (assess_poly.comp (cofactors_poly.prod prepare_poly)) (const none)

theorem scan_poly : ComputableInPolyTime scan C O :=
  findSome_poly (offer := trial) (CNF.computableInPolyTime_distinctVars N) trial_poly

theorem run_poly : ComputableInPolyTime run C O :=
  BinaryTorsoPath.Mixed.orElse_poly SplitCover.component_poly
    (BinaryTorsoPath.Mixed.orElse_poly scan_poly
      (BinaryTorsoPath.Mixed.orElse_poly SplitCover.scan_poly SharedPhases.run_poly))


end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SharedSplit

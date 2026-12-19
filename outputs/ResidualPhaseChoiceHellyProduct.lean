import ResidualPhaseChoiceHellyEdgeNeighborhood

/-! In a complete multipartite compatibility graph, maximal coherent
selections take one offer from each part. Count disjoint sets of such
selections without constructing their Cartesian products. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage

open ChoicePair (Choice Domain State Model Unique)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)
open WideRelativeCompletion.PairCompatibility

abbrev Tagged := List (Choice × Choice)
abbrev Cells := List (List Choice)

def classOf (d : Data) (a : Choice) : Choice :=
  (d.2.2.find? (fun b => a == b || !coherent d.2.1 a b)).getD a

def tagged (d : Data) : Tagged := d.2.2.dedup.map (fun a => (classOf d a,a))

def keys (ts : Tagged) : List Choice := (ts.map Prod.fst).dedup

def block (ts : Tagged) (k : Choice) : List Choice := (ts.filter (fun t => t.1 == k)).map Prod.snd

def cells (ts : Tagged) : Cells := (keys ts).map (block ts)

def shape (d : Data) (ts : Tagged) : Bool :=
  ts.all fun a => ts.all fun b => coherent d.2.1 a.2 b.2 == (a.2 == b.2 || a.1 != b.1)

def sections (d : Data) (cs : Cells) (w : Lit) : Cells := cs.map (fun c => c.filter (supports d.1 w))

def volume (cs : Cells) : Nat := (cs.map List.length).prod

def separated (d : Data) (cs : Cells) (x y : Lit) : Bool :=
  cs.any fun c => !(c.any fun a => supports d.1 x a && supports d.1 y a)

def disjoint (d : Data) (cs : Cells) : Bool :=
  let ws := d.1.2.1.dedup
  ws.all fun x => ws.all fun y => x == y || separated d cs x y

def coveredVolume (d : Data) (cs : Cells) : Nat :=
  (d.1.2.1.dedup.map (fun w => volume (sections d cs w))).sum

def inspect (d : Data) : Option Bool :=
  let ts := tagged d
  let cs := cells ts
  if shape d ts && disjoint d cs then some (coveredVolume d cs == volume cs) else none

def inspectWide (d : Data) : Option Bool := (inspect d).orElse fun _ => EdgeNeighborhood.inspectWide d

def resolves (d : Data) (t : Triple) (z : Witnesses) : Bool :=
  let compact := MaximalSupports.compress (narrow d t z)
  if compact.1.2.1.length ≤ 3 then short compact else inspectWide compact == some true

def refined := refinedWith resolves
def eligible (s : State) (r : Domain) : Bool := Local.eligible s r || refined s r
def pick (s : State) : Option Domain := s.1.find? (eligible s)
def advance (s : State) : State :=
  if ChoicePair.emptyDomain s then s else (pick s).elim s (project s)
def sweep (s : State) : State := advance^[s.1.length] s
def finish (s : State) : Option Bool := ChoicePair.decideResidual (sweep s)

/- These lists are used only in the correctness proof. -/
def grid : Cells → List (List Choice)
  | [] => [[]]
  | c :: cs => c.flatMap fun a => (grid cs).map (a :: ·)

set_option maxHeartbeats 5400000
set_option maxRecDepth 19000

theorem tagged_spec {d : Data} {k a : Choice} :
    (k,a) ∈ tagged d ↔ a ∈ d.2.2 ∧ k = classOf d a := by
  constructor
  · intro live
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp live
    have same : b = a := congrArg Prod.snd eq
    subst b
    exact ⟨List.mem_dedup.mp hb,(congrArg Prod.fst eq).symm⟩
  · rintro ⟨live,rfl⟩
    exact List.mem_map_of_mem (List.mem_dedup.mpr live)

theorem block_spec {d : Data} {k a : Choice} : a ∈ block (tagged d) k ↔ a ∈ d.2.2 ∧ classOf d a = k := by
  constructor
  · intro live
    obtain ⟨⟨j,b⟩,present,rfl⟩ := List.mem_map.mp live
    have both := List.mem_filter.mp present
    have pair := tagged_spec.mp both.1
    have eq : j = k := beq_iff_eq.mp both.2
    exact ⟨pair.1,pair.2.symm.trans eq⟩
  · rintro ⟨live,h⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨tagged_spec.mpr ⟨live,h.symm⟩,by simp⟩)

private theorem keys_nonempty {d : Data} {k : Choice} (hk : k ∈ keys (tagged d)) : block (tagged d) k ≠ [] := by
  obtain ⟨⟨j,a⟩,seen,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
  have spec := tagged_spec.mp seen
  exact List.ne_nil_of_mem (block_spec.mpr ⟨spec.1,spec.2.symm⟩)

private theorem class_mem_keys {d : Data} {a : Choice} (ha : a ∈ d.2.2) : classOf d a ∈ keys (tagged d) :=
  List.mem_dedup.mpr (List.mem_map_of_mem (tagged_spec.mpr ⟨ha,rfl⟩))

theorem shape_spec {d : Data} (cert : shape d (tagged d) = true) {a b : Choice}
    (ha : a ∈ d.2.2) (hb : b ∈ d.2.2) :
    coherent d.2.1 a b = true ↔ a = b ∨ classOf d a ≠ classOf d b := by
  have pa : (classOf d a,a) ∈ tagged d := tagged_spec.mpr ⟨ha,rfl⟩
  have pb : (classOf d b,b) ∈ tagged d := tagged_spec.mpr ⟨hb,rfl⟩
  have hit := List.all_eq_true.mp (List.all_eq_true.mp cert _ pa) _ pb
  have equal : coherent d.2.1 a b = (a == b || classOf d a != classOf d b) := beq_iff_eq.mp hit
  rw [equal]
  simp

private theorem mem_grid_cons {c : List Choice} {cs : Cells} {q : List Choice} :
    q ∈ grid (c :: cs) ↔ ∃ a ∈ c, ∃ rest ∈ grid cs, a :: rest = q := by
  simp only [grid,List.mem_flatMap,List.mem_map]

private theorem grid_offer {cs : Cells} {s : List Choice} (hs : s ∈ grid cs) {a : Choice} (ha : a ∈ s) :
    ∃ c ∈ cs, a ∈ c := by
  induction cs generalizing s with
  | nil =>
    have eq : s = [] := List.mem_singleton.mp hs
    simp [eq] at ha
  | cons c cs ih =>
    obtain ⟨b,hb,rest,hr,rfl⟩ := mem_grid_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | later
    · exact ⟨c,by simp,hb⟩
    · obtain ⟨r,hc,inside⟩ := ih hr later
      exact ⟨r,List.mem_cons_of_mem _ hc,inside⟩

private theorem grid_hits_cell {cs : Cells} {s : List Choice} (hs : s ∈ grid cs) {c : List Choice} (hc : c ∈ cs) :
    ∃ a ∈ s, a ∈ c := by
  induction cs generalizing s with
  | nil => simp at hc
  | cons cell cs ih =>
    obtain ⟨a,ha,rest,hr,rfl⟩ := mem_grid_cons.mp hs
    rcases List.mem_cons.mp hc with rfl | later
    · exact ⟨a,by simp,ha⟩
    · obtain ⟨b,hb,there⟩ := ih hr later
      exact ⟨b,List.mem_cons_of_mem _ hb,there⟩

private theorem from_grid_block {d : Data} {ks : List Choice} {s : List Choice}
    (hs : s ∈ grid (ks.map (block (tagged d)))) {a : Choice} (ha : a ∈ s) : a ∈ d.2.2 ∧ classOf d a ∈ ks := by
  obtain ⟨cell,found,inside⟩ := grid_offer hs ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp found
  have spec := block_spec.mp inside
  exact ⟨spec.1,spec.2.symm ▸ hk⟩

private theorem grid_coherent {d : Data} (cert : shape d (tagged d) = true) {ks : List Choice}
    (distinct : ks.Nodup) {s : List Choice} (hs : s ∈ grid (ks.map (block (tagged d)))) :
    ∀ a ∈ s, ∀ b ∈ s, coherent d.2.1 a b = true := by
  induction ks generalizing s with
  | nil =>
    have eq : s = [] := List.mem_singleton.mp hs
    simp [eq]
  | cons k ks ih =>
    obtain ⟨a,ha,rest,hr,rfl⟩ := mem_grid_cons.mp hs
    have nodup := List.nodup_cons.mp distinct
    have first := block_spec.mp ha
    have outer (b : Choice) (hb : b ∈ rest) : coherent d.2.1 a b = true := by
      have here := from_grid_block hr hb
      have differs : classOf d a ≠ classOf d b := fun same => nodup.1 ((same.symm.trans first.2) ▸ here.2)
      exact (shape_spec cert first.1 here.1).mpr (Or.inr differs)
    intro x hx y hy
    rcases List.mem_cons.mp hx with hx | fromX <;> rcases List.mem_cons.mp hy with hy | fromY
    · subst x y
      simp [coherent]
    · subst x
      exact outer y fromY
    · subst y
      exact (Critical.coherent_symm d.2.1 x a).trans (outer x fromX)
    · exact ih nodup.2 hr x fromX y fromY

private theorem extend_grid {d : Data} (cert : shape d (tagged d) = true) (q : List Choice)
    (present : ∀ a ∈ q, a ∈ d.2.2) (fit : ∀ a ∈ q, ∀ b ∈ q, coherent d.2.1 a b = true)
    (ks : List Choice) (live : ks ⊆ keys (tagged d)) :
    ∃ s ∈ grid (ks.map (block (tagged d))), ∀ a ∈ q, classOf d a ∈ ks → a ∈ s := by
  classical
  induction ks with
  | nil => exact ⟨[],by simp [grid],by simp⟩
  | cons k ks ih =>
    obtain ⟨tail,htail,keeps⟩ := ih (fun _ h => live (List.mem_cons_of_mem _ h))
    have selected : ∃ a ∈ block (tagged d) k, ∀ b ∈ q, classOf d b = k → b = a := by
      by_cases existsHere : ∃ a ∈ q, classOf d a = k
      · obtain ⟨a,ha,label⟩ := existsHere
        refine ⟨a,block_spec.mpr ⟨present a ha,label⟩,fun b hb h => ?_⟩
        rcases (shape_spec cert (present b hb) (present a ha)).mp (fit b hb a ha) with eq | notSame
        · exact eq
        · exact (notSame (h.trans label.symm)).elim
      · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (keys_nonempty (live (List.mem_cons_self (a := k))))
        exact ⟨a,ha,fun b hb label => (existsHere ⟨b,hb,label⟩).elim⟩
    obtain ⟨a,ha,unique⟩ := selected
    refine ⟨a :: tail,mem_grid_cons.mpr ⟨a,ha,tail,htail,rfl⟩,fun b hb hk => ?_⟩
    rcases List.mem_cons.mp hk with here | later
    · exact List.mem_cons.mpr (Or.inl (unique b hb here))
    · exact List.mem_cons_of_mem _ (keeps b hb later)

theorem coherent_iff_grid {d : Data} (cert : shape d (tagged d) = true) :
    AllCoherent d ↔ ∀ s ∈ grid (cells (tagged d)), Helly.Common d.1.2.1 (supports d.1) s := by
  constructor
  · intro all s hs
    exact all s (fun _ ha => (from_grid_block hs ha).1) (grid_coherent cert (List.nodup_dedup _) hs)
  · intro all q live fit
    obtain ⟨s,hs,cover⟩ := extend_grid cert q live fit (keys (tagged d)) (fun _ h => h)
    obtain ⟨w,hw,choice⟩ := all s hs
    exact ⟨w,hw,fun a ha => choice a (cover a ha (class_mem_keys (live a ha)))⟩

theorem grid_length (cs : Cells) : (grid cs).length = volume cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [grid,volume,List.length_flatMap,List.map_const',List.sum_replicate,ih]

private theorem grid_nodup {cs : Cells} (parts : ∀ c ∈ cs, c.Nodup) : (grid cs).Nodup := by
  induction cs with
  | nil => simp [grid]
  | cons c cs ih =>
    rw [grid,List.nodup_flatMap]
    have rest : (grid cs).Nodup := ih (fun p hp => parts p (List.mem_cons_of_mem _ hp))
    refine ⟨fun a _ => rest.map (fun x y same => (List.cons.inj same).2),?_⟩
    apply (parts c (by simp)).imp
    intro a b apart
    apply List.disjoint_left.mpr
    intro row h₁ h₂
    obtain ⟨x,_,e₁⟩ := List.mem_map.mp h₁
    obtain ⟨y,_,e₂⟩ := List.mem_map.mp h₂
    exact apart ((List.cons.inj (e₁.trans e₂.symm)).1)

private theorem blocks_nodup {d : Data} {c : List Choice} (hc : c ∈ cells (tagged d)) : c.Nodup := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
  have sub : (block (tagged d) k).Sublist ((tagged d).map Prod.snd) := List.filter_sublist.map Prod.snd
  apply sub.nodup
  have original : ((tagged d).map Prod.snd) = d.2.2.dedup := by simp [tagged,List.map_map,Function.comp_def]
  exact original.symm ▸ List.nodup_dedup _

private theorem section_nodup {d : Data} {cs : Cells} (parts : ∀ c ∈ cs, c.Nodup)
    (w : Lit) : (grid (sections d cs w)).Nodup := by
  apply grid_nodup
  intro c hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  exact List.filter_sublist.nodup (parts p hp)

theorem grid_sections_spec {d : Data} {cs : Cells} {w : Lit} {s : List Choice} :
    s ∈ grid (sections d cs w) ↔ s ∈ grid cs ∧ ∀ a ∈ s, supports d.1 w a = true := by
  induction cs generalizing s with
  | nil =>
    change s ∈ ([[]] : List (List Choice)) ↔ s ∈ ([[]] : List (List Choice)) ∧ _
    constructor
    · intro hs
      exact ⟨hs,by simp [List.mem_singleton.mp hs]⟩
    · exact And.left
  | cons c cs ih =>
    constructor
    · intro hs
      obtain ⟨a,he,rest,hr,rfl⟩ := mem_grid_cons.mp hs
      obtain ⟨ha,good⟩ := List.mem_filter.mp he
      obtain ⟨there,tail⟩ := ih.mp hr
      refine ⟨mem_grid_cons.mpr ⟨a,ha,rest,there,rfl⟩,fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | later
      · exact good
      · exact tail b later
    · rintro ⟨hs,vals⟩
      obtain ⟨a,ha,rest,hr,rfl⟩ := mem_grid_cons.mp hs
      exact mem_grid_cons.mpr ⟨a,List.mem_filter.mpr ⟨ha,vals a (by simp)⟩,rest,
        ih.mpr ⟨hr,fun b hb => vals b (List.mem_cons_of_mem _ hb)⟩,rfl⟩

private theorem grid_with_choices {cs : Cells} {p : Choice → Prop}
    (available : ∀ c ∈ cs, ∃ a ∈ c, p a) : ∃ s ∈ grid cs, ∀ a ∈ s, p a := by
  induction cs with
  | nil => exact ⟨[],by simp [grid],by simp⟩
  | cons c cs ih =>
    obtain ⟨a,ha,good⟩ := available c (by simp)
    obtain ⟨tail,ht,valid⟩ := ih (fun k hk => available k (List.mem_cons_of_mem _ hk))
    refine ⟨a :: tail,mem_grid_cons.mpr ⟨a,ha,tail,ht,rfl⟩,fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | later
    · exact good
    · exact valid b later

theorem separated_exact {d : Data} {cs : Cells} {w v : Lit} :
    separated d cs w v = true ↔ List.Disjoint (grid (sections d cs w)) (grid (sections d cs v)) := by
  constructor
  · intro apart
    apply List.disjoint_left.mpr
    intro s left right
    obtain ⟨c,hc,no⟩ := List.any_eq_true.mp apart
    have p := grid_sections_spec.mp left
    have q := grid_sections_spec.mp right
    obtain ⟨a,inS,inCell⟩ := grid_hits_cell p.1 hc
    have yes : c.any (fun a => supports d.1 w a && supports d.1 v a) = true :=
      List.any_eq_true.mpr ⟨a,inCell,Bool.and_eq_true_iff.mpr ⟨p.2 a inS,q.2 a inS⟩⟩
    simp [yes] at no
  · intro apart
    apply Bool.eq_true_of_not_eq_false
    intro no
    have available (c : List Choice) (hc : c ∈ cs) :
        ∃ a ∈ c, supports d.1 w a = true ∧ supports d.1 v a = true := by
      have yes : c.any (fun a => supports d.1 w a && supports d.1 v a) = true := by
        apply Bool.eq_true_of_not_eq_false
        intro miss
        have separatedNow : separated d cs w v = true := List.any_eq_true.mpr ⟨c,hc,by simp [miss]⟩
        exact Bool.false_ne_true (no.symm.trans separatedNow)
      obtain ⟨a,ha,both⟩ := List.any_eq_true.mp yes
      exact ⟨a,ha,Bool.and_eq_true_iff.mp both⟩
    obtain ⟨s,hs,good⟩ := grid_with_choices available
    exact (List.disjoint_left.mp apart) (grid_sections_spec.mpr ⟨hs,fun a ha => (good a ha).1⟩)
      (grid_sections_spec.mpr ⟨hs,fun a ha => (good a ha).2⟩)

private def coveredList (d : Data) (cs : Cells) : List (List Choice) :=
  d.1.2.1.dedup.flatMap (fun w => grid (sections d cs w))

private theorem covered_length (d : Data) (cs : Cells) : (coveredList d cs).length = coveredVolume d cs := by
  simp [coveredList,coveredVolume,List.length_flatMap,grid_length]

private theorem covered_spec {d : Data} {cs : Cells} {s : List Choice} :
    s ∈ coveredList d cs ↔ s ∈ grid cs ∧ Helly.Common d.1.2.1 (supports d.1) s := by
  constructor
  · intro live
    obtain ⟨w,hw,found⟩ := List.mem_flatMap.mp live
    have info := grid_sections_spec.mp found
    exact ⟨info.1,⟨w,List.mem_dedup.mp hw,info.2⟩⟩
  · rintro ⟨hs,w,hw,good⟩
    exact List.mem_flatMap.mpr ⟨w,List.mem_dedup.mpr hw,grid_sections_spec.mpr ⟨hs,good⟩⟩

private theorem covered_nodup {d : Data} {cs : Cells} (parts : ∀ c ∈ cs, c.Nodup) (pass : disjoint d cs = true) :
    (coveredList d cs).Nodup := by
  rw [coveredList,List.nodup_flatMap]
  refine ⟨fun w _ => section_nodup parts w,?_⟩
  apply List.Pairwise.imp_of_mem _ (List.nodup_dedup d.1.2.1)
  intro x y hx hy distinct
  have test := List.all_eq_true.mp (List.all_eq_true.mp pass x hx) y hy
  have sep : separated d cs x y = true := by simpa [distinct] using test
  exact separated_exact.mp sep

theorem count_exact {d : Data} {cs : Cells} (parts : ∀ c ∈ cs, c.Nodup) (pass : disjoint d cs = true) :
    coveredVolume d cs = volume cs ↔ ∀ s ∈ grid cs, Helly.Common d.1.2.1 (supports d.1) s := by
  have covered := covered_nodup parts pass
  have total := grid_nodup parts
  have sub : coveredList d cs ⊆ grid cs := fun _ h => (covered_spec.mp h).1
  constructor
  · intro eq s hs
    have length : (coveredList d cs).length = (grid cs).length := by rw [covered_length,grid_length,eq]
    have live : s ∈ coveredList d cs := by
      by_contra missing
      have nodup : (s :: coveredList d cs).Nodup := List.nodup_cons.mpr ⟨missing,covered⟩
      have le := nodup.length_le_of_subset (fun a ha => (List.mem_cons.mp ha).elim (fun e => e ▸ hs) (fun h => sub h))
      simp only [List.length_cons] at le
      omega
    exact (covered_spec.mp live).2
  · intro all
    have other : grid cs ⊆ coveredList d cs := fun _ hs => covered_spec.mpr ⟨hs,all _ hs⟩
    rw [← covered_length,← grid_length]
    exact le_antisymm (covered.length_le_of_subset sub) (total.length_le_of_subset other)

theorem inspect_exact {d : Data} {b : Bool} (hit : inspect d = some b) : b = true ↔ AllCoherent d := by
  let ts := tagged d
  let cs := cells ts
  change (if shape d ts && disjoint d cs then some (coveredVolume d cs == volume cs) else none) = some b at hit
  split at hit
  · rename_i ready
    obtain ⟨cert,apart⟩ := Bool.and_eq_true_iff.mp ready
    have bit := Option.some.inj hit
    rw [← bit,beq_iff_eq]
    exact (count_exact (fun _ h => blocks_nodup h) apart).trans (coherent_iff_grid cert).symm
  · contradiction

theorem inspect_wide_exact {d : Data} {b : Bool} (hit : inspectWide d = some b) : b = true ↔ AllCoherent d := by
  cases h : inspect d with
  | none => exact EdgeNeighborhood.inspect_wide_exact (by simpa only [inspectWide,h,Option.orElse_none] using hit)
  | some bit =>
    have eq : bit = b := by simpa only [inspectWide,h,Option.orElse_some,Option.some.injEq] using hit
    exact eq ▸ inspect_exact h

theorem resolves_sound {d : Data} {t : Triple} {z : Witnesses} (pass : resolves d t z = true) : TailLift d t z := by
  let compact := MaximalSupports.compress (narrow d t z)
  change (if compact.1.2.1.length ≤ 3 then short compact else inspectWide compact == some true) = true at pass
  apply narrow_exact.mp
  apply (MaximalSupports.compress_all_coherent (narrow d t z)).mp
  change AllCoherent compact
  by_cases width : compact.1.2.1.length ≤ 3
  · exact all_coherent_of_short width (by simpa only [ite_eq_left width] using pass)
  · have result : inspectWide compact = some true := beq_iff_eq.mp (by simpa only [ite_eq_right width] using pass)
    exact (inspect_wide_exact result).mp rfl

theorem refined_project_exact {s : State} {r : Domain} (unique : Unique s) (used : r ∈ s.1)
    (nonempty : r.1 ≠ []) (pass : refined s r = true) : Model (project s r) ↔ Model s :=
  refined_with_project_exact resolves_sound unique used nonempty pass

theorem advance_exact {s : State} (unique : Unique s) : Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  by_cases empty : ChoicePair.emptyDomain s = true
  · simpa [advance,empty] using unique
  cases selected : pick s with
  | none => simpa [advance,empty,selected] using unique
  | some r =>
    have seen := List.mem_of_find?_eq_some selected
    have nonempty : r.1 ≠ [] := fun eq => empty (List.any_eq_true.mpr ⟨r,seen,by simp [eq]⟩)
    rw [advance,ite_eq_right empty,selected]
    refine ⟨project_unique unique,?_⟩
    rcases Bool.or_eq_true_iff.mp (List.find?_some selected : eligible s r = true) with old | added
    · exact project_exact unique seen nonempty ((Local.eligible_eq s r) ▸ old)
    · exact refined_project_exact unique seen nonempty added

theorem sweep_exact {s : State} (unique : Unique s) : Unique (sweep s) ∧ (Model (sweep s) ↔ Model s) := by
  have invariant (n : Nat) : Unique (advance^[n] s) ∧ (Model (advance^[n] s) ↔ Model s) := by
    induction n with
    | zero => exact ⟨unique,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have step := advance_exact ih.1
      exact ⟨step.1,step.2.trans ih.2⟩
  exact invariant _

theorem finish_exact {s : State} (unique : Unique s) {b : Bool} (out : finish s = some b) :
    b = true ↔ ¬ Model s :=
  (ChoicePair.residual_exact out).trans (not_congr (sweep_exact unique).2)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage

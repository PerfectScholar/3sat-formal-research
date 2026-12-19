import ResidualScopedParallelProjectionNative
import ResidualPhaseComponentWidthNative

/-! For a fixed exterior, co-occurrence components determine the wide-row coverage test. -/
namespace CanonicalResidual.ScopedComponentProjection

open Cslib.Logic.PL
open ScopedParallelProjection (Problem Covered)
open TwoTerminal (Names Ends Region Allowed localRows outsideRows mem_local mem_outside)
open ParallelProjection (Presentation interiors mem_interiors)
open ProjectionWidth.Component (zone zones links equalityRows rowLinks)

def strip (scope : Names) (r : Clause Nat) : Clause Nat := r.filter (fun l => !scope.contains l.1)
def stripped (p : Problem) : CNF Nat := p.1.map (strip p.2)
def livePorts (p : Problem) : Names := p.1.distinctVars.filter p.2.contains
def components (p : Problem) : List Names := zones (stripped p)
def boundary (p : Problem) (s : Names) : Names := (localRows p.1 s).distinctVars.filter p.2.contains

theorem mem_stripped {p : Problem} {v : Nat} :
    v ∈ (stripped p).distinctVars ↔ v ∈ p.1.distinctVars ∧ v ∉ p.2 := by
  simp only [CNF.mem_distinctVars,CNF.mem_vars]
  constructor
  · rintro ⟨r,hr,b,hl⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨literal,off⟩ := List.mem_filter.mp hl
    exact ⟨⟨q,hq,b,literal⟩,by simpa using off⟩
  · rintro ⟨⟨r,hr,b,hl⟩,off⟩
    exact ⟨strip p.2 r,List.mem_map_of_mem hr,b,List.mem_filter.mpr ⟨hl,by simpa using off⟩⟩

theorem mem_livePorts {p : Problem} {v : Nat} :
    v ∈ livePorts p ↔ v ∈ p.1.distinctVars ∧ v ∈ p.2 := by simp [livePorts,List.mem_filter]

theorem mem_boundary {p : Problem} {s : Names} {v : Nat} :
    v ∈ boundary p s ↔ v ∈ (localRows p.1 s).distinctVars ∧ v ∈ p.2 := by
  simp [boundary,List.mem_filter]

private theorem boundary_live {p : Problem} {s : Names} : boundary p s ⊆ livePorts p := by
  intro v hv
  obtain ⟨here,scope⟩ := mem_boundary.mp hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp here)
  exact mem_livePorts.mpr ⟨CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,b,hl⟩),scope⟩

private theorem component_origin {p : Problem} {s : Names} (hs : s ∈ components p) :
    ∃ v ∈ (stripped p).distinctVars, zone (stripped p) (links (stripped p)) v = s :=
  List.mem_map.mp (List.mem_dedup.mp hs)

private theorem component_facts {p : Problem} {s : Names} (hs : s ∈ components p) :
    s ≠ [] ∧ s.Nodup ∧ ∀ v ∈ s, v ∈ p.1.distinctVars ∧ v ∉ p.2 := by
  obtain ⟨v,hv,rfl⟩ := component_origin hs
  exact ⟨List.ne_nil_of_mem (ProjectionWidth.Component.zone_seed hv),
    (CNF.nodup_distinctVars _).filter _,fun x hx => mem_stripped.mp (ProjectionWidth.Component.zone_mem.mp hx).1⟩

theorem component_closes {p : Problem} {s : Names} (hs : s ∈ components p)
    {r : Clause Nat} (hr : r ∈ localRows p.1 s) {l : Literal Nat} (hl : l ∈ r) :
    l.1 ∈ s ∨ l.1 ∈ boundary p s := by
  by_cases port : l.1 ∈ p.2
  · exact .inr (mem_boundary.mpr ⟨CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩),port⟩)
  · obtain ⟨original,m,hm,inside⟩ := mem_local.mp hr
    have hmOff := ((component_facts hs).2.2 _ inside).2
    obtain ⟨v,_,rfl⟩ := component_origin hs
    exact .inl (ProjectionWidth.Component.zone_holds_row
      (List.mem_map_of_mem (f := strip p.2) original)
      (List.mem_filter.mpr ⟨hm,by simpa using hmOff⟩)
      (List.mem_filter.mpr ⟨hl,by simpa using port⟩) inside)

private theorem zone_least {p : Problem} {q : Region} {v : Nat}
    (start : v ∈ q.2) (guard : ScopedParallelProjection.inScope p.2 q = true)
    {k : Nat} (valid : Allowed p.1 k q.1 q.2) :
    zone (stripped p) (links (stripped p)) v ⊆ q.2 := by
  obtain ⟨left,right,_⟩ := ScopedParallelProjection.inScope_iff.mp guard
  let a := q.2.contains
  have respects : (links (stripped p)).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨u,hu,hbase⟩ := List.mem_flatMap.mp hr
    obtain ⟨l,hl,found⟩ := List.mem_flatMap.mp hbase
    rcases u with _ | ⟨hd,tl⟩
    · simp at hl
    have inWhole : l ∈ hd::tl := List.mem_cons_of_mem _ hl
    obtain ⟨original,listed,same⟩ := List.mem_map.mp hu
    have hhead : hd ∈ strip p.2 original := same.symm ▸ List.mem_cons_self
    have hlit : l ∈ strip p.2 original := same.symm ▸ inWhole
    obtain ⟨headRow,headOff⟩ := List.mem_filter.mp hhead
    obtain ⟨litRow,litOff⟩ := List.mem_filter.mp hlit
    have crosses {first second : Literal Nat} (hf : first ∈ original) (hs : second ∈ original)
        (offSecond : second.1 ∉ p.2) (hit : first.1 ∈ q.2) : second.1 ∈ q.2 := by
      exact (valid.2.2.2.2.2.2 _ (mem_local.mpr ⟨listed,first,hf,hit⟩) second hs).resolve_right
        (fun side => side.elim (fun eq => offSecond (eq ▸ left)) (fun eq => offSecond (eq ▸ right)))
    have values : a hd.1 = a l.1 := by
      apply Bool.eq_iff_iff.mpr
      simp only [a,List.contains_iff_mem]
      exact ⟨crosses headRow litRow (by simpa using litOff),crosses litRow headRow (by simpa using headOff)⟩
    exact (CNF.eval_eq_true_iff ..).mp ((ProjectionWidth.Component.equalityRows_eval ..).mpr values) _ found
  intro w hw
  have equal := (ProjectionWidth.Component.zone_mem.mp hw).2 a respects
  exact List.contains_iff_mem.mp (equal.symm.trans (List.contains_iff_mem.mpr start))

private theorem boundary_of_sub {p : Problem} {q : Region} {s : Names}
    (sub : s ⊆ q.2) (scopeOK : ScopedParallelProjection.inScope p.2 q = true)
    {k : Nat} (ok : Allowed p.1 k q.1 q.2) :
    boundary p s ⊆ [q.1.1,q.1.2] := by
  have outside := (ScopedParallelProjection.inScope_iff.mp scopeOK).2.2
  intro v hv
  obtain ⟨inPart,port⟩ := mem_boundary.mp hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp inPart)
  obtain ⟨original,l,used,hit⟩ := mem_local.mp hr
  have qRow : r ∈ localRows p.1 q.2 := mem_local.mpr ⟨original,l,used,sub hit⟩
  have pair := (ok.2.2.2.2.2.2 r qRow (v,b) hl).resolve_left (fun h => outside v h port)
  simpa using pair

def fill (b pool : Names) : Names := b ++ pool.filter (fun v => !b.contains v)

def firstTwo (xs : Names) : Option Ends :=
  (xs[0]?).bind (fun u => (xs[1]?).map (fun v => (u,v)))

def choose (b pool : Names) : Option Ends :=
  if b.length ≤ 2 then firstTwo (fill b pool) else none

private theorem firstTwo_spec {xs : Names} {e : Ends} (h : firstTwo xs = some e) :
    ∃ tail, xs = e.1::e.2::tail := by
  cases xs with
  | nil => simp [firstTwo] at h
  | cons x xs =>
    cases xs with
    | nil => simp [firstTwo] at h
    | cons y tail =>
      have eq : (x,y) = e := Option.some.inj h
      exact ⟨tail,by rw [← eq]⟩

theorem choose_spec {b pool : Names} {e : Ends} (unique : pool.Nodup) (smallUnique : b.Nodup)
    (sub : b ⊆ pool) (got : choose b pool = some e) :
    e.1 ≠ e.2 ∧ e.1 ∈ pool ∧ e.2 ∈ pool ∧ b ⊆ [e.1,e.2] := by
  have size : b.length ≤ 2 := by by_contra no; simp [choose,no] at got
  have hit : firstTwo (fill b pool) = some e := by simpa [choose,size] using got
  obtain ⟨tail,eq⟩ := firstTwo_spec hit
  have all : fill b pool ⊆ pool := by
    intro v hv
    rcases List.mem_append.mp hv with here | rest
    · exact sub here
    · exact (List.mem_filter.mp rest).1
  have nd : (fill b pool).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨smallUnique,unique.filter _,fun x hx y hy equal =>
      (by simpa [← equal] using (List.mem_filter.mp hy).2 : x ∉ b) hx⟩
  rw [eq] at nd
  refine ⟨fun same => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl same)),?_,?_,?_⟩
  · exact all (eq.symm ▸ List.mem_cons_self)
  · exact all (eq.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  · cases b with
    | nil => simp
    | cons x b =>
      cases b with
      | nil =>
        have fst : x = e.1 := (List.cons.inj eq).1
        simp [fst]
      | cons y b =>
        have rb : b = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
        subst b
        have read := List.cons.inj eq
        have snd := (List.cons.inj read.2).1
        simp [read.1,snd]

private theorem choose_exists {b pool : Names} (unique : pool.Nodup)
    (size : b.length ≤ 2) (wide : 2 ≤ pool.length) : ∃ e, choose b pool = some e := by
  have subset : pool ⊆ fill b pool := by
    intro v hv
    by_cases hit : v ∈ b
    · exact List.mem_append_left _ hit
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hv,by simpa using hit⟩)
  have more := wide.trans (unique.length_le_of_subset subset)
  cases h : fill b pool with
  | nil => simp [h] at more
  | cons x rest =>
    cases rest with
    | nil => simp [h] at more
    | cons y tail => exact ⟨(x,y),by simp [choose,size,h,firstTwo]⟩

def offer (k : Nat) (p : Problem) (s : Names) : Option Region :=
  if s.length ≤ k then (choose (boundary p s) (livePorts p)).map (fun ports => (ports,s)) else none

theorem offer_iff (k : Nat) (p : Problem) (s : Names) :
    (offer k p s).isSome = true ↔ s.length ≤ k ∧ (boundary p s).length ≤ 2 ∧ 2 ≤ (livePorts p).length := by
  have unique : (livePorts p).Nodup := (CNF.nodup_distinctVars _).filter _
  constructor
  · intro found
    have cap : s.length ≤ k := by by_contra no; simp [offer,no] at found
    cases selected : choose (boundary p s) (livePorts p) with
    | none => simp [offer,cap,selected] at found
    | some e =>
      have h : (boundary p s).length ≤ 2 := by by_contra no; simp [choose,no] at selected
      obtain ⟨apart,hL,hR,_⟩ := choose_spec unique ((CNF.nodup_distinctVars _).filter _) boundary_live selected
      have distinct : ([e.1,e.2] : Names).Nodup := by simp [apart]
      exact ⟨cap,h,distinct.length_le_of_subset (by
        intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        exact hv.elim (· ▸ hL) (· ▸ hR))⟩
  · rintro ⟨cap,small,wide⟩
    obtain ⟨e,selected⟩ := choose_exists unique small wide
    simp [offer,cap,selected]

def discover (k : Nat) (p : Problem) : List Region :=
  (components p).filterMap (offer k p)

theorem selected_components_sublist (k : Nat) (p : Problem) :
    ((discover k p).map Prod.snd).Sublist (components p) := by
  have sub (sets : List Names) : ((sets.filterMap (offer k p)).map Prod.snd).Sublist sets := by
    induction sets with
    | nil => exact List.Sublist.slnil
    | cons s sets ih =>
      cases h : offer k p s with
      | none => simpa [List.filterMap_cons,h] using ih.cons s
      | some q =>
        have output : q.2 = s := by
          have cap : s.length ≤ k := by by_contra no; simp [offer,no] at h
          obtain ⟨e,_,eq⟩ : ∃ e, choose (boundary p s) (livePorts p) = some e ∧ (e,s) = q := by
            simpa [offer,cap,Option.map_eq_some_iff] using h
          exact (congrArg Prod.snd eq).symm
        simpa [List.filterMap_cons,h,output] using ih.cons_cons s
  exact sub (components p)

theorem selected_components_nodup (k : Nat) (p : Problem) :
    (((discover k p).map Prod.snd)).Nodup :=
  (List.nodup_dedup _).sublist (selected_components_sublist k p)

def assemble (k : Nat) (p : Problem) : Presentation := (p.1,discover k p)
def prepare (k : Nat) (p : Problem) : CNF Nat := ParallelProjection.project k (assemble k p)

private theorem offer_spec {k : Nat} {p : Problem} {s : Names} {q : Region}
    (hs : s ∈ components p) (offered : offer k p s = some q) :
    Allowed p.1 k q.1 q.2 ∧ q.1.1 ∈ p.1.distinctVars ∧ q.1.2 ∈ p.1.distinctVars ∧
      ScopedParallelProjection.inScope p.2 q = true := by
  have cap : s.length ≤ k := by by_contra no; simp [offer,no] at offered
  obtain ⟨ends,chosen,rfl⟩ : ∃ e, choose (boundary p s) (livePorts p) = some e ∧ (e,s) = q := by
    simpa [offer,cap,Option.map_eq_some_iff] using offered
  obtain ⟨neq,left,right,cover⟩ := choose_spec ((CNF.nodup_distinctVars _).filter _)
    ((CNF.nodup_distinctVars _).filter _) boundary_live chosen
  have hL := mem_livePorts.mp left
  have hR := mem_livePorts.mp right
  obtain ⟨nonempty,_,vars⟩ := component_facts hs
  have hClosed : TwoTerminal.Closed p.1 ends s := by
    intro r hr l hl
    rcases component_closes hs hr hl with x | x
    · exact .inl x
    · exact .inr (by simpa using cover x)
  exact ⟨⟨neq,fun h => (vars _ h).2 hL.2,fun h => (vars _ h).2 hR.2,
    nonempty,fun v hv => (vars v hv).1,cap,hClosed⟩,hL.1,hR.1,
    ScopedParallelProjection.inScope_iff.mpr ⟨hL.2,hR.2,fun v hv => (vars v hv).2⟩⟩

private theorem discover_spec {k : Nat} {p : Problem} {q : Region} (hq : q ∈ discover k p) :
    Allowed p.1 k q.1 q.2 ∧ q.1.1 ∈ p.1.distinctVars ∧ q.1.2 ∈ p.1.distinctVars ∧
      ScopedParallelProjection.inScope p.2 q = true := by
  obtain ⟨s,hs,found⟩ := List.mem_filterMap.mp hq
  exact offer_spec hs found

theorem valid (k : Nat) (p : Problem) : ScopedParallelProjection.Valid k (assemble k p) := by
  refine ⟨fun q hq => (discover_spec hq).1,fun q hq => ?_⟩
  obtain ⟨left,right,_⟩ := ScopedParallelProjection.inScope_iff.mp (discover_spec hq).2.2.2
  have off (v : Nat) (scope : v ∈ p.2) : v ∉ interiors (discover k p) := by
    intro yes
    obtain ⟨r,hr,here⟩ := mem_interiors.mp yes
    exact (ScopedParallelProjection.inScope_iff.mp (discover_spec hr).2.2.2).2.2 v here scope
  exact ⟨off _ left,off _ right⟩

theorem prepare_exact (k : Nat) (p : Problem) (a : Nat → Bool) :
    (prepare k p).eval a = true ↔ ∃ w : Nat → Bool,
      (∀ v ∉ interiors (discover k p), w v = a v) ∧ p.1.eval w = true :=
  ScopedParallelProjection.project_exact (valid k p) a

theorem cover_seed {k : Nat} {p : Problem} {q : Region} {seed : Nat}
    (left : q.1.1 ∈ p.1.distinctVars) (right : q.1.2 ∈ p.1.distinctVars)
    (start : seed ∈ q.2) (scopeOK : ScopedParallelProjection.inScope p.2 q = true)
    (ok : Allowed p.1 k q.1 q.2) : seed ∈ interiors (discover k p) := by
  let s := zone (stripped p) (links (stripped p)) seed
  obtain ⟨lp,rp,away⟩ := ScopedParallelProjection.inScope_iff.mp scopeOK
  have seedLive := mem_stripped.mpr ⟨ok.2.2.2.2.1 start,away seed start⟩
  have hs : s ∈ components p := ProjectionWidth.Component.zone_in_zones seedLive
  have sub := zone_least start scopeOK ok
  have cap : s.length ≤ k := ((component_facts hs).2.1.length_le_of_subset sub).trans ok.2.2.2.2.2.1
  have small : (boundary p s).length ≤ 2 := by
    have count := ((CNF.nodup_distinctVars (localRows p.1 s)).filter (p.2.contains)).length_le_of_subset
      (boundary_of_sub sub scopeOK ok)
    exact count
  have wide : 2 ≤ (livePorts p).length := by
    have distinct : ([q.1.1,q.1.2] : Names).Nodup := by simp [ok.1]
    exact distinct.length_le_of_subset (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact mem_livePorts.mpr ⟨left,lp⟩
      · exact mem_livePorts.mpr ⟨right,rp⟩)
  have unique : (livePorts p).Nodup := (CNF.nodup_distinctVars _).filter _
  obtain ⟨e,chosen⟩ := choose_exists unique small wide
  have offered : offer k p s = some (e,s) := by simp [offer,cap,chosen]
  exact mem_interiors.mpr ⟨(e,s),List.mem_filterMap.mpr ⟨s,hs,offered⟩,
    ProjectionWidth.Component.zone_seed seedLive⟩

theorem width_iff (k : Nat) (p : Problem) :
    (∀ r ∈ prepare k p, r.length ≤ 2) ↔ Covered k p := by
  constructor
  · intro binary r hr wide
    have touched : ∃ l ∈ r, l.1 ∈ interiors (discover k p) := by
      by_contra no
      have stays : r ∈ outsideRows p.1 (interiors (discover k p)) :=
        mem_outside.mpr ⟨hr,fun l hl on => no ⟨l,hl,on⟩⟩
      exact (not_le_of_gt wide) (binary r (List.mem_append_left _ stays))
    obtain ⟨l,hl,on⟩ := touched
    obtain ⟨q,hq,hit⟩ := mem_interiors.mp on
    obtain ⟨ok,left,right,scopeOK⟩ := discover_spec hq
    exact ⟨q,left,right,scopeOK,ok,l,hl,hit⟩
  · intro cover
    apply ParallelProjection.project_width
    intro r hr
    obtain ⟨original,off⟩ := mem_outside.mp hr
    by_contra! wide
    obtain ⟨q,left,right,scopeOK,good,l,hl,hit⟩ := cover r original wide
    exact off l hl (cover_seed left right hit scopeOK good)

end CanonicalResidual.ScopedComponentProjection

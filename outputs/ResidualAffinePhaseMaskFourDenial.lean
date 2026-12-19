import ResidualAffinePhaseMaskFourDenialQuarters
import ResidualAffinePhaseMaskThreeDenialSolve

/-! The exact four-witness decision combines a half pivot with the tight all-quarter case. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.FourDenial

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Apart deny deny_exact)
open AffineClauseLearning (pin pin_exact)
open PairHalf (holds_cons)
open SharedAffineDenialReplay (Book build mapPin)
open ThreeDenial (Pivot ChoiceTag)

abbrev Feature := ChoiceTag × Bool
abbrev Table := List (Row × Feature)

def feature (p : Book × Row) : Feature :=
  match MinimumClause.trim p with
  | some [] => ((true,none),false)
  | some [l] => ((false,some (mapPin p.1 l,l)),false)
  | some [_,_] => ((false,none),true)
  | _ => ((false,none),false)

theorem feature_tag (p : Book × Row) : (feature p).1 = ThreeDenial.label p := by
  cases hit : MinimumClause.trim p with
  | none => simp [feature,ThreeDenial.label,hit]
  | some r =>
    rcases r with _ | ⟨a,as⟩
    · simp [feature,ThreeDenial.label,hit]
    rcases as with _ | ⟨b,bs⟩
    · simp [feature,ThreeDenial.label,hit]
    cases bs <;> simp [feature,ThreeDenial.label,hit]

private theorem feature_quarter (p : Book × Row) :
    (feature p).2 = true ↔ ∃ a b : Literal Nat, MinimumClause.trim p = some [a,b] := by
  cases hit : MinimumClause.trim p with
  | none => simp [feature,hit]
  | some r =>
    rcases r with _ | ⟨a,as⟩
    · simp [feature,hit]
    rcases as with _ | ⟨b,bs⟩
    · simp [feature,hit]
    cases bs <;> simp [feature,hit]

private theorem trim_two {F : Equations} {c : Row} (names : SharedAffineDenialReplay.Covers F c) :
    (feature (build F,c)).2 = true ↔
      XORSAT.Satisfiable (deny c ++ F) ∧ (AffineRelativeBasis.select F (deny c)).length = 2 := by
  rw [feature_quarter]
  constructor
  · rintro ⟨a,b,hit⟩
    have live : MinimumClause.live (build F) c = true := by
      by_contra no
      simp [MinimumClause.trim,no] at hit
    exact ⟨(MinimumClause.live_exact names).mp live,(CollectiveDenial.trim_rank names hit).symm⟩
  · rintro ⟨live,rank⟩
    let r := (MinimumClause.selected (build F) c).reverse
    have hit : MinimumClause.trim (build F,c) = some r := by
      rw [MinimumClause.trim,ite_eq_left ((MinimumClause.live_exact names).mpr live)]
    have size := (CollectiveDenial.trim_rank names hit).trans rank
    obtain ⟨a,b,found⟩ := List.length_eq_two.mp size
    exact ⟨a,b,by simpa only [found] using hit⟩

def table (p : Book × CNF Nat) : Table := p.2.map (fun c => (c,feature (p.1,c)))
def tags (t : Table) : List ChoiceTag := t.map (fun row => row.2.1)
def quarters (t : Table) : CNF Nat := (t.filter (fun row => row.2.2)).map Prod.fst

private theorem quarter_mem {F : Equations} {f : CNF Nat} {c : Row}
    (names : ∀ d ∈ f, SharedAffineDenialReplay.Covers F d) :
    c ∈ quarters (table (build F,f)) ↔
      c ∈ f ∧ XORSAT.Satisfiable (deny c ++ F) ∧ (AffineRelativeBasis.select F (deny c)).length = 2 := by
  constructor
  · intro yes
    obtain ⟨row,chosen,rfl⟩ := List.mem_map.mp yes
    obtain ⟨part,agrees⟩ := List.mem_filter.mp chosen
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp part
    exact ⟨used,(trim_two (names r used)).mp agrees⟩
  · rintro ⟨used,rank⟩
    apply List.mem_map.mpr
    exact ⟨(c,feature (build F,c)),List.mem_filter.mpr ⟨List.mem_map_of_mem used,(trim_two (names c used)).mpr rank⟩,rfl⟩

private theorem tags_table (p : Book × CNF Nat) :
    tags (table p) = p.2.map (fun c => ThreeDenial.label (p.1,c)) := by
  simp only [tags,table,List.map_map,Function.comp_def,feature_tag]

private theorem label_pivot {p : Book × Row} {x : Pivot} :
    (ThreeDenial.label p).2 = some x ↔ MinimumClause.trim p = some [x.2] ∧ x.1 = mapPin p.1 x.2 := by
  cases h : MinimumClause.trim p with
  | none => simp [ThreeDenial.label,h]
  | some xs =>
    cases xs with
    | nil => simp [ThreeDenial.label,h]
    | cons l tail =>
      cases tail with
      | nil =>
        simp only [ThreeDenial.label,h,Option.some.injEq,List.cons.injEq,and_true]
        constructor
        · intro eq
          have same := congrArg Prod.snd eq
          exact ⟨same,(congrArg Prod.fst eq).symm.trans (congrArg (mapPin p.1) same)⟩
        · rintro ⟨same,key⟩
          exact Prod.ext ((congrArg (mapPin p.1) same).trans key.symm) same
      | cons r rs => simp [ThreeDenial.label,h]

private theorem pivots_mem {F : Equations} {f : CNF Nat} {x : Pivot} :
    x ∈ (tags (table (build F,f))).filterMap Prod.snd ↔
      ∃ c ∈ f, MinimumClause.trim (build F,c) = some [x.2] ∧ x.1 = mapPin (build F) x.2 := by
  rw [tags_table,List.filterMap_map,List.mem_filterMap]
  exact exists_congr (fun c => and_congr_right' (by simpa only [Function.comp_apply] using
    (label_pivot (p := (build F,c)) (x := x))))

private theorem reads {F : Equations} {c : Row} {l : Literal Nat}
    (names : SharedAffineDenialReplay.Covers F c) (hit : MinimumClause.trim (build F,c) = some [l]) :
    l.1 ∈ XORSAT.labels F ∧ ∀ a : Cofactor.Assignment, F.Holds a → l.eval a = c.eval a := by
  refine ⟨names l ((MinimumClause.trim_sublist hit).subset List.mem_cons_self),fun a on => ?_⟩
  simpa [hit,Clause.eval_cons,Clause.eval_nil] using MinimumClause.trim_exact names on

def branch (p : Query × Pivot) : Bool := ThreeDenial.detects (pin p.2.2 :: p.1.1,p.1.2)

private theorem branch_exact {F : Equations} {f : CNF Nat} {x : Pivot}
    (names : ∀ c ∈ f, SharedAffineDenialReplay.Covers F c) :
    branch ((F,f),x) = true ↔ ThreeDenial.HasCover (pin x.2::F) f := by
  apply ThreeDenial.detects_exact
  intro r hr l hl
  obtain ⟨e,he,vars⟩ := XORSAT.mem_labels.mp (names r hr l hl)
  exact XORSAT.mem_labels.mpr ⟨e,List.mem_cons_of_mem _ he,vars⟩

def halfPivots (t : Table) : List Pivot := ThreeDenial.unique ((tags t).filterMap Prod.snd)

private theorem branch_from {F : Equations} {f : CNF Nat} {c : Row} {l : Literal Nat}
    (names : ∀ c ∈ f, SharedAffineDenialReplay.Covers F c) (live : (build F).2.1 = true)
    (used : c ∈ f) (hit : MinimumClause.trim (build F,c) = some [l])
    (child : ThreeDenial.HasCover (pin l::F) f) :
    ((halfPivots (table (build F,f))).any (fun r => branch ((F,f),r))) = true := by
  let p : Pivot := (mapPin (build F) l,l)
  have seen : p ∈ (tags (table (build F,f))).filterMap Prod.snd := pivots_mem.mpr ⟨c,used,hit,rfl⟩
  obtain ⟨r,half,same⟩ := ThreeDenial.unique_rep seen
  have original := (ThreeDenial.unique_sublist _).subset half
  obtain ⟨d,hd,rit,key⟩ := pivots_mem.mp original
  have eq := (ThreeDenial.keyEqual_exact ..).mpr (same.trans key)
  have matchTruth := (ThreeDenial.key_reads live (reads (names c used) hit).1 (reads (names d hd) rit).1).mp eq
  have boards (a : Cofactor.Assignment) : AffineSystem.Holds (pin l::F) a ↔ AffineSystem.Holds (pin r.2::F) a := by
    rw [holds_cons,holds_cons,pin_exact,pin_exact]
    exact ⟨fun ⟨yes,on⟩ => ⟨(matchTruth a on).symm.trans yes,on⟩,fun ⟨yes,on⟩ => ⟨(matchTruth a on).trans yes,on⟩⟩
  exact List.any_eq_true.mpr ⟨r,half,(branch_exact names).mpr ((ThreeDenial.hasCover_equiv boards f).mp child)⟩

def inspect (p : Query × (Book × Table)) : Bool :=
  if CollectiveDenial.readTags ((tags p.2.2).map ThreeDenial.forget) then true
  else if (halfPivots p.2.2).any (fun r => branch (p.1,r)) then true
  else quarterCover (p.2.1,quarters p.2.2)

def detects (q : Query) : Bool :=
  let b := build q.1
  if b.2.1 then inspect (q,(b,table (b,q.2))) else true

theorem detects_exact {F : Equations} {f : CNF Nat} (names : ∀ c ∈ f, SharedAffineDenialReplay.Covers F c) :
    detects (F,f) = true ↔ HasCover F f := by
  by_cases live : (build F).2.1 = true
  · have positive := (SignedAffineStamps.analyze_live F).mp live
    let data := table (build F,f)
    have tableKinds : (tags data).map ThreeDenial.forget = f.map (fun c => CollectiveDenial.classify (build F,c)) := by
      simp only [data,tags_table,List.map_map,Function.comp_def,ThreeDenial.label_forget]
    have root : CollectiveDenial.readTags ((tags data).map ThreeDenial.forget) = true ↔
        CollectiveDenial.HasCover F f := by
      rw [tableKinds]
      simpa only [CollectiveDenial.detects,live,ite_true] using CollectiveDenial.detects_exact names
    have forQuarters (r : Row) (hr : r ∈ quarters data) : SharedAffineDenialReplay.Covers F r :=
      names r ((quarter_mem names).mp hr).1
    change (if (build F).2.1 then inspect ((F,f),(build F,data)) else true) = true ↔ _
    rw [ite_eq_left live]
    by_cases old : CollectiveDenial.readTags ((tags data).map ThreeDenial.forget) = true
    · exact ⟨fun _ => Or.inl (Or.inl (root.mp old)),fun _ => by simp [inspect,old]⟩
    rw [inspect,ite_eq_right old]
    by_cases half : (halfPivots data).any (fun r => branch ((F,f),r)) = true
    · rw [ite_eq_left half]
      refine ⟨fun _ => ?_,fun _ => rfl⟩
      obtain ⟨p,used,found⟩ := List.any_eq_true.mp half
      have listed := (ThreeDenial.unique_sublist _).subset used
      obtain ⟨c,hc,hit,_⟩ := pivots_mem.mp listed
      exact pivot_sound hc (reads (names c hc) hit).2 ((branch_exact names).mp found)
    · rw [ite_eq_right half,quarterCover_exact forQuarters]
      constructor
      · rintro ⟨g,size,sub,apart⟩
        have rank (r : Row) (hr : r ∈ g) := ((quarter_mem names).mp (sub hr)).2
        exact Or.inr ⟨g,size,fun r hr => ((quarter_mem names).mp (sub hr)).1,
          partition_covers 2 size rank apart⟩
      · intro covered
        rcases covered with (short | ⟨g,size,sub,all⟩)
        · obtain ⟨c,hc,d,hd,e,he,three⟩ := short.resolve_left (fun two => old (root.mpr two))
          obtain ⟨p,hp,l,hit,small⟩ := ThreeDenial.select_pivot names (fun two => old (root.mpr two)) hc hd he three
          exact (half (branch_from names live hp hit (Or.inl small))).elim
        · have atLeast (r : Row) (hr : r ∈ g) : DenialRank.RankAtLeast F r 2 := by
            intro alive
            by_contra! small
            have listed := sub hr
            have positiveRank : 0 < (AffineRelativeBasis.select F (deny r)).length := by
              by_contra! zero
              have dead := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zero)
              apply old
              apply root.mpr
              refine Or.inr (Or.inl ⟨r,listed,fun a base => ?_⟩)
              apply (deny_exact ..).mp
              apply (AffineRelativeBasis.select_exact F (deny r) a base).mp
              simp [dead,AffineSystem.Holds]
            obtain ⟨l,hit⟩ := CollectiveDenial.trim_singleton_of_half (names r listed) ⟨alive,by omega⟩
            have child := pivot_child size sub all hr (reads (names r listed) hit).2
            exact half (branch_from names live listed hit child)
          obtain ⟨ranks,apart⟩ := tight_partition 2 positive size atLeast all
          exact ⟨g,size,fun r hr => (quarter_mem names).mpr ⟨sub hr,ranks r hr⟩,apart⟩
  · have dead : ¬ XORSAT.Satisfiable F := fun yes => live ((SignedAffineStamps.analyze_live F).mpr yes)
    exact ⟨fun _ => Or.inl (Or.inl (Or.inl dead)),fun _ => by simp [detects,live]⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.FourDenial

import ResidualAffinePhaseMaskThreeDenialGeometry

/-! Reuse the two-witness detector on one representative of each pivot half. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ThreeDenial

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (opposite)
open AffineClauseLearning (pin pin_exact)
open SharedAffineDenialReplay (Book build mapPin)
open PairHalf (holds_cons)

abbrev Key := CollectiveDenial.Key
abbrev Pivot := Key × Literal Nat
abbrev ChoiceTag := Bool × Option Pivot

def keyEqual (p : Key × Key) : Bool := (p.1.coeffs == p.2.coeffs) && (p.1.rhs == p.2.rhs)

theorem keyEqual_exact (p q : Key) : keyEqual (p,q) = true ↔ p = q := by
  cases p
  cases q
  simp [keyEqual,beq_iff_eq,Bool.and_eq_true]

theorem key_reads {F : Equations} {l r : Literal Nat}
    (live : (build F).2.1 = true) (hl : l.1 ∈ XORSAT.labels F) (hr : r.1 ∈ XORSAT.labels F) :
    keyEqual (mapPin (build F) l,mapPin (build F) r) = true ↔
      ∀ a : Assignment, F.Holds a → l.eval a = r.eval a := by
  have flipped : (mapPin (build F) (opposite r)).rhs = !(mapPin (build F) r).rhs := by
    have sign (x b : Bool) : (x + (!(!b))) = (!(x + (!b))) := by cases x <;> cases b <;> decide
    exact sign (SharedAffineDenialReplay.lookup (build F).2.2 r.1).rhs r.2
  have coeffs : (mapPin (build F) (opposite r)).coeffs = (mapPin (build F) r).coeffs := rfl
  have flags (p q : Bool) : (p != !q) = (p == q) := by cases p <;> cases q <;> decide
  have rew : CollectiveDenial.opposed (mapPin (build F) l,mapPin (build F) (opposite r)) =
      keyEqual (mapPin (build F) l,mapPin (build F) r) := by
    simp only [CollectiveDenial.opposed,keyEqual,flipped,coeffs,flags]
  have hr' : (opposite r).1 ∈ XORSAT.labels F := hr
  have inv (a : Assignment) : (!((opposite r).eval a)) = r.eval a := by
    cases hv : a r.1 <;> cases hs : r.2 <;> simp [Literal.eval,opposite,hv,hs]
  rw [← rew,CollectiveDenial.opposed_exact live hl hr']
  simp only [inv]

def label (p : Book × Row) : ChoiceTag :=
  match MinimumClause.trim p with
  | some [] => (true,none)
  | some [l] => (false,some (mapPin p.1 l,l))
  | _ => (false,none)

def forget (t : ChoiceTag) : CollectiveDenial.Tag := (t.1,t.2.map Prod.fst)

theorem label_forget (p : Book × Row) : forget (label p) = CollectiveDenial.classify p := by
  cases cut : MinimumClause.trim p with
  | none => simp [forget,label,CollectiveDenial.classify,cut]
  | some r => cases r with
    | nil => simp [forget,label,CollectiveDenial.classify,cut]
    | cons l rs => cases rs <;> simp [forget,label,CollectiveDenial.classify,cut]

private theorem label_hit {p : Book × Row} {t : Pivot} :
    (label p).2 = some t ↔ ∃ l, MinimumClause.trim p = some [l] ∧ t = (mapPin p.1 l,l) := by
  cases cut : MinimumClause.trim p with
  | none => simp [label,cut]
  | some row =>
    cases row with
    | nil => simp [label,cut]
    | cons l tail =>
      cases tail with
      | nil =>
        simp only [label,cut,Option.some.injEq,List.cons.injEq,and_true]
        constructor
        · intro same
          exact ⟨l,rfl,same.symm⟩
        · rintro ⟨_,rfl,same⟩
          exact same.symm
      | cons r tail => simp [label,cut]

def unique (xs : List Pivot) : List Pivot := xs.eraseDupsBy fun p q => keyEqual (p.1,q.1)

theorem unique_sublist (xs : List Pivot) : (unique xs).Sublist xs := List.eraseDupsBy_sublist _

theorem unique_rep {xs : List Pivot} {p : Pivot} (used : p ∈ xs) :
    ∃ q ∈ unique xs, p.1 = q.1 := by
  cases xs with
  | nil => simp at used
  | cons a as =>
    simp only [unique,List.eraseDupsBy_cons]
    by_cases same : keyEqual (p.1,a.1) = true
    · exact ⟨a,List.mem_cons_self,(keyEqual_exact ..).mp same⟩
    · have tail : p ∈ as := (List.mem_cons.mp used).resolve_left
        (fun eq => same ((keyEqual_exact ..).mpr (congrArg Prod.fst eq)))
      let kept := as.filter (fun b => keyEqual (b.1,a.1) = false)
      have inside : p ∈ kept := List.mem_filter.mpr ⟨tail,by simpa using same⟩
      have less : kept.length < (a::as).length := Nat.lt_succ_of_le (List.length_filter_le ..)
      obtain ⟨q,hq,eq⟩ := unique_rep inside
      exact ⟨q,List.mem_cons_of_mem _ hq,eq⟩
termination_by xs.length

theorem unique_pairwise (xs : List Pivot) :
    (unique xs).Pairwise (fun a b => a.1 ≠ b.1) := by
  cases xs with
  | nil => simp [unique]
  | cons a as =>
    let kept := as.filter (fun b => keyEqual (b.1,a.1) = false)
    have less : kept.length < (a::as).length := Nat.lt_succ_of_le (List.length_filter_le ..)
    change (unique (a::as)).Pairwise _
    rw [unique,List.eraseDupsBy_cons,List.pairwise_cons]
    constructor
    · intro p hp eq
      have original := (unique_sublist kept).subset hp
      have distinct := (List.mem_filter.mp original).2
      have yes := (keyEqual_exact _ _).mpr eq.symm
      simp [yes] at distinct
    · exact unique_pairwise kept
termination_by xs.length
decreasing_by
  simp_wf
  exact List.length_filter_le ..

def branch (p : Query × Pivot) : Bool :=
  CollectiveDenial.detects (build (pin p.2.2 :: p.1.1),p.1.2)

def inspect (p : Query × List ChoiceTag) : Bool :=
  CollectiveDenial.readTags (p.2.map forget) ||
    (unique (p.2.filterMap Prod.snd)).any (fun key => branch (p.1,key))

def detects (q : Query) : Bool :=
  let b := build q.1
  if b.2.1 then inspect (q,q.2.map (fun c => label (b,c))) else true

private theorem pivot_mem {F : Equations} {f : CNF Nat} {p : Pivot} :
    p ∈ (f.map (fun c => label (build F,c))).filterMap Prod.snd ↔
      ∃ c ∈ f, MinimumClause.trim (build F,c) = some [p.2] ∧ p.1 = mapPin (build F) p.2 := by
  rw [List.filterMap_map,List.mem_filterMap]
  apply exists_congr
  intro c
  apply and_congr_right'
  simp only [Function.comp_apply]
  rw [label_hit]
  constructor
  · rintro ⟨l,hit,same⟩
    exact ⟨congrArg Prod.snd same ▸ hit,by rw [same]⟩
  · rintro ⟨hit,same⟩
    exact ⟨p.2,hit,Prod.ext same rfl⟩

private theorem trim_reads {F : Equations} {c : Row} {l : Literal Nat}
    (names : SharedAffineDenialReplay.Covers F c) (hit : MinimumClause.trim (build F,c) = some [l]) :
    l.1 ∈ XORSAT.labels F ∧ ∀ a : Assignment, F.Holds a → l.eval a = c.eval a := by
  refine ⟨names l ((MinimumClause.trim_sublist hit).subset List.mem_cons_self),fun a on => ?_⟩
  simpa [hit,Clause.eval_cons,Clause.eval_nil] using MinimumClause.trim_exact names on

private theorem branch_exact {F : Equations} {f : CNF Nat} {p : Pivot}
    (names : ∀ c ∈ f, SharedAffineDenialReplay.Covers F c) :
    branch ((F,f),p) = true ↔ CollectiveDenial.HasCover (pin p.2::F) f := by
  apply CollectiveDenial.detects_exact
  intro c hc l hl
  obtain ⟨e,he,hvars⟩ := XORSAT.mem_labels.mp (names c hc l hl)
  exact XORSAT.mem_labels.mpr ⟨e,List.mem_cons_of_mem _ he,hvars⟩

theorem detects_exact {F : Equations} {f : CNF Nat} (names : ∀ c ∈ f, SharedAffineDenialReplay.Covers F c) :
    detects (F,f) = true ↔ HasCover F f := by
  by_cases live : (build F).2.1 = true
  · let tags := f.map (fun c => label (build F,c))
    let picks := tags.filterMap Prod.snd
    have former : CollectiveDenial.readTags (tags.map forget) = true ↔ CollectiveDenial.HasCover F f := by
      have prior := CollectiveDenial.detects_exact names
      have projected : tags.map forget = f.map (fun c => CollectiveDenial.classify (build F,c)) := by
        simp only [tags,List.map_map,Function.comp_def,label_forget]
      rw [projected]
      simpa only [CollectiveDenial.detects,live,ite_true] using prior
    change (if (build F).2.1 then inspect ((F,f),tags) else true) = true ↔ _
    rw [ite_eq_left live,inspect,Bool.or_eq_true,former,List.any_eq_true]
    constructor
    · rintro (short | ⟨p,hp,subcover⟩)
      · exact Or.inl short
      · have original : p ∈ picks := (unique_sublist picks).subset hp
        obtain ⟨c,hc,hit,_⟩ := pivot_mem.mp original
        exact pivot_sound hc (trim_reads (names c hc) hit).2 ((branch_exact names).mp subcover)
    · intro covered
      by_cases short : CollectiveDenial.HasCover F f
      · exact Or.inl short
      · have ⟨c,hc,d,hd,e,he,three⟩ := covered.resolve_left short
        obtain ⟨q,hq,l,hit,branchCover⟩ := select_pivot names short hc hd he three
        let p : Pivot := (mapPin (build F) l,l)
        have earlier : p ∈ picks := pivot_mem.mpr ⟨q,hq,hit,rfl⟩
        obtain ⟨r,hr,same⟩ := unique_rep earlier
        have original : r ∈ picks := (unique_sublist picks).subset hr
        obtain ⟨other,hother,rit,key⟩ := pivot_mem.mp original
        have matchKey := (keyEqual_exact ..).mpr (same.trans key)
        have reads := (key_reads live (trim_reads (names q hq) hit).1 (trim_reads (names other hother) rit).1).mp matchKey
        have boards (a : Assignment) : AffineSystem.Holds (pin l::F) a ↔ AffineSystem.Holds (pin r.2::F) a := by
          rw [holds_cons,holds_cons,pin_exact,pin_exact]
          exact ⟨fun ⟨yes,on⟩ => ⟨(reads a on).symm.trans yes,on⟩,fun ⟨yes,on⟩ => ⟨(reads a on).trans yes,on⟩⟩
        exact Or.inr ⟨r,hr,(branch_exact names).mpr ((CollectiveDenial.hasCover_equiv boards f).mp branchCover)⟩
  · have dead : ¬ XORSAT.Satisfiable F := fun can => live ((SignedAffineStamps.analyze_live F).mpr can)
    refine ⟨fun _ => Or.inl (Or.inl dead),fun _ => ?_⟩
    simp [detects,live]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ThreeDenial

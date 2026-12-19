import ResidualFourLiteralCollapse
import ResidualTrailRestriction

/-! Track clauses through the actual single-pivot projection used in the paired-pivot scan. -/
namespace CanonicalResidual.TwoPivotScope

open Cslib.Logic.PL

abbrev Row := Clause Nat
abbrev Lit := Literal Nat

abbrev step (v : Nat) (f : CNF Nat) : CNF Nat := BoundedPivot.output (f,v)

def leg (v : Nat) (bit : Bool) (r : Row) : Prop :=
  (v,!bit) ∈ r ∧ (v,bit) ∉ r

def cut (v : Nat) (bit : Bool) (r : Row) : Row :=
  r.filter (· ≠ (v,!bit))

def joined (v : Nat) (r s : Row) : Row := (cut v false r ++ cut v true s).dedup

private theorem phase_mem {v : Nat} {bit : Bool} {f : CNF Nat} {r : Row} :
    r ∈ BoundedPivot.phase (f,v) bit ↔ ∃ c ∈ f, leg v bit c ∧ cut v bit c = r := by
  constructor
  · intro found
    obtain ⟨old,incident,absent,eq⟩ := CNF.mem_restrict.mp found
    obtain ⟨used,touch⟩ := List.mem_filter.mp incident
    have atV : (v,false) ∈ old ∨ (v,true) ∈ old := by
      change PairProjection.touches (v,v) old = true at touch
      simp only [PairProjection.touches,Bool.or_self,List.any_eq_true,beq_iff_eq] at touch
      obtain ⟨⟨w,b⟩,seen,same⟩ := touch
      change w = v at same
      subst w
      cases b
      · exact .inl seen
      · exact .inr seen
    have opp : (v,!bit) ∈ old := by cases bit <;> simp_all
    exact ⟨old,used,⟨opp,absent⟩,eq⟩
  · rintro ⟨old,used,⟨opp,absent⟩,rfl⟩
    have touch : PairProjection.touches (v,v) old = true := List.any_eq_true.mpr
      ⟨(v,!bit),opp,by simp⟩
    exact CNF.mem_restrict.mpr ⟨old,List.mem_filter.mpr ⟨used,touch⟩,absent,rfl⟩

def avoids (v : Nat) (r : Row) : Prop := ∀ l ∈ r, l.1 ≠ v

private theorem outside_iff {v : Nat} {f : CNF Nat} {r : Row} :
    r ∈ BoundedPivot.outsideRows (f,v) ↔ r ∈ f ∧ avoids v r := by
  simp only [BoundedPivot.outsideRows,PairProjection.outsideRows,BoundedPivot.endpoints,List.mem_filter]
  apply and_congr_right
  intro _
  simp only [Bool.not_eq_true',PairProjection.touches,Bool.or_self,List.any_eq_false,beq_iff_eq,avoids]

theorem step_mem {v : Nat} {f : CNF Nat} {r : Row} :
    r ∈ step v f ↔ (r ∈ f ∧ avoids v r) ∨
      ∃ a ∈ f, ∃ b ∈ f, leg v false a ∧ leg v true b ∧ joined v a b = r := by
  constructor
  · intro used
    rcases List.mem_append.mp used with outer | inner
    · exact .inl (outside_iff.mp outer)
    obtain ⟨_,branched,rfl⟩ := List.mem_map.mp inner
    obtain ⟨_,left,through⟩ := List.mem_flatMap.mp branched
    obtain ⟨_,right,rfl⟩ := List.mem_map.mp through
    obtain ⟨a,ha,pa,rfl⟩ := phase_mem.mp left
    obtain ⟨b,hb,pb,rfl⟩ := phase_mem.mp right
    exact .inr ⟨a,ha,b,hb,pa,pb,rfl⟩
  · rintro (left | ⟨a,ha,b,hb,pa,pb,rfl⟩)
    · exact List.mem_append_left _ (outside_iff.mpr left)
    apply List.mem_append_right _
    apply List.mem_map.mpr
    exact ⟨_,List.mem_flatMap.mpr ⟨_,phase_mem.mpr ⟨a,ha,pa,rfl⟩,
      List.mem_map.mpr ⟨_,phase_mem.mpr ⟨b,hb,pb,rfl⟩,rfl⟩⟩,rfl⟩

theorem monotone {v : Nat} {f g : CNF Nat} (included : f ⊆ g) : step v f ⊆ step v g := by
  intro r seen
  rcases step_mem.mp seen with ⟨used,off⟩ | ⟨a,ha,b,hb,pa,pb,eq⟩
  · exact step_mem.mpr (.inl ⟨included used,off⟩)
  · exact step_mem.mpr (.inr ⟨a,included ha,b,included hb,pa,pb,eq⟩)

theorem absent {v : Nat} {f : CNF Nat} (h : v ∉ f.vars) : ∀ r, r ∈ step v f ↔ r ∈ f := by
  intro r
  have off {c : Row} (used : c ∈ f) : avoids v c := by
    rintro ⟨w,b⟩ hw same
    change w = v at same
    subst w
    exact h (CNF.mem_vars.mpr ⟨c,used,b,hw⟩)
  constructor
  · intro listed
    rcases step_mem.mp listed with old | ⟨a,ha,_,_,pa,_,_⟩
    · exact old.1
    · exact (off ha _ pa.1 rfl).elim
  · exact fun used => step_mem.mpr (.inl ⟨used,off used⟩)

theorem duplicate_free {f : CNF Nat} (clean : ∀ r ∈ f,r.Nodup) (v : Nat) :
    ∀ r ∈ step v f,r.Nodup := by
  intro r used
  rcases step_mem.mp used with old | ⟨a,_,b,_,_,_,rfl⟩
  · exact clean _ old.1
  · exact List.nodup_dedup _

theorem cut_subset (v : Nat) (bit : Bool) (r : Row) : cut v bit r ⊆ r := List.filter_sublist.subset

private theorem cut_keeps {v : Nat} {bit : Bool} {r : Row} {l : Lit} (used : l ∈ r)
    (off : l.1 ≠ v) : l ∈ cut v bit r :=
  List.mem_filter.mpr ⟨used,decide_eq_true_eq.mpr (fun eq => off (congrArg Prod.fst eq))⟩

def Scoped (S : Set Nat) (r : Row) : Prop := ∀ l ∈ r, l.1 ∈ S

def Foreign (S : Set Nat) (r : Row) : Prop := ∃ l ∈ r,l.1 ∉ S

def ForeignPair (S : Set Nat) (r : Row) : Prop :=
  ∃ l ∈ r,∃ m ∈ r,l.1 ∉ S ∧ m.1 ∉ S ∧ l.1 ≠ m.1

theorem scoped_step {S : Set Nat} {f : CNF Nat} (inside : ∀ r ∈ f,Scoped S r) (p : Nat) :
    ∀ r ∈ step p f,Scoped S r := by
  intro r used
  rcases step_mem.mp used with old | ⟨a,ha,b,hb,_,_,rfl⟩
  · exact inside _ old.1
  · intro l hl
    rcases List.mem_append.mp (List.mem_dedup.mp hl) with left | right
    · exact inside _ ha _ (cut_subset _ _ _ left)
    · exact inside _ hb _ (cut_subset _ _ _ right)

private theorem foreign_pair_join {S : Set Nat} {v : Nat} (inside : v ∈ S) {a b : Row}
    (extra : ForeignPair S a ∨ ForeignPair S b) : ForeignPair S (joined v a b) := by
  have retain {r : Row} {bit : Bool} (marked : ForeignPair S r) : ForeignPair S (cut v bit r) := by
    obtain ⟨l,hl,m,hm,lf,mf,ne⟩ := marked
    exact ⟨l,cut_keeps hl (fun eq => lf (eq.symm ▸ inside)),
      m,cut_keeps hm (fun eq => mf (eq.symm ▸ inside)),lf,mf,ne⟩
  have grow {r s : Row} (sub : r ⊆ s) (off : ForeignPair S r) : ForeignPair S s := by
    obtain ⟨l,hl,m,hm,lf,mf,ne⟩ := off
    exact ⟨l,sub hl,m,sub hm,lf,mf,ne⟩
  rcases extra with one | two
  · exact grow (fun _ h => List.mem_dedup.mpr (List.mem_append_left _ h)) (retain (bit := false) one)
  · exact grow (fun _ h => List.mem_dedup.mpr (List.mem_append_right _ h)) (retain (bit := true) two)

theorem inside_step {S : Set Nat} {p : Nat} (inside : p ∈ S) {part whole : CNF Nat}
    (separated : ∀ r ∈ whole,r ∈ part ∨ ForeignPair S r) :
    ∀ r ∈ step p whole,r ∈ step p part ∨ ForeignPair S r := by
  intro r used
  rcases step_mem.mp used with ⟨old,off⟩ | ⟨a,ha,b,hb,pa,pb,rfl⟩
  · exact (separated r old).imp (fun h => step_mem.mpr (.inl ⟨h,off⟩)) id
  · rcases separated a ha with inA | extraA
    · rcases separated b hb with inB | extraB
      · exact .inl (step_mem.mpr (.inr ⟨a,inA,b,inB,pa,pb,rfl⟩))
      · exact .inr (foreign_pair_join inside (.inr extraB))
    · exact .inr (foreign_pair_join inside (.inl extraA))

theorem outside_step {S : Set Nat} {q : Nat} (outside : q ∉ S) {part whole : CNF Nat}
    (fits : ∀ r ∈ part,Scoped S r) (separated : ∀ r ∈ whole,r ∈ part ∨ ForeignPair S r) :
    ∀ r ∈ step q whole,r ∈ part ∨ Foreign S r := by
  intro r used
  rcases step_mem.mp used with ⟨old,_⟩ | ⟨a,ha,b,_,pa,_,rfl⟩
  · rcases separated r old with near | extra
    · exact .inl near
    · obtain ⟨l,hl,_,_,off,_,_⟩ := extra
      exact .inr ⟨l,hl,off⟩
  · rcases separated a ha with near | extra
    · exact (outside (fits a near _ pa.1)).elim
    · obtain ⟨l,hl,m,hm,lf,mf,ne⟩ := extra
      apply Or.inr
      have keep {l : Lit} (used : l ∈ a) (apart : l.1 ≠ q) (off : l.1 ∉ S) :
          Foreign S (joined q a b) :=
        ⟨l,List.mem_dedup.mpr (List.mem_append_left _ (cut_keeps (bit := false) used apart)),off⟩
      by_cases same : l.1 = q
      · exact keep hm (fun eq => ne (same.trans eq.symm)) mf
      · exact keep hl same lf

theorem relabel_step {name : Nat → Nat} (inj : Function.Injective name) (f : CNF Nat) (p : Nat) :
    step (name p) (f.relabel name) = (step p f).relabel name := by
  have test (r : Row) : PairProjection.touches (name p,name p) (r.relabel name) =
      PairProjection.touches (p,p) r := by
    simp only [PairProjection.touches,Bool.or_self,Clause.relabel,List.any_map,Function.comp_def,Prod.map]
    congr 1
    funext l
    exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (inj.eq_iff.trans beq_iff_eq.symm))
  have localMap : BoundedPivot.localRows (f.relabel name,name p) =
      (BoundedPivot.localRows (f,p)).relabel name := by
    simp only [BoundedPivot.localRows,PairProjection.localRows,BoundedPivot.endpoints,CNF.relabel,List.filter_map]
    simp [Function.comp_def,test]
  have outer : BoundedPivot.outsideRows (f.relabel name,name p) =
      (BoundedPivot.outsideRows (f,p)).relabel name := by
    simp only [BoundedPivot.outsideRows,PairProjection.outsideRows,BoundedPivot.endpoints,CNF.relabel,List.filter_map]
    simp [Function.comp_def,test]
  have phases (bit : Bool) : BoundedPivot.phase (f.relabel name,name p) bit =
      (BoundedPivot.phase (f,p) bit).relabel name := by
    simp only [BoundedPivot.phase,localMap,TrailRestriction.restrict_relabel inj]
  have disj (a b : CNF Nat) : PairProjection.disjoin (a.relabel name) (b.relabel name) =
      (PairProjection.disjoin a b).relabel name := by
    simp [PairProjection.disjoin,CrossingProjection.resolve,CNF.relabel,Clause.relabel,
      List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  have litInj : Function.Injective (Prod.map name id : Lit → Lit) := by
    intro x y h
    have second : (Prod.map name id x).2 = (Prod.map name id y).2 := congrArg (fun z : Lit => z.2) h
    exact Prod.ext (inj (congrArg (fun z : Lit => z.1) h)) second
  have canon (r : Row) : (r.relabel name).dedup = Clause.relabel name r.dedup := by
    simp only [Clause.relabel,List.dedup_map_of_injective litInj]
  simp only [BoundedPivot.output,BoundedPivot.summary]
  rw [outer,phases false,phases true,disj]
  simp only [CNF.relabel,List.map_append,List.map_map,Function.comp_def,canon]

end CanonicalResidual.TwoPivotScope

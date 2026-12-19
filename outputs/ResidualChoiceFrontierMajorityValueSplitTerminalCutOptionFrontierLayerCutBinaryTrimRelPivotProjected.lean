import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotNative
import ResidualBoundedPivotNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

open SignedSharing (Form Triple Source rowHolds)
open Pivot (incident erase mentions)
open Cslib.Logic.PL

set_option maxHeartbeats 1800000

abbrev State := CNF Nat × Form

def initial (q : Query) : State :=
  (seed q,q.1.filter fun t => (Separator.GroundRows.rowReport q.2 t).isNone)

def Model (s : State) (a : Nat → Bool) : Prop := s.1.eval a = true ∧ Source s.2 a

def Sat (s : State) : Prop := ∃ a, Model s a

def Width (s : State) : Prop := ∀ c ∈ s.1,c.length ≤ 2

theorem initial_width (q : Query) : Width (initial q) := seed_width q

theorem initial_exact (q : Query) (a : Nat → Bool) :
    Model (initial q) a ↔ Source q.1 a ∧ a q.2.1 = true ∧ a q.2.2 = false := by
  constructor
  · rintro ⟨base,wide⟩
    obtain ⟨hi,lo,binary⟩ := seed_reads base
    refine ⟨fun r used => ?_,hi,lo⟩
    cases term : Separator.GroundRows.rowReport q.2 r with
    | some f => exact binary r used f term
    | none => exact wide r (List.mem_filter.mpr ⟨used,by simp [term]⟩)
  · rintro ⟨rows,hi,lo⟩
    exact ⟨seed_admits hi lo (fun r used _ _ => rows r used),fun r used => rows r (List.mem_filter.mp used).1⟩

theorem initial_sat (q : Query) : Sat (initial q) ↔ Pinned q :=
  exists_congr (initial_exact q)

theorem update_eq_setBit (a : Nat → Bool) (p : Nat) (v : Bool) :
    Function.update a p v = Pivot.setBit a p v := by
  funext i
  by_cases same : i = p <;> simp [Function.update, Pivot.setBit, same]

def project (f : CNF Nat) (p : Nat) : CNF Nat := (BoundedPivot.output (f,p)).dedup

theorem project_exact (f : CNF Nat) (p : Nat) (a : Nat → Bool) :
    (project f p).eval a = true ↔ ∃ v, f.eval (Function.update a p v) = true := by
  have same : (project f p).eval a = (BoundedPivot.output (f,p)).eval a := by
    rw [project,Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    simp only [List.mem_dedup]
  rw [same,BoundedPivot.output_exact]

theorem project_labels {f : CNF Nat} {p : Nat} :
    (project f p).flatten ⊆ f.flatten := by
  intro l seen
  obtain ⟨r,used,inside⟩ := List.mem_flatten.mp seen
  exact BoundedPivot.output_literals (p := (f,p)) (List.mem_flatten.mpr ⟨r,List.mem_dedup.mp used,inside⟩)

theorem project_no_pivot (f : CNF Nat) (p : Nat) : p ∉ (project f p).vars := by
  intro seen
  obtain ⟨r,used,sg,inside⟩ := CNF.mem_vars.mp seen
  exact BoundedPivot.output_notMem (f,p) (CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp used,sg,inside⟩)

private theorem restriction_shortens {f : CNF Nat} {p k : Nat} {v : Bool}
    (width : ∀ r ∈ f,r.length ≤ k+1)
    (touch : ∀ r ∈ f,∃ l ∈ r,(l : Literal Nat).1 = p) :
    ∀ r ∈ f.restrict p v,r.length ≤ k := by
  intro r used
  obtain ⟨old,live,noTrue,rfl⟩ := CNF.mem_restrict.mp used
  obtain ⟨l,inRow,on⟩ := touch old live
  have opposite : ((p,!v) : Literal Nat) ∈ old := by
    obtain ⟨x,b⟩ := l
    change x = p at on
    subst x
    cases b <;> cases v <;> simp_all
  have fewer : (old.filter (fun x => Decidable.decide (x ≠ (p,!v)))).length < old.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨_,opposite,by simp⟩
  have before := width old live
  omega

private theorem local_binary_unit {f : CNF Nat} (narrow : ∀ r ∈ f,r.length ≤ 2)
    (p : Nat) (value : Bool) : ∀ r ∈ BoundedPivot.phase (f,p) value,r.length ≤ 1 := by
  apply restriction_shortens
  · intro r seen
    exact narrow r (List.mem_filter.mp seen).1
  · intro r seen
    have found : PairProjection.touches (p,p) r = true := (List.mem_filter.mp seen).2
    unfold PairProjection.touches at found
    obtain ⟨l,inside,atPivot⟩ := List.any_eq_true.mp found
    exact ⟨l,inside,by simpa using atPivot⟩

theorem project_width {f : CNF Nat} (narrow : ∀ r ∈ f,r.length ≤ 2) (p : Nat) :
    ∀ c ∈ project f p,c.length ≤ 2 := by
  intro c hc
  rcases List.mem_append.mp (List.mem_dedup.mp hc) with before | after
  · exact narrow _ (List.mem_filter.mp before).1
  · obtain ⟨pair,existsPair,rfl⟩ := List.mem_map.mp after
    obtain ⟨l,h₁,branches⟩ := List.mem_flatMap.mp existsPair
    obtain ⟨r,h₂,rfl⟩ := List.mem_map.mp branches
    have low := local_binary_unit narrow p false l h₁
    have high := local_binary_unit narrow p true r h₂
    exact (List.dedup_sublist _).length_le.trans (by simpa only [List.length_append] using Nat.add_le_add low high)

def localFormula (rows : Form) (p : Nat) : CNF Nat := (incident rows p).flatMap Anchors.rowCNF

private theorem flat_eval (rows : Form) (a : Nat → Bool) :
    CNF.eval a (rows.flatMap Anchors.rowCNF) = true ↔ Source rows a := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro yes t ht
    apply (Anchors.rowCNF_exact a t).mp
    rw [CNF.eval_eq_true_iff]
    exact fun r used => yes r (List.mem_flatMap.mpr ⟨t,ht,used⟩)
  · intro yes r hr
    obtain ⟨t,used,inRow⟩ := List.mem_flatMap.mp hr
    have holds := (Anchors.rowCNF_exact a t).mpr (yes t used)
    rw [CNF.eval_eq_true_iff] at holds
    exact holds r inRow

def phase (s : State) (p : Nat) (v : Bool) : CNF Nat :=
  s.1.restrict p v ++ (localFormula s.2 p).restrict p v

theorem phase_exact (s : State) (p : Nat) (v : Bool) (a : Nat → Bool) :
    (phase s p v).eval a = true ↔ s.1.eval (Function.update a p v) = true ∧
      Source (incident s.2 p) (Function.update a p v) := by
  rw [phase,CNF.eval_append,Bool.and_eq_true,CNF.eval_restrict,CNF.eval_restrict,localFormula,flat_eval]

theorem phase_width {s : State} (narrow : Width s) (p : Nat) (v : Bool) :
    ∀ r ∈ phase s p v,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with binary | inside
  · obtain ⟨prior,live,_,rfl⟩ := CNF.mem_restrict.mp binary
    exact (List.length_filter_le ..).trans (narrow _ live)
  · exact (restriction_shortens (f := localFormula s.2 p) (p := p) (v := v) (k := 2)
      (fun row ht => by
        obtain ⟨t,_,found⟩ := List.mem_flatMap.mp ht
        simp only [Anchors.rowCNF,List.mem_cons,List.not_mem_nil,or_false] at found
        rcases found with rfl | rfl <;> simp)
      (fun row ht => by
        obtain ⟨t,listed,found⟩ := List.mem_flatMap.mp ht
        have on := (Pivot.mentions_exact t p).mp (List.mem_filter.mp listed).2
        simp only [Anchors.rowCNF,List.mem_cons,List.not_mem_nil,or_false] at found
        rcases found with rfl | rfl
        · exact on.elim (fun h => ⟨(t.1,false),by simp,h⟩)
            (fun h => h.elim (fun h => ⟨(t.2.1,true),by simp,h⟩) (fun h => ⟨(t.2.2,true),by simp,h⟩))
        · exact on.elim (fun h => ⟨(t.1,true),by simp,h⟩)
            (fun h => h.elim (fun h => ⟨(t.2.1,false),by simp,h⟩) (fun h => ⟨(t.2.2,false),by simp,h⟩)))) r inside

def deny (r : Cslib.Logic.PL.Clause Nat) : List Pivot.Request := r.map fun l => (l.1,!l.2)

theorem deny_exact (r : Cslib.Logic.PL.Clause Nat) (a : Nat → Bool) :
    Pivot.Agrees (deny r) a ↔ Cslib.Logic.PL.Clause.eval a r ≠ true := by
  refine Iff.trans ?_ (not_congr (Cslib.Logic.PL.Clause.eval_eq_true_iff ..)).symm
  constructor
  · rintro held ⟨l,used,yes⟩
    have no := held (l.1,!l.2) (List.mem_map_of_mem used)
    change a l.1 = !l.2 at no
    have bit : a l.1 = l.2 := by simpa [Literal.eval] using yes
    rw [bit] at no
    cases value : l.2 <;> simp [value] at no
  · intro fails item used
    obtain ⟨l,inRow,rfl⟩ := List.mem_map.mp used
    change a l.1 = !l.2
    have neq : a l.1 ≠ l.2 := fun eq => fails ⟨l,inRow,by simp [eq]⟩
    cases ha : a l.1 <;> cases hl : l.2 <;> simp_all

def compatibleArms (base low high : CNF Nat) : Bool :=
  low.all fun r => high.all fun t => !(feasible base (deny r ++ deny t))

theorem compatibleArms_exact {base low high : CNF Nat} (width : ∀ c ∈ base,c.length ≤ 2) :
    compatibleArms base low high = true ↔ ∀ a : Nat → Bool,base.eval a = true →
      low.eval a = true ∨ high.eval a = true := by
  have check (r t : Cslib.Logic.PL.Clause Nat) : feasible base (deny r ++ deny t) = true ↔
      ∃ a : Nat → Bool,base.eval a = true ∧ Cslib.Logic.PL.Clause.eval a r ≠ true ∧
        Cslib.Logic.PL.Clause.eval a t ≠ true := by
    rw [feasible_exact width]
    apply exists_congr
    intro a
    have split : Pivot.Agrees (deny r ++ deny t) a ↔ Pivot.Agrees (deny r) a ∧ Pivot.Agrees (deny t) a := by
      simp only [Pivot.Agrees,List.forall_mem_append]
    rw [split,deny_exact,deny_exact]
  constructor
  · intro yes a model
    by_contra no
    push Not at no
    have failing {h : CNF Nat} (notModel : h.eval a ≠ true) :
        ∃ r ∈ h, Cslib.Logic.PL.Clause.eval a r ≠ true := by
      by_contra none
      push Not at none
      apply notModel
      rw [CNF.eval_eq_true_iff]
      exact none
    obtain ⟨r,hr,notLow⟩ := failing no.1
    obtain ⟨t,ht,notHigh⟩ := failing no.2
    have wants := (check r t).mpr ⟨a,model,notLow,notHigh⟩
    have safely := List.all_eq_true.mp (List.all_eq_true.mp yes r hr) t ht
    simp [wants] at safely
  · intro yes
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro t ht
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨a,known,rFails,tFails⟩ := (check r t).mp bad
    exact (yes a known).elim (fun left => rFails (by rw [CNF.eval_eq_true_iff] at left; exact left r hr))
      (fun right => tFails (by rw [CNF.eval_eq_true_iff] at right; exact right t ht))

def CanErase (s : State) (p : Nat) : Prop :=
  ∀ a : Nat → Bool, (∃ v, s.1.eval (Function.update a p v) = true) →
    ∃ v, s.1.eval (Function.update a p v) = true ∧ Source (incident s.2 p) (Function.update a p v)

def check (s : State) (p : Nat) : Bool :=
  compatibleArms (project s.1 p) (phase s p false) (phase s p true)

theorem check_exact {s : State} (narrow : Width s) (p : Nat) :
    check s p = true ↔ CanErase s p := by
  rw [check,compatibleArms_exact (project_width narrow p)]
  simp only [project_exact,phase_exact,CanErase,Bool.exists_bool]

def advance (s : State) (p : Nat) : State := (project s.1 p,erase s.2 p)

theorem advance_width {s : State} (narrow : Width s) (p : Nat) : Width (advance s p) :=
  project_width narrow p

theorem advance_exact {s : State} {p : Nat} (safe : CanErase s p) (a : Nat → Bool) :
    Model (advance s p) a ↔ ∃ v, Model s (Function.update a p v) := by
  constructor
  · rintro ⟨base,out⟩
    obtain ⟨v,frame,localRows⟩ := safe a ((project_exact ..).mp base)
    refine ⟨v,frame,fun r used => ?_⟩
    cases h : mentions r p
    · rw [update_eq_setBit]
      exact (Pivot.untouched h a v).mpr (out r (List.mem_filter.mpr ⟨used,by simp [h]⟩))
    · exact localRows r (List.mem_filter.mpr ⟨used,h⟩)
  · rintro ⟨v,base,wide⟩
    refine ⟨(project_exact ..).mpr ⟨v,base⟩,fun r used => ?_⟩
    obtain ⟨original,kept⟩ := List.mem_filter.mp used
    have off : mentions r p = false := by simpa only [Bool.not_eq_true'] using kept
    exact (Pivot.untouched off a v).mp (by simpa only [update_eq_setBit] using wide r original)

theorem advance_sat {s : State} {p : Nat} (safe : CanErase s p) : Sat (advance s p) ↔ Sat s := by
  constructor
  · rintro ⟨a,holds⟩
    obtain ⟨b,model⟩ := (advance_exact safe a).mp holds
    exact ⟨_,model⟩
  · rintro ⟨a,holds⟩
    exact ⟨a,(advance_exact safe a).mpr ⟨a p,by simpa only [Function.update_eq_self] using holds⟩⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

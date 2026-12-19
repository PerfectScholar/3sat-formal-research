import ResidualChainResourceLifting

/-! Discharge a demand using two shorter demands before constructing resource classes. -/
namespace CanonicalResidual.ChainMatching.Resources.Lifting.DemandTrim

open Cslib.Logic.PL

set_option maxHeartbeats 650000

def Holds (a : Nat → Bool) (r : List Nat) : Prop := ∃ x ∈ r,a x = true

def twoCheck (table : CNF Nat) (target left right : List Nat) : Bool :=
  left.all fun x => target.contains x || right.all fun y => target.contains y || clash table x y

private theorem clash_excludes {table : CNF Nat} {a : Nat → Bool} (model : table.eval a = true)
    {x y : Nat} (blocked : clash table x y = true) (hx : a x = true) (hy : a y = true) : False := by
  rcases Bool.or_eq_true_iff.mp blocked with forward | reverse
  · have hit := (CNF.eval_eq_true_iff ..).mp model _ (List.contains_iff_mem.mp forward)
    simp [Clause.eval_cons,Literal.eval,hx,hy] at hit
  · have hit := (CNF.eval_eq_true_iff ..).mp model _ (List.contains_iff_mem.mp reverse)
    simp [Clause.eval_cons,Literal.eval,hx,hy] at hit

theorem twoCheck_sound {table : CNF Nat} {target left right : List Nat} (ok : twoCheck table target left right = true)
    {a : Nat → Bool} (model : table.eval a = true) (leftOn : Holds a left) (rightOn : Holds a right) :
    Holds a target := by
  obtain ⟨x,hx,onX⟩ := leftOn
  obtain ⟨y,hy,onY⟩ := rightOn
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok x hx) with covered | against
  · exact ⟨x,List.contains_iff_mem.mp covered,onX⟩
  · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp against y hy) with covered | blocked
    · exact ⟨y,List.contains_iff_mem.mp covered,onY⟩
    · exact (clash_excludes model blocked onX onY).elim

private theorem compatible_pair_model {f : CNF Nat} {x y : Nat} (openPair : clash (collisionTable f) x y = false) :
    (collisionTable f).eval (fun v => v == x || v == y) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨u,v,apart,rfl⟩ := table_row hr
  let a (z : Nat) := z == x || z == y
  by_cases offU : a u = false
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨(u,false),by simp,offU⟩
  by_cases offV : a v = false
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,false),by simp,offV⟩
  have hu : u = x ∨ u = y := by simpa [a,Bool.or_eq_true] using Bool.eq_true_of_not_eq_false offU
  have hv : v = x ∨ v = y := by simpa [a,Bool.or_eq_true] using Bool.eq_true_of_not_eq_false offV
  exfalso
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact apart rfl
  · exact Bool.false_ne_true (openPair.symm.trans (Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hr))))
  · exact Bool.false_ne_true (openPair.symm.trans (Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr hr))))
  · exact apart rfl

theorem twoCheck_exact (f : CNF Nat) (target left right : List Nat) :
    twoCheck (collisionTable f) target left right = true ↔ ∀ a,
      (collisionTable f).eval a = true → Holds a left → Holds a right → Holds a target := by
  constructor
  · exact fun yes _ => twoCheck_sound yes
  · intro entails
    apply List.all_eq_true.mpr
    intro x hx
    by_cases xIn : target.contains x = true
    · exact Bool.or_eq_true_iff.mpr (.inl xIn)
    apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro y hy
    by_cases yIn : target.contains y = true
    · exact Bool.or_eq_true_iff.mpr (.inl yIn)
    apply Bool.or_eq_true_iff.mpr
    right
    apply Bool.eq_true_of_not_eq_false
    intro pairOff
    let a (v : Nat) := v == x || v == y
    obtain ⟨v,hv,on⟩ := entails a (compatible_pair_model pairOff) ⟨x,hx,by simp [a]⟩ ⟨y,hy,by simp [a]⟩
    have options : v = x ∨ v = y := by simpa [a,Bool.or_eq_true] using on
    rcases options with rfl | rfl
    · exact xIn (List.contains_iff_mem.mpr hv)
    · exact yIn (List.contains_iff_mem.mpr hv)

def shorter (rows : Demands) (target : List Nat) : Demands :=
  rows.filter fun r => decide (r.length < target.length)

def discharge (table : CNF Nat) (rows : Demands) (target : List Nat) : Bool :=
  let candidates := shorter rows target
  candidates.any fun a => candidates.any fun b => twoCheck table target a b

theorem discharge_iff {table : CNF Nat} {rows : Demands} {target : List Nat} :
    discharge table rows target = true ↔ ∃ a ∈ rows, ∃ b ∈ rows,
      a.length < target.length ∧ b.length < target.length ∧ twoCheck table target a b = true := by
  simp only [discharge,shorter,List.any_eq_true,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨ha,la⟩,b,⟨hb,lb⟩,check⟩
    exact ⟨a,ha,b,hb,la,lb,check⟩
  · rintro ⟨a,ha,b,hb,la,lb,check⟩
    exact ⟨a,⟨ha,la⟩,b,⟨hb,lb⟩,check⟩

def trim (table : CNF Nat) (rows : Demands) : Demands :=
  rows.filter fun target => !(discharge table rows target)

theorem trim_sublist (table : CNF Nat) (rows : Demands) : (trim table rows).Sublist rows := List.filter_sublist

theorem trim_idempotent (table : CNF Nat) (rows : Demands) :
    trim table (trim table rows) = trim table rows := by
  apply List.filter_eq_self.mpr
  intro r hr
  by_cases removes : discharge table (trim table rows) r = true
  · obtain ⟨a,ha,b,hb,la,lb,ok⟩ := discharge_iff.mp removes
    have original := discharge_iff.mpr ⟨a,(trim_sublist table rows).subset ha,
      b,(trim_sublist table rows).subset hb,la,lb,ok⟩
    have kept := (List.mem_filter.mp hr).2
    simp [original] at kept
  · simp [removes]

theorem trim_eval {table : CNF Nat} {rows : Demands} {a : Nat → Bool} (model : table.eval a = true) :
    (positiveRows (trim table rows)).eval a = true ↔ (positiveRows rows).eval a = true := by
  rw [positiveRows_eval,positiveRows_eval]
  constructor
  · intro survives
    have live (n : Nat) : ∀ r ∈ rows,r.length = n → Holds a r := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro r hr length
        by_cases removes : discharge table rows r = true
        · obtain ⟨x,hx,y,hy,lx,ly,proof⟩ := discharge_iff.mp removes
          exact twoCheck_sound proof model
            (ih x.length (length ▸ lx) x hx rfl) (ih y.length (length ▸ ly) y hy rfl)
        · exact survives r (List.mem_filter.mpr ⟨hr,by simp [removes]⟩)
    exact fun r hr => live r.length r hr rfl
  · intro all r hr
    exact all r ((trim_sublist table rows).subset hr)

theorem project_trim_eval (f : CNF Nat) (rows : Demands) (a : Nat → Bool) :
    (project f (trim (collisionTable f) rows)).eval a = true ↔ (project f rows).eval a = true := by
  simp only [project,CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun h => ⟨h.1,(trim_eval h.1).mp h.2⟩,fun h => ⟨h.1,(trim_eval h.1).mpr h.2⟩⟩

theorem project_trim_sat (f : CNF Nat) (rows : Demands) :
    (project f (trim (collisionTable f) rows)).Satisfiable ↔ (project f rows).Satisfiable :=
  exists_congr (project_trim_eval f rows)

end CanonicalResidual.ChainMatching.Resources.Lifting.DemandTrim

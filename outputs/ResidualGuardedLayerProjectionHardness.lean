import ResidualGuardedLayerCutNative
import ResidualBinaryComponentInterfaceObstruction
import GuardedCoreProjection

namespace CanonicalResidual.GuardedLayerCut.ProjectionHardness

open Cslib.Logic.PL Cslib.Complexity
open GuardedCoreProjection (Projects)
open CanonicalResidual.PinSummary.ExteriorScope.BinaryComponentInterface (majority vote binary_cnf_majority)

set_option maxHeartbeats 450000
set_option maxRecDepth 22000

abbrev Input := CanonicalResidual.PinSummary.ExteriorScope.GuardComponents.Query

def ports (p : Plan) : List Nat := (CNF.distinctVars p).map exterior
def query (p : Plan) : Input := (frame p,ports p)

theorem project_cut (p : Plan) (x : Assignment) :
    Projects (query p).1 (query p).2 x ↔ Cut p (x ∘ exterior) := by
  constructor
  · rintro ⟨w,model,agree⟩
    obtain ⟨r,used,test⟩ := (frame_exact p (w ∘ exterior)).mp ⟨w,fun _ => rfl,model⟩
    refine ⟨r,used,fun l seen => ?_⟩
    have name : l.1 ∈ CNF.vars p := CNF.mem_vars.mpr ⟨r,used,l.2,seen⟩
    have port : exterior l.1 ∈ ports p := List.mem_map_of_mem (CNF.mem_distinctVars.mpr name)
    have same := agree _ port
    simpa only [Literal.eval,Function.comp_apply,same] using test l seen
  · intro cut
    obtain ⟨w,agree,model⟩ := (frame_exact p (x ∘ exterior)).mpr cut
    refine ⟨w,model,fun n used => ?_⟩
    change n ∈ (CNF.distinctVars p).map exterior at used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    exact agree v

def Layered (q : Input) : Prop :=
  ∃ p : Plan, q = query p ∧ ∀ r ∈ p,r.length ≤ 3

theorem frame_width (p : Plan) : ∀ r ∈ frame p,r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with endpoint | middle
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at endpoint
    rcases endpoint with rfl | rfl <;> simp
  · obtain ⟨_,_,one⟩ := List.mem_flatMap.mp middle
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp one
    simp [arm]

theorem layered_width {q : Input} (shape : Layered q) : ∀ r ∈ q.1,r.length ≤ 3 := by
  obtain ⟨p,rfl,_⟩ := shape
  exact frame_width p

def dual (f : CNF Nat) : Plan := f.map (List.map Std.Sat.Literal.negate)

theorem dual_exact (f : CNF Nat) (a : Assignment) : Cut (dual f) a ↔ f.eval a = false := by
  have sign (l : Literal Nat) : Literal.eval a l.negate = true ↔ l.eval a ≠ true := by
    obtain ⟨v,b⟩ := l
    cases b <;> cases bit : a v <;> simp [Std.Sat.Literal.negate,Literal.eval,bit]
  constructor
  · rintro ⟨r,used,all⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    apply Bool.eq_false_of_not_eq_true
    intro good
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp good c hc)
    exact (sign l).mp (all _ (List.mem_map_of_mem hl)) ((Literal.eval_eq_true_iff a l).mpr yes)
  · intro bad
    have absent : ¬ ∀ c ∈ f,c.eval a = true := fun all =>
      Bool.noConfusion (bad.symm.trans ((CNF.eval_eq_true_iff ..).mpr all))
    classical
    push Not at absent
    obtain ⟨r,hr,no⟩ := absent
    refine ⟨r.map Std.Sat.Literal.negate,List.mem_map_of_mem hr,?_⟩
    intro k used
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    exact (sign l).mpr (fun yes => no ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Literal.eval_eq_true_iff a l).mp yes⟩))

def shift (v : Nat) : Nat := v+3

def flagsOff : CNF Nat := [[(0,false)],[(1,false)],[(2,false)]]

def plan (f : CNF Nat) : Plan := dual ((toThreeSAT f).relabel shift ++ flagsOff)

def reduce (f : CNF Nat) : Input := query (plan f)

theorem conversion_sat (f : CNF Nat) : (toThreeSAT f).Satisfiable ↔ f.Satisfiable := by
  have well : ∀ r ∈ toThreeSAT f,r.length ≤ 3 := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    simpa [Clause.relabel] using CNF.length_le_three_of_mem_to3CNF hq
  exact (and_iff_right well).symm.trans (mem_ThreeSAT_toThreeSAT_iff f)

theorem reduce_layered (f : CNF Nat) : Layered (reduce f) := by
  refine ⟨plan f,rfl,?_⟩
  intro r used
  obtain ⟨q,where_,rfl⟩ := List.mem_map.mp used
  rw [List.length_map]
  rcases List.mem_append.mp where_ with fromCNF | fromFlags
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp fromCNF
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    simpa [Clause.relabel] using CNF.length_le_three_of_mem_to3CNF hc
  · simp only [flagsOff,List.mem_cons,List.not_mem_nil,or_false] at fromFlags
    rcases fromFlags with rfl | rfl | rfl <;> simp

def Allowed (q : Input) (x : Assignment) : Prop := Projects q.1 q.2 x

theorem projection_formula (f : CNF Nat) (x : Assignment) :
    Allowed (reduce f) x ↔ (toThreeSAT f).eval ((x ∘ exterior) ∘ shift) = false ∨
      x (exterior 0) = true ∨ x (exterior 1) = true ∨ x (exterior 2) = true := by
  unfold Allowed reduce
  rw [project_cut,plan,dual_exact,CNF.eval_append,CNF.eval_relabel]
  cases (toThreeSAT f).eval ((x ∘ exterior) ∘ shift) <;>
    cases b0 : x (exterior 0) <;> cases b1 : x (exterior 1) <;> cases b2 : x (exterior 2) <;>
    simp [flagsOff,CNF.eval_cons,Clause.eval_cons,Literal.eval,Function.comp_apply,b0,b1,b2]

def Total (q : Input) : Prop := ∀ x : Assignment,Allowed q x

def BinaryProjection (q : Input) : Prop :=
  ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 2) ∧ g.vars ⊆ q.2 ∧
    ∀ x : Assignment,g.eval x = true ↔ Allowed q x

theorem binary_of_total {q : Input} (every : Total q) : BinaryProjection q := by
  exact ⟨[],by simp,by simp [CNF.vars],fun x => ⟨fun _ => every x,fun _ => rfl⟩⟩

def paint (a flags : Assignment) (v : Nat) : Bool :=
  if v/2 < 3 then flags (v/2) else a (v/2 - 3)

def single (i : Nat) : Assignment := fun j => j == i

theorem paint_flag (a flags : Assignment) {i : Nat} (small : i < 3) : paint a flags (exterior i) = flags i := by
  have half : exterior i / 2 = i := by unfold exterior; omega
  simp [paint,half,small]

theorem paint_core (a flags : Assignment) (v : Nat) : paint a flags (exterior (shift v)) = a v := by
  have half : exterior (shift v) / 2 = v+3 := by unfold exterior shift; omega
  simp [paint,half]

theorem reduce_always_sat (f : CNF Nat) : (reduce f).1.Satisfiable := by
  let x := paint (fun _ => false) (single 0)
  have good : x (exterior 0) = true := (paint_flag _ _ (by decide)).trans rfl
  obtain ⟨a,model,_⟩ := (projection_formula f x).mpr (.inr (.inl good))
  exact ⟨a,model⟩

theorem total_exact (f : CNF Nat) : Total (reduce f) ↔ ¬ f.Satisfiable := by
  constructor
  · intro all sat
    obtain ⟨a,yes⟩ := (conversion_sat f).mpr sat
    let x := paint a (fun _ => false)
    have inherited : (x ∘ exterior) ∘ shift = a := by
      funext v
      exact paint_core a (fun _ => false) v
    rw [show Total (reduce f) ↔ ∀ y,Allowed (reduce f) y from Iff.rfl] at all
    have test := (projection_formula f x).mp (all x)
    simp [inherited,yes,x,paint_flag a _ (by decide : 0 < 3),
      paint_flag a _ (by decide : 1 < 3),paint_flag a _ (by decide : 2 < 3)] at test
  · intro no x
    apply (projection_formula f x).mpr
    apply Or.inl
    apply Bool.eq_false_of_not_eq_true
    exact fun yes => no ((conversion_sat f).mp ⟨_,yes⟩)

theorem binary_exact (f : CNF Nat) : BinaryProjection (reduce f) ↔ ¬ f.Satisfiable := by
  constructor
  · rintro ⟨g,thin,_,exact_⟩ sat
    obtain ⟨a,model⟩ := (conversion_sat f).mpr sat
    let p := paint a (single 0)
    let q := paint a (single 1)
    let r := paint a (single 2)
    have p1 : p (exterior 0) = true := (paint_flag _ _ (by decide)).trans rfl
    have p2 : q (exterior 1) = true := (paint_flag _ _ (by decide)).trans rfl
    have p3 : r (exterior 2) = true := (paint_flag _ _ (by decide)).trans rfl
    have yes := binary_cnf_majority thin ((exact_ _).mpr ((projection_formula f p).mpr (.inr (.inl p1))))
      ((exact_ _).mpr ((projection_formula f q).mpr (.inr (.inr (.inl p2)))))
      ((exact_ _).mpr ((projection_formula f r).mpr (.inr (.inr (.inr p3)))))
    let m := majority p q r
    have copied : (m ∘ exterior) ∘ shift = a := by
      funext v
      change majority p q r (exterior (shift v)) = a v
      cases h : a v <;> simp [p,q,r,majority,vote,paint_core,h]
    have zero : m (exterior 0) = false := by
      simp [m,p,q,r,majority,vote,single,paint_flag a _ (by decide : 0 < 3)]
    have one : m (exterior 1) = false := by
      simp [m,p,q,r,majority,vote,single,paint_flag a _ (by decide : 1 < 3)]
    have two : m (exterior 2) = false := by
      simp [m,p,q,r,majority,vote,single,paint_flag a _ (by decide : 2 < 3)]
    have invalid : ¬ Allowed (reduce f) m := by
      intro live
      have shape := (projection_formula f m).mp live
      simp [copied,model,zero,one,two] at shape
    exact invalid ((exact_ m).mp yes)
  · exact fun no => binary_of_total ((total_exact f).mpr no)

end CanonicalResidual.GuardedLayerCut.ProjectionHardness

import ResidualScopeExteriorLayeredNative
import BinaryCoreBarrier

/-! Exact binary definability of a projection can encode unsatisfiability. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryDefinability

open Cslib.Logic.PL Cslib.Complexity GuardedCoreProjection BoundaryStates

abbrev Query := Polarity.Query

def Shape (q : Query) : Prop := q.2 ⊆ q.1.distinctVars ∧
  ∀ r ∈ q.1, (inner q.2 r).length ≤ 1 ∧ (outer q.2 r).length ≤ 2

def Representable (q : Query) : Prop := ∃ g : CNF Nat,
  (∀ r ∈ g, (r : Clause Nat).length ≤ 2) ∧ ∀ x, Projects g q.2 x ↔ Projects q.1 q.2 x

theorem projects_blend (f : CNF Nat) (names : List Nat) (x : Nat → Bool) :
    Projects f names x ↔ ∃ a, f.eval (blend names x a) = true := by
  constructor
  · rintro ⟨a,yes,same⟩
    refine ⟨a,?_⟩
    have agrees : blend names x a = a := by
      funext v
      by_cases found : v ∈ names
      · simp [blend,found,same v found]
      · simp [blend,found]
    rwa [agrees]
  · rintro ⟨a,yes⟩
    exact ⟨blend names x a,yes,fun v used => by simp [blend,used]⟩

theorem representable_iff_majority {q : Query} (live : q.2 ⊆ q.1.vars) :
    Representable q ↔ MajorityClosed (Projects q.1 q.2) := by
  constructor
  · rintro ⟨g,narrow,rep⟩ a b c first second third
    exact (rep _).mp (BinaryCoreSummary.projected_majority g q.2 narrow a b c
      ((rep _).mpr first) ((rep _).mpr second) ((rep _).mpr third))
  · intro closed
    let g := BinaryCoreSummary.summary (modelTable q.1) q.2
    have exact_ := (BinaryCoreSummary.exactCheck_iff q.1 q.2 live).mp
      (BinaryCoreSummary.exact_if_majority q.1 q.2 live closed)
    have rests := BinaryCoreSummary.summary_scope (modelTable q.1) q.2
    have agree (x : Nat → Bool) : Projects g q.2 x ↔ g.eval x = true := by
      constructor
      · rintro ⟨a,yes,signed⟩
        have same : g.eval a = g.eval x := CNF.eval_congr (fun v used => signed v (rests used))
        exact same ▸ yes
      · exact fun yes => ⟨x,yes,fun _ _ => rfl⟩
    exact ⟨g,BinaryCoreSummary.summary_width _ _,fun x => (agree x).trans (exact_ x)⟩

def shift (v : Nat) : Nat := v+3

def switches : CNF Nat := [[(0,true)],[(1,true)],[(2,true)]]

def padded (f : CNF Nat) : CNF Nat := switches ++ f.relabel shift

def ports (f : CNF Nat) : List Nat := Layered.gate :: f.distinctVars.map Layered.visible

def query (f : CNF Nat) : Query := (Layered.encode (padded f),ports (padded f))

theorem pad_eval (f : CNF Nat) (a : Nat → Bool) :
    (padded f).eval a = ((a 0 && a 1 && a 2) && f.eval (a ∘ shift)) := by
  simp [padded,switches,CNF.eval_relabel,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.and_assoc]

private theorem visible_port {f : CNF Nat} {v : Nat} (live : v ∈ f.vars) :
    Layered.visible v ∈ ports f :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem (CNF.mem_distinctVars.mpr live))

private theorem port_disjoint {f : CNF Nat} {v : Nat} (port : v ∈ ports f) : v ∉ Layered.scope f := by
  rcases List.mem_cons.mp port with rfl | source
  · exact Layered.gate_not_scope f
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp source
    exact Layered.visible_not_scope f w

private theorem node_not_port (f : CNF Nat) (i : Nat) : Layered.node i ∉ ports f := by
  intro used
  rcases List.mem_cons.mp used with gate | rest
  · unfold Layered.node Layered.gate at gate
    omega
  · obtain ⟨w,_,eq⟩ := List.mem_map.mp rest
    unfold Layered.node Layered.visible at eq
    omega

theorem ports_live (f : CNF Nat) : ports f ⊆ (Layered.encode f).distinctVars := by
  intro w seen
  apply CNF.mem_distinctVars.mpr
  apply CNF.mem_vars.mpr
  rcases List.mem_cons.mp seen with rfl | rest
  · let c := Layered.forward f.length (Layered.gate,true)
    have used : c ∈ Layered.encode f :=
      List.mem_append_left _ (List.mem_append_left _ (by simp [c,Layered.headRows]))
    exact ⟨c,used,false,by simp [c,Layered.forward]⟩
  · obtain ⟨v,live,rfl⟩ := List.mem_map.mp rest
    obtain ⟨r,used,b,hit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp used
    let l : Literal Nat := (v,b)
    let c := Layered.forward i (Layered.label l)
    have marked : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atI
    have generated : c ∈ Layered.encode f := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(r,i),marked,List.mem_map.mpr ⟨l,hit,rfl⟩⟩)
    exact ⟨c,generated,!b,by simp [c,l,Layered.forward,Layered.label]⟩

private theorem forward_shape {f : CNF Nat} {l : Literal Nat} (h : l.1 ∈ ports f) (i : Nat) :
    (inner (ports f) (Layered.forward i l)).length ≤ 1 ∧
      (outer (ports f) (Layered.forward i l)).length ≤ 2 := by
  simp [inner,outer,Layered.forward,node_not_port,h]

theorem port_shape (f : CNF Nat) : Shape (Layered.encode f,ports f) := by
  refine ⟨ports_live f,?_⟩
  intro r used
  rcases List.mem_append.mp used with fixed | clauses
  · rcases List.mem_append.mp fixed with front | reverse
    · simp only [Layered.headRows,List.mem_cons,List.not_mem_nil,or_false] at front
      rcases front with rfl | rfl | rfl
      · simp [inner,outer,node_not_port]
      · simp [inner,outer,node_not_port]
      · exact forward_shape List.mem_cons_self _
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp reverse
      simp [Layered.backward,inner,outer,node_not_port]
  · obtain ⟨p,seen,fired⟩ := List.mem_flatMap.mp clauses
    obtain ⟨l,lit,rfl⟩ := List.mem_map.mp fired
    have live : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨p.1,List.fst_mem_of_mem_zipIdx seen,l.2,lit⟩
    exact forward_shape (visible_port live) _

theorem port_projection (f : CNF Nat) (x : Nat → Bool) :
    Projects (Layered.encode f) (ports f) x ↔ ¬ (x Layered.gate = true ∧ f.eval (x ∘ Layered.visible) = true) := by
  constructor
  · rintro ⟨a,sat,agrees⟩ ⟨gate,all⟩
    apply (Layered.completion_iff f a).mp
      ⟨a,by rw [show blend (Layered.scope f) a a = a by funext v; simp [blend]]; exact sat⟩
    have first : a Layered.gate = true := (agrees _ List.mem_cons_self).trans gate
    have eq : f.eval (a ∘ Layered.visible) = f.eval (x ∘ Layered.visible) := by
      apply CNF.eval_congr
      intro v live
      exact agrees _ (visible_port live)
    exact ⟨first,eq.trans all⟩
  · intro fine
    obtain ⟨a,sat⟩ := (Layered.completion_iff f x).mpr fine
    refine ⟨blend (Layered.scope f) a x,sat,fun v live => ?_⟩
    simp [blend,port_disjoint live]

private def missing (a : Nat → Bool) (j : Nat) (v : Nat) : Bool :=
  if v < 3 then decide (v ≠ j) else a (v-3)

private theorem missing_shift (a : Nat → Bool) (j v : Nat) : missing a j (shift v) = a v := by
  simp [missing,shift]

private theorem missing_projects (f : CNF Nat) (a : Nat → Bool) {j : Nat} (small : j < 3) :
    Projects (query f).1 (query f).2 (Layered.lift (missing a j)) := by
  change Projects (Layered.encode (padded f)) (ports (padded f)) _
  rw [port_projection,Layered.lift_visible,pad_eval]
  rintro ⟨_,satisfied⟩
  have slot : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases slot with rfl | rfl | rfl <;> simp [missing] at satisfied

theorem sat_breaks_majority {f : CNF Nat} (yes : f.Satisfiable) : ¬ MajorityClosed (Projects (query f).1 (query f).2) := by
  rintro closed
  obtain ⟨a,sat⟩ := yes
  let x := Layered.lift (missing a 0)
  let y := Layered.lift (missing a 1)
  let z := Layered.lift (missing a 2)
  let w (v : Nat) := majority (x v) (y v) (z v)
  have accepted : Projects (query f).1 (query f).2 w := closed x y z
    (missing_projects f a (j := 0) (by decide)) (missing_projects f a (j := 1) (by decide))
    (missing_projects f a (j := 2) (by decide))
  change Projects (Layered.encode (padded f)) (ports (padded f)) w at accepted
  rw [port_projection] at accepted
  apply accepted
  have gate : w Layered.gate = true := by simp [w,x,y,z,Layered.lift_gate,majority]
  have vote (v : Nat) : (w ∘ Layered.visible) v = majority (missing a 0 v) (missing a 1 v) (missing a 2 v) := by
    have vx := congrFun (Layered.lift_visible (missing a 0)) v
    have vy := congrFun (Layered.lift_visible (missing a 1)) v
    have vz := congrFun (Layered.lift_visible (missing a 2)) v
    change x (Layered.visible v) = missing a 0 v at vx
    change y (Layered.visible v) = missing a 1 v at vy
    change z (Layered.visible v) = missing a 2 v at vz
    simp [w,Function.comp_apply,vx,vy,vz]
  have source : (w ∘ Layered.visible) ∘ shift = a := by
    funext v
    rw [Function.comp_apply,vote,missing_shift,missing_shift,missing_shift]
    cases a v <;> rfl
  refine ⟨gate,?_⟩
  rw [pad_eval,source,sat]
  have zero : w (Layered.visible 0) = true := (vote 0).trans (by simp [majority,missing])
  have one : w (Layered.visible 1) = true := (vote 1).trans (by simp [majority,missing])
  have two : w (Layered.visible 2) = true := (vote 2).trans (by simp [majority,missing])
  simp [Function.comp_apply,zero,one,two]

theorem query_representable_iff (f : CNF Nat) : Representable (query f) ↔ ¬ f.Satisfiable := by
  constructor
  · intro rep yes
    have live : (query f).2 ⊆ (query f).1.vars := fun _ h => CNF.mem_distinctVars.mp (ports_live _ h)
    exact sat_breaks_majority yes ((representable_iff_majority live).mp rep)
  · intro no
    refine ⟨[],by simp,fun x => ?_⟩
    have target : Projects (query f).1 (query f).2 x := by
      change Projects (Layered.encode (padded f)) (ports (padded f)) x
      rw [port_projection,pad_eval]
      rintro ⟨_,both⟩
      rw [Bool.and_eq_true] at both
      exact no ⟨_,both.2⟩
    exact ⟨fun _ => target,fun _ => ⟨x,rfl,fun _ _ => rfl⟩⟩

end CanonicalResidual.PinSummary.ExteriorScope.BinaryDefinability

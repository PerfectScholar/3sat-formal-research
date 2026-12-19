import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegularScopeNative
import ResidualUniformAutarkyNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope

open SignedSharing (Form Triple Source)
open SingleScope (Located coreName encoding regionQuery)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def UniformCover (f : Form) (s : Nat → Prop) : Prop :=
  ∀ r ∈ f, (s r.1 ∨ s r.2.1 ∨ s r.2.2) → s r.1 ∧ (s r.2.1 ∨ s r.2.2)

theorem connector_all_phases (n : Nat) (terminal hub : Bool) :
    ∃ a : Nat → Bool, Source (connector n) a ∧ a (coreName n) = terminal ∧ a 0 = hub := by
  classical
  let prefersTerminal (k : Tag) : Prop := k = 1 ∨ followsTerminal k = true
  let a (x : Nat) : Bool := if ∃ j : Tag, x = name n j ∧ prefersTerminal j then terminal else hub
  have value (k : Tag) : a (name n k) = if prefersTerminal k then terminal else hub := by
    have selected : (∃ j : Tag, name n k = name n j ∧ prefersTerminal j) ↔ prefersTerminal k := by
      constructor
      · rintro ⟨j,eq,prefers⟩
        exact name_injective n eq ▸ prefers
      · exact fun h => ⟨k,rfl,h⟩
    simp only [a,selected]
  have terminalValue : a (coreName n) = terminal := by
    change a (name n 1) = terminal
    rw [value,ite_eq_left (show prefersTerminal 1 from .inl rfl)]
  have hubValue : a 0 = hub := by
    change a (name n 0) = hub
    rw [value,ite_eq_right (show ¬ prefersTerminal 0 by decide)]
  refine ⟨a,connector_model n a ?_,terminalValue,hubValue⟩
  intro k aux
  have off : k ≠ 1 := by intro eq; subst k; contradiction
  rw [value,terminalValue,hubValue]
  simp only [prefersTerminal,off,false_or]

theorem connector_forces_boundaries {n : Nat} {s : Nat → Prop}
    (cover : UniformCover (connector n) s) {k : Tag} (active : s (name n k)) :
    s 0 ∧ s (coreName n) := by
  have applyRow (r : Pattern) (used : r ∈ pattern) := cover (placement n r) (connector_mem.mpr ⟨r,used,rfl⟩)
  have c₁ : (s (coreName n) ∨ s (name n 2) ∨ s (name n 3)) →
      s (coreName n) ∧ (s (name n 2) ∨ s (name n 3)) := applyRow (1,2,3) (by decide)
  have c₂ : (s (coreName n) ∨ s (name n 4) ∨ s (name n 5)) →
      s (coreName n) ∧ (s (name n 4) ∨ s (name n 5)) := applyRow (1,4,5) (by decide)
  have c₃ : (s 0 ∨ s (name n 2) ∨ s (name n 4)) →
      s 0 ∧ (s (name n 2) ∨ s (name n 4)) := applyRow (0,2,4) (by decide)
  have c₄ : (s 0 ∨ s (name n 3) ∨ s (name n 5)) →
      s 0 ∧ (s (name n 3) ∨ s (name n 5)) := applyRow (0,3,5) (by decide)
  fin_cases k
  all_goals first
    | change s 0 at active; tauto
    | change s (coreName n) at active; tauto
    | change s (name n 2) at active; tauto
    | change s (name n 3) at active; tauto
    | change s (name n 4) at active; tauto
    | change s (name n 5) at active; tauto

theorem uniform_forces_ports (q : Query) {s : Nat → Prop} (cover : UniformCover (localRows q) s)
    {x : Nat} (used : x ∈ Pivot.names (localRows q)) (active : s x) :
    s (coreName q.2.1) ∧ s (coreName q.2.2) := by
  have connectorSafe {n : Nat} (key : n ∈ Ports.Closure.keys q) : UniformCover (connector n) s :=
    fun r hr => cover r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨n,key,hr⟩))
  obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp used
  obtain ⟨n,key,k,rfl⟩ := local_name_at_connector hr hx
  have hub := (connector_forces_boundaries (connectorSafe key) active).1
  have terminal (n : Nat) (hn : n ∈ Ports.Closure.keys q) : s (coreName n) :=
    (connector_forces_boundaries (connectorSafe hn) (k := 0) hub).2
  exact ⟨terminal _ (by simp [Ports.Closure.keys]),terminal _ (by simp [Ports.Closure.keys])⟩

def pinnedCNF (q : Query) : CNF Nat :=
  body q.1 ++ [[(q.2.1,true)],[(q.2.2,false)]]

theorem pinnedCNF_exact (q : Query) : (pinnedCNF q).Satisfiable ↔ Pinned q := by
  simp [pinnedCNF,Pinned,CNF.Satisfiable,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,
    Clause.eval_cons,Clause.eval_nil,Literal.eval,body_exact]

private theorem clause_names (r : Triple) {c : Clause Nat} (used : c ∈ Anchors.rowCNF r) :
    c.map Prod.fst = Names r := by
  simp only [Anchors.rowCNF,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> rfl

theorem autarky_covers {q : Query} {s : Finset Nat} {b : Bool}
    (safe : AutarkyWidth.Autarky (pinnedCNF q) s (fun _ => b)) :
    UniformCover q.1 (· ∈ s) := by
  rintro ⟨x,y,z⟩ used hit
  let c₁ : Clause Nat := [(x,false),(y,true),(z,true)]
  let c₂ : Clause Nat := [(x,true),(y,false),(z,false)]
  have one : c₁ ∈ pinnedCNF q := List.mem_append_left _
    (List.mem_flatMap.mpr ⟨(x,y,z),used,by simp [Anchors.rowCNF,c₁]⟩)
  have two : c₂ ∈ pinnedCNF q := List.mem_append_left _
    (List.mem_flatMap.mpr ⟨(x,y,z),used,by simp [Anchors.rowCNF,c₂]⟩)
  have pays (c : Clause Nat) (use : c ∈ pinnedCNF q) (names : c.map Prod.fst = [x,y,z]) :
      ∃ l ∈ c, l.1 ∈ s ∧ b = l.2 := by
    apply safe c use
    have inside : ∃ t ∈ [x,y,z], t ∈ s := by
      rcases hit with h | h | h
      · exact ⟨x,by simp,h⟩
      · exact ⟨y,by simp,h⟩
      · exact ⟨z,by simp,h⟩
    obtain ⟨t,hl,hs⟩ := inside
    rw [← names] at hl
    obtain ⟨l,hlit,same⟩ := List.mem_map.mp hl
    exact ⟨l,hlit,same.symm ▸ hs⟩
  have p₁ := pays c₁ one rfl
  have p₂ := pays c₂ two rfl
  cases b <;>
    simp only [c₁,c₂,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
      exists_eq_left, Bool.true_eq_false,Bool.false_eq_true,eq_self,and_true,and_false,false_or,or_false] at p₁ p₂
  · exact ⟨p₁,p₂⟩
  · exact ⟨p₂,p₁⟩

private theorem blocked_pin {q : Query} {s : Finset Nat} {b sign : Bool} {n : Nat}
    (safe : AutarkyWidth.Autarky (pinnedCNF q) s (fun _ => b))
    (unit : [(n,sign)] ∈ pinnedCNF q) (apart : b ≠ sign) : n ∉ s := by
  intro active
  obtain ⟨l,hl,_,valid⟩ := safe _ unit ⟨(n,sign),List.mem_singleton_self _,active⟩
  obtain rfl := List.mem_singleton.mp hl
  exact apart valid

private theorem key_visible (q : Query) {n : Nat} (hn : n ∈ Ports.Closure.keys q) :
    coreName n ∈ Pivot.names (localRows q) := by
  obtain ⟨r,hr,hit,_⟩ := connector_entrance n
  exact List.mem_flatMap.mpr ⟨r,List.mem_append_right _ (List.mem_flatMap.mpr ⟨n,hn,hr⟩),hit⟩

theorem pinnedCNF_no_uniform (q : Query) (b : Bool) {s : Finset Nat}
    (safe : AutarkyWidth.Autarky (pinnedCNF (localRows q,(place q).2)) s (fun _ => b))
    (within : s ⊆ (pinnedCNF (localRows q,(place q).2)).vars.toFinset) : s = ∅ := by
  let target : Query := (localRows q,(place q).2)
  have noneChosen (v : Nat) (live : v ∈ Pivot.names (localRows q)) : v ∉ s := by
    intro active
    obtain ⟨left,right⟩ := uniform_forces_ports q (autarky_covers safe) live active
    cases b
    · have unit : [(coreName q.2.1,true)] ∈ pinnedCNF target :=
        List.mem_append_right _ (by simp [target,place])
      exact blocked_pin safe unit (by decide) left
    · have unit : [(coreName q.2.2,false)] ∈ pinnedCNF target :=
        List.mem_append_right _ (by simp [target,place])
      exact blocked_pin safe unit (by decide) right
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v selected
  obtain ⟨c,hc,sign,literal⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp (within selected))
  apply noneChosen v _ selected
  rcases List.mem_append.mp hc with internal | pins
  · obtain ⟨r,hr,hc⟩ := List.mem_flatMap.mp internal
    refine List.mem_flatMap.mpr ⟨r,hr,?_⟩
    change v ∈ Names r
    rw [← clause_names r hc]
    exact List.mem_map_of_mem literal
  · change c ∈ [[(coreName q.2.1,true)],[(coreName q.2.2,false)]] at pins
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pins
    rcases pins with rfl | rfl
    · obtain equation := congrArg Prod.fst (List.mem_singleton.mp literal)
      change v = coreName q.2.1 at equation
      exact equation.symm ▸ key_visible q (by simp [Ports.Closure.keys])
    · obtain equation := congrArg Prod.fst (List.mem_singleton.mp literal)
      change v = coreName q.2.2 at equation
      exact equation.symm ▸ key_visible q (by simp [Ports.Closure.keys])

theorem pinnedCNF_fixed (q : Query) (shape : Linear q.1) (b : Bool) :
    UniformAutarky.step (pinnedCNF (regionQuery (place q))) b = pinnedCNF (regionQuery (place q)) := by
  rw [show regionQuery (place q) = (localRows q,(place q).2) from Prod.ext (scoped_rows_exact q shape) rfl]
  apply (UniformAutarky.step_eq_iff_empty ..).mpr
  exact pinnedCNF_no_uniform q b (UniformAutarky.greatest_sound _ b) (UniformAutarky.greatest_within _ b)

theorem protected_prepare_fixed (q : Query) (shape : Linear q.1) :
    UniformAutarky.prepare (pinnedCNF (regionQuery (place q))) = pinnedCNF (regionQuery (place q)) :=
  UniformAutarky.prepare_of_fixed (pinnedCNF_fixed q shape true) (pinnedCNF_fixed q shape false)

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev L := encList (encPair N encBool)

theorem pinnedCNF_poly : ComputableInPolyTime pinnedCNF encQuery encCNF := by
  let pins := snd SignedSharing.encForm E
  have unit₁ : ComputableInPolyTime (fun q : Query => [(q.2.1,true)]) encQuery L :=
    cons' (pins.fst'.prod (const true)) (const [])
  have unit₂ : ComputableInPolyTime (fun q : Query => [(q.2.2,false)]) encQuery L :=
    cons' (pins.snd'.prod (const false)) (const [])
  exact listAppend' (body_poly.comp (fst SignedSharing.encForm E)) (cons' unit₁ (cons' unit₂ (const [])))

theorem image_pinnedCNF_poly {cap : Nat} (g : OrientedWire (cap+2)) :
    ComputableInPolyTime (fun f => pinnedCNF (regionQuery (image g f))) encCNF encCNF :=
  pinnedCNF_poly.comp (image_region_poly g)

def FixedAdmissible (p : Located) : Prop :=
  Admissible p ∧ UniformAutarky.prepare (pinnedCNF (regionQuery p)) = pinnedCNF (regionQuery p)

theorem image_fixedAdmissible {cap : Nat} (g : OrientedWire (cap+2)) (f : CNF Nat) :
    FixedAdmissible (image g f) :=
  ⟨image_promise g f,protected_prepare_fixed _ (wireImage_fixed g f).1.1⟩

def FixedRegionEquality : Set Located :=
  {p | FixedAdmissible p ∧ Wires.RoleExpansion.PinsEqualInAllModels (regionQuery p)}

theorem fixedRegionEquality_coNPHard : coNPHard encoding FixedRegionEquality := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional (0+2)
  apply (NPHard.compl NAEEUThreeSAT_npComplete.2).trans
  refine ⟨image g,image_poly g,fun f => ?_⟩
  change f ∉ NAEEUThreeSAT ↔ FixedAdmissible (image g f) ∧
    Wires.RoleExpansion.PinsEqualInAllModels (regionQuery (image g f))
  rw [and_iff_right (image_fixedAdmissible g f),Wires.RoleExpansion.all_models_equal_iff_no_pinned,image_exact]

theorem P_eq_NP_of_fixedRegionEquality_solver (answer : Located → Bool)
    (runtime : ComputableInPolyTime answer encoding encBool)
    (spec : ∀ p, FixedAdmissible p →
      (answer p = true ↔ Wires.RoleExpansion.PinsEqualInAllModels (regionQuery p)))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  classical
  obtain ⟨g⟩ := exists_orientedWire_unconditional (0+2)
  have inP : NAEEUThreeSAT ∈ P encCNF := by
    refine ⟨fun f => !(answer (image g f)),(bool_not.comp runtime).comp (image_poly g),fun f => ?_⟩
    have answer_exact := (spec _ (image_fixedAdmissible g f)).trans
      ((Wires.RoleExpansion.all_models_equal_iff_no_pinned _).trans (not_congr (image_exact g f)))
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_not.symm.trans (not_congr answer_exact).symm
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P inP enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope

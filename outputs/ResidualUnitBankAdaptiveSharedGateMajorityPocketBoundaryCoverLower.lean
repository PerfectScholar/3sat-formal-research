import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverRealizationExact

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Realization

open Cslib.Logic.PL Cslib.Complexity
open Shortening (Lit Binary)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 1850000

def proxyName (l : Lit) : Nat := 2*l.1+(if l.2 then 1 else 0)
def positiveRow (d : Clause Nat) : Clause Nat := d.map fun l => (proxyName l,true)
def consistency (v : Nat) : Clause Nat := [(proxyName (v,false),false),(proxyName (v,true),false)]

def proxy (f : CNF Nat) : Input := (f.map positiveRow,f.distinctVars.map consistency)

theorem proxy_positive (f : CNF Nat) : Positive (proxy f).1 := by
  intro d hd l hl
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hd
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
  rfl

theorem proxy_width {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 3) : ∀ d ∈ (proxy f).1,d.length ≤ 3 := by
  intro d hd
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  simpa [positiveRow] using thin r hr

theorem proxy_binary (f : CNF Nat) : Binary (proxy f).2 := by
  intro d hd
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hd
  exact le_rfl

def proxyState (a : Assignment) (v : Nat) : Bool := if v%2 = 1 then a (v/2) else !(a (v/2))

theorem proxyState_eval (a : Assignment) (l : Lit) : proxyState a (proxyName l) = true ↔ a l.1 = l.2 := by
  obtain ⟨v,b⟩ := l
  cases b
  · have rem : proxyName (v,false) % 2 = 0 := by simp [proxyName]
    have quo : proxyName (v,false) / 2 = v := by simp [proxyName]
    simp [proxyState,rem,quo]
  · have rem : proxyName (v,true) % 2 = 1 := by simp [proxyName]
    have quo : proxyName (v,true) / 2 = v := by simp [proxyName]; omega
    simp [proxyState,rem,quo]

theorem proxy_sat (f : CNF Nat) : ((proxy f).1 ++ (proxy f).2).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨z,model⟩
    obtain ⟨yes,links⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)
    let a : Assignment := fun v => z (proxyName (v,true))
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    have row : positiveRow r ∈ (proxy f).1 := List.mem_map_of_mem hr
    have accepts := (CNF.eval_eq_true_iff ..).mp yes _ row
    obtain ⟨lit,used,on⟩ := (Clause.eval_eq_true_iff ..).mp accepts
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    apply (Clause.eval_eq_true_iff ..).mpr
    refine ⟨l,hl,?_⟩
    rcases l with ⟨v,_ | _⟩
    · have original : v ∈ f.distinctVars := CNF.mem_distinctVars.mpr
        (CNF.mem_vars.mpr ⟨r,hr,false,hl⟩)
      have linked := (CNF.eval_eq_true_iff ..).mp links (consistency v) (List.mem_map_of_mem original)
      obtain ⟨q,hq,value⟩ := (Clause.eval_eq_true_iff ..).mp linked
      simp only [consistency,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact (Bool.false_ne_true (value.symm.trans on)).elim
      · exact value
    · exact on
  · rintro ⟨a,ha⟩
    refine ⟨proxyState a,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    constructor
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro d hd
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
      obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp ha r hr)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(proxyName l,true),List.mem_map_of_mem hl,(proxyState_eval a l).mpr on⟩
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro d hd
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hd
      cases hv : a v
      · have off : proxyState a (proxyName (v,true)) = false :=
          Bool.eq_false_iff.mpr (fun yes => Bool.false_ne_true (hv.symm.trans ((proxyState_eval a (v,true)).mp yes)))
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(proxyName (v,true),false),by simp [consistency],off⟩
      · have off : proxyState a (proxyName (v,false)) = false :=
          Bool.eq_false_iff.mpr (fun yes => Bool.false_ne_true (((proxyState_eval a (v,false)).mp yes).symm.trans hv))
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(proxyName (v,false),false),by simp [consistency],off⟩

abbrev RowInstance := CNF Nat × Clause Nat

def rows (q : RowInstance) : CNF Nat := collect (build q.1) (catalogue (q.1 ++ [q.2]).distinctVars) q.2

def Counterexample : Set RowInstance :=
  {q | Binary q.1 ∧ ∃ a : Assignment,q.1.eval a = true ∧ (rows q).eval a = true ∧ q.2.eval a = false}

def Representable : Set RowInstance := {q | Binary q.1 ∧
  ∃ g : CNF Nat,(∀ d ∈ g,d.length ≤ 3 ∧ ∀ l ∈ d,l.1 ∈ (q.1 ++ [q.2]).distinctVars) ∧
    ∀ a : Assignment,q.1.eval a = true → (g.eval a = true ↔ q.2.eval a = true)}

def instanceOf (p : Input) : RowInstance := (background p,wide p)

theorem counterexample_instance (p : Input) : instanceOf p ∈ Counterexample ↔ Countermodel p :=
  ⟨And.right,fun h => ⟨background_thin p,h⟩⟩

theorem representable_instance (p : Input) : instanceOf p ∈ Representable ↔ ¬ Countermodel p :=
  ⟨fun h => (no_countermodel_iff p).mpr h.2,fun h => ⟨background_thin p,(no_countermodel_iff p).mp h⟩⟩

theorem proxy_counterexample {f : CNF Nat} (width : ∀ d ∈ f,d.length ≤ 3) :
    instanceOf (proxy f) ∈ Counterexample ↔ f.Satisfiable :=
  (counterexample_instance _).trans
    ((countermodel_iff (proxy_positive _) (proxy_width width) (proxy_binary _)).trans (proxy_sat _))

theorem proxy_representable {f : CNF Nat} (width : ∀ d ∈ f,d.length ≤ 3) :
    instanceOf (proxy f) ∈ Representable ↔ ¬ f.Satisfiable :=
  (representable_instance _).trans
    (not_congr ((counterexample_instance _).symm.trans (proxy_counterexample width)))

def compile (f : CNF Nat) : RowInstance := instanceOf (proxy (toThreeSAT f))

theorem compile_counterexample (f : CNF Nat) : compile f ∈ Counterexample ↔ f ∈ SAT := by
  have width : ∀ d ∈ toThreeSAT f,d.length ≤ 3 := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    simpa using CNF.length_le_three_of_mem_to3CNF hc
  exact (proxy_counterexample width).trans ⟨fun h => (mem_ThreeSAT_toThreeSAT_iff f).mp ⟨width,h⟩,
    fun h => ((mem_ThreeSAT_toThreeSAT_iff f).mpr h).2⟩

theorem compile_representable (f : CNF Nat) : compile f ∈ Representable ↔ f ∉ SAT :=
  (representable_instance _).trans (not_congr ((counterexample_instance _).symm.trans (compile_counterexample f)))

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Realization

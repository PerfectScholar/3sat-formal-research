import ResidualChoiceAffinePairClosure

/-! Ternary masks for binary clauses. Every auxiliary can share the same
default value when lifting a model, even across different masks. -/
namespace CanonicalResidual.ProjectionWidth.AffinePairClosure.Masks

open Cslib.Logic.PL Cslib.Complexity
open AffinePhaseClosure (Lit cofactor)

structure Mask where
  left : Lit
  right : Lit
  u : Nat
  v : Nat
  w : Nat

def ports (m : Mask) : Clause Nat := [m.left,m.right]

def aux (m : Mask) : List Nat := [m.u,m.v,m.w]

def rows (m : Mask) : CNF Nat :=
  [ports m ++ [(m.u,true)],ports m ++ [(m.v,true)],ports m ++ [(m.w,true)],
   [(m.u,false),(m.v,false),(m.w,false)]]

def Legal (m : Mask) : Prop :=
  m.left.1 < m.right.1 ∧
    (m.u ≠ m.left.1 ∧ m.u ≠ m.right.1) ∧
    (m.v ≠ m.left.1 ∧ m.v ≠ m.right.1) ∧
    (m.w ≠ m.left.1 ∧ m.w ≠ m.right.1) ∧
    m.u ≠ m.v ∧ m.u ≠ m.w ∧ m.v ≠ m.w

theorem rows_imply_ports (m : Mask) (a : Nat → Bool) (yes : (rows m).eval a = true) :
    (ports m).eval a = true := by
  cases l : m.left.eval a <;> cases r : m.right.eval a <;>
    cases hu : a m.u <;> cases hv : a m.v <;> cases hw : a m.w <;>
    simp_all [rows,ports,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem rows_of_ports (m : Mask) (a : Nat → Bool) (yes : (ports m).eval a = true)
    (defaults : ∀ v ∈ aux m, a v = false) : (rows m).eval a = true := by
  obtain ⟨l,used,trueLit⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have front (v : Nat) : (ports m ++ [(v,true)] : Clause Nat).eval a = true :=
    (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_append_left _ used,trueLit⟩
  have back : Clause.eval a [(m.u,false),(m.v,false),(m.w,false)] = true :=
    (Clause.eval_eq_true_iff ..).mpr ⟨(m.u,false),by simp,defaults m.u (by simp [aux])⟩
  simp [rows,CNF.eval_cons,front,back]

def source (ms : List Mask) : CNF Nat := ms.flatMap rows

def visible (ms : List Mask) : CNF Nat := ms.map ports

def Fresh (ms : List Mask) : Prop :=
  ∀ m ∈ ms, ∀ v ∈ aux m, v ∉ (visible ms).vars

theorem source_sat {ms : List Mask} (fresh : Fresh ms) :
    (source ms).Satisfiable ↔ (visible ms).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    apply Exists.intro a
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp used
    exact rows_imply_ports m a ((CNF.eval_flatMap_eq_true_iff ..).mp model m hm)
  · rintro ⟨a,model⟩
    let b (v : Nat) := if v ∈ ms.flatMap aux then false else a v
    have same : (visible ms).eval b = (visible ms).eval a := CNF.eval_congr (fun v hv => by
      have old : v ∉ ms.flatMap aux := fun hit => by
        obtain ⟨m,hm,used⟩ := List.mem_flatMap.mp hit
        exact fresh m hm v used hv
      exact ite_eq_right old)
    refine ⟨b,(CNF.eval_flatMap_eq_true_iff ..).mpr ?_⟩
    intro m hm
    apply rows_of_ports m b ((CNF.eval_eq_true_iff ..).mp (same.trans model) _ (List.mem_map_of_mem hm))
    intro v hv
    exact ite_eq_left (List.mem_flatMap.mpr ⟨m,hm,hv⟩)

private def unitBoard (u v w : Nat) : CNF Nat :=
  [[(u,true)],[(v,true)],[(w,true)],[(u,false),(v,false),(w,false)]]

private theorem units_fail {u v w : Nat} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    Probe.Trace 0 (unitBoard u v w) := by
  apply Probe.Trace.unit (u,true) (by simp [unitBoard])
  have one : (unitBoard u v w).restrict u true = [[(v,true)],[(w,true)],[(v,false),(w,false)]] := by
    simp [unitBoard,CNF.restrict,Prod.mk.injEq,uv,uw,Ne.symm uv,Ne.symm uw]
  rw [one]
  apply Probe.Trace.unit (v,true) (by simp)
  have two : (CNF.restrict [[(v,true)],[(w,true)],[(v,false),(w,false)]] v true) =
      [[(w,true)],[(w,false)]] := by
    simp [CNF.restrict,Prod.mk.injEq,vw,Ne.symm vw]
  rw [two]
  apply Probe.Trace.unit (w,true) (by simp)
  apply Probe.Trace.empty
  simp [CNF.restrict]

theorem mask_trace {m : Mask} (ok : Legal m) :
    Probe.Trace 0 (cofactor (cofactor (rows m) (Unate.flip m.left)) (Unate.flip m.right)) := by
  rcases m with ⟨⟨x,p⟩,⟨y,q⟩,u,v,w⟩
  obtain ⟨order,⟨ux,uy⟩,⟨vx,vy⟩,⟨wx,wy⟩,uv,uw,vw⟩ := ok
  simp only at ux uy vx vy wx wy uv uw vw
  have xy : x ≠ y := Nat.ne_of_lt order
  have equal : cofactor (cofactor (rows ⟨(x,p),(y,q),u,v,w⟩) (Unate.flip (x,p)))
      (Unate.flip (y,q)) = unitBoard u v w := by
    cases p <;> cases q <;>
      simp [cofactor,Unate.flip,rows,ports,CNF.restrict,unitBoard,Prod.mk.injEq,xy,Ne.symm xy,
        ux,uy,vx,vy,wx,wy,Ne.symm ux,Ne.symm uy,Ne.symm vx,Ne.symm vy,Ne.symm wx,Ne.symm wy]
  rw [equal]
  exact units_fail uv uw vw

theorem mask_learned {f : CNF Nat} {m : Mask} (ok : Legal m) (included : rows m ⊆ f) :
    ports m ∈ learned f := by
  have incident {l : Lit} (used : l ∈ ports m) : Unate.flip l ∈ BinaryAffine.boundary f := by
    have seen : l ∈ ports m ++ [(m.u,true)] := List.mem_append_left _ used
    have group : ports m ++ [(m.u,true)] ∈ rows m := by simp [rows]
    have name : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨_,included group,l.2,seen⟩
    rcases l with ⟨x,p⟩
    exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr name)
  have trace := (mask_trace ok).mono
    (Probe.restrict_mono (Probe.restrict_mono included _ _) _ _)
  have rejected := Probe.trace_scan 0 _ trace
  have bad : AffinePhaseClosure.failed (cofactor f (Unate.flip m.left)) (Unate.flip m.right) = true := by
    exact (Bool.or_eq_true _ _).mpr (Or.inl rejected)
  rcases m with ⟨⟨x,p⟩,⟨y,q⟩,u,v,w⟩
  apply learned_exact.mpr
  refine ⟨Unate.flip (x,p),incident (l := (x,p)) (by simp [ports]),
    Unate.flip (y,q),incident (l := (y,q)) (by simp [ports]),ok.1,bad,?_⟩
  cases p <;> cases q <;> rfl

theorem recovered_all {ms : List Mask} (legal : ∀ m ∈ ms, Legal m) :
    visible ms ⊆ learned (source ms) := by
  intro r seen
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp seen
  exact mask_learned (legal m hm) (fun _ hr => List.mem_flatMap.mpr ⟨m,hm,hr⟩)

theorem covered_binary_exact {ms : List Mask} (legal : ∀ m ∈ ms, Legal m) (fresh : Fresh ms) :
    binaryReject (strengthen (source ms)) = false ↔ (source ms).Satisfiable := by
  constructor
  · intro keep
    have live : (BinaryAffine.binaryCore (strengthen (source ms))).Satisfiable := by
      by_contra no
      have bad := (binaryReject_exact _).mpr no
      rw [keep] at bad
      contradiction
    obtain ⟨a,model⟩ := live
    apply source_sat fresh |>.mpr
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (learned_in_core (recovered_all legal hr)))⟩
  · rintro ⟨a,model⟩
    exact Bool.eq_false_iff.mpr (fun bad => binaryReject_sound bad ⟨a,(strengthen_exact _ _).mpr model⟩)

end CanonicalResidual.ProjectionWidth.AffinePairClosure.Masks

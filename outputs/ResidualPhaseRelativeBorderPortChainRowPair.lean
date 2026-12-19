import ResidualPhaseRelativeBorderPortChainBinaryInterfaceNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.RowPair

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open ProjectedPins (Binary viable viable_exact)

theorem viable_append_swap {q : CNF Nat} (binary : Binary q) (p r : Pins) :
    viable q (p++r)=true ↔ viable q (r++p)=true := by
  rw [viable_exact binary,viable_exact binary]
  simp only [List.mem_append,or_comm]

theorem viable_double {q : CNF Nat} (binary : Binary q) (p : Pins) :
    viable q (p++p)=true ↔ viable q p=true := by
  rw [viable_exact binary,viable_exact binary]
  simp only [List.mem_append,or_self]

theorem joint_extension {q : CNF Nat} (binary : Binary q) (sat : q.Satisfiable) (rows : List Pins) :
    (∀ p∈rows, ∀ r∈rows, viable q (p++r)=true) ↔
      ∃ a : Nat → Bool, q.eval a=true ∧ ∀ p∈rows.flatten, a p.1=p.2 := by
  constructor
  · intro pair
    let forbid : Literal Nat → Literal Nat := fun p => (p.1,!p.2)
    let test : Clause Nat := rows.flatten.map forbid
    have represents {l : Literal Nat} (used : l∈test) :
        ∃ p∈rows, ∃ pin∈p, forbid pin=l := by
      obtain ⟨pin,inFlat,rfl⟩ := List.mem_map.mp used
      obtain ⟨p,known,seen⟩ := List.mem_flatten.mp inFlat
      exact ⟨p,known,pin,seen,rfl⟩
    have falseLit {a : Nat → Bool} {p : Literal Nat} (pass : a p.1=p.2) : a (forbid p).1≠(forbid p).2 := by
      change a p.1≠ !p.2
      rw [pass]
      cases p.2 <;> decide
    have short (r : Clause Nat) (width : r.length≤2) (sub : r⊆test) : BinarySubclause.CanFalsify q r := by
      rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨n,rest⟩⟩⟩
      · obtain ⟨a,ha⟩ := sat
        exact ⟨a,ha,rfl⟩
      · obtain ⟨p,hp,pin,hit,rfl⟩ := represents (sub (show l∈[l] by simp))
        obtain ⟨a,ha,holds⟩ := (viable_exact binary _).mp (pair p hp p hp)
        refine ⟨a,ha,Bool.eq_false_iff.mpr ?_⟩
        intro yes
        obtain ⟨l,hl,pass⟩ := (Clause.eval_eq_true_iff _ _).mp yes
        obtain rfl := List.mem_singleton.mp hl
        exact falseLit (holds pin (List.mem_append_left _ hit)) pass
      · obtain ⟨p,hp,pin,hit,rfl⟩ := represents (sub (show l∈[l,m] by simp))
        obtain ⟨r,hr,tag,seen,rfl⟩ := represents (sub (show m∈[forbid pin,m] by simp))
        obtain ⟨a,ha,holds⟩ := (viable_exact binary _).mp (pair p hp r hr)
        refine ⟨a,ha,Bool.eq_false_iff.mpr ?_⟩
        intro yes
        obtain ⟨l,hl,pass⟩ := (Clause.eval_eq_true_iff _ _).mp yes
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with rfl | rfl
        · exact falseLit (holds pin (List.mem_append_left _ hit)) pass
        · exact falseLit (holds tag (List.mem_append_right _ seen)) pass
      · simp at width
    obtain ⟨a,ha,no⟩ := BinarySubclause.falsify_of_pairs q binary test short
    refine ⟨a,ha,fun p hp => ?_⟩
    by_contra wrong
    have flipped : a p.1= !p.2 := by cases x : a p.1 <;> cases y : p.2 <;> simp [x,y] at wrong ⊢
    have used : forbid p∈test := List.mem_map_of_mem hp
    have yes := (Clause.eval_eq_true_iff _ _).mpr ⟨forbid p,used,flipped⟩
    simp [no] at yes
  · rintro ⟨a,model,pins⟩ p hp r hr
    refine (viable_exact binary _).mpr ⟨a,model,fun t ht => pins t ?_⟩
    rcases List.mem_append.mp ht with h | h
    · exact List.mem_flatten.mpr ⟨p,hp,h⟩
    · exact List.mem_flatten.mpr ⟨r,hr,h⟩

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.RowPair

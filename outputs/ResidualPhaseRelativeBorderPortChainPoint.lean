import ResidualPhaseRelativeBorderPortChainProblem

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open NeutralCycle (Gate Mix)

def binaryRow (a : Nat → Bool) (g : Gate) : Clause Nat :=
  [(g.1,!read a g.2.2),(g.2.1,!read a g.2.2)]

def cofactor (a : Nat → Bool) (gs : List Gate) : CNF Nat := gs.map (binaryRow a)

private theorem row_exact (a b : Nat → Bool) (g : Gate) :
    (binaryRow a g).eval b=true ↔ holds a b g := by
  cases x : b g.1 <;> cases y : b g.2.1 <;> cases q : read a g.2.2 <;>
    simp [binaryRow,holds,Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y,q]

theorem cofactor_exact (a : Nat → Bool) (gs : List Gate) :
    TwoSAT.solve (cofactor a gs)=true ↔ region a gs := by
  rw [TwoSAT.solve_eq_true_iff_mem]
  constructor
  · rintro ⟨_,b,model⟩
    exact ⟨b,fun g hg => (row_exact a b g).mp
      ((CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem hg))⟩
  · rintro ⟨b,valid⟩
    refine ⟨?_,b,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    · intro r used
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
      exact Nat.le_refl 2
    · intro r used
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp used
      exact (row_exact a b g).mpr (valid g hg)

def boundaryRow (g : Gate) : Clause Nat := [(g.2.2-2,true)]

def support (net : Network) : CNF Nat := net.flatMap (fun gs => gs.map boundaryRow)

private theorem support_name {net : Network} {gs : List Gate} (used : gs∈net) {g : Gate} (inGate : g∈gs) :
    g.2.2-2∈(support net).vars :=
  CNF.mem_vars.mpr ⟨boundaryRow g,List.mem_flatMap.mpr ⟨gs,used,List.mem_map_of_mem inGate⟩,true,List.mem_cons_self⟩

theorem support_length (net : Network) : (support net).vars.length≤(encodeNet net).length := by
  have regionSize (gs : List Gate) : (CNF.vars (gs.map boundaryRow)).length=gs.length := by
    unfold CNF.vars boundaryRow
    simp [Function.comp_def]
  have count : (support net).vars.length=(net.map List.length).sum := by
    induction net with
    | nil => rfl
    | cons gs tail ih =>
      have append (f h : CNF Nat) : (f++h : CNF Nat).vars=f.vars++h.vars := by simp [CNF.vars]
      change (CNF.vars ((gs.map boundaryRow) ++ support tail)).length=((gs::tail).map List.length).sum
      rw [append,List.length_append,regionSize,ih]
      rfl
  rw [count]
  exact (List.sum_le_sum fun gs _ => length_le_length_encList encodeGate gs).trans
    (sum_length_le_length_encList encodeRegion net)

def assigned (net : Network) (w : List Bool) : Nat → Bool := SAT.assignment (support net) w

def verify (p : Network × List Bool) : Bool :=
  p.1.all fun gs => TwoSAT.solve (cofactor (assigned p.1 p.2) gs)

theorem verify_exact (net : Network) (w : List Bool) :
    verify (net,w)=true ↔ ∀ gs∈net, region (assigned net w) gs := by
  simp only [verify,List.all_eq_true,cofactor_exact]

theorem boundary_support_agrees (net : Network) (a : Nat → Bool) (w : List Bool) {gs : List Gate}
    (used : gs∈net) {g : Gate} (here : g∈gs) :
    read (assigned net ((support net).vars.map a++w)) g.2.2 = read a g.2.2 := by
  have member := support_name used here
  generalize eq : g.2.2=k at member ⊢
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      change k∈(support net).vars at member
      exact SAT.assignment_vars_map_append (support net) a w member

def rawBoundarySAT : Set Network := {net | Feasible net}

theorem isVerifier : IsVerifier encodeNet Polynomial.X verify rawBoundarySAT := by
  refine IsVerifier.of_padding (fun net w _ yes => ⟨assigned net w,(verify_exact net w).mp yes⟩) ?_
  rintro net ⟨a,valid⟩
  refine ⟨(support net).vars.map a,by simpa using support_length net,?_⟩
  intro k
  apply (verify_exact ..).mpr
  intro gs used
  obtain ⟨b,model⟩ := valid gs used
  refine ⟨b,fun g hg => ?_⟩
  unfold holds
  rw [boundary_support_agrees net a _ used hg]
  exact model g hg

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain

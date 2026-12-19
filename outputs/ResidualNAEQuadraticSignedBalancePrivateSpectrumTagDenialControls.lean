import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagDenialNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagDenial.Controls

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000

def r0 : TallyRow := ([(0,3),(1,2),(2,4),(3,3)],[-6,-4,-2,0,4,12])
def r1 : TallyRow := ([(0,3),(1,3),(2,4),(3,2)],[-6,-2,0,2,6])
def r2 : TallyRow := ([(0,3),(1,4),(2,1),(3,3)],[-11,-5,-3,-1,1,5,11])
def r3 : TallyRow := ([(0,2),(1,3),(2,4),(3,4)],[-5,-3,3,9])
def conflict : TallyState := ([],[r0,r1,r2,r3])

def rs : Reports :=
  [(r0,r1,[(true,true),(true,false),(false,true)]),
   (r0,r2,[(true,true),(false,false),(false,true)]),
   (r0,r3,[(true,false),(false,false),(true,true)]),
   (r1,r2,[(false,false),(true,true),(true,false)]),
   (r1,r3,[(false,true),(false,false),(true,true)]),
   (r2,r3,[(true,false),(false,false),(false,true)])]

theorem exact_reports : TagClosure.reports 13 conflict=rs := by
  apply beq_iff_eq.mp
  decide +kernel

theorem initial_board : (TagClosure.initial 13 conflict).1=[] := by decide +kernel

theorem all_images_nonaffine : rs.all (fun p=>p.2.2.length==3)=true ∧ TagClosure.offers [] rs=[] := by decide +kernel

theorem close_if_no_offers (cap : Nat) (s : TallyState)
    (empty : (TagClosure.initial cap s).1=[])
    (offers : TagClosure.offers [] (TagClosure.reports cap s)=[]) :
    TagClosure.close cap s=TagClosure.initial cap s := by
  have stepFixed : TagClosure.step (TagClosure.reports cap s) (TagClosure.initial cap s)=TagClosure.initial cap s := by
    apply Prod.ext
    · simp [TagClosure.step,TagClosure.learned,empty,offers]
    · simp [TagClosure.step,TagClosure.pending,empty,offers]
  exact Function.iterate_fixed stepFixed _

theorem closed_board : (TagClosure.close 13 conflict).1=[] := by
  rw [close_if_no_offers 13 conflict initial_board (by rw [exact_reports]; exact all_images_nonaffine.2)]
  exact initial_board

theorem previous_unresolved : TagClosure.solve 13 conflict=none := by
  unfold TagClosure.solve
  rw [closed_board]
  decide +kernel

def clauses : CNF Nat :=
  [[(1,true),(3,true)],[(1,false),(5,true)],[(1,true),(7,false)],
   [(3,true),(5,false)],[(3,false),(7,true)],[(5,false),(7,false)]]

theorem shared_pair_clauses : (query [] rs).2=clauses := by decide +kernel

theorem binary_unsat : binaryCheck [] rs=false := by
  unfold binaryCheck
  rw [shared_pair_clauses]
  decide +kernel

theorem new_solver : solve 13 conflict=some false := by
  change (match TagClosure.solve 13 conflict with | some b=>some b | none=>if binaryCheck (data 13 conflict).2 (data 13 conflict).1 then none else some false)=some false
  rw [previous_unresolved,data_equations,closed_board,show (data 13 conflict).1=rs from exact_reports]
  simp [binary_unsat]

def changed : TallyState := ([],[(r0.1,2::r0.2),r1,r2,r3])

def witness (v : Nat) : Bool := v==2 || v==3

theorem changed_has_model : Direction.Models changed witness := by
  refine ⟨by simp [changed,AffineSystem.Holds],?_⟩
  intro row mem
  simp only [changed,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> unfold Direction.Holds <;> decide +kernel

theorem changed_binary_consistent : binaryCheck (data 13 changed).2 (data 13 changed).1=true :=
  check_of_model 13 changed ((TallyBank.Closure.validFlag_exact 13 changed).mp (by decide +kernel)) witness changed_has_model

#print axioms exact_reports
#print axioms all_images_nonaffine
#print axioms previous_unresolved
#print axioms shared_pair_clauses
#print axioms binary_unsat
#print axioms new_solver
#print axioms changed_has_model
#print axioms changed_binary_consistent

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagDenial.Controls


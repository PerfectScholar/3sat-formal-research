import ResidualAffinePrivateBranchBanksRun
import ResidualAffinePrivateBranchBanksLower
import ResidualAffinePrivateDenialControls

open CanonicalResidual
open Cslib.Logic.PL
open AffineDenialHullFeedback (Agenda)
open AffinePrivateDenialPair
open AffinePrivateDenialPair.Controls (sharedThree)
open AffinePrivateDenialPair.BranchBanks

def tautScope (n : Nat) : CNF Nat := (List.range n).map fun i => [(i+1,true),(i+1,false)]

def negative : Agenda := (tautScope 4,
  [[⟨[0,1,2],false⟩],[⟨[0,1,2],true⟩],[⟨[0,3,4],false⟩]])

def stillWide : Agenda := (tautScope 5,
  [[⟨[0,1,2,3],false⟩],[⟨[0,1,2,4],false⟩],[⟨[0,1,2,5],false⟩]])

/-- info: (none, some true, none, some false, none) -/
#guard_msgs in
#eval (AffinePrivateDenialPair.finish sharedThree,BranchBanks.finish sharedThree,
       AffinePrivateDenialPair.finish negative,BranchBanks.finish negative,
       BranchBanks.finish stillWide)

/-- info: (some true, none) -/
#guard_msgs in
#eval (BranchBanks.attempt sharedThree 0,BranchBanks.attempt sharedThree 1)

/-- info: (48, 0, 48, 48, 2304) -/
#guard_msgs in
#eval let banks := project 0 (Lower.source 24)
      ((Lower.source 24).length,banks.1.length,banks.2.1.length,banks.2.2.length,
        (expand banks).length)

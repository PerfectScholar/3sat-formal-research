import ResidualConditionalHornGroupedAffineCheck

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 26000
set_option maxHeartbeats 19000000

def gates (o : Nat) : List AffineCertificate.Gate :=
  [(o,o+1,o+7,false),(o+7,o+2,o+8,false),(o,o+3,o+4,false),
    (o+1,o+6,o+5,false),(o+2,o+4,o+5,false)]

def link (o : Nat) : Rows :=
  [[(o+3,false),(o+6,true)],[(o+3,true),(o+6,false)]]

def head (side : Bool) : Row :=
  [(18,side),(if side then 19 else 20,true)]

def port (side : Bool) : Lit := (if side then 8 else 17,true)

def seeds : Rows := link 0 ++ link 9 ++ [[(19,false)],[(20,false)]]

def raw : Rows := (gates 0 ++ gates 9).flatMap AffineCertificate.rows ++
  [head true ++ [port true],head false ++ [port false]] ++ seeds

def frame : Rows := seeds ++
  [[(18,true),(8,true)],[(8,true),(18,true)],[(18,false),(17,true)],[(17,true),(18,false)]]

private def litCode (l : Lit) : Nat := 2*l.1 + if l.2 then 1 else 0

private def key (h : Row) : Nat :=
  let u := litCode (h[0]?.getD (0,false))
  let v := litCode (h[1]?.getD (0,false))
  42*(min u v) + max u v

private def masks : List (Nat × Nat) :=
  [
    (2,393267),(3,393617),(6,393417),(7,393393),(8,393393),(9,393417),(14,393617),
    (15,393267),(44,393634),(45,393216),(48,393336),(49,393216),(50,393336),(51,393216),
    (56,393634),(57,393216),(94,393394),(95,393418),(96,393418),(97,393394),(98,393634),
    (99,393267),(136,393336),(137,393216),(138,393336),(139,393216),(140,393617),(141,393216),
    (176,393566),(177,393510),(178,393510),(179,393566),(182,393382),(183,393508),(184,393508),
    (185,393382),(218,393336),(219,393216),(220,393336),(221,393216),(224,393602),(225,393216),
    (226,393602),(227,393216),(260,393336),(261,393417),(302,393393),(303,393216),(346,393336),
    (347,393566),(388,393510),(389,393216),(432,393336),(433,393394),(474,393418),(475,393216),
    (604,393602),(605,393382),(646,393508),(647,393216),(753,393216),(776,421376),(777,467456),
    (780,496128),(781,483840),(782,483840),(783,496128),(788,467456),(789,421376),(818,476160),
    (819,395264),(822,454656),(823,393216),(824,454656),(825,393216),(830,476160),(831,395264),
    (868,484352),(869,496640),(870,496640),(871,484352),(872,476160),(873,421376),(910,454656),
    (911,393216),(912,454656),(913,393216),(914,467456),(915,395264),(950,441344),(951,412672),
    (952,412672),(953,441344),(956,85248),(957,411648),(958,411648),(959,85248),(992,520192),
    (993,458752),(994,520192),(995,458752),(998,459776),(999,256),(1000,459776),(1001,256),
    (1034,454656),(1035,496128),(1076,483840),(1077,393216),(1120,520192),(1121,441344),(1162,412672),
    (1163,458752),(1206,454656),(1207,484352),(1248,496640),(1249,393216),(1378,459776),(1379,85248),
    (1420,411648),(1421,256),(1511,256),(1553,458752),(1593,131456)]

private def witness (h : Row) (v : Nat) : Bool :=
  (((masks.find? (fun item => item.1 == key h)).getD (0,0)).2).testBit v

theorem each_uncovered_group_has_frame_model :
    (Grouped.prepare raw).2.1.all (fun g =>
      frame.contains g.1 || (g.2 ++ frame).eval (witness g.1)) = true := by decide +kernel

#print axioms each_uncovered_group_has_frame_model

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Controls

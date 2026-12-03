import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_10785.Census
private def col (k j : Nat) : Nat := if j == 0 then 0 else k / 3 ^ (j-1) % 3
private def delta (c : Nat → Nat) (a b : Nat) : Nat := (c b + 3 - c a) % 3
private def edges : List (Nat × Nat × Nat) := [(0,2,3),(0,4,3),(0,6,3),(0,7,2),(1,4,1),(2,3,3),(3,4,3),(3,6,1),(4,7,3),(5,6,3),(5,7,2),(6,7,3)]
private def valid (c : Nat → Nat) : Bool :=
  edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d))
private def sols : List Nat := (List.range 2187).filter (fun k => valid (col k))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closed_sols : sols = [1731, 1734] := by decide +kernel

theorem counts :
  (List.range 3).map (fun c => (sols.filter (fun k => col k 1 == c)).length) = [2, 0, 0] ∧
  ([1,2] : List Nat).map (fun c => (sols.filter (fun k => delta (col k) 0 4 == c)).length) = [2, 0] := by
  rw [closed_sols]
  decide +kernel
end PEqualNP.Outside.L_lib_10785.Census

theorem PEqualNP.Outside.L_lib_10785 :
  let edges : List (Nat × Nat × Nat) := [(0,2,3),(0,4,3),(0,6,3),(0,7,2),(1,4,1),(2,3,3),(3,4,3),(3,6,1),(4,7,3),(5,6,3),(5,7,2),(6,7,3)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let col := fun (k j : Nat) => if j == 0 then 0 else k / 3 ^ (j-1) % 3; let solutions := (List.range 2187).filter (fun k => valid (col k)); (List.range 3).map (fun b => (solutions.filter (fun k => col k 1 == b)).length) = [2,0,0] ∧ ([1,2] : List Nat).map (fun b => (solutions.filter (fun k => delta (col k) 0 4 == b)).length) = [2,0] :=
  PEqualNP.Outside.L_lib_10785.Census.counts

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_10457.Census
private def edges : List (Nat × Nat × Nat) := [(0,2,3),(1,2,3),(1,3,2),(1,4,3),(1,7,3),(2,5,1),(3,6,3),(4,6,3),(5,6,3),(6,7,3)]
private def delta (c : Nat → Nat) (a b : Nat) : Nat := (c b + 3 - c a) % 3
private def valid (c : Nat → Nat) : Bool :=
  edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d))
private def cs : List Nat := List.range 3
private def col (k a b j : Nat) : Nat :=
  if j == 0 then 0 else if j == 6 then a else if j == 7 then b else k / 3 ^ (j-1) % 3
private def views : List (Nat × Nat) :=
  (List.range 243).map (fun k => let sizes := cs.map (fun a => (cs.filter (fun b => valid (col k a b))).length);
    (sizes.sum,(sizes.filter (fun s => s != 0)).length))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closed_views : views = [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(3,2),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(3,2),(0,0),(0,0),(0,0),(0,0),(0,0)] := by decide +kernel

theorem counts :
  (List.range 10).map (fun s => (views.filter (fun w => w.1 == s)).length) = [237, 2, 2, 2, 0, 0, 0, 0, 0, 0] ∧
  (List.range 4).map (fun s => (views.filter (fun w => w.2 == s)).length) = [237, 4, 2, 0] := by
  rw [closed_views]
  decide +kernel
end PEqualNP.Outside.L_lib_10457.Census

theorem PEqualNP.Outside.L_lib_10457 :
  let edges : List (Nat × Nat × Nat) := [(0,2,3),(1,2,3),(1,3,2),(1,4,3),(1,7,3),(2,5,1),(3,6,3),(4,6,3),(5,6,3),(6,7,3)]; let delta := fun (c : Nat → Nat) (a b : Nat) => (c b + 3 - c a) % 3; let valid := fun (c : Nat → Nat) => edges.all (fun e => let d := delta c e.1 e.2.1; d != 0 && (e.2.2 == 3 || e.2.2 == d)); let cs := List.range 3; let col := fun (k a b j : Nat) => if j == 0 then 0 else if j == 6 then a else if j == 7 then b else k / 3 ^ (j-1) % 3; let views := (List.range 243).map (fun k => let sizes := cs.map (fun a => (cs.filter (fun b => valid (col k a b))).length); (sizes.sum,(sizes.filter (fun s => s != 0)).length)); (List.range 10).map (fun s => (views.filter (fun w => w.1 == s)).length) = [237,2,2,2,0,0,0,0,0,0] ∧ (List.range 4).map (fun s => (views.filter (fun w => w.2 == s)).length) = [237,4,2,0] :=
  PEqualNP.Outside.L_lib_10457.Census.counts

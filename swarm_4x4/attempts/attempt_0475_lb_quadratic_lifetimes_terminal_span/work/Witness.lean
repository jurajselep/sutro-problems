import WitnessData

namespace QuotientWitness

open Matmul4x4.Spec Matmul4x4.Proofs
open Algebra DependencyPaths DeadlineQuotient Pigeonhole SpaceTime CutwidthM1 TierDecomp

abbrev Coords := List (Fin 32 × Fin 32)

def project (coords : Coords) (q : QuadForm) (i : Nat) : Bool :=
  match coords[i]? with
  | none => false
  | some (a,b) => q a b

theorem project_zero (coords : Coords) : project coords qZero = portSpace.zero := by
  funext i
  unfold project
  split <;> rfl

theorem project_add (coords : Coords) (x y : QuadForm) :
    project coords (qAdd x y) = portSpace.add (project coords x) (project coords y) := by
  funext i
  change project coords (qAdd x y) i = bxor (project coords x i) (project coords y i)
  unfold project
  split <;> rfl

def addrCheck (coords : Coords) (m : Mem) (a : Nat) : Bool :=
  match memGet m a with
  | none => true
  | some v => coords.all fun (x,y) => !(qOfPoly v x y)

theorem addr_sound {coords : Coords} {m : Mem} {a : Nat} {v : Poly}
    (h : addrCheck coords m a = true) (hv : memGet m a = some v) :
    project coords (qOfPoly v) = portSpace.zero := by
  funext i
  change project coords (qOfPoly v) i = false
  unfold project
  cases hidx : coords[i]? with
  | none => rfl
  | some p =>
    unfold addrCheck at h
    rw [hv] at h
    have hfalse := List.all_eq_true.mp h p (List.mem_of_getElem? hidx)
    simpa using hfalse

def mulCheck (eligible : Nat → Bool) (coords : Coords) (m : Mem) : List Inst → Bool
  | [] => true
  | i :: rest =>
    match stepInst m 0 i with
    | none => false
    | some (next, _) =>
      (match i with
       | .mul d _ _ => !(eligible d) || addrCheck coords next d
       | _ => true) && mulCheck eligible coords next rest

theorem mul_sound (eligible : Nat → Bool) (coords : Coords) (m : Mem) (ops : List Inst)
    (h : mulCheck eligible coords m ops = true) :
    ProductsKilled (fun a => eligible a = true)
      (fun v => project coords (qOfPoly v) = portSpace.zero) m ops := by
  induction ops generalizing m with
  | nil => trivial
  | cons i rest ih =>
    simp only [ProductsKilled, mulCheck] at *
    cases step : stepInst m 0 i with
    | none => simp [step] at h
    | some pair =>
      obtain ⟨next, cn⟩ := pair
      simp only [step, Bool.and_eq_true] at h
      refine ⟨?_, ih next h.2⟩
      cases i with
      | mul d s t =>
        intro hd v hv
        apply addr_sound _ hv
        simpa [hd] using h.1
      | copy | add | sub => trivial

def finalPorts (coords : Coords) (f : Mem) (a : Nat) : Nat → Bool :=
  project coords (qOfPoly ((memGet f a).getD []))

def pivotCheck (coords : Coords) (f : Mem) (chosen : List Nat) : Bool :=
  (List.range chosen.length).all fun i =>
    (List.range chosen.length).all fun j =>
      (nthDef portSpace.zero (chosen.map (finalPorts coords f)) i j) == (i == j)

theorem fixture_bound (S : Nat) (coords : Coords) (win post : List Inst)
    (outs chosen : List Nat) {m mid f : Mem} {c cm cf : Nat}
    (hw : runOps m c win = some (mid, cm))
    (hf : runOps mid cm post = some (f, cf))
    (ha : (List.range (S+1)).all (addrCheck coords m) = true)
    (hb : (liveAt post outs).all (fun a => decide (a ≤ S) || addrCheck coords mid a) = true)
    (hc : mulCheck (fun a => decide (a ≤ S)) coords m win = true)
    (hd : mulCheck (fun _ => true) coords mid post = true)
    (he : chosen.all (fun a => outs.contains a && (memGet f a).isSome) = true)
    (hp : pivotCheck coords f chosen = true) :
    chosen.length ≤ traceCount isQNonZero S m win := by
  have h := window_read_bound S win post (project coords) (project_zero coords)
    (project_add coords) hw hf (by
      intro a v hal hv
      exact addr_sound (List.all_eq_true.mp ha a (List.mem_range.mpr (by omega))) hv)
    outs (by
      intro a hal v hgt hv
      have hb' := List.all_eq_true.mp hb a hal
      simp [show ¬a ≤ S by omega] at hb'
      exact addr_sound hb' hv)
    (by simpa using mul_sound _ _ _ _ hc)
    (by simpa using mul_sound _ _ _ _ hd)
    (chosen.map (finalPorts coords f)) (by
      intro i j hi hj
      simp only [List.length_map] at hi hj
      have hpi := List.all_eq_true.mp hp i (List.mem_range.mpr hi)
      have hpj := List.all_eq_true.mp hpi j (List.mem_range.mpr hj)
      exact of_decide_eq_true hpj)
    (by
      intro w hw'
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hw'
      have hc' := List.all_eq_true.mp he a ha'
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc'
      refine ⟨a, hc'.1, ?_⟩
      cases hv : memGet f a with
      | none => simp [hv] at hc'
      | some v => exact ⟨v, rfl, by simp [finalPorts, hv]⟩)
  simpa using h

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def m0 : Mem := List.zip inputs (symbolicInputs 4)
def m1 : Mem := ((runOps m0 0 w0).getD ([],0)).1
def m2 : Mem := ((runOps m1 0 w1).getD ([],0)).1
def m3 : Mem := ((runOps m2 0 w2).getD ([],0)).1
def c0 : Nat := ((runOps m0 0 w0).getD ([],0)).2
def c1 : Nat := ((runOps m1 0 w1).getD ([],0)).2
def c2 : Nat := ((runOps m2 0 w2).getD ([],0)).2

theorem first : 3 ≤ traceCount isQNonZero 25 m0 w0 := by
  exact fixture_bound 25 r0 w0 (w1 ++ w2) outputs a0
    (c := 0) (mid := m1) (cm := c0) (f := m3) (cf := c0+c1+c2)
    (by rfl) (by rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem second : 2 ≤ traceCount isQNonZero 25 m1 w1 := by
  exact fixture_bound 25 r1 w1 w2 outputs a1
    (c := 0) (mid := m2) (cm := c1) (f := m3) (cf := c1+c2)
    (by rfl) (by rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem third : 5 ≤ traceCount isQNonZero 25 m2 w2 := by
  exact fixture_bound 25 r2 w2 [] outputs a2
    (c := 0) (mid := m3) (cm := c2) (f := m3) (cf := c2)
    (by rfl) (by rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem incumbent_above25_quadratic : 10 ≤ traceCount isQNonZero 25 m0 (w0 ++ w1 ++ w2) := by
  apply add_window_bounds 25 5 5 (w0 ++ w1) w2 (c := 0) (mid := m2) (cm := c0+c1)
    (f := m3) (cf := c0+c1+c2) (by rfl) (by rfl) _ third
  exact add_window_bounds 25 3 2 w0 w1 (c := 0) (mid := m1) (cm := c0) (f := m2)
    (cf := c0+c1) (by rfl) (by rfl) first second

#print axioms incumbent_above25_quadratic

end QuotientWitness

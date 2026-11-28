import Matmul4x4.Proofs.DirectionInventory
import Matmul4x4.Proofs.MatchingEndpoints

namespace Matmul4x4.Proofs.PhysicalPointLines
open Pigeonhole Algebra CharacterRows CharacterIntersection DirectionInventory MatchingEndpoints

def leaf (t : F) : List F → Nat
  | [a] => b2n (a==t)
  | _ => 0

def third (t : F) : List F → Nat
  | [a,b] => b2n (xorTag a b==t)
  | _ => 0

def line (t : F) : List F → Nat
  | [a,b] => b2n (a==t) + b2n (b==t) + b2n (xorTag a b==t)
  | _ => 0

private theorem places (t : F) (vs : List (List F)) (shape : ∀ es∈vs, es.length=1 ∨ es.length=2) :
    multiplicity t (vs.flatMap aug) = 2*sumList (leaf t) vs + sumList (line t) vs ∧
    multiplicity t (vs.flatMap aug) = sumList (multiplicity t) vs + sumList (leaf t) vs + sumList (third t) vs := by
  induction vs with
  | nil => simp [multiplicity,sumList]
  | cons es rest ih =>
    have h := ih (fun e he => shape e (List.mem_cons_of_mem _ he))
    have limited := shape es (by simp)
    have localEq : multiplicity t (aug es) = 2*leaf t es + line t es ∧
        multiplicity t (aug es) = multiplicity t es + leaf t es + third t es := by
      rcases es with _ | ⟨a, _|⟨b, _|⟨c,s⟩⟩⟩
      · simp at limited
      · simp [multiplicity,aug,leaf,line,third,sumList]; omega
      · simp [multiplicity,aug,leaf,line,third,sumList]; omega
      · simp at limited
    have app (x y : List F) : multiplicity t (x++y)=multiplicity t x + multiplicity t y := by
      simp [multiplicity,sumList_append]
    simp only [List.flatMap_cons,app,sumList_cons]
    omega

private theorem mapSum {α β : Type} (xs : List α) (g : α → β) (weight : β → Nat) :
    sumList weight (xs.map g) = sumList (fun x => weight (g x)) xs := by
  induction xs <;> simp [sumList, *]

private theorem labelCount (t : F) (es : List Label) :
    multiplicity t (es.map Prod.fst) = (es.filter (fun x => x.1==t)).length := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    change b2n (e.1==t) + multiplicity t (rest.map Prod.fst) = _
    rw [ih,List.filter_cons]
    cases h : (e.1==t) <;> simp [h,b2n,Nat.add_comm]

/-- The inventory for each nonzero tag counts both projective line incidences and
actual product endpoints, with the same physical rows on both sides. -/
theorem physical [DecidableEq LinVec] (rs : List Row) (ks : List LinVec)
    (nd : ks.Nodup) (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (vs : List (List F)) (graph : vs=ks.map (fun x => (ends rs x).map Prod.fst))
    (shape : ∀ es∈vs, es.length=1 ∨ es.length=2)
    (spectrum : ∀ f, occupancy vs f = floor1738 f) (t : F) (nz : 0<t.val) :
    2*sumList (leaf t) vs + sumList (line t) vs = target t ∧
    2*(rs.filter (fun r => r.tag==t)).length + sumList (leaf t) vs + sumList (third t) vs = target t := by
  have inventory := identified vs shape spectrum t nz
  have both := places t vs shape
  have physicalEnds : sumList (multiplicity t) vs = 2*(rs.filter (fun r => r.tag==t)).length := by
    rw [graph,mapSum]
    simp only [labelCount]
    exact double_count rs ks nd cover (fun x => x.1==t)
  omega

/-- An independent two-tag star contributes once for each of the three points on its line. -/
theorem line_membership : ∀ a b t : F, a≠0 → b≠0 → a≠b →
    line t [a,b] = b2n ((a==t) || (b==t) || (xorTag a b==t)) := by
  set_option maxRecDepth 16000 in decide +kernel

def singletonHits (test : Label → Bool) (es : List Label) :=
  if es.length = 1 then (es.filter test).length else 0

def pairHits (test : Label → Bool) (es : List Label) :=
  if es.length = 2 then (es.filter test).length else 0

private theorem splitHits (test : Label → Bool) (vs : List (List Label))
    (shape : ∀ es∈vs, es.length=1 ∨ es.length=2) :
    sumList (fun es => (es.filter test).length) vs =
      sumList (singletonHits test) vs + sumList (pairHits test) vs := by
  induction vs with
  | nil => rfl
  | cons es vs ih =>
    have h := ih (fun e he => shape e (List.mem_cons_of_mem _ he))
    rcases shape es (by simp) with one|two
    · simp [sumList_cons,singletonHits,pairHits,one] at h ⊢; omega
    · simp [sumList_cons,singletonHits,pairHits,two] at h ⊢; omega

/-- The stub equation holds for every label predicate on the same physical rows.
Singleton predicates recover the edge-count equation for each inverse label. -/
theorem stub_balance [DecidableEq LinVec] (rs : List Row) (ks : List LinVec)
    (nd : ks.Nodup) (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (vs : List (List Label)) (graph : vs=ks.map (ends rs))
    (shape : ∀ es∈vs, es.length=1 ∨ es.length=2) (test : Label → Bool) :
    sumList (singletonHits test) vs + sumList (pairHits test) vs =
      2*(rs.filter (fun r => test (label r))).length := by
  rw [←splitHits test vs shape,graph,mapSum]
  exact double_count rs ks nd cover test

#print axioms line_membership
#print axioms stub_balance
#print axioms physical
end Matmul4x4.Proofs.PhysicalPointLines

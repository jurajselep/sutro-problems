import Matmul4x4.Proofs.FourMaskPage00
import Matmul4x4.Proofs.FourMaskPage01
import Matmul4x4.Proofs.FourMaskPage02
import Matmul4x4.Proofs.FourMaskPage03
import Matmul4x4.Proofs.FourMaskPage04
import Matmul4x4.Proofs.FourMaskPage05
import Matmul4x4.Proofs.FourMaskPage06
import Matmul4x4.Proofs.FourMaskPage07
import Matmul4x4.Proofs.FourMaskPage08
import Matmul4x4.Proofs.FourMaskPage09
import Matmul4x4.Proofs.FourMaskPage10
import Matmul4x4.Proofs.FourMaskPage11
import Matmul4x4.Proofs.FourMaskPage12
import Matmul4x4.Proofs.FourMaskPage13
import Matmul4x4.Proofs.FourMaskPage14
import Matmul4x4.Proofs.FourMaskPage15
import Matmul4x4.Proofs.FourMaskPage16
import Matmul4x4.Proofs.FourMaskPage17
import Matmul4x4.Proofs.FourMaskPage18
import Matmul4x4.Proofs.FourMaskPage19
import Matmul4x4.Proofs.FourMaskPage20
import Matmul4x4.Proofs.FourMaskPage21
namespace Matmul4x4.Proofs.FourMaskData
open FourMaskSound FourMaskCheck
def fallback : Cert := ⟨30,8,[],[]⟩
theorem fallback_ok : check fallback=true := by decide +kernel
def get (a : Array Cert) (n : Nat) : Cert := a[n]?.getD fallback
theorem get_ok (a : Array Cert) (all : a.toList.all check=true) (n : Nat) : check (get a n)=true := by
  unfold get
  cases h : a[n]? with
  | none => exact fallback_ok
  | some c =>
    apply List.all_eq_true.mp all c
    exact Array.mem_def.mp (Array.mem_of_getElem? h)
def choose (n : Nat) : Cert := match n/64 with
  | 0 => get page0 (n%64)
  | 1 => get page1 (n%64)
  | 2 => get page2 (n%64)
  | 3 => get page3 (n%64)
  | 4 => get page4 (n%64)
  | 5 => get page5 (n%64)
  | 6 => get page6 (n%64)
  | 7 => get page7 (n%64)
  | 8 => get page8 (n%64)
  | 9 => get page9 (n%64)
  | 10 => get page10 (n%64)
  | 11 => get page11 (n%64)
  | 12 => get page12 (n%64)
  | 13 => get page13 (n%64)
  | 14 => get page14 (n%64)
  | 15 => get page15 (n%64)
  | 16 => get page16 (n%64)
  | 17 => get page17 (n%64)
  | 18 => get page18 (n%64)
  | 19 => get page19 (n%64)
  | 20 => get page20 (n%64)
  | 21 => get page21 (n%64)
  | _ => fallback
theorem choose_ok (n : Nat) : check (choose n)=true := by
  unfold choose
  split
  · exact get_ok _ ok0 _
  · exact get_ok _ ok1 _
  · exact get_ok _ ok2 _
  · exact get_ok _ ok3 _
  · exact get_ok _ ok4 _
  · exact get_ok _ ok5 _
  · exact get_ok _ ok6 _
  · exact get_ok _ ok7 _
  · exact get_ok _ ok8 _
  · exact get_ok _ ok9 _
  · exact get_ok _ ok10 _
  · exact get_ok _ ok11 _
  · exact get_ok _ ok12 _
  · exact get_ok _ ok13 _
  · exact get_ok _ ok14 _
  · exact get_ok _ ok15 _
  · exact get_ok _ ok16 _
  · exact get_ok _ ok17 _
  · exact get_ok _ ok18 _
  · exact get_ok _ ok19 _
  · exact get_ok _ ok20 _
  · exact get_ok _ ok21 _
  · exact fallback_ok
def coeff (x : F) (k : Nat) : Nat := (#[
#[1,0,0,0,0],
#[1,0,0,0,0],
#[1,1,0,0,0],
#[1,2,1,0,0],
#[1,3,3,1,0],
#[1,4,6,4,1],
#[1,5,10,10,5],
#[1,6,15,20,15],
#[1,7,21,35,35],
#[1,8,28,56,70],
#[1,9,36,84,126],
#[1,10,45,120,210],
#[1,11,55,165,330],
#[1,12,66,220,495],
#[1,13,78,286,715],
#[1,14,91,364,1001]] : Array (Array Nat))[x.val]?.getD #[] |>.getD k 0
def rankPart (x y z w : F) := coeff x (1+(decide (y<x)).toNat+(decide (z<x)).toNat+(decide (w<x)).toNat)
def atFour (i j k l : F) := choose (rankPart i j k l+rankPart j i k l+rankPart k i j l+rankPart l i j k)
def key (i j k l : F) := 2^i.val ||| 2^j.val ||| 2^k.val ||| 2^l.val
end Matmul4x4.Proofs.FourMaskData

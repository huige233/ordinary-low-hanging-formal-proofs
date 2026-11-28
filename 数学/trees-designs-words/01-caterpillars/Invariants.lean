import Convolution

open scoped BigOperators Polynomial
open Finset Polynomial

namespace FourSpine

def total (l : Spine) : ℚ := (l.1 : ℚ) + l.2.1 + l.2.2.1 + l.2.2.2
def ends (l : Spine) : ℚ := (l.1 : ℚ) + l.2.2.2
def imbalance (l : Spine) : ℚ := (l.1 : ℚ) + l.2.2.1 - l.2.1 - l.2.2.2
def splitEnds (l : Spine) : ℚ := (l.1 : ℚ) - l.2.2.2

def base8 (n h v : ℚ) : ℚ := v - 8*h + n^2 + 18*n + 32

def base9 (n h v : ℚ) : ℚ := 3*v*n-6*v+24*h^2-48*h*n+72*h+n^3+42*n^2+224*n+144

def base10 (n h v : ℚ) : ℚ := v^2+6*v*n^2-12*v*n+92*v-64*h^3+192*h^2*n-240*h^2-
  192*h*n^2+384*h*n-32*h+n^4+92*n^3+764*n^2+1744*n+384

def base11 (n h v : ℚ) : ℚ := 5*v^2*n-40*v^2+480*v*h+10*v*n^3+1140*v*n-2240*v+
  160*h^4-640*h^3*n+2000*h^3+960*h^2*n^2-2880*h^2*n-1600*h^2-640*h*n^3+
  1440*h*n^2+320*h*n+5440*h+n^5+200*n^4+1980*n^3+10720*n^2+9344*n

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

macro "expand_jet" : tactic => `(tactic|
  (rw [sum_words]
   simp only [words,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
   simp only [termJet,weight,Nat.reduceAdd,Nat.reduceLeDiff,Nat.reduceSub,if_true,if_false]
   simp only [conv0,conv1,conv2,conv3,conv4,conv5,jet,zero_mul,mul_zero,one_mul,mul_one,
     zero_add,add_zero,total,ends,imbalance,splitEnds,base8,base9,base10,base11]
   ring))

theorem coefficient7 {l : Spine} {b : ℕ} (h : thick b l) (hb : 4 ≤ b) :
    (ordinary l).coeff 7 = total l + 6 := by
  rw [coeff_sum h hb (by omega) (by decide)]
  expand_jet

theorem coefficient8 {l : Spine} {b : ℕ} (h : thick b l) (hb : 5 ≤ b) :
    4*(ordinary l).coeff 8 = base8 (total l) (ends l) (imbalance l ^ 2) := by
  rw [coeff_sum h (by omega) (by omega) (by decide)]
  expand_jet

theorem coefficient9 {l : Spine} {b : ℕ} (h : thick b l) (hb : 6 ≤ b) :
    24*(ordinary l).coeff 9 = base9 (total l) (ends l) (imbalance l ^ 2) := by
  rw [coeff_sum h (by omega) (by omega) (by decide)]
  expand_jet

theorem coefficient10 {l : Spine} {b : ℕ} (h : thick b l) (hb : 7 ≤ b) :
    192*(ordinary l).coeff 10 = base10 (total l) (ends l) (imbalance l ^ 2) +
      144*(splitEnds l)^2 - 192*imbalance l*splitEnds l := by
  rw [coeff_sum h (by omega) (by omega) (by decide)]
  expand_jet

theorem coefficient11 {l : Spine} {b : ℕ} (h : thick b l) (hb : 8 ≤ b) :
    1920*(ordinary l).coeff 11 = base11 (total l) (ends l) (imbalance l ^ 2) +
      (240*ends l+960*total l+1440)*(splitEnds l)^2 -
      (960*ends l+960*total l+1920)*imbalance l*splitEnds l := by
  rw [coeff_sum h (by omega) (by omega) (by decide)]
  expand_jet

end FourSpine

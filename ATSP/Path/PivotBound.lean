/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.EndpointSaving
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An exact two-case certificate using three supporting planes -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

/-- Several bounds on the same minimizing vertices suffice. All
coefficients are rational. Each invocation of linarith constructs and
checks the separating linear combination in Lean. -/
structure Vertex (p : Point) (X Y δ ξ : ℚ) : Prop where
  rows : p.Rows ξ
  i : X + p.after 0.22 + 0.36*δ ≤ h + K*p.a
  j : X + p.after 0.33 + 0.305*δ - 0.00095 ≤ h + K*p.a
  o : p.before 0.2 + Y + 0.36*δ ≤ h + K*p.b
  t : p.before 0.5 + Y + 0.22*δ ≤ h + K*p.b

structure Minimum (x y u v : Point) (δ ξ : ℚ) : Prop where
  zero : 0 ≤ ξ
  F : 0 ≤ x.F
  other : 0 ≤ u.F
  sum : Planes x y δ (h - ξ)
  left : Vertex x (u.before 0.2) (v.after 0.22) δ ξ
  right : Vertex y (u.before 0.2) (v.after 0.22) δ ξ
  start : Vertex u (u.before 0.2) (v.after 0.22) δ ξ
  stop : Vertex v (u.before 0.2) (v.after 0.22) δ ξ

namespace Vertex
variable {p : Point} {X Y δ ξ : ℚ} (w : Vertex p X Y δ ξ)
include w

theorem a : p.test 0.2 0.2 ξ :=
  w.rows.1 _ _ (by norm_num [Active,coef,inc,K,B]) (by norm_num)

theorem b : p.flip.test 0.05 0.3 ξ :=
  w.rows.2 _ _ (by norm_num [Active,coef,inc,K,B]) (by norm_num)

theorem c : p.test 0.1 0.3 ξ :=
  w.rows.1 _ _ (by norm_num [Active,coef,inc,K,B]) (by norm_num)

theorem d : p.test (-0.1) 0.2 ξ :=
  w.rows.1 _ _ (by norm_num [Active,coef,inc,K,B]) (by norm_num)

theorem e : p.flip.test (-0.2) 0.3 ξ :=
  w.rows.2 _ _ (by norm_num [Active,coef,inc,K,B]) (by norm_num)

end Vertex

variable {x y u v p q : Point} {δ ξ D₁ D₂ : ℚ}

set_option maxHeartbeats 1500000 in
theorem large (w : Minimum x y u v η ξ) : False := by
  obtain ⟨hn,hf,hj,hp,l,r,s,t⟩ := w
  have hh := hp.small
  have a := l.c
  have b := r.b
  have c := s.c
  have d := t.b
  obtain ⟨_,_,lj,lo,_⟩ := l
  obtain ⟨_,ri,rj,_,rt⟩ := r
  obtain ⟨_,_,sj,so,_⟩ := s
  obtain ⟨_,ti,tj,_,tt⟩ := t
  norm_num [Point.test,Point.flip,Point.before,Point.after,coef,inc,K,B,h,η] at a b c d lj lo ri rj rt sj so ti tj tt hh
  linarith only [a,b,c,d,lj,lo,ri,rj,rt,sj,so,ti,tj,tt,hh,hn,hf,hj]

set_option maxHeartbeats 2500000 in
theorem small (w : Minimum x y u v δ ξ)
    (hu : Vertex p (u.before 0.2) (v.after 0.22) δ ξ)
    (ht : Vertex q (u.before 0.2) (v.after 0.22) δ ξ)
    (eq : δ = D₁ + D₂)
    (fwd : p.before 0.5 + q.after 0.22 + 0.22*δ ≤ h + K*D₁)
    (bwd : q.a + p.b + rate/2*(q.F+p.J+D₂+(q.a+p.b)/2) ≤ h + K*D₂) : False := by
  obtain ⟨hn,hf,hj,hp,l,r,s,t⟩ := w
  obtain ⟨hh,hg,_⟩ := hp
  have a := l.a
  have b := r.b
  have c := s.a
  have d := t.b
  have e := hu.d
  have f := hu.e
  have g := ht.c
  have j := ht.a
  obtain ⟨_,_,lj,lo,_⟩ := l
  obtain ⟨_,ri,_,_,rt⟩ := r
  obtain ⟨_,_,sj,so,_⟩ := s
  obtain ⟨_,ti,tj,_,tt⟩ := t
  obtain ⟨_,_,uj,_,ut⟩ := hu
  obtain ⟨_,_,qj,qo,_⟩ := ht
  norm_num [Point.test,Point.flip,Point.before,Point.after,coef,inc,K,B,h,rate] at a b c d e f g j lj lo ri rt sj so ti tj tt uj ut qj qo hh hg fwd bwd
  linarith only [a,b,c,d,e,f,g,j,lj,lo,ri,rt,sj,so,ti,tj,tt,uj,ut,qj,qo,hh,hg,
    fwd,bwd,eq,hn,hf,hj]

end ATSP.Path.Short

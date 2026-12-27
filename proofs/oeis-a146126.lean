import OMAStatements.S_oeis_a146126
open OMA.S_oeis_a146126
open Bool renaming false_eq_true->aI,noConfusion->bC,and_eq_true->cq,or_eq_true->d7,not_true->d8,eq_false_iff->dh,not_false->di,or_eq_false_iff->fV,not_eq_true'->gy,and_eq_false_iff->gW,and_self->iY,and_false->ji,eq_iff_iff->k2,false_and->kC,true_eq_false->lN,and_true->ng,or_true->wu,or_false->wv,or_self->wR,false->W,true->V
open Classical renaming choose->fD,choose_spec->gx
open Equiv renaming ofBijective->wf
open False renaming elim->ez
open Fin renaming ext->M,val->aP,rev->cQ,sum_univ_eq_sum_range->gw,val_one->il,val_mk->ip,val_zero->iQ,rev_rev->iS,sum_univ_two->kt,val_castSucc->ky,val_two->nh,sum_univ_three->nr,eta->q6,val_rev->q8,mk_lt_mk->qc,sum_univ_five->qf,sum_univ_add->wd,forall_fin_two->ww,zero_ne_one->wx,castSucc_mk->wy,one_eq_zero_iff->wz,mk_le_mk->wB
open Finset renaming sum_congr->ao,mem_univ->aU,univ->aW,sum_eq_zero->aX,range->be,mem_filter->cD,mem_range->d6,sum_comm->dY,subset_univ->ex,sum_bij->fC,sum_range_succ->fS,mem_singleton->gq,single_le_sum->gu,range_orderEmbOfFin->gA,mem_insert->gR,sum_subset->gT,mul_sum->gU,sum_le_sum_of_subset->ij,sum_range_add->im,sum_add_distrib->iP,orderEmbOfFin_mem->jm,sum_pair->jS,sum_le_sum->jU,image->jZ,sum_eq_single->kz,mem_image->kB,card_insert_of_notMem->lR,sum_eq_zero_iff->nb,sum_image->nj,sum_const->pP,sum_biUnion->pY,sum_insert->pZ,card_filter->q3,sum_le_univ_sum_of_nonneg->q9,sum_const_zero->qa,sum_filter->we,filter_subset->wj,mem_product->wk,mem_biUnion->wl,induction_on->wm,mem_insert_self->wn,mem_insert_of_mem->wo,sum_singleton->wq,sum_mul->wA,card_eq_zero->wF,notMem_empty->wG,card_image_of_injective->wI,sum_coe_sort->wU
open Fintype renaming card->bV,sum_prod_type->ew,card_congr->ey,sum_equiv->gr,card_sigma->gv,card_eq_zero_iff->jT,ofEquiv->jW,sum_bool->nf,card_eq_one_iff->pS,card_prod->q5
open Function renaming comp_apply->iX,Injective->kx
open List renaming getD_eq_getElem?_getD->aD,getElem?_eq_getElem->bb,range->bu,replicate->bw,length_cons->bx,getElem_mem->bK,map_cons->cb,ofFn->cl,getElem_cons_succ->cp,length_map->cs,mem_cons_of_mem->cx,mem_cons_self->cy,length_replicate->cz,getElem_cons_zero->cI,getD_cons_succ->cS,length_ofFn->ds,length_append->dt,getElem_map->du,sum_cons->dx,mem_range->dy,getD_cons_zero->dz,mem_map->dH,flatMap_cons->dM,map_nil->dN,mem_flatMap->dZ,cons_append->ei,ext_getElem->ej,append_assoc->eA,mem_cons->eL,getElem_ofFn->eM,zip_cons_cons->fi,getElem_range->fj,singleton_append->fQ,eq_nil_of_length_eq_zero->fU,mem_filterMap->fW,nodup_flatMap->gz,take_length->gB,count_cons_of_ne->gS,append_nil->gV,map_map->gX,nil_append->iq,sum_append->ir,foldl_cons->it,count_cons_self->iT,replicate_succ->iU,replicate_one->iV,mem_toFinset->jj,getElem?_eq_none->jl,count_reverse->jn,map_append->jX,all_eq_true->k3,sum_nil->ku,sum_ofFn->kv,getElem?_append_right->kA,map_congr_left->kD,length_nil->lI,not_mem_nil->lJ,mem_ofFn->lK,sum_toFinset->lP,getElem?_append_left->lS,mem_singleton->lT,sum_singleton->lV,take_append_drop->lX,getElem?_map->lY,count_nil->mZ,mem_append->n8,mem_iff_getElem->n9,ofFn_getElem->nc,drop_drop->ni,range_succ->nk,foldl_append->nl,reverse_cons->nm,count_cons->nn,take_add_one->no,range_succ_eq_map->nq,filterMap_cons_some->nt,getElem_reverse->nu,flatMap_congr->nv,isEmpty_iff->nx,filter_map->pN,map->pO,getElem_append_left->pW,getElem_append_right->pX,getElem?_ofFn->qg,replicate_add->qi,mem_reverse->qj,flatMap_append->qk,getElem?_replicate->ql,take_succ_cons->qm,range_one->qo,length->qp,range'->qr,filterMap_cons_none->qt,reverse_reverse->qu,flatMap_nil->qw,count_le_length->wg,length_eq_zero_iff->wh,getElem?_cons_zero->wC,length_pos_of_ne_nil->wE,map_ofFn->wH,any_cons->wJ,nodup_singleton->wK,nodup_nil->wM,reverse_append->wN,take_zero->wO,replicate_zero->wS,range'_succ->wV,length_range'->wW,length_reverse->wX,filter_cons->x4,any_eq_false->x5
open Nat renaming zero_le->cw,choose->cC,add_sub_cancel->dL,succ_ne_zero->e5,sub_self->fh,zero_add->fE,sub_zero->iW,add_zero->jk,reduceEqDiff->kw,cast_sub->lL,reduceSub->lQ,lt_irrefl->lU,add_comm->n5,choose_succ_succ->pQ,choose_zero_right->pU,lt_succ_self->q7,le_of_lt->qb,reduceAdd->qd,reduceLT->qe,succ_mul->qh,add_assoc->qn,cast_add->qv,add_eq_zero_iff->wi,cast_mul->wp,choose_eq_zero_of_lt->wD,add_sub_cancel_left->wP,succ_sub_succ_eq_sub->wQ,cast_ofNat->x7
open OfNat renaming one_ne_ofNat->q4,zero_ne_ofNat->wt
open Option renaming getD_some->bg,map->fX,map_some->iu,getD_none->jY,ite_none_right_eq_some->lO,map_none->lW,toList_some->np,none->G,some->H
open Or renaming inl->ai,inr->ak
open Polynomial renaming C->bD,X->cm,natDegree_add_le->gC,natDegree_mul_le->io,eval_mul->lM,eval_X->n6,eval_C->n7,eval_add->nw,eval_sub->pV,natDegree_sub_le->wY,natDegree_C->wZ
open PowerSeries renaming C->iZ,coeff->ny,mk->x6
open Prod renaming ext->bP,fst->ik,snd->jV
open Set renaming range->e0
open Subtype renaming ext->b9,val->qq
open _root_ renaming reduceIte->ag,congrArg->al,reduceDIte->aE,if_neg->aJ,if_pos->aN,add_zero->aY,beq_iff_eq->bW,true_and->bZ,le_rfl->c8,decide_eq_true_eq->cd,congrArg₂->cJ,decide_eq_false_iff_not->d9,decide_eq_true_iff->dj,dif_pos->dO,mul_zero->e6,one_mul->e7,zero_mul->eB,zero_add->eN,beq_self_eq_true->eO,dif_neg->fY,false_and->j0,max_le->jo,congrFun->k4,and_false->kE,not_exists->kF,decide_eq_false->kG,decide_eq_true->kH,mul_add->kI,not_or->lZ,and_true->nz,mul_comm->nA,beq_eq_false_iff_ne->nB,ite_self->nC,false_or->nD,and_assoc->nE,beq_false_of_ne->qx,of_decide_eq_true->x8,of_decide_eq_false->x9,bne_self_eq_false->xa,Bool->U,Nat->Z,Fin->K,List->J,Option->a9,Rat->aa,Polynomial->ab,Finset->ad,Fintype->ae
namespace P0
def Y (b:U):Z:=if b then 1 else 0
abbrev aZ:=K 2->K 2->U
end P0
namespace E0
open P0
set_option maxRecDepth 8000 in section
set_option maxHeartbeats 20000000 in section
structure O where
 f:Z
 g:Z
 m:Z
 p:Z
 t:Z
 z:Z
 h:Z
 j:Z
 q:Z
 u:Z
 b0:Z
 n:Z
 r:Z
 v:Z
 b1:Z
 s:Z
 w:Z
 b2:Z
 x:Z
 b3:Z
 b4:Z
def dk:O:=⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def eP :O:=⟨1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def O.add (a b:O):O:=⟨a.f+b.f,a.g+b.g,a.m+b.m,a.p+b.p,a.t+b.t,a.z+b.z,a.h+b.h,a.j+b.j,a.q+b.q,a.u+b.u,a.b0+b.b0,a.n+b.n,a.r+b.r,a.v+b.v,a.b1+b.b1,a.s+b.s,a.w+b.w,a.b2+b.b2,a.x+b.x,a.b3+b.b3,a.b4+b.b4⟩
def O.e (a:O):O:=⟨0,0,0,0,0,0,a.f,a.g,a.m,a.p,a.t,a.h,a.j,a.q,a.u,a.n,a.r,a.v,a.s,a.w,a.x⟩
def O.d (a:O):O:=⟨0,a.f,a.g,a.m,a.p,a.t,0,a.h,a.j,a.q,a.u,0,a.n,a.r,a.v,0,a.s,a.w,0,a.x,0⟩
def O.o (a:O):O:=⟨0,0,0,0,0,0,0,a.f,a.g,a.m,a.p,0,a.h,a.j,a.q,0,a.n,a.r,0,a.s,0⟩
def O.b (a:O):Z->Z->Z
 | 0,0=>a.f | 0,1=>a.g | 0,2=>a.m | 0,3=>a.p | 0,4=>a.t | 0,5=>a.z | 1,0=>a.h | 1,1=>a.j | 1,2=>a.q | 1,3=>a.u | 1,4=>a.b0 | 2,0=>a.n | 2,1=>a.r | 2,2=>a.v | 2,3=>a.b1 | 3,0=>a.s | 3,1=>a.w | 3,2=>a.b2 | 4,0=>a.x | 4,1=>a.b3 | 5,0=>a.b4 | _,_=>0
structure aq where
 b  :O
 f  :O
 d:O
 h:O
 i:O
 l:O
 e:O
 j:O
 k:O
 m:O
def eD:aq:=⟨dk,dk,dk,dk,dk,dk,dk,dk,dk,dk⟩
def aq.add (a b:aq):aq:=⟨a.b.add b.b,a.f.add b.f,a.d.add b.d,a.h.add b.h,a.i.add b.i,a.l.add b.l,a.e.add b.e,a.j.add b.j,a.k.add b.k,a.m.add b.m⟩
def aq.g (a:aq)(e b d c:U):O:=
 match e,b,d,c with
 | false,false,false,false=>a.b | true,true,false,false=>a.f | false,true,false,false=>a.d | false,true,false,true =>a.h | false,true,true,false=>a.i | false,true,true,true =>a.l | true,false,false,false=>a.e | true,false,false,true =>a.j | true,false,true,false=>a.k | true,false,true,true =>a.m | _,_,_,_    =>dk
def cX (r x a u q h:U):aq:=let t:=(!u)&&(!a||!r)&&(!h||!q);let s:=u&&(!a||r)&&(!h||q);let f:=u&&(!a||!r)&&(!h||q);let g:=(!u)&&(!a||r)&&(!h||!q);let z:=dk;let w:=if t then eP else z;let v:=if s then eP.o else z;let c:=r;let e:=(!x)&&(!q);let j:=if f&&!c&&!e then eP.d else z;let o:=if f&&!c&& e then eP.d else z;let l:=if f&& c&&!e then eP.d else z;let i:=if f&& c&& e then eP.d else z;let d:=!r;let b:=x&&q;let k:=if g&&!d&&!b then eP.e else z;let p:=if g&&!d&& b then eP.e else z;let m:=if g&& d&&!b then eP.e else z;let n:=if g&& d&& b then eP.e else z;⟨w,v,j,o,l,i,k,p,m,n⟩
def dK (v l:U)(a:aq):aq:=
 let z:=dk
 match v,l with
 | false,false=>let g:=a.b.add a.f |>.add a.d |>.add a.i |>.add a.e |>.add a.j;let f:=(a.b.add a.f |>.add a.d |>.add a.h |>.add a.e |>.add a.k).o;let e:=(a.d.add a.h |>.add a.i |>.add a.l).d;let h:=a.b.d;let b:=a.f.d;let j:=a.e.d;let c:=(a.f.add a.e |>.add a.j |>.add a.k |>.add a.m).e;let d:=(a.b.add a.d).e;⟨g,f,e,h,b,j,c,z,d,z⟩
 | true,false=>let g:=a.b.add a.f |>.add a.d |>.add a.i |>.add a.e |>.add a.j;let f:=(a.b.add a.f |>.add a.d |>.add a.h |>.add a.e |>.add a.k).o;let e:=(a.b.add a.d |>.add a.h |>.add a.i |>.add a.l).d;let b:=(a.f.add a.e).d;let c:=(a.e.add a.j |>.add a.k |>.add a.m).e;let i:=a.f.e;let d:=a.b.e;let k:=a.d.e;⟨g,f,e,z,b,z,c,i,d,k⟩
 | false,true=>let g:=a.b.add a.f |>.add a.d |>.add a.i |>.add a.e |>.add a.j;let c:=(a.f.add a.e |>.add a.j |>.add a.k |>.add a.m).e;let d:=(a.b.add a.d).e;⟨g,z,z,z,z,z,c,z,d,z⟩
 | true,true=>let f:=(a.b.add a.f |>.add a.d |>.add a.h |>.add a.e |>.add a.k).o;let e:=(a.b.add a.d |>.add a.h |>.add a.i |>.add a.l).d;let b:=(a.f.add a.e).d;⟨z,f,e,z,b,z,z,z,z,z⟩
def ch:Z->aq->aq
 | 0,a=>a | k+1,a=>ch k (dK W W a)
def c5 (g h e m:U)(f:aq):O:=
 let z:=dk
 if !m then
  let i:=if !e||!g then f.b else z
  let j:=
   if e&&!g then z
   else
    let a:=f.e;let b:=if !h then f.j else z;let c:=if g then f.k else z;let d:=if g&&!h then f.m else z;a.add b |>.add c |>.add d
  i.add j
 else
  let l:=if !e||g then f.f else z
  let k:=
   if e&&g then z
   else
    let a:=f.d;let b:=if h then f.h else z;let c:=if !g then f.i else z;let d:=if !g&&h then f.l else z;a.add b |>.add c |>.add d
  l.add k
structure B9 where
 h:O
 i:O
 g:O
 k:O
 l:O
 j:O
 e:O
 f:O
 d:O
def gN (a c e d:O):B9:=let g:=a.add c;let f:=e.add d;let h:=a.add e;let b:=c.add d;⟨a,c,g,e,d,f,h,b,g.add f⟩
def B9.b (b:B9)(c a:a9 U):O:=
 match c,a with
 | some false,some false=>b.h | some false,some true =>b.i | some false,none      =>b.g | some true,some false=>b.k | some true,some true =>b.l | some true,none      =>b.j | none,some false=>b.e | none,some true =>b.f | none,none      =>b.d
structure B2 (α:Type)where
 f:α
 t:α
def B2.b {a:Type}(x:B2 a)(b:U):a:=if b then x.t else x.f
abbrev b7:=B2 (B2 (B2 (B2 (B2 (B2 B9)))))
def b7.c (s:b7)(f c d b a e:U):B9:=B2.b (B2.b (B2.b (B2.b (B2.b (B2.b s f) c) d) b) a) e
def jP (b a:U)(k:a9 U->a9 U->Z):Z:=if b then k (H a) G+k (H (!a)) (H a)else k G G
def az (c a d b:U)(k:a9 U->a9 U->Z):Z:=
 match c,d with
 | false,false=>k G G | true,false=>k (H a) G+k (H (!a)) (H a) | false,true =>k (H b) G+k (H (!b)) (H b)
 | true,true =>
  if a==b then k (H a) G+k (H (!a)) (H a)
  else k (H a) (H b)+k (H b) (H a)
structure C4 where
 n:U
 d:U
 e:U
 b:U
 deriving DecidableEq
def C4.c (c:C4):aZ:=fun r k=>
 match r.1,k.1 with
 | 0,0=>c.n | 0,_=>c.d | _,0=>c.e | _,_=>c.b
def C4.m (c:C4):U:=(c.n==c.d)||(c.n==c.e)
def C4.k (c:C4):U:=!((c.e==c.n)||(c.e==c.b))
def C4.j (c:C4):U:=!((c.d==c.n)||(c.d==c.b))
def C4.l (c:C4):U:=!((c.b==c.d)||(c.b==c.e))
def C4.sum (c:C4):Z:=Y c.n+Y c.d+Y c.e+Y c.b
def C4.f (c:C4):Z:=Y c.n+Y c.e
def C4.g (c:C4):Z:=Y c.d+Y c.b
def C4.h (c:C4):Z:=Y c.n+Y c.d
def C4.i (c:C4):Z:=Y c.e+Y c.b
def C4.t (c:C4):C4:=⟨c.n,c.e,c.d,c.b⟩
def C4.r (c:C4):Z:=Y c.n+2*Y c.d+4*Y c.e+8*Y c.b
def Q {a:Type}(l:J a)(f:a->Z):Z:=
 match l with
 | []=>0 | x::b=>f x+Q b f
abbrev b6:=C4×C4×C4×C4
def jw:J (U×U×U×U):=[(W,W,W,W),(W,W,V,V),(W,V,W,V),(V,W,V,W),(V,V,W,W),(V,V,V,V)]
def dl:J b6:=
 jw.flatMap fun(o,e,n,j)=>
  jw.flatMap fun(l,f,t,k)=>
   jw.flatMap fun(i,m,p,q)=>
    jw.filterMap fun(r,s,h,g)=>
     let b:C4:=⟨o,l,i,r⟩;let d:C4:=⟨f,e,s,m⟩;let a:C4:=⟨p,h,n,t⟩;let c:C4:=⟨g,q,k,j⟩;if b.m&&d.m&&a.m&&c.m then H (b,d,a,c)else G
def bd (h i:O)(c e b d g:Z):Z:=
 let a (lc0:Z):Z:=
  let f:=g-lc0
  if d<=lc0+c&&b<=f+e then
   h.b lc0 f*i.b (f+e-b) (lc0+c-d)
  else 0
 match g with
 | 0=>a 0 | 1=>a 0+a 1 | 2=>a 0+a 1+a 2 | 3=>a 0+a 1+a 2+a 3 | 4=>a 0+a 1+a 2+a 3+a 4 | 5=>a 0+a 1+a 2+a 3+a 4+a 5 | _=>0
def ja (m n l o:O)(h i b j e f k c g:Z):Z:=
 let a (sL:Z):Z:=
  let d:=bd m n h i b j sL;if d==0 then 0 else d*bd l o e f k c (g-sL)
 match g with
 | 0=>a 0
 | 1=>a 0+a 1
 | 2=>a 0+a 1+a 2
 | 3=>a 0+a 1+a 2+a 3
 | 4=>a 0+a 1+a 2+a 3+a 4
 | 5=>a 0+a 1+a 2+a 3+a 4+a 5
 | _=>0
structure R5 where
 f:U
 d:U
 e:U
 g:U
 h:U
 deriving DecidableEq
def R5.b (r:R5):Z->U
 | 0=>r.f | 1=>r.d | 2=>r.e | 3=>r.g | 4=>r.h | _=>W
def R5.c (r:R5):Z:=Y r.f+Y r.d+Y r.e+Y r.g+Y r.h
def R5.j (a b:R5):R5:=⟨a.f||b.f,a.d||b.d,a.e||b.e,a.g||b.g,a.h||b.h⟩
def R5.eq (a b:R5):U:=a.f==b.f&&a.d==b.d&&a.e==b.e&&a.g==b.g&&a.h==b.h
def aO:R5:=⟨W,W,W,W,W⟩
def R5.i:Z->R5
 | 1=>⟨V,W,W,W,W⟩ | 2=>⟨V,V,W,W,W⟩ | 3=>⟨V,V,V,W,W⟩ | 4=>⟨V,V,V,V,W⟩ | _=>⟨V,V,V,V,V⟩
def j7 (c a:Z):J R5:=
 let b:=[W,V];let g:=b;let f:=if 1 < c then b else[W];let e:=if 2 < c then b else[W];let h:=if 3 < c then b else[W];let d:=if 4 < c then b else[W]
 g.flatMap fun j=>f.flatMap fun i=>e.flatMap fun l=>
 h.flatMap fun k=>d.filterMap fun m=>
  let r:R5:=⟨j,i,l,k,m⟩;let w:=r.c;if 0 < w&&w<=a then H r else G
def gF (n:Z):J (U×U×U×U×Z):=
 let a:=[W,V];let e:=if 0 < n then a else[W];let d:=if 1 < n then a else[W];let b:=if 2 < n then a else[W];let c:=if 3 < n then a else[W]
 e.flatMap fun h=>d.flatMap fun g=>b.flatMap fun f=>c.map fun i=>
  (h,g,f,i,Y h+Y g+Y f+Y i)
def fK (b:J R5)(e d f h g j i c:U):U:=
 let t:=b.getD 0 aO;let p:=b.getD 1 aO;let o:=b.getD 2 aO;let m:=b.getD 3 aO;let s:=b.getD 4 aO
 let a (rm prev next:R5) (gUp gDn:U):U:=
  let r:=!rm.f||(!g&&rm.d)||(!gUp&&prev.f)||(!gDn&&next.f);let n:=!rm.d||(!g&&rm.f)||(!j&&rm.e)||(!gUp&&prev.d)||(!gDn&&next.d);let k:=!rm.e||(!j&&rm.d)||(!i&&rm.g)||(!gUp&&prev.e)||(!gDn&&next.e);let l:=!rm.g||(!i&&rm.e)||(!c&&rm.h)||(!gUp&&prev.g)||(!gDn&&next.g);let q:=!rm.h||(!c&&rm.g)||(!gUp&&prev.h)||(!gDn&&next.h);r&&n&&k&&l&&q
 a t aO p V e&&a p t o e d&&a o p m d f&&a m o s f h&&a s m aO h V
structure bS where
 d:Z
 e:Z
 f:Z
 g:Z
 h:Z
 i:Z
 j:Z
 k:Z
 c:Z
 deriving DecidableEq
def g4:bS:=⟨0,0,0,0,0,0,0,0,0⟩
def bS.add (a b:bS):bS:=⟨a.d+b.d,a.e+b.e,a.f+b.f,a.g+b.g,a.h+b.h,a.i+b.i,a.j+b.j,a.k+b.k,a.c+b.c⟩
def bS.mul (a b:bS):bS:=⟨a.d*b.d,a.e*b.e,a.f*b.f,a.g*b.g,a.h*b.h,a.i*b.i,a.j*b.j,a.k*b.k,a.c*b.c⟩
def bS.b (a:bS):Z->Z
 | 2=>a.d | 3=>a.e | 4=>a.f | 5=>a.g | 6=>a.h | 7=>a.i | 8=>a.j | 9=>a.k | 10=>a.c | _=>0
def mW (a z:Z):bS:=
 match a,z with
 | 1,0=>⟨2,3,4,5,6,7,8,9,10⟩ | 2,0=>⟨1,2,3,4,5,6,7,8,9⟩ | 2,1=>⟨0,1,3,6,10,15,21,28,36⟩ | 3,0=>⟨0,1,2,3,4,5,6,7,8⟩ | 3,1=>⟨0,0,1,3,6,10,15,21,28⟩ | 3,2=>⟨0,0,0,1,4,10,20,35,56⟩ | 4,0=>⟨0,0,1,2,3,4,5,6,7⟩ | 4,1=>⟨0,0,0,1,3,6,10,15,21⟩ | 4,2=>⟨0,0,0,0,1,4,10,20,35⟩ | 4,3=>⟨0,0,0,0,0,1,5,15,35⟩ | 5,0=>⟨0,0,0,1,2,3,4,5,6⟩ | 5,1=>⟨0,0,0,0,1,3,6,10,15⟩ | 5,2=>⟨0,0,0,0,0,1,4,10,20⟩ | 5,3=>⟨0,0,0,0,0,0,1,5,15⟩ | 5,4=>⟨0,0,0,0,0,0,0,1,6⟩ | _,_=>g4
def ee {a:Type}(l:J a)(f:a->bS):bS:=
 match l with
 | []=>g4 | x::b=>(f x).add (ee b f)
def oB (k j:Z)(a:J R5):bS:=
 if !fK a W W W W W W W W then g4 else
 ee (gF (k-1)) fun(i,f,g,e,o)=>
  let l:=mW k o
  let n:=ee (gF (j-1)) fun(d,h,b,c,m)=>
   if fK a i f g e d h b c then mW j m else g4
  l.mul n
def f9 (e d:Z):J (J R5):=
 let c:=R5.i d;let b:=j7 d (6-e)
 let rec go (rem s:Z) (cu:R5) (cur:J R5):J (J R5):=
  match rem with
  | 0=>if cu.eq c&&s==5 then[cur]else[]
  | a+1=>
   b.flatMap fun r=>
    let w:=r.c;if s+w+a<=5 then go a (s+w) (cu.j r) (r::cur)else[]
 go e 0 aO []
def df (c:Z)(a:J Z):bS:=ee a fun b=>ee (f9 c b) (oB c b)
inductive bc where
 | gap (fx fl:Z)
 | act (vL rL vR rR:U)
 deriving DecidableEq
structure bm where
 k:J bc
 i:J bc
 f:U
 b:U
 g:U
 c:U
 h:U
 d:U
 j:U
 e:U
 deriving DecidableEq
inductive ce where
 | leaf:ce
 | node:bm->Z->Z->ce->ce->ce
def fH (s:bm)(k w:Z):ce->ce
 | ce.leaf=>ce.node s k w ce.leaf ce.leaf
 | ce.node s' k' w' l r=>
  if k < k' then ce.node s' k' w' (fH s k w l) r
  else if k' < k then ce.node s' k' w' l (fH s k w r)
  else if s==s' then ce.node s' k' (w'+w) l r
  else ce.node s' k' w' l (fH s k w r)
def ju:ce->J (bm×Z)->J (bm×Z)
 | ce.leaf,a=>a | ce.node s _ w l r,a=>ju l ((s,w)::ju r a)
def md (t:ce):J (bm×Z):=ju t []
def gI (l:J (bm×Z)):J (bm×Z):=md (l.foldl (fun t p=>fH p.1 p.2 1 t) ce.leaf)
def w0:bc->Z
 | bc.act a b c d=>Y a+2*Y b+4*Y c+8*Y d | bc.gap e f=>16+8*e+f
def mT:J bc->Z
 | []=>0 | t::a=>(1+w0 t+49*mT a)%67108864
def vw (s:bm):Z:=Y s.f+2*Y s.b+4*Y s.g+8*Y s.c+16*Y s.h+32*Y s.d+64*Y s.j+128*Y s.e
def vv (s:bm):Z:=vw s+256*(mT s.k+67108864*mT s.i)
def mU:bc->bc
 | bc.gap d f=>bc.gap d f | bc.act c e a b=>bc.act a b c e
def cG (s:bm):bm:=⟨s.k.map mU,s.i.reverse,s.g,s.c,s.f,s.b,s.j,s.e,s.h,s.d⟩
def d5 (s:bm):bm:=⟨s.i,s.k,s.f,s.b,s.h,s.d,s.g,s.c,s.j,s.e⟩
def fe (s:bm):bm:=d5 (cG (d5 s))
def gM (a b:bm×Z):bm×Z:=if a.2<=b.2 then a else b
def dQ (s:bm):bm×Z:=let a (x:bm):bm×Z:=(x,vv x);let h:=cG s;let c:=fe s;let f:=cG c;let b:=d5 s;let e:=cG b;let d:=fe b;let g:=cG d;gM (gM (gM (a s) (a h)) (gM (a c) (a f))) (gM (gM (a b) (a e)) (gM (a d) (a g)))
def gh (n:Z):bc:=
 if n<16 then bc.act (n%2==1) ((n/2)%2==1) ((n/4)%2==1) ((n/8)%2==1)
 else bc.gap ((n-16)/8) ((n-16)%8)
def oC (p:J Z×J Z×Z×Z):bm×Z:=let(cr,cc,fl,mult):=p;(⟨cr.map gh,cc.map gh,fl%2==1,(fl/2)%2==1,(fl/4)%2==1,(fl/8)%2==1,(fl/16)%2==1,(fl/32)%2==1,(fl/64)%2==1,(fl/128)%2==1⟩,mult)
def O.c (w:Z)(a:O):O:=⟨w*a.f,w*a.g,w*a.m,w*a.p,w*a.t,w*a.z,w*a.h,w*a.j,w*a.q,w*a.u,w*a.b0,w*a.n,w*a.r,w*a.v,w*a.b1,w*a.s,w*a.w,w*a.b2,w*a.x,w*a.b3,w*a.b4⟩
def aq.c (w:Z)(a:aq):aq:=⟨a.b.c w,a.f.c w,a.d.c w,a.h.c w,a.i.c w,a.l.c w,a.e.c w,a.j.c w,a.k.c w,a.m.c w⟩
def aC (p:J bc)(m:Z):J (J (U×U)×J (U×U)×Z):=
 let rec go:J bc->Z->J (J (U×U)×J (U×U)×Z)
  | [],0=>[([],[],1)]
  | [],_+1=>[]
  | bc.act o n k l::b,a=>
   if a==0 then[]
   else(go b (a-1)).map fun(f,h,w)=>((o,n)::f,(k,l)::h,w)
  | bc.gap i j::b,a=>
   if j==0 then
    if a < i then[]
    else
     let e:=bw i (W,W);(go b (a-i)).map fun(f,h,w)=>(e++f,e++h,w)
   else
    let c:=i+j;if a < c then[]
    else(bu (a-c+1)).flatMap fun d=>
      let L:=c+d;let g:=cC (L-i - 1) (j-1);let e:=bw L (W,W);(go b (a-L)).map fun(f,h,w)=>(e++f,e++h,g*w)
 go p m
def fw (g:J bc)(m:Z):Z:=
 let rec go:J bc->Z->Z
  | [],0=>1
  | [],_+1=>0
  | bc.act _ _ _ _::b,a=>if a==0 then 0 else go b (a-1)
  | bc.gap e f::b,a=>
   if f==0 then if a < e then 0 else go b (a-e)
   else
    let c:=e+f;if a < c then 0
    else Q (bu (a-c+1)) fun d=>
     let L:=c+d;cC (L-e - 1) (f-1)*go b (a-L)
 go g m
def fb (a:U)(f:J bc):U:=
 f.any fun t=>
  match t with
  | bc.gap _ _=>W | bc.act d e b c=>if !a then d||e else b||c
structure R3 where
 f:U
 d:U
 e:U
 deriving DecidableEq
def ap:R3:=⟨W,W,W⟩
def R3.b (r:R3):Z->U
 | 0=>r.f | 1=>r.d | 2=>r.e | _=>W
def R3.c (r:R3):Z:=Y r.f+Y r.d+Y r.e
def R3.j (a b:R3):R3:=⟨a.f||b.f,a.d||b.d,a.e||b.e⟩
def R3.i (a:Z):R3:=⟨0 < a,1 < a,2 < a⟩
def R3.rev (a:Z)(r:R3):R3:=
 match a with
 | 1=>⟨r.f,W,W⟩ | 2=>⟨r.d,r.f,W⟩ | _=>⟨r.e,r.d,r.f⟩
def iz (c a:Z):J R3:=
 [W,V].flatMap fun e=>
  [W,V].flatMap fun d=>
   [W,V].filterMap fun b=>
    let r:R3:=⟨e,d,b⟩;if(c<=1&&(d||b))||(c<=2&&b)then G
    else if 1<=r.c&&r.c<=a then H r else G
def fu (k g f:Z):J (J R3):=
 let b:=iz f (k-(g-1));let d:=R3.i f
 let rec go:Z->Z->R3->J R3->J (J R3)
  | 0,s,e,a=>if s==k&&e==d then[a]else[]
  | c+1,s,e,a=>
   b.flatMap fun r=>
    if s+r.c+c<=k then go c (s+r.c) (e.j r) (r::a)else[]
 go g 0 ap []
def fn:Z->J (J U)
 | 0=>[[]] | n+1=>let a:=fn n;a.map (W::·)++a.map (V::·)
def aj:Z->Z->J U->J (a9 Z)
 | _,0,b::_=>if b then[G]else[] | _,0,[]=>[]
 | a,i+1,b::c=>
  if b then G::H a::aj (a+1) i c
  else H a::aj (a+1) i c
 | _,_+1,[]=>[]
def D (a:Z)(g:J U):J (a9 Z):=aj 0 a g
structure bp where
 d:Z
 b:Z
 f:J R3
 e:J U
 c:J U
 deriving DecidableEq
def co (b c:Z):J (a9 (U×U×U×U))->J bc
 | []=>if b>0||c>0 then[bc.gap b c]else[] | none::a=>co b (c+1) a | some (false,false,false,false)::a=>co (b+1) c a
 | some (f,g,d,e)::a=>
  if b>0||c>0 then bc.gap b c::bc.act f g d e::co 0 0 a
  else bc.act f g d e::co 0 0 a
def mN (l p:Z)(q n r:R3)(k d h o m f i j:U)(c b:Z):U:=
 let a:=if c==0 then q else if c==1 then n else r;if !a.b b then V
 else
  let e:=(0 < c||k)&&(c+1 < l||o);let g:=(0 < b||m)&&(b+1 < p||j);if !(e&&g)then V
  else
   let up:=if c==1 then !d&&q.b b else if c==2 then !h&&n.b b else W;let t:=if c==0 then 1 < l&&!d&&n.b b else if c==1 then 2 < l&&!h&&r.b b else W;let s:=if b==1 then !f&&a.f else if b==2 then !i&&a.d else W;let u:=if b==0 then 1 < p&&!f&&a.d else if b==1 then 2 < p&&!i&&a.e else W;up||t||s||u
def jO (j i:Z)(a:J R3)(h g:J U):U:=let e:=h.getD 0 W;let b:=h.getD j W;let f:=g.getD 0 W;let d:=g.getD i W;(2<=j||e||b)&&((2<=i||f||d)&&let l:=a.getD 0 ap;let k:=a.getD 1 ap;let m:=a.getD 2 ap;let c:=mN j i l k m e (h.getD 1 W) (h.getD 2 W) b f (g.getD 1 W) (g.getD 2 W) d;(c 0 0&&(c 0 1&&(c 0 2&&(c 1 0&&(c 1 1&&(c 1 2&&(c 2 0&&(c 2 1&&c 2 2)))))))))
def kn (f:bp):bm:=
 let d:=D f.d f.e;let e:=D f.b f.c;let R:=d.length;let C:=e.length;let g (r:Z):=d.getD r G;let h (c:Z):=e.getD c G
 let b (r c:Z):U:=
  match g r,h c with
  | some l,some k=>(f.f.getD l ap).b k
  | _,_=>W
 let a (r c:Z):U:=
  let v:=b r c;(0 < r&&b (r-1) c==v)||(r+1 < R&&b (r+1) c==v)||(0 < c&&b r (c-1)==v)||(c+1 < C&&b r (c+1)==v)
 let j:=(bu R).map fun r=>
  match g r with
  | none=>G
  | some _=>H (b r 0,0 < r&&r+1 < R&&!a r 0,b r (C-1),0 < r&&r+1 < R&&!a r (C-1))
 let i:=(bu C).map fun c=>
  match h c with
  | none=>G
  | some _=>H (b 0 c,0 < c&&c+1 < C&&!a 0 c,b (R-1) c,0 < c&&c+1 < C&&!a (R-1) c)
 ⟨co 0 0 j,co 0 0 i,b 0 0,!a 0 0,b 0 (C-1),!a 0 (C-1),b (R-1) 0,!a (R-1) 0,b (R-1) (C-1),!a (R-1) (C-1)⟩
def k7 (k:Z):J bp:=
 (bu k).flatMap fun f=>
  let b:=f+1
  (bu k).flatMap fun e=>
   let c:=e+1
   (fu k b c).flatMap fun a=>
    (fn (b+1)).flatMap fun d=>
     if !(2<=b||d.getD 0 W||d.getD b W)then[]else
     (fn (c+1)).filterMap fun g=>
      if jO b c a d g then H ⟨b,c,a,d,g⟩else G
def iO (k:Z):J (bm×Z):=gI ((k7 k).map fun a=>dQ (kn a))
def kU (n:Z):C4:=⟨n%2==1,(n/2)%2==1,(n/4)%2==1,(n/8)%2==1⟩
def cN (n:Z):b6:=(kU (n%16),kU ((n/16)%16),kU ((n/256)%16),kU (n/4096))
def fy:J Z:=[0,520,72,13056,8968,13128,8320,12928,12480,8840,8392,13000,780,132,652,204,13188,9100,13260,18432,23040,22592,18952,18504,23112,31488,31560,31360,30912,31432,23300,19212,23372,18564,23172,22724,19084,18636,23244,31620,31692,20560,16472,21080,29528,28880,29400,21340,20692,16604,21212,29660,2050,2570,2122,15106,11018,15178,10370,14978,14530,10890,10442,15050,90,13146,12498,8410,13018,22610,18522,23130,31578,30930,31450,33792,33864,42240,46848,46400,42760,42312,46920,42112,46272,42184,34052,34572,34124,33924,33996,42372,46980,46532,42892,42444,47052,52224,56384,52296,65280,64832,65352,64704,52484,57092,56644,53004,52556,57164,52356,56516,52428,65412,64964,65484,54352,50264,62800,63320,62672,54612,50524,55132,54484,50396,62932,63452,35842,35914,44290,48898,48450,44810,44362,48970,44162,48322,44234,33882,46418,42330,46938,46290,42202,56402,52314,64850,65370,64722,32800,33320,45856,41768,41120,45728,41640,33580,32932,33452,45988,41900,51232,55840,51752,64288,64160,56100,52012,51364,55972,51884,64420,49200,53808,53360,49720,49272,53880,62256,62328,62128,61680,62200,54068,49980,54140,49332,53940,53492,49852,49404,54012,62388,62460,34850,35370,47906,43818,43170,47778,43690,32818,33338,32890,45874,41786,45946,41138,45746,45298,41658,41210,45818,51250,55858,55410,51770,51322,55930,64306,64378,64178,63730,64250,1285,1805,1357,1157,1229,9605,14213,13765,10125,9677,14285,19717,24325,23877,20237,19789,24397,19589,23749,19661,32645,32197,32717,21845,17757,22365,21717,17629,30165,30685,3075,3147,11523,16131,15683,12043,11595,16203,11395,15555,11467,3335,3855,3407,3207,3279,11655,16263,15815,12175,11727,16335,1115,13651,9563,14171,13523,9435,1375,1247,13783,9695,14303,23635,19547,32083,32603,31955,23895,19807,24415,23767,19679,32215,32735,813,165,685,13221,9133,23333,19245,18597,23205,19117,31653,21301,17213,21373,16565,21173,20725,17085,16637,21245,29621,29693,2083,2603,15139,11051,10403,15011,10923,2863,2215,2735,15271,11183,51,571,123,13107,9019,13179,8371,12979,12531,8891,8443,13051,831,183,703,255,13239,9151,13311,18483,23091,22643,19003,18555,23163,31539,31611,31411,30963,31483,23351,19263,23423,18615,23223,22775,19135,18687,23295,31671,31743,34085,34605,33957,42405,47013,42925,52517,57125,53037,52389,65445,50485,55093,54645,51005,50557,55165,50357,54517,50429,63413,62965,63485,35875,44323,48931,44843,44195,36135,36655,36007,44455,49063,44975,33843,33915,42291,46899,46451,42811,42363,46971,42163,46323,42235,34103,34623,34175,33975,34047,42423,47031,46583,42943,42495,47103,52275,56435,52347,65331,64883,65403,64755,52535,57143,56695,53055,52607,57215,52407,56567,52479,65463,65015,65535]
structure B6 (α:Type)where
 d:α
 e:α
 f:α
 g:α
 h:α
 i:α
def B6.b {a:Type}(x:B6 a)(c b d:U):a:=
 match c,b,d with
 | false,false,false=>x.d | false,true,false=>x.e | false,true,true =>x.f | true,false,false=>x.g | true,false,true =>x.h | _,_,_    =>x.i
abbrev dP:=B6 (B6 B9)
def et (f:U->U->U->U->aq):dP:=
 let a (t0 t1 tn:U):B6 B9:=
  let c:=f t0 t1 tn W;let d:=f t0 t1 tn V
  let b (b0 b1 bn:U):B9:=
   gN (c5 b0 b1 bn W c) (c5 b0 b1 bn V c) (c5 b0 b1 bn W d) (c5 b0 b1 bn V d)
  ⟨b W W W,b W V W,b W V V,b V W W,b V W V,b V V W⟩
 ⟨a W W W,a W V W,a W V V,a V W W,a V W V,a V V W⟩
def dP.c (s:dP)(f c d b a e:U):B9:=(s.b f c d).b b a e
def ke (a:dP)(q:b6):Z:=
 let(tl,tr,bl,br):=q;let e:=5-tl.sum;let m:=a.c tl.e tl.b tl.k bl.e bl.b bl.k;let l:=a.c tr.e tr.b tr.k br.e br.b br.k;let k:=a.c tl.d tl.b tl.j tr.d tr.b tr.j;let n:=a.c bl.d bl.b bl.j br.d br.b br.j
 jP tl.l tl.b fun i d=>
  jP tr.l tr.b fun b h=>
   jP bl.l bl.b fun c g=>
    jP br.l br.b fun f j=>
     ja (m.b i c) (l.b b f) (k.b d h) (n.b g j)
      tl.f tl.g tr.f tr.g tl.h tl.i bl.h bl.i e
def fs (m:Z):Z:=let a:=et (fun e b d c=>ch (m-1) (cX e b d c W W));Q fy (fun n=>ke a (cN n))
def lg:J (U×U):=[(W,W),(W,V),(V,W),(V,V)]
def iI (d b a e:C4)(k i l g m h j f c:U):U:=let r:=m==d.d||d.d==d.n||d.d==d.b;let I:=m==d.d||m==b.d||m==h;let y:=m==b.d||b.d==b.n||b.d==b.b;let x:=k==d.e||d.e==d.n||d.e==d.b;let v:=d.b==d.d||d.b==d.e||d.b==h||d.b==i;let z:=h==m||h==c||h==d.b||h==b.b;let o:=b.b==b.d||b.b==b.e||b.b==h||b.b==g;let P:=l==b.e||b.e==b.n||b.e==b.b;let t:=k==d.e||k==a.e||k==i;let A:=i==d.b||i==a.b||i==k||i==c;let w:=c==h||c==f||c==i||c==g;let u:=g==b.b||g==e.b||g==c||g==l;let B:=l==b.e||l==e.e||l==g;let F:=k==a.e||a.e==a.n||a.e==a.b;let E:=a.b==a.d||a.b==a.e||a.b==f||a.b==i;let N:=f==j||f==c||f==a.b||f==e.b;let p:=e.b==e.d||e.b==e.e||e.b==f||e.b==g;let s:=l==e.e||e.e==e.n||e.e==e.b;let L:=j==a.d||a.d==a.n||a.d==a.b;let q:=j==a.d||j==e.d||j==f;let n:=j==e.d||e.d==e.n||e.d==e.b;r&&I&&y&&x&&v&&z&&o&&P&&t&&A&&w&&u&&B&&F&&E&&N&&p&&s&&L&&q&&n
def jA (q:b6):Z:=
 let(tl,tr,bl,br):=q;let s:=tl.sum;let f:=tl.f;let i:=tl.g;let b:=tr.f;let a:=tr.g;let h:=tl.h;let d:=tl.i;let e:=bl.h;let g:=bl.i
 Q [W,V] fun c=>
  Q lg fun(p,r)=>
   Q lg fun(o,n)=>
    if s+Y p+Y r+Y o+Y n+Y c !=5 then 0 else
    if a>Y p+f||b>Y r+i||g>Y o+h||e>Y n+d then 0 else
    let k:=Y p+f-a;let l:=Y r+i-b;let m:=Y o+h-g;let j:=Y n+d-e
    if l>1||k>1||j>1||m>1 then 0 else
    if iI tl tr bl br p r (l==1) (k==1) o n (j==1) (m==1) c then 1 else 0
def j9 (l:J Z):Z:=Q l (fun n=>jA (cN n))
def mG:J Z:=fy.take 90
def mH:J Z:=(fy.drop 90).take 90
def mI:J Z:=(fy.drop 180).take 90
def mJ:J Z:=(fy.drop 270).take 90
def mK:J Z:=fy.drop 360
inductive bf (α:Type)where
 | leaf (v:α)
 | node (l r:bf α)
def bf.c {c:Type}(a:c):Z->J c->bf c
 | 0,l=>bf.leaf (l.getD 0 a)
 | d+1,l=>let b:=2^d;bf.node (bf.c a d (l.take b)) (bf.c a d (l.drop b))
def bf.b {b:Type}:Z->bf b->Z->b
 | 0,bf.leaf v,_=>v
 | 0,bf.node l _,i=>bf.b 0 l i
 | _+1,bf.leaf v,_=>v
 | d+1,bf.node l r,i=>let a:=2^d;if i < a then bf.b d l i else bf.b d r (i-a)
def pi (b:Z)(q:b6):U:=!(q.1.sum>b||q.2.1.sum>b||q.2.2.1.sum>b||q.2.2.2.sum>b)
def jJ (c d a b f:Z):U:=(bu (f+1)).any fun e=>b<=e+c&&a<=(f-e)+d
def je (b:Z)(q:b6):U:=
 pi b q&&(bu (b-q.1.sum+1)).any fun a=>
  jJ q.1.f q.1.g q.2.1.f q.2.1.g a&&jJ q.1.h q.1.i q.2.2.1.h q.2.2.1.i (b-q.1.sum-a)
def hW (a:J (J Z))(p:Z×Z×Z×Z):bm×Z:=oC (a.getD p.1 [],a.getD p.2.1 [],p.2.2.1,p.2.2.2)
def gL (a:Z):Z:=(if(a/2)%2==1 then a%4 else 0)+4*(if(a/8)%2==1 then(a/4)%4 else 0)+16*(if(a/32)%2==1 then(a/16)%4 else 0)+64*(if(a/128)%2==1 then(a/64)%4 else 0)
def po (r c a:Z):Z:=a+256*(r+256*c)
def jD (r c b w:Z):J (Z×Z×Z×Z)->J (Z×Z×Z×Z)
 | []=>[(r,c,b,w)]
 | (r',c',fl',w')::a=>
  if r==r'&&c==c'&&b==fl' then(r',c',fl',w'+w)::a
  else if po r c b < po r' c' fl' then(r,c,b,w)::(r',c',fl',w')::a
  else(r',c',fl',w')::jD r c b w a
def iJ (l:J (Z×Z×Z×Z)):J (Z×Z×Z×Z):=l.foldl (fun a (r,c,b,w)=>jD r c b w a) []
def kf (d:J (Z×J (Z×Z)×J (Z×Z))):J (Z×Z×Z×Z):=d.flatMap fun(e,A,B)=>A.flatMap fun(r,a)=>B.map fun(c,b)=>(r,c,e,a*b)
def fd:J (U×U)->Z->a9 (Z×U×U)
 | [],_=>G
 | (v,r)::a,i=>
  if v||r then
   if a.all (fun p=>!p.1&&!p.2)then H (i,v,r)else G
  else fd a (i+1)
def eK (v r:U):Z:=match v,r with | true,false=>0 | false,true=>1 | _,_=>2
def fM {b:Type}(a:b->b):Z->b->b
 | 0,c=>c | n+1,c=>fM a n (a c)
def k8 {c:Type}(a:c->c):Z->c->J c
 | 0,_=>[] | n+1,b=>b::k8 a n (a b)
def iM {d:Type}(z:d)(f:U->U->U->U->U->U->d)(c:U->U->d->d)(b e:U->U->U->U->bf d)(p:J (U×U))(j h k g:U):d:=
 match fd p 0 with
 | some (l,v,r)=>(e j h k g).b 6 (3*l+eK v r)
 | none=>
  let rec go:J (U×U)->Z->d
   | [],i=>if i==0 then z else(b j h k g).b 4 (i-1)
   | (v,r)::a,i=>
    if v||r then
     let m:=if i==0 then f j h k g v r
      else c v r ((b j h k g).b 4 (i-1))
     a.foldl (fun s q=>c q.1 q.2 s) m
    else go a (i+1)
  go p 0
abbrev bQ (St:Type):=U->U->U->U->St
def fG {e:Type}(h:e->e->e)(f g:bQ e):bQ e:=fun a b c d=>h (f a b c d) (g a b c d)
def dF {e:Type}(g:Z->e->e)(w:Z)(f:bQ e):bQ e:=if w==1 then f else fun a b c d=>g w (f a b c d)
def iy {b:Type}(c:b->b->b)(k:Z)(f:bQ b):J (Z×bQ b)->J (Z×bQ b)
 | []=>[(k,f)] | (k',g)::a=>if k==k' then(k',fG c g f)::a else(k',g)::iy c k f a
abbrev j4 (St Side:Type):=a9 (bQ St)×a9 (bQ St)×Z×J (Z×bQ St)×J (Z×bQ St)×J (Side×Side×Z)
def hY {l b:Type}(a:bQ l->b)(i:b)(d:bf b)(j:j4 l b):J (b×b×Z):=let(accL,accR,zW,byR,byL,rest):=j;let c:=if zW==0 then rest else(i,i,zW)::rest;let e:=match accL with | none=>c | some f=>(a f,i,1)::c;let g:=match accR with | none=>e | some f=>(i,a f,1)::e;let h:=byR.foldl (fun o (k,f)=>(a f,d.b 6 k,1)::o) g;byL.foldl (fun o (k,f)=>(d.b 6 k,a f,1)::o) h
def lv {j n:Type}(u:j->j->j)(F:Z->j->j)(i:bQ j->n)(d:J (U×U)->bQ j)(k:bf (J bc))(q m:Z)(l:j4 j n)(z:Z×Z):j4 j n:=
 let(idx,mult):=z;let y:=k.b q idx;let I:=fb W y;let L:=fb V y;let p (o:a9 (bQ j)) (f:bQ j):a9 (bQ j):=match o with | none=>H f | some g=>H (fG u g f);let(c,a,t,e,h,b):=l
 if !I&&!L then
  let w:=fw y m;if w==0 then l else(c,a,t+mult*w,e,h,b)
 else if I&&!L then
  let E:=aC y m
  if E.isEmpty then l else
  (E.foldl (fun s (A,_,w)=>p s (dF F (mult*w) (d A))) c,a,t,e,h,b)
 else if !I&&L then
  let E:=aC y m
  if E.isEmpty then l else
  (c,E.foldl (fun s (_,B,w)=>p s (dF F (mult*w) (d B))) a,t,e,h,b)
 else
  (aC y m).foldl (fun(c,a,t,e,h,b) (A,B,w)=>match fd B 0 with
   | some (x,v,r)=>(c,a,t,iy u (3*x+eK v r) (dF F (mult*w) (d A)) e,h,b)
   | none=>match fd A 0 with
    | some (x,v,r)=>(c,a,t,e,iy u (3*x+eK v r) (dF F (mult*w) (d B)) h,b)
    | none=>(c,a,t,e,h,(i (d A),i (d B),mult*w)::b) ) l
def hI {e a:Type}(i:e->e->e)(k:Z->e->e)(b:bQ e->a)(f:J (U×U)->bQ e)(j:a)(g:bf a)(c:bf (J bc))(d m:Z)(h:J (Z×Z)):J (a×a×Z):=hY b j g (h.foldl (lv i k b f c d m) (G,G,0,[],[],[]))
def jB {h c n:Type}(z:h)(L:h->h->h)(sc:Z->h->h)(j:U->U->U->U->U->U->h)(g:U->U->h->h)(a:bQ h->c)(N:(U->U->U->U->bf h)->n)(d:n->U->U->U->U->bf h)(E:J (c×c×Z)->J (c×c×Z)->U->U->U->U->U->U->U->U->b6->Z)(f:Z)(l:J (J Z))(R:J (Z×J (Z×Z)×J (Z×Z)))(F:J Z)(m:Z):Z:=
 let e:=N fun u s x t=>bf.c z 4 (k8 (g W W) m (j u s x t W W));let P:=a fun u s x t=>(d e u s x t).b 4 (m-1)
 let i:=N fun u s x t=>
  let p0:=d e u s x t;bf.c z 6 ((bu m).flatMap fun I=>let S (v r:U):=fM (g W W) (m-I - 1) (if I==0 then j u s x t v r else g v r (p0.b 4 (I-1)));[S V W,S W V,S V V])
 let q:=bf.c P 6 ((bu (3*m)).map fun k=>a fun u s x t=>(d i u s x t).b 6 k);let b:=bf.c [] f (l.map fun T=>T.map gh);let p:=iM z j g (d e) (d i);let qs:=F.map cN
 Q R fun(y,A,B)=>
  let w:=hI L sc a p P q b f m B
  if w.isEmpty then 0 else
  let o:=hI L sc a p P q b f m A
  if o.isEmpty then 0 else
   Q qs (E o w (y%2==1) ((y/2)%2==1) ((y/4)%2==1) ((y/8)%2==1) ((y/16)%2==1) ((y/32)%2==1) ((y/64)%2==1) ((y/128)%2==1))
def f8 (b:Z)(d c:J (dP×dP×Z))(y l t h k i j v:U)(q:b6):Z:=
 let(tl,tr,bl,br):=q
 if tl.sum>b||tr.sum>b||bl.sum>b||br.sum>b then 0 else
 let f:=b-tl.sum
 let r:=d.map fun(g,B,w)=>
  (g.c tl.e tl.b tl.k bl.e bl.b bl.k,B.c tr.e tr.b tr.k br.e br.b br.k,w)
 let p:=c.map fun(P,N,w)=>
  (P.c tl.d tl.b tl.j tr.d tr.b tr.j,N.c bl.d bl.b bl.j br.d br.b br.j,w)
 az tl.l tl.b l y fun z o=>
  az tr.l tr.b h t fun m x=>
   az bl.l bl.b i k fun n u=>
    az br.l br.b v j fun s A=>
     let a (g:Z):Z:=
      let e:=Q p fun(E,L,w)=>
       w*bd (E.b o x) (L.b u A) tl.h tl.i bl.h bl.i (f-g)
      if e==0 then 0 else
       e*Q r fun(I,F,w)=>
        w*bd (I.b z n) (F.b m s) tl.f tl.g tr.f tr.g g
     match f with
     | 0=>a 0 | 1=>a 0+a 1 | 2=>a 0+a 1+a 2 | 3=>a 0+a 1+a 2+a 3 | 4=>a 0+a 1+a 2+a 3+a 4 | 5=>a 0+a 1+a 2+a 3+a 4+a 5 | _=>0
def mE {a:Type}(f:U->U->U->U->a):B6 (a×a):=⟨(f W W W W,f W W W V),(f W V W W,f W V W V),(f W V V W,f W V V V),(f V W W W,f V W W V),(f V W V W,f V W V V),(f V V W W,f V V W V)⟩
def mu {a:Type}(x:B6 (a×a))(e d c b:U):a:=let p:=x.b e d c;if b then p.2 else p.1
def ln:J Z:=[0,520,72,13056,8968,13128,8320,12928,12480,8840,8392,13000,780,132,652,204,13188,9100,13260,18432,23040,22592,18952,18504,23112,31488,31560,31360,30912,31432,23300,19212,23372,18564,23172,22724,19084,18636,23244,31620,31692,20560,16472,21080,29528,28880,29400,21340,20692,16604,21212,29660,2050,2570,2122,15106,11018,15178,10370,14978,14530,10890,10442,15050,90,13146,12498,8410,13018,22610,18522,23130,31578,30930,31450,33792,33864,42240,46848,46400,42760,42312,46920,42112,46272,42184,34052,34572,34124,33924,33996,42372,46980,46532,42892,42444,47052,52224,56384,52296,52484,52356,54352,50264,35842,35914,44290,48450,44362,44162,48322,33882,46418,42330,46938,46290,42202,56402,52314,32800,33320,45856,41768,41120,45728,41640,33580,32932,33452,45988,41900,51232,55840,51752,56100,52012,51364,55972,49200,53808,53360,49720,49272,53880,54068,49980,54140,49332,53940,49852,34850,35370,43170,32818,33338,32890,41138,51250,55858,55410,51770,51322,55930,1285,1805,1357,1157,1229,9605,14213,13765,10125,9677,14285,19717,19589,3075,3147,11523,15683,11595,11395,15555,11467,3335,3207,11655,15815,1115,9563,13523,9435,23635,19547,31955,813,165,685,13221,9133,23333,19245,18597,23205,19117,31653,17213,16565,21173,17085,2083,2603,10403,2215,51,571,123,8371,183,18483,23091,22643,19003,18555,23163,18615,23223,34085,34605,33957,42405,47013,42925,52517,52389,50485,51005,50357,35875,44323,44195,36135,36007,44455,33843,33915,42291,42363,42163,34103,33975,42423,52275,56435,52347,52535,52407]
def kS:J (J Z):=[[17,3,17],[25],[4,17],[17,1]]
def pp:J (Z×Z×Z×Z):=[(0,1,0,4),(2,3,12,4)]
def m9:J (Z×J (Z×Z)×J (Z×Z)):=[(0,[(0,4)],[(1,1)]),(12,[(2,4)],[(3,1)])]
def kT:J (J Z):=[[17,1,1,17],[25],[17,3,17,3,17],[34],[26],[17,5,17],[32],[17,12,3,17],[17,12,17,3,17],[17,1,17],[33],[17,15,17],[5,17],[1,1],[4,1],[4,17,1],[4,4,17],[17,1],[4,17,12,17],[4,3,17],[24,1],[4,17,3,17],[25,1],[4,17,4],[17,5],[24,3,17],[25,3,17]]
def pq:J (Z×Z×Z×Z):=[(0,1,0,4),(2,1,0,4),(3,4,0,2),(5,6,0,2),(7,6,0,4),(8,6,0,4),(9,10,0,4),(11,10,0,2),(7,10,0,4),(8,10,0,4),(12,13,5,4),(14,14,190,2),(15,14,60,4),(16,17,4,8),(18,17,12,8),(19,20,14,8),(21,20,12,8),(19,22,12,8),(21,22,12,8),(23,24,204,4),(15,15,60,2),(25,25,2,4),(26,25,0,8),(26,26,0,4)]
def ek:J (Z×J (Z×Z)×J (Z×Z)):=[(0,[(7,4),(8,4)],[(6,1),(10,1)])]
def el:J (Z×J (Z×Z)×J (Z×Z)):=[(0,[(9,4),(11,2)],[(10,1)])]
def en:J (Z×J (Z×Z)×J (Z×Z)):=[(0,[(26,4)],[(25,2),(26,1)]),(0,[(0,4),(2,4)],[(1,1)]),(0,[(16,8)],[(17,1)]),(0,[(3,2)],[(4,1)])]
def eo:J (Z×J (Z×Z)×J (Z×Z)):=[(0,[(5,2)],[(6,1)]),(0,[(12,4)],[(13,1)]),(2,[(25,4)],[(25,1)]),(12,[(21,8)],[(20,1),(22,1)]),(12,[(18,8)],[(17,1)])]
def es:J (Z×J (Z×Z)×J (Z×Z)):=[(12,[(19,8)],[(22,1)]),(14,[(19,8)],[(20,1)]),(60,[(15,2)],[(14,2),(15,1)]),(190,[(14,2)],[(14,1)]),(204,[(23,4)],[(24,1)])]
def hZ (b c:Z)(a:J (J Z))(e:J (Z×J (Z×Z)×J (Z×Z)))(d:J Z)(m:Z):Z:=jB eD aq.add aq.c cX dK et mE mu (f8 b) c a e d m
structure an where
 f:Z
 g:Z
 m:Z
 h:Z
 j:Z
 n:Z
def cE:an:=⟨0,0,0,0,0,0⟩
def gY :an:=⟨1,0,0,0,0,0⟩
def an.add (a b:an):an:=⟨a.f+b.f,a.g+b.g,a.m+b.m,a.h+b.h,a.j+b.j,a.n+b.n⟩
def an.c (w:Z)(a:an):an:=⟨w*a.f,w*a.g,w*a.m,w*a.h,w*a.j,w*a.n⟩
def an.e (a:an):an:=⟨0,0,0,a.f,a.g,a.h⟩
def an.d (a:an):an:=⟨0,a.f,a.g,0,a.h,0⟩
def an.o (a:an):an:=⟨0,0,0,0,a.f,0⟩
def an.b (a:an):Z->Z->Z
 | 0,0=>a.f | 0,1=>a.g | 0,2=>a.m | 1,0=>a.h | 1,1=>a.j | 2,0=>a.n | _,_=>0
structure bI where
 b:an
 f:an
 d:an
 h:an
 i:an
 l:an
 e:an
 j:an
 k:an
 m:an
def iv:bI:=⟨cE,cE,cE,cE,cE,cE,cE,cE,cE,cE⟩
def bI.add (a b:bI):bI:=⟨a.b.add b.b,a.f.add b.f,a.d.add b.d,a.h.add b.h,a.i.add b.i,a.l.add b.l,a.e.add b.e,a.j.add b.j,a.k.add b.k,a.m.add b.m⟩
def bI.c (w:Z)(a:bI):bI:=⟨a.b.c w,a.f.c w,a.d.c w,a.h.c w,a.i.c w,a.l.c w,a.e.c w,a.j.c w,a.k.c w,a.m.c w⟩
def l6 (r x a u q h:U):bI:=let t:=(!u)&&(!a||!r)&&(!h||!q);let s:=u&&(!a||r)&&(!h||q);let f:=u&&(!a||!r)&&(!h||q);let g:=(!u)&&(!a||r)&&(!h||!q);let z:=cE;let w:=if t then gY else z;let v:=if s then gY.o else z;let c:=r;let e:=(!x)&&(!q);let j:=if f&&!c&&!e then gY.d else z;let o:=if f&&!c&& e then gY.d else z;let l:=if f&& c&&!e then gY.d else z;let i:=if f&& c&& e then gY.d else z;let d:=!r;let b:=x&&q;let k:=if g&&!d&&!b then gY.e else z;let p:=if g&&!d&& b then gY.e else z;let m:=if g&& d&&!b then gY.e else z;let n:=if g&& d&& b then gY.e else z;⟨w,v,j,o,l,i,k,p,m,n⟩
def jQ (v l:U)(a:bI):bI:=
 let z:=cE
 match v,l with
 | false,false=>let g:=a.b.add a.f |>.add a.d |>.add a.i |>.add a.e |>.add a.j;let f:=(a.b.add a.f |>.add a.d |>.add a.h |>.add a.e |>.add a.k).o;let e:=(a.d.add a.h |>.add a.i |>.add a.l).d;let h:=a.b.d;let b:=a.f.d;let j:=a.e.d;let c:=(a.f.add a.e |>.add a.j |>.add a.k |>.add a.m).e;let d:=(a.b.add a.d).e;⟨g,f,e,h,b,j,c,z,d,z⟩
 | true,false=>let g:=a.b.add a.f |>.add a.d |>.add a.i |>.add a.e |>.add a.j;let f:=(a.b.add a.f |>.add a.d |>.add a.h |>.add a.e |>.add a.k).o;let e:=(a.b.add a.d |>.add a.h |>.add a.i |>.add a.l).d;let b:=(a.f.add a.e).d;let c:=(a.e.add a.j |>.add a.k |>.add a.m).e;let i:=a.f.e;let d:=a.b.e;let k:=a.d.e;⟨g,f,e,z,b,z,c,i,d,k⟩
 | false,true=>let g:=a.b.add a.f |>.add a.d |>.add a.i |>.add a.e |>.add a.j;let c:=(a.f.add a.e |>.add a.j |>.add a.k |>.add a.m).e;let d:=(a.b.add a.d).e;⟨g,z,z,z,z,z,c,z,d,z⟩
 | true,true=>let f:=(a.b.add a.f |>.add a.d |>.add a.h |>.add a.e |>.add a.k).o;let e:=(a.b.add a.d |>.add a.h |>.add a.i |>.add a.l).d;let b:=(a.f.add a.e).d;⟨z,f,e,z,b,z,z,z,z,z⟩
def bM (g h e m:U)(f:bI):an:=
 let z:=cE
 if !m then
  let i:=if !e||!g then f.b else z
  let j:=
   if e&&!g then z
   else
    let a:=f.e;let b:=if !h then f.j else z;let c:=if g then f.k else z;let d:=if g&&!h then f.m else z;a.add b |>.add c |>.add d
  i.add j
 else
  let l:=if !e||g then f.f else z
  let k:=
   if e&&g then z
   else
    let a:=f.d;let b:=if h then f.h else z;let c:=if !g then f.i else z;let d:=if !g&&h then f.l else z;a.add b |>.add c |>.add d
  l.add k
structure g5 where
 h:an
 i:an
 g:an
 k:an
 l:an
 j:an
 e:an
 f:an
 d:an
def eI (a c e d:an):g5:=let g:=a.add c;let f:=e.add d;let h:=a.add e;let b:=c.add d;⟨a,c,g,e,d,f,h,b,g.add f⟩
def g5.b (b:g5)(c a:a9 U):an:=
 match c,a with
 | some false,some false=>b.h | some false,some true=>b.i | some false,none=>b.g | some true,some false=>b.k | some true,some true=>b.l | some true,none=>b.j | none,some false=>b.e | none,some true=>b.f | none,none=>b.d
structure B5 (α:Type)where
 d:α
 e:α
 f:α
 g:α
 h:α
def B5.b {a:Type}(x:B5 a)(c b d:U):a:=
 match c,b,d with
 | false,false,false=>x.d | false,true,false=>x.e | true,false,false=>x.f  | true,false,true=>x.g | _,_,_=>x.h
abbrev dA:=B5 (B5 g5)
def e8 (f:bQ bI):dA:=
 let a (t0 t1 tn:U):B5 g5:=
  let c:=f t0 t1 tn W;let d:=f t0 t1 tn V
  let b (b0 b1 bn:U):g5:=
   eI (bM b0 b1 bn W c) (bM b0 b1 bn V c) (bM b0 b1 bn W d) (bM b0 b1 bn V d)
  ⟨b W W W,b W V W,b V W W,b V W V,b V V W⟩
 ⟨a W W W,a W V W,a V W W,a V W V,a V V W⟩
def dA.c (s:dA)(f c d b a e:U):g5:=(s.b f c d).b b a e
def c7 (e f:an)(b d a c g:Z):Z:=
 match g with
 | 0=>if c<=b&&a<=d then e.f*f.b (d-a) (b-c)else 0
 | 1=>(if c<=b&&a<=1+d then e.g*f.b (1+d-a) (b-c)else 0)+(if c<=1+b&&a<=d then e.h*f.b (d-a) (1+b-c)else 0)
 | 2=>(if c<=b&&a<=2+d then e.m*f.b (2+d-a) (b-c)else 0)+(if c<=1+b&&a<=1+d then e.j*f.b (1+d-a) (1+b-c)else 0)+(if c<=2+b&&a<=d then e.n*f.b (d-a) (2+b-c)else 0)
 | _=>0
def f7 (c b:J (dA×dA×Z))(x k s g j h i u:U)(q:b6):Z:=
 let(tl,tr,bl,br):=q
 if tl.sum>2||tr.sum>2||bl.sum>2||br.sum>2 then 0 else
 let e:=2-tl.sum
 let p:=c.map fun(f,A,w)=>
  (f.c tl.e tl.b tl.k bl.e bl.b bl.k,A.c tr.e tr.b tr.k br.e br.b br.k,w)
 let o:=b.map fun(N,L,w)=>
  (N.c tl.d tl.b tl.j tr.d tr.b tr.j,L.c bl.d bl.b bl.j br.d br.b br.j,w)
 az tl.l tl.b k x fun y n=>
  az tr.l tr.b g s fun l v=>
   az bl.l bl.b h j fun m t=>
    az br.l br.b u i fun r z=>
     let a (f:Z):Z:=
      let d:=Q o fun(B,I,w)=>
       w*c7 (B.b n v) (I.b t z) tl.h tl.i bl.h bl.i (e-f)
      if d==0 then 0 else
       d*Q p fun(F,E,w)=>
        w*c7 (F.b y m) (E.b l r) tl.f tl.g tr.f tr.g f
     match e with | 0=>a 0 | 1=>a 0+a 1 | 2=>a 0+a 1+a 2 | _=>0
def mD {a:Type}(f:U->U->U->U->a):B5 (a×a):=⟨(f W W W W,f W W W V),(f W V W W,f W V W V),(f V W W W,f V W W V),(f V W V W,f V W V V),(f V V W W,f V V W V)⟩
def ms {a:Type}(x:B5 (a×a))(e d c b:U):a:=let p:=x.b e d c;if b then p.2 else p.1
def mL:J Z:=[0,520,72,13056,8968,13128,8320,12928,12480,8840,8392,13000,780,132,652,204,13188,9100,13260,18432,23040,22592,18952,18504,23112,18564,23172,20560,16472,21080,2050,2570,2122,10370,14530,90,22610,18522,23130,33792,33864,42240,42312,42112,34052,33924,42372,52224,35842,33882,42330,32800,33320,41120,33580,32932,51232,49200,49720,49980,34850,32818,51250,1285,1157,9605,3075,11395,15555,165,18597,23205,2083,51,18483,34085,33957,42405,35875,33843,52275]
def jz:J (J Z):=[[17,1,1,17,3,17],[25],[17,1,1,1,17],[17,12,17,12,17,12,17],[42],[26],[17,5,1,17],[32],[17,3,17,12,3,17],[17,12,17,12,3,17],[17,4,4,17,3,17],[17,12,1,1,17],[17,3,14,3,17],[17,5,17,3,17],[17,3,17,3,17,12,17],[17,12,17,3,17,12,17],[25,1,17],[33],[33,3,17],[34,3,17],[17,1,1,17],[17,13,1,17],[17,3,17,1,17],[17,3,12,3,17],[17,15,17,3,17],[34],[25,3,17],[17,5,17],[40],[17,12,1,17],[17,12,17,1,17],[17,1,17],[41],[26,3,17],[17,7,17],[17,3,17],[5,1,17],[1,1],[5,17,3,17],[4,1,1],[4,1],[4,17,1,1],[4,17,12,1],[4,17,3,17,1],[5,1],[5,17,1],[4,4,4,17],[17,1],[4,17,4,4,17],[4,4,17,12,17],[4,17,12,17,12,17],[4,5,17],[24,1],[4,1,1,17],[4,4,3,17],[4,17,5,17],[4,11,12,17],[4,17,3,17,3,17],[4,17,12,17,3,17],[4,17,1,1,17],[4,17,12,3,17],[4,3,17,3,17],[4,4,17,3,17],[4,17,3,12,17],[4,3,17,12,17],[4,17,3,17,12,17],[4,33],[25,1],[4,34],[4,4,17],[4,7,17],[4,17,4,17],[4,3,12,17],[4,17,15,17],[26,1],[4,1,17],[32,1],[4,17,1,17],[33,1],[4,4,4],[17,5],[4,17,4,4],[4,17,12,17,4],[4,11,4],[24,5],[4,17,3,4],[4,17,3,17,4],[4,3,4],[25,5],[4,17,1],[17,1,1],[4,17,12,17],[4,3,17],[24,1,1],[4,17,3,17],[25,1,1],[4,17,12,24],[17,12,1],[4,17,12,25],[4,3,24],[24,12,1],[4,3,25],[4,17,3,24],[4,17,3,25],[25,12,1],[1,17,1],[24,1,17],[32,3,17],[24,3,17],[24,1,1,17],[25,1,1,17],[24,3,17,3,17],[25,3,17,3,17],[24,3,24],[24,15,17],[25,3,24],[25,3,25],[25,15,17],[24,12,3,17],[25,12,3,17],[24,12,17,3,17],[25,12,17,3,17],[24,3,12,17],[25,3,12,17],[24,3,17,12,17],[25,3,17,12,17],[17,3,17,1],[24,3,17,1],[25,3,17,1],[24,12,17,1],[25,12,17,1]]
def lr:J (Z×Z×Z×Z):=[(0,1,0,8),(2,1,0,4),(3,1,0,4),(4,5,0,2),(6,7,0,8),(13,7,0,8),(16,17,0,8),(20,17,0,8),(21,17,0,8),(22,17,0,8),(24,17,0,8),(25,25,0,4),(26,25,0,8),(27,28,0,2),(31,32,0,4),(34,32,0,4),(35,4,0,4),(36,37,5,8),(38,37,5,8),(44,44,149,4),(45,44,53,8),(46,47,4,8),(48,47,12,8),(49,47,4,8),(50,47,12,8),(51,52,6,8),(55,52,12,8),(69,67,4,8),(70,67,4,8),(71,67,12,8),(73,67,12,8),(79,80,68,4),(81,80,76,8),(82,80,204,4),(69,90,4,4),(91,90,4,8),(99,100,44,4),(101,100,12,8),(102,100,44,8),(103,100,12,8),(101,104,12,4),(102,104,12,8),(103,104,12,8),(36,105,13,8),(38,105,15,8),(45,45,63,4),(106,106,2,4),(108,16,0,8),(118,113,8,8),(119,113,0,8),(120,113,8,8),(121,113,0,8),(118,115,8,8),(119,115,0,8),(122,115,0,8),(123,115,0,8),(120,115,8,8),(121,115,0,8),(124,115,0,8),(125,115,0,8),(118,116,0,8),(119,116,0,8),(120,116,0,8),(121,116,0,8),(91,126,12,4),(102,129,44,4),(103,129,12,8),(103,130,12,4)]
def iN:J (Z×Z×Z×Z):=[(8,7,0,4),(9,7,0,4),(10,7,0,4),(11,7,0,4),(12,7,0,2),(14,7,0,4),(15,7,0,2),(18,17,0,4),(19,17,0,4),(8,17,0,4),(9,17,0,4),(10,17,0,4),(11,17,0,4),(23,17,0,2),(14,17,0,4),(15,17,0,2),(18,25,0,4),(19,25,0,4),(29,28,0,4),(30,28,0,4),(26,32,0,4),(33,32,0,4),(29,32,0,4),(30,32,0,4),(26,4,0,4),(33,4,0,4),(39,40,30,4),(41,40,28,4),(42,40,188,4),(43,40,60,4),(53,52,14,4),(54,52,4,4),(56,52,14,4),(57,52,12,4),(58,52,12,4),(59,52,12,4),(60,52,12,4),(61,52,14,4),(62,52,4,4),(63,52,12,4),(64,52,14,4),(65,52,12,4),(66,67,12,4),(68,67,12,4),(53,67,12,4),(54,67,4,4),(72,67,12,4),(57,67,12,4),(58,67,12,4),(59,67,12,4),(60,67,12,4),(61,67,12,4),(62,67,4,4),(63,67,12,4),(64,67,12,4),(65,67,12,4),(66,74,12,4),(68,74,12,4),(75,76,12,4),(77,76,12,4),(75,78,12,4),(77,78,12,4),(83,84,238,2),(85,84,236,4),(86,84,204,2),(87,88,204,2),(85,88,204,4),(86,88,204,2),(89,39,52,4),(92,93,6,4),(94,93,4,4),(92,95,4,4),(94,95,4,4),(96,97,140,4),(98,97,12,4),(41,89,28,4),(42,89,60,4),(43,89,60,4),(107,106,0,4),(18,106,0,4),(107,16,0,4),(18,16,0,4),(109,108,2,4),(110,108,0,4),(111,108,2,4),(112,108,0,4),(109,26,0,4),(110,26,0,4),(111,26,0,4),(112,26,0,4),(113,114,34,2),(115,114,32,4),(116,114,0,2),(113,117,0,2),(115,117,0,4),(116,117,0,2),(94,127,12,4),(94,128,12,4)]
def eQ:J (Z×J (Z×Z)×J (Z×Z)):=[(0,[(8,8),(9,8),(10,8),(11,8),(14,8),(15,4),(16,8),(18,8),(19,8),(20,8),(21,8),(22,8),(23,4),(24,8)],[(17,1)]),(0,[(6,8),(8,8),(9,8),(10,8),(11,8),(12,4),(13,8),(14,8),(15,4)],[(7,1)])]
def eS:J (Z×J (Z×Z)×J (Z×Z)):=[(12,[(53,8),(57,8),(58,8),(59,8),(60,8),(61,8),(63,8),(64,8),(65,8),(66,8),(68,8),(71,8),(72,8),(73,8)],[(67,1)]),(12,[(94,8)],[(127,1),(128,1)]),(204,[(85,8),(86,4),(87,4)],[(88,1)]),(0,[(26,8),(33,8),(35,4)],[(4,1)]),(2,[(109,8),(111,8)],[(108,1)]),(0,[(79,4)],[(80,1)])]
def eU:J (Z×J (Z×Z)×J (Z×Z)):=[(0,[(116,4)],[(114,1)]),(2,[(92,8)],[(93,1)]),(12,[(36,8)],[(105,1)]),(34,[(113,4)],[(114,1)]),(140,[(96,8)],[(97,1)]),(48,[(45,8)],[(44,1)])]
def eW:J (Z×J (Z×Z)×J (Z×Z)):=[(12,[(55,8),(57,8),(58,8),(59,8),(60,8),(63,8),(65,8)],[(52,1)]),(0,[(113,4),(115,8),(116,4)],[(117,1)]),(0,[(36,8),(38,8)],[(37,1)]),(0,[(118,8),(120,8)],[(116,1)]),(204,[(86,4)],[(84,1)]),(0,[(110,8),(112,8)],[(26,1),(108,1)]),(0,[(46,8),(49,8)],[(47,1)])]
def eX:J (Z×J (Z×Z)×J (Z×Z)):=[(12,[(48,8),(50,8)],[(47,1)]),(0,[(108,8)],[(16,1)]),(2,[(51,8)],[(52,1)]),(12,[(98,8)],[(97,1)]),(44,[(102,4)],[(129,1)]),(204,[(82,4)],[(80,1)]),(188,[(42,8)],[(40,1)])]
def eY:J (Z×J (Z×Z)×J (Z×Z)):=[(0,[(26,8),(29,8),(30,8),(31,4),(33,8),(34,4)],[(32,1)]),(0,[(119,8),(121,8)],[(113,1),(115,1),(116,1)]),(14,[(53,8),(56,8),(61,8),(64,8)],[(52,1)]),(0,[(54,8),(62,8),(69,8),(70,8)],[(67,1)]),(0,[(94,8)],[(93,1),(95,1)]),(0,[(54,8),(62,8)],[(52,1)]),(60,[(43,8)],[(40,1),(89,1)]),(0,[(0,8),(2,4),(3,4)],[(1,1)])]
def eZ:J (Z×J (Z×Z)×J (Z×Z)):=[(0,[(109,8),(111,8)],[(26,1)]),(12,[(66,8),(68,8)],[(74,1)]),(0,[(92,8)],[(95,1)]),(12,[(41,8)],[(40,1),(89,1)]),(12,[(91,4)],[(126,1)]),(60,[(42,8)],[(89,1)]),(12,[(101,8)],[(100,1)]),(44,[(99,4),(102,8)],[(100,1)]),(236,[(85,8)],[(84,1)])]
def f3:J (Z×J (Z×Z)×J (Z×Z)):=[(0,[(27,2),(29,8),(30,8)],[(28,1)]),(0,[(122,8),(123,8),(124,8),(125,8)],[(115,1)]),(12,[(103,4)],[(100,2),(104,2),(129,2),(130,1)]),(12,[(75,8),(77,8)],[(76,1),(78,1)]),(8,[(118,8),(120,8)],[(113,1),(115,1)]),(15,[(38,8)],[(105,1)]),(0,[(18,8),(107,8)],[(16,1),(106,1)]),(0,[(69,4),(91,8)],[(90,1)])]
def f5:J (Z×J (Z×Z)×J (Z×Z)):=[(0,[(18,8),(19,8),(25,4),(26,8)],[(25,1)])]
def f4:J (Z×J (Z×Z)×J (Z×Z)):=[(12,[(101,4),(102,8)],[(104,1)]),(0,[(4,2)],[(5,1)]),(2,[(106,4)],[(106,1)]),(12,[(81,8)],[(80,1)]),(32,[(115,8)],[(114,1)]),(63,[(45,4)],[(45,1)]),(48,[(89,8)],[(39,1)]),(14,[(39,8)],[(40,1)]),(128,[(44,4)],[(44,1)]),(238,[(83,4)],[(84,1)])]
def dX (b c:Z):J bp:=
 (fu 3 b c).flatMap fun a=>
  (fn (b+1)).flatMap fun d=>
   if !(2<=b||d.getD 0 W||d.getD b W)then[]else
   (fn (c+1)).filterMap fun e=>
    if jO b c a d e then H ⟨b,c,a,d,e⟩else G
def aQ (a:J (Z×J (Z×Z)×J (Z×Z)))(m:Z):Z:=jB iv bI.add bI.c l6 jQ e8 mD ms f7 8 jz a mL m
def ev (m:Z):Z:=hZ 4 2 kS m9 fy m
def ba (b:J (Z×J (Z×Z)×J (Z×Z)))(m:Z):Z:=hZ 3 5 kT b ln m
def mh (m:Z):Z:=ba (ek++el++en++eo++es) m
def kc (m:Z):Z:=aQ (eQ++eS++eU++eW++eX++eY++eZ++f3++f5++f4) m
lemma un:aQ eQ 12=177840:=by rfl
lemma uo:aQ eS 12=134000:=by rfl
lemma uq:aQ eU 12=512:=by rfl
lemma ur:aQ eW 12=36096:=by rfl
lemma ut:aQ eX 12=7600:=by rfl
lemma uu:aQ eY 12=126048:=by rfl
lemma uv:aQ eZ 12=37152:=by rfl
lemma uw:aQ f3 12=38976:=by rfl
lemma ux:aQ f4 12=158704:=by rfl
lemma uy:aQ f5 12=435456:=by rfl
lemma ud:aQ eQ 11=132928:=by rfl
lemma ue:aQ eS 11=89580:=by rfl
lemma uf:aQ eU 11=472:=by rfl
lemma ug:aQ eW 11=27464:=by rfl
lemma uh:aQ eX 11=6160:=by rfl
lemma ui:aQ eY 11=94960:=by rfl
lemma uj:aQ eZ 11=27480:=by rfl
lemma uk:aQ f3 11=29832:=by rfl
lemma ul:aQ f4 11=106900:=by rfl
lemma um:aQ f5 11=290048:=by rfl
lemma tC:ba ek 13=91520:=by rfl
lemma tD:ba el 13=219356:=by rfl
lemma tE:ba en 13=1160692:=by rfl
lemma tF:ba eo 13=42224:=by rfl
lemma tG:ba es 13=6928:=by rfl
lemma tx:ba ek 12=64800:=by rfl
lemma ty:ba el 12=171696:=by rfl
lemma tz:ba en 12=843000:=by rfl
lemma tA:ba eo 12=33392:=by rfl
lemma tB:ba es 12=6016:=by rfl
lemma rd:iJ (kf (eQ++eS++eU++eW++eX++eY++eZ++f3++f5++f4))=iJ ((lr++iN++iN).map fun(r,c,a,w)=>(r,c,gL a,w)):=by decide
lemma vz:gI ((dX 1 1++dX 1 2++dX 1 3++dX 2 1++dX 2 2++dX 3 1++dX 3 3).map fun a=>dQ (kn a))=lr.map (hW jz):=by rfl
lemma vA:gI ((dX 2 3).map fun a=>dQ (kn a))=iN.map (hW jz):=by rfl
lemma vB:gI ((dX 3 2).map fun a=>dQ (kn a))=iN.map (hW jz):=by rfl
lemma uR:ee [1,2] (fun a=>df a [1,2,3,4,5])=⟨0,16,144,541,1384,2871,5224,8689,13536⟩:=by rfl
lemma uS:df 3 [1,2,3]=⟨0,49,304,933,2104,3985,6744,10549,15568⟩:=by rfl
lemma uT:df 3 [4]=⟨0,0,60,360,1200,3000,6300,11760,20160⟩:=by rfl
lemma uU:df 3 [5]=g4:=by rfl
lemma uV:df 4 [1,2,3]=⟨0,0,120,616,1860,4344,8680,15600,25956⟩:=by rfl
lemma uW:df 4 [4]=g4:=by rfl
lemma uX:df 4 [5]=g4:=by rfl
lemma uY:df 5 [1,2,3]=⟨0,0,0,45,204,567,1248,2385,4140⟩:=by rfl
lemma uZ:df 5 [4,5]=g4:=by rfl
lemma tq:ba (ek++el) 11=175804:=by rfl
lemma tu:ba en 11=595412:=by rfl
lemma tv:ba eo 11=25840:=by rfl
lemma tw:ba es 11=5168:=by rfl
lemma u8:aQ (eQ++eS) 10=153568:=by rfl
lemma u9:aQ (eU++eW) 10=20768:=by rfl
lemma ua:aQ (eX++eY) 10=74320:=by rfl
lemma ub:aQ (eZ++f3++f5) 10=226128:=by rfl
lemma uc:aQ f4 10=68912:=by rfl
lemma tj:ba (ek++el) 10=127120:=by rfl
lemma tk:ba en 10=406792:=by rfl
lemma tm:ba eo 10=19472:=by rfl
lemma tp:ba es 10=4384:=by rfl
lemma uM:aQ (eQ++eS) 9=101708:=by rfl
lemma uN:aQ (eU++eW) 9=14960:=by rfl
lemma uO:aQ (eX++eY) 9=52696:=by rfl
lemma uP:aQ (eZ++f3++f5) 9=139680:=by rfl
lemma uQ:aQ f4 9=42052:=by rfl
lemma lj:ev 10=1059932/\ev 11=1537448/\ev 12=2161812/\ev 13=2960648:=⟨rfl,rfl,rfl,rfl⟩
lemma u4:ba (ek++el) 9=88860:=by rfl
lemma u5:ba en 9=266964:=by rfl
lemma u6:ba eo 9=14192:=by rfl
lemma u7:ba es 9=3664:=by rfl
lemma uJ:aQ (eQ++eS++eU) 8=64256:=by rfl
lemma uK:aQ (eW++eX++eY) 8=45712:=by rfl
lemma uL:aQ (eZ++f3++f5++f4) 8=104592:=by rfl
lemma lH:fs 10=2041096/\fs 11=2967860:=⟨rfl,rfl⟩
lemma li:ev 6=149868/\ev 7=268232/\ev 8=446948/\ev 9=704040:=⟨rfl,rfl,rfl,rfl⟩
lemma tX:ba (ek++el) 8=59536:=by rfl
lemma tY:ba en 8=166712:=by rfl
lemma tZ:ba eo 8=9904:=by rfl
lemma u3:ba es 8=3008:=by rfl
lemma uG:aQ (eQ++eS++eU) 7=37732:=by rfl
lemma uH:aQ (eW++eX++eY) 7=29304:=by rfl
lemma uI:aQ (eZ++f3++f5++f4) 7=55028:=by rfl
lemma lG:fs 8=855080/\fs 9=1351820:=⟨rfl,rfl⟩
lemma tO:ba (ek++el) 6=22224:=by rfl
lemma tP:ba en 6=52872:=by rfl
lemma tQ:ba eo 6=3920:=by rfl
lemma tS:ba es 6=1888:=by rfl
lemma tT:ba (ek++el) 7=37756:=by rfl
lemma tU:ba en 7=97780:=by rfl
lemma tV:ba eo 7=6512:=by rfl
lemma tW:ba es 7=2416:=by rfl
lemma uD:aQ (eQ++eS++eU) 6=20080:=by rfl
lemma uE:aQ (eW++eX++eY) 6=17344:=by rfl
lemma uF:aQ (eZ++f3++f5++f4) 6=25600:=by rfl
lemma jt:dl=fy.map cN:=by rfl
lemma pj:dl.filter (je 2)=mL.map cN:=by rw[jt,pN];exact al (pO cN) (by rfl)
lemma vh:dl.filter (je 3)=ln.map cN:=by rw[jt,pN];exact al (pO cN) (by rfl)
lemma vy:iO 2=pq.map (hW kT):=by rfl
lemma lh:ev 2=3396/\ev 3=12648/\ev 4=34100/\ev 5=76232:=⟨rfl,rfl,rfl,rfl⟩
lemma tJ:ba (ek++el++en) 4=15944:=by rfl
lemma tK:ba (eo++es) 4=1776:=by rfl
lemma tL:ba (ek++el++en) 5=37392:=by rfl
lemma tM:ba (eo++es) 5=3456:=by rfl
lemma uB:kc 4=10176:=by rfl
lemma uC:kc 5=28296:=by rfl
lemma lF:fs 5=142556/\fs 6=283400/\fs 7=510724:=⟨rfl,rfl,rfl⟩
lemma rS:j9 mG=56:=by rfl
lemma rT:j9 mH=33:=by rfl
lemma rU:j9 mI=46:=by rfl
lemma rV:j9 mJ=38:=by rfl
lemma rW:j9 mK=62:=by rfl
lemma tH:mh 2=1152:=by rfl
lemma tI:mh 3=6000:=by rfl
lemma uz:kc 2=176:=by rfl
lemma uA:kc 3=2400:=by rfl
lemma vx:iO 1=pp.map (hW kS):=by rfl
lemma mY:fs 2=4992/\fs 3=22088/\fs 4=62440:=⟨rfl,rfl,rfl⟩
end
end
end E0
namespace P0
@[simp] lemma oi:Y W=0:=rfl
@[simp] lemma iA:Y V=1:=rfl
lemma hG (b:U):Y b<=1:=by cases b<;>decide
lemma cW:(0:K 2).rev=1:=rfl
lemma cO:(1:K 2).rev=0:=rfl
lemma cF (x:K 2):x=0\/x=1:=by fin_cases x;{exact ai rfl};{exact ak rfl}
def hE {n:Z}(k s:Z)(x:K n->K n->U):Prop:=∀r c:Z,r+k<=n->c+k<=n->∑p∈aW.filter (fun p:K n×K n=>r<=p.1.1/\p.1.1 < r+k/\c<=p.2.1/\p.2.1 < c+k),Y (x p.1 p.2)=s
def dc {n:Z}(x:K n->K n->U):Prop:=∀p:K n×K n,∃q:K n×K n,Adj p q/\x q.1 q.2=x p.1 p.2
def dd (n:Z):Type:={x:K n->K n->U // hE (n-2) 5 x/\dc x}
noncomputable instance instFintypeValidGrid (n:Z):ae (dd n):=by
 unfold dd;classical
 infer_instance
lemma r6 {n:Z}(i:4<=n){p q:K n×K n}(a:Adj p q):∃r c:Z,r+(n-2)<=n/\c+(n-2)<=n/\r<=p.1.1/\p.1.1 < r+(n-2)/\c<=p.2.1/\p.2.1 < c+(n-2)/\r<=q.1.1/\q.1.1 < r+(n-2)/\c<=q.2.1/\q.2.1 < c+(n-2):=by refine⟨min (min p.1.1 q.1.1) 2,min (min p.2.1 q.2.1) 2,?_⟩;rcases a with⟨b,d|d⟩|⟨b,d|d⟩<;>have h:=p.1.2<;>have e:=p.2.2<;>have g:=q.1.2<;>have f:=q.2.2<;>have:p.1.1=q.1.1\/p.2.1=q.2.1:=(by first|exact ai (al aP b)|exact ak (al aP b));all_goals omega
lemma pJ {n:Z}(hn:4<=n){x:K n->K n->Z}(l:∀i j,IsSquare (x i j))(I:BlockSums (n-2) 5 x)(b:∀p:K n×K n,∃q,Adj p q/\x q.1 q.2=x p.1 p.2):∀i j,x i j<=1:=by intro i j;by_contra w;push Not at w;rcases l i j with⟨t,ht⟩;have h4:4<=x i j:=(by have T:2<=t:=(by by_contra z;push Not at z;interval_cases t<;>omega);nlinarith);obtain⟨q,a,g⟩:=b (i,j);have B:(i,j)≠q:=(by intro s;subst s;rcases a with⟨_,h|h⟩|⟨_,h|h⟩<;>omega);obtain⟨r,c,P,hc,L,m,o,E,y,F,A,v⟩:=r6 hn a;have d:=I r c P hc;let S:=aW.filter (fun p:K n×K n=>r<=p.1.1/\p.1.1 < r+(n-2)/\c<=p.2.1/\p.2.1 < c+(n-2));have R:(i,j)∈S:=(by simp[S,L,m,o,E]);have a0:q∈S:=(by simp[S,y,F,A,v]);have k:({(i,j),q}:ad (K n×K n)) ⊆ S:=(by intro u N;simp only[gR,gq]at N;rcases N with rfl|rfl<;>assumption);have e:=ij (f:=fun p:K n×K n=>x p.1 p.2) k;rw[jS B]at e;dsimp only at e g;change ∑p∈S,x p.1 p.2=5 at d;omega
lemma rO (b:U):decide (Y b=1)=b:=by cases b<;>rfl
lemma m8 {n:Z}(s:4<=n):a n=bV (dd n):=by
 unfold a;rw[<-Nat.card_eq_fintype_card];apply Nat.card_congr
 refine {
   toFun:=fun⟨x,g,e,b⟩=>
    ⟨fun i j=>decide (x i j=1),?_,?_⟩
   invFun:=fun⟨y,e,b⟩=>
    ⟨fun i j=>Y (y i j),?_,?_,?_⟩
   left_inv:=?_
   right_inv:=?_ }
 . intro r c t u;have l:=pJ s g e b;have k:=e r c t u;rw[<-k];apply ao rfl;intro p _;have v:=l p.1 p.2;dsimp only[Y];split_ifs with h;{exact(x8 h).symm};{have m:x p.1 p.2≠1:=x9 (dh.mpr h);omega}
 . intro p;obtain⟨q,d,f⟩:=b p;exact⟨q,d,by dsimp only;rw[f]⟩
 . intro i j;cases o:y i j;{exact⟨0,by simp[o]⟩};{exact⟨1,by simp[o]⟩}
 . exact e
 . intro p;obtain⟨q,d,f⟩:=b p;exact⟨q,d,by dsimp only;rw[f]⟩
 . intro⟨x,g,e,b⟩;apply b9;funext i j;have v:=pJ s g e b i j;dsimp only[Y];split_ifs with h;{exact(x8 h).symm};{have m:x i j≠1:=x9 (dh.mpr h);omega}
 . intro⟨y,_,_⟩;apply b9;funext i j;exact rO (y i j)
lemma qR:a 4=0:=by
 rw[m8 (by omega)];rw[jT];refine⟨fun⟨x,d,_⟩=>?_⟩;have h:=d 0 0 (by omega) (by omega)
 have c:∑p∈aW.filter (fun p:K 4×K 4=>0<=p.1.1/\p.1.1<0+(4-2)/\0<=p.2.1/\p.2.1<0+(4-2)),Y (x p.1 p.2) <=
   ∑_p∈aW.filter (fun p:K 4×K 4=>0<=p.1.1/\p.1.1<0+(4-2)/\0<=p.2.1/\p.2.1<0+(4-2)),1:=
  jU (fun p _=>hG _)
 rw[pP,smul_eq_mul,mul_one]at c;have b:(aW.filter (fun p:K 4×K 4=>0<=p.1.1/\p.1.1<0+(4-2)/\0<=p.2.1/\p.2.1<0+(4-2))).card=4:=(by decide);omega
abbrev aG (m:Z):=K m->K 2->U
abbrev aM (m:Z):=K m->K m->U
def bv (A:aZ):Z:=Y (A 0 0)+Y (A 0 1)+Y (A 1 0)+Y (A 1 1)
def dp (A:aZ)(r:K 2):Z:=Y (A r 0)+Y (A r 1)
def dm (A:aZ)(c:K 2):Z:=Y (A 0 c)+Y (A 1 c)
def am {m:Z}(S:aG m)(c:K 2):Z:=∑i:K m,Y (S i c)
def aw {m:Z}(S:aG m):Z:=am S 0+am S 1
def aS {m:Z}(C:aM m):Z:=∑i:K m,∑j:K m,Y (C i j)
lemma mR (A:aZ):bv A=0<->∀u v:K 2,A u v=W:=by constructor;{intro h u v;unfold bv at h;have e:A 0 0=W:=(by cases a:A 0 0<;>simp[a]at h ⊢);have b:A 0 1=W:=(by cases a:A 0 1<;>simp[a]at h ⊢);have d:A 1 0=W:=(by cases a:A 1 0<;>simp[a]at h ⊢);have c:A 1 1=W:=(by cases a:A 1 1<;>simp[a]at h ⊢);fin_cases u<;>fin_cases v;{exact e};{exact b};{exact d};{exact c}};{intro h;unfold bv;simp[h]}
lemma vP {A:aZ}{d c e b:K 2}(i:d≠e\/c≠b)(k:A d c=V)(l:A e b=V):2<=bv A:=by have j:bv A=∑p:K 2×K 2,Y (A p.1 p.2):=(by rw[ew];simp only[kt,bv];omega);rw[j];have g:(d,c)≠(e,b):=(by intro h;rcases i with h'|h';{exact h' (al ik h)};{exact h' (al jV h)});have a:=ij (f:=fun p:K 2×K 2=>Y (A p.1 p.2)) (ex {(d,c),(e,b)});rw[jS g,k,l]at a;exact a
def ax {m:Z}(c d a b:aZ)(L R T B:aG m)(C:aM m):K (m+4)->K (m+4)->U:=fun i j=>
 if hi:i.1<2 then
  if hj:j.1<2 then c ⟨i.1,hi⟩ ⟨j.1,hj⟩
  else if hj2:j.1 < m+2 then T ⟨j.1-2,by omega⟩ ⟨i.1,hi⟩
  else d ⟨i.1,hi⟩ ⟨m+3-j.1,by omega⟩
 else if hi2:i.1 < m+2 then
  if hj:j.1<2 then L ⟨i.1-2,by omega⟩ ⟨j.1,hj⟩
  else if hj2:j.1 < m+2 then C ⟨i.1-2,by omega⟩ ⟨j.1-2,by omega⟩
  else R ⟨i.1-2,by omega⟩ ⟨m+3-j.1,by omega⟩
 else
  if hj:j.1<2 then a ⟨m+3-i.1,by omega⟩ ⟨j.1,hj⟩
  else if hj2:j.1 < m+2 then B ⟨j.1-2,by omega⟩ ⟨m+3-i.1,by omega⟩
  else b ⟨m+3-i.1,by omega⟩ ⟨m+3-j.1,by omega⟩
def aT {m:Z}(x:K (m+4)->K (m+4)->U):(aZ×aZ×aZ×aZ)×(aG m×aG m×aG m×aG m)×aM m:=let d:aZ:=fun r c=>x ⟨r.1,by omega⟩ ⟨c.1,by omega⟩;let e:aZ:=fun r c=>x ⟨r.1,by omega⟩ ⟨m+3-c.1,by omega⟩;let a:aZ:=fun r c=>x ⟨m+3-r.1,by omega⟩ ⟨c.1,by omega⟩;let b:aZ:=fun r c=>x ⟨m+3-r.1,by omega⟩ ⟨m+3-c.1,by omega⟩;let L:aG m:=fun i c=>x ⟨i.1+2,by omega⟩ ⟨c.1,by omega⟩;let R:aG m:=fun i c=>x ⟨i.1+2,by omega⟩ ⟨m+3-c.1,by omega⟩;let T:aG m:=fun j r=>x ⟨r.1,by omega⟩ ⟨j.1+2,by omega⟩;let B:aG m:=fun j r=>x ⟨m+3-r.1,by omega⟩ ⟨j.1+2,by omega⟩;let C:aM m:=fun i j=>x ⟨i.1+2,by omega⟩ ⟨j.1+2,by omega⟩;((d,e,a,b),(L,R,T,B),C)
lemma fN {m:Z}(x:K (m+4)->K (m+4)->U):let b:=aT x;ax b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2
  b.2.1.1 b.2.1.2.1 b.2.1.2.2.1 b.2.1.2.2.2 b.2.2=x:=by
 funext i j;dsimp only[aT,ax];split_ifs with k h a c f g d e;all_goals exact cJ x (M (by first|rfl|(dsimp only;omega))) (M (by first|rfl|(dsimp only;omega)))
lemma ig {m:Z}(c d a b:aZ)(L R T B:aG m)(C:aM m):aT (ax c d a b L R T B C)=((c,d,a,b),(L,R,T,B),C):=by
 refine bP (bP ?_ (bP ?_ (bP ?_ ?_))) (bP (bP ?_ (bP ?_ (bP ?_ ?_))) ?_)
 all_goals
  funext u v;dsimp only[aT,ax];have f:=u.2;have e:=v.2;split_ifs<;>first|omega|exact cJ _ (M (by first|rfl|(dsimp only;omega))) (M (by first|rfl|(dsimp only;omega)))
def gZ {m:Z}(a d b e:aZ)(L R T B:aG m)(C:aM m):Prop:=(∀r c:K 2,Y (a r c)+Y (e r.rev c.rev)=Y (d r c.rev)+Y (b r.rev c))/\(∀r:K 2,am B r.rev+dp b r.rev=am T r+dp a r)/\(∀c:K 2,am R c.rev+dm d c.rev=am L c+dm a c)/\bv a+aw L+aw T+aS C=5
lemma kr {m:Z}(f:K (m+4)->Z):∑i:K (m+4),f i=(∑u:K 2,f ⟨u.1,by omega⟩)+(∑i:K m,f ⟨i.1+2,by omega⟩)+(∑u:K 2,f ⟨m+2+u.1,by omega⟩):=by
 have b:∑i:K (m+4),f i=(∑i:K (m+2),f ⟨i.1,by omega⟩)+(∑u:K 2,f ⟨m+2+u.1,by omega⟩):=by
  have a:=gr (finCongr (show m+4=(m+2)+2 by omega))
   f (fun k=>f ⟨k.1,by omega⟩) (fun _=>rfl)
  rw[a,wd];rfl
 rw[b];have c:∑i:K (m+2),f ⟨i.1,by omega⟩=(∑u:K 2,f ⟨u.1,by omega⟩)+(∑i:K m,f ⟨i.1+2,by omega⟩):=(by have a:=gr (finCongr (show m+2=2+m by omega)) (fun i:K (m+2)=>f ⟨i.1,by omega⟩) (fun k:K (2+m)=>f ⟨k.1,by omega⟩) (fun _=>rfl);rw[a,wd];congr 1;apply ao rfl;intro i _;congr 1;apply M;dsimp only[Fin.natAdd];omega);rw[c]
lemma gH {m:Z}(t s q o:aZ)(L R T B:aG m)(C:aM m)(r c:Z)(hr:r<=2)(hc:c<=2):∑p∈aW.filter (fun p:K (m+4)×K (m+4)=>r<=p.1.1/\p.1.1 < r+(m+2)/\c<=p.2.1/\p.2.1 < c+(m+2)),Y (ax t s q o L R T B C p.1 p.2)=(∑u:K 2,∑v:K 2,((if r<=u.1/\c<=v.1 then Y (t u v)else 0)+(if r<=u.1/\v.1 < c then Y (s u v.rev)else 0)+(if u.1 < r/\c<=v.1 then Y (q u.rev v)else 0)+(if u.1 < r/\v.1 < c then Y (o u.rev v.rev)else 0)))+(∑u:K 2,((if r<=u.1 then am T u else 0)+(if u.1 < r then am B u.rev else 0)))+(∑v:K 2,((if c<=v.1 then am L v else 0)+(if v.1 < c then am R v.rev else 0)))+aS C:=by
 let x:=ax t s q o L R T B C
 have n :
   ∑p∈aW.filter (fun p:K (m+4)×K (m+4)=>r<=p.1.1/\p.1.1 < r+(m+2)/\c<=p.2.1/\p.2.1 < c+(m+2)),Y (ax t s q o L R T B C p.1 p.2) =
   ∑i:K (m+4),∑j:K (m+4),if r<=i.1/\i.1 < r+(m+2)/\c<=j.1/\j.1 < c+(m+2)then Y (x i j)else 0:=by
  rw[we,ew]
 rw[n,kr];simp_rw[kr];have e:∀{P d:Prop}[Decidable P][Decidable d]{a b:U},(P<->d)->a=b->(if P then Y a else 0)=if d then Y b else 0:=fun {_ d} _ _ _ _ hp ha=>(by rw[ha];by_cases h:d;{rw[aN (hp.mpr h),aN h]};{rw[aJ (fun h'=>h (hp.mp h')),aJ h]});have y:∀u v:K 2,(if r<=u.1/\u.1 < r+(m+2)/\c<=v.1/\v.1 < c+(m+2)then Y (x ⟨u.1,by omega⟩ ⟨v.1,by omega⟩)else 0)=if r<=u.1/\c<=v.1 then Y (t u v)else 0:=fun u v=>(by have l:=u.2;have k:=v.2;exact e (by omega) (by simp only[x,ax,l,k,↓aE]));have hT:∀u:K 2,∀j:K m,(if r<=u.1/\u.1 < r+(m+2)/\c<=j.1+2/\j.1+2 < c+(m+2)then Y (x ⟨u.1,by omega⟩ ⟨j.1+2,by omega⟩)else 0)=if r<=u.1 then Y (T j u)else 0:=fun u j=>(by have l:=u.2;have hj:=j.2;exact e (by omega) (by simp only[x,ax,l,show ¬(j.1+2<2)by omega,show j.1+2 < m+2 by omega,↓aE];exact cJ T (M (by dsimp only;omega)) rfl));have F:∀u v:K 2,(if r<=u.1/\u.1 < r+(m+2)/\c<=m+2+v.1/\m+2+v.1 < c+(m+2)then Y (x ⟨u.1,by omega⟩ ⟨m+2+v.1,by omega⟩)else 0)=if r<=u.1/\v.1 < c then Y (s u v.rev)else 0:=fun u v=>(by have l:=u.2;have k:=v.2;exact e (by omega) (by simp only[x,ax,l,show ¬(m+2+v.1<2)by omega,show ¬(m+2+v.1 < m+2)by omega,↓aE];exact cJ s rfl (M (by dsimp only[cQ];omega))));have hL:∀i:K m,∀v:K 2,(if r<=i.1+2/\i.1+2 < r+(m+2)/\c<=v.1/\v.1 < c+(m+2)then Y (x ⟨i.1+2,by omega⟩ ⟨v.1,by omega⟩)else 0)=if c<=v.1 then Y (L i v)else 0:=fun i v=>(by have hi:=i.2;have k:=v.2;exact e (by omega) (by simp only[x,ax,show ¬(i.1+2<2)by omega,show i.1+2 < m+2 by omega,k,↓aE];exact cJ L (M (by dsimp only;omega)) rfl));have hC:∀i j:K m,(if r<=i.1+2/\i.1+2 < r+(m+2)/\c<=j.1+2/\j.1+2 < c+(m+2)then Y (x ⟨i.1+2,by omega⟩ ⟨j.1+2,by omega⟩)else 0)=Y (C i j):=fun i j=>(by have hi:=i.2;have hj:=j.2;rw[aN (by omega)];simp only[x,ax,show ¬(i.1+2<2)by omega,show i.1+2 < m+2 by omega,show ¬(j.1+2<2)by omega,show j.1+2 < m+2 by omega,↓aE];exact al Y (cJ C (M (by dsimp only;omega)) (M (by dsimp only;omega))));have hR:∀i:K m,∀v:K 2,(if r<=i.1+2/\i.1+2 < r+(m+2)/\c<=m+2+v.1/\m+2+v.1 < c+(m+2)then Y (x ⟨i.1+2,by omega⟩ ⟨m+2+v.1,by omega⟩)else 0)=if v.1 < c then Y (R i v.rev)else 0:=fun i v=>(by have hi:=i.2;have k:=v.2;exact e (by omega) (by simp only[x,ax,show ¬(i.1+2<2)by omega,show i.1+2 < m+2 by omega,show ¬(m+2+v.1<2)by omega,show ¬(m+2+v.1 < m+2)by omega,↓aE];exact cJ R (M (by dsimp only;omega)) (M (by dsimp only[cQ];omega))));have E:∀u v:K 2,(if r<=m+2+u.1/\m+2+u.1 < r+(m+2)/\c<=v.1/\v.1 < c+(m+2)then Y (x ⟨m+2+u.1,by omega⟩ ⟨v.1,by omega⟩)else 0)=if u.1 < r/\c<=v.1 then Y (q u.rev v)else 0:=fun u v=>(by have l:=u.2;have k:=v.2;exact e (by omega) (by simp only[x,ax,show ¬(m+2+u.1<2)by omega,show ¬(m+2+u.1 < m+2)by omega,k,↓aE];exact cJ q (M (by dsimp only[cQ];omega)) rfl));have hB:∀u:K 2,∀j:K m,(if r<=m+2+u.1/\m+2+u.1 < r+(m+2)/\c<=j.1+2/\j.1+2 < c+(m+2)then Y (x ⟨m+2+u.1,by omega⟩ ⟨j.1+2,by omega⟩)else 0)=if u.1 < r then Y (B j u.rev)else 0:=fun u j=>(by have l:=u.2;have hj:=j.2;exact e (by omega) (by simp only[x,ax,show ¬(m+2+u.1<2)by omega,show ¬(m+2+u.1 < m+2)by omega,show ¬(j.1+2<2)by omega,show j.1+2 < m+2 by omega,↓aE];exact cJ B (M (by dsimp only;omega)) (M (by dsimp only[cQ];omega))));have z:∀u v:K 2,(if r<=m+2+u.1/\m+2+u.1 < r+(m+2)/\c<=m+2+v.1/\m+2+v.1 < c+(m+2)then Y (x ⟨m+2+u.1,by omega⟩ ⟨m+2+v.1,by omega⟩)else 0)=if u.1 < r/\v.1 < c then Y (o u.rev v.rev)else 0:=fun u v=>(by have l:=u.2;have k:=v.2;exact e (by omega) (by simp only[x,ax,show ¬(m+2+u.1<2)by omega,show ¬(m+2+u.1 < m+2)by omega,show ¬(m+2+v.1<2)by omega,show ¬(m+2+v.1 < m+2)by omega,↓aE];exact cJ o (M (by dsimp only[cQ];omega)) (M (by dsimp only[cQ];omega))));simp_rw[y,hT,F,hL,hC,hR,E,hB,z]
 have g:∀(P:K 2->Prop)[DecidablePred P](S:aG m)(f:K 2->K 2),(∑u:K 2,∑j:K m,if P u then Y (S j (f u))else 0)=∑u:K 2,if P u then am S (f u)else 0:=fun P _ S f=>
  ao rfl fun u _=>by split_ifs<;>simp[am]
 have w:(∑i:K m,∑v:K 2,if c<=v.1 then Y (L i v)else 0)=∑v:K 2,if c<=v.1 then am L v else 0:=(by rw[dY];exact g _ L (fun u=>u));have N:(∑i:K m,∑v:K 2,if v.1 < c then Y (R i v.rev)else 0)=∑v:K 2,if v.1 < c then am R v.rev else 0:=(by rw[dY];exact g _ R cQ);have I:=g (fun u=>r<=u.1) T (fun u=>u);have A:=g (fun u=>u.1 < r) B cQ;simp only[iP];rw[w,N,I,A];unfold aS;omega
lemma gG {m:Z}(d f e b:aZ)(L R T B:aG m)(C:aM m):hE (m+2) 5 (ax d f e b L R T B C)<->gZ d f e b L R T B C:=by constructor;{intro a;have q:=a 0 0 (by omega) (by omega);rw[gH d f e b L R T B C 0 0 (by omega) (by omega)]at q;have k:=a 0 1 (by omega) (by omega);rw[gH d f e b L R T B C 0 1 (by omega) (by omega)]at k;have o:=a 0 2 (by omega) (by omega);rw[gH d f e b L R T B C 0 2 (by omega) (by omega)]at o;have p:=a 1 0 (by omega) (by omega);rw[gH d f e b L R T B C 1 0 (by omega) (by omega)]at p;have h:=a 1 1 (by omega) (by omega);rw[gH d f e b L R T B C 1 1 (by omega) (by omega)]at h;have j:=a 1 2 (by omega) (by omega);rw[gH d f e b L R T B C 1 2 (by omega) (by omega)]at j;have i:=a 2 0 (by omega) (by omega);rw[gH d f e b L R T B C 2 0 (by omega) (by omega)]at i;have l:=a 2 1 (by omega) (by omega);rw[gH d f e b L R T B C 2 1 (by omega) (by omega)]at l;have n:=a 2 2 (by omega) (by omega);rw[gH d f e b L R T B C 2 2 (by omega) (by omega)]at n;simp only[kt,iQ,il,cW,cO]at q k o p h j i l n;norm_num at q k o p h j i l n;refine⟨?_,?_,?_,?_⟩;{intro r c;rcases cF r with rfl|rfl<;>rcases cF c with rfl|rfl;{simp only[cW];omega};{simp only[cW,cO];omega};{simp only[cW,cO];omega};{simp only[cO];omega}};{intro r;rcases cF r with rfl|rfl;{simp only[cW,dp];omega};{simp only[cO,dp];omega}};{intro c;rcases cF c with rfl|rfl;{simp only[cW,dm];omega};{simp only[cO,dm];omega}};{unfold bv aw;omega}};{rintro⟨g,I,N,t⟩ r c S P;have F:r<=2:=(by omega);have x:c<=2:=(by omega);rw[gH d f e b L R T B C r c F x];have v:=g 0 0;have w:=g 0 1;have s:=g 1 0;have u:=g 1 1;have A:=I 0;have y:=I 1;have E:=N 0;have z:=N 1;simp only[cW,cO,dp,dm]at v w s u A y E z;unfold bv aw at t;interval_cases r<;>interval_cases c<;>simp only[kt,iQ,il,cW,cO]<;>norm_num<;>omega}
lemma gK {n:Z}{x:K n->K n->U}(h:dc x):dc (fun i j=>x i j.rev):=by intro p;obtain⟨q,a,d⟩:=h (p.1,p.2.rev);refine⟨(q.1,q.2.rev),?_,by simpa only[iS]using d⟩;rcases a with⟨c,b|b⟩|⟨c,b|b⟩;{left;refine⟨c,?_⟩;dsimp only[cQ]at b ⊢;have:=p.2.2;have:=q.2.2;omega};{left;refine⟨c,?_⟩;dsimp only[cQ]at b ⊢;have:=p.2.2;have:=q.2.2;omega};{right;exact⟨by simpa[iS]using(al cQ c),ai b⟩};{right;exact⟨by simpa[iS]using(al cQ c),ak b⟩}
lemma jC {n:Z}{x:K n->K n->U}(h:dc x):dc (fun i j=>x i.rev j):=by intro p;obtain⟨q,a,d⟩:=h (p.1.rev,p.2);refine⟨(q.1.rev,q.2),?_,by simpa only[iS]using d⟩;rcases a with⟨c,b|b⟩|⟨c,b|b⟩;{left;exact⟨by simpa[iS]using(al cQ c),ai b⟩};{left;exact⟨by simpa[iS]using(al cQ c),ak b⟩};{right;refine⟨c,?_⟩;dsimp only[cQ]at b ⊢;have:=p.1.2;have:=q.1.2;omega};{right;refine⟨c,?_⟩;dsimp only[cQ]at b ⊢;have:=p.1.2;have:=q.1.2;omega}
lemma l4 {n:Z}{x:K n->K n->U}(h:dc x):dc (fun i j=>x j i):=by intro p;obtain⟨q,a,b⟩:=h (p.2,p.1);refine⟨(q.2,q.1),?_,b⟩;rcases a with c|d;{exact ak c};{exact ai d}
lemma fv {m:Z}(d b a c:aZ)(L R T B:aG m)(C:aM m):(fun i j=>ax d b a c L R T B C i j.rev)=ax b d c a R L (fun j=>T j.rev) (fun j=>B j.rev) (fun i j=>C i j.rev):=by funext i j;dsimp only[ax,cQ];have f:=i.2;have e:=j.2;split_ifs<;>first|omega|exact cJ _ (M (by first|rfl|(dsimp only;omega))) (M (by first|rfl|(dsimp only;omega)))
lemma iK {m:Z}(d b a c:aZ)(L R T B:aG m)(C:aM m):(fun i j=>ax d b a c L R T B C i.rev j)=ax a c d b (fun i=>L i.rev) (fun i=>R i.rev) B T (fun i j=>C i.rev j):=by funext i j;dsimp only[ax,cQ];have f:=i.2;have e:=j.2;split_ifs<;>first|omega|exact cJ _ (M (by first|rfl|(dsimp only;omega))) (M (by first|rfl|(dsimp only;omega)))
lemma kl {m:Z}(e b a d:aZ)(L R T B:aG m)(C:aM m):(fun i j=>ax e b a d L R T B C j i)=ax (fun r c=>e c r) (fun r c=>a c r) (fun r c=>b c r) (fun r c=>d c r) T B L R (fun i j=>C j i):=by funext i j;dsimp only[ax];have g:=i.2;have f:=j.2;split_ifs<;>first|omega|rfl
lemma oz {m:Z}{p q k o:aZ}{L R T B:aG m}{C:aM m}(r:gZ p q k o L R T B C):bv p+aw L+aw T+aS C=5/\bv q+aw R+aw T+aS C=5/\bv k+aw L+aw B+aS C=5/\bv o+aw R+aw B+aS C=5:=by rcases r with⟨a,n,l,f⟩;have b:=a 0 0;have c:=a 0 1;have e:=a 1 0;have d:=a 1 1;have i:=n 0;have h:=n 1;have j:=l 0;have g:=l 1;simp only[cW,cO,dp,dm]at b c e d i h j g;unfold bv aw at f ⊢;omega
lemma kQ {m:Z}(hm:1<=m){n TR BL BR:aZ}{L R T B:aG m}{C:aM m}(o:dc (ax n TR BL BR L R T B C))(j:bv n=1)(S:aw L=0)(N:aw T=0):False:=by let x:=ax n TR BL BR L R T B C;have a0:∃u v:K 2,n u v=V:=(by by_contra p;push Not at p;have E:=(mR n).mpr (fun u v=>dh.mpr (p u v));omega);rcases a0 with⟨u,v,w⟩;have t:x ⟨u.1,by omega⟩ ⟨v.1,by omega⟩=V:=(by simp only[x,ax,u.2,v.2,↓aE];exact w);obtain⟨q,c,e⟩:=o (⟨u.1,by omega⟩,⟨v.1,by omega⟩);change x q.1 q.2=x ⟨u.1,by omega⟩ ⟨v.1,by omega⟩at e;rw[t]at e;have A:q.1.1<3:=(by rcases c with⟨h1',_⟩|⟨_,h2'|h2'⟩;{have:=al aP h1';dsimp only at this;omega};{dsimp only at h2';omega};{dsimp only at h2';omega});have F:q.2.1<3:=(by rcases c with⟨_,h2'|h2'⟩|⟨h1',_⟩;{dsimp only at h2';omega};{dsimp only at h2';omega};{have:=al aP h1';dsimp only at this;omega});have l:¬(2<=q.1.1/\2<=q.2.1):=(by rcases c with⟨h1',_⟩|⟨h1',_⟩;{have:=al aP h1';dsimp only at this;omega};{have:=al aP h1';dsimp only at this;omega});by_cases b:q.1.1<2;{by_cases a:q.2.1<2;{have y:n ⟨q.1.1,b⟩ ⟨q.2.1,a⟩=V:=(by simpa only[x,ax,b,a,↓aE]using e);have s:u≠⟨q.1.1,b⟩\/v≠⟨q.2.1,a⟩:=(by rcases c with⟨_,h2'|h2'⟩|⟨_,h2'|h2'⟩<;>dsimp only at h2';{right;intro g;have hv':=al aP g;dsimp only at hv';omega};{right;intro g;have hv':=al aP g;dsimp only at hv';omega};{left;intro g;have hu':=al aP g;dsimp only at hu';omega};{left;intro g;have hu':=al aP g;dsimp only at hu';omega});have a2:=vP s w y;omega};{have I:T ⟨q.2.1-2,by omega⟩ ⟨q.1.1,b⟩=V:=(by have z:q.2.1 < m+2:=(by omega);simpa only[x,ax,b,a,z,↓aE]using e);have d:1<=am T ⟨q.1.1,b⟩:=(by unfold am;have k:=gu (f:=fun i:K m=>Y (T i ⟨q.1.1,b⟩)) (fun _ _=>cw _) (aU ⟨q.2.1-2,by omega⟩);rw[I]at k;exact k);unfold aw at N;have:q.1.1=0\/q.1.1=1:=(by omega);rcases this with E|h1';{have:(⟨q.1.1,b⟩:K 2)=0:=M E;rw[this]at d;omega};{have:(⟨q.1.1,b⟩:K 2)=1:=M h1';rw[this]at d;omega}}};{have a:q.2.1<2:=(by omega);have r:q.1.1 < m+2:=(by omega);have a1:L ⟨q.1.1-2,by omega⟩ ⟨q.2.1,a⟩=V:=(by simpa only[x,ax,b,r,a,↓aE]using e);have d:1<=am L ⟨q.2.1,a⟩:=(by unfold am;have k:=gu (f:=fun i:K m=>Y (L i ⟨q.2.1,a⟩)) (fun _ _=>cw _) (aU ⟨q.1.1-2,by omega⟩);rw[a1]at k;exact k);unfold aw at S;have:q.2.1=0\/q.2.1=1:=(by omega);rcases this with E|h1';{have:(⟨q.2.1,a⟩:K 2)=0:=M E;rw[this]at d;omega};{have:(⟨q.2.1,a⟩:K 2)=1:=M h1';rw[this]at d;omega}}
lemma lw {m:Z}{w TR y BR:aZ}{L R T B:aG m}{C:aM m}(o:dc (ax w TR y BR L R T B C))(s:bv w=0)(r:bv y=0)(N:aw L=1)(S:am L 0=1):False:=by let x:=ax w TR y BR L R T B C;have a1:am L 1=0:=(by unfold aw at N;omega);have I:∃i:K m,L i 0=V:=(by by_contra p;push Not at p;have h0:am L 0=0:=(by unfold am;apply aX;intro i _;rw[dh.mpr (p i)];rfl);omega);rcases I with⟨i,hi⟩;have F:x ⟨i.1+2,by omega⟩ ⟨0,by omega⟩=V:=(by simp only[x,ax];have P:¬(i.1+2<2):=(by omega);have h:i.1+2 < m+2:=(by omega);have h3:(0:Z)<2:=(by omega);simp only[P,h,h3,↓aE];rw[<-hi];exact cJ L (M (by dsimp only;omega)) (M rfl));obtain⟨q,e,d⟩:=o (⟨i.1+2,by omega⟩,⟨0,by omega⟩);change x q.1 q.2=x ⟨i.1+2,by omega⟩ ⟨0,by omega⟩at d;rw[F]at d;have a:q.2.1<2:=(by rcases e with⟨_,h2'|h2'⟩|⟨h1',_⟩;{dsimp only at h2';omega};{dsimp only at h2';omega};{have:=al aP h1';dsimp only at this;omega});by_cases c:q.1.1<2;{have n:w ⟨q.1.1,c⟩ ⟨q.2.1,a⟩=V:=(by simpa only[x,ax,c,a,↓aE]using d);have b:=(mR w).mp s ⟨q.1.1,c⟩ ⟨q.2.1,a⟩;rw[b]at n;exact bC n};{by_cases a2:q.1.1 < m+2;{have z:L ⟨q.1.1-2,by omega⟩ ⟨q.2.1,a⟩=V:=(by simpa only[x,ax,c,a2,a,↓aE]using d);by_cases a0:q.2.1=0;{let j:K m:=⟨q.1.1-2,by omega⟩;have E:j≠i:=(by intro A;have hv:q.1.1-2=i.1:=al aP A;rcases e with⟨_,h2'|h2'⟩|⟨_,h2'|h2'⟩<;>dsimp only at h2'<;>omega);have t:L j 0=V:=(by rw[<-z];exact cJ L rfl (M (by dsimp only;omega)));have v:({i,j}:ad (K m)) ⊆ aW:=ex _;have g:=ij (f:=fun k:K m=>Y (L k 0)) v;rw[jS E.symm,hi,t,iA]at g;change 1+1<=am L 0 at g;omega};{have u:L ⟨q.1.1-2,by omega⟩ 1=V:=(by rw[<-z];exact cJ L rfl (M (by dsimp only;omega)));have g:=gu (f:=fun k:K m=>Y (L k 1)) (fun _ _=>cw _) (aU ⟨q.1.1-2,by omega⟩);rw[u,iA]at g;change 1<=am L 1 at g;omega}};{have l:y ⟨m+3-q.1.1,by omega⟩ ⟨q.2.1,a⟩=V:=(by simpa only[x,ax,c,a2,a,↓aE]using d);have b:=(mR y).mp r ⟨m+3-q.1.1,by omega⟩ ⟨q.2.1,a⟩;rw[b]at l;exact bC l}}
lemma lA {m:Z}(S:aG m):aw (fun i=>S i.rev)=aw S:=by unfold aw am;congr 1<;>exact gr (wf cQ Fin.rev_involutive.bijective) _ _ (fun _=>rfl)
lemma vN {m:Z}(w:1<=m){x z y I:aZ}{L R T B:aG m}{C:aM m}(hb:gZ x z y I L R T B C)(d:dc (ax x z y I L R T B C)):aS C≠4:=by intro a6;have h4:=oz hb;have j:bv x=0:=(by by_contra o;exact kQ w d (by omega) (by omega) (by omega));have l:bv z=0:=(by by_contra o;have a:=gK d;rw[fv]at a;exact kQ w a (by omega) (by omega) (by rw[lA];omega));have h:bv y=0:=(by by_contra o;have i:=jC d;rw[iK]at i;exact kQ w i (by omega) (by rw[lA];omega) (by omega));have n:bv I=0:=(by by_contra o;have a:=gK d;rw[fv]at a;have g:=jC a;rw[iK]at g;exact kQ w g (by omega) (by rw[lA];omega) (by rw[lA];omega));have k:∀A:aZ,bv A=0->dp A 0=0/\dp A 1=0/\dm A 0=0/\dm A 1=0:=(by intro A hA;unfold bv dp dm at *;omega);have a2:=k x j;have a3:=k z l;have a1:=k y h;rcases hb with⟨_,hv,hh,_⟩;have S:=hv 0;have F:=hv 1;have a0:=hh 0;have N:=hh 1;simp only[cW,cO]at S F a0 N;by_cases t:aw L=1;{have P:aw R=1:=(by omega);by_cases p:am L 0=1;{exact lw d j h t p};{have a4:am L 1=1:=(by unfold aw at t;omega);have q:am R 0=1:=(by omega);have a:=gK d;rw[fv]at a;exact lw a l n P q}};{have s:aw T=1:=(by omega);have E:aw B=1:=(by omega);have e:=l4 d;rw[kl]at e;have b:∀A:aZ,bv (fun r c=>A c r)=bv A:=(by intro A;unfold bv;dsimp only;omega);by_cases u:am T 0=1;{exact lw e (by rw[b];exact j) (by rw[b];exact l) s u};{have a5:am T 1=1:=(by unfold aw at s;omega);have v:am B 0=1:=(by omega);have f:=gK e;rw[fv]at f;exact lw f (by rw[b];exact h) (by rw[b];exact n) E v}}
end P0
namespace C0
variable {v:Type*} [DecidableEq v]
inductive c9 (z₀:v):J v->Prop
 | nil:c9 z₀ []
 | single (x:v):c9 z₀ [x]
 | cons_cons (x y:v) (xs:J v) (h:¬(x=z₀/\y=z₀)) (ht:c9 z₀ (y::xs)):
  c9 z₀ (x::y::xs)
def aA (a:v):J v->J v×J Z
 | []=>([],[]) | [x]=>if x=a then([a],[1])else([x],[])
 | x::y::c=>
  let(sk,ls):=aA a (y::c)
  if x=a then
   if y=a then
    match ls with
    | k::b=>(sk,(k+1)::b) | []=>(sk,[1])
   else(a::sk,1::ls)
  else(x::sk,ls)
def bU (a:v):J v->J Z->J v
 | [],_=>[]
 | x::c,b=>
  if x=a then
   match b with
   | []=>[] | k::d=>bw k a++bU a c d
  else
   x::bU a c b
def bE (a:v)(l:J v):Z:=l.length-l.count a
lemma jH (a:v)(b:J v):bE a (a::b)=bE a b:=by unfold bE;simp only[bx,iT];omega
lemma jG (a x:v)(b:J v)(d:x≠a):bE a (x::b)=bE a b+1:=by unfold bE;rw[bx,gS d];have c:b.count a<=b.length:=wg;omega
lemma mf (a:v)(y:v)(g:J v)(j:y=a):∃l k c,aA a (y::g)=(a::l,k::c)/\1<=k:=by induction g generalizing y with | nil=>subst y;exact⟨[],1,[],by simp[aA],c8⟩ | cons w f h=>subst y;dsimp only[aA];by_cases e:w=a;{obtain⟨l,k,c,b,i⟩:=h w e;rw[b];simp only[↓ag,e];exact⟨l,k+1,c,rfl,by omega⟩};{simp only[↓ag,e];exact⟨(aA a (w::f)).1,1,(aA a (w::f)).2,rfl,c8⟩}
lemma rE (a:v)(y:v)(b:J v)(c:y≠a):∃e,(aA a (y::b)).1=y::e:=by cases b with | nil=>exact⟨[],by simp[aA,c]⟩ | cons w d=>exact⟨(aA a (w::d)).1,by simp[aA,c]⟩
lemma mg (a:v):∀l:J v,c9 a (aA a l).1
 | []=>c9.nil
 | [x]=>by
  dsimp only[aA]
  split_ifs<;>exact c9.single _
 | x::y::g=>by
  have b:=mg a (y::g)
  dsimp only[aA]
  by_cases e:x=a
  . by_cases c:y=a
    . obtain⟨sk',k,n,d,_⟩:=mf a y g c
      rw[d]at b ⊢
      simp only[e,c,↓ag]
      exact b
    . obtain⟨sk',j⟩:=rE a y g c
      simp only[e,c,↓ag]
      rw[j]at b ⊢
      exact c9.cons_cons a y sk' (fun⟨_,h⟩=>c h) b
  . cases i:aA a (y::g)with
    | mk f o=>
      rw[i]at b
      simp only[e,↓ag]
      cases f with
      | nil=>exact c9.single x | cons u m=>exact c9.cons_cons x u m (fun⟨h,_⟩=>e h) b
lemma eu (a:v):∀l:J v,(aA a l).2.length=(aA a l).1.count a/\(∀k∈(aA a l).2,1<=k)/\(aA a l).2.sum+bE a (aA a l).1=l.length/\bE a (aA a l).1=bE a l:=by intro l;induction l with | nil=>simp[aA,bE] | cons x m j=>{cases m with | nil=>dsimp only[aA];by_cases e:x=a;{subst x;simp[bE]};{simp only[e,↓ag,lI,ku,eN,lJ,IsEmpty.forall_iff,implies_true,bZ,nz];refine⟨by rw[gS e,mZ],?_⟩;rw[jG a x [] e];rfl} | cons y n=>{rcases j with⟨d,c,f,b⟩;dsimp only[aA];by_cases e:x=a;{subst x;by_cases i:y=a;{obtain⟨sk',k,o,h,q⟩:=mf a y n i;rw[h]at d c f b ⊢;simp only[i,↓ag];refine⟨by simpa using d,?_,?_,?_⟩;{intro u g;rcases eL.mp g with rfl|g;{omega};{exact c u (cx k g)}};{simp only[dx,bx]at f ⊢;omega};{subst y;dsimp only at b;rw[jH]at b ⊢;rw[jH,b]}};{simp only[i,↓ag];refine⟨?_,?_,?_,?_⟩;{simp only[bx,iT];omega};{intro u g;rcases eL.mp g with rfl|g;{exact c8};{exact c u g}};{rw[dx,jH,bx];omega};{rw[jH,jH,b]}}};{simp only[e,↓ag];refine⟨?_,c,?_,?_⟩;{rw[gS e];exact d};{rw[jG a x _ e,bx];omega};{rw[jG a x _ e,jG a x _ e,b]}}}}
lemma kg (a:v):∀l:J v,bU a (aA a l).1 (aA a l).2=l:=by intro l;induction l with | nil=>rfl | cons x g c=>{cases g with | nil=>dsimp only[aA];by_cases b:x=a;{subst x;simp[bU]};{simp[b,bU]} | cons y f=>dsimp only[aA];by_cases b:x=a;{by_cases e:y=a;{obtain⟨sk',k,h,d,_⟩:=mf a y f e;rw[d]at c ⊢;simp only[b,e,↓ag,bU]at c ⊢;rw[iU,ei,c]};{simp only[b,e,↓ag,bU];rw[iV,fQ,c]}};{simp only[b,↓ag,bU];rw[c]}}
lemma rG (a:v)(k:Z)(i:1<=k)(t:J v)(f:∀y e,t=y::e->y≠a):aA a (bw k a++t)=(a::(aA a t).1,k::(aA a t).2):=by induction k with | zero=>omega | succ n g=>{cases n with | zero=>{change aA a (a::t)=(a::(aA a t).1,1::(aA a t).2);cases t with | nil=>simp[aA] | cons y e=>have h:y≠a:=f y e rfl;simp[aA,h]} | succ m=>have d:=g (by omega);have c:bw (m+2) a++t=a::a::(bw m a++t):=rfl;rw[c];dsimp only[aA];have b:a::(bw m a++t)=bw (m+1) a++t:=rfl;rw[b,d];simp}
lemma jy (a:v):∀(r:J v)(n:J Z),c9 a r->n.length=r.count a->(∀k∈n,1<=k)->aA a (bU a r n)=(r,n):=by intro r n p b f;induction r generalizing n with | nil=>simp only[mZ,wh]at b;subst b;rfl | cons x o E=>by_cases w:x=a;{subst x;cases n with | nil=>simp at b | cons k s=>have F:1<=k:=f k (cy ..);have g:∀u∈s,1<=u:=fun u z=>f u (cx k z);have l:s.length=o.count a:=(by simp only[bx,iT]at b;omega);have c:c9 a o:=(by cases p with | single=>exact c9.nil | cons_cons _ _ _ _ A=>exact A);have e:∀y B,bU a o s=y::B->y≠a:=(by intro y B q;cases o with | nil=>simp[bU]at q | cons u I=>have z:u≠a:=(by cases p with | cons_cons _ _ _ h _=>exact fun h'=>h ⟨rfl,h'⟩);simp only[bU,z,↓ag]at q;exact(List.cons.inj q).1 ▸ z);dsimp only[bU];simp only[↓ag];rw[rG a k F (bU a o s) e];rw[E s c l g]};{have c:c9 a o:=(by cases p with | single=>exact c9.nil | cons_cons _ _ _ _ A=>exact A);have j:n.length=o.count a:=(by rw[gS w]at b;exact b);dsimp only[bU];simp only[w,↓ag];have d:=E n c j f;cases t:bU a o n with | nil=>rw[t]at d;simp only[aA]at d;have i:o=[]:=(Prod.mk.inj d).1.symm;have m:n=[]:=(Prod.mk.inj d).2.symm;subst i;subst m;simp[aA,w] | cons y B=>rw[t]at d;dsimp only[aA];rw[d];simp[w]}
def fq (z t:Z):Z:=
 if z=0 then(if t=0 then 1 else 0)
 else if t < z then 0 else cC (t-1) (z-1)
def j5 (z t:Z):Type:={ls:J Z // ls.length=z/\(∀k∈ls,1<=k)/\ls.sum=t}
def vc (z t:Z):j5 z t ≃ {f:K z->K (t+1) // (∀i,1<=(f i).1)/\∑i:K z,(f i).1=t}where
 toFun:=fun⟨d,a,b,c⟩=>
  ⟨fun i=>⟨d[i.1]'(by omega),by
   have e:d[i.1]'(by omega)∈d:=bK _
   have h:d[i.1]'(by omega)<=d.sum:=List.le_sum_of_mem e
   omega⟩,fun i=>b _ (bK _),by
    have l:∑i:K z,d[i.1]'(by omega)=d.sum:=by
     subst a;simp[Fin.sum_univ_getElem]
    exact l.trans c⟩
 invFun:=fun⟨f,b,c⟩=>
  ⟨cl (fun i:K z=>(f i).1),ds,by intro k g;rw[lK]at g;rcases g with⟨i,rfl⟩;exact b i,by rw[kv];exact c⟩
 left_inv:=fun⟨d,a,_,_⟩=>(by apply b9;apply ej (by simp[a]);intro i m j;simp)
 right_inv:=fun⟨f,_,_⟩=>(by apply b9;funext i;apply M;simp)
noncomputable instance instFintypePosComp (z t:Z):ae (j5 z t):=jW _ (vc z t).symm
lemma lC (z t:Z):∑k∈be (t+1),cC (k+z) z=cC (t+z+1) (z+1):=by induction t with | zero=>simp | succ n b=>rw[fS,b];have a:n+1+z=n+z+1:=(by omega);rw[a,pQ (n+z+1) z,n5]
lemma rr (z t:Z):bV (j5 z t)=fq z t:=by
 induction z generalizing t with
 | zero=>unfold fq;simp only[↓ag];by_cases l:t=0;{subst l;rw[aN rfl];rw[pS];refine⟨⟨[],rfl,by simp,rfl⟩,fun⟨i,d,_,_⟩=>b9 (fU d)⟩};{rw[aJ l];rw[jT];refine⟨fun⟨i,d,_,e⟩=>l (by rw[fU d]at e;exact e.symm)⟩}
 | succ z r=>
  cases z with
  | zero=>unfold fq;simp only[wi,one_ne_zero,kE,↓ag,dL,pU];by_cases l:t<1;{rw[aN l,jT];refine⟨fun⟨i,d,b,e⟩=>?_⟩;cases i with | nil=>simp at d | cons a c=>have p:=b a (cy ..);simp only[dx]at e;omega};{rw[aJ l,pS];refine⟨⟨[t],rfl,by simp;omega,by simp⟩,fun⟨i,d,_,e⟩=>?_⟩;cases i with | nil=>simp at d | cons a c=>simp only[bx,Nat.add_right_cancel_iff,wh]at d;subst d;simp only[dx,ku,aY]at e;exact b9 (by simp[e])}
  | succ z'=>
   have o:j5 (z'+2) t ≃ Σ k:K t,j5 (z'+1) (t-(k.1+1)):=
    {
     toFun:=fun⟨i,d,b,e⟩=>
      match i,d,b,e with
      | a::c,d,b,e=>
        have p:1<=a:=b a (cy ..);have hs':a+c.sum=t:=by simpa using e
        ⟨⟨a-1,by omega⟩,⟨c,by simpa using d,fun u n=>b u (cx a n),by dsimp only;omega⟩⟩
     invFun:=fun⟨k,⟨c,d,b,e⟩⟩=>
      ⟨(k.1+1)::c,by simp[d],by
         intro u n;rcases eL.mp n with rfl|n;{omega}
         . exact b u n,
       by simp only[dx];have:=k.2;omega⟩
     left_inv:=fun⟨i,d,b,e⟩=>(by cases i with | nil=>simp at d | cons a c=>have p:=b a (cy ..);apply b9;dsimp only;congr 1;omega)
     right_inv:=fun⟨k,⟨c,d,b,e⟩⟩=>by
      ext;{dsimp only;omega}
      . dsimp only;simp }
   rw[ey o,gv];simp_rw[r];unfold fq;simp only[wi,one_ne_zero,kE,↓ag,show z'+1≠0 by omega,dL];by_cases l:t < z'+2;{rw[aN l];apply aX;intro k _;rw[aN (by omega)]};{rw[aJ l];have f:∑k:K t,(if t-(k.1+1) < z'+1 then 0 else(t-(k.1+1)-1).choose z')=∑j∈be (t-(z'+2)+1),(j+z').choose z':=(by rw[gw (fun k=>if t-(k+1) < z'+1 then 0 else(t-(k+1)-1).choose z') t];have g:t=(t-(z'+2)+1)+(z'+1):=(by omega);have h:be t=be ((t-(z'+2)+1)+(z'+1)):=(by rw[<-g]);rw[h,im];have m:∑x∈be (z'+1),(if t-(t-(z'+2)+1+x+1) < z'+1 then 0 else(t-(t-(z'+2)+1+x+1)-1).choose z')=0:=(by apply aX;intro x _;rw[aN (by omega)]);rw[m,aY];rw[<-Finset.sum_range_reflect (fun j=>(j+z').choose z') (t-(z'+2)+1)];apply ao rfl;intro k q;rw[d6]at q;rw[aJ (by omega)];congr 1;omega);rw[f,lC];congr 1;omega}
noncomputable def kP (a d:Z):ab aa:=(∏ i∈be d,(cm-bD ((a+1+i:Z):aa)))*bD ((d.factorial:aa)⁻¹)
lemma rD (a d:Z):(kP a d).natDegree<=d:=by
 unfold kP
 calc ((∏ i∈be d,(cm-bD ((a+1+i:Z):aa)))*bD ((d.factorial:aa)⁻¹)).natDegree
   <=(∏ i∈be d,(cm-bD ((a+1+i:Z):aa))).natDegree+(bD ((d.factorial:aa)⁻¹)).natDegree:=io
   _ <= (∑i∈be d,(cm-bD ((a+1+i:Z):aa)).natDegree)+0:=by gcongr;{exact Polynomial.natDegree_prod_le _ _};{simp}
   _ <= (∑_i∈be d,1)+0:=by
     gcongr with i _
     exact Polynomial.natDegree_X_sub_C_le _
   _ = d:=by simp
lemma ve (n d:Z)(h:d<=n):(∏ i∈be d,((n:aa)-(i:aa)))=((n.descFactorial d:Z):aa):=by
 induction d with
 | zero=>simp
 | succ k a=>
  rw[Finset.prod_range_succ,a (by omega),Nat.descFactorial_succ]
  push_cast
  have:((n-k:Z):aa)=(n:aa)-(k:aa):=lL (by omega);rw[this,nA]
lemma oy (a z:Z):∃P:ab aa,P.natDegree<=z-1/\∀m:Z,a+1<=m->(fq z (m-a):aa)=P.eval (m:aa):=by
 by_cases k:z=0;{subst k;refine⟨0,by simp,fun m l=>?_⟩;unfold fq;simp[show m-a≠0 by omega]}
 . refine⟨kP a (z-1),rD a (z-1),fun m l=>?_⟩;unfold fq kP;simp only[k,↓ag,lM,Polynomial.eval_prod,pV,n6,n7];by_cases e:m-a < z;{rw[aN e];have d:m-(a+1)∈be (z-1):=(by rw[d6];omega);have c:∏ i∈be (z-1),((m:aa)-((a+1+i:Z):aa))=0:=(by apply Finset.prod_eq_zero d;have g:a+1+(m-(a+1))=m:=(by omega);rw[g,sub_self]);rw[c,eB,Nat.cast_zero]}
   . rw[aJ e]
     have b:∏ i∈be (z-1),((m:aa)-((a+1+i:Z):aa))=∏ i∈be (z-1),(((m-a - 1:Z):aa)-(i:aa)):=by
      apply Finset.prod_congr rfl;intro i _;have j:((m-a - 1:Z):aa)=(m:aa)-((a+1:Z):aa):=(by have:m-a - 1=m-(a+1):=(by omega);rw[this,lL (by omega)]);rw[j]
      push_cast
      ring
     rw[b,ve (m-a - 1) (z-1) (by omega)];have h:=Nat.descFactorial_eq_factorial_mul_choose (m-a - 1) (z-1);rw[h]
     push_cast
     have f:(((z-1).factorial:Z):aa)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
     field_simp [f]
end C0
namespace Y0
open P0
open C0
def ah:J U->J Z->J Z
 | [],_=>[] | false::_,[]=>[] | false::a,k::b=>bw k 0++(ah a b).map (·+1) | true::a,c=>0::(ah a c).map (·+1)
lemma dJ (c:J U)(a:J Z):(ah c a).length=(bU W c a).length:=by induction c generalizing a with | nil=>rfl | cons b f d=>cases b;{cases a with | nil=>rfl | cons k e=>simp[ah,bU,d e]};{simp[ah,bU,d a]}
lemma dg (e:J U)(c:J Z):∀u∈ah e c,u < e.length:=by induction e generalizing c with | nil=>simp[ah] | cons b h f=>cases b;{cases c with | nil=>simp[ah] | cons k g=>{intro u a;simp only[ah,n8,List.mem_replicate,dH]at a;rcases a with⟨_,rfl⟩|⟨v,d,rfl⟩;{simp};{have:=f g v d;simp;omega}}};{intro u a;simp only[ah,eL,dH]at a;rcases a with rfl|⟨v,d,rfl⟩;{simp};{have:=f c v d;simp;omega}}
lemma iF (b:J U)(k:Z)(a:J Z)(i:Z)(c:i<(ah (W::b) (k::a)).length)(e:i < k):(ah (W::b) (k::a))[i]'c=0:=by have d:(bw k 0++(ah b a).map (·+1))[i]'(by simpa[ah]using c)=0:=(by rw[pW (by simp;omega)];simp);exact d
lemma iE (b:J U)(k:Z)(a:J Z)(i:Z)(c:i<(ah (W::b) (k::a)).length)(e:k<=i):(ah (W::b) (k::a))[i]'c=(ah b a)[i-k]'(by simp only[ah,dt,cz,cs]at c;omega)+1:=by have d:(bw k 0++(ah b a).map (·+1))[i]'(by simpa[ah]using c)=(ah b a)[i-k]'(by simp only[ah,dt,cz,cs]at c;omega)+1:=(by rw[pX (by simp;omega)];simp only[cz,du]);exact d
lemma oH (a:J U)(b:J Z)(c:0<(ah (V::a) b).length):(ah (V::a) b)[0]'c=0:=rfl
lemma i6 (b:J U)(a:J Z)(i:Z)(c:i+1<(ah (V::b) a).length):(ah (V::b) a)[i+1]'c=(ah b a)[i]'(by simp only[ah,bx,cs]at c;omega)+1:=by simp[ah]
lemma kX (e:J U)(d:J Z)(c:∀k∈d,1<=k)(a:0<(ah e d).length):(ah e d)[0]'a=0:=by cases e with | nil=>simp[ah]at a | cons b g=>cases b;{cases d with | nil=>simp[ah]at a | cons k f=>have h:1<=k:=c k (cy ..);exact iF g k f 0 a (by omega)};{rfl}
lemma mr (f:J U)(d:J Z)(i:Z)(a:i<(ah f d).length):(bU W f d)[i]'(by rw[<-dJ];exact a)=f[(ah f d)[i]'a]'(dg f d _ (bK a)):=by
 induction f generalizing d i with
 | nil=>simp[ah]at a
 | cons b c l=>
  cases b
  . cases d with
    | nil=>simp[ah]at a
    | cons k e=>
     by_cases j:i < k
     . have g:=iF c k e i a j
       have h:(bU W (W::c) (k::e))[i]'(by rw[<-dJ];exact a)=W:=by
        have:(bw k W++bU W c e)[i]'(by
          simp only[ah,dt,cz,cs]at a;simp only[dt,cz];rw[<-dJ];omega)=W:=by
         rw[pW (by simp;omega)];simp
        exact this
       rw[h];simp only[g,cI]
     . have hi':i-k<(ah c e).length:=(by simp only[ah,dt,cz,cs]at a;omega);have g:=iE c k e i a (by omega)
       have h:(bU W (W::c) (k::e))[i]'(by rw[<-dJ];exact a)=(bU W c e)[i-k]'(by rw[<-dJ];exact hi'):=by
        have:(bw k W++bU W c e)[i]'(by
          simp only[ah,dt,cz,cs]at a;simp only[dt,cz];rw[<-dJ];omega)=(bU W c e)[i-k]'(by rw[<-dJ];exact hi'):=by
         rw[pX (by simp;omega)];simp only[cz]
        exact this
       rw[h];simp only[g,cp];exact l e (i-k) hi'
  . cases i with | zero=>rfl | succ i'=>have hi':i'<(ah c d).length:=(by simp only[ah,bx,cs]at a;omega);have g:=i6 c d i' a;have h:(bU W (V::c) d)[i'+1]'(by rw[<-dJ];exact a)=(bU W c d)[i']'(by rw[<-dJ];exact hi'):=rfl;rw[h];simp only[g,cp];exact l d i' hi'
lemma sx (s:J U)(a:J Z)(j:a.length=s.count W)(h:∀k∈a,1<=k):∀i (d:i+1<(ah s a).length),((ah s a)[i+1]'d=(ah s a)[i]'(by omega)/\s[(ah s a)[i]'(by omega)]'(dg s a _ (bK _))=W)\/(ah s a)[i+1]'d=(ah s a)[i]'(by omega)+1:=by induction s generalizing a with | nil=>intro i d;simp[ah]at d | cons b e x=>cases b;{cases a with | nil=>simp at j | cons k n=>have B:1<=k:=h k (cy ..);have p:n.length=e.count W:=(by simp only[bx,iT]at j;omega);have f:∀w∈n,1<=w:=fun w y=>h w (cx k y);intro i d;by_cases z:i+1 < k;{left;have l:=iF e k n i (by omega) (by omega);have m:=iF e k n (i+1) d z;simp only[l,m,cI,and_self]};{by_cases A:i < k;{right;have c:0<(ah e n).length:=(by simp only[ah,dt,cz,cs]at d;omega);have l:=iF e k n i (by omega) A;have m:=iE e k n (i+1) d (by omega);have v:=kX e n f c;have r:i+1-k=0:=(by omega);simp only[r,v]at m;rw[l,m]};{have hi':(i-k)+1<(ah e n).length:=(by simp only[ah,dt,cz,cs]at d;omega);have l:=iE e k n i (by omega) (by omega);have m:=iE e k n (i+1) d (by omega);have q:=x n p f (i-k) hi';have r:i+1-k=(i-k)+1:=(by omega);simp only[r]at m;rcases q with⟨t,u⟩|g;{left;refine⟨by rw[l,m,t],?_⟩;simp only[l,cp];exact u};{right;rw[l,m,g]}}}};{have o:a.length=e.count W:=(by rw[gS (by decide:V≠W)]at j;exact j);intro i d;cases i with | zero=>right;have c:0<(ah e a).length:=(by simp only[ah,bx,cs]at d;omega);have l:=oH e a (by omega);have m:=i6 e a 0 d;have v:=kX e a h c;rw[l,m,v] | succ i'=>{have hi':i'+1<(ah e a).length:=(by simp only[ah,bx,cs]at d;omega);have l:=i6 e a i' (by omega);have m:=i6 e a (i'+1) d;have q:=x a o h i' hi';rcases q with⟨t,u⟩|g;{left;refine⟨by rw[l,m,t],?_⟩;simp only[l,cp];exact u};{right;rw[l,m,g]}}}
lemma sw (o:J U)(e:J Z)(d:e.length=o.count W)(c:∀k∈e,1<=k)(t:0 < o.length):∃(g:0<(ah o e).length),(ah o e)[0]'g=0/\(ah o e)[(ah o e).length-1]'(by omega)=o.length-1:=by
 induction o generalizing e with
 | nil=>simp at t
 | cons b y v=>
  cases y with
  | nil=>
   cases b
   . cases e with
     | nil=>simp at d
     | cons k n=>
      have z:1<=k:=c k (cy ..)
      have u:n=[]:=fU (by
       simp only[bx,iT,mZ]at d;omega)
      subst u;have g:0<(ah [W] [k]).length:=(by simp[ah];omega);refine⟨g,kX _ _ c g,?_⟩;exact iF [] k [] _ (by omega) (by simp[ah];omega)
   . exact⟨by simp[ah],rfl,rfl⟩
  | cons h a=>cases b;{cases e with | nil=>simp at d | cons k n=>have z:1<=k:=c k (cy ..);have m:n.length=(h::a).count W:=(by simp only[bx,iT]at d;omega);have l:∀w∈n,1<=w:=fun w x=>c w (cx k x);obtain⟨q,_,f⟩:=v n m l (by simp);have g:0<(ah (W::h::a) (k::n)).length:=(by simp only[ah,dt,cz,cs];omega);refine⟨g,kX _ _ c g,?_⟩;have r:=iE (h::a) k n ((ah (W::h::a) (k::n)).length-1) (by omega) (by simp only[ah,dt,cz,cs];omega);rw[r];have i:(ah (W::h::a) (k::n)).length-1 - k=(ah (h::a) n).length-1:=(by simp only[ah,dt,cz,cs];omega);simp only[i,f];simp only[bx];omega};{have j:e.length=(h::a).count W:=(by rw[gS (by decide:V≠W)]at d;exact d);obtain⟨q,_,f⟩:=v e j c (by simp);have g:0<(ah (V::h::a) e).length:=(by simp[ah]);refine⟨g,rfl,?_⟩;have i:(ah (V::h::a) e).length-1=((ah (h::a) e).length-1)+1:=(by simp only[ah,bx,cs];omega);have p:=i6 (h::a) e ((ah (h::a) e).length-1) (by rw[<-i];omega);have s:(ah (V::h::a) e)[(ah (V::h::a) e).length-1]'(by omega)=(ah (V::h::a) e)[((ah (h::a) e).length-1)+1]'(by rw[<-i];omega):=(by congr 1);rw[s,p,f];simp only[bx];omega}
lemma mq (y:J U)(f:J Z)(g:f.length=y.count W)(m:∀k∈f,1<=k):∀u (v:u < y.length),y[u]'v=V->∃! i:K (ah y f).length,(ah y f)[i.1]'i.2=u:=by
 induction y generalizing f with
 | nil=>intro u v;simp at v
 | cons b h F=>
  cases b
  . cases f with
    | nil=>simp at g
    | cons k t=>
     have N:1<=k:=m k (cy ..);have p:t.length=h.count W:=(by simp only[bx,iT]at g;omega);have o:∀w∈t,1<=w:=fun w L=>m w (cx k L);intro u v a;cases u with
     | zero=>simp at a
     | succ u'=>
       obtain⟨i',hi',huniq'⟩:=F t p o u' (by simp at v;omega) (by simpa using a);refine⟨⟨k+i'.1,by simp only[ah,dt,cz,cs];omega⟩,?_,?_⟩;{dsimp only;have s:=iE h k t (k+i'.1) (by simp only[ah,dt,cz,cs];omega) (by omega);rw[s];simp[hi']}
       . intro j x;have E:k<=j.1:=(by by_contra A;push Not at A;have z:=iF h k t j.1 j.2 A;rw[z]at x;omega);have s:=iE h k t j.1 j.2 E;rw[s]at x
         let j':K (ah h t).length:=⟨j.1-k,by
          have:=j.2;simp only[ah,dt,cz,cs]at this;omega⟩
         have c:j'=i':=huniq' j' (by dsimp only[j'];omega);have q:=al aP c;dsimp only[j']at q;exact M (by dsimp only;omega)
  . have n:f.length=h.count W:=(by rw[gS (by decide:V≠W)]at g;exact g);intro u v a;cases u with
    | zero=>{refine⟨⟨0,by simp[ah]⟩,rfl,?_⟩;intro j x;cases r:j.1 with | zero=>exact M r | succ j'=>have e:=i6 h f j' (by rw[<-r];exact j.2);have l:(ah (V::h) f)[j'+1]'(by rw[<-r];exact j.2)=0:=(by simpa only[<-r]using x);rw[e]at l;omega}
    | succ u'=>
     obtain⟨i',hi',huniq'⟩:=F f n m u' (by simp at v;omega) (by simpa using a);refine⟨⟨i'.1+1,by simp only[ah,bx,cs];omega⟩,?_,?_⟩;{exact(i6 h f i'.1 _).trans (by omega)}
     . intro j x;cases r:j.1 with
       | zero=>have l:(ah (V::h) f)[0]'(by rw[<-r];exact j.2)=u'+1:=(by simpa only[<-r]using x);rw[oH]at l;omega
       | succ j'=>
         have e:=i6 h f j' (by rw[<-r];exact j.2);have l:(ah (V::h) f)[j'+1]'(by rw[<-r];exact j.2)=u'+1:=(by simpa only[<-r]using x);rw[e]at l
         let B:K (ah h f).length:=⟨j',by
          have:=j.2;simp only[ah,bx,cs]at this;omega⟩
         have c:B=i':=huniq' B (by dsimp only[B];omega);have q:=al aP c;dsimp only[B]at q;exact M (by dsimp only;omega)
lemma pE (a:J U)(b:J Z)(g:b.length=a.count W)(l:∀k∈b,1<=k)(f:K a.length->Z)(c:∀u:K a.length,a[u.1]'u.2=W->f u=0):∑i:K (ah a b).length,f ⟨(ah a b)[i.1]'i.2,dg a b _ (bK i.2)⟩=∑u:K a.length,f u:=by
 let e:ad (K (ah a b).length):=
  aW.filter (fun i=>a[(ah a b)[i.1]'i.2]'(dg a b _ (bK i.2))=V)
 let m:ad (K a.length):=aW.filter (fun u=>a[u.1]'u.2=V);have w:∑i:K (ah a b).length,f ⟨(ah a b)[i.1]'i.2,dg a b _ (bK i.2)⟩=∑i∈e,f ⟨(ah a b)[i.1]'i.2,dg a b _ (bK i.2)⟩:=(by symm;apply gT (wj _ _);intro i _ p;simp only[cD,aU,bZ]at p;exact c _ (dh.mpr p));have x:∑u:K a.length,f u=∑u∈m,f u:=(by symm;apply gT (wj _ _);intro u _ n;simp only[cD,aU,bZ]at n;exact c _ (dh.mpr n));rw[w,x];refine fC (fun i _=>⟨(ah a b)[i.1]'i.2,dg a b _ (bK i.2)⟩) ?_ ?_ ?_ ?_;{intro i o;simp only[e,m,cD,aU,bZ]at o ⊢;exact o};{intro v q y r s;simp only[e,cD,aU,bZ]at q r;have h:=al aP s;dsimp only at h;obtain⟨j,_,d⟩:=mq a b g l _ (dg a b _ (bK v.2)) q;exact(d v rfl).trans (d y h.symm).symm};{intro u t;simp only[m,cD,aU,bZ]at t;obtain⟨i,o,_⟩:=mq a b g l u.1 u.2 t;refine⟨i,?_,M o⟩;simp only[e,cD,aU,bZ];simpa only[o]using t};{intro _ _;rfl}
lemma sy (j:J U)(g:J Z)(a:g.length=j.count W)(e:∀k∈g,1<=k):∀u:K j.length,∃i:K (ah j g).length,(ah j g)[i.1]'i.2=u.1:=by induction j generalizing g with | nil=>intro u;exact Fin.elim0 u | cons b l o=>cases b;{cases g with | nil=>simp at a | cons k h=>{have r:1<=k:=e k (cy ..);have d:h.length=l.count W:=(by simp only[bx,iT]at a;omega);have c:∀w∈h,1<=w:=fun w p=>e w (cx k p);intro u;cases q:u.1 with | zero=>refine⟨⟨0,by simp only[ah,dt,cz,cs];omega⟩,?_⟩;exact iF l k h 0 _ (by omega) | succ u'=>obtain⟨i',hi'⟩:=o h d c ⟨u',by have:=u.2;simp at this;omega⟩;refine⟨⟨k+i'.1,by simp only[ah,dt,cz,cs];omega⟩,?_⟩;have m:=iE l k h (k+i'.1) (by simp only[ah,dt,cz,cs];omega) (by omega);rw[m];simp[hi']}};{have f:g.length=l.count W:=(by rw[gS (by decide:V≠W)]at a;exact a);intro u;cases q:u.1 with | zero=>exact⟨⟨0,by simp[ah]⟩,rfl⟩ | succ u'=>obtain⟨i',hi'⟩:=o g f e ⟨u',by have:=u.2;simp at this;omega⟩;refine⟨⟨i'.1+1,by simp only[ah,bx,cs];omega⟩,?_⟩;exact(i6 l g i'.1 _).trans (by dsimp only at hi';omega)}
def nF {R C:Z}(p q:K R×K C):Prop:=(p.1=q.1/\(p.2.1+1=q.2.1\/q.2.1+1=p.2.1))\/(p.2=q.2/\(p.1.1+1=q.1.1\/q.1.1+1=p.1.1))
def iw {R C:Z}(y:K R->K C->U):Prop:=∀p:K R×K C,∃q:K R×K C,nF p q/\y q.1 q.2=y p.1 p.2
lemma l5 {R C:Z}{y:K R->K C->U}(h:iw y):iw (fun j i=>y i j):=by intro p;obtain⟨q,a,b⟩:=h (p.2,p.1);refine⟨(q.2,q.1),?_,b⟩;rcases a with c|d;{exact ak c};{exact ai d}
def e9 {R C:Z}(y:K (R+4)->K (C+4)->U):aZ:=fun r c=>y ⟨r.1,by omega⟩ ⟨c.1,by omega⟩
def i9 {R C:Z}(y:K (R+4)->K (C+4)->U):aZ:=fun r c=>y ⟨r.1,by omega⟩ ⟨C+3-c.1,by omega⟩
def i8 {R C:Z}(y:K (R+4)->K (C+4)->U):aZ:=fun r c=>y ⟨R+3-r.1,by omega⟩ ⟨c.1,by omega⟩
def jM {R C:Z}(y:K (R+4)->K (C+4)->U):aZ:=fun r c=>y ⟨R+3-r.1,by omega⟩ ⟨C+3-c.1,by omega⟩
def c6 {R C:Z}(y:K (R+4)->K (C+4)->U):aG R:=fun i c=>y ⟨i.1+2,by omega⟩ ⟨c.1,by omega⟩
def dr {R C:Z}(y:K (R+4)->K (C+4)->U):aG R:=fun i c=>y ⟨i.1+2,by omega⟩ ⟨C+3-c.1,by omega⟩
def cA {R C:Z}(y:K (R+4)->K (C+4)->U):aG C:=fun j r=>y ⟨r.1,by omega⟩ ⟨j.1+2,by omega⟩
def dE {R C:Z}(y:K (R+4)->K (C+4)->U):aG C:=fun j r=>y ⟨R+3-r.1,by omega⟩ ⟨j.1+2,by omega⟩
def bH {R C:Z}(y:K (R+4)->K (C+4)->U):Z:=∑u:K R,∑v:K C,Y (y ⟨u.1+2,by omega⟩ ⟨v.1+2,by omega⟩)
def g7 {R C:Z}(y:K (R+4)->K (C+4)->U):Prop:=(∀r c:K 2,Y (e9 y r c)+Y (jM y r.rev c.rev)=Y (i9 y r c.rev)+Y (i8 y r.rev c))/\(∀r:K 2,am (dE y) r.rev+dp (i8 y) r.rev=am (cA y) r+dp (e9 y) r)/\(∀c:K 2,am (dr y) c.rev+dm (i9 y) c.rev=am (c6 y) c+dm (e9 y) c)/\bv (e9 y)+aw (c6 y)+aw (cA y)+bH y=5
lemma ol {m:Z}(x:K (m+4)->K (m+4)->U):g7 x<->hE (m+2) 5 x:=by
 have h:hE (m+2) 5 x<->gZ (aT x).1.1 (aT x).1.2.1 (aT x).1.2.2.1 (aT x).1.2.2.2 (aT x).2.1.1 (aT x).2.1.2.1 (aT x).2.1.2.2.1 (aT x).2.1.2.2.2 (aT x).2.2:=by
  conv_lhs=>rw[<-fN x]
  exact gG ..
 exact h.symm
lemma pk {R C:Z}{y:K (R+4)->K (C+4)->U}(m:g7 y):bv (e9 y)+aw (c6 y)+aw (cA y)+bH y=5/\bv (i9 y)+aw (dr y)+aw (cA y)+bH y=5/\bv (i8 y)+aw (c6 y)+aw (dE y)+bH y=5/\bv (jM y)+aw (dr y)+aw (dE y)+bH y=5:=by rcases m with⟨a,k,l,e⟩;have d:=a 0 0;have b:=a 0 1;have c:=a 1 0;have f:=a 1 1;have j:=k 0;have g:=k 1;have h:=l 0;have i:=l 1;simp only[cW,cO,dp,dm]at d b c f j g h i;unfold bv aw at e ⊢;omega
lemma mb {R C:Z}{y:K (R+4)->K (C+4)->U}(m:g7 y):g7 (fun j i=>y i j):=by rcases m with⟨a,g,l,e⟩;refine⟨?_,?_,?_,?_⟩;{intro r c;have h:=a c r;dsimp only[e9,i9,i8,jM]at h ⊢;omega};{intro r;have h:=l r;unfold am dm e9 i9 c6 dr at h;unfold am dp e9 i8 cA dE;dsimp only at h ⊢;omega};{intro c;have h:=g c;unfold am dp e9 i8 cA dE at h;unfold am dm e9 i9 c6 dr;dsimp only at h ⊢;omega};{have d:bH (fun j i=>y i j)=bH y:=(by unfold bH;rw[dY]);have b:bv (e9 (fun j i=>y i j))=bv (e9 y):=(by unfold bv e9;dsimp only;omega);have f:aw (c6 (fun j i=>y i j))=aw (cA y):=rfl;have k:aw (cA (fun j i=>y i j))=aw (c6 y):=rfl;rw[d,b,f,k];omega}
def bY {R C:Z}(y:K (R+4)->K (C+4)->U)(u:K R):Z:=∑v:K (C+4),Y (y ⟨u.1+2,by omega⟩ v)
lemma mS {R C:Z}(y:K (R+4)->K (C+4)->U):∑u:K R,bY y u=aw (c6 y)+bH y+aw (dr y):=by unfold bY;simp_rw[kr];simp only[iP];have c:(∑u:K R,∑v:K 2,Y (y ⟨u.1+2,by omega⟩ ⟨v.1,by omega⟩))=aw (c6 y):=(by rw[dY,kt];rfl);have d:(∑u:K R,∑v:K 2,Y (y ⟨u.1+2,by omega⟩ ⟨C+2+v.1,by omega⟩))=aw (dr y):=(by rw[dY,kt];unfold aw am dr;have a:(∑x:K R,Y (y ⟨x.1+2,by omega⟩ ⟨C+2+0,by omega⟩))=∑x:K R,Y (y ⟨x.1+2,by omega⟩ ⟨C+3-1,by omega⟩):=rfl;have b:(∑x:K R,Y (y ⟨x.1+2,by omega⟩ ⟨C+2+1,by omega⟩))=∑x:K R,Y (y ⟨x.1+2,by omega⟩ ⟨C+3-0,by omega⟩):=rfl;simp only[iQ,il]at a b ⊢;rw[a,b];omega);rw[c,d];rfl
def av (a:J U)(b:J Z){m:Z}(c:(ah a b).length=m)(i:K (m+4)):K (a.length+4):=
 if hi:i.1<2 then⟨i.1,by omega⟩
 else if hi2:i.1 < m+2 then
  ⟨(ah a b)[i.1-2]'(by omega)+2,by
   have:=dg a b _ (bK (show i.1-2<(ah a b).length by omega));omega⟩
 else⟨a.length+2+(i.1-(m+2)),by have:=i.2;omega⟩
lemma vg (b:J U)(c:J Z){m:Z}(a:(ah b c).length=m):(av b c a ⟨0,by omega⟩).1=0:=rfl
lemma vf (b:J U)(c:J Z){m:Z}(a:(ah b c).length=m):(av b c a ⟨m+3,by omega⟩).1=b.length+3:=by unfold av;have d:¬(m+3<2):=(by omega);have e:¬(m+3 < m+2):=(by omega);simp only[d,e,↓aE];omega
lemma jL (a:J U)(b:J Z){m:Z}(d:(ah a b).length=m)(I:b.length=a.count W)(e:∀k∈b,1<=k)(F:0 < a.length)(i:Z)(P:i+1 < m+4):let u:=(av a b d ⟨i,by omega⟩).1;let v:=(av a b d ⟨i+1,P⟩).1;(v=u/\∃(_:2<=u)(l:u-2 < a.length),a[u-2]'l=W)\/v=u+1:=by
 obtain⟨N,s,j⟩:=sw a b I e F;dsimp only[av];by_cases R:i=0;{subst R;right;simp}
 . by_cases g:i=1;{subst g;right;have n:0 < m:=(by omega);have o:(1:Z)<2:=(by omega);have E:¬(2<2):=(by omega);have t:2 < m+2:=(by omega);simp only[o,E,t,↓aE];have h:(ah a b)[0]'(by omega)=0:=s;simpa using h}
   . by_cases r:i+1 < m+2
     . have A:¬(i<2):=(by omega);have w:i < m+2:=(by omega);have B:¬(i+1<2):=(by omega);simp only[A,w,B,r,↓aE];have f:=sx a b I e (i-2) (by omega);have c:i+1-2=(i-2)+1:=(by omega);simp only[c];rcases f with⟨y,z⟩|L
       . left
         refine⟨by omega,by omega,by
          have:=dg a b _ (bK (show i-2<(ah a b).length by omega));omega,?_⟩
         simpa only[dL]using z
       . right;omega
     . by_cases p:i=m+1;{subst p;right;have h1':¬(m+1<2):=(by omega);have h2':m+1 < m+2:=(by omega);have h3':¬(m+2<2):=(by omega);have h4':¬(m+2 < m+2):=(by omega);simp only[h1',h2',h3',h4',↓aE];have c:m+1-2=(ah a b).length-1:=(by omega);have y:(ah a b)[m+1-2]'(by omega)=a.length-1:=(by simpa only[c]using j);omega};{right;have h1':¬(i<2):=(by omega);have h2':¬(i < m+2):=(by omega);have h3':¬(i+1<2):=(by omega);have h4':¬(i+1 < m+2):=(by omega);simp only[h1',h2',h3',h4',↓aE];omega}
lemma gO (a:J U)(e:J Z){m:Z}(b:(ah a e).length=m)(l:e.length=a.count W)(c:∀k∈e,1<=k):∀u:K (a.length+4),∃i:K (m+4),av a e b i=u:=by intro u;by_cases f:u.1<2;{refine⟨⟨u.1,by omega⟩,M ?_⟩;simp[av,f]};{by_cases n:u.1 < a.length+2;{obtain⟨i,j⟩:=sy a e l c ⟨u.1-2,by omega⟩;refine⟨⟨i.1+2,by omega⟩,M ?_⟩;unfold av;have h:¬(i.1+2<2):=(by omega);have g:i.1+2 < m+2:=(by omega);simp only[h,g,↓aE];have d:i.1+2-2=i.1:=(by omega);simp only[d,j];omega};{refine⟨⟨m+2+(u.1-(a.length+2)),by omega⟩,M ?_⟩;unfold av;have h:¬(m+2+(u.1-(a.length+2))<2):=(by omega);have g:¬(m+2+(u.1-(a.length+2)) < m+2):=(by omega);simp only[h,g,↓aE];omega}}
lemma lm (b:J U)(d:J Z){m:Z}(p:(ah b d).length=m)(x:d.length=b.count W)(n:∀k∈d,1<=k)(u:K (b.length+4))(h:∀(_:2<=u.1)(e:u.1-2 < b.length),b[u.1-2]'e=V):∃! i:K (m+4),av b d p i=u:=by have t:=u.2;by_cases s:u.1<2;{refine⟨⟨u.1,by omega⟩,M (by simp[av,s]),?_⟩;intro j o;have c:=j.2;have a:=al aP o;unfold av at a;split_ifs at a with l e;{exact M a};{dsimp only at a;omega};{dsimp only at a;omega}};{by_cases y:u.1 < b.length+2;{have g:b[u.1-2]'(by omega)=V:=h (by omega) (by omega);obtain⟨i,z,f⟩:=mq b d x n (u.1-2) (by omega) g;refine⟨⟨i.1+2,by have:=i.2;omega⟩,M ?_,?_⟩;{unfold av;have l:¬(i.1+2<2):=(by omega);have e:i.1+2 < m+2:=(by have:=i.2;omega);simp only[l,e,↓aE];have q:i.1+2-2=i.1:=(by omega);simp only[q,z];omega};{intro j o;have c:=j.2;have a:=al aP o;unfold av at a;split_ifs at a with l e;{dsimp only at a;omega};{dsimp only at a;let r:K (ah b d).length:=⟨j.1-2,by omega⟩;have v:r=i:=f r (by dsimp only[r];omega);have w:=al aP v;dsimp only[r]at w;exact M (by dsimp only;omega)};{dsimp only at a;omega}}};{refine⟨⟨m+2+(u.1-(b.length+2)),by omega⟩,M ?_,?_⟩;{unfold av;have l:¬(m+2+(u.1-(b.length+2))<2):=(by omega);have e:¬(m+2+(u.1-(b.length+2)) < m+2):=(by omega);simp only[l,e,↓aE];omega};{intro j o;have c:=j.2;have a:=al aP o;unfold av at a;split_ifs at a with l e;{dsimp only at a;omega};{dsimp only at a;have:=dg b d _ (bK (show j.1-2<(ah b d).length by omega));omega};{dsimp only at a;exact M (by dsimp only;omega)}}}}
def g8 (a:J U){C:Z}(y:K (a.length+4)->K (C+4)->U):Prop:=∀u:K a.length,a[u.1]'u.2=W<->∀v:K (C+4),y ⟨u.1+2,by omega⟩ v=W
def j3 (a:J U){R:Z}(y:K (R+4)->K (a.length+4)->U):Prop:=∀v:K a.length,a[v.1]'v.2=W<->∀u:K (R+4),y u ⟨v.1+2,by omega⟩=W
def bh {b a:J U}{c d:J Z}{m:Z}(e:(ah b c).length=m)(f:(ah a d).length=m)(y:K (b.length+4)->K (a.length+4)->U):K (m+4)->K (m+4)->U:=fun i j=>y (av b c e i) (av a d f j)
lemma ph (c:J U)(d:J Z){m:Z}(a:(ah c d).length=m)(o:d.length=c.count W)(f:∀k∈d,1<=k)(j:0 < c.length)(i:K (m+4))(l:(av c d a i).1+1 < c.length+4):∃p:K (m+4),p.1=i.1+1/\(av c d a p=av c d a i\/(av c d a p).1=(av c d a i).1+1):=by have g:=i.2;have b:i.1+1 < m+4:=(by by_contra n;have e:i=⟨m+3,by omega⟩:=M (by dsimp only;omega);rw[e,vf]at l;omega);refine⟨⟨i.1+1,b⟩,rfl,?_⟩;rcases jL c d a o f j i.1 b with⟨e,_⟩|h;{left;exact M e};{right;exact h}
lemma pg (c:J U)(d:J Z){m:Z}(a:(ah c d).length=m)(p:d.length=c.count W)(h:∀k∈d,1<=k)(l:0 < c.length)(i:K (m+4))(n:0<(av c d a i).1):∃r:K (m+4),r.1+1=i.1/\(av c d a r=av c d a i\/(av c d a r).1+1=(av c d a i).1):=by have g:=i.2;have j:0 < i.1:=(by by_contra q;have f:i=⟨0,by omega⟩:=M (by dsimp only;omega);rw[f,vg]at n;omega);refine⟨⟨i.1-1,by omega⟩,by dsimp only;omega,?_⟩;have b:=jL c d a p h l (i.1-1) (by omega);have e:(⟨i.1-1+1,by omega⟩:K (m+4))=i:=M (by dsimp only;omega);rw[e]at b;rcases b with⟨f,_⟩|o;{left;exact M f.symm};{right;omega}
lemma oK {a b:J U}{d c:J Z}{m:Z}(t:(ah a d).length=m)(s:(ah b c).length=m)(F:d.length=a.count W)(L:∀k∈d,1<=k)(z:0 < a.length)(A:c.length=b.count W)(B:∀k∈c,1<=k)(x:0 < b.length){y:K (a.length+4)->K (b.length+4)->U}(b2:g8 a y)(c1:j3 b y):dc (bh t s y)<->iw y:=by constructor;{intro b3 ⟨u,v⟩;have a7:=u.2;have a8:=v.2;by_cases hu:∃(p:2<=u.1)(n:u.1-2 < a.length),a[u.1-2]'n=W;{rcases hu with⟨p,n,hf⟩;have h:=(b2 ⟨u.1-2,n⟩).mp hf;have a0:(⟨u.1-2+2,by omega⟩:K (a.length+4))=u:=M (by dsimp only;omega);rw[a0]at h;by_cases c4:v.1=0;{refine⟨(u,⟨1,by omega⟩),ai ⟨rfl,ai (by dsimp only;omega)⟩,?_⟩;rw[h v,h ⟨1,by omega⟩]};{refine⟨(u,⟨v.1-1,by omega⟩),ai ⟨rfl,ak (by dsimp only;omega)⟩,?_⟩;rw[h v,h ⟨v.1-1,by omega⟩]}};{by_cases hv:∃(p:2<=v.1)(n:v.1-2 < b.length),b[v.1-2]'n=W;{rcases hv with⟨p,n,hf⟩;have h:=(c1 ⟨v.1-2,n⟩).mp hf;have R:(⟨v.1-2+2,by omega⟩:K (b.length+4))=v:=M (by dsimp only;omega);rw[R]at h;by_cases c3:u.1=0;{refine⟨(⟨1,by omega⟩,v),ak ⟨rfl,ai (by dsimp only;omega)⟩,?_⟩;rw[h u,h ⟨1,by omega⟩]};{refine⟨(⟨u.1-1,by omega⟩,v),ak ⟨rfl,ak (by dsimp only;omega)⟩,?_⟩;rw[h u,h ⟨u.1-1,by omega⟩]}};{have c2:∀(p:2<=u.1)(n:u.1-2 < a.length),a[u.1-2]'n=V:=(by intro p n;cases hb:a[u.1-2]'n;{exact ez (hu ⟨p,n,hb⟩)};{rfl});have b1:∀(p:2<=v.1)(n:v.1-2 < b.length),b[v.1-2]'n=V:=(by intro p n;cases hb:b[v.1-2]'n;{exact ez (hv ⟨p,n,hb⟩)};{rfl});obtain⟨i,I,a4⟩:=lm a d t F L u c2;obtain⟨j,E,a3⟩:=lm b c s A B v b1;obtain⟨q,w,f⟩:=b3 (i,j);change y (av a d t q.1) (av b c s q.2)=y (av a d t i) (av b c s j)at f;rw[I,E]at f;refine⟨(av a d t q.1,av b c s q.2),?_,f⟩;have b0:=i.2;have c0:=j.2;have a5:=q.1.2;have a6:=q.2.2;rcases w with⟨p,n|n⟩|⟨p,n|n⟩<;>dsimp only at p n;{left;refine⟨by rw[<-p,I],?_⟩;have r:av b c s q.2≠v:=fun e=>(by have:=a3 q.2 e;subst this;omega);have o:=jL b c s A B x j.1 (by omega);have N:(⟨j.1+1,by omega⟩:K (m+4))=q.2:=M (by dsimp only;omega);rw[N]at o;rcases o with⟨e,_⟩|g;{exact ez (r (M (e.trans (al aP E))))};{left;rw[<-E];exact g.symm}};{left;refine⟨by rw[<-p,I],?_⟩;have r:av b c s q.2≠v:=fun e=>(by have:=a3 q.2 e;subst this;omega);have o:=jL b c s A B x q.2.1 (by omega);have a1:(⟨q.2.1+1,by omega⟩:K (m+4))=j:=M (by dsimp only;omega);rw[a1]at o;rcases o with⟨e,_⟩|g;{exact ez (r (M (e.symm.trans (al aP E))))};{right;rw[<-E];exact g.symm}};{right;refine⟨by rw[<-p,E],?_⟩;have r:av a d t q.1≠u:=fun e=>(by have:=a4 q.1 e;subst this;omega);have o:=jL a d t F L z i.1 (by omega);have P:(⟨i.1+1,by omega⟩:K (m+4))=q.1:=M (by dsimp only;omega);rw[P]at o;rcases o with⟨e,_⟩|g;{exact ez (r (M (e.trans (al aP I))))};{left;rw[<-I];exact g.symm}};{right;refine⟨by rw[<-p,E],?_⟩;have r:av a d t q.1≠u:=fun e=>(by have:=a4 q.1 e;subst this;omega);have o:=jL a d t F L z q.1.1 (by omega);have a2:(⟨q.1.1+1,by omega⟩:K (m+4))=i:=M (by dsimp only;omega);rw[a2]at o;rcases o with⟨e,_⟩|g;{exact ez (r (M (e.symm.trans (al aP I))))};{right;rw[<-I];exact g.symm}}}}};{intro b4 ⟨i,j⟩;obtain⟨q,w,f⟩:=b4 (av a d t i,av b c s j);dsimp only at f;rcases w with⟨p,n|n⟩|⟨p,n|n⟩<;>dsimp only at p n;{obtain⟨j',hj',l⟩:=ph b c s A B x j (by have:=q.2.2;omega);refine⟨(i,j'),ai ⟨rfl,ai hj'.symm⟩,?_⟩;change y (av a d t i) (av b c s j')=y (av a d t i) (av b c s j);rcases l with e|g;{rw[e]};{have T:av b c s j'=q.2:=M (by omega);rw[T];rw[<-p]at f;exact f}};{obtain⟨j',hj',l⟩:=pg b c s A B x j (by omega);refine⟨(i,j'),ai ⟨rfl,ak hj'⟩,?_⟩;change y (av a d t i) (av b c s j')=y (av a d t i) (av b c s j);rcases l with e|g;{rw[e]};{have T:av b c s j'=q.2:=M (by omega);rw[T];rw[<-p]at f;exact f}};{obtain⟨i',hi',l⟩:=ph a d t F L z i (by have:=q.1.2;omega);refine⟨(i',j),ak ⟨rfl,ai hi'.symm⟩,?_⟩;change y (av a d t i') (av b c s j)=y (av a d t i) (av b c s j);rcases l with e|g;{rw[e]};{have S:av a d t i'=q.1:=M (by omega);rw[S];rw[<-p]at f;exact f}};{obtain⟨i',hi',l⟩:=pg a d t F L z i (by omega);refine⟨(i',j),ak ⟨rfl,ak hi'⟩,?_⟩;change y (av a d t i') (av b c s j)=y (av a d t i) (av b c s j);rcases l with e|g;{rw[e]};{have S:av a d t i'=q.1:=M (by omega);rw[S];rw[<-p]at f;exact f}}}
lemma vl {b a:J U}{e f:J Z}{m:Z}(c:(ah b e).length=m)(d:(ah a f).length=m)(y:K (b.length+4)->K (a.length+4)->U):e9 (bh c d y)=e9 y/\i9 (bh c d y)=i9 y/\i8 (bh c d y)=i8 y/\jM (bh c d y)=jM y:=by
 refine⟨?_,?_,?_,?_⟩
 all_goals
  funext u v;dsimp only[e9,i9,i8,jM,bh,av];have h:=u.2;have g:=v.2;split_ifs<;>first|omega|exact cJ y (M (by first|rfl|(dsimp only;omega))) (M (by first|rfl|(dsimp only;omega)))
lemma mQ {b d:J U}{e h:J Z}{m:Z}(p:(ah b e).length=m)(q:(ah d h).length=m)(S:e.length=b.count W)(R:∀k∈e,1<=k)(N:h.length=d.count W)(P:∀k∈h,1<=k){y:K (b.length+4)->K (d.length+4)->U}(F:g8 b y)(E:j3 d y):(∀c:K 2,am (c6 (bh p q y)) c=am (c6 y) c)/\(∀c:K 2,am (dr (bh p q y)) c=am (dr y) c)/\(∀r:K 2,am (cA (bh p q y)) r=am (cA y) r)/\(∀r:K 2,am (dE (bh p q y)) r=am (dE y) r)/\bH (bh p q y)=bH y:=by
 have n:∀f:K b.length->Z,(∀u:K b.length,b[u.1]'u.2=W->f u=0)->(∑i:K m,f ⟨(ah b e)[i.1]'(by omega),dg b e _ (bK (by omega))⟩)=∑u:K b.length,f u:=(by intro f A;subst p;exact pE b e S R f A);have o:∀f:K d.length->Z,(∀v:K d.length,d[v.1]'v.2=W->f v=0)->(∑j:K m,f ⟨(ah d h)[j.1]'(by omega),dg d h _ (bK (by omega))⟩)=∑v:K d.length,f v:=(by intro f A;subst q;exact pE d h N P f A);refine⟨?_,?_,?_,?_,?_⟩
 . intro c;have l:am (c6 (bh p q y)) c=∑i:K m,Y (c6 y ⟨(ah b e)[i.1]'(by omega),dg b e _ (bK (by omega))⟩ c):=(by unfold am c6 bh;apply ao rfl;intro i _;dsimp only[av];have t:¬(i.1+2<2):=(by omega);have s:i.1+2 < m+2:=(by omega);have B:c.1<2:=c.2;simp only[t,s,B,↓aE];have g:i.1+2-2=i.1:=(by omega);simp only[g]);rw[l]
   exact n (fun u=>Y (c6 y u c)) (fun u I=>by
    dsimp only[c6];rw[(F u).mp I ⟨c.1,by omega⟩];rfl)
 . intro c;have l:am (dr (bh p q y)) c=∑i:K m,Y (dr y ⟨(ah b e)[i.1]'(by omega),dg b e _ (bK (by omega))⟩ c):=(by unfold am dr bh;apply ao rfl;intro i _;dsimp only[av];have t:¬(i.1+2<2):=(by omega);have s:i.1+2 < m+2:=(by omega);have B:¬(m+3-c.1<2):=(by have:=c.2;omega);have T:¬(m+3-c.1 < m+2):=(by have:=c.2;omega);simp only[t,s,B,T,↓aE];have g:i.1+2-2=i.1:=(by omega);simp only[g];congr 1;apply al (y _) (M (by have:=c.2;dsimp only;omega)));rw[l]
   exact n (fun u=>Y (dr y u c)) (fun u I=>by
    dsimp only[dr];rw[(F u).mp I ⟨d.length+3-c.1,by omega⟩];rfl)
 . intro r;have l:am (cA (bh p q y)) r=∑j:K m,Y (cA y ⟨(ah d h)[j.1]'(by omega),dg d h _ (bK (by omega))⟩ r):=(by unfold am cA bh;apply ao rfl;intro j _;dsimp only[av];have t:r.1<2:=r.2;have s:¬(j.1+2<2):=(by omega);have B:j.1+2 < m+2:=(by omega);simp only[t,s,B,↓aE];have g:j.1+2-2=j.1:=(by omega);simp only[g]);rw[l]
   exact o (fun v=>Y (cA y v r)) (fun v L=>by
    dsimp only[cA];rw[(E v).mp L ⟨r.1,by omega⟩];rfl)
 . intro r;have l:am (dE (bh p q y)) r=∑j:K m,Y (dE y ⟨(ah d h)[j.1]'(by omega),dg d h _ (bK (by omega))⟩ r):=(by unfold am dE bh;apply ao rfl;intro j _;dsimp only[av];have t:¬(m+3-r.1<2):=(by have:=r.2;omega);have s:¬(m+3-r.1 < m+2):=(by have:=r.2;omega);have B:¬(j.1+2<2):=(by omega);have T:j.1+2 < m+2:=(by omega);simp only[t,s,B,T,↓aE];have g:j.1+2-2=j.1:=(by omega);simp only[g];congr 1;apply al (fun a=>y a _) (M (by have:=r.2;dsimp only;omega)));rw[l]
   exact o (fun v=>Y (dE y v r)) (fun v L=>by
    dsimp only[dE];rw[(E v).mp L ⟨b.length+3-r.1,by omega⟩];rfl)
 . unfold bH bh
   have z:∀i:K m,(∑j:K m,Y (y (av b e p ⟨i.1+2,by omega⟩) (av d h q ⟨j.1+2,by omega⟩))) =
     ∑v:K d.length,Y (y ⟨(ah b e)[i.1]'(by omega)+2,by have:=dg b e _ (bK (show i.1<(ah b e).length by omega));omega⟩ ⟨v.1+2,by omega⟩):=by
    intro i;have w:av b e p ⟨i.1+2,by omega⟩=⟨(ah b e)[i.1]'(by omega)+2,by have:=dg b e _ (bK (show i.1<(ah b e).length by omega));omega⟩:=(by apply M;unfold av;have t:¬(i.1+2<2):=(by omega);have s:i.1+2 < m+2:=(by omega);simp only[t,s,↓aE];have g:i.1+2-2=i.1:=(by omega);simp only[g]);simp_rw[w];have x:∀j:K m,av d h q ⟨j.1+2,by omega⟩=⟨(ah d h)[j.1]'(by omega)+2,by have:=dg d h _ (bK (show j.1<(ah d h).length by omega));omega⟩:=(by intro j;apply M;unfold av;have t:¬(j.1+2<2):=(by omega);have s:j.1+2 < m+2:=(by omega);simp only[t,s,↓aE];have g:j.1+2-2=j.1:=(by omega);simp only[g]);simp_rw[x]
    exact o (fun v=>Y (y _ ⟨v.1+2,by omega⟩)) (fun v L=>by
     rw[(E v).mp L _];rfl)
   simp_rw[z];exact n (fun u=>∑v:K d.length,Y (y ⟨u.1+2,by omega⟩ ⟨v.1+2,by omega⟩)) (fun u I=>aX (fun v _=>by rw[(F u).mp I _];rfl))
lemma oj {a b:J U}{d c:J Z}{m:Z}(e:(ah a d).length=m)(f:(ah b c).length=m)(r:d.length=a.count W)(q:∀k∈d,1<=k)(g:c.length=b.count W)(j:∀k∈c,1<=k){y:K (a.length+4)->K (b.length+4)->U}(v:g8 a y)(t:j3 b y):g7 (bh e f y)<->g7 y:=by obtain⟨l,n,s,p⟩:=vl e f y;obtain⟨i,z,u,w,x⟩:=mQ e f r q g j v t;have h:aw (c6 (bh e f y))=aw (c6 y):=(by unfold aw;rw[i 0,i 1]);have o:aw (cA (bh e f y))=aw (cA y):=(by unfold aw;rw[u 0,u 1]);unfold g7;simp only[l,n,s,p,i,z,u,w,h,o,x]
def cj {m:Z}(x:K (m+4)->K (m+4)->U):J U:=cl (fun i:K m=>decide (∃j:K (m+4),x ⟨i.1+2,by omega⟩ j=V))
def cf {m:Z}(x:K (m+4)->K (m+4)->U):J U:=cl (fun j:K m=>decide (∃i:K (m+4),x i ⟨j.1+2,by omega⟩=V))
lemma vo {a d:J U}{c e:J Z}{m:Z}(q:(ah a c).length=m)(w:(ah d e).length=m)(p:e.length=d.count W)(s:∀k∈e,1<=k){y:K (a.length+4)->K (d.length+4)->U}(o:g8 a y):cj (bh q w y)=bU W a c:=by apply ej;{rw[cj,ds,<-dJ,q]};{intro i t A;rw[cj,ds]at t;simp only[cj,eM];have f:i<(ah a c).length:=(by omega);rw[mr a c i f];let u:K a.length:=⟨(ah a c)[i]'f,dg a c _ (bK f)⟩;have b:av a c q ⟨i+2,by omega⟩=⟨u.1+2,by omega⟩:=(by apply M;unfold av;have B:¬(i+2<2):=(by omega);have F:i+2 < m+2:=(by omega);simp only[B,F,↓aE];have n:i+2-2=i:=(by omega);simp only[n,u]);cases x:a[u.1]'u.2;{rw[d9];rintro⟨j,g⟩;dsimp only[bh]at g;rw[b]at g;have h:=(o u).mp x (av d e w j);rw[h]at g;exact bC g};{rw[dj];have r:∃v:K (d.length+4),y ⟨u.1+2,by omega⟩ v=V:=(by by_contra l;push Not at l;have z:=(o u).mpr (fun v=>dh.mpr (l v));rw[x]at z;exact bC z);rcases r with⟨v,E⟩;obtain⟨j,g⟩:=gO d e w p s v;refine⟨j,?_⟩;dsimp only[bh];rw[b,g];exact E}}
lemma ry {d a:J U}{e c:J Z}{m:Z}(p:(ah d e).length=m)(w:(ah a c).length=m)(t:e.length=d.count W)(s:∀k∈e,1<=k){y:K (d.length+4)->K (a.length+4)->U}(n:j3 a y):cf (bh p w y)=bU W a c:=by apply ej;{rw[cf,ds,<-dJ,w]};{intro j r A;rw[cf,ds]at r;simp only[cf,eM];have f:j<(ah a c).length:=(by omega);rw[mr a c j f];let v:K a.length:=⟨(ah a c)[j]'f,dg a c _ (bK f)⟩;have b:av a c w ⟨j+2,by omega⟩=⟨v.1+2,by omega⟩:=(by apply M;unfold av;have E:¬(j+2<2):=(by omega);have B:j+2 < m+2:=(by omega);simp only[E,B,↓aE];have o:j+2-2=j:=(by omega);simp only[o,v]);cases x:a[v.1]'v.2;{rw[d9];rintro⟨i,g⟩;dsimp only[bh]at g;rw[b]at g;have h:=(n v).mp x (av d e p i);rw[h]at g;exact bC g};{rw[dj];have q:∃u:K (d.length+4),y u ⟨v.1+2,by omega⟩=V:=(by by_contra l;push Not at l;have z:=(n v).mpr (fun u=>dh.mpr (l u));rw[x]at z;exact bC z);rcases q with⟨u,F⟩;obtain⟨i,g⟩:=gO d e p t s u;refine⟨i,?_⟩;dsimp only[bh];rw[g,b];exact F}}
def ca:J U->Z->J Z
 | [],_=>[] | false::b,a=>a::ca b (a+1) | true::b,a=>ca b (a+1)
lemma wb (l:J U)(a:Z):(ca l a).length=l.count W:=by induction l generalizing a with | nil=>rfl | cons b d c=>cases b;{simp[ca,c]};{simp only[ca,gS (by decide:V≠W),c]}
lemma mX (l:J U)(a:Z):∀u∈ca l a,a<=u/\∃(h:u-a < l.length),l[u-a]'h=W:=by induction l generalizing a with | nil=>intro u d;simp[ca]at d | cons b j i=>cases b;{intro u d;simp only[ca,eL]at d;rcases d with rfl|d;{exact⟨c8,by simp,by simp⟩};{obtain⟨e,g,f⟩:=i (a+1) u d;refine⟨by omega,by simp;omega,?_⟩;have c:u-a=(u-(a+1))+1:=(by omega);simp only[c,cp];exact f}};{intro u d;obtain⟨e,g,f⟩:=i (a+1) u d;refine⟨by omega,by simp;omega,?_⟩;have c:u-a=(u-(a+1))+1:=(by omega);simp only[c,cp];exact f}
lemma pM (l:J U)(a:Z)(d:c9 W l):∀t (c:t+1<(ca l a).length),(ca l a)[t]'(by omega)+1<(ca l a)[t+1]'c:=by
 induction l generalizing a with
 | nil=>intro t c;simp[ca]at c
 | cons b p o=>
  cases b
  . cases p with
    | nil=>intro t c;simp[ca]at c
    | cons n i=>
     have m:n=V:=(by cases d with | cons_cons _ _ _ h _=>cases n;{exact ez (h ⟨rfl,rfl⟩)};{rfl});subst m;have j:c9 W i:=(by cases d with | cons_cons _ _ _ _ c=>{cases c with | single=>exact c9.nil | cons_cons _ _ _ _ k=>exact k});intro t c;cases t with
     | zero=>
      simp only[ca,cI,cp]
      have f:(ca i (a+1+1))[0]'(by simpa[ca]using c)∈ca i (a+1+1):=
       bK _
      have q:=(mX i (a+1+1) _ f).1;omega
     | succ t'=>have g:=o (a+1) (by cases d with | cons_cons _ _ _ _ c=>exact c) t' (by simpa[ca]using c);simpa[ca]using g
  . have e:c9 W p:=(by cases d with | single=>exact c9.nil | cons_cons _ _ _ _ c=>exact c);exact o (a+1) e
lemma lE (l:J U)(a:Z)(e:c9 W l){c d:Z}(f:c<=d)(b:d<(ca l a).length):(ca l a)[c]'(by omega)<=(ca l a)[d]'b:=by induction d with | zero=>have:c=0:=(by omega);subst this;exact c8 | succ k g=>by_cases h:c=k+1;{subst h;exact c8};{have i:=g (by omega) (by omega);have j:=pM l a e k b;omega}
lemma wc (l:J U)(a:Z)(u:Z)(d:u < l.length):a+u∈ca l a<->l[u]'d=W:=by induction l generalizing a u with | nil=>simp at d | cons b f g=>{cases u with | zero=>cases b;{simp[ca]};{simp only[ca,aY,cI,lN,iff_false];intro e;have i:=(mX f (a+1) a e).1;omega} | succ u'=>have hu':u' < f.length:=(by simp at d;omega);have c:a+(u'+1)=(a+1)+u':=(by omega);cases b;{simp only[ca,eL,cp];rw[c,<-g (a+1) u' hu'];constructor;{intro h;rcases h with k|j;{omega};{exact j}};{exact ak}};{simp only[ca,cp];rw[c];exact g (a+1) u' hu'}}
lemma pl {d:J U}{C:Z}{y:K (d.length+4)->K (C+4)->U}(n:c9 W d)(h4:g8 d y)(p1:iw y):2*(d.count W-1)<=aw (c6 y)+bH y+aw (dr y)/\(2*(d.count W-1)=aw (c6 y)+bH y+aw (dr y)->2<=d.count W->(∃h0:0 < d.length,d[0]'h0=W/\d[d.length-1]'(by omega)=W)/\(0 < C->(∀u:K (d.length+4),y u ⟨2,by omega⟩=W)->(∀u:K (d.length+4),y u ⟨C+1,by omega⟩=W)->Even (aw (c6 y))/\Even (bH y))):=by
 let e:=ca d 0;have p4:e.length=d.count W:=wb d 0
 let I:K (e.length-1)->ad (K d.length):=fun t=>
   aW.filter (fun u:K d.length=>e[t.1]'(by omega) < u.1/\u.1 < e[t.1+1]'(by omega))
 have a8:Set.PairwiseDisjoint (aW:ad (K (e.length-1))) I:=(by intro t1 _ t2 _ h3;change Disjoint (I t1) (I t2);rw[Finset.disjoint_left];intro u N g3;simp only[I,cD,aU,bZ]at N g3;have n4:=t1.2;have p0:=t2.2;rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h3)with a1|h8;{have hm:=lE d 0 n (show t1.1+1<=t2.1 by omega) (show t2.1<(ca d 0).length by dsimp only[e]at p0;omega);dsimp only[e]at N g3;omega};{have hm:=lE d 0 n (show t2.1+1<=t1.1 by omega) (show t1.1<(ca d 0).length by dsimp only[e]at n4;omega);dsimp only[e]at N g3;omega});have g:∀t (ht:t < e.length),∃a1:e[t]'ht < d.length,d[e[t]'ht]'a1=W:=by intro t ht;obtain⟨_,a1,hf⟩:=mX d 0 (e[t]'ht) (bK ht);exact⟨by simpa using a1,by simpa using hf⟩
 have e1:∀t:K (e.length-1),e[t.1]'(by have:=t.2;omega)+1 < e[t.1+1]'(by have:=t.2;omega):=
   fun t=>pM d 0 n t.1 (show t.1+1<(ca d 0).length by have:=t.2;dsimp only[e]at this;omega)
 have m:∀(t:K (e.length-1))(u:K d.length)(v:K (C+4)),u∈I t->y ⟨u.1+2,by have:=u.2;omega⟩ v=V->∃(u':K d.length)(v':K (C+4)),u'∈I t/\(u'≠u\/v'≠v)/\nF (R:=d.length+4) (C:=C+4) (⟨u.1+2,by have:=u.2;omega⟩,v) (⟨u'.1+2,by have:=u'.2;omega⟩,v')/\y ⟨u'.1+2,by have:=u'.2;omega⟩ v'=V:=(by intro t u v hu p3;have d3:=t.2;simp only[I,cD,aU,bZ]at hu;obtain⟨q,L,b2⟩:=p1 (⟨u.1+2,by have:=u.2;omega⟩,v);rw[p3]at b2;have F:∀(c2:Z)(a4:c2 < e.length),q.1.1≠e[c2]'a4+2:=fun c2 a4 i=>(by obtain⟨a1,hf⟩:=g c2 a4;have e3:q.1=⟨e[c2]'a4+2,by omega⟩:=M i;rw[e3,(h4 ⟨e[c2]'a4,a1⟩).mp hf q.2]at b2;exact bC b2);have n0:e[t.1]'(by omega)+2 < q.1.1:=(by have S:e[t.1]'(by omega)+2<=q.1.1:=(by rcases L with⟨h1,_⟩|⟨_,h2|h2⟩;{have:=al aP h1;dsimp only at this;omega};{dsimp only at h2;omega};{dsimp only at h2;omega});have h3:=F t.1 (by omega);omega);have m3:q.1.1 < e[t.1+1]'(by omega)+2:=(by have A:q.1.1<=e[t.1+1]'(by omega)+2:=(by rcases L with⟨h1,_⟩|⟨_,h2|h2⟩;{have:=al aP h1;dsimp only at this;omega};{dsimp only at h2;omega};{dsimp only at h2;omega});have h3:=F (t.1+1) (by omega);omega);obtain⟨h9,_⟩:=g (t.1+1) (by omega);let u':K d.length:=⟨q.1.1-2,by omega⟩;have b1:(⟨u'.1+2,by omega⟩:K (d.length+4))=q.1:=M (by dsimp only[u'];omega);refine⟨u',q.2,?_,?_,?_,?_⟩;{simp only[I,cD,aU,bZ,u'];omega};{rcases L with⟨_,h2|h2⟩|⟨_,h2|h2⟩<;>dsimp only at h2;{right;intro i;have:=al aP i;omega};{right;intro i;have:=al aP i;omega};{left;intro i;have:=al aP i;dsimp only[u']at this;omega};{left;intro i;have:=al aP i;dsimp only[u']at this;omega}};{rw[b1];exact L};{rw[b1];exact b2});have P:∀t:K (e.length-1),2<=∑u∈I t,bY y u:=(by intro t;obtain⟨h9,_⟩:=g (t.1+1) (by omega);have k0:=e1 t;let j:K d.length:=⟨e[t.1]'(by omega)+1,by omega⟩;have e2:j∈I t:=(by simp only[I,cD,aU,bZ,j];omega);have b3:d[j.1]'j.2=V:=(by cases hb:d[j.1]'j.2;{have j2:j.1∈e:=(by have:=(wc d 0 j.1 j.2).mpr hb;simpa using this);obtain⟨s,hs,j1⟩:=n9.mp j2;have d3:=t.2;by_cases h7:s<=t.1;{have hm:=lE d 0 n h7 (show t.1<(ca d 0).length by dsimp only[e]at d3;omega);dsimp only[j,e]at j1 k0 ⊢;omega};{have hm:=lE d 0 n (show t.1+1<=s by omega) hs;dsimp only[j,e]at j1 k0 ⊢;omega}};{rfl});have d1:∃v0:K (C+4),y ⟨j.1+2,by omega⟩ v0=V:=(by by_contra hno';push Not at hno';have hf:=(h4 j).mpr (fun v=>dh.mpr (hno' v));rw[b3]at hf;exact bC hf);rcases d1 with⟨v0,T⟩;obtain⟨u1,v1,g1,a2,_,a5⟩:=m t j v0 e2 T;have d0:∑u∈I t,bY y u=∑p∈I t ×ˢ (aW:ad (K (C+4))),Y (y ⟨p.1.1+2,by omega⟩ p.2):=(by rw[Finset.sum_product];rfl);rw[d0];have B:(j,v0)≠(u1,v1):=(by intro i;rcases a2 with h'|h';{exact h' (al ik i).symm};{exact h' (al jV i).symm});have c4:({(j,v0),(u1,v1)}:ad (K d.length×K (C+4))) ⊆ I t ×ˢ aW:=(by intro p hp;simp only[gR,gq]at hp;rcases hp with rfl|rfl<;>simp[wk,e2,g1]);have A:=ij (f:=fun p:K d.length×K (C+4)=>Y (y ⟨p.1.1+2,by omega⟩ p.2)) c4;rw[jS B,T,a5]at A;exact A)
 have l0:2*(e.length-1)<=∑u∈aW.biUnion I,bY y u:=by
   rw[pY a8]
   calc 2*(e.length-1)
      =∑_t:K (e.length-1),2:=by simp[Nat.mul_comm]
     _ <= ∑t:K (e.length-1),∑u∈I t,bY y u:=
         jU (fun t _=>P t)
 have h6:∑u∈aW.biUnion I,bY y u<=∑u:K d.length,bY y u:=
   ij (ex _)
 rw[<-mS y];refine⟨by omega,?_⟩;intro i p5;have m2:∑u∈aW.biUnion I,bY y u=∑u:K d.length,bY y u:=by omega
 have f2:∀t:K (e.length-1),∑u∈I t,bY y u=2:=by
   by_contra g0;push Not at g0;rcases g0 with⟨t0,p6⟩;have h8:2<∑u∈I t0,bY y u:=by have:=P t0;omega
   have a3:∑_t:K (e.length-1),2<∑t:K (e.length-1),∑u∈I t,bY y u:=
     Finset.sum_lt_sum (fun t _=>P t) ⟨t0,aU t0,h8⟩
   rw[<-pY a8]at a3;simp only[pP,Finset.card_univ,Fintype.card_fin,smul_eq_mul]at a3;omega
 have l:∀u:K d.length,u ∉ aW.biUnion I->bY y u=0:=by
   intro u hu
   have n1:(∑x∈aW \ aW.biUnion I,bY y x)+(∑x∈aW.biUnion I,bY y x)=∑x:K d.length,bY y x:=
     Finset.sum_sdiff (ex (aW.biUnion I))
   have d2:∑x∈aW \ aW.biUnion I,bY y x=0:=(by omega);exact nb.mp d2 u (Finset.mem_sdiff.mpr ⟨aU u,hu⟩)
 have r:0 < d.length:=(by obtain⟨a1,_⟩:=g 0 (by omega);omega);have a7:(⟨0,r⟩:K d.length) ∉ aW.biUnion I:=(by simp only[wl,aU,bZ,I,cD];rintro⟨t,h1,_⟩;omega);have E:(⟨d.length-1,by omega⟩:K d.length) ∉ aW.biUnion I:=(by simp only[wl,aU,bZ,I,cD];rintro⟨t,_,h2⟩;obtain⟨a1,_⟩:=g (t.1+1) (by omega);omega);have o:∀u:K d.length,bY y u=0->d[u.1]'u.2=W:=(by intro u h0;rw[h4 u];intro v;have A:=gu (f:=fun w:K (C+4)=>Y (y ⟨u.1+2,by omega⟩ w)) (fun _ _=>cw _) (aU v);change Y (y ⟨u.1+2,by omega⟩ v)<=bY y u at A;cases hb:y ⟨u.1+2,by omega⟩ v;{rfl};{rw[hb,iA]at A;omega});refine⟨⟨r,o ⟨0,r⟩ (l _ a7),o ⟨d.length-1,by omega⟩ (l _ E)⟩,?_⟩;intro n3 d4 f1;let rL:K d.length->Z:=fun u=>∑c:K 2,Y (c6 y u c);let rC:K d.length->Z:=fun u=>∑v:K C,Y (y ⟨u.1+2,by omega⟩ ⟨v.1+2,by omega⟩);have g2:aw (c6 y)=∑u:K d.length,rL u:=(by unfold aw am rL;simp_rw[kt];rw[iP]);have h5:bH y=∑u:K d.length,rC u:=rfl;have e4:∀u,rL u<=bY y u:=(by intro u;unfold bY rL c6;rw[kr];omega);have f0:∀u,rC u<=bY y u:=(by intro u;unfold bY rC;rw[kr];omega);have b4:∀(rF:K d.length->Z),(∀u,rF u<=bY y u)->∑u:K d.length,rF u=∑t:K (e.length-1),∑u∈I t,rF u:=fun rF A=>(by rw[<-pY a8];symm;apply gT (ex _);intro u _ hu;have:=l u hu;have:=A u;omega)
 have k:∀(rF:K d.length->Z),(∀u,rF u<=bY y u)->(∀t:K (e.length-1),∑u∈I t,rF u≠1)->Even (∑u:K d.length,rF u):=fun rF A l1=>by
   rw[b4 rF A]
   have b0:∀(s:ad (K (e.length-1)))(f:K (e.length-1)->Z),(∀a∈s,Even (f a))->Even (∑a∈s,f a):=fun s f hf=>by
     classical
     induction s using wm with | empty=>simp | insert a s ha ih=>rw[pZ ha];exact(hf a (wn a s)).add (ih (fun b hb=>hf b (wo hb)))
   apply b0;intro t _;have k1:∑u∈I t,rF u<=2:=(jU fun u _=>A u).trans (f2 t).le;have h1:=l1 t;have:∑u∈I t,rF u=0\/∑u∈I t,rF u=2:=(by omega);rcases this with h|h<;>simp[h]
 have z:∀(κ:Type)[ae κ][DecidableEq κ](f:K d.length->κ->U)(t:K (e.length-1))(j u1:K d.length)(c0 c1:κ),j∈I t->u1∈I t->(j,c0)≠(u1,c1)->f j c0=V->f u1 c1=V->2<=∑u∈I t,∑c:κ,Y (f u c):=fun κ _ _ f t j u1 c0 c1 a6 N B h0 h1=>(by rw[<-Finset.sum_product'];have c4:({(j,c0),(u1,c1)}:ad (K d.length×κ)) ⊆ I t ×ˢ aW:=fun p hp=>(by simp only[gR,gq]at hp;rcases hp with rfl|rfl<;>simp[wk,a6,N]);have S:=ij (f:=fun p:K d.length×κ=>Y (f p.1 p.2)) c4;rw[jS B,h0,h1]at S;exact S);rw[g2,h5];refine⟨k rL e4 fun t h1=>?_,k rC f0 fun t h1=>?_⟩
 . have d1:∃j∈I t,∃c0:K 2,c6 y j c0=V:=by
     by_contra hno';push Not at hno';have h0:∑u∈I t,rL u=0:=aX fun u hu=>aX fun c _=>by rw[dh.mpr (hno' u hu c)];rfl
     omega
   rcases d1 with⟨j,a6,c0,m1⟩;obtain⟨u1,v1,N,a2,c3,a5⟩:=m t j ⟨c0.1,by omega⟩ a6 m1
   have a0:v1.1<2:=by
     have hle2':v1.1<=2:=by
       rcases c3 with⟨_,h2|h2⟩|⟨h1',_⟩<;>dsimp only at *
       . have:=c0.2;omega
       . have:=c0.2;omega
       . have:=al aP h1';dsimp only at this;have:=c0.2;omega
     by_contra S;rw[show v1=⟨2,by omega⟩from M (by dsimp only;omega),d4]at a5;exact bC a5
   have B:(j,c0)≠(u1,⟨v1.1,a0⟩):=fun i=>(by rcases a2 with h'|h';exact h' (al ik i).symm;exact h' (M (al (fun p=>p.2.1) i).symm));have S:=z (K 2) (c6 y) t j u1 c0 ⟨v1.1,a0⟩ a6 N B m1 a5;change 2<=∑u∈I t,rL u at S;omega
 . have d1:∃j∈I t,∃v0:K C,y ⟨j.1+2,by omega⟩ ⟨v0.1+2,by omega⟩=V:=by
     by_contra hno';push Not at hno';have h0:∑u∈I t,rC u=0:=aX fun u hu=>aX fun v _=>by rw[dh.mpr (hno' u hu v)];rfl
     omega
   rcases d1 with⟨j,a6,v0,T⟩;have l2:0 < v0.1:=(by by_contra h0;rw[show(⟨v0.1+2,by omega⟩:K (C+4))=⟨2,by omega⟩from M (by dsimp only;omega),d4]at T;exact bC T);have m4:v0.1+1 < C:=(by by_contra S;have:=v0.2;rw[show(⟨v0.1+2,by omega⟩:K (C+4))=⟨C+1,by omega⟩from M (by dsimp only;omega),f1]at T;exact bC T);obtain⟨u1,v1,N,a2,c3,a5⟩:=m t j ⟨v0.1+2,by omega⟩ a6 T
   have n2:2<=v1.1/\v1.1 < C+2:=by
     rcases c3 with⟨_,h2|h2⟩|⟨h1',_⟩<;>dsimp only at *
     . omega
     . omega
     . have:=al aP h1';dsimp only at this;omega
   let c1:K C:=⟨v1.1-2,by omega⟩;have B:(j,v0)≠(u1,c1):=fun i=>(by rcases a2 with h'|h';exact h' (al ik i).symm;exact h' (M (by have:=al (fun p=>p.2.1) i;dsimp only[c1]at this ⊢;omega)));have p2:y ⟨u1.1+2,by omega⟩ ⟨c1.1+2,by omega⟩=V:=(by rw[show(⟨c1.1+2,by omega⟩:K (C+4))=v1 from M (by dsimp only[c1];omega)];exact a5);have S:=z (K C) (fun u v=>y ⟨u.1+2,by omega⟩ ⟨v.1+2,by omega⟩) t j u1 v0 c1 a6 N B T p2;change 2<=∑u∈I t,rC u at S;omega
lemma rP {b a:J U}{y:K (b.length+4)->K (a.length+4)->U}(L:c9 W b)(N:c9 W a)(w:g8 b y)(A:j3 a y)(P:iw y)(a4:g7 y)(hk:1<=bH y):(b.count W-1)+(a.count W-1)<=4:=by
 have h4:=pk a4;have a6:=pl L w P;have F:=l5 P;have R:g8 a (fun j i=>y i j):=A;have I:=pl N R F;have t:aw (c6 (fun j i=>y i j))=aw (cA y):=rfl;have r:aw (dr (fun j i=>y i j))=aw (dE y):=rfl;have p:bH (fun j i=>y i j)=bH y:=(by unfold bH;rw[dY]);rw[t,r,p]at I;by_contra a7;push Not at a7;have a2:2*(b.count W-1)<=10-bH y:=(by omega);have a1:2*(a.count W-1)<=10-bH y:=(by omega);have a3:(b.count W-1)+(a.count W-1)=5:=(by omega);have a0:2*(b.count W-1)=aw (c6 y)+bH y+aw (dr y):=(by omega);have E:2*(a.count W-1)=aw (cA y)+bH y+aw (dE y):=(by omega);have b0:bv (e9 y)=0:=(by omega);have T:2<=b.count W:=(by omega);have S:2<=a.count W:=(by omega);obtain⟨⟨c,a5,n⟩,B⟩:=a6.2 a0 T;obtain⟨⟨d,a8,l⟩,z⟩:=I.2 E S
 have x:∀u:K (b.length+4),y u ⟨2,by omega⟩=W:=
  (A ⟨0,d⟩).mp a8
 have m:∀u:K (b.length+4),y u ⟨a.length+1,by omega⟩=W:=by
  have h:=(A ⟨a.length-1,by omega⟩).mp l;intro u
  have q:(⟨a.length-1+2,by omega⟩:K (a.length+4))=⟨a.length+1,by omega⟩:=
   M (by dsimp only;omega)
  simpa only[q]using h u
 have s:∀v:K (a.length+4),y ⟨2,by omega⟩ v=W:=
  (w ⟨0,c⟩).mp a5
 have f:∀v:K (a.length+4),y ⟨b.length+1,by omega⟩ v=W:=by
  have h:=(w ⟨b.length-1,by omega⟩).mp n;intro v
  have q:(⟨b.length-1+2,by omega⟩:K (b.length+4))=⟨b.length+1,by omega⟩:=
   M (by dsimp only;omega)
  simpa only[q]using h v
 obtain⟨g,e⟩:=B d x m;obtain⟨k,_⟩:=z c s f
 have o:Even (aw (c6 y)+aw (cA y)+bH y):=
  (g.add k).add e
 have h5:aw (c6 y)+aw (cA y)+bH y=5:=(by omega);rw[h5]at o;exact(by decide:¬ Even 5) o
def bJ (k:Z):Z:=if k=5 then 5 else if k=3 then 7 else 8
lemma p9 (l:J U):bE W l=(aW.filter (fun u:K l.length=>l[u.1]'u.2=V)).card:=by have f:l.count W+l.count V=l.length:=(by induction l with | nil=>simp | cons b a e=>cases b<;>simp<;>omega);have c:∀l:J U,(aW.filter (fun u:K l.length=>l[u.1]'u.2=V)).card=l.count V:=(by intro l;induction l with | nil=>simp | cons b a e=>rw[q3];change(∑i:K (a.length+1),if(b::a)[i.1]'i.2=V then 1 else 0)=(b::a).count V;rw[Fin.sum_univ_succ];have d:(∑i:K a.length,if(b::a)[i.succ.1]'i.succ.2=V then 1 else 0)=(aW.filter (fun u:K a.length=>a[u.1]'u.2=V)).card:=(by rw[q3];rfl);rw[d,e];cases b<;>simp[n5]);have g:=c l;unfold bE;omega
lemma th {a:J U}{C:Z}{y:K (a.length+4)->K (C+4)->U}(e:g8 a y):bE W a<=aw (c6 y)+bH y+aw (dr y):=by
 rw[p9,<-mS y]
 calc (aW.filter (fun u:K a.length=>a[u.1]'u.2=V)).card
   =∑_u∈aW.filter (fun u:K a.length=>a[u.1]'u.2=V),1:=by simp
   _ <= ∑u∈aW.filter (fun u:K a.length=>a[u.1]'u.2=V),bY y u:=(by apply jU;intro u g;simp only[cD,aU,bZ]at g;have d:∃v:K (C+4),y ⟨u.1+2,by omega⟩ v=V:=(by by_contra c;push Not at c;have h:=(e u).mpr (fun v=>dh.mpr (c v));rw[g]at h;exact bC h);rcases d with⟨v,i⟩;have b:=gu (f:=fun w:K (C+4)=>Y (y ⟨u.1+2,by omega⟩ w)) (fun _ _=>cw _) (aU v);rw[i,iA]at b;exact b)
   _ <= ∑u:K a.length,bY y u:=ij (ex _)
lemma jI {a:J U}{C:Z}{y:K (a.length+4)->K (C+4)->U}(a1:g8 a y)(b4:iw y)(c1:g7 y){k:Z}(hk:bH y=k)(c0:k=1\/k=2\/k=3\/k=5):bE W a<=bJ k:=by
 have h4:=pk c1;have I:=th a1;rw[hk]at h4 I;rcases c0 with rfl|rfl|rfl|rfl
 ·
   simp only[bJ,q4,↓ag];by_cases c4:aw (c6 y)+aw (dr y)<=7;{omega}
   . have d0:aw (c6 y)=4:=(by omega);have d1:aw (dr y)=4:=(by omega);have b3:aw (cA y)=0:=(by omega);have b1:aw (dE y)=0:=(by omega);have T:∃b:K a.length,∃e:K C,y ⟨b.1+2,by omega⟩ ⟨e.1+2,by omega⟩=V:=(by by_contra o;push Not at o;have h0:bH y=0:=aX (fun u _=>aX (fun v _=>by rw[dh.mpr (o u v)];rfl));omega);rcases T with⟨b,e,E⟩;obtain⟨q,r,g⟩:=b4 (⟨b.1+2,by omega⟩,⟨e.1+2,by omega⟩);rw[E]at g
     have c:q.1=⟨b.1+2,by omega⟩:=by
      by_contra a8;have d:q.2=⟨e.1+2,by omega⟩:=(by rcases r with⟨h1,_⟩|⟨N,_⟩;{exact ez (a8 h1.symm)};{exact N.symm});by_cases a6:q.1.1<2
      . let n:K 2:=⟨q.1.1,a6⟩
        have P:Y (cA y e n)<=am (cA y) n:=
          gu (f:=fun j:K C=>Y (cA y j n)) (fun _ _=>cw _) (aU e)
        have F:cA y e n=V:=(by dsimp only[cA,n];have hq1':(⟨q.1.1,by omega⟩:K (a.length+4))=q.1:=M rfl;rw[hq1',<-d];exact g);rw[F,iA]at P;unfold aw at b3;rcases cF n with hc|hc<;>rw[hc]at P<;>omega
      . by_cases c3:q.1.1 < a.length+2;{let u1:K a.length:=⟨q.1.1-2,by omega⟩;have A:u1≠b:=fun h=>a8 (M (by have:=al aP h;dsimp only[u1]at this ⊢;omega));have x:bH y=∑p:K a.length×K C,Y (y ⟨p.1.1+2,by omega⟩ ⟨p.2.1+2,by omega⟩):=(by rw[ew];rfl);have l:=ij (f:=fun p:K a.length×K C=>Y (y ⟨p.1.1+2,by omega⟩ ⟨p.2.1+2,by omega⟩)) (ex {(b,e),(u1,e)});have a5:(b,e)≠(u1,e):=fun h=>A (al ik h).symm;rw[jS a5,E]at l;have i:y ⟨u1.1+2,by omega⟩ ⟨e.1+2,by omega⟩=V:=(by have:(⟨u1.1+2,by omega⟩:K (a.length+4))=q.1:=M (by dsimp only[u1];omega);rw[this,<-d];exact g);rw[i,iA]at l;rw[<-x]at l;omega}
        . have b0:=q.1.2;let n:K 2:=⟨a.length+3-q.1.1,by omega⟩
          have R:Y (dE y e n)<=am (dE y) n:=
           gu (f:=fun j:K C=>Y (dE y j n)) (fun _ _=>cw _) (aU e)
          have B:dE y e n=V:=by
           dsimp only[dE,n]
           have hq1':(⟨a.length+3-(a.length+3-q.1.1),by omega⟩:K (a.length+4))=q.1:=
            M (by dsimp only;omega)
           rw[hq1',<-d];exact g
          rw[B,iA]at R;unfold aw at b1;rcases cF n with hc|hc<;>rw[hc]at R<;>omega
     have L:q.2≠⟨e.1+2,by omega⟩:=(by rcases r with⟨_,N|N⟩|⟨_,N|N⟩;{intro h;have:=al aP h;dsimp only at N this;omega};{intro h;have:=al aP h;dsimp only at N this;omega};{have:=al aP c;dsimp only at N this;omega};{have:=al aP c;dsimp only at N this;omega});have a2:2<=bY y b:=(by unfold bY;have l:=ij (f:=fun w:K (C+4)=>Y (y ⟨b.1+2,by omega⟩ w)) (ex {⟨e.1+2,by omega⟩,q.2});have z:y ⟨b.1+2,by omega⟩ q.2=V:=(by rw[<-c];exact g);rw[jS L.symm,E,z]at l;exact l);have m:a[b.1]'b.2=V:=(by cases hb:a[b.1]'b.2;{have:=(a1 b).mp hb ⟨e.1+2,by omega⟩;rw[E]at this;exact bC this};{rfl});rw[p9];let S:=aW.filter (fun u:K a.length=>a[u.1]'u.2=V);have t:b∈S:=by simp[S,m]
     have a4:S.card+1<=∑u∈S,bY y u:=by
      rw[<-Finset.add_sum_erase _ _ t]
      have c2:(S.erase b).card<=∑u∈S.erase b,bY y u:=by
        calc (S.erase b).card=∑_u∈S.erase b,1:=by simp
          _ <= ∑u∈S.erase b,bY y u:=(by apply jU;intro u hu;have a7:=Finset.mem_of_mem_erase hu;simp only[S,cD,aU,bZ]at a7;have hex':∃v:K (C+4),y ⟨u.1+2,by omega⟩ v=V:=(by by_contra hno';push Not at hno';have hf:=(a1 u).mpr (fun v=>dh.mpr (hno' v));rw[a7]at hf;exact bC hf);rcases hex' with⟨v,hv⟩;have hle':=gu (f:=fun w:K (C+4)=>Y (y ⟨u.1+2,by omega⟩ w)) (fun _ _=>cw _) (aU v);rw[hv,iA]at hle';exact hle')
      have a3:=Finset.card_erase_of_mem t;have b2:1<=S.card:=Finset.card_pos.mpr ⟨b,t⟩;omega
     have s:∑u∈S,bY y u<=∑u:K a.length,bY y u:=
      ij (ex _)
     rw[mS]at s;change S.card<=8;omega
 . simp only[bJ,kw,↓ag];omega
 . simp only[bJ,kw,↓ag];omega
 . simp only[bJ,↓ag];omega
lemma tg (l:J U)(a:c9 W l):l.count W<=bE W l+1:=by
 suffices ∀n (l:J U),l.length<=n->c9 W l->l.count W<=bE W l+1 from
  this l.length l c8 a
 intro n;induction n with | zero=>intro l m _;have f:l=[]:=fU (by omega);subst f;simp[bE] | succ n i=>{intro l m a;cases l with | nil=>simp[bE] | cons b p=>{cases p with | nil=>cases b<;>simp[bE] | cons g e=>cases b;{have k:g=V:=(by cases a with | cons_cons _ _ _ h _=>cases g;{exact ez (h ⟨rfl,rfl⟩)};{rfl});subst k;have d:c9 W e:=(by cases a with | cons_cons _ _ _ _ o=>{cases o with | single=>exact c9.nil | cons_cons _ _ _ _ j=>exact j});have ih':=i e (by simp only[bx]at m;omega) d;rw[jH,jG W V e (by decide)];simp only[iT,gS (by decide:V≠W)];omega};{have c:c9 W (g::e):=(by cases a with | cons_cons _ _ _ _ o=>exact o);have ih':=i (g::e) (by simp only[bx]at m ⊢;omega) c;rw[jG W V _ (by decide)];rw[gS (by decide:V≠W)];omega}}}
lemma oZ (l:J U)(a:c9 W l):l.length<=2*bE W l+1:=by have b:=tg l a;have c:l.count W<=l.length:=wg;unfold bE at b ⊢;omega
abbrev m6 (L:Z):=Σ r:K (L+1),Σ c:K (L+1),(K r.1->U)×(K c.1->U)×(K (r.1+4)->K (c.1+4)->U)
structure gD (k:Z)where
 c:J U
 b:J U
 y:K (c.length+4)->K (b.length+4)->U
 o:0 < c.length
 m:0 < b.length
 n:c.length<=2*bJ k+1
 l:b.length<=2*bJ k+1
 j:c9 W c
 i:c9 W b
 e:g8 c y
 d:j3 b y
 g:iw y
 f:g7 y
 h:bH y=k
lemma w5 {k:Z}{a b:gD k}(c:a.c=b.c)(d:a.b=b.b)(e:∀(i:K (a.c.length+4))(j:K (a.b.length+4)),a.y i j=b.y ⟨i.1,by rw[<-c];exact i.2⟩ ⟨j.1,by rw[<-d];exact j.2⟩):a=b:=by cases a;cases b;dsimp only at c d e;subst c;subst d;congr;funext i j;exact e i j
def mV {k:Z}(s:gD k):m6 (2*bJ k+1):=⟨⟨s.c.length,by have:=s.n;omega⟩,⟨s.b.length,by have:=s.l;omega⟩,fun u=>s.c[u.1]'u.2,fun v=>s.b[v.1]'v.2,s.y⟩
lemma w6 (k:Z):kx (@mV k):=by
 intro i g h;dsimp only[mV]at h
 have b:i.c=g.c:=by
  have a:cl (fun u:K i.c.length=>i.c[u.1]'u.2)=cl (fun u:K g.c.length=>g.c[u.1]'u.2):=
   al (fun x:m6 (2*bJ k+1)=>cl x.2.2.1) h
  rw[nc,nc]at a;exact a
 have c:i.b=g.b:=by
  have a:cl (fun v:K i.b.length=>i.b[v.1]'v.2)=cl (fun v:K g.b.length=>g.b[v.1]'v.2):=
   al (fun x:m6 (2*bJ k+1)=>cl x.2.2.2.1) h
  rw[nc,nc]at a;exact a
 cases i;cases g;dsimp only at b c h;subst b;subst c;have e:=eq_of_heq (Sigma.mk.inj_iff.mp h).2;have d:=eq_of_heq (Sigma.mk.inj_iff.mp e).2;have f:=(Prod.mk.inj (Prod.mk.inj d).2).2;subst f;rfl
noncomputable instance instFintypeValidSkel2D (k:Z):ae (gD k):=by
 classical
 exact Fintype.ofInjective (@mV k) (w6 k)
noncomputable def PM (k m:Z):Z:=bV {x:dd (m+4) // aS (aT x.1).2.2=k}
lemma vO {m:Z}(x:K (m+4)->K (m+4)->U):aS (aT x).2.2=bH x:=rfl
lemma qM (k:Z)(hk:k=1\/k=2\/k=3\/k=5)(m:Z)(hm:bJ k+1<=m):PM k m=∑d:gD k,fq (d.c.count W) (m-bE W d.c)*fq (d.b.count W) (m-bE W d.b):=by
 unfold PM;let P:=Σ d:gD k,j5 (d.c.count W) (m-bE W d.c)×j5 (d.b.count W) (m-bE W d.b);have a3:bV P=∑d:gD k,fq (d.c.count W) (m-bE W d.c)*fq (d.b.count W) (m-bE W d.b):=(by simp only[P,gv,q5,rr]);rw[<-a3];classical
 have p0:1<=m:=(by unfold bJ at hm;split_ifs at hm<;>omega);have F:∀d:gD k,bE W d.c<=bJ k/\bE W d.b<=bJ k:=(by intro d;refine⟨jI d.e d.g d.f d.h hk,?_⟩;have d4:=mb d.f;have c1:=l5 d.g;have c4:bH (fun j i=>d.y i j)=k:=(by unfold bH;rw[dY];exact d.h);exact @jI d.b _ (fun j i=>d.y i j) d.d c1 d4 _ c4 hk);have s:∀(n:J U)(hM:n.length=m)(d3:(ah (aA W n).1 (aA W n).2).length=m)(u:K ((aA W n).1.length+4))(I:2<=u.1)(h2:u.1-2<(aA W n).1.length)(i':K (m+4)),av (aA W n).1 (aA W n).2 d3 i'=u->∃a5:2<=i'.1/\i'.1 < m+2,n[i'.1-2]'(by omega)=(aA W n).1[u.1-2]'h2:=(by intro n hM d3 u I h2 i' hi';have h9:=i'.2;have a5:2<=i'.1/\i'.1 < m+2:=(by have hv:=al aP hi';unfold av at hv;split_ifs at hv<;>dsimp only at hv<;>omega);refine⟨a5,?_⟩;have h5:(ah (aA W n).1 (aA W n).2)[i'.1-2]'(by omega)=u.1-2:=(by have hv:=al aP hi';unfold av at hv;simp only[show ¬(i'.1<2)by omega,show i'.1 < m+2 by omega,↓aE]at hv;omega);have he:=mr (aA W n).1 (aA W n).2 (i'.1-2) (by omega);simp only[kg]at he;have n0:n[i'.1-2]'(by omega)=(aA W n).1[(ah (aA W n).1 (aA W n).2)[i'.1-2]'(by omega)]'(dg _ _ _ (bK (by omega))):=he;rw[n0];simp only[h5]);have z:∀(x:K (m+4)->K (m+4)->U)(c:(ah (aA W (cj x)).1 (aA W (cj x)).2).length=m)(b:(ah (aA W (cf x)).1 (aA W (cf x)).2).length=m)(r:K ((aA W (cj x)).1.length+4)->K (m+4))(o:K ((aA W (cf x)).1.length+4)->K (m+4))(B:∀u,av (aA W (cj x)).1 (aA W (cj x)).2 c (r u)=u)(A:∀v,av (aA W (cf x)).1 (aA W (cf x)).2 b (o v)=v),bh c b (fun u v=>x (r u) (o v))=x:=by intro x c b r o B A;let q:=(aA W (cj x)).1;let f:=(aA W (cj x)).2;let p:=(aA W (cf x)).1;let e:=(aA W (cf x)).2;have l:=eu W (cj x);have g:=eu W (cf x);funext i j;dsimp only[bh];let u:=av q f c i;let v:=av p e b j;by_cases hu:∃(I:2<=u.1)(h2:u.1-2 < q.length),q[u.1-2]'h2=W;{rcases hu with⟨I,h2,hf⟩;have c0:∀i':K (m+4),av q f c i'=u->∀j':K (m+4),x i' j'=W:=fun i' hi' j'=>(by obtain⟨a5,E⟩:=s (cj x) (by simp[cj]) c u I h2 i' hi';rw[hf]at E;simp only[cj,eM,d9,kF]at E;have:=E j';rw[show(⟨i'.1-2+2,by omega⟩:K (m+4))=i' from M (by dsimp only;omega)]at this;exact dh.mpr this);rw[c0 (r u) (B u),c0 i rfl]};{by_cases hv:∃(I:2<=v.1)(h2:v.1-2 < p.length),p[v.1-2]'h2=W;{rcases hv with⟨I,h2,hf⟩;have c0:∀j':K (m+4),av p e b j'=v->∀i':K (m+4),x i' j'=W:=fun j' hj' i'=>(by obtain⟨a5,E⟩:=s (cf x) (by simp[cf]) b v I h2 j' hj';rw[hf]at E;simp only[cf,eM,d9,kF]at E;have:=E i';rw[show(⟨j'.1-2+2,by omega⟩:K (m+4))=j' from M (by dsimp only;omega)]at this;exact dh.mpr this);rw[c0 (o v) (A v),c0 j rfl]};{obtain⟨_,_,h8⟩:=lm q f c l.1 l.2.1 u (fun I h2=>by cases hb:q[u.1-2]'h2;exact ez (hu ⟨I,h2,hb⟩);rfl);obtain⟨_,_,h7⟩:=lm p e b g.1 g.2.1 v (fun I h2=>by cases hb:p[v.1-2]'h2;exact ez (hv ⟨I,h2,hb⟩);rfl);rw[(h8 (r u) (B u)).trans (h8 i rfl).symm,(h7 (o v) (A v)).trans (h7 j rfl).symm]}}
 let a2:{x:dd (m+4) // aS (aT x.1).2.2=k}->P:=
   fun⟨⟨x,f1,b3⟩,e4⟩=>
   let rM:=cj x;let cM:=cf x;let q:=(aA W rM).1;let f:=(aA W rM).2;let p:=(aA W cM).1;let e:=(aA W cM).2;have l:=eu W rM;have g:=eu W cM;have d1:=mg W rM;have d0:=mg W cM;have c:(ah q f).length=m:=(by rw[dJ,kg];simp[rM,cj]);have b:(ah p e).length=m:=(by rw[dJ,kg];simp[cM,cf]);have b4:0 < q.length:=(by by_contra h0;have c3:q=[]:=fU (by omega);rw[c3]at c;simp[ah]at c;omega);have e3:0 < p.length:=by by_contra h0;have c3:p=[]:=fU (by omega);rw[c3]at b;simp[ah]at b;omega
   let r:K (q.length+4)->K (m+4):=fun u=>
    fD (gO q f c l.1 l.2.1 u)
   let o:K (p.length+4)->K (m+4):=fun v=>
    fD (gO p e b g.1 g.2.1 v)
   have B:∀u,av q f c (r u)=u:=fun u=>
    gx (gO q f c l.1 l.2.1 u)
   have A:∀v,av p e b (o v)=v:=fun v=>
    gx (gO p e b g.1 g.2.1 v)
   let y:K (q.length+4)->K (p.length+4)->U:=fun u v=>x (r u) (o v)
   have a1:bh c b y=x:=
    z x c b r o B A
   have S:g8 q y:=(by intro u;have k1:u.1<(aA W rM).1.length:=u.2;obtain⟨a5,t⟩:=s rM (by simp[rM,cj]) c ⟨u.1+2,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) (r ⟨u.1+2,by omega⟩) (B _);have a4:(⟨(r ⟨u.1+2,by omega⟩).1-2+2,by omega⟩:K (m+4))=r ⟨u.1+2,by omega⟩:=M (by dsimp only;omega);have hrm_eq':rM[(r ⟨u.1+2,by omega⟩).1-2]'(by simp[rM,cj];omega)=q[u.1]'u.2:=(by simpa using t);constructor;{intro hf v;rw[hf]at hrm_eq';simp only[rM,cj,eM,d9,kF]at hrm_eq';rw[a4]at hrm_eq';exact dh.mpr (hrm_eq' (o v))};{intro d2;rw[<-hrm_eq'];simp only[rM,cj,eM,d9,kF];intro j;rw[a4];have I:=k4 (k4 a1 (r ⟨u.1+2,by omega⟩)) j;dsimp only[bh]at I;rw[B]at I;rw[<-I,d2 (av p e b j)];decide});have a0:j3 p y:=(by intro v;have l0:v.1<(aA W cM).1.length:=v.2;obtain⟨a5,w⟩:=s cM (by simp[cM,cf]) b ⟨v.1+2,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) (o ⟨v.1+2,by omega⟩) (A _);have a6:(⟨(o ⟨v.1+2,by omega⟩).1-2+2,by omega⟩:K (m+4))=o ⟨v.1+2,by omega⟩:=M (by dsimp only;omega);have hcm_eq':cM[(o ⟨v.1+2,by omega⟩).1-2]'(by simp[cM,cf];omega)=p[v.1]'v.2:=(by simpa using w);constructor;{intro hf u;rw[hf]at hcm_eq';simp only[cM,cf,eM,d9,kF]at hcm_eq';rw[a6]at hcm_eq';exact dh.mpr (hcm_eq' (r u))};{intro d2;rw[<-hcm_eq'];simp only[cM,cf,eM,d9,kF];intro i;rw[a6];have I:=k4 (k4 a1 i) (o ⟨v.1+2,by omega⟩);dsimp only[bh]at I;rw[A]at I;rw[<-I,d2 (av q f c i)];decide})
   have h6:iw y:=
    (oK c b l.1 l.2.1 b4 g.1 g.2.1 e3 S a0).mp (by rw[a1];exact b3)
   have g3:g7 y:=
    (oj c b l.1 l.2.1 g.1 g.2.1 S a0).mp (by rw[a1];exact(ol x).mpr f1)
   have g2:bH y=k:=by have h:=(mQ c b l.1 l.2.1 g.1 g.2.1 S a0).2.2.2.2;rw[a1]at h;exact h.symm.trans e4
   have j2:bE W q<=bJ k:=
    jI S h6 g3 g2 hk
   have j1:bE W p<=bJ k:=(by have d4:=mb g3;have c1:=l5 h6;have c4:bH (fun j i=>y i j)=k:=(by unfold bH;rw[dY];exact g2);exact @jI p _ (fun j i=>y i j) a0 c1 d4 _ c4 hk);have h4:q.length<=2*bJ k+1:=(by have:=oZ q d1;omega);have h3:p.length<=2*bJ k+1:=(by have:=oZ p d0;omega);let d:gD k:=⟨q,p,y,b4,e3,h4,h3,d1,d0,S,a0,h6,g3,g2⟩;have g0:f.sum=m-bE W q:=(by have I:=l.2.2.1;change f.sum+bE W q=rM.length at I;simp only[rM,cj,ds]at I;omega);have f2:e.sum=m-bE W p:=by have I:=g.2.2.1;change e.sum+bE W p=cM.length at I;simp only[cM,cf,ds]at I;omega
   ⟨d,⟨f,l.1,l.2.1,g0⟩,⟨e,g.1,g.2.1,f2⟩⟩
 let T:P->{x:dd (m+4) // aS (aT x.1).2.2=k}:=
   fun⟨d,⟨f,N,l,c2⟩,⟨e,L,g,e2⟩⟩=>
   have m1:=(F d).1;have n2:=(F d).2;have c:(ah d.c f).length=m:=(by have b1:=jy W d.c f d.j N l;have hp:=eu W (bU W d.c f);rw[b1]at hp;dsimp only at hp;rw[dJ];omega);have b:(ah d.b e).length=m:=(by have b1:=jy W d.b e d.i L g;have hp:=eu W (bU W d.b e);rw[b1]at hp;dsimp only at hp;rw[dJ];omega);let x:=bh c b d.y
   have b3:dc x:=
    (oK c b N l d.o L g d.m d.e d.d).mpr d.g
   have f1:hE (m+2) 5 x:=
    (ol x).mp ((oj c b N l L g d.e d.d).mpr d.f)
   have e4:aS (aT x).2.2=k:=by rw[vO,(mQ c b N l L g d.e d.d).2.2.2.2,d.h]
   ⟨⟨x,f1,b3⟩,e4⟩
 apply ey
 refine {
    toFun:=a2
    invFun:=T
    left_inv:=?_
    right_inv:=?_ }
 . rintro⟨⟨x,f1,b3⟩,e4⟩;apply b9;apply b9;dsimp only[T,a2]
   exact z x _ _ _ _
    (fun u=>gx (gO _ _ _ (eu W (cj x)).1 (eu W (cj x)).2.1 u))
    (fun v=>gx (gO _ _ _ (eu W (cf x)).1 (eu W (cf x)).2.1 v))
 . rintro⟨d,⟨f,N,l,c2⟩,⟨e,L,g,e2⟩⟩;have m1:=(F d).1;have n2:=(F d).2;have c:(ah d.c f).length=m:=(by have b1:=jy W d.c f d.j N l;have hp:=eu W (bU W d.c f);rw[b1]at hp;dsimp only at hp;rw[dJ];omega);have b:(ah d.b e).length=m:=by have b1:=jy W d.b e d.i L g;have hp:=eu W (bU W d.b e);rw[b1]at hp;dsimp only at hp;rw[dJ];omega
   have g1:cj (bh c b d.y)=bU W d.c f:=
    vo c b L g d.e
   have f0:cf (bh c b d.y)=bU W d.b e:=
    ry c b N l d.d
   have a7:aA W (cj (bh c b d.y))=(d.c,f):=(by rw[g1];exact jy W d.c f d.j N l);have a8:aA W (cf (bh c b d.y))=(d.b,e):=by rw[f0];exact jy W d.b e d.i L g
   have R:(a2 (T ⟨d,⟨f,N,l,c2⟩,⟨e,L,g,e2⟩⟩)).1=d:=by
    refine w5 (by dsimp only[a2,T];exact al ik a7)
     (by dsimp only[a2,T];exact al ik a8) (fun i j=>by
      dsimp only[a2,T,bh]
      have m4:(aA W (cj (bh c b d.y))).1=d.c:=
        al ik a7
      have n3:(aA W (cj (bh c b d.y))).2=f:=
        al jV a7
      have n1:(aA W (cf (bh c b d.y))).1=d.b:=
        al ik a8
      have k0:(aA W (cf (bh c b d.y))).2=e:=
        al jV a8
      have n4:=gx (gO (aA W (cj (bh c b d.y))).1 (aA W (cj (bh c b d.y))).2 (by rw[dJ,kg,cj,ds])
        (eu W _).1 (eu W _).2.1 i)
      have m2:=gx (gO (aA W (cf (bh c b d.y))).1 (aA W (cf (bh c b d.y))).2 (by rw[dJ,kg,cf,ds])
        (eu W _).1 (eu W _).2.1 j)
      have e1:∀(s1 s2:J U)(l1 l2:J Z)(hs:s2=s1)(hl:l2=l1)(a:K (m+4))(I:(ah s1 l1).length=m)(h2:(ah s2 l2).length=m),(av s1 l1 I a).1=(av s2 l2 h2 a).1:=fun s1 s2 l1 l2 hs hl a I h2=>by subst hs;subst hl;rfl
      apply cJ d.y;{exact M ((e1 _ _ _ _ m4 n3 _ c _).trans (al aP n4))}
      . exact M ((e1 _ _ _ _ n1 k0 _ b _).trans (al aP m2)))
   refine Sigma.ext R ?_;have b2:(a2 (T ⟨d,⟨f,N,l,c2⟩,⟨e,L,g,e2⟩⟩)).2.1.1=f:=(by dsimp only[a2,T];exact al jV a7);have b0:(a2 (T ⟨d,⟨f,N,l,c2⟩,⟨e,L,g,e2⟩⟩)).2.2.1=e:=(by dsimp only[a2,T];exact al jV a8);generalize hf:a2 (T ⟨d,⟨f,N,l,c2⟩,⟨e,L,g,e2⟩⟩)=m3 at R b2 b0;rcases m3 with⟨sk',⟨rLs',_,_,_⟩,⟨cLs',_,_,_⟩⟩;dsimp only at R b2 b0;subst R;subst b2;subst b0;rfl
lemma jq (k:Z)(q:k=1\/k=2\/k=3\/k=5):∃P:ab aa,P.natDegree<=4/\∀m:Z,bJ k+1<=m->(PM k m:aa)=P.eval (m:aa):=by
 have e:1<=k:=by rcases q with rfl|rfl|rfl|rfl<;>omega
 have f:∀a:gD k,∃b:ab aa,b.natDegree<=4/\∀m:Z,bJ k+1<=m->((fq (a.c.count W) (m-bE W a.c)*fq (a.b.count W) (m-bE W a.b):Z):aa)=b.eval (m:aa):=by
  intro a;obtain⟨s,o,d⟩:=oy (bE W a.c) (a.c.count W);obtain⟨t,g,c⟩:=oy (bE W a.b) (a.b.count W)
  have p:(a.c.count W-1)+(a.b.count W-1)<=4:=
    rP a.j a.i a.e a.d a.g a.f (by rw[a.h];exact e)
  have v:bE W a.c<=bJ k:=
    jI a.e a.g a.f a.h q
  have u:bE W a.b<=bJ k:=(by have h:=mb a.f;have l:=l5 a.g;have n:bH (fun j i=>a.y i j)=k:=(by unfold bH;rw[dY];exact a.h);exact @jI a.b _ (fun j i=>a.y i j) a.d l h _ n q);refine⟨s*t,?_,fun m r=>?_⟩
  . calc (s*t).natDegree<=s.natDegree+t.natDegree:=io
     _ <= (a.c.count W-1)+(a.b.count W-1):=by omega
     _ <= 4:=p
  . rw[wp,d m (by omega),c m (by omega),lM]
 choose b hQ_deg hQ_eq using f
 refine⟨∑a:gD k,b a,?_,fun m r=>?_⟩;{exact(Polynomial.natDegree_sum_le aW b).trans (Finset.sup_le (fun a _=>hQ_deg a))};{rw[qM k q m r,Nat.cast_sum,Polynomial.eval_finsetSum];exact ao rfl (fun a _=>hQ_eq a m r)}
def hO (A:aZ):U:=(A 0 0==A 0 1)||(A 0 0==A 1 0)
def hK (A:aZ):U:=!((A 1 0==A 0 0)||(A 1 0==A 1 1))
def hJ (A:aZ):U:=!((A 0 1==A 0 0)||(A 0 1==A 1 1))
def gJ (A:aZ):U:=!((A 1 1==A 0 1)||(A 1 1==A 1 0))
def aV {m:Z}(C:aM m)(i j:K m):U:=decide (∃a b:K m,((i=a/\(j.1+1=b.1\/b.1+1=j.1))\/(j=b/\(i.1+1=a.1\/a.1+1=i.1)))/\C a b=C i j)
def fF (b a:K 2->U)(d e:U){m:Z}(h:1<=m)(g f:K m->U)(S:aG m):Prop:=(d=V->S ⟨0,by omega⟩ 0=b 0)/\(e=V->S ⟨m-1,by omega⟩ 0=a 0)/\(∀i:K m,f i=V->S i 1=g i)/\(∀i:K m,∀c:K 2,S i c.rev=S i c\/(if h0:i.1=0 then b c else S ⟨i.1-1,by omega⟩ c)=S i c\/(if h1:i.1+1=m then a c else S ⟨i.1+1,by omega⟩ c)=S i c\/(c=1/\g i=S i c))
def dU {m:Z}(a:2<=m)(C:aM m)(i:K m):U:=decide (0 < i.1/\i.1+1 < m/\aV C i ⟨0,by omega⟩=W)
def dV {m:Z}(a:2<=m)(C:aM m)(i:K m):U:=decide (0 < i.1/\i.1+1 < m/\aV C i ⟨m-1,by omega⟩=W)
def dW {m:Z}(a:2<=m)(C:aM m)(j:K m):U:=decide (0 < j.1/\j.1+1 < m/\aV C ⟨0,by omega⟩ j=W)
def dT {m:Z}(a:2<=m)(C:aM m)(j:K m):U:=decide (0 < j.1/\j.1+1 < m/\aV C ⟨m-1,by omega⟩ j=W)
def fk {m:Z}(C:aM m):Prop:=∀i j:K m,0 < i.1->i.1+1 < m->0 < j.1->j.1+1 < m->aV C i j=V
def k5 {m:Z}(f:2<=m)(e b a d:aZ)(L R T B:aG m)(C:aM m):Prop:=hO e=V/\hO b=V/\hO a=V/\hO d=V/\(gJ e=V->L ⟨0,by omega⟩ 1=e 1 1\/T ⟨0,by omega⟩ 1=e 1 1)/\(gJ b=V->R ⟨0,by omega⟩ 1=b 1 1\/T ⟨m-1,by omega⟩ 1=b 1 1)/\(gJ a=V->L ⟨m-1,by omega⟩ 1=a 1 1\/B ⟨0,by omega⟩ 1=a 1 1)/\(gJ d=V->R ⟨m-1,by omega⟩ 1=d 1 1\/B ⟨m-1,by omega⟩ 1=d 1 1)/\fF (fun c=>e 1 c) (fun c=>a 1 c) (hK e) (hK a) (by omega) (fun i=>C i ⟨0,by omega⟩) (dU f C) L/\fF (fun c=>b 1 c) (fun c=>d 1 c) (hK b) (hK d) (by omega) (fun i=>C i ⟨m-1,by omega⟩) (dV f C) R/\fF (fun r=>e r 1) (fun r=>b r 1) (hJ e) (hJ b) (by omega) (fun j=>C ⟨0,by omega⟩ j) (dW f C) T/\fF (fun r=>a r 1) (fun r=>d r 1) (hJ a) (hJ d) (by omega) (fun j=>C ⟨m-1,by omega⟩ j) (dT f C) B/\fk C/\(aV C ⟨0,by omega⟩ ⟨0,by omega⟩=W->L ⟨0,by omega⟩ 1=C ⟨0,by omega⟩ ⟨0,by omega⟩\/T ⟨0,by omega⟩ 1=C ⟨0,by omega⟩ ⟨0,by omega⟩)/\(aV C ⟨0,by omega⟩ ⟨m-1,by omega⟩=W->R ⟨0,by omega⟩ 1=C ⟨0,by omega⟩ ⟨m-1,by omega⟩\/T ⟨m-1,by omega⟩ 1=C ⟨0,by omega⟩ ⟨m-1,by omega⟩)/\(aV C ⟨m-1,by omega⟩ ⟨0,by omega⟩=W->L ⟨m-1,by omega⟩ 1=C ⟨m-1,by omega⟩ ⟨0,by omega⟩\/B ⟨0,by omega⟩ 1=C ⟨m-1,by omega⟩ ⟨0,by omega⟩)/\(aV C ⟨m-1,by omega⟩ ⟨m-1,by omega⟩=W->R ⟨m-1,by omega⟩ 1=C ⟨m-1,by omega⟩ ⟨m-1,by omega⟩\/B ⟨m-1,by omega⟩ 1=C ⟨m-1,by omega⟩ ⟨m-1,by omega⟩)
lemma ki {m:Z}(hm:2<=m)(g S P BR:aZ)(L R T B:aG m)(C:aM m):(∀u v:K 2,∃q:K (m+4)×K (m+4),Adj (⟨u.1,by omega⟩,⟨v.1,by omega⟩) q/\ax g S P BR L R T B C q.1 q.2=g u v)<->(hO g=V/\(hK g=V->L ⟨0,by omega⟩ 0=g 1 0)/\(hJ g=V->T ⟨0,by omega⟩ 0=g 0 1)/\(gJ g=V->L ⟨0,by omega⟩ 1=g 1 1\/T ⟨0,by omega⟩ 1=g 1 1)):=by
 let x:=ax g S P BR L R T B C;let k:K (m+4):=⟨0,by omega⟩;let j:K (m+4):=⟨1,by omega⟩;let n:K (m+4):=⟨2,by omega⟩;have w:2 < m+2:=(by omega);have p:x k k=g 0 0:=rfl;have o:x k j=g 0 1:=rfl;have s:x j k=g 1 0:=rfl;have r:x j j=g 1 1:=rfl;have A:x n k=L ⟨0,by omega⟩ 0:=(by simp only[x,n,k,ax,w,show ¬(2<2)by omega,show(0:Z)<2 by omega,↓aE];rfl);have y:x n j=L ⟨0,by omega⟩ 1:=(by simp only[x,n,j,ax,w,show ¬(2<2)by omega,show(1:Z)<2 by omega,↓aE];rfl);have E:x k n=T ⟨0,by omega⟩ 0:=(by simp only[x,k,n,ax,w,show ¬(2<2)by omega,show(0:Z)<2 by omega,↓aE];rfl);have z:x j n=T ⟨0,by omega⟩ 1:=by simp only[x,j,n,ax,w,show ¬(2<2)by omega,show(1:Z)<2 by omega,↓aE];rfl
 have l:∀(q:K (m+4)×K (m+4))(a b:K (m+4))(n1 n2:Z),a.1=n1->b.1=n2->q.1.1=n1->q.2.1=n2->ax g S P BR L R T B C q.1 q.2=x a b:=
  fun _ _ _ _ _ ha hb e i=>cJ x (M (e.trans ha.symm)) (M (i.trans hb.symm))
 constructor;{intro h;refine⟨?_,?_,?_,?_⟩;{obtain⟨q,f,c⟩:=h 0 0;unfold hO;rcases f with⟨e,i|i⟩|⟨e,i|i⟩<;>dsimp only at e i;{rw[l q k j 0 1 rfl rfl (al aP e.symm) (by omega),o]at c;simp[c]};{omega};{rw[l q j k 1 0 rfl rfl (by omega) (al aP e.symm),s]at c;simp[c]};{omega}};{intro d;unfold hK at d;simp only[gy,fV,nB]at d;obtain⟨q,f,c⟩:=h 1 0;rcases f with⟨e,i|i⟩|⟨e,i|i⟩<;>dsimp only at e i;{rw[l q j j 1 1 rfl rfl (al aP e.symm) (by omega),r]at c;exact ez (d.2 c.symm)};{omega};{rw[l q n k 2 0 rfl rfl (by omega) (al aP e.symm),A]at c;exact c};{rw[l q k k 0 0 rfl rfl (by omega) (al aP e.symm),p]at c;exact ez (d.1 c.symm)}};{intro d;unfold hJ at d;simp only[gy,fV,nB]at d;obtain⟨q,f,c⟩:=h 0 1;rcases f with⟨e,i|i⟩|⟨e,i|i⟩<;>dsimp only at e i;{rw[l q k n 0 2 rfl rfl (al aP e.symm) (by omega),E]at c;exact c};{rw[l q k k 0 0 rfl rfl (al aP e.symm) (by omega),p]at c;exact ez (d.1 c.symm)};{rw[l q j j 1 1 rfl rfl (by omega) (al aP e.symm),r]at c;exact ez (d.2 c.symm)};{omega}};{intro d;unfold gJ at d;simp only[gy,fV,nB]at d;obtain⟨q,f,c⟩:=h 1 1;rcases f with⟨e,i|i⟩|⟨e,i|i⟩<;>dsimp only at e i;{rw[l q j n 1 2 rfl rfl (al aP e.symm) (by omega),z]at c;exact ak c};{rw[l q j k 1 0 rfl rfl (al aP e.symm) (by omega),s]at c;exact ez (d.2 c.symm)};{rw[l q n j 2 1 rfl rfl (by omega) (al aP e.symm),y]at c;exact ai c};{rw[l q k j 0 1 rfl rfl (by omega) (al aP e.symm),o]at c;exact ez (d.1 c.symm)}}};{rintro⟨t,hv,hh,I⟩ u v;rcases cF u with rfl|rfl<;>rcases cF v with rfl|rfl;{unfold hO at t;simp only[d7,bW]at t;rcases t with N|a0;{exact⟨(k,j),ai ⟨rfl,ai rfl⟩,o.trans N.symm⟩};{exact⟨(j,k),ak ⟨rfl,ai rfl⟩,s.trans a0.symm⟩}};{by_cases e:g 0 1=g 0 0;{exact⟨(k,k),ai ⟨rfl,ak rfl⟩,p.trans e.symm⟩};{by_cases i:g 0 1=g 1 1;{exact⟨(j,j),ak ⟨rfl,ai rfl⟩,r.trans i.symm⟩};{have F:hJ g=V:=(by unfold hJ;simp[e,i]);exact⟨(k,n),ai ⟨rfl,ai rfl⟩,E.trans (hh F)⟩}}};{by_cases e:g 1 0=g 0 0;{exact⟨(k,k),ak ⟨rfl,ak rfl⟩,p.trans e.symm⟩};{by_cases i:g 1 0=g 1 1;{exact⟨(j,j),ai ⟨rfl,ai rfl⟩,r.trans i.symm⟩};{have F:hK g=V:=(by unfold hK;simp[e,i]);exact⟨(n,k),ak ⟨rfl,ai rfl⟩,A.trans (hv F)⟩}}};{by_cases e:g 1 1=g 0 1;{exact⟨(k,j),ak ⟨rfl,ak rfl⟩,o.trans e.symm⟩};{by_cases i:g 1 1=g 1 0;{exact⟨(j,k),ai ⟨rfl,ak rfl⟩,s.trans i.symm⟩};{have F:gJ g=V:=(by unfold gJ;simp[e,i]);rcases I F with hL|hT;{exact⟨(n,j),ak ⟨rfl,ai rfl⟩,y.trans hL⟩};{exact⟨(j,n),ai ⟨rfl,ai rfl⟩,z.trans hT⟩}}}}}
lemma kh {m:Z}(N:2<=m)(z A w E:aZ)(L R T B:aG m)(C:aM m):(∀(i:K m)(c:K 2),∃q:K (m+4)×K (m+4),Adj (⟨i.1+2,by omega⟩,⟨c.1,by omega⟩) q/\ax z A w E L R T B C q.1 q.2=L i c)<->(∀(i:K m)(c:K 2),L i c.rev=L i c\/(if _:i.1=0 then z 1 c else L ⟨i.1-1,by omega⟩ c)=L i c\/(if _:i.1+1=m then w 1 c else L ⟨i.1+1,by omega⟩ c)=L i c\/(c=1/\C i ⟨0,by omega⟩=L i c)):=by let x:=ax z A w E L R T B C;have e:∀(i:K m)(c:K 2),x ⟨i.1+2,by omega⟩ ⟨c.1,by omega⟩=L i c:=(by intro i c;simp only[x,ax];have g:¬(i.1+2<2):=(by omega);have f:i.1+2 < m+2:=(by omega);have v:c.1<2:=c.2;simp only[g,f,v,↓aE];exact cJ L (M (by dsimp only;omega)) rfl);have r:∀c:K 2,x ⟨1,by omega⟩ ⟨c.1,by omega⟩=z 1 c:=(by intro c;simp only[x,ax];have g:(1:Z)<2:=(by omega);have f:c.1<2:=c.2;simp only[g,f,↓aE];rfl);have s:∀c:K 2,x ⟨m+2,by omega⟩ ⟨c.1,by omega⟩=w 1 c:=(by intro c;simp only[x,ax];have g:¬(m+2<2):=(by omega);have f:¬(m+2 < m+2):=(by omega);have v:c.1<2:=c.2;simp only[g,f,v,↓aE];exact cJ w (M (by dsimp only;omega)) rfl);have p:∀i:K m,x ⟨i.1+2,by omega⟩ ⟨2,by omega⟩=C i ⟨0,by omega⟩:=(by intro i;simp only[x,ax];have g:¬(i.1+2<2):=(by omega);have f:i.1+2 < m+2:=(by omega);have v:¬(2<2):=(by omega);have I:2 < m+2:=(by omega);simp only[g,f,v,I,↓aE];exact cJ C (M (by dsimp only;omega)) (M rfl));constructor;{intro h i c;obtain⟨q,t,a⟩:=h i c;change x q.1 q.2=L i c at a;have u:x ⟨i.1+2,by omega⟩ ⟨0,by omega⟩=L i 0:=e i 0;have y:x ⟨i.1+2,by omega⟩ ⟨1,by omega⟩=L i 1:=e i 1;rcases t with⟨g,f|f⟩|⟨g,f|f⟩<;>dsimp only at g f;{have b:q.1=⟨i.1+2,by omega⟩:=g.symm;rcases cF c with rfl|rfl;{left;have d:q.2=⟨1,by omega⟩:=M (by dsimp only at f ⊢;omega);rw[b,d,y]at a;simpa only[cW]using a};{right;right;right;have d:q.2=⟨2,by omega⟩:=M (by dsimp only at f ⊢;omega);rw[b,d,p i]at a;exact⟨rfl,a⟩}};{have b:q.1=⟨i.1+2,by omega⟩:=g.symm;rcases cF c with rfl|rfl;{omega};{left;have d:q.2=⟨0,by omega⟩:=M (by dsimp only at f ⊢;omega);rw[b,d,u]at a;simpa only[cO]using a}};{right;right;left;have d:q.2=⟨c.1,by omega⟩:=g.symm;by_cases j:i.1+1=m;{rw[dO j];have b:q.1=⟨m+2,by omega⟩:=M (by dsimp only;omega);rw[b,d]at a;simpa only[s c]using a};{rw[fY j];have b:q.1=⟨(i.1+1)+2,by omega⟩:=M (by dsimp only;omega);rw[b,d]at a;simpa only[e ⟨i.1+1,by omega⟩ c]using a}};{right;left;have d:q.2=⟨c.1,by omega⟩:=g.symm;by_cases k:i.1=0;{rw[dO k];have b:q.1=⟨1,by omega⟩:=M (by dsimp only;omega);rw[b,d]at a;simpa only[r c]using a};{rw[fY k];have b:q.1=⟨(i.1-1)+2,by omega⟩:=M (by dsimp only;omega);rw[b,d]at a;simpa only[e ⟨i.1-1,by omega⟩ c]using a}}};{intro h i c;rcases h i c with o|n|l|⟨rfl,F⟩;{rcases cF c with rfl|rfl;{exact⟨(⟨i.1+2,by omega⟩,⟨1,by omega⟩),ai ⟨rfl,ai rfl⟩,(e i 1).trans (by simpa only[cW]using o)⟩};{exact⟨(⟨i.1+2,by omega⟩,⟨0,by omega⟩),ai ⟨rfl,ak rfl⟩,(e i 0).trans (by simpa only[cO]using o)⟩}};{by_cases k:i.1=0;{rw[dO k]at n;exact⟨(⟨1,by omega⟩,⟨c.1,by omega⟩),ak ⟨rfl,ak (by dsimp only;omega)⟩,(r c).trans n⟩};{rw[fY k]at n;exact⟨(⟨(i.1-1)+2,by omega⟩,⟨c.1,by omega⟩),ak ⟨rfl,ak (by dsimp only;omega)⟩,(e ⟨i.1-1,by omega⟩ c).trans n⟩}};{by_cases j:i.1+1=m;{rw[dO j]at l;exact⟨(⟨m+2,by omega⟩,⟨c.1,by omega⟩),ak ⟨rfl,ai (by dsimp only;omega)⟩,(s c).trans l⟩};{rw[fY j]at l;exact⟨(⟨(i.1+1)+2,by omega⟩,⟨c.1,by omega⟩),ak ⟨rfl,ai rfl⟩,(e ⟨i.1+1,by omega⟩ c).trans l⟩}};{exact⟨(⟨i.1+2,by omega⟩,⟨2,by omega⟩),ai ⟨rfl,ai rfl⟩,(p i).trans F⟩}}
lemma kj {m:Z}(hm:2<=m)(S TR BL BR:aZ)(L R T B:aG m)(C:aM m):dc (ax S TR BL BR L R T B C)<->k5 hm S TR BL BR L R T B C:=by
 let x:=ax S TR BL BR L R T B C;have h3:∀i j:K m,x ⟨i.1+2,by omega⟩ ⟨j.1+2,by omega⟩=C i j:=fun i j=>(by simp only[x,ax,show ¬(i.1+2<2)by omega,show i.1+2 < m+2 by omega,show ¬(j.1+2<2)by omega,show j.1+2 < m+2 by omega,↓aE];exact cJ C (M (by dsimp only;omega)) (M (by dsimp only;omega)));have g2:∀i:K m,x ⟨i.1+2,by omega⟩ ⟨1,by omega⟩=L i 1:=fun i=>(by simp only[x,ax,show ¬(i.1+2<2)by omega,show i.1+2 < m+2 by omega,show(1:Z)<2 by omega,↓aE];exact cJ L (M (by dsimp only;omega)) rfl);have f2:∀i:K m,x ⟨i.1+2,by omega⟩ ⟨m+2,by omega⟩=R i 1:=fun i=>(by simp only[x,ax,show ¬(i.1+2<2)by omega,show i.1+2 < m+2 by omega,show ¬(m+2<2)by omega,show ¬(m+2 < m+2)by omega,↓aE];exact cJ R (M (by dsimp only;omega)) (M (by dsimp only;omega)));have g0:∀j:K m,x ⟨1,by omega⟩ ⟨j.1+2,by omega⟩=T j 1:=fun j=>(by simp only[x,ax,show(1:Z)<2 by omega,show ¬(j.1+2<2)by omega,show j.1+2 < m+2 by omega,↓aE];exact cJ T (M (by dsimp only;omega)) rfl);have g1:∀j:K m,x ⟨m+2,by omega⟩ ⟨j.1+2,by omega⟩=B j 1:=fun j=>(by simp only[x,ax,show ¬(m+2<2)by omega,show ¬(m+2 < m+2)by omega,show ¬(j.1+2<2)by omega,show j.1+2 < m+2 by omega,↓aE];exact cJ B (M (by dsimp only;omega)) (M (by dsimp only;omega)));have a:(⟨0,by omega⟩:K m).rev=⟨m-1,by omega⟩:=M (by simp[cQ]);have n3:(⟨m-1,by omega⟩:K m).rev=⟨0,by omega⟩:=M (by simp[cQ];omega);let o:K m:=⟨0,by omega⟩;let d:K m:=⟨m-1,by omega⟩
 have E :
   (∀i j:K m,∃q:K (m+4)×K (m+4),Adj (⟨i.1+2,by omega⟩,⟨j.1+2,by omega⟩) q/\x q.1 q.2=C i j)<->((∀i:K m,dU hm C i=V->L i 1=C i o)/\(∀i:K m,dV hm C i=V->R i 1=C i d)/\(∀j:K m,dW hm C j=V->T j 1=C o j)/\(∀j:K m,dT hm C j=V->B j 1=C d j)/\fk C/\(aV C o o=W->L o 1=C o o\/T o 1=C o o)/\(aV C o d=W->R o 1=C o d\/T d 1=C o d)/\(aV C d o=W->L d 1=C d o\/B o 1=C d o)/\(aV C d d=W->R d 1=C d d\/B d 1=C d d)):=by
  have l:∀i j:K m,(∃q:K (m+4)×K (m+4),Adj (⟨i.1+2,by omega⟩,⟨j.1+2,by omega⟩) q/\x q.1 q.2=C i j)<->(aV C i j=V\/(j.1=0/\L i 1=C i j)\/(j.1+1=m/\R i 1=C i j)\/(i.1=0/\T j 1=C i j)\/(i.1+1=m/\B j 1=C i j)):=(by intro i j;constructor;{rintro⟨q,b,f⟩;by_cases p3:2<=q.1.1/\q.1.1 < m+2;{by_cases p4:2<=q.2.1/\q.2.1 < m+2;{left;unfold aV;rw[dj];refine⟨⟨q.1.1-2,by omega⟩,⟨q.2.1-2,by omega⟩,?_,?_⟩;{rcases b with⟨t,h2⟩|⟨t,h2⟩;{exact ai ⟨M (by have:=al aP t;dsimp only at this ⊢;omega),by dsimp only at h2 ⊢;omega⟩};{exact ak ⟨M (by have:=al aP t;dsimp only at this ⊢;omega),by dsimp only at h2 ⊢;omega⟩}};{let i':K m:=⟨q.1.1-2,by omega⟩;let j':K m:=⟨q.2.1-2,by omega⟩;have h1':(⟨i'.1+2,by omega⟩:K (m+4))=q.1:=M (by dsimp only[i'];omega);have h2':(⟨j'.1+2,by omega⟩:K (m+4))=q.2:=M (by dsimp only[j'];omega);rw[<-h3 i' j',h1',h2'];exact f}};{have a7:q.1=⟨i.1+2,by omega⟩:=(by rcases b with⟨t,_⟩|⟨t,_⟩;{exact t.symm};{have:=al aP t;dsimp only at this;omega});by_cases p1:q.2.1<2;{right;left;have w:j.1=0/\q.2.1=1:=(by rcases b with⟨_,h2⟩|⟨t,_⟩;{dsimp only at h2;omega};{have:=al aP t;dsimp only at this;omega});rw[a7,(M w.2:q.2=⟨1,by omega⟩),g2]at f;exact⟨w.1,f⟩};{right;right;left;have P:j.1+1=m/\q.2.1=m+2:=(by rcases b with⟨_,h2⟩|⟨t,_⟩;{dsimp only at h2;omega};{have:=al aP t;dsimp only at this;omega});rw[a7,(M P.2:q.2=⟨m+2,by omega⟩),f2]at f;exact⟨P.1,f⟩}}};{have a8:q.2=⟨j.1+2,by omega⟩:=(by rcases b with⟨t,_⟩|⟨t,_⟩;{have:=al aP t;dsimp only at this;omega};{exact t.symm});by_cases p2:q.1.1<2;{right;right;right;left;have a0:i.1=0/\q.1.1=1:=(by rcases b with⟨t,_⟩|⟨_,h2⟩;{have:=al aP t;dsimp only at this;omega};{dsimp only at h2;omega});rw[(M a0.2:q.1=⟨1,by omega⟩),a8,g0]at f;exact⟨a0.1,f⟩};{right;right;right;right;have a1:i.1+1=m/\q.1.1=m+2:=(by rcases b with⟨t,_⟩|⟨_,h2⟩;{have:=al aP t;dsimp only at this;omega};{dsimp only at h2;omega});rw[(M a1.2:q.1=⟨m+2,by omega⟩),a8,g1]at f;exact⟨a1.1,f⟩}}};{rintro(F|⟨w,hL⟩|⟨P,hR⟩|⟨a0,hT⟩|⟨a1,hB⟩);{unfold aV at F;rw[dj]at F;rcases F with⟨i',j',hadj',heq'⟩;refine⟨(⟨i'.1+2,by omega⟩,⟨j'.1+2,by omega⟩),?_,(h3 i' j').trans heq'⟩;rcases hadj' with⟨t,h2⟩|⟨t,h2⟩;{exact ai ⟨M (by simp[t]),by dsimp only;omega⟩};{exact ak ⟨M (by simp[t]),by dsimp only;omega⟩}};{exact⟨(⟨i.1+2,by omega⟩,⟨1,by omega⟩),ai ⟨rfl,ak (by dsimp only;omega)⟩,(g2 i).trans hL⟩};{exact⟨(⟨i.1+2,by omega⟩,⟨m+2,by omega⟩),ai ⟨rfl,ai (by dsimp only;omega)⟩,(f2 i).trans hR⟩};{exact⟨(⟨1,by omega⟩,⟨j.1+2,by omega⟩),ak ⟨rfl,ak (by dsimp only;omega)⟩,(g0 j).trans hT⟩};{exact⟨(⟨m+2,by omega⟩,⟨j.1+2,by omega⟩),ak ⟨rfl,ai (by dsimp only;omega)⟩,(g1 j).trans hB⟩}});constructor;{intro h;refine⟨fun i hr=>?_,fun i hr=>?_,fun j hr=>?_,fun j hr=>?_,fun i j s I g A=>?_,fun hf=>?_,fun hf=>?_,fun hf=>?_,fun hf=>?_⟩;{unfold dU at hr;simp only[cd]at hr;rcases(l i o).mp (h i o)with F|⟨_,hL⟩|⟨P,_⟩|⟨a0,_⟩|⟨a1,_⟩<;>(try dsimp only[o]at *)<;>first|exact hL|(rw[hr.2.2]at F;exact bC F)|omega};{unfold dV at hr;simp only[cd]at hr;rcases(l i d).mp (h i d)with F|⟨w,_⟩|⟨_,hR⟩|⟨a0,_⟩|⟨a1,_⟩<;>(try dsimp only[d]at *)<;>first|exact hR|(rw[hr.2.2]at F;exact bC F)|omega};{unfold dW at hr;simp only[cd]at hr;rcases(l o j).mp (h o j)with F|⟨w,_⟩|⟨P,_⟩|⟨_,hT⟩|⟨a1,_⟩<;>(try dsimp only[o]at *)<;>first|exact hT|(rw[hr.2.2]at F;exact bC F)|omega};{unfold dT at hr;simp only[cd]at hr;rcases(l d j).mp (h d j)with F|⟨w,_⟩|⟨P,_⟩|⟨a0,_⟩|⟨_,hB⟩<;>(try dsimp only[d]at *)<;>first|exact hB|(rw[hr.2.2]at F;exact bC F)|omega};{rcases(l i j).mp (h i j)with F|⟨w,_⟩|⟨P,_⟩|⟨a0,_⟩|⟨a1,_⟩<;>first|exact F|omega};{rcases(l o o).mp (h o o)with F|⟨_,hL⟩|⟨P,_⟩|⟨_,hT⟩|⟨a1,_⟩<;>(try dsimp only[o]at *)<;>first|exact ai hL|exact ak hT|(rw[hf]at F;exact bC F)|omega};{rcases(l o d).mp (h o d)with F|⟨w,_⟩|⟨_,hR⟩|⟨_,hT⟩|⟨a1,_⟩<;>(try dsimp only[o,d]at *)<;>first|exact ai hR|exact ak hT|(rw[hf]at F;exact bC F)|omega};{rcases(l d o).mp (h d o)with F|⟨_,hL⟩|⟨P,_⟩|⟨a0,_⟩|⟨_,hB⟩<;>(try dsimp only[o,d]at *)<;>first|exact ai hL|exact ak hB|(rw[hf]at F;exact bC F)|omega};{rcases(l d d).mp (h d d)with F|⟨w,_⟩|⟨_,hR⟩|⟨a0,_⟩|⟨_,hB⟩<;>(try dsimp only[d]at *)<;>first|exact ai hR|exact ak hB|(rw[hf]at F;exact bC F)|omega}};{rintro⟨n0,n4,m4,p0,h9,c1,c0,d0,c3⟩ i j;rw[l i j];have n2:=i.2;have n1:=j.2;cases n:aV C i j;{by_cases a0:i.1=0;{have z:i=o:=M a0;by_cases w:j.1=0;{have e:j=o:=M w;rw[z,e]at n ⊢;rcases c1 n with hL|hT;{exact ak (ai ⟨rfl,hL⟩)};{exact ak (ak (ak (ai ⟨rfl,hT⟩)))}};{by_cases P:j.1+1=m;{have e:j=d:=M (by dsimp only[d,ip];omega);rw[z,e]at n ⊢;rcases c0 n with hR|hT;{exact ak (ak (ai ⟨by dsimp only[d,ip];omega,hR⟩))};{exact ak (ak (ak (ai ⟨rfl,hT⟩)))}};{rw[z]at n ⊢;have hr:dW hm C j=V:=(by unfold dW;dsimp only[o]at n;simp[n];omega);exact ak (ak (ak (ai ⟨rfl,m4 j hr⟩)))}}};{by_cases a1:i.1+1=m;{have z:i=d:=M (by dsimp only[d,ip];omega);by_cases w:j.1=0;{have e:j=o:=M w;rw[z,e]at n ⊢;rcases d0 n with hL|hB;{exact ak (ai ⟨rfl,hL⟩)};{exact ak (ak (ak (ak ⟨by dsimp only[d,ip];omega,hB⟩)))}};{by_cases P:j.1+1=m;{have e:j=d:=M (by dsimp only[d,ip];omega);rw[z,e]at n ⊢;rcases c3 n with hR|hB;{exact ak (ak (ai ⟨by dsimp only[d,ip];omega,hR⟩))};{exact ak (ak (ak (ak ⟨by dsimp only[d,ip];omega,hB⟩)))}};{rw[z]at n ⊢;have hr:dT hm C j=V:=(by unfold dT;dsimp only[d]at n;simp[n];omega);exact ak (ak (ak (ak ⟨by dsimp only[d,ip];omega,p0 j hr⟩)))}}};{by_cases w:j.1=0;{have e:j=o:=M w;rw[e]at n ⊢;have hr:dU hm C i=V:=(by unfold dU;dsimp only[o]at n;simp[n];omega);exact ak (ai ⟨rfl,n0 i hr⟩)};{by_cases P:j.1+1=m;{have e:j=d:=M (by dsimp only[d,ip];omega);rw[e]at n ⊢;have hr:dV hm C i=V:=(by unfold dV;dsimp only[d]at n;simp[n];omega);exact ak (ak (ai ⟨by dsimp only[d,ip];omega,n4 i hr⟩))};{have:=h9 i j (by omega) (by omega) (by omega) (by omega);rw[n]at this;exact bC this}}}}};{exact ai rfl}}
 have h0:∀(p7 p6 p8 p5:aZ)(L' R' T' B':aG m)(C':aM m)(u v:K 2),ax p7 p6 p8 p5 L' R' T' B' C' ⟨u.1,by omega⟩ ⟨v.1,by omega⟩=p7 u v:=(by intro p7 p6 p8 p5 L' R' T' B' C' u v;simp[ax,u.2,v.2]);have k1:∀(p7 p6 p8 p5:aZ)(L' R' T' B':aG m)(C':aM m)(i:K m)(c:K 2),ax p7 p6 p8 p5 L' R' T' B' C' ⟨i.1+2,by omega⟩ ⟨c.1,by omega⟩=L' i c:=by intro p7 p6 p8 p5 L' R' T' B' C' i c;simp only[ax,show ¬(i.1+2<2)by omega,show i.1+2 < m+2 by omega,c.2,↓aE];exact cJ L' (M (by dsimp only;omega)) rfl
 have a4:dc x->k5 hm S TR BL BR L R T B C:=by
  intro a6;dsimp only[x]at a6
  let b3 {p7 p6 p8 p5:aZ}{L' R' T' B':aG m}{C':aM m}(h:dc (ax p7 p6 p8 p5 L' R' T' B' C')):=
   (ki hm _ _ _ _ _ _ _ _ _).mp (fun u v=>by simpa only[h0]using h (⟨u.1,by omega⟩,⟨v.1,by omega⟩))
  let e1 {p7 p6 p8 p5:aZ}{L' R' T' B':aG m}{C':aM m}(h:dc (ax p7 p6 p8 p5 L' R' T' B' C')):=
   (kh hm _ _ _ _ _ _ _ _ _).mp (fun i c=>by simpa only[k1]using h (⟨i.1+2,by omega⟩,⟨c.1,by omega⟩))
  have d4:=b3 a6;have hL:=e1 a6;have b1:=gK a6;rw[fv]at b1;have d2:=b3 b1;have hR:=e1 b1;have f1:=jC a6;rw[iK]at f1;have d1:=b3 f1;have c4:=jC b1;rw[iK]at c4;have e2:=b3 c4;have a5:=l4 a6;rw[kl]at a5;have hT:=e1 a5;have b2:=gK a5;rw[fv]at b2;have hB:=e1 b2
  rcases E.mp (fun i j=>by
   have t:∃q,Adj (⟨i.1+2,by omega⟩,⟨j.1+2,by omega⟩) q/\x q.1 q.2=x ⟨i.1+2,by omega⟩ ⟨j.1+2,by omega⟩:=
    a6 (⟨i.1+2,by omega⟩,⟨j.1+2,by omega⟩)
   simpa only[h3 i j]using t)with⟨hC1,hC2,hC3,hC4,hC5,hC6,hC7,hC8,hC9⟩
  refine⟨d4.1,d2.1,d1.1,e2.1,d4.2.2.2,fun N=>by simpa only[a]using d2.2.2.2 N,fun N=>by simpa only[a]using d1.2.2.2 N,fun N=>by simpa only[a]using e2.2.2.2 N,⟨d4.2.1,fun N=>by simpa only[a]using d1.2.1 N,hC1,hL⟩,⟨d2.2.1,fun N=>by simpa only[a]using e2.2.1 N,hC2,by simpa only[a]using hR⟩,⟨d4.2.2.1,fun N=>by simpa only[a]using d2.2.2.1 N,hC3,hT⟩,⟨d1.2.2.1,fun N=>by simpa only[a]using e2.2.2.1 N,hC4,by simpa only[a]using hB⟩,hC5,hC6,hC7,hC8,hC9⟩
 refine⟨a4,?_⟩;rintro⟨l2,m1,l1,l0,j1,k0,m2,j2,⟨hL0,hLm,hLr,hLa⟩,⟨hR0,hRm,hRr,hRa⟩,⟨hT0,hTm,hTr,hTa⟩,⟨hB0,hBm,hBr,hBa⟩,hCint,c1,c0,d0,c3⟩;have e3:=(ki hm S TR BL BR L R T B C).mpr ⟨l2,hL0,hT0,j1⟩;have h6:=(kh hm S TR BL BR L R T B C).mpr hLa
 have f0:=(ki hm TR S BR BL R L (fun j=>T j.rev) (fun j=>B j.rev) (fun i j=>C i j.rev)).mpr
  ⟨m1,hR0,fun N=>by simpa only[a]using hTm N,fun N=>by simpa only[a]using k0 N⟩
 have h7:=(kh hm TR S BR BL R L (fun j=>T j.rev) (fun j=>B j.rev) (fun i j=>C i j.rev)).mpr (by simpa only[a]using hRa)
 have d3:=(ki hm BL BR S TR (fun i=>L i.rev) (fun i=>R i.rev) B T (fun i j=>C i.rev j)).mpr
  ⟨l1,fun N=>by simpa only[a]using hLm N,hB0,fun N=>by simpa only[a]using m2 N⟩
 have e4:=(ki hm BR BL TR S (fun i=>R i.rev) (fun i=>L i.rev) (fun j=>B j.rev) (fun j=>T j.rev) (fun i j=>C i.rev j.rev)).mpr
  ⟨l0,fun N=>by simpa only[a]using hRm N,fun N=>by simpa only[a]using hBm N,fun N=>by simpa only[a]using j2 N⟩
 have h4:=(kh hm (fun r c=>S c r) (fun r c=>BL c r) (fun r c=>TR c r) (fun r c=>BR c r) T B L R (fun i j=>C j i)).mpr hTa
 have h5:=(kh hm (fun r c=>BL c r) (fun r c=>S c r) (fun r c=>BR c r) (fun r c=>TR c r) B T (fun i=>L i.rev) (fun i=>R i.rev) (fun i j=>C j.rev i)).mpr
  (by simpa only[a]using hBa)
 have g3:=E.mpr ⟨hLr,hRr,hTr,hBr,hCint,c1,c0,d0,c3⟩;have a3:∀{y:K (m+4)->K (m+4)->U}{p:K (m+4)×K (m+4)}{v:U},(∃q,Adj (p.1,p.2.rev) q/\y q.1 q.2.rev=v)->∃q,Adj p q/\y q.1 q.2=v:=(by rintro y p v ⟨q,b,f⟩;refine⟨(q.1,q.2.rev),?_,f⟩;rcases b with⟨t,h2⟩|⟨t,h2⟩;{exact ai ⟨t,by dsimp only[cQ]at h2 ⊢;have:=p.2.2;have:=q.2.2;omega⟩};{exact ak ⟨by simpa[iS]using al cQ t,h2⟩});have c2:∀{y:K (m+4)->K (m+4)->U}{p:K (m+4)×K (m+4)}{v:U},(∃q,Adj (p.1.rev,p.2) q/\y q.1.rev q.2=v)->∃q,Adj p q/\y q.1 q.2=v:=(by rintro y p v ⟨q,b,f⟩;refine⟨(q.1.rev,q.2),?_,f⟩;rcases b with⟨t,h2⟩|⟨t,h2⟩;{exact ai ⟨by simpa[iS]using al cQ t,h2⟩};{exact ak ⟨t,by dsimp only[cQ]at h2 ⊢;have:=p.1.2;have:=q.1.2;omega⟩});have b0:∀{y:K (m+4)->K (m+4)->U}{p:K (m+4)×K (m+4)}{v:U},(∃q,Adj (p.2,p.1) q/\y q.2 q.1=v)->∃q,Adj p q/\y q.1 q.2=v:=(by rintro y p v ⟨q,b,f⟩;refine⟨(q.2,q.1),b.symm,f⟩);have a2:∀{k:K (m+4)}(_:¬ k.1<2)(_:k.1 < m+2),(⟨(k.1-2)+2,by omega⟩:K (m+4))=k:=fun _ _=>M (by dsimp only;omega);have b4:∀{k:K (m+4)}(_:¬ k.1 < m+2),(⟨m+3-k.1,by omega⟩:K (m+4))=k.rev:=fun _=>M (by simp[cQ]);intro⟨i,j⟩;change ∃q,Adj (i,j) q/\x q.1 q.2=x i j;by_cases s:i.1<2;{by_cases g:j.1<2;{rw[show x i j=S ⟨i.1,s⟩ ⟨j.1,g⟩by simp[x,ax,s,g]];exact e3 ⟨i.1,s⟩ ⟨j.1,g⟩};{by_cases A:j.1 < m+2;{apply b0 (y:=x);have h:=h4 ⟨j.1-2,by omega⟩ ⟨i.1,s⟩;rw[<-kl,a2 g A]at h;rw[show x i j=T ⟨j.1-2,by omega⟩ ⟨i.1,s⟩by simp only[x,ax,s,g,A,↓aE]];exact h};{apply a3 (y:=x);have h:=f0 ⟨i.1,s⟩ ⟨m+3-j.1,by omega⟩;rw[<-fv,b4 A]at h;rw[show x i j=TR ⟨i.1,s⟩ ⟨m+3-j.1,by omega⟩by simp only[x,ax,s,g,A,↓aE]];exact h}}};{by_cases I:i.1 < m+2;{by_cases g:j.1<2;{have h:=h6 ⟨i.1-2,by omega⟩ ⟨j.1,g⟩;rw[a2 s I]at h;rw[show x i j=L ⟨i.1-2,by omega⟩ ⟨j.1,g⟩by simp only[x,ax,s,I,g,↓aE]];exact h};{by_cases A:j.1 < m+2;{have h:=g3 ⟨i.1-2,by omega⟩ ⟨j.1-2,by omega⟩;rw[a2 s I,a2 g A]at h;rw[show x i j=C ⟨i.1-2,by omega⟩ ⟨j.1-2,by omega⟩by simp only[x,ax,s,I,g,A,↓aE]];exact h};{apply a3 (y:=x);have h:=h7 ⟨i.1-2,by omega⟩ ⟨m+3-j.1,by omega⟩;rw[<-fv,a2 s I,b4 A]at h;rw[show x i j=R ⟨i.1-2,by omega⟩ ⟨m+3-j.1,by omega⟩by simp only[x,ax,s,I,g,A,↓aE]];exact h}}};{by_cases g:j.1<2;{apply c2 (y:=x);have h:=d3 ⟨m+3-i.1,by omega⟩ ⟨j.1,g⟩;rw[<-iK,b4 I]at h;rw[show x i j=BL ⟨m+3-i.1,by omega⟩ ⟨j.1,g⟩by simp only[x,ax,s,I,g,↓aE]];exact h};{by_cases A:j.1 < m+2;{apply b0 (y:=x);apply a3 (y:=fun r c=>x c r);have h:=h5 ⟨j.1-2,by omega⟩ ⟨m+3-i.1,by omega⟩;rw[<-fv (C:=fun r c=>C c r),<-kl,a2 g A,b4 I]at h;rw[show x i j=B ⟨j.1-2,by omega⟩ ⟨m+3-i.1,by omega⟩by simp only[x,ax,s,I,g,A,↓aE]];exact h};{apply a3 (y:=x);apply c2 (y:=fun r c=>x r c.rev);have h:=e4 ⟨m+3-i.1,by omega⟩ ⟨m+3-j.1,by omega⟩;rw[<-iK (C:=fun r c=>C r c.rev),<-fv,b4 I,b4 A]at h;rw[show x i j=BR ⟨m+3-i.1,by omega⟩ ⟨m+3-j.1,by omega⟩by simp only[x,ax,s,I,g,A,↓aE]];exact h}}}}
noncomputable def ZM (m:Z):Z:=PM 0 m
lemma m7 (m:Z)(l:1<=m):a (m+4)=ZM m+PM 1 m+PM 2 m+PM 3 m+PM 5 m:=by
 rw[m8 (by omega)];unfold ZM PM;classical
 have b:∀x:dd (m+4),aS (aT x.1).2.2=0\/aS (aT x.1).2.2=1\/aS (aT x.1).2.2=2\/aS (aT x.1).2.2=3\/aS (aT x.1).2.2=5:=(by intro⟨x,j,g⟩;have i:=fN x;have c:=(gG _ _ _ _ _ _ _ _ _).mp (by rw[i];exact j);have f:=vN l c (by rw[i];exact g);have h:aS (aT x).2.2<=5:=(by have:=c.2.2.2;omega);dsimp only at f h ⊢;omega)
 have d:bV (dd (m+4))=∑k∈({0,1,2,3,5}:ad Z),bV {x:dd (m+4) // aS (aT x.1).2.2=k}:=by
  let e:dd (m+4) ≃
    Σ k:({0,1,2,3,5}:ad Z),{x:dd (m+4) // aS (aT x.1).2.2=k.1}:=
   {
    toFun:=fun x=>⟨⟨aS (aT x.1).2.2,by
      simp only[gR,gq];exact b x⟩,⟨x,rfl⟩⟩
    invFun:=fun⟨_,⟨x,_⟩⟩=>x
    left_inv:=fun _=>rfl
    right_inv:=fun⟨⟨k,n⟩,⟨x,i⟩⟩=>by
     dsimp only at i ⊢;subst k;rfl }
  rw[ey e,gv,Finset.univ_eq_attach];exact Finset.sum_attach ({0,1,2,3,5}:ad Z) (fun k=>bV {x:dd (m+4) // aS (aT x.1).2.2=k})
 rw[d];simp only[pZ,gR,gq,wq,wt,q4,kw,or_self,not_false_eq_true];omega
end Y0
namespace E0
open P0
open C0
open Y0
lemma O.i (a b:Z):dk.b a b=0:=by rcases a with _|_|_|_|_|_|a<;>rcases b with _|_|_|_|_|_|b<;>rfl
lemma O.y (a b:Z):eP.b a b=if a=0/\b=0 then 1 else 0:=by rcases a with _|_|_|_|_|_|a<;>rcases b with _|_|_|_|_|_|b<;>rfl
lemma O.l (a b:O)(c d:Z):(a.add b).b c d=a.b c d+b.b c d:=by rcases c with _|_|_|_|_|_|c<;>rcases d with _|_|_|_|_|_|d<;>rfl
lemma O.b6 (a:O){b c:Z}(h:b+c<=5):a.e.b b c=if 1<=b then a.b (b-1) c else 0:=by have e:b<=5:=(by omega);have d:c<=5:=(by omega);interval_cases b<;>interval_cases c<;>first|rfl|omega
lemma O.b5 (a:O){c b:Z}(h:c+b<=5):a.d.b c b=if 1<=b then a.b c (b-1)else 0:=by have e:c<=5:=(by omega);have d:b<=5:=(by omega);interval_cases c<;>interval_cases b<;>first|rfl|omega
lemma O.b7 (a:O){c b:Z}(h:c+b<=5):a.o.b c b=if 1<=c/\1<=b then a.b (c-1) (b-1)else 0:=by have e:c<=5:=(by omega);have d:b<=5:=(by omega);interval_cases c<;>interval_cases b<;>first|rfl|omega
lemma aq.o (c a d b:U):eD.g c a d b=dk:=by cases c<;>cases a<;>cases d<;>cases b<;>rfl
lemma aq.n (a b:aq)(f c d e:U)(h g:Z):((a.add b).g f c d e).b h g=(a.g f c d e).b h g+(b.g f c d e).b h g:=by cases f<;>cases c<;>cases d<;>cases e<;>simp[aq.add,aq.g,O.l,O.i]
def jg (f c e d g b v a:U):U:=(!e||g==f)&&(!d||b==c)&&(!a||b==v)
def gj (b a c:U):U:=(a !=c)&&(a !=b)
def gk (b c a v:U):U:=(a !=c)&&(a !=b)&&(a !=v)
lemma sO (l r a q j e g f i k:U){d c:Z}(m:d+c<=5):((cX l r a q j e).g g f i k).b d c=if f=q/\(a=V->g=l)/\(e=V->f=j)/\gj l g f=i/\gk r g f j=k/\d=Y g/\c=Y f then 1 else 0:=by by_cases b:d=Y g/\c=Y f;{rcases b with⟨rfl,rfl⟩;revert l r a q j e g f i k;decide};{rw[aJ (by tauto)];have o:¬(d=0/\c=0)->eP.b d c=0:=(by intro h;rw[O.y,aJ h]);have s:¬(d=1/\c=0)->eP.e.b d c=0:=(by intro h;rw[O.b6 _ m];split_ifs with t;{rw[O.y,aJ (by omega)]};{rfl});have n:¬(d=0/\c=1)->eP.d.b d c=0:=(by intro h;rw[O.b5 _ m];split_ifs with t;{rw[O.y,aJ (by omega)]};{rfl});have p:¬(d=1/\c=1)->eP.o.b d c=0:=(by intro h;rw[O.b7 _ m];split_ifs with t;{rw[O.y,aJ (by omega)]};{rfl});cases g<;>cases f<;>cases i<;>cases k<;>simp only[cX,aq.g,Y]at b ⊢<;>first|exact O.i _ _|(split_ifs<;>first|exact O.i _ _|exact o b|exact s b|exact n b|exact p b)}
lemma vK (v c b a h i:U)(k:aq){g e:Z}(j:g+e<=5):((dK v c k).g b a h i).b g e=if Y b<=g/\Y a<=e then ∑q:U×U×U×U,if jg q.1 q.2.1 q.2.2.1 q.2.2.2 b a v c=V/\gj q.1 b a=h/\gk q.2.1 b a v=i then(k.g q.1 q.2.1 q.2.2.1 q.2.2.2).b (g-Y b) (e-Y a)else 0 else 0:=by have d:∀f:U×U×U×U->Z,(∑q:U×U×U×U,f q)=f (W,W,W,W)+f (W,W,W,V)+f (W,W,V,W)+f (W,W,V,V)+f (W,V,W,W)+f (W,V,W,V)+f (W,V,V,W)+f (W,V,V,V)+f (V,W,W,W)+f (V,W,W,V)+f (V,W,V,W)+f (V,W,V,V)+f (V,V,W,W)+f (V,V,W,V)+f (V,V,V,W)+f (V,V,V,V):=(by intro f;simp only[ew,nf];ring);rw[d];cases v<;>cases c<;>cases b<;>cases a<;>cases h<;>cases i<;>simp only[dK,aq.g,jg,gj,gk,Y,O.i,O.l,O.b6 _ j,O.b5 _ j,O.b7 _ j,d8,di,ng,ji,wu,wv,eO,xa,Bool.true_beq,Bool.false_beq,Bool.true_bne,Bool.false_bne,aI,lN,kE,nz,bZ,↓ag,iW,cw,aY,eN,nC]<;>first|rfl|(split_ifs<;>first|rfl|omega)|omega
lemma iG (b d a c:U)(i:aq)(j h:Z):(c5 b d a c i).b j h=∑e:U,∑g:U,∑f:U,if(a=V->e=b)/\(g=V->b=e)/\(f=V->d=c)then(i.g e c g f).b j h else 0:=by simp only[nf];cases b<;>cases d<;>cases a<;>cases c<;>simp only[c5,aq.g,O.i,O.l,d8,di,ng,ji,wu,wv,aI,lN,imp_self,IsEmpty.forall_iff,forall_const,nz,kE,↓ag,aY,eN]<;>ring
def ix (a:K 2->U)(b f:U){n:Z}(h:1<=n)(e d:K n->U)(S:aG n):Prop:=(b=V->S ⟨0,by omega⟩ 0=a 0)/\S ⟨0,by omega⟩ 1=f/\(∀i:K n,d i=V->S i 1=e i)/\(∀i:K n,∀g:i.1+1 < n,∀c:K 2,S i c.rev=S i c\/(if _:i.1=0 then a c else S ⟨i.1-1,by have:=i.2;omega⟩ c)=S i c\/S ⟨i.1+1,g⟩ c=S i c\/(c=1/\e i=S i c))
def dR (a:K 2->U){n:Z}(b:1<=n)(S:aG n):U:=gj (if _:n-1=0 then a 0 else S ⟨n-2,by omega⟩ 0) (S ⟨n-1,by omega⟩ 0) (S ⟨n-1,by omega⟩ 1)
def dS (a:K 2->U){n:Z}(c:1<=n)(b:K n->U)(S:aG n):U:=gk (if _:n-1=0 then a 1 else S ⟨n-2,by omega⟩ 1) (S ⟨n-1,by omega⟩ 0) (S ⟨n-1,by omega⟩ 1) (b ⟨n-1,by omega⟩)
def cZ (b:K 2->U)(a e:U):∀{n:Z},1<=n->(K n->U)->(K n->U)->aq
 | 0,f,_,_=>absurd f (by omega) | 1,_,d,c=>cX (b 0) (b 1) a e (d 0) (c 0)
 | n+2,_,d,c=>
  dK (d ⟨n+1,by omega⟩) (c ⟨n+1,by omega⟩)
   (cZ b a e (by omega:1<=n+1) (fun i=>d i.castSucc) (fun i=>c i.castSucc))
lemma mM (b:K 2->U)(a f:U):∀(m:Z)(g:1<=m),cZ b a f g (fun _=>W) (fun _=>W)=ch (m-1) (cX (b 0) (b 1) a f W W)
 | 0,g=>absurd g (by omega)
 | 1,_=>rfl
 | n+2,_=>by
  change dK W W (cZ b a f (by omega) (fun _=>W) (fun _=>W))=_
  rw[mM b a f (n+1) (by omega)]
  have c:∀k e,dK W W (ch k e)=ch (k+1) e:=by
   intro k;induction k with | zero=>intro e;rfl | succ k h=>intro e;exact h (dK W W e)
  have d:n+2-1=n+1:=(by omega);rw[d];exact c n (cX (b 0) (b 1) a f W W)
lemma lD {b:Type}[ae b](P:b->Prop)[DecidablePred P][ae {a:b // P a}](f:b->Z):(∑x:{a:b // P a},f x.1)=∑a:b,if P a then f a else 0:=by rw[<-we];refine fC (fun x _=>x.1) (fun x _=>cD.mpr ⟨aU _,x.2⟩) (fun _ _ _ _ h=>b9 h) (fun a c=>⟨⟨a,(cD.mp c).2⟩,aU _,rfl⟩) (fun _ _=>rfl)
lemma l3 (P:K 5->Prop):(∀i:K 5,P i)<->P 0/\P 1/\P 2/\P 3/\P 4:=by constructor;{intro h;exact⟨h 0,h 1,h 2,h 3,h 4⟩};{rintro⟨c,b,e,d,a⟩ ⟨i,f⟩;interval_cases i;{exact c};{exact b};{exact e};{exact d};{exact a}}
set_option maxHeartbeats 600000 in
open Classical in
lemma pn (d:K 2->U)(f ti:U):∀{n:Z}(E:1<=n)(g e:K n->U)(r o T n1:U){R P:Z},R+P<=5->((cZ d f ti E g e).g r o T n1).b R P=bV {S:aG n // ix d f ti E g e S/\S ⟨n-1,by omega⟩ 0=r/\S ⟨n-1,by omega⟩ 1=o/\dR d E S=T/\dS d E g S=n1/\am S 0=R/\am S 1=P}
 | 0,E,_,_,_,_,_,_,_,_,_=>absurd E (by omega)
 | 1,E,g,e,r,o,T,n1,R,P,hc=>by
  dsimp only[cZ]
  rw[sO (d 0) (d 1) f ti (g 0) (e 0) r o T n1 hc]
  have N:bV {S:aG 1 // ix d f ti E g e S/\S ⟨0,by omega⟩ 0=r/\S ⟨0,by omega⟩ 1=o/\dR d E S=T/\dS d E g S=n1/\am S 0=R/\am S 1=P}=if o=ti/\(f=V->r=d 0)/\(e 0=V->o=g 0)/\gj (d 0) r o=T/\gk (d 1) r o (g 0)=n1/\R=Y r/\P=Y o then 1 else 0:=by
    split_ifs with p;{rw[pS];let S0:aG 1:=fun _ c=>if c=0 then r else o;refine⟨⟨S0,?_,rfl,rfl,?_,?_,?_,?_⟩,?_⟩;{refine⟨fun ht=>p.2.1 ht,p.1,?_,fun i hi=>by have:=i.2;omega⟩;intro i a2;have c3:i=0:=M (by have:=i.2;omega);subst c3;exact p.2.2.1 a2};{unfold dR;simp[S0,p.2.2.2.1]};{unfold dS;simp[S0,p.2.2.2.2.1]};{unfold am;simp[S0,p.2.2.2.2.2.1]};{unfold am;simp[S0,p.2.2.2.2.2.2]};{rintro⟨S,_,l,j,_,_,_,_⟩;apply b9;funext i c;have c3:i=0:=M (by have:=i.2;omega);subst c3;rcases cF c with rfl|rfl;{exact l};{exact j}}};{rw[jT];refine⟨fun⟨S,s,l,j,z,B,a7,a5⟩=>p ?_⟩;have a3:(⟨0,by omega⟩:K 1)=0:=rfl;rw[a3]at l j;have A:am S 0=Y r:=(by unfold am;simp[l]);have y:am S 1=Y o:=(by unfold am;simp[j]);unfold dR at z;simp only[fh,↓aE,a3,l,j]at z;unfold dS at B;simp only[fh,↓aE,a3,l,j]at B;exact⟨j.symm.trans s.2.1,fun ht=>l.symm.trans (s.1 ht),fun hr=>j.symm.trans (s.2.2.1 0 hr),z,B,a7.symm.trans A,a5.symm.trans y⟩}
  exact N.symm
 | n+2,E,g,e,r,o,T,n1,R,P,hc=>
  by
  dsimp only[cZ];rw[vK (g ⟨n+1,by omega⟩) (e ⟨n+1,by omega⟩) r o T n1 _ hc];have m:∀S:aG (n+2),∀c:K 2,am S c=am (fun i:K (n+1)=>S i.castSucc) c+Y (S ⟨n+1,by omega⟩ c):=by intro S c;unfold am;rw[Fin.sum_univ_castSucc];rfl
  have w:∀(S:aG (n+2)),let S':aG (n+1):=fun i=>S i.castSucc
      (ix d f ti E g e S/\S ⟨n+1,by omega⟩ 0=r/\S ⟨n+1,by omega⟩ 1=o/\dR d E S=T/\dS d E g S=n1/\am S 0=R/\am S 1=P)<->(ix d f ti (by omega) (fun i=>g i.castSucc) (fun i=>e i.castSucc) S'/\S ⟨n+1,by omega⟩ 0=r/\S ⟨n+1,by omega⟩ 1=o/\jg (S' ⟨n,by omega⟩ 0) (S' ⟨n,by omega⟩ 1) (dR d (by omega) S') (dS d (by omega) (fun i=>g i.castSucc) S') r o (g ⟨n+1,by omega⟩) (e ⟨n+1,by omega⟩)=V/\gj (S' ⟨n,by omega⟩ 0) r o=T/\gk (S' ⟨n,by omega⟩ 1) r o (g ⟨n+1,by omega⟩)=n1/\Y r<=R/\Y o<=P/\am S' 0=R-Y r/\am S' 1=P-Y o):=by
    intro S;dsimp only;have e3:(n+2)-1=n+1:=(by omega);have e2:(n+2)-2=n:=(by omega);have b1:dR d E S=gj (S ⟨n,by omega⟩ 0) (S ⟨n+1,by omega⟩ 0) (S ⟨n+1,by omega⟩ 1):=(by unfold dR;simp only[show ¬((n+2)-1=0)by omega,↓aE];rfl);have b0:dS d E g S=gk (S ⟨n,by omega⟩ 1) (S ⟨n+1,by omega⟩ 0) (S ⟨n+1,by omega⟩ 1) (g ⟨n+1,by omega⟩):=by unfold dS;simp only[show ¬((n+2)-1=0)by omega,↓aE];rfl
    have L:∀(l:S ⟨n+1,by omega⟩ 0=r)(j:S ⟨n+1,by omega⟩ 1=o),((∀c:K 2,S ⟨n,by omega⟩ c.rev=S ⟨n,by omega⟩ c\/(if _:n=0 then d c else S ⟨n-1,by omega⟩ c)=S ⟨n,by omega⟩ c\/S ⟨n+1,by omega⟩ c=S ⟨n,by omega⟩ c\/(c=1/\g ⟨n,by omega⟩=S ⟨n,by omega⟩ c))/\(e ⟨n+1,by omega⟩=V->o=g ⟨n+1,by omega⟩))<->jg (S ⟨n,by omega⟩ 0) (S ⟨n,by omega⟩ 1) (dR d (by omega) (fun i:K (n+1)=>S i.castSucc)) (dS d (by omega) (fun i:K (n+1)=>g i.castSucc) (fun i:K (n+1)=>S i.castSucc))
          r o (g ⟨n+1,by omega⟩) (e ⟨n+1,by omega⟩)=V:=by
      intro l j;unfold jg dR dS gj gk;have d1:∀c:K 2,(if _:(n+1)-1=0 then d c else S (⟨(n+1)-2,by omega⟩:K (n+1)).castSucc c)=(if _:n=0 then d c else S ⟨n-1,by omega⟩ c):=fun c=>(by by_cases h0:n=0;{simp[h0]};{simp only[h0,show ¬((n+1)-1=0)by omega,↓aE];exact al (fun k=>S k c) (M (by simp))});have c4:(⟨(n+1)-1,by omega⟩:K (n+1)).castSucc=(⟨n,by omega⟩:K (n+2)):=M (by simp);dsimp only;rw[c4,d1 0,d1 1];have d4:(∀c:K 2,S ⟨n,by omega⟩ c.rev=S ⟨n,by omega⟩ c\/(if _:n=0 then d c else S ⟨n-1,by omega⟩ c)=S ⟨n,by omega⟩ c\/S ⟨n+1,by omega⟩ c=S ⟨n,by omega⟩ c\/(c=1/\g ⟨n,by omega⟩=S ⟨n,by omega⟩ c))<->((S ⟨n,by omega⟩ 1=S ⟨n,by omega⟩ 0\/(if _:n=0 then d 0 else S ⟨n-1,by omega⟩ 0)=S ⟨n,by omega⟩ 0\/r=S ⟨n,by omega⟩ 0)/\(S ⟨n,by omega⟩ 0=S ⟨n,by omega⟩ 1\/(if _:n=0 then d 1 else S ⟨n-1,by omega⟩ 1)=S ⟨n,by omega⟩ 1\/o=S ⟨n,by omega⟩ 1\/g ⟨n,by omega⟩=S ⟨n,by omega⟩ 1)):=(by simp only[ww,cW,cO,l,j,wx,j0,or_false,bZ]);rw[d4];generalize S ⟨n,by omega⟩ 0=a0;generalize S ⟨n,by omega⟩ 1=a1;generalize (if _:n=0 then d 0 else S ⟨n-1,by omega⟩ 0)=u0;generalize (if _:n=0 then d 1 else S ⟨n-1,by omega⟩ 1)=u1;generalize g ⟨n,by omega⟩=vn;generalize g ⟨n+1,by omega⟩=d3;generalize e ⟨n+1,by omega⟩=e4;cases a0<;>cases a1<;>cases u0<;>cases u1<;>cases r<;>cases o<;>cases vn<;>cases d3<;>cases e4<;>decide
    constructor;{rintro⟨s,l,j,z,B,a7,a5⟩;have A:=m S 0;rw[l,a7]at A;have y:=m S 1;rw[j,a5]at y;have e1:=(L l j).mp ⟨s.2.2.2 ⟨n,by omega⟩ (by dsimp only;omega),fun hr=>j ▸ s.2.2.1 ⟨n+1,by omega⟩ hr⟩;refine⟨⟨s.1,s.2.1,fun i hr=>s.2.2.1 i.castSucc hr,fun i hi c=>?_⟩,l,j,e1,by rw[b1,l,j]at z;exact z,by rw[b0,l,j]at B;exact B,by omega,by omega,by omega,by omega⟩;have h2:=s.2.2.2 i.castSucc (by rw[ky];omega) c;simpa only[ky,wy]using h2}
    . rintro⟨hpg',l,j,d2,z,B,f0,f1,hc0',hc1'⟩;have A:=m S 0;rw[l,hc0']at A;have y:=m S 1;rw[j,hc1']at y;obtain⟨a4,a6⟩:=(L l j).mpr d2;refine⟨⟨hpg'.1,hpg'.2.1,?_,?_⟩,l,j,by rw[b1,l,j];exact z,by rw[b0,l,j];exact B,by omega,by omega⟩;{intro i a2;by_cases a8:i.1 < n+1;{exact hpg'.2.2.1 ⟨i.1,a8⟩ a2};{have t:i=⟨n+1,by omega⟩:=M (by dsimp only;have:=i.2;omega);rw[t]at a2 ⊢;rw[j];exact a6 a2}}
      . intro i hi c;by_cases a8:i.1+1 < n+1;{have h2:=hpg'.2.2.2 ⟨i.1,by omega⟩ a8 c;simpa only[wy,q6]using h2}
        . have t:i=⟨n,Nat.lt_succ_of_lt (q7 n)⟩:=
            M (by dsimp only;have:=i.2;omega)
          clear a8;subst t;exact a4 c
  split_ifs with b2
  . let d0 (q0 q1 b4 b3:U) (S':aG (n+1)):Prop:=
      ix d f ti (by omega) (fun i=>g i.castSucc) (fun i=>e i.castSucc) S'/\S' ⟨n,by omega⟩ 0=q0/\S' ⟨n,by omega⟩ 1=q1/\dR d (by omega) S'=b4/\dS d (by omega) (fun i=>g i.castSucc) S'=b3/\am S' 0=R-Y r/\am S' 1=P-Y o
    let c2:=Σ q:{q:U×U×U×U //
        jg q.1 q.2.1 q.2.2.1 q.2.2.2 r o (g ⟨n+1,by omega⟩) (e ⟨n+1,by omega⟩)=V/\gj q.1 r o=T/\gk q.2.1 r o (g ⟨n+1,by omega⟩)=n1},
      {S':aG (n+1) // d0 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 S'}
    have I:bV c2=∑q:U×U×U×U,if jg q.1 q.2.1 q.2.2.1 q.2.2.2 r o (g ⟨n+1,by omega⟩) (e ⟨n+1,by omega⟩)=V/\gj q.1 r o=T/\gk q.2.1 r o (g ⟨n+1,by omega⟩)=n1 then
            ((cZ d f ti (by omega) (fun i=>g i.castSucc) (fun i=>e i.castSucc)).g q.1 q.2.1 q.2.2.1 q.2.2.2).b (R-Y r) (P-Y o)
          else 0:=by
      simp only[c2,gv];refine(lD _ (fun q:U×U×U×U=>bV {S':aG (n+1) // d0 q.1 q.2.1 q.2.2.1 q.2.2.2 S'})).trans ?_;apply ao rfl;intro q _;split_ifs with hq;{exact(pn d f ti (by omega) (fun i=>g i.castSucc) (fun i=>e i.castSucc) q.1 q.2.1 q.2.2.1 q.2.2.2 (by omega)).symm};{rfl}
    have u:∀S':aG (n+1),(fun i:K (n+1)=>(fun(i:K (n+2)) (c:K 2)=>if hi:i.1 < n+1 then S' ⟨i.1,hi⟩ c else if c=0 then r else o) i.castSucc)=S':=fun S'=>(by funext i c;dsimp only;rw[dO (by rw[ky];exact i.2)];exact al (fun k=>S' k c) (M (ky i)));rw[<-I];symm;apply ey
    refine {
        toFun:=fun⟨S,x⟩=>
          let h:=(w S).mp x;let S':aG (n+1):=fun i=>S i.castSucc
          ⟨⟨(S' ⟨n,by omega⟩ 0,S' ⟨n,by omega⟩ 1,dR d (by omega) S',dS d (by omega) (fun i=>g i.castSucc) S'),⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩⟩,⟨S',h.1,rfl,rfl,rfl,rfl,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2⟩⟩
        invFun:=fun⟨⟨⟨q0,q1,b4,b3⟩,hq⟩,⟨S',hS'⟩⟩=>
          let S:aG (n+2):=fun i c=>if hi:i.1 < n+1 then S' ⟨i.1,hi⟩ c else if c=0 then r else o
          ⟨S,(w S).mpr (by
            rw[u S',show S ⟨n+1,by omega⟩ 0=r by simp[S],show S ⟨n+1,by omega⟩ 1=o by simp[S]];exact⟨hS'.1,rfl,rfl,by rw[hS'.2.1,hS'.2.2.1,hS'.2.2.2.1,hS'.2.2.2.2.1];exact hq.1,by rw[hS'.2.1];exact hq.2.1,by rw[hS'.2.2.1];exact hq.2.2,b2.1,b2.2,hS'.2.2.2.2.2.1,hS'.2.2.2.2.2.2⟩)⟩
        left_inv:=fun⟨S,x⟩=>(by apply b9;funext i c;dsimp only;by_cases hi:i.1 < n+1;{rw[dO hi];exact al (fun k=>S k c) (M rfl)};{rw[fY hi];have t:i=⟨n+1,by omega⟩:=M (by dsimp only;have:=i.2;omega);rcases cF c with rfl|rfl;{simp only[↓ag];rw[t];exact x.2.1.symm};{simp only[wz,kw,↓ag];rw[t];exact x.2.2.1.symm}})
        right_inv:=fun⟨⟨⟨q0,q1,b4,b3⟩,hq⟩,⟨S',hS'⟩⟩=>by
          have v:=u S';have F:∀(a b:c2),a.1=b.1->a.2.1=b.2.1->a=b:=(by rintro⟨q1',⟨S1,_⟩⟩ ⟨q2',⟨S2,_⟩⟩ h1 h2;dsimp only at h1 h2;subst h1;subst h2;rfl);apply F;{apply b9;refine bP ?_ (bP ?_ (bP ?_ ?_));{dsimp only;rw[dO (by rw[ky];exact(⟨n,by omega⟩:K (n+1)).2)];exact hS'.2.1};{dsimp only;rw[dO (by rw[ky];exact(⟨n,by omega⟩:K (n+1)).2)];exact hS'.2.2.1};{dsimp only;rw[v];exact hS'.2.2.2.1};{dsimp only;rw[v];exact hS'.2.2.2.2.1}}
          . dsimp only;exact v }
  . symm;rw[jT];refine⟨fun⟨S,x⟩=>b2 ?_⟩;have h:=(w S).mp x;exact⟨h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩
open Classical in
lemma kY (d e:K 2->U)(f g y u:U){m:Z}(p:1<=m)(j l:K m->U){z x:Z}(hc:z+x<=5):(c5 (e 0) (e 1) g u (cZ d f y p j l)).b z x=bV {S:aG m // fF d e f g p j l S/\S ⟨0,by omega⟩ 1=y/\S ⟨m-1,by omega⟩ 1=u/\am S 0=z/\am S 1=x}:=by
 rw[iG]
 have n:∀S:aG m,(fF d e f g p j l S/\S ⟨0,by omega⟩ 1=y/\S ⟨m-1,by omega⟩ 1=u/\am S 0=z/\am S 1=x)<->(ix d f y p j l S/\S ⟨m-1,by omega⟩ 1=u/\(g=V->S ⟨m-1,by omega⟩ 0=e 0)/\(dR d p S=V->e 0=S ⟨m-1,by omega⟩ 0)/\(dS d p j S=V->e 1=u)/\am S 0=z/\am S 1=x):=by
  intro S;have o:∀(r:S ⟨m-1,by omega⟩ 1=u),(∀c:K 2,S ⟨m-1,by omega⟩ c.rev=S ⟨m-1,by omega⟩ c\/(if _:m-1=0 then d c else S ⟨(m-1)-1,by omega⟩ c)=S ⟨m-1,by omega⟩ c\/e c=S ⟨m-1,by omega⟩ c\/(c=1/\j ⟨m-1,by omega⟩=S ⟨m-1,by omega⟩ c))<->((dR d p S=V->e 0=S ⟨m-1,by omega⟩ 0)/\(dS d p j S=V->e 1=u)):=(by intro r;unfold dR dS gj gk;have N:∀c:K 2,(if _:m-1=0 then d c else S ⟨(m-1)-1,by omega⟩ c)=(if _:m-1=0 then d c else S ⟨m-2,by omega⟩ c):=fun c=>(by by_cases h0:m-1=0;{simp[h0]};{simp only[h0,↓aE];exact al (fun k=>S k c) (M (by dsimp only;omega))});have a2:(∀c:K 2,S ⟨m-1,by omega⟩ c.rev=S ⟨m-1,by omega⟩ c\/(if _:m-1=0 then d c else S ⟨(m-1)-1,by omega⟩ c)=S ⟨m-1,by omega⟩ c\/e c=S ⟨m-1,by omega⟩ c\/(c=1/\j ⟨m-1,by omega⟩=S ⟨m-1,by omega⟩ c))<->((S ⟨m-1,by omega⟩ 1=S ⟨m-1,by omega⟩ 0\/(if _:m-1=0 then d 0 else S ⟨m-2,by omega⟩ 0)=S ⟨m-1,by omega⟩ 0\/e 0=S ⟨m-1,by omega⟩ 0)/\(S ⟨m-1,by omega⟩ 0=S ⟨m-1,by omega⟩ 1\/(if _:m-1=0 then d 1 else S ⟨m-2,by omega⟩ 1)=S ⟨m-1,by omega⟩ 1\/e 1=S ⟨m-1,by omega⟩ 1\/j ⟨m-1,by omega⟩=S ⟨m-1,by omega⟩ 1)):=(by simp only[ww,cW,cO,N,wx,j0,or_false,bZ]);rw[a2,r];generalize S ⟨m-1,by omega⟩ 0=a0;generalize (if _:m-1=0 then d 0 else S ⟨m-2,by omega⟩ 0)=u0;generalize (if _:m-1=0 then d 1 else S ⟨m-2,by omega⟩ 1)=u1;generalize j ⟨m-1,by omega⟩=vm;generalize e 0=a6;generalize e 1=a4;cases a0<;>cases u<;>cases u0<;>cases u1<;>cases vm<;>cases a6<;>cases a4<;>decide);constructor
  . rintro⟨⟨ht,hb,v,w⟩,F,r,I,B⟩
    have hl:=(o r).mp (by
     intro c;have h:=w ⟨m-1,by omega⟩ c;simp only[show(m-1)+1=m by omega,↓aE]at h;exact h)
    refine⟨⟨ht,F,v,fun i hi c=>?_⟩,r,hb,hl.1,hl.2,I,B⟩;have h:=w i c;simp only[show ¬(i.1+1=m)by omega,↓aE]at h;exact h
  . rintro⟨⟨ht,F,v,A⟩,r,hb,a5,a3,I,B⟩;have hl:=(o r).mpr ⟨a5,a3⟩;refine⟨⟨ht,hb,v,fun i c=>?_⟩,F,r,I,B⟩;by_cases hi:i.1+1=m;{have L:i=⟨m-1,by omega⟩:=M (by dsimp only;omega);rw[L];simp only[show(m-1)+1=m by omega,↓aE];exact hl c};{simp only[hi,↓aE];exact A i (by have:=i.2;omega) c}
 let E:=Σ q:{q:U×U×U //
    (g=V->q.1=e 0)/\(q.2.1=V->e 0=q.1)/\(q.2.2=V->e 1=u)},
  {S:aG m // ix d f y p j l S/\S ⟨m-1,by omega⟩ 0=q.1.1/\S ⟨m-1,by omega⟩ 1=u/\dR d p S=q.1.2.1/\dS d p j S=q.1.2.2/\am S 0=z/\am S 1=x}
 have s:bV E=∑P:U,∑R:U,∑T:U,if(g=V->P=e 0)/\(R=V->e 0=P)/\(T=V->e 1=u)then
      ((cZ d f y p j l).g P u R T).b z x
     else 0:=by
  simp only[E,gv];refine(lD _ (fun q:U×U×U=>bV {S:aG m // ix d f y p j l S/\S ⟨m-1,by omega⟩ 0=q.1/\S ⟨m-1,by omega⟩ 1=u/\dR d p S=q.2.1/\dS d p j S=q.2.2/\am S 0=z/\am S 1=x})).trans ?_;simp only[ew];apply ao rfl;intro P _;apply ao rfl;intro R _;apply ao rfl;intro T _;split_ifs with hq;{exact(pn d f y p j l P u R T hc).symm};{rfl}
 rw[<-s];apply ey
 refine {
    toFun:=fun⟨⟨⟨P,R,T⟩,hq⟩,⟨S,t⟩⟩=>
     ⟨S,(n S).mpr ⟨t.1,t.2.2.1,by rw[t.2.1];exact hq.1,by rw[t.2.1,t.2.2.2.1];exact hq.2.1,by rw[t.2.2.2.2.1];exact hq.2.2,t.2.2.2.2.2.1,t.2.2.2.2.2.2⟩⟩
    invFun:=fun⟨S,t⟩=>
     let h:=(n S).mp t
     ⟨⟨(S ⟨m-1,by omega⟩ 0,dR d p S,dS d p j S),⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩⟩,⟨S,h.1,rfl,h.2.1,rfl,rfl,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩⟩
    left_inv:=fun⟨⟨⟨P,R,T⟩,hq⟩,⟨S,t⟩⟩=>(by have a1:∀(a b:E),a.1=b.1->a.2.1=b.2.1->a=b:=(by rintro⟨q1',⟨S1,_⟩⟩ ⟨q2',⟨S2,_⟩⟩ h1 h2;dsimp only at h1 h2;subst h1;subst h2;rfl);exact a1 _ _ (b9 (bP t.2.1 (bP t.2.2.2.1 t.2.2.2.2.1))) rfl)
    right_inv:=fun⟨S,_⟩=>rfl }
def au (o:a9 U)(x:U):Prop:=
 match o with
 | none=>True | some v=>x=v
instance (o:a9 U) (x:U):Decidable (au o x):=by unfold au;cases o<;>infer_instance
lemma g6 (e f l g:O)(d c:a9 U)(j h:Z):((gN e f l g).b d c).b j h=∑k:U,∑i:U,if au d k/\au c i then(match k,i with
   | false,false=>e | false,true=>f
   | true,false=>l | true,true=>g).b j h
  else 0:=by
 simp only[nf];cases d with | none=>{cases c with | none=>simp[gN,B9.b,au,O.l];ring | some b=>cases b<;>(simp[gN,B9.b,au,O.l];ring)} | some a=>{cases a<;>cases c with | none=>simp[gN,B9.b,au,O.l];ring | some b=>cases b<;>simp[gN,B9.b,au]}
def aB (f:U->U->U->U->aq):b7:=
 let b (t0 t1 tn:U):B2 (B2 (B2 B9)):=
  let h:=f t0 t1 tn W;let g:=f t0 t1 tn V
  let e (b0 b1:U):B2 B9:=
   ⟨gN (c5 b0 b1 W W h) (c5 b0 b1 W V h) (c5 b0 b1 W W g) (c5 b0 b1 W V g),gN (c5 b0 b1 V W h) (c5 b0 b1 V V h) (c5 b0 b1 V W g) (c5 b0 b1 V V g)⟩
  let c (b0:U):=B2.mk (e b0 W) (e b0 V);B2.mk (c W) (c V)
 let a (t0 t1:U):=B2.mk (b t0 t1 W) (b t0 t1 V);let d (t0:U):=B2.mk (a t0 W) (a t0 V);B2.mk (d W) (d V)
lemma fI (f:U->U->U->U->aq)(g c d b a e:U):(aB f).c g c d b a e=gN (c5 b a e W (f g c d W)) (c5 b a e V  (f g c d W)) (c5 b a e W (f g c d V)) (c5 b a e V  (f g c d V)):=by cases g<;>cases c<;>cases d<;>cases b<;>cases a<;>cases e<;>rfl
lemma vE (c b d a:U)(g:U->U->Z):az c b d a (fun f e=>∑x:U,∑y:U,if au f x/\au e y then g x y else 0)=∑x:U,∑y:U,if(c=V->x=b\/y=b)/\(d=V->x=a\/y=a)then g x y else 0:=by cases c<;>cases b<;>cases d<;>cases a<;>(simp[az,au];try omega)
lemma C4.ext {x y:C4}(b:x.n=y.n)(a:x.d=y.d)(d:x.e=y.e)(c:x.b=y.b):x=y:=by cases x;cases y;simp_all
def dD (A:aZ):C4:=⟨A 0 0,A 0 1,A 1 0,A 1 1⟩
def f6:C4 ≃ aZ where
 toFun:=C4.c
 invFun:=dD
 left_inv:=fun⟨_,_,_,_⟩=>rfl
 right_inv:=fun A=>by
  funext r k;rcases cF r with rfl|rfl<;>rcases cF k with rfl|rfl<;>rfl
instance:ae C4:=jW aZ f6.symm
lemma C4.s {a b:C4}(h:a.r=b.r):a=b:=by
 cases a;cases b;unfold C4.r at h
 rename_i a0 a1 a2 a3 b0 b1 b2 b3
 cases a0<;>cases a1<;>cases a2<;>cases a3<;>cases b0<;>cases b1<;>cases b2<;>cases b3<;>simp[Y]at h ⊢
lemma ie {a:Type}(l:J a)(f:a->Z):Q l f=(l.map f).sum:=by induction l with | nil=>rfl | cons x c b=>simp[Q,b]
def eE (q:b6):Prop:=let(tl,tr,bl,br):=q;(∀r c:K 2,Y (tl.c r c)+Y (br.c r.rev c.rev)=Y (tr.c r c.rev)+Y (bl.c r.rev c))/\tl.m=V/\tr.m=V/\bl.m=V/\br.m=V
lemma rb:dl.Nodup:=by have d:jw.Nodup:=(by decide);unfold dl;refine gz.mpr ⟨?_,?_⟩;{intro⟨t,g,s,k⟩ _;refine gz.mpr ⟨?_,?_⟩;{intro⟨m,h,A,l⟩ _;refine gz.mpr ⟨?_,?_⟩;{intro⟨j,r,u,v⟩ _;refine List.Nodup.filterMap ?_ d;intro⟨z,w,o,p⟩ ⟨x,i,n,y⟩ q e f;dsimp only at e f;split_ifs at e f;{simp only[Option.mem_def,Option.some.injEq]at e f;have a:=e.trans f.symm;simp only[Prod.mk.injEq,C4.mk.injEq]at a;rcases a with⟨⟨_,_,_,rfl⟩,⟨_,_,rfl,_⟩,⟨_,rfl,_,_⟩,⟨rfl,_,_,_⟩⟩;rfl};{simp at f};{simp at e};{simp at e}};{exact d.imp_of_mem fun {p1 p2} _ _ hne q b c=>(by simp only[fW,lO,Option.some.injEq]at b c;rcases b with⟨_,_,_,b⟩;rcases c with⟨_,_,_,c⟩;have a:=b.trans c.symm;rcases p1 with⟨_,_,_,_⟩;rcases p2 with⟨_,_,_,_⟩;simp only[Prod.mk.injEq,C4.mk.injEq]at a;exact hne (by rcases a with⟨⟨_,_,rfl,_⟩,⟨_,_,_,rfl⟩,⟨rfl,_,_,_⟩,⟨_,rfl,_,_⟩⟩;rfl))}};{exact d.imp_of_mem fun {p1 p2} _ _ hne q b c=>(by simp only[dZ,fW,lO,Option.some.injEq]at b c;rcases b with⟨_,_,_,_,_,b⟩;rcases c with⟨_,_,_,_,_,c⟩;have a:=b.trans c.symm;rcases p1 with⟨_,_,_,_⟩;rcases p2 with⟨_,_,_,_⟩;simp only[Prod.mk.injEq,C4.mk.injEq]at a;exact hne (by rcases a with⟨⟨_,rfl,_,_⟩,⟨rfl,_,_,_⟩,⟨_,_,_,rfl⟩,⟨_,_,rfl,_⟩⟩;rfl))}};{exact d.imp_of_mem fun {p1 p2} _ _ hne q b c=>(by simp only[dZ,fW,lO,Option.some.injEq]at b c;rcases b with⟨_,_,_,_,_,_,_,b⟩;rcases c with⟨_,_,_,_,_,_,_,c⟩;have a:=b.trans c.symm;rcases p1 with⟨_,_,_,_⟩;rcases p2 with⟨_,_,_,_⟩;simp only[Prod.mk.injEq,C4.mk.injEq]at a;exact hne (by rcases a with⟨⟨rfl,_,_,_⟩,⟨_,rfl,_,_⟩,⟨_,_,rfl,_⟩,⟨_,_,_,rfl⟩⟩;rfl))}
lemma kk (q:b6):q∈dl<->eE q:=by rcases q with⟨⟨E,o,m,N⟩,⟨g,f,P,A⟩,⟨F,j,B,R⟩,⟨i,I,p,n⟩⟩;have d:(∀r c:K 2,Y ((C4.mk E o m N).c r c)+Y ((C4.mk i I p n).c r.rev c.rev)=Y ((C4.mk g f P A).c r c.rev)+Y ((C4.mk F j B R).c r.rev c))<->(Y E+Y n=Y f+Y B/\Y o+Y p=Y g+Y R/\Y m+Y I=Y A+Y F/\Y N+Y i=Y P+Y j):=(by constructor;{intro h;exact⟨h 0 0,h 0 1,h 1 0,h 1 1⟩};{rintro⟨a6,T,a5,a4⟩ r c;rcases cF r with rfl|rfl<;>rcases cF c with rfl|rfl<;>assumption});unfold eE;dsimp only;rw[d];have a:∀w x y z:U,(w,x,y,z)∈jw<->Y w+Y z=Y x+Y y:=(by intro w x y z;cases w<;>cases x<;>cases y<;>cases z<;>decide);simp only[dl,dZ,fW,lO,Option.some.injEq,cq];constructor;{rintro⟨⟨_,_,_,_⟩,v,⟨_,_,_,_⟩,u,⟨_,_,_,_⟩,S,⟨_,_,_,_⟩,k,b,e⟩;simp only[Prod.mk.injEq,C4.mk.injEq]at e;rcases e with⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩;exact⟨⟨(a _ _ _ _).mp v,(a _ _ _ _).mp u,(a _ _ _ _).mp S,(a _ _ _ _).mp k⟩,b.1.1.1,b.1.1.2,b.1.2,b.2⟩};{rintro⟨⟨v,u,S,k⟩,l,t,L,s⟩;exact⟨(E,f,B,n),(a _ _ _ _).mpr v,(o,g,R,p),(a _ _ _ _).mpr u,(m,A,F,I),(a _ _ _ _).mpr S,(N,P,j,i),(a _ _ _ _).mpr k,⟨⟨⟨l,t⟩,L⟩,s⟩,rfl⟩}
open Classical in
lemma pG (f:b6->Z):(∑q:{q:b6 // eE q},f q.1)=Q dl f:=by
 classical
 rw[ie];have a:(dl.map f).sum=∑q∈dl.toFinset,f q:=(by rw[lP _ rb]);rw[a];refine fC (fun q _=>q.1) (fun q _=>by rw[jj,kk];exact q.2) (fun _ _ _ _ h=>b9 h) (fun q b=>⟨⟨q,(kk q).mp (jj.mp b)⟩,aU _,rfl⟩) (fun _ _=>rfl)
lemma ii (A:aZ):(dD A).c=A:=f6.right_inv A
lemma om {n k s:Z}{x:K n->K n->U}(h:hE k s x):hE k s (fun i j=>x i j.rev):=by
 intro r c f o;rw[<-h r (n-k - c) f (by omega)]
 refine fC (fun p _=>(p.1,p.2.rev))
  (fun p e=>by
   simp only[cD,aU,bZ,q8]at e ⊢;have:=p.2.2;omega)
  (fun a _ b _ d=>by
   rcases a with⟨m,l⟩;rcases b with⟨g,q⟩;simp only[Prod.mk.injEq]at d;exact bP d.1 (Fin.rev_involutive.injective d.2))
  (fun p e=>⟨(p.1,p.2.rev),by
   simp only[cD,aU,bZ,q8]at e ⊢;have:=p.2.2;omega,bP rfl (iS p.2)⟩)
  (fun _ _=>rfl)
lemma oo {n k s:Z}{x:K n->K n->U}(h:hE k s x):hE k s (fun i j=>x j i):=by intro r c d e;rw[<-h c r e d];refine fC (fun p _=>(p.2,p.1)) (fun p a=>by simp only[cD,aU,bZ]at a ⊢;exact⟨a.2.2.1,a.2.2.2,a.1,a.2.1⟩) (fun _ _ _ _ b=>bP (al jV b) (al ik b)) (fun p a=>⟨(p.2,p.1),by simp only[cD,aU,bZ]at a ⊢;exact⟨a.2.2.1,a.2.2.2,a.1,a.2.1⟩,rfl⟩) (fun _ _=>rfl)
lemma eG (h i:O)(b d a c g:Z)(j:g<=5):bd h i b d a c g=∑f:K 6,∑e:K 6,if f.1+e.1=g/\c<=f.1+b/\a<=e.1+d then h.b f.1 e.1*i.b (e.1+d-a) (f.1+b-c)else 0:=by interval_cases g<;>simp only[bd,Fin.sum_univ_six,iQ,il,nh,show(3:K 6).1=3 from rfl,show(4:K 6).1=4 from rfl,show(5:K 6).1=5 from rfl,lQ,iW,wt,q4,kw,j0,bZ,↓ag,aY,eN,cq,cd]
lemma oD (s t r u:O)(f n j g l m i k o:Z)(I:o<=5):ja s t r u f n j g l m i k o=∑a:K 6,∑c:K 6,∑e:K 6,∑d:K 6,if a.1+c.1+e.1+d.1=o/\g<=a.1+f/\j<=c.1+n/\k<=e.1+l/\i<=d.1+m then s.b a.1 c.1*t.b (c.1+n-j) (a.1+f-g)*r.b e.1 d.1*u.b (d.1+m-i) (e.1+l-k)else 0:=by
 have A:∀p:Z,(let y:=bd s t f n j g p;if y==0 then 0 else y*bd r u l m i k (o-p)) =
   bd s t f n j g p*bd r u l m i k (o-p):=by
  intro p;dsimp only;split_ifs with h;{simp only[bW]at h;rw[h,eB]};{rfl}
 have q:(∑p∈be (o+1),bd s t f n j g p*bd r u l m i k (o-p))=∑a:K 6,∑c:K 6,∑e:K 6,∑d:K 6,if a.1+c.1+e.1+d.1=o/\g<=a.1+f/\j<=c.1+n/\k<=e.1+l/\i<=d.1+m then
     s.b a.1 c.1*t.b (c.1+n-j) (a.1+f-g)*r.b e.1 d.1*u.b (d.1+m-i) (e.1+l-k)
    else 0:=by
  have w:∀p∈be (o+1),bd s t f n j g p*bd r u l m i k (o-p)=∑a:K 6,∑c:K 6,∑e:K 6,∑d:K 6,if(a.1+c.1=p/\e.1+d.1=o-p)/\g<=a.1+f/\j<=c.1+n/\k<=e.1+l/\i<=d.1+m then
      s.b a.1 c.1*t.b (c.1+n-j) (a.1+f-g)*r.b e.1 d.1*u.b (d.1+m-i) (e.1+l-k)
     else 0:=by
   intro p v;simp only[d6]at v;rw[eG _ _ _ _ _ _ p (by omega),eG _ _ _ _ _ _ (o-p) (by omega)];simp only[wA];apply ao rfl;intro a _;apply ao rfl;intro c _;simp only[gU];apply ao rfl;intro e _;apply ao rfl;intro d _;by_cases x:a.1+c.1=p/\g<=a.1+f/\j<=c.1+n;{by_cases B:e.1+d.1=o-p/\k<=e.1+l/\i<=d.1+m;{rw[aN x,aN B,aN ⟨⟨x.1,B.1⟩,x.2.1,x.2.2,B.2.1,B.2.2⟩];ring};{rw[aN x,aJ B,aJ (by tauto),e6]}};{rw[aJ x,eB,aJ (by tauto)]}
  rw[ao rfl w];rw[dY];apply ao rfl;intro a _;rw[dY];apply ao rfl;intro c _;rw[dY];apply ao rfl;intro e _;rw[dY];apply ao rfl;intro d _;by_cases E:a.1+c.1+e.1+d.1=o;{have z:a.1+c.1∈be (o+1):=(by simp only[d6];omega);rw[kz (a.1+c.1)];{simp[E,show e.1+d.1=o-(a.1+c.1)by omega]};{intro b _ L;rw[aJ];omega};{intro F;exact absurd z F}};{rw[aJ (by tauto)];apply aX;intro p v;simp only[d6]at v;rw[aJ];omega}
 rw[<-q];interval_cases o<;>simp only[ja,A,fS,Finset.sum_range_zero,iW,lQ,eN]
lemma mv {b:Type}[ae b](P:Prop)[Decidable P](f:b->Z):(if P then ∑a:b,f a else 0)=∑a:b,if P then f a else 0:=by split_ifs<;>simp
lemma oN (P a:Prop)[Decidable P][Decidable a](n:Z):(if P then if a then n else 0 else 0)=if P/\a then n else 0:=by split_ifs<;>tauto
lemma vd (w t s v u A z x:a9 U)(I B E F:U->U->Z):(∑m:U,∑q:U,if au w m/\au t q then I m q else 0)*(∑n:U,∑l:U,if au s n/\au v l then B n l else 0)*(∑j:U,∑r:U,if au u j/\au A r then E j r else 0)*(∑o:U,∑k:U,if au z o/\au x k then F o k else 0)=∑m:U,∑j:U,if au w m/\au u j then ∑n:U,∑r:U,if au s n/\au A r then ∑q:U,∑o:U,if au t q/\au z o then ∑l:U,∑k:U,if au v l/\au x k then I m q*B n l*E j r*F o k else 0 else 0 else 0 else 0:=by
 have N:(∑m:U,∑q:U,if au w m/\au t q then I m q else 0)*(∑n:U,∑l:U,if au s n/\au v l then B n l else 0)*(∑j:U,∑r:U,if au u j/\au A r then E j r else 0)*(∑o:U,∑k:U,if au z o/\au x k then F o k else 0)=∑m:U,∑q:U,∑n:U,∑l:U,∑j:U,∑r:U,∑o:U,∑k:U,if(au w m/\au t q)/\(au s n/\au v l)/\(au u j/\au A r)/\(au z o/\au x k)then
     I m q*B n l*E j r*F o k
    else 0:=by
  have y:∀{α β:Type}[ae α][ae β](f:α->Z)(g:β->Z),(∑a:α,f a)*(∑b:β,g b)=∑p:α×β,f p.1*g p.2:=by intro α β _ _ f g;rw[ew,wA];exact ao rfl fun a _=>gU _ _ _
  have L:∀(f:U->U->Z),(∑a:U,∑b:U,f a b)=∑p:U×U,f p.1 p.2:=
   fun f=>(ew (fun p:U×U=>f p.1 p.2)).symm
  rw[L,L,L,L,y,y,y];simp only[ew];apply ao rfl;intro m _;apply ao rfl;intro q _;apply ao rfl;intro n _;apply ao rfl;intro l _;apply ao rfl;intro j _;apply ao rfl;intro r _;apply ao rfl;intro o _;apply ao rfl;intro k _;by_cases T:au w m/\au t q<;>by_cases a0:au s n/\au v l<;>by_cases S:au u j/\au A r<;>by_cases h4:au z o/\au x k<;>simp[T,a0,S,h4]
 have P :
   (∑m:U,∑j:U,if au w m/\au u j then ∑n:U,∑r:U,if au s n/\au A r then ∑q:U,∑o:U,if au t q/\au z o then ∑l:U,∑k:U,if au v l/\au x k then I m q*B n l*E j r*F o k else 0 else 0 else 0 else 0) =
   ∑m:U,∑j:U,∑n:U,∑r:U,∑q:U,∑o:U,∑l:U,∑k:U,if(au w m/\au u j)/\(au s n/\au A r)/\(au t q/\au z o)/\(au v l/\au x k)then
     I m q*B n l*E j r*F o k
    else 0:=by
  simp only[mv,oN]
 rw[N,P]
 let σ:(U×U×U×U×U×U×U×U) ≃ (U×U×U×U×U×U×U×U):=
  {
   toFun:=fun(m,q,n,l,j,r,o,k)=>(m,j,n,r,q,o,l,k)
   invFun:=fun(m,j,n,r,q,o,l,k)=>(m,q,n,l,j,r,o,k)
   left_inv:=fun⟨_,_,_,_,_,_,_,_⟩=>rfl
   right_inv:=fun⟨_,_,_,_,_,_,_,_⟩=>rfl }
 have R:∀g:U->U->U->U->U->U->U->U->Z,(∑a,∑b,∑c,∑d,∑e,∑f,∑h,∑i,g a b c d e f h i)=∑p:U×U×U×U×U×U×U×U,g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2:=(by intro g;simp only[ew]);rw[R,R]
 exact gr σ _ _ (fun⟨m,q,n,l,j,r,o,k⟩=>by
  dsimp only[σ];split_ifs<;>tauto)
lemma vZ (k n:Z):∑i∈be (n+1),cC (k+i) k=cC (k+n+1) (k+1):=by induction n with | zero=>simp[Nat.choose_self] | succ n a=>rw[fS,a,show k+(n+1)=k+n+1 by omega,add_comm];exact(pQ (k+n+1) k).symm
lemma rv {m:Z}(C:aM m)(b1:aS C=5)(q:∀i j:K m,C i j=V->aV C i j=V)(i j:K m)(c0:0 < i.1)(a3:i.1+1 < m)(b4:0 < j.1)(a7:j.1+1 < m)(I:C i j=W):aV C i j=V:=by
 by_contra b2;have hf:aV C i j=W:=(by cases h:aV C i j<;>simp_all);have d:∀i' j':K m,Adj (i,j) (i',j')->C i' j'=V:=(by intro i' j' R;cases hc:C i' j';{exfalso;have ht:aV C i j=V:=(by unfold aV;rw[dj];exact⟨i',j',R,hc.trans I.symm⟩);rw[hf]at ht;exact bC ht};{rfl});let k:K m×K m:=(⟨i.1-1,by omega⟩,j);let l:K m×K m:=(⟨i.1+1,a3⟩,j);let u:K m×K m:=(i,⟨j.1-1,by omega⟩);let z:K m×K m:=(i,⟨j.1+1,a7⟩);have N:C k.1 k.2=V:=d _ _ (ak ⟨rfl,ak (by dsimp[k];omega)⟩);have A:C l.1 l.2=V:=d _ _ (ak ⟨rfl,ai rfl⟩);have a2:C u.1 u.2=V:=d _ _ (ai ⟨rfl,ak (by dsimp[u];omega)⟩);have a5:C z.1 z.2=V:=d _ _ (ai ⟨rfl,ai rfl⟩);have f:=q k.1 k.2 N;unfold aV at f;rw[dj]at f;rcases f with⟨a4,a6,x,E⟩;let q1:K m×K m:=(a4,a6);have t:C q1.1 q1.2=V:=E.trans N;have g:=q l.1 l.2 A;unfold aV at g;rw[dj]at g;rcases g with⟨a1,a8,w,L⟩;let q2:K m×K m:=(a1,a8);have v:C q2.1 q2.2=V:=L.trans A;have e:∀a b:K m×K m,Adj a b->(a.1.1=b.1.1/\(a.2.1+1=b.2.1\/b.2.1+1=a.2.1))\/(a.2.1=b.2.1/\(a.1.1+1=b.1.1\/b.1.1+1=a.1.1)):=(by intro a b b0;rcases b0 with⟨h1,S⟩|⟨h1,S⟩;{exact ai ⟨al aP h1,S⟩};{exact ak ⟨al aP h1,S⟩});have r:=e k q1 x;have o:=e l q2 w;have n:q1≠(i,j):=(by intro h;rw[h]at t;rw[I]at t;exact bC t);have F:q2≠(i,j):=(by intro h;rw[h]at v;rw[I]at v;exact bC v);have c:∀a b:K m×K m,(a.1.1≠b.1.1\/a.2.1≠b.2.1)->a≠b:=fun a b h B=>(by subst B;exact h.elim (fun h1=>h1 rfl) (fun S=>S rfl));let s:ad (K m×K m):={k,l,u,z,q1,q2};have y:s.card=6:=by dsimp only[s];rw[lR (by simp only[gR,gq,lZ];exact⟨c _ _ (ai (by dsimp[k,l];omega)),c _ _ (ai (by dsimp[k,u];omega)),c _ _ (ai (by dsimp[k,z];omega)),c _ _ (by dsimp[k]at r ⊢;omega),c _ _ (by dsimp[k,l]at o ⊢;omega)⟩),lR (by simp only[gR,gq,lZ];exact⟨c _ _ (ai (by dsimp[l,u];omega)),c _ _ (ai (by dsimp[l,z];omega)),c _ _ (by dsimp[k,l]at r ⊢;omega),c _ _ (by dsimp[l]at o ⊢;omega)⟩),lR (by simp only[gR,gq,lZ];exact⟨c _ _ (ak (by dsimp[u,z];omega)),c _ _ (by dsimp[k,u]at r ⊢;omega),c _ _ (by dsimp[l,u]at o ⊢;omega)⟩),lR (by simp only[gR,gq,lZ];exact⟨c _ _ (by dsimp[k,z]at r ⊢;omega),c _ _ (by dsimp[l,z]at o ⊢;omega)⟩),lR (by simp only[gq];intro B;rw[<-B]at o;apply n;ext<;>(dsimp[k,l]at r o ⊢;omega)),Finset.card_singleton]
 have b3:∑p∈s,Y (C p.1 p.2)<=∑p:K m×K m,Y (C p.1 p.2):=
  q9 (fun _=>cw _)
 have a0:∑p∈s,Y (C p.1 p.2)=6:=(by have T:∀p∈s,Y (C p.1 p.2)=1:=(by intro p hp;simp only[s,gR,gq]at hp;rcases hp with rfl|rfl|rfl|rfl|rfl|rfl<;>simp[N,A,a2,a5,t,v,Y]);rw[ao rfl T,pP,y];rfl);have P:∑p:K m×K m,Y (C p.1 p.2)=aS C:=(by unfold aS;rw[ew]);omega
open Classical in
lemma qC {m:Z}(hm:2<=m):PM 5 m=bV {C:aM m // aS C=5/\∀i j:K m,C i j=V->aV C i j=V}:=by
 unfold PM;have f0:1<=m:=(by omega);have s:∀A:aZ,bv A=0<->A=fun _ _=>W:=(by intro A;constructor;{intro h0;funext r c;have h:Y (A r c)<=bv A:=(by unfold bv;rcases cF r with rfl|rfl<;>rcases cF c with rfl|rfl<;>omega);cases hb:A r c with | false=>rfl | true=>rw[hb]at h;simp[Y]at h;omega};{intro h;subst h;rfl});have q:∀S:aG m,aw S=0<->S=fun _ _=>W:=(by intro S;constructor;{intro h0;funext i c;unfold aw am at h0;have b0:∑k:K m,Y (S k c)=0:=(by rcases cF c with rfl|rfl<;>omega);have hi:=nb.mp b0 i (aU i);cases hb:S i c with | false=>rfl | true=>rw[hb]at hi;simp[Y]at hi};{intro h;subst h;simp[aw,am]});let o:aZ:=fun _ _=>W;let n:aG m:=fun _ _=>W
 have E:∀(TL P N BR:aZ)(L R T B:aG m)(C:aM m),gZ TL P N BR L R T B C->aS C=5->TL=o/\P=o/\N=o/\BR=o/\L=n/\R=n/\T=n/\B=n:=by
  intro TL P N BR L R T B C e h6;have z:TL=o:=(s TL).mp (by have:=e.2.2.2;omega);have hL:L=n:=(q L).mp (by have:=e.2.2.2;omega);have hT:T=n:=(q T).mp (by have:=e.2.2.2;omega);have c3:∀c:K 2,am R c.rev+dm P c.rev=0:=fun c=>(by have h:=e.2.2.1 c;rw[z,hL]at h;simpa only[am,dm,o,n,oi,qa,aY]using h);have b1:∀r:K 2,am B r.rev+dp N r.rev=0:=fun r=>(by have h:=e.2.1 r;rw[z,hT]at h;simpa only[am,dp,o,n,oi,qa,aY]using h);have e4:=c3 0;have e2:=c3 1;have h2:=b1 0;have d2:=b1 1;simp only[cW,cO,dm,dp]at e4 e2 h2 d2;have hR:R=n:=(q R).mp (by unfold aw;omega);have hB:B=n:=(q B).mp (by unfold aw;omega);have a1:P=o:=(s P).mp (by unfold bv;omega);have a0:N=o:=(s N).mp (by unfold bv;omega)
  have a4:BR=o:=(s BR).mp (by
   have d1:=e.1 0 0;have c1:=e.1 0 1;have d0:=e.1 1 0;have a7:=e.1 1 1;rw[z,a1,a0]at d1 c1 d0 a7;simp[cO,o]at d1 c1 d0 a7;unfold bv;omega)
  exact⟨z,a1,a0,a4,hL,hR,hT,hB⟩
 apply ey
 refine {
   toFun:=fun⟨⟨x,a3,a5⟩,h5⟩=>
    let b:=aT x;let TL:=b.1.1;let P:=b.1.2.1;let N:=b.1.2.2.1;let BR:=b.1.2.2.2;let L:=b.2.1.1;let R:=b.2.1.2.1;let T:=b.2.1.2.2.1;let B:=b.2.1.2.2.2;let C:=b.2.2;have hx:ax TL P N BR L R T B C=x:=fN x;have e:=(gG TL P N BR L R T B C).mp (by rw[hx];exact a3);have a2:=(kj hm TL P N BR L R T B C).mp (by rw[hx];exact a5)
    ⟨C,h5,fun i j f=>by
     obtain⟨_,_,_,_,hL,hR,hT,hB⟩:=E TL P N BR L R T B C e h5;rcases a2 with⟨_,_,_,_,_,_,_,_,⟨_,_,h3,_⟩,⟨_,_,d4,_⟩,⟨_,_,e1,_⟩,⟨_,_,f2,_⟩,a6,b2,a8,c4,c2⟩;by_contra f1;have g:aV C i j=W:=dh.mpr f1;have g0:=i.2;have e3:=j.2;have l:∀{S:aG m}{k:K m}{v:U},S=n->S k 1=v->v=V->False:=fun hS t hv=>by rw[hS,hv]at t;exact bC t
     by_cases h4:i.1=0;{have w:i=⟨0,by omega⟩:=M h4;rw[w]at g f;by_cases F:j.1=0;{have d:j=⟨0,by omega⟩:=M F;rw[d]at g f;rcases b2 g with t|t;exact l hL t f;exact l hT t f};{by_cases c0:j.1+1=m;{have d:j=⟨m-1,by omega⟩:=M (by dsimp only;omega);rw[d]at g f;rcases a8 g with t|t;exact l hR t f;exact l hT t f};{exact l hT (e1 j (by unfold dW;simp[g];omega)) f}}}
     . by_cases h7:i.1+1=m;{have w:i=⟨m-1,by omega⟩:=M (by dsimp only;omega);rw[w]at g f;by_cases F:j.1=0;{have d:j=⟨0,by omega⟩:=M F;rw[d]at g f;rcases c4 g with t|t;exact l hL t f;exact l hB t f};{by_cases c0:j.1+1=m;{have d:j=⟨m-1,by omega⟩:=M (by dsimp only;omega);rw[d]at g f;rcases c2 g with t|t;exact l hR t f;exact l hB t f};{exact l hB (f2 j (by unfold dT;simp[g];omega)) f}}}
       . by_cases F:j.1=0;{have d:j=⟨0,by omega⟩:=M F;rw[d]at g f;exact l hL (h3 i (by unfold dU;simp[g];omega)) f}
         . by_cases c0:j.1+1=m;{have d:j=⟨m-1,by omega⟩:=M (by dsimp only;omega);rw[d]at g f;exact l hR (d4 i (by unfold dV;simp[g];omega)) f}
           . have:=a6 i j (by omega) (by omega) (by omega) (by omega);rw[g]at this;exact bC this⟩
   invFun:=fun⟨C,h5,u⟩=>
    have e:gZ o o o o n n n n C:=
     ⟨fun _ _=>rfl,fun _=>by simp[o,n,am,dp],fun _=>by simp[o,n,am,dm],by simp[o,n,bv,aw,am,h5]⟩
    have a:∀i j:K m,aV C i j=W->C i j=W:=fun i j g=>(by cases hc:C i j;rfl;rw[u i j hc]at g;exact bC g)
    have p:∀(b4 I:K m->U),(∀i,I i=V->b4 i=W)->fF (fun _=>W) (fun _=>W) W W f0 b4 I n:=fun _ _ b3=>
     ⟨fun h=>bC h,fun h=>bC h,fun i hi=>(b3 i hi).symm,fun _ _=>ai rfl⟩
    have a2:k5 hm o o o o n n n n C:=
     ⟨rfl,rfl,rfl,rfl,fun h=>bC h,fun h=>bC h,fun h=>bC h,fun h=>bC h,p _ _ (fun i y=>by unfold dU at y;simp only[cd]at y;exact a _ _ y.2.2),p _ _ (fun i y=>by unfold dV at y;simp only[cd]at y;exact a _ _ y.2.2),p _ _ (fun j y=>by unfold dW at y;simp only[cd]at y;exact a _ _ y.2.2),p _ _ (fun j y=>by unfold dT at y;simp only[cd]at y;exact a _ _ y.2.2),fun i j g3 d3 g2 g1=>by
         cases hc:C i j;{exact rv C h5 u i j g3 d3 g2 g1 hc}
         . exact u i j hc,
       fun h=>ai (a _ _ h).symm,fun h=>ai (a _ _ h).symm,fun h=>ai (a _ _ h).symm,fun h=>ai (a _ _ h).symm⟩
    ⟨⟨ax o o o o n n n n C,(gG o o o o n n n n C).mpr e,(kj hm o o o o n n n n C).mpr a2⟩,by rw[ig];exact h5⟩
   left_inv:=fun⟨⟨x,a3,_⟩,h5⟩=>(by apply b9;apply b9;let b:=aT x;have hx:ax b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2 b.2.1.1 b.2.1.2.1 b.2.1.2.2.1 b.2.1.2.2.2 b.2.2=x:=fN x;have e:=(gG _ _ _ _ _ _ _ _ _).mp (by rw[hx];exact a3);obtain⟨z,a1,a0,a4,hL,hR,hT,hB⟩:=E _ _ _ _ _ _ _ _ _ e h5;dsimp only;rw[z,a1,a0,a4,hL,hR,hT,hB]at hx;exact hx)
   right_inv:=fun⟨C,_,_⟩=>by apply b9;dsimp only;rw[ig] }
lemma lC (r n:Z):(∑k∈be n,cC k r)=cC n (r+1):=by induction n with | zero=>simp | succ n a=>rw[fS,a,pQ];ring
abbrev cn (a:Z)(rg:J U)(m:Z):Type:={f:K a->K m // (∀k:K (a-1),(f ⟨k.1,by omega⟩).1<(f ⟨k.1+1,by omega⟩).1)/\(∀k:K (a-1),decide ((f ⟨k.1,by omega⟩).1+1<(f ⟨k.1+1,by omega⟩).1)=rg.getD k.1 W)}
abbrev jp (a:Z)(rg:J U)(L:Z):Type:={f:K a->K (L+1) // (∀k:K (a-1),(f ⟨k.1,by omega⟩).1<(f ⟨k.1+1,by omega⟩).1)/\(∀k:K (a-1),decide ((f ⟨k.1,by omega⟩).1+1<(f ⟨k.1+1,by omega⟩).1)=rg.getD k.1 W)/\(∀h:0 < a,(f ⟨a-1,by omega⟩).1=L)}
lemma l8 {c:Type}:∀l:J c,l≠[]->∃d x,l=d++[x]
 | [],h=>absurd rfl h | [x],_=>⟨[],x,rfl⟩
 | x::y::a,_=>by
  obtain⟨d,z,b⟩:=l8 (y::a) (by simp)
  exact⟨x::d,z,by simp[b]⟩
lemma cn.b {a m:Z}{j:J U}(s:cn a j m)(u v:K a)(i:u.1<=v.1):(s.1 u).1+(v.1-u.1)<=(s.1 v).1:=by have b:∀d:Z,(g:u.1+d < a)->(s.1 u).1+d<=(s.1 ⟨u.1+d,g⟩).1:=(by intro d;induction d with | zero=>intro _;simp | succ d e=>intro g;have l:=e (by omega);have k:=s.2.1 ⟨u.1+d,by omega⟩;dsimp only at k;have f:(⟨u.1+(d+1),g⟩:K a)=⟨u.1+d+1,by omega⟩:=M (by dsimp only;omega);rw[f];omega);have h:=b (v.1-u.1) (by omega);have c:(⟨u.1+(v.1-u.1),by omega⟩:K a)=v:=M (by dsimp only;omega);rw[c]at h;exact h
lemma cn.strictMono {a m:Z}{c:J U}(s:cn a c m):StrictMono s.1:=by intro u v b;have huv':u.1 < v.1:=b;have h:=s.b u v (qb huv');exact Fin.lt_def.mpr (by omega)
lemma cn.injective {a m:Z}{b:J U}(s:cn a b m):kx s.1:=s.strictMono.injective
lemma cn.c {a m:Z}{i:J U}(s:cn a i m)(u v:K a):(s.1 u).1+1=(s.1 v).1<->u.1+1=v.1/\i.getD u.1 W=W:=by constructor;{intro j;have e:u.1+1=v.1:=(by rcases Nat.lt_trichotomy u.1 v.1 with h|h|h;{have:=s.b u v (qb h);omega};{have:u=v:=M h;subst this;omega};{have:=s.b v u (qb h);omega});refine⟨e,?_⟩;have b:=s.2.2 ⟨u.1,by omega⟩;dsimp only at b;have c:(⟨u.1,by omega⟩:K a)=u:=M rfl;have d:(⟨u.1+1,by omega⟩:K a)=v:=M e;rw[c,d]at b;rw[<-b];simp[j]};{rintro⟨e,g⟩;have b:=s.2.2 ⟨u.1,by omega⟩;have f:=s.2.1 ⟨u.1,by omega⟩;dsimp only at b f;have c:(⟨u.1,by omega⟩:K a)=u:=M rfl;have d:(⟨u.1+1,by omega⟩:K a)=v:=M e;rw[c,d]at b f;rw[g]at b;simp only[d9]at b;omega}
lemma vM {k m:Z}{f g:K k->K m}(v:StrictMono f)(w:StrictMono g)(q:e0 f=e0 g):f=g:=by funext i;have b:∀n:Z,(a:n < k)->f ⟨n,a⟩=g ⟨n,a⟩:=(by intro n;induction n using Nat.strong_induction_on with | h n x=>{intro a;rcases lt_trichotomy (f ⟨n,a⟩) (g ⟨n,a⟩)with u|s|t;{exfalso;have d:f ⟨n,a⟩∈e0 g:=(by rw[<-q];exact⟨⟨n,a⟩,rfl⟩);rcases d with⟨j,l⟩;by_cases e:j.1 < n;{have r:=x j.1 e j.2;have p:f ⟨j.1,j.2⟩ < f ⟨n,a⟩:=v (qc.mpr e);rw[r,q6,l]at p;exact lt_irrefl _ p};{have c:g ⟨n,a⟩<=g j:=w.monotone (wB.mpr (by omega));rw[l]at c;exact not_lt_of_ge c u}};{exact s};{exfalso;have d:g ⟨n,a⟩∈e0 f:=(by rw[q];exact⟨⟨n,a⟩,rfl⟩);rcases d with⟨j,l⟩;by_cases e:j.1 < n;{have r:=x j.1 e j.2;have o:g ⟨j.1,j.2⟩ < g ⟨n,a⟩:=w (qc.mpr e);rw[<-r,q6,l]at o;exact lt_irrefl _ o};{have c:f ⟨n,a⟩<=f j:=v.monotone (wB.mpr (by omega));rw[l]at c;exact not_lt_of_ge c t}}});exact b i.1 i.2
open Classical in
lemma rq:∀(a:Z),1<=a->∀(d:J U),d.length=a-1->∀L:Z,bV (jp a d L)=if a+d.count V<=L+1 then cC (L+1-a) (d.count V)else 0:=by
 intro a;induction a with
 | zero=>intro ha;omega
 | succ a ih=>
  cases a with
  | zero=>
   intro _ d j L;have a6:d=[]:=fU j;subst a6;simp only[mZ,jk,dL,pU,show 1<=L+1 by omega,↓ag]
   have a1:Unique (jp 1 [] L):=
    {
     default:=⟨fun _=>⟨L,by omega⟩,fun k=>absurd k.2 (by omega),fun k=>absurd k.2 (by omega),fun _=>rfl⟩
     uniq:=fun⟨f,_,_,c⟩=>by
      apply b9;funext i;have hi:i=⟨0,by omega⟩:=M (by have:=i.2;omega);subst hi;exact M (c (by omega)) }
   exact Fintype.card_unique
  | succ a=>
   intro _ d j L;have N:d≠[]:=(by intro h;subst h;simp at j);obtain⟨rg',b,rfl⟩:=l8 _ N;have hlen':rg'.length=a:=(by simp at j;omega);have n:∀k:Z,k < a->(rg'++[b]).getD k W=rg'.getD k W:=(by intro k s;simp only[aD,lS (by omega:k < rg'.length)]);have e:(rg'++[b]).getD a W=b:=(by simp only[aD,kA (by omega:rg'.length<=a),hlen',fh,wC,bg]);let S:=Σ p:{p:K L // decide (p.1+1 < L)=b},jp (a+1) rg' p.1.1
   have o:bV (jp (a+2) (rg'++[b]) L)=bV S:=by
    apply ey
    refine {
      toFun:=fun⟨f,r,v,c⟩=>
       have hlast':(f ⟨a+1,by omega⟩).1=L:=c (by omega);have R:(f ⟨a,by omega⟩).1 < L:=(by have:=r ⟨a,by omega⟩;dsimp only at this;rw[hlast']at this;exact this);have a5:decide ((f ⟨a,by omega⟩).1+1 < L)=b:=(by have:=v ⟨a,by omega⟩;dsimp only at this;rw[hlast',e]at this;exact this);have E:∀i:K (a+1),(f ⟨i.1,by omega⟩).1<=(f ⟨a,by omega⟩).1:=by intro i;have hs:=cn.b ⟨f,r,v⟩ ⟨i.1,by omega⟩ ⟨a,by omega⟩ (by dsimp only;omega);dsimp only at hs;omega
       ⟨⟨⟨(f ⟨a,by omega⟩).1,R⟩,a5⟩,⟨fun i=>⟨(f ⟨i.1,by have:=i.2;omega⟩).1,Nat.lt_succ_of_le (E i)⟩,fun k=>r ⟨k.1,by omega⟩,fun k=>by have:=v ⟨k.1,by omega⟩;dsimp only at this;rw[n k.1 k.2]at this;exact this,fun _=>rfl⟩⟩
      invFun:=fun⟨⟨p,hp⟩,⟨g,q,w,l⟩⟩=>
       have A:(g ⟨a,by omega⟩).1=p.1:=l (by omega)
       ⟨fun i=>if hi:i.1 < a+1 then⟨(g ⟨i.1,hi⟩).1,by have:=(g ⟨i.1,hi⟩).2;omega⟩else⟨L,by omega⟩,fun k=>by
         by_cases s:k.1 < a;{simp only[show k.1 < a+1 by omega,show k.1+1 < a+1 by omega,↓aE];exact q ⟨k.1,s⟩}
         . have P:k.1=a:=(by have:=k.2;omega);simp only[P,show a < a+1 by omega,show ¬(a+1 < a+1)by omega,↓aE];rw[A];exact p.2,
        fun k=>by
         by_cases s:k.1 < a;{simp only[show k.1 < a+1 by omega,show k.1+1 < a+1 by omega,↓aE,n k.1 s];exact w ⟨k.1,s⟩}
         . have P:k.1=a:=(by have:=k.2;omega);simp only[P,show a < a+1 by omega,show ¬(a+1 < a+1)by omega,↓aE,e];rw[A];exact hp,
        fun _=>by simp⟩
      left_inv:=fun⟨f,_,_,c⟩=>(by apply b9;funext i;dsimp only;split_ifs with hi;{exact M rfl};{have I:i=⟨a+1,by omega⟩:=M (by dsimp only;have:=i.2;omega);rw[I];exact M (c (by omega)).symm})
      right_inv:=fun⟨⟨p,hp⟩,⟨g,q,w,l⟩⟩=>by
       have A:(g ⟨a,by omega⟩).1=p.1:=l (by omega);have T:∀x y:S,x.1=y.1->(∀i:K (a+1),(x.2.1 i).1=(y.2.1 i).1)->x=y:=(by rintro⟨p1,⟨g1,_⟩⟩ ⟨p2,⟨g2,_⟩⟩ h1 h2;dsimp only at h1 h2;subst h1;have hg:g1=g2:=funext fun i=>M (h2 i);subst hg;rfl);apply T;{dsimp only;simp only[show a < a+1 by omega,↓aE];exact b9 (M A)}
       . intro i;dsimp only;simp only[i.2,↓aE] }
   rw[o];simp only[S,gv];refine(lD _ (fun p:K L=>bV (jp (a+1) rg' p.1))).trans ?_;have a2:=fun p:K L=>ih (by omega) rg' hlen' p.1;simp only[a2];cases b
   ·
    have u:(rg'++[W]).count V=rg'.count V:=(by simp);rw[u];cases L with | zero=>simp;omega | succ L=>rw[kz ⟨L,by omega⟩];{simp only[show ¬(L+1 < L+1)by omega,decide_false,↓ag,show a+1+1+rg'.count V<=L+1+1<->a+1+rg'.count V<=L+1 by omega,show L+1+1-(a+1+1)=L+1-(a+1)by omega]};{intro p _ N;have:p.1≠L:=fun h=>N (M h);have hlt':p.1+1 < L+1:=(by have:=p.2;omega);simp[hlt']};{intro a3;exact absurd (aU _) a3}
   ·
    have u:(rg'++[V]).count V=rg'.count V+1:=(by simp);rw[u];have m:(∑p:K L,if decide (p.1+1 < L)=V then(if a+1+rg'.count V<=p.1+1 then cC (p.1+1-(a+1)) (rg'.count V)else 0)else 0)=∑k∈be (L-1),if a+1+rg'.count V<=k+1 then cC (k+1-(a+1)) (rg'.count V)else 0:=(by rw[gw (fun k=>if decide (k+1 < L)=V then(if a+1+rg'.count V<=k+1 then cC (k+1-(a+1)) (rg'.count V)else 0)else 0)];cases L with | zero=>simp | succ L=>rw[fS,kG (show ¬(L+1 < L+1)by omega)];simp only[aI,↓ag,aY,dL];apply ao rfl;intro k s;simp only[d6]at s;rw[aN (kH (by omega))]);rw[m];by_cases a0:a+1+1+(rg'.count V+1)<=L+1;{rw[aN a0];set z:=rg'.count V;have B:∑k∈be (L-1),(if a+1+z<=k+1 then cC (k+1-(a+1)) z else 0)=∑t∈be (L+1-(a+1+1)),cC t z:=(by have h1:L-1=a+(L+1-(a+1+1)):=(by omega);rw[h1,im];have F:∑k∈be a,(if a+1+z<=k+1 then cC (k+1-(a+1)) z else 0)=0:=(by apply aX;intro k s;simp only[d6]at s;rw[aJ (by omega)]);rw[F,eN];apply ao rfl;intro t _;by_cases ht:z<=t;{rw[aN (by omega),show a+t+1-(a+1)=t by omega]};{rw[aJ (by omega),wD (by omega)]});rw[B,lC]};{rw[aJ a0];apply aX;intro k s;simp only[d6]at s;rw[aJ (by omega)]}
open Classical in
lemma ox (a:Z)(A:1<=a)(b:J U)(q:b.length=a-1)(m:Z):bV (cn a b m)=if a+b.count V<=m then cC (m-a+1) (b.count V+1)else 0:=by
 let S:=Σ L:K m,jp a b L.1
 have u:bV (cn a b m)=bV S:=by
   apply ey
   refine {
    toFun:=fun⟨f,h,e⟩=>
     have c:∀i:K a,(f i).1<=(f ⟨a-1,by omega⟩).1:=fun i=>(by have w:=cn.b ⟨f,h,e⟩ i ⟨a-1,by omega⟩ (by dsimp only;have:=i.2;omega);dsimp only at w;omega)
     ⟨f ⟨a-1,by omega⟩,⟨fun i=>⟨(f i).1,by have:=c i;omega⟩,h,e,fun _=>rfl⟩⟩
    invFun:=fun⟨L,⟨g,j,l,_⟩⟩=>
     ⟨fun i=>⟨(g i).1,by have:=(g i).2;have:=L.2;omega⟩,j,l⟩
    left_inv:=fun⟨f,_,_⟩=>rfl
    right_inv:=fun⟨L,⟨g,_,_,o⟩⟩=>by
     have s:(⟨(g ⟨a-1,by omega⟩).1,by have:=(g ⟨a-1,by omega⟩).2;have:=L.2;omega⟩:K m)=L:=
      M (o (by omega))
     have p:∀x y:S,x.1=y.1->(∀i:K a,(x.2.1 i).1=(y.2.1 i).1)->x=y:=(by rintro⟨N,⟨F,_⟩⟩ ⟨R,⟨E,_⟩⟩ r v;dsimp only at r v;subst r;have I:F=E:=funext fun i=>M (v i);subst I;rfl);exact p _ _ s (fun _=>rfl) }
 rw[u];simp only[S,gv,rq a A b q];rw[gw (fun L=>if a+b.count V<=L+1 then cC (L+1-a) (b.count V)else 0)];set z:=b.count V;by_cases c:a+z<=m
 . rw[aN c];have r:m=(a-1)+(m-a+1):=by omega
   conv_lhs=>rw[r,im]
   have n:∑k∈be (a-1),(if a+z<=k+1 then cC (k+1-a) z else 0)=0:=(by apply aX;intro k B;simp only[d6]at B;rw[aJ (by omega)]);rw[n,eN];have d:∑t∈be (m-a+1),(if a+z<=(a-1)+t+1 then cC ((a-1)+t+1-a) z else 0)=∑t∈be (m-a+1),cC t z:=(by apply ao rfl;intro t _;by_cases P:z<=t;{rw[aN (by omega),show a-1+t+1-a=t by omega]};{rw[aJ (by omega),wD (by omega)]});rw[d,lC]
 . rw[aJ c];apply aX;intro L s;simp only[d6]at s;rw[aJ (by omega)]
lemma oS {n:Z}{m e g f:U}{z:Z}(h:(m,e,g,f,z)∈gF n):z<=n:=by unfold gF at h;simp only[dZ,dH,Prod.mk.injEq]at h;rcases h with⟨i,d,l,c,k,a,j,b,rfl,rfl,rfl,rfl,rfl⟩;have:=hG i;have:=hG l;have:=hG k;have:=hG j;split_ifs at d c a b<;>simp_all [Y]<;>omega
def jh (a z m:Z):Z:=if a+z<=m then cC (m-a+1) (z+1)else 0
lemma pK (a z m:Z)(e:1<=a)(c:a<=5)(f:z < a)(d:2<=m)(b:m<=10):(mW a z).b m=jh a z m:=by interval_cases a<;>interval_cases z<;>interval_cases m<;>decide
lemma kp {a:Type}(l:J a)(f:a->bS)(m:Z)(e:2<=m)(b:m<=10):(ee l f).b m=Q l (fun x=>(f x).b m):=by have d:g4.b m=0:=(by interval_cases m<;>rfl);have c:∀x y:bS,(x.add y).b m=x.b m+y.b m:=(by intro x y;interval_cases m<;>rfl);induction l with | nil=>exact d | cons x h g=>simp only[ee,Q,c,g]
def kd:bS:=ee [1,2,3,4,5] fun a=>df a [1,2,3,4,5]
def g9 (c b:Z)(a:J R5):Prop:=a.length=c/\(∀r∈a,0 < r.c/\∀j:Z,b<=j->r.b j=W)/\(∀j:Z,j < b->∃r∈a,r.b j=V)/\(a.map R5.c).sum=5
lemma sJ (g e:Z)(v:1<=g)(x:g<=5)(y:1<=e)(t:e<=5):(f9 g e).Nodup:=by have n:(j7 e (6-g)).Nodup:=(by interval_cases g<;>interval_cases e<;>decide);have p:∀(c s:Z)(k:R5)(a:J R5),(f9.go (R5.i e) (j7 e (6-g)) c s k a).Nodup:=(by intro c;induction c with | zero=>intro s k a;unfold f9.go;split_ifs<;>simp | succ i z=>intro s k a;unfold f9.go;refine gz.mpr ⟨?_,?_⟩;{intro r _;dsimp only;split_ifs;{exact z _ _ _};{simp}};{exact n.imp_of_mem fun {r1 r2} _ _ hne f h1 h2=>(by have d:∀(c:Z)(s:Z)(k:R5)(a f:J R5),f∈f9.go (R5.i e) (j7 e (6-g)) c s k a->f.drop c=a:=(by intro r';induction r' with | zero=>{intro s' cu' cur' xs' hx';unfold f9.go at hx';split_ifs at hx' with h;{simp only[lT]at hx';subst hx';simp};{simp at hx'}} | succ q l=>{intro s' cu' cur' xs' hx';unfold f9.go at hx';simp only[dZ]at hx';rcases hx' with⟨u,_,hx'⟩;split_ifs at hx' with h;{have w:=l _ _ _ _ hx';have j:xs'.drop (q+1)=(xs'.drop q).tail:=(by rw[<-List.drop_one,ni,n5]);rw[j,w];rfl};{simp at hx'}});dsimp only at h1 h2;split_ifs at h1 with A;{split_ifs at h2 with B;{have m:=d i _ _ (r1::a) f h1;have o:=d i _ _ (r2::a) f h2;exact hne ((List.cons.inj (m.symm.trans o)).1)};{simp at h2}};{simp at h1})});exact p g 0 aO []
lemma oU (c f:Z)(z:1<=c)(A:c<=5)(r:R5):r∈j7 c f<->0 < r.c/\r.c<=f/\∀j:Z,c<=j->r.b j=W:=by
 have i:∀q k n t o:U,(∀j:Z,c<=j->(R5.mk q k n t o).b j=W)<->(1 < c\/k=W)/\(2 < c\/n=W)/\(3 < c\/t=W)/\(4 < c\/o=W):=by
  intro q k n t o;constructor;{intro h;refine⟨?_,?_,?_,?_⟩;{exact if m:1 < c then ai m else ak (h 1 (by omega))};{exact if u:2 < c then ai u else ak (h 2 (by omega))};{exact if l:3 < c then ai l else ak (h 3 (by omega))};{exact if s:4 < c then ai s else ak (h 4 (by omega))}}
  . rintro⟨m,u,l,s⟩ j I
    match j with | 0=>omega | 1=>exact m.elim (fun h=>by omega) id | 2=>exact u.elim (fun h=>by omega) id | 3=>exact l.elim (fun h=>by omega) id | 4=>exact s.elim (fun h=>by omega) id | _+5=>rfl
 have a:∀(p:Prop)[Decidable p](b:U),b∈(if p then[W,V]else[W])<->(p\/b=W):=(by intro p _ b;split_ifs with h;{cases b<;>simp[h]};{cases b<;>simp[h]});rcases r with⟨q,k,n,t,o⟩;rw[i];unfold j7;simp only[dZ,fW];constructor;{rintro⟨L,_,F,x,E,y,N,v,B,w,e⟩;simp only[lO,Option.some.injEq,R5.mk.injEq,cq,cd]at e;rcases e with⟨⟨d,g⟩,rfl,rfl,rfl,rfl,rfl⟩;exact⟨d,g,(a _ _).mp x,(a _ _).mp y,(a _ _).mp v,(a _ _).mp w⟩};{rintro⟨d,g,m,u,l,s⟩;exact⟨q,by cases q<;>simp,k,(a _ _).mpr m,n,(a _ _).mpr u,t,(a _ _).mpr l,o,(a _ _).mpr s,by simp[d,g]⟩}
lemma oV (F i:Z)(e1:1<=F)(e2:F<=5)(a8:1<=i)(a7:i<=5)(n:J R5):n∈f9 F i<->g9 F i n:=by
 have z:∀B:R5,B.eq (R5.i i)=V<->(∀j:Z,j < i->B.b j=V)/\(∀j:Z,i<=j->B.b j=W):=(by intro⟨b0,b1,b2,b3,b4⟩;have E:∀(k:Z)(bk:U),(R5.mk b0 b1 b2 b3 b4).b k=bk->(∀j < i,(R5.mk b0 b1 b2 b3 b4).b j=V)->(∀j,i<=j->(R5.mk b0 b1 b2 b3 b4).b j=W)->bk=decide (k < i):=(by intro k bk hk ha hb;by_cases h:k < i;{rw[kH h,<-hk];exact ha k h};{rw[kG h,<-hk];exact hb k (by omega)});have h1:(∀j:Z,j < i->(R5.mk b0 b1 b2 b3 b4).b j=V)/\(∀j:Z,i<=j->(R5.mk b0 b1 b2 b3 b4).b j=W)<->(b0=V)/\(b1=decide (1 < i))/\(b2=decide (2 < i))/\(b3=decide (3 < i))/\(b4=decide (4 < i)):=(by constructor;{rintro⟨ha,hb⟩;exact⟨ha 0 (by omega),E 1 b1 rfl ha hb,E 2 b2 rfl ha hb,E 3 b3 rfl ha hb,E 4 b4 rfl ha hb⟩};{rintro⟨rfl,rfl,rfl,rfl,rfl⟩;refine⟨fun j L=>?_,fun j L=>?_⟩;{match j with | 0=>rfl | 1=>exact kH L | 2=>exact kH L | 3=>exact kH L | 4=>exact kH L | _+5=>omega};{match j with | 0=>omega | 1=>exact kG (by omega) | 2=>exact kG (by omega) | 3=>exact kG (by omega) | 4=>exact kG (by omega) | _+5=>rfl}});rw[h1];interval_cases i<;>cases b0<;>cases b1<;>cases b2<;>cases b3<;>cases b4<;>decide)
 have R:∀a b:R5,∀j:Z,(a.j b).b j=(a.b j||b.b j):=by
  intro⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ j
  match j with | 0 | 1 | 2 | 3 | 4 | _+5=>rfl
 have d0:∀(a1 s:Z)(B:R5)(q:J R5),s=(q.map R5.c).sum->(∀j:Z,B.b j=V<->∃r∈q,r.b j=V)->(∀r∈q,0 < r.c/\∀j:Z,i<=j->r.b j=W)->(n∈f9.go (R5.i i) (j7 i (6-F)) a1 s B q<->∃d:J R5,n=d++q/\d.length=a1/\(∀r∈d,0 < r.c/\r.c<=6-F/\∀j:Z,i<=j->r.b j=W)/\(∀j:Z,j < i->∃r∈n,r.b j=V)/\(n.map R5.c).sum=5):=by
  intro a1;induction a1 with
  | zero=>intro s B q hs A p;unfold f9.go;have S:∀j:Z,i<=j->B.b j=W:=(by intro j L;cases hb:B.b j;{rfl};{obtain⟨r,y,a2⟩:=(A j).mp hb;rw[(p r y).2 j L]at a2;exact bC a2});constructor;{intro hx;split_ifs at hx with h;{simp only[lT]at hx;subst hx;simp only[cq,bW]at h;have c4:=((z B).mp h.1).1;exact⟨[],rfl,rfl,by simp,fun j L=>(A j).mp (c4 j L),by omega⟩};{simp at hx}};{rintro⟨d,c,e,_,m,g⟩;have c3:d=[]:=fU e;subst c3;simp only[iq]at c;subst c;have d1:(B.eq (R5.i i)&&(s==5))=V:=(by simp only[cq,bW];exact⟨(z B).mpr ⟨fun j L=>(A j).mpr (m j L),S⟩,by omega⟩);rw[aN d1];simp}
  | succ T ih=>
   intro s B q hs A p
   have a3:∀r:R5,(0 < r.c/\r.c<=6-F/\∀j:Z,i<=j->r.b j=W)->(∀j:Z,(B.j r).b j=V<->∃u∈r::q,u.b j=V)/\(∀u∈r::q,0 < u.c/\∀j:Z,i<=j->u.b j=W):=fun r hr'=>
     ⟨fun j=>by
       rw[R,d7,A j];simp only[eL];exact⟨fun h=>h.elim (fun⟨u,o,a0⟩=>⟨u,ak o,a0⟩) (fun a2=>⟨r,ai rfl,a2⟩),fun⟨u,o,a0⟩=>o.elim (fun he=>ak (he ▸ a0)) (fun hu'=>ai ⟨u,hu',a0⟩)⟩,
      fun u o=>(eL.mp o).elim (fun he=>he ▸ ⟨hr'.1,hr'.2.2⟩) (p u)⟩
   unfold f9.go;simp only[dZ];constructor
   . rintro⟨r,y,P⟩;have hr':=(oU i (6-F) a8 a7 r).mp y;split_ifs at P with a6
     . have ⟨hcu',hcur'⟩:=a3 r hr'
       obtain⟨d,c,e,f,m,g⟩:=
        (ih (s+r.c) (B.j r) (r::q) (by simp[hs];omega) hcu' hcur').mp P
       refine⟨d++[r],by simpa[eA]using c,by simp[e],?_,m,g⟩;intro u o;simp only[n8,lT]at o;exact o.elim (f u) (fun he=>he ▸ hr')
     . simp at P
   . rintro⟨d,c,e,f,m,g⟩;have a4:d≠[]:=(by intro h;subst h;simp at e);obtain⟨pref',r,rfl⟩:=l8 _ a4;have hplen':pref'.length=T:=(by simp at e;omega);have hr':0 < r.c/\r.c<=6-F/\∀j:Z,i<=j->r.b j=W:=f r (by simp);have a5:T<=(pref'.map R5.c).sum:=(by have h1:∀l:J R5,(∀u∈l,0 < u.c)->l.length<=(l.map R5.c).sum:=fun l=>(by induction l with | nil=>intro _;simp | cons u us d3=>intro hl;simp only[bx,cb,dx];have:=hl u cy;have:=d3 (fun v hv=>hl v (cx u hv));omega);rw[<-hplen'];exact h1 pref' (fun u o=>(f u (by simp[o])).1));have a6:s+r.c+T<=5:=(by rw[c]at g;simp only[eA,fQ,jX,ir,cb,dx]at g;omega);refine⟨r,(oU i (6-F) a8 a7 r).mpr hr',?_⟩;rw[aN a6];have ⟨hcu',hcur'⟩:=a3 r hr'
     exact(ih (s+r.c) (B.j r) (r::q) (by simp[hs];omega) hcu' hcur').mpr
       ⟨pref',by simpa[eA]using c,hplen',fun u o=>f u (by simp[o]),m,g⟩
 unfold f9;rw[d0 F 0 aO [] rfl (fun j=>by match j with | 0 | 1 | 2 | 3 | 4 | _+5=>simp[aO,R5.b]) (by simp)];unfold g9;constructor;{rintro⟨d,c,N,f,m,g⟩;simp only[gV]at c;subst c;exact⟨N,fun r y=>⟨(f r y).1,(f r y).2.2⟩,m,g⟩};{rintro⟨N,c,m,g⟩;have I:∀r∈n,r.c<=6-F:=(by intro r y;have c1:∀l:J R5,(∀u∈l,0 < u.c)->∀u∈l,u.c+(l.length-1)<=(l.map R5.c).sum:=(by intro l;induction l with | nil=>intro _ u o;simp at o | cons x xs d2=>{intro hl u o;have c0:xs.length<=(xs.map R5.c).sum:=(by have h1:∀t:J R5,(∀v∈t,0 < v.c)->t.length<=(t.map R5.c).sum:=(by intro t;induction t with | nil=>intro _;simp | cons v vs c2=>intro ht;simp only[bx,cb,dx];have:=ht v cy;have:=c2 (fun w hw=>ht w (cx v hw));omega);exact h1 xs (fun v hv=>hl v (cx x hv)));simp only[eL]at o;simp only[bx,cb,dx];rcases o with rfl|o;{omega};{have hx:=hl x cy;have h2:=d2 (fun v hv=>hl v (cx x hv)) u o;have a4:xs≠[]:=(by intro h;subst h;simp at o);have d4:0 < xs.length:=wE a4;omega}});have:=c1 n (fun u o=>(c u o).1) r y;omega);exact⟨n,by simp,N,fun r y=>⟨(c r y).1,I r y,(c r y).2⟩,m,g⟩}
local instance:ae R5:=
 jW (U×U×U×U×U)
  {
   toFun:=fun(a,b,c,d,e)=>⟨a,b,c,d,e⟩
   invFun:=fun r=>(r.f,r.d,r.e,r.g,r.h)
   left_inv:=fun⟨_,_,_,_,_⟩=>rfl
   right_inv:=fun⟨_,_,_,_,_⟩=>rfl }
local instance instFintypeListLen {a:Type} [ae a] (n:Z):ae {l:J a // l.length=n}:=
 jW (K n->a)
  {
   toFun:=fun f=>⟨cl f,ds⟩
   invFun:=fun⟨l,b⟩ i=>l[i.1]'(by omega)
   left_inv:=fun f=>funext fun i=>by simp
   right_inv:=fun⟨l,b⟩=>b9 (ej (by simp[b]) fun i d c=>by simp) }
local instance instFintypeIcc15:ae {a:Z // 1<=a/\a<=5}:=
 jW (K 5)
  {
   toFun:=fun i=>⟨i.1+1,by omega⟩
   invFun:=fun⟨a,b⟩=>⟨a-1,by omega⟩
   left_inv:=fun i=>M (dL i.1 1)
   right_inv:=fun⟨a,b⟩=>b9 (by dsimp;omega) }
open Classical in
noncomputable local instance instFintypeValidActMat (a b:Z):ae {c:J R5 // g9 a b c}:=
 jW {l:{l:J R5 // l.length=a} // g9 a b l.1}
  {
   toFun:=fun⟨⟨l,_⟩,h⟩=>⟨l,h⟩
   invFun:=fun⟨l,h⟩=>⟨⟨l,h.1⟩,h⟩
   left_inv:=fun⟨⟨_,_⟩,_⟩=>rfl
   right_inv:=fun⟨_,_⟩=>rfl }
open Classical in
noncomputable local instance instFintypeIncSeq (a:Z) (b:J U) (m:Z):ae (cn a b m):=by unfold cn;infer_instance
abbrev jr (m:Z):=
 Σ ar:{a:Z // 1<=a/\a<=5},Σ ac:{c:Z // 1<=c/\c<=5},Σ rows:{rs:J R5 // g9 ar.1 ac.1 rs},Σ rg:{g:J U // g.length=ar.1-1},Σ cg:{g:J U // g.length=ac.1-1},{_u:cn ar.1 rg.1 m×cn ac.1 cg.1 m //
  fK rows.1 (rg.1.getD 0 W) (rg.1.getD 1 W) (rg.1.getD 2 W) (rg.1.getD 3 W)
   (cg.1.getD 0 W) (cg.1.getD 1 W) (cg.1.getD 2 W) (cg.1.getD 3 W)=V}
open Classical in
noncomputable def cV {m:Z}(C:aM m):ad (K m):=aW.filter (fun i:K m=>∃j:K m,C i j=V)
open Classical in
noncomputable def cU {m:Z}(C:aM m):ad (K m):=aW.filter (fun j:K m=>∃i:K m,C i j=V)
def fc {m e d:Z}(C:aM m)(c:K e->K m)(b:K d->K m)(a:K e):R5:=⟨if h0:0 < d then C (c a) (b ⟨0,h0⟩)else W,if h1:1 < d then C (c a) (b ⟨1,h1⟩)else W,if h2:2 < d then C (c a) (b ⟨2,h2⟩)else W,if h3:3 < d then C (c a) (b ⟨3,h3⟩)else W,if h4:4 < d then C (c a) (b ⟨4,h4⟩)else W⟩
lemma lc {m f d:Z}(e:d<=5)(C:aM m)(c:K f->K m)(b:K d->K m)(a:K f)(j:Z):(fc C c b a).b j=if hj:j < d then C (c a) (b ⟨j,hj⟩)else W:=by match j with | 0 | 1 | 2 | 3 | 4=>rfl | j+5=>simp only[R5.b,show ¬(j+5 < d)by omega,↓aE]
open Classical in
noncomputable def dI {m g f:Z}(d:J R5)(e:K g->K m)(c:K f->K m):aM m:=fun i j=>decide (∃(a:K g)(b:K f),e a=i/\c b=j/\(d.getD a.1 aO).b b.1=V)
lemma mo {m k i:Z}(d:J R5)(e:K k->K m)(c:K i->K m)(n:kx e)(o:kx c)(a:K k)(b:K i):dI d e c (e a) (c b)=(d.getD a.1 aO).b b.1:=by
 classical
 unfold dI;cases h:(d.getD a.1 aO).b b.1;{rw[d9];rintro⟨a',b',ha',hb',j⟩;have g:=n ha';have f:=o hb';subst g;subst f;rw[h]at j;exact bC j};{rw[dj];exact⟨a,b,rfl,rfl,h⟩}
open Classical in
lemma qA (m:Z)(S:2<=m)(A:m<=10):bV (jr m)=kd.b m:=by
 have d2:∀(n:Z)(hn:n<=4)(F:U->U->U->U->Z->Z),(∑g:{g:J U // g.length=n},F (g.1.getD 0 W) (g.1.getD 1 W) (g.1.getD 2 W) (g.1.getD 3 W) (g.1.count V))=Q (gF n) (fun(g0,g1,g2,g3,z)=>F g0 g1 g2 g3 z):=by
  intro n hn F;have e2:∀g:{g:J U // g.length=n},F (g.1.getD 0 W) (g.1.getD 1 W) (g.1.getD 2 W) (g.1.getD 3 W) (g.1.count V)=F (g.1.getD 0 W) (g.1.getD 1 W) (g.1.getD 2 W) (g.1.getD 3 W) (Y (g.1.getD 0 W)+Y (g.1.getD 1 W)+Y (g.1.getD 2 W)+Y (g.1.getD 3 W)):=(by rintro⟨l,P⟩;have e4:l.count V=Y (l.getD 0 W)+Y (l.getD 1 W)+Y (l.getD 2 W)+Y (l.getD 3 W):=(by interval_cases n;{cases l with | nil=>rfl | cons _ _=>simp at P};{rcases l with _|⟨a,_|_⟩<;>simp at P ⊢;cases a<;>rfl};{rcases l with _|⟨a,_|⟨b,_|_⟩⟩<;>simp at P ⊢;cases a<;>cases b<;>rfl};{rcases l with _|⟨a,_|⟨b,_|⟨c,_|_⟩⟩⟩<;>simp at P ⊢;cases a<;>cases b<;>cases c<;>rfl};{rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|_⟩⟩⟩⟩<;>simp at P ⊢;cases a<;>cases b<;>cases c<;>cases d<;>rfl});rw[e4]);rw[ao rfl (fun g _=>e2 g)];interval_cases n;{have L:∀g:{g:J U // g.length=0},g=⟨[],rfl⟩:=(by rintro⟨l,P⟩;apply b9;exact fU P);rw[kz ⟨[],rfl⟩];{simp[gF,Q,Y]};{intro g _ h2;exact absurd (L g) h2};{intro f1;exact absurd (aU _) f1}}
  . let e:{g:J U // g.length=1} ≃ U:=
     {
      toFun:=fun⟨l,_⟩=>l.getD 0 W
      invFun:=fun a=>⟨[a],rfl⟩
      left_inv:=fun⟨l,P⟩=>by apply b9;rcases l with _|⟨a,_|_⟩<;>simp at P ⊢
      right_inv:=fun _=>rfl }
    rw[gr e _ (fun a=>F a W W W (Y a)) (fun⟨l,P⟩=>by
     rcases l with _|⟨a,_|_⟩<;>simp at P ⊢;simp[e,Y])]
    simp[gF,Q,Y];omega
  . let e:{g:J U // g.length=2} ≃ U×U:=
     {
      toFun:=fun⟨l,_⟩=>(l.getD 0 W,l.getD 1 W)
      invFun:=fun(a,b)=>⟨[a,b],rfl⟩
      left_inv:=fun⟨l,P⟩=>by apply b9;rcases l with _|⟨a,_|⟨b,_|_⟩⟩<;>simp at P ⊢
      right_inv:=fun⟨_,_⟩=>rfl }
    rw[gr e _ (fun p=>F p.1 p.2 W W (Y p.1+Y p.2)) (fun⟨l,P⟩=>by
     rcases l with _|⟨a,_|⟨b,_|_⟩⟩<;>simp at P ⊢;simp[e,Y])]
    simp[ew,gF,Q,Y];omega
  . let e:{g:J U // g.length=3} ≃ U×U×U:=
     {
      toFun:=fun⟨l,_⟩=>(l.getD 0 W,l.getD 1 W,l.getD 2 W)
      invFun:=fun(a,b,c)=>⟨[a,b,c],rfl⟩
      left_inv:=fun⟨l,P⟩=>by apply b9;rcases l with _|⟨a,_|⟨b,_|⟨c,_|_⟩⟩⟩<;>simp at P ⊢
      right_inv:=fun⟨_,_,_⟩=>rfl }
    rw[gr e _ (fun p=>F p.1 p.2.1 p.2.2 W (Y p.1+Y p.2.1+Y p.2.2)) (fun⟨l,P⟩=>by
     rcases l with _|⟨a,_|⟨b,_|⟨c,_|_⟩⟩⟩<;>simp at P ⊢;simp[e,Y])]
    simp[ew,gF,Q,Y];omega
  . let e:{g:J U // g.length=4} ≃ U×U×U×U:=
     {
      toFun:=fun⟨l,_⟩=>(l.getD 0 W,l.getD 1 W,l.getD 2 W,l.getD 3 W)
      invFun:=fun(a,b,c,d)=>⟨[a,b,c,d],rfl⟩
      left_inv:=fun⟨l,P⟩=>by apply b9;rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|_⟩⟩⟩⟩<;>simp at P ⊢
      right_inv:=fun⟨_,_,_,_⟩=>rfl }
    rw[gr e _ (fun p=>F p.1 p.2.1 p.2.2.1 p.2.2.2 (Y p.1+Y p.2.1+Y p.2.2.1+Y p.2.2.2)) (fun⟨l,P⟩=>by
     rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|_⟩⟩⟩⟩<;>simp at P ⊢;simp[e,Y])]
    simp[ew,gF,Q,Y];omega
 have a1:∀(i:J R5)(a5 a8 b0 a7 b4 c4 d1 b3:U),fK i a5 a8 b0 a7 b4 c4 d1 b3=V->fK i W W W W W W W W=V:=by
  have R:∀(g g' v:U),(g'=V->g=V)->(!g&&v)=V->(!g'&&v)=V:=fun g g' v h=>by cases g<;>cases g'<;>cases v<;>simp_all
  have e3:∀(x a b c ga gb gc h9 j2 h8:U),(h9=V->ga=V)->(j2=V->gb=V)->(h8=V->gc=V)->(!x||(!ga&&a)||(!gb&&b)||(!gc&&c))=V->(!x||(!h9&&a)||(!j2&&b)||(!h8&&c))=V:=fun x a b c ga gb gc h9 j2 h8 ha hb hc L=>(by simp only[d7]at L ⊢;rcases L with ((L|L)|L)|L;{exact ai (ai (ai L))};{exact ai (ai (ak (R _ _ _ ha L)))};{exact ai (ak (R _ _ _ hb L))};{exact ak (R _ _ _ hc L)});have e1:∀(x a b c d ga gb gc gd h9 j2 h8 k1:U),(h9=V->ga=V)->(j2=V->gb=V)->(h8=V->gc=V)->(k1=V->gd=V)->(!x||(!ga&&a)||(!gb&&b)||(!gc&&c)||(!gd&&d))=V->(!x||(!h9&&a)||(!j2&&b)||(!h8&&c)||(!k1&&d))=V:=fun x a b c d ga gb gc gd h9 j2 h8 k1 ha hb hc hd L=>(by simp only[d7]at L ⊢;rcases L with (((L|L)|L)|L)|L;{exact ai (ai (ai (ai L)))};{exact ai (ai (ai (ak (R _ _ _ ha L))))};{exact ai (ai (ak (R _ _ _ hb L)))};{exact ai (ak (R _ _ _ hc L))};{exact ak (R _ _ _ hd L)});have hf:∀g:U,(W=V->g=V):=fun _ h=>bC h;have a0:∀(B o k:R5)(r q j1 k0 c0 c1 c2 c3:U),(j1=V->r=V)->(k0=V->q=V)->((!B.f||(!c0&&B.d)||(!r&&o.f)||(!q&&k.f))&&(!B.d||(!c0&&B.f)||(!c1&&B.e)||(!r&&o.d)||(!q&&k.d))&&(!B.e||(!c1&&B.d)||(!c2&&B.g)||(!r&&o.e)||(!q&&k.e))&&(!B.g||(!c2&&B.e)||(!c3&&B.h)||(!r&&o.g)||(!q&&k.g))&&(!B.h||(!c3&&B.g)||(!r&&o.h)||(!q&&k.h)))=V->((!B.f||(!W&&B.d)||(!j1&&o.f)||(!k0&&k.f))&&(!B.d||(!W&&B.f)||(!W&&B.e)||(!j1&&o.d)||(!k0&&k.d))&&(!B.e||(!W&&B.d)||(!W&&B.g)||(!j1&&o.e)||(!k0&&k.e))&&(!B.g||(!W&&B.e)||(!W&&B.h)||(!j1&&o.g)||(!k0&&k.g))&&(!B.h||(!W&&B.g)||(!j1&&o.h)||(!k0&&k.h)))=V:=fun B o k r q j1 k0 c0 c1 c2 c3 hU hD h=>(by simp only[cq]at h ⊢;exact⟨⟨⟨⟨e3 _ _ _ _ _ _ _ _ _ _ (hf _) hU hD h.1.1.1.1,e1 _ _ _ _ _ _ _ _ _ _ _ _ _ (hf _) (hf _) hU hD h.1.1.1.2⟩,e1 _ _ _ _ _ _ _ _ _ _ _ _ _ (hf _) (hf _) hU hD h.1.1.2⟩,e1 _ _ _ _ _ _ _ _ _ _ _ _ _ (hf _) (hf _) hU hD h.1.2⟩,e3 _ _ _ _ _ _ _ _ _ _ (hf _) hU hD h.2⟩);intro i a5 a8 b0 a7 b4 c4 d1 b3 h;have h5:∀a b c d e:U,(a&&b&&c&&d&&e)=V<->a=V/\b=V/\c=V/\d=V/\e=V:=(by decide);unfold fK at h ⊢;rw[h5]at h ⊢;exact⟨a0 _ _ _ _ _ _ _ _ _ _ _ id (hf _) h.1,a0 _ _ _ _ _ _ _ _ _ _ _ (hf _) (hf _) h.2.1,a0 _ _ _ _ _ _ _ _ _ _ _ (hf _) (hf _) h.2.2.1,a0 _ _ _ _ _ _ _ _ _ _ _ (hf _) (hf _) h.2.2.2.1,a0 _ _ _ _ _ _ _ _ _ _ _ (hf _) id h.2.2.2.2⟩
 let a4 (i:J R5) (N s:J U):U:=
  fK i (N.getD 0 W) (N.getD 1 W) (N.getD 2 W) (N.getD 3 W) (s.getD 0 W) (s.getD 1 W) (s.getD 2 W) (s.getD 3 W)
 unfold kd df;rw[kp _ _ m S A];have f0:∀F:Z->Z,(∑a:{a:Z // 1<=a/\a<=5},F a.1)=Q [1,2,3,4,5] F:=fun F=>(by rw[ie,<-lP _ (by decide:([1,2,3,4,5]:J Z).Nodup)];refine fC (fun a _=>a.1) (fun a _=>by simp;have:=a.2;omega) (fun _ _ _ _ h=>b9 h) (fun a ha=>⟨⟨a,by simp at ha;omega⟩,aU _,rfl⟩) (fun _ _=>rfl));simp only[jr,gv];rw[f0 (fun I=>∑E:{c:Z // 1<=c/\c<=5},∑i:{rs:J R5 // g9 I E.1 rs},∑N:{g:J U // g.length=I-1},∑s:{g:J U // g.length=E.1-1},bV {u:cn I N.1 m×cn E.1 s.1 m // a4 i.1 N.1 s.1=V})];have j:∀{α:Type}(l:J α)(f g:α->Z),(∀x∈l,f x=g x)->Q l f=Q l g:=fun l f g h=>(by induction l with | nil=>rfl | cons x xs ih=>simp[Q,h x cy,ih (fun y hy=>h y (cx x hy))]);apply j;intro I f2;have w:1<=I/\I<=5:=(by simp at f2;omega);rw[kp _ _ m S A,f0 (fun E=>∑i:{rs:J R5 // g9 I E rs},∑N:{g:J U // g.length=I-1},∑s:{g:J U // g.length=E-1},bV {u:cn I N.1 m×cn E s.1 m // a4 i.1 N.1 s.1=V})];apply j;intro E h7;have t:1<=E/\E<=5:=(by simp at h7;omega);rw[kp _ _ m S A];have b2:∀F:J R5->Z,(∑rs:{rs:J R5 // g9 I E rs},F rs.1)=Q (f9 I E) F:=fun F=>(by rw[ie,<-lP _ (sJ I E w.1 w.2 t.1 t.2)];refine fC (fun rs _=>rs.1) (fun rs _=>by rw[jj,oV I E w.1 w.2 t.1 t.2];exact rs.2) (fun _ _ _ _ h=>b9 h) (fun rs h1=>⟨⟨rs,(oV I E w.1 w.2 t.1 t.2 rs).mp (jj.mp h1)⟩,aU _,rfl⟩) (fun _ _=>rfl));rw[b2 (fun i=>∑N:{g:J U // g.length=I-1},∑s:{g:J U // g.length=E-1},bV {u:cn I N.1 m×cn E s.1 m // a4 i N.1 s.1=V})];apply j;intro i h4;have T:∀(N:{g:J U // g.length=I-1})(s:{g:J U // g.length=E-1}),bV {u:cn I N.1 m×cn E s.1 m // a4 i N.1 s.1=V}=if a4 i N.1 s.1=V then jh I (N.1.count V) m*jh E (s.1.count V) m else 0:=fun N s=>(by by_cases d0:a4 i N.1 s.1=V;{rw[aN d0,ey ⟨fun u=>u.1,fun u=>⟨u,d0⟩,fun _=>rfl,fun _=>rfl⟩,q5,ox I w.1 N.1 N.2 m,ox E t.1 s.1 s.2 m];rfl};{rw[aJ d0,jT];exact⟨fun u=>d0 u.2⟩});simp only[T];have b1:∀x y:bS,(x.mul y).b m=x.b m*y.b m:=(by clear*- S A;intro x y;interval_cases m<;>rfl);have a3:g4.b m=0:=(by clear*- S A;interval_cases m<;>rfl);unfold oB;by_cases a2:fK i W W W W W W W W=V;{simp only[a2,d8,aI,↓ag];rw[kp _ _ m S A,d2 (I-1) (by omega) (fun a5 a8 b0 a7 zr=>∑s:{g:J U // g.length=E-1},if fK i a5 a8 b0 a7 (s.1.getD 0 W) (s.1.getD 1 W) (s.1.getD 2 W) (s.1.getD 3 W)=V then jh I zr m*jh E (s.1.count V) m else 0)];apply j;rintro⟨a5,a8,b0,a7,zr⟩ h6;dsimp only;have d3:zr < I:=(by have:=oS h6;omega);rw[b1,kp _ _ m S A,pK I zr m w.1 w.2 d3 S A,d2 (E-1) (by omega) (fun b4 c4 d1 b3 zc=>if fK i a5 a8 b0 a7 b4 c4 d1 b3=V then jh I zr m*jh E zc m else 0)];have a6:∀{α:Type}(l:J α)(c:Z)(f:α->Z),Q l (fun x=>c*f x)=c*Q l f:=fun l c f=>(by induction l with | nil=>simp[Q] | cons x xs ih=>simp[Q,ih,Nat.mul_add]);rw[<-a6];apply j;rintro⟨b4,c4,d1,b3,zc⟩ h3;dsimp only;have d4:zc < E:=(by have:=oS h3;omega);split_ifs with d0;{rw[pK E zc m t.1 t.2 d4 S A]};{rw[a3,e6]}};{simp only[dh.mpr a2,di,↓ag,a3];apply aX;intro N _;apply aX;intro s _;rw[aJ (fun h=>a2 (a1 i _ _ _ _ _ _ _ _ h))]}
lemma m0 {m:Z}(C:aM m)(g:aS C=5):(1<=(cV C).card/\(cV C).card<=5)/\(1<=(cU C).card/\(cU C).card<=5):=by
 classical
 have b:∀(f:K m->K m->U),(∑i:K m,∑j:K m,Y (f i j))=5->let S:=aW.filter (fun i:K m=>∃j:K m,f i j=V)
   1<=S.card/\S.card<=5:=by
  intro f p S
  have d:S.card<=5:=by
   have n:S.card<=∑i∈S,∑j:K m,Y (f i j):=by
    calc S.card=∑_∈S,1:=by simp
      _ <= ∑i∈S,∑j:K m,Y (f i j):=jU fun i h=>(by simp only[S,cD,aU,bZ]at h;rcases h with⟨j,l⟩;exact(show 1=Y (f i j)by rw[l];rfl).le.trans (gu (f:=fun j':K m=>Y (f i j')) (fun _ _=>cw _) (aU j)))
   have q:=q9 (s:=S) (f:=fun i:K m=>∑j:K m,Y (f i j)) (fun _=>cw _);omega
  have a:1<=S.card:=(by by_contra o;have c:S=∅:=wF.mp (by omega);have e:(∑i:K m,∑j:K m,Y (f i j))=0:=aX fun i _=>aX fun j _=>(by cases k:f i j;{rfl};{have:i∈S:=(by simp[S];exact⟨j,k⟩);rw[c]at this;exact absurd this (wG _)});omega);exact⟨a,d⟩
 exact⟨b C g,b (fun j i=>C i j) (by rw[dY];exact g)⟩
lemma nN {m ar ac:Z}(e4:1<=ar)(f0:ar<=5)(e3:1<=ac)(f1:ac<=5)(f:J R5)(b0:g9 ar ac f)(A:J U)(_hrg:A.length=ar-1)(y:J U)(_hcg:y.length=ac-1)(p:cn ar A m)(n:cn ac y m):(∀i j:K m,dI f p.1 n.1 i j=V->aV (dI f p.1 n.1) i j=V)<->fK f (A.getD 0 W) (A.getD 1 W) (A.getD 2 W) (A.getD 3 W) (y.getD 0 W) (y.getD 1 W) (y.getD 2 W) (y.getD 3 W)=V:=by
 classical
 let C:=dI f p.1 n.1;have L:kx p.1:=p.injective;have F:kx n.1:=n.injective
 have l:∀(a:K ar)(b:K ac),C (p.1 a) (n.1 b)=(f.getD a.1 aO).b b.1:=
  mo f p.1 n.1 L F
 have u:=p.c;have t:=n.c;have a2:(∀i j:K m,C i j=V->aV C i j=V)<->∀(a:K ar)(b:K ac),(f.getD a.1 aO).b b.1=V->(∃_:b.1+1 < ac,y.getD b.1 W=W/\(f.getD a.1 aO).b (b.1+1)=V)\/(∃_:0 < b.1,y.getD (b.1-1) W=W/\(f.getD a.1 aO).b (b.1-1)=V)\/(∃_:a.1+1 < ar,A.getD a.1 W=W/\(f.getD (a.1+1) aO).b b.1=V)\/(∃_:0 < a.1,A.getD (a.1-1) W=W/\(f.getD (a.1-1) aO).b b.1=V):=(by constructor;{intro a5 a b q;have z:=a5 (p.1 a) (n.1 b) (by rw[l a b];exact q);unfold aV at z;rw[dj]at z;rcases z with⟨i',j',b4,a1⟩;rw[l a b,q]at a1;have heq':=a1;dsimp only[C,dI]at heq';rw[dj]at heq';rcases heq' with⟨a',b',ha',hb',ht'⟩;subst ha';subst hb';rcases b4 with⟨hr,hc|hc⟩|⟨hc,hr|hr⟩;{have T:=L hr.symm;subst T;obtain⟨b2,a7⟩:=(t b b').mp hc;left;exact⟨by omega,a7,by rw[b2];exact ht'⟩};{have T:=L hr.symm;subst T;obtain⟨b2,a7⟩:=(t b' b).mp hc;right;left;exact⟨by omega,by rw[show b.1-1=b'.1 by omega];exact a7,by rw[show b.1-1=b'.1 by omega];exact ht'⟩};{have P:=F hc.symm;subst P;obtain⟨b1,a6⟩:=(u a a').mp hr;right;right;left;exact⟨by omega,a6,by rw[b1];exact ht'⟩};{have P:=F hc.symm;subst P;obtain⟨b1,a6⟩:=(u a' a).mp hr;right;right;right;exact⟨by omega,by rw[show a.1-1=a'.1 by omega];exact a6,by rw[show a.1-1=a'.1 by omega];exact ht'⟩}};{intro a5 i j a4;have hij':=a4;dsimp only[C,dI]at hij';rw[dj]at hij';rcases hij' with⟨a,b,rfl,rfl,q⟩;unfold aV;rw[dj];rcases a5 a b q with⟨h,hg,ht⟩|⟨h,hg,ht⟩|⟨h,hg,ht⟩|⟨h,hg,ht⟩;{refine⟨p.1 a,n.1 ⟨b.1+1,h⟩,ai ⟨rfl,ai ((t b ⟨b.1+1,h⟩).mpr ⟨rfl,hg⟩)⟩,?_⟩;rw[l,l,q,ht]};{refine⟨p.1 a,n.1 ⟨b.1-1,by omega⟩,ai ⟨rfl,ak ((t ⟨b.1-1,by omega⟩ b).mpr ⟨by dsimp;omega,hg⟩)⟩,?_⟩;rw[l,l,q,ht]};{refine⟨p.1 ⟨a.1+1,h⟩,n.1 b,ak ⟨rfl,ai ((u a ⟨a.1+1,h⟩).mpr ⟨rfl,hg⟩)⟩,?_⟩;rw[l,l,q,ht]};{refine⟨p.1 ⟨a.1-1,by omega⟩,n.1 b,ak ⟨rfl,ak ((u ⟨a.1-1,by omega⟩ a).mpr ⟨by dsimp;omega,hg⟩)⟩,?_⟩;rw[l,l,q,ht]}});change(∀i j:K m,C i j=V->aV C i j=V)<->_;rw[a2];have x:∀k:Z,ar<=k->f.getD k aO=aO:=by intro k hk;rw[aD,jl (by rw[b0.1];exact hk)];rfl
 have w:∀(k j:Z),ac<=j->(f.getD k aO).b j=W:=by
  intro k j hj;by_cases hk:k < f.length;{have c0:f.getD k aO∈f:=(by simp only[aD,bb hk,bg];exact bK hk);exact(b0.2.1 _ c0).2 j hj}
  . rw[aD,jl (by omega),jY]
    match j with | 0 | 1 | 2 | 3 | 4 | _+5=>rfl
 have a0:(∀(a:K ar)(b:K ac),(f.getD a.1 aO).b b.1=V->(∃_:b.1+1 < ac,y.getD b.1 W=W/\(f.getD a.1 aO).b (b.1+1)=V)\/(∃_:0 < b.1,y.getD (b.1-1) W=W/\(f.getD a.1 aO).b (b.1-1)=V)\/(∃_:a.1+1 < ar,A.getD a.1 W=W/\(f.getD (a.1+1) aO).b b.1=V)\/(∃_:0 < a.1,A.getD (a.1-1) W=W/\(f.getD (a.1-1) aO).b b.1=V))<->(∀a:K 5,∀b:K 5,(f.getD a.1 aO).b b.1=V->(b.1<4/\y.getD b.1 W=W/\(f.getD a.1 aO).b (b.1+1)=V)\/(0 < b.1/\y.getD (b.1-1) W=W/\(f.getD a.1 aO).b (b.1-1)=V)\/(a.1<4/\A.getD a.1 W=W/\(f.getD (a.1+1) aO).b b.1=V)\/(0 < a.1/\A.getD (a.1-1) W=W/\(f.getD (a.1-1) aO).b b.1=V)):=(by constructor;{intro h a b q;have ha:a.1 < ar:=(by by_contra b3;rw[x a.1 (by omega)]at q;have:aO.b b.1=W:=(by match b.1 with | 0 | 1 | 2 | 3 | 4 | _+5=>rfl);rw[this]at q;exact bC q);have hb:b.1 < ac:=(by by_contra b3;rw[w a.1 b.1 (by omega)]at q;exact bC q);rcases h ⟨a.1,ha⟩ ⟨b.1,hb⟩ q with⟨z,I,s⟩|⟨z,I,s⟩|⟨z,I,s⟩|⟨z,I,s⟩;{exact ai ⟨by dsimp only at z;omega,I,s⟩};{exact ak (ai ⟨z,I,s⟩)};{exact ak (ak (ai ⟨by dsimp only at z;omega,I,s⟩))};{exact ak (ak (ak ⟨z,I,s⟩))}};{intro h a b q;rcases h ⟨a.1,by omega⟩ ⟨b.1,by omega⟩ q with⟨z,I,s⟩|⟨z,I,s⟩|⟨z,I,s⟩|⟨z,I,s⟩;{left;refine⟨?_,I,s⟩;by_contra b3;rw[w a.1 (b.1+1) (by omega)]at s;exact bC s};{right;left;exact⟨z,I,s⟩};{right;right;left;refine⟨?_,I,s⟩;by_contra b3;rw[x (a.1+1) (by omega)]at s;have:aO.b b.1=W:=(by match b.1 with | 0 | 1 | 2 | 3 | 4 | _+5=>rfl);rw[this]at s;exact bC s};{right;right;right;exact⟨z,I,s⟩}});rw[a0];have o:∀(N E B:R5)(S R:U),(∀b:K 5,N.b b.1=V->(b.1<4/\y.getD b.1 W=W/\N.b (b.1+1)=V)\/(0 < b.1/\y.getD (b.1-1) W=W/\N.b (b.1-1)=V)\/(R=W/\B.b b.1=V)\/(S=W/\E.b b.1=V))<->((!N.f||(!(y.getD 0 W)&&N.d)||(!S&&E.f)||(!R&&B.f))&&(!N.d||(!(y.getD 0 W)&&N.f)||(!(y.getD 1 W)&&N.e)||(!S&&E.d)||(!R&&B.d))&&(!N.e||(!(y.getD 1 W)&&N.d)||(!(y.getD 2 W)&&N.g)||(!S&&E.e)||(!R&&B.e))&&(!N.g||(!(y.getD 2 W)&&N.e)||(!(y.getD 3 W)&&N.h)||(!S&&E.g)||(!R&&B.g))&&(!N.h||(!(y.getD 3 W)&&N.g)||(!S&&E.h)||(!R&&B.h)))=V:=(by intro⟨r0,r1,r2,r3,r4⟩ ⟨p0,p1,p2,p3,p4⟩ ⟨n0,n1,n2,n3,n4⟩ S R;have d1:∀g v:U,(g=W/\v=V)<->(!g&&v)=V:=(by decide);have a8:∀(r c1 c2 c3:U),(r=V->c1=V\/c3=V\/c2=V)<->(!r||c1||c2||c3)=V:=(by decide);have a3:∀(r c1 c2 c3 c4:U),(r=V->c2=V\/c1=V\/c4=V\/c3=V)<->(!r||c1||c2||c3||c4)=V:=(by decide);have d4:∀a b c d e:U,(a&&b&&c&&d&&e)=V<->a=V/\b=V/\c=V/\d=V/\e=V:=(by decide);rw[l3,d4];simp only[iQ,il,nh,show(3:K 5).1=3 from rfl,show(4:K 5).1=4 from rfl,R5.b,qd,lQ,qe,lU,j0,bZ,nD,d1];exact⟨fun⟨h0,z,I,s,h4⟩=>⟨(a8 _ _ _ _).mp h0,(a3 _ _ _ _ _).mp z,(a3 _ _ _ _ _).mp I,(a3 _ _ _ _ _).mp s,(a8 _ _ _ _).mp h4⟩,fun⟨h0,z,I,s,h4⟩=>⟨(a8 _ _ _ _).mpr h0,(a3 _ _ _ _ _).mpr z,(a3 _ _ _ _ _).mpr I,(a3 _ _ _ _ _).mpr s,(a8 _ _ _ _).mpr h4⟩⟩);have h5:∀a b c d e:U,(a&&b&&c&&d&&e)=V<->a=V/\b=V/\c=V/\d=V/\e=V:=(by decide);rw[l3];unfold fK;rw[h5];simp only[iQ,il,nh,show(3:K 5).1=3 from rfl,show(4:K 5).1=4 from rfl,qd,lQ,qe,lU,j0,bZ,or_false,nD];have d0:=o (f.getD 0 aO) aO (f.getD 1 aO) V (A.getD 0 W);have d3:=o (f.getD 1 aO) (f.getD 0 aO) (f.getD 2 aO) (A.getD 0 W) (A.getD 1 W);have e1:=o (f.getD 2 aO) (f.getD 1 aO) (f.getD 3 aO) (A.getD 1 W) (A.getD 2 W);have e2:=o (f.getD 3 aO) (f.getD 2 aO) (f.getD 4 aO) (A.getD 2 W) (A.getD 3 W);have d2:=o (f.getD 4 aO) (f.getD 3 aO) aO (A.getD 3 W) V;simp only[lN,j0,or_false,nD]at d0 d2;rw[<-d0,<-d3,<-e1,<-e2,<-d2]
open Classical in
lemma nP {m:Z}(C:aM m)(S:aS C=5):let e:=cV C;let g:=cU C;let c:K e.card ↪o K m:=e.orderEmbOfFin rfl;let d:K g.card ↪o K m:=g.orderEmbOfFin rfl;g9 e.card g.card (cl (fc C c d)):=by
 intro e g c d;let A:=e.card;let u:=g.card;have N:(1<=A/\A<=5)/\(1<=u/\u<=5):=m0 C S
 have l:∀(a:K A)(j:Z),(fc C c d a).b j=if p:j < u then C (c a) (d ⟨j,p⟩)else W:=
   lc N.2.2 C c d
 have q:∀a:K A,(fc C c d a).c=∑b:K u,Y (C (c a) (d b)):=by
   intro a;have E:(fc C c d a).c=∑j:K 5,Y ((fc C c d a).b j.1):=by simp[R5.c,qf,R5.b]
   have P:(∑b:K u,Y (C (c a) (d b)))=∑b:K u,(if p:b.1 < u then Y (C (c a) (d ⟨b.1,p⟩))else 0):=
     ao rfl fun b _=>by rw[dO b.2]
   rw[E,P,gw (fun j=>Y ((fc C c d a).b j)),gw (fun j=>if p:j < u then Y (C (c a) (d ⟨j,p⟩))else 0)];have z:5=u+(5-u):=(by omega);rw[z,im];have B:∑k∈be (5-u),Y ((fc C c d a).b (u+k))=0:=(by apply aX;intro k _;rw[l,fY (by omega)];rfl);rw[B,aY];apply ao rfl;intro j p;simp only[d6]at p;rw[l,dO p,dO p]
 have n:∀a:K A,∑b:K u,Y (C (c a) (d b))=∑j:K m,Y (C (c a) j):=by
   intro a
   have x:(∑b:K u,Y (C (c a) (d b)))=∑j∈g,Y (C (c a) j):=by
     refine fC (fun b _=>d b) (fun b _=>jm g rfl b) (fun _ _ _ _ h=>d.injective h)
      (fun j p=>by
       have v:j∈e0 d:=(by rw[gA];exact p);rcases v with⟨b,F⟩;exact⟨b,aU _,F⟩)
      (fun _ _=>rfl)
   rw[x];apply gT (ex g);intro j _ w;cases F:C (c a) j;{rfl};{exfalso;apply w;simp[g,cU];exact⟨c a,F⟩}
 refine⟨ds,?_,?_,?_⟩
 . intro r R;rw[lK]at R;rcases R with⟨a,rfl⟩;refine⟨?_,fun j p=>by rw[l,fY (by omega)]⟩;rw[q,n];have t:c a∈cV C:=jm e rfl a;simp only[cV,cD,aU,bZ]at t;rcases t with⟨j,p⟩
   calc 0 < Y (C (c a) j):=by rw[p];simp[Y]
     _ <= ∑T:K m,Y (C (c a) T):=
      gu (f:=fun T:K m=>Y (C (c a) T)) (fun _ _=>cw _) (aU j)
 . intro j p;have s:d ⟨j,p⟩∈cU C:=jm g rfl ⟨j,p⟩;simp only[cU,cD,aU,bZ]at s;rcases s with⟨i,I⟩;have y:i∈e0 c:=(by rw[gA];simp[e,cV];exact⟨d ⟨j,p⟩,I⟩);rcases y with⟨a,L⟩;exact⟨fc C c d a,lK.mpr ⟨a,rfl⟩,by rw[l,dO p,L];exact I⟩
 . rw[wH,kv];simp only[iX]
   have:(∑a:K A,(fc C c d a).c)=∑a:K A,∑j:K m,Y (C (c a) j):=
     ao rfl (fun a _=>(q a).trans (n a))
   rw[this]
   have x:(∑a:K A,∑j:K m,Y (C (c a) j))=∑i∈e,∑j:K m,Y (C i j):=by
     refine fC (fun a _=>c a) (fun a _=>jm e rfl a) (fun _ _ _ _ h=>c.injective h)
      (fun i I=>by
       have v:i∈e0 c:=(by rw[gA];exact I);rcases v with⟨a,L⟩;exact⟨a,aU _,L⟩)
      (fun _ _=>rfl)
   rw[x,<-S];unfold aS;apply gT (ex e);intro i _ w;apply aX;intro j _;cases F:C i j;{rfl};{exfalso;apply w;simp[e,cV];exact⟨j,F⟩}
open Classical in
lemma nO {m:Z}(C:aM m)(n:aS C=5):let d:K (cV C).card ↪o K m:=(cV C).orderEmbOfFin rfl;let e:K (cU C).card ↪o K m:=(cU C).orderEmbOfFin rfl;C=dI (cl (fc C d e)) d e:=by intro d e;have f:=m0 C n;funext i j;unfold dI;cases c:C i j;{symm;rw[d9];rintro⟨a,b,g,h,k⟩;simp only[aD,qg,a.2,↓aE,bg,lc f.2.2,b.2]at k;rw[g,h,c]at k;exact bC k};{symm;rw[dj];have p:i∈e0 d:=(by rw[gA];simp[cV];exact⟨j,c⟩);have l:j∈e0 e:=(by rw[gA];simp[cU];exact⟨i,c⟩);rcases p with⟨a,g⟩;rcases l with⟨b,h⟩;refine⟨a,b,g,h,?_⟩;simp only[aD,qg,a.2,↓aE,bg,lc f.2.2,b.2,g,h,c]}
open Classical in
noncomputable def ru (m:Z)(x:{C:aM m // aS C=5/\∀i j:K m,C i j=V->aV C i j=V}):jr m:=
 let C:=x.1;let h:=x.2.1;let b:K (cV C).card ↪o K m:=(cV C).orderEmbOfFin rfl;let a:K (cU C).card ↪o K m:=(cU C).orderEmbOfFin rfl;let l:J U:=cl (fun k:K ((cV C).card-1)=>decide ((b ⟨k.1,by omega⟩).1+1<(b ⟨k.1+1,by omega⟩).1));let g:J U:=cl (fun k:K ((cU C).card-1)=>decide ((a ⟨k.1,by omega⟩).1+1<(a ⟨k.1+1,by omega⟩).1));let e:J R5:=cl (fc C b a)
 let f:cn (cV C).card l m:=
  ⟨b,fun k=>b.strictMono (show(⟨k.1,by omega⟩:K _)<⟨k.1+1,by omega⟩from q7 _),fun k=>by simp[l,aD,k.2]⟩
 let d:cn (cU C).card g m:=
  ⟨a,fun k=>a.strictMono (show(⟨k.1,by omega⟩:K _)<⟨k.1+1,by omega⟩from q7 _),fun k=>by simp[g,aD,k.2]⟩
 have c:=m0 C h
 ⟨⟨(cV C).card,c.1⟩,⟨(cU C).card,c.2⟩,⟨e,nP C h⟩,⟨l,ds⟩,⟨g,ds⟩,⟨(f,d),(nN c.1.1 c.1.2 c.2.1 c.2.2 e (nP C h) l ds g ds f d).mp (by rw[<-nO C h];exact x.2.2)⟩⟩
open Classical in
lemma qD {m u p:Z}(E:p<=5)(c:J R5)(l:g9 u p c)(L I:J U)(d:cn u L m)(e:cn p I m):aS (dI c d.1 e.1)=5:=by let C:=dI c d.1 e.1;have n:=d.injective;have g:=e.injective;unfold aS;change ∑i:K m,∑j:K m,Y (C i j)=5;have N:∀a:K u,∑j:K m,Y (C (d.1 a) j)=(c.getD a.1 aO).c:=(by intro a;have q:∑j:K m,Y (C (d.1 a) j)=∑b:K p,Y ((c.getD a.1 aO).b b.1):=(by rw[<-gT (ex (jZ e.1 aW))];{rw[nj (fun x _ y _ h=>g h)];apply ao rfl;intro b _;dsimp only[C];rw[mo c d.1 e.1 n g a b]};{intro j _ o;cases s:C (d.1 a) j;{rfl};{exfalso;dsimp only[C,dI]at s;rw[dj]at s;rcases s with⟨_,b,_,R,_⟩;exact o (kB.mpr ⟨b,aU _,R⟩)}});rw[q];have B:(c.getD a.1 aO).c=∑j:K 5,Y ((c.getD a.1 aO).b j.1):=(by simp[R5.c,qf,R5.b]);rw[B,gw (fun j=>Y ((c.getD a.1 aO).b j)),gw (fun j=>Y ((c.getD a.1 aO).b j))];have z:5=p+(5-p):=(by omega);rw[z,im];have w:c.getD a.1 aO∈c:=(by have v:a.1 < c.length:=(by rw[l.1];exact a.2);simp only[aD,bb v,bg];exact bK v);have r:∑k∈be (5-p),Y ((c.getD a.1 aO).b (p+k))=0:=(by apply aX;intro k _;rw[(l.2.1 _ w).2 (p+k) (Nat.le_add_right p k)];rfl);rw[r,aY]);rw[<-gT (ex (jZ d.1 aW))];{rw[nj (fun x _ y _ h=>n h)];simp only[N];have f:(∑a:K u,(c.getD a.1 aO).c)=(c.map R5.c).sum:=(by have t:(cl fun a:K u=>(c.getD a.1 aO).c)=c.map R5.c:=(by apply ej (by simp[l.1]);intro i P A;simp only[eM,du,aD,bb (by simpa using A),bg]);rw[<-t,kv]);rw[f,l.2.2.2]};{intro i _ o;apply aX;intro j _;cases s:C i j;{rfl};{exfalso;dsimp only[C,dI]at s;rw[dj]at s;rcases s with⟨a,_,F,_,_⟩;exact o (kB.mpr ⟨a,aU _,F⟩)}}
open Classical in
noncomputable def w8 (m:Z)(u:jr m):{C:aM m // aS C=5/\∀i j:K m,C i j=V->aV C i j=V}:=⟨dI u.2.2.1.1 u.2.2.2.2.2.1.1.1 u.2.2.2.2.2.1.2.1,qD u.2.1.2.2 u.2.2.1.1 u.2.2.1.2 u.2.2.2.1.1 u.2.2.2.2.1.1 u.2.2.2.2.2.1.1 u.2.2.2.2.2.1.2,(nN u.1.2.1 u.1.2.2 u.2.1.2.1 u.2.1.2.2 u.2.2.1.1 u.2.2.1.2 u.2.2.2.1.1 u.2.2.2.1.2 u.2.2.2.2.1.1 u.2.2.2.2.1.2 u.2.2.2.2.2.1.1 u.2.2.2.2.2.1.2).mpr u.2.2.2.2.2.2⟩
lemma w7 {m:Z}(x y:jr m)(e:x.1.1=y.1.1)(i:x.2.1.1=y.2.1.1)(j:x.2.2.1.1=y.2.2.1.1)(l:x.2.2.2.1.1=y.2.2.2.1.1)(g:x.2.2.2.2.1.1=y.2.2.2.2.1.1)(f:∀k:Z,(c:k < x.1.1)->(d:k < y.1.1)->x.2.2.2.2.2.1.1.1 ⟨k,c⟩=y.2.2.2.2.2.1.1.1 ⟨k,d⟩)(h:∀k:Z,(c:k < x.2.1.1)->(d:k < y.2.1.1)->x.2.2.2.2.2.1.2.1 ⟨k,c⟩=y.2.2.2.2.2.1.2.1 ⟨k,d⟩):x=y:=by rcases x with⟨⟨a1,t⟩,⟨S,z⟩,⟨r1,q⟩,⟨g1,u⟩,⟨h1,s⟩,⟨⟨⟨E,N⟩,⟨F,R⟩⟩,n⟩⟩;rcases y with⟨⟨T,I⟩,⟨c2,o⟩,⟨r2,P⟩,⟨g2,r⟩,⟨h2,B⟩,⟨⟨⟨A,L⟩,⟨v,p⟩⟩,w⟩⟩;dsimp only at e i j l g f h;subst e;subst i;subst j;subst l;subst g;have a:E=A:=funext fun k=>f k.1 k.2 k.2;have b:F=v:=funext fun k=>h k.1 k.2 k.2;subst a;subst b;rfl
open Classical in
noncomputable def qB (m:Z):{C:aM m // aS C=5/\∀i j:K m,C i j=V->aV C i j=V} ≃ jr m:=by
 refine⟨ru m,w8 m,?_,?_⟩;{rintro⟨C,h5,a8⟩;apply b9;exact(nO C h5).symm}
 . rintro⟨⟨ar,c3⟩,⟨ac,d0⟩,⟨d,e⟩,⟨rg,a6⟩,⟨cg,a5⟩,⟨⟨l,h⟩,a4⟩⟩;dsimp only at e a6 a5 a4;let C:=dI d l.1 h.1;have y:=l.strictMono;have w:=h.strictMono
   have o:cV C=jZ l.1 aW:=by
    ext i;simp only[cV,cD,aU,bZ,kB]
    constructor;{rintro⟨j,L⟩;dsimp only[C,dI]at L;rw[dj]at L;rcases L with⟨a,_,ha,_,_⟩;exact⟨a,ha⟩};{rintro⟨a,rfl⟩;have I:d.getD a.1 aO∈d:=(by have a3:a.1 < d.length:=(by rw[e.1];exact a.2);simp only[aD,bb a3,bg];exact bK a3);have c2:=(e.2.1 _ I).1;have c0:∃b:K ac,(d.getD a.1 aO).b b.1=V:=(by by_contra a2;push Not at a2;have hz:(d.getD a.1 aO).c=0:=(by have c1:(d.getD a.1 aO).c=∑j:K 5,Y ((d.getD a.1 aO).b j.1):=(by simp[R5.c,qf,R5.b]);rw[c1];apply aX;intro j _;by_cases L:j.1 < ac;{have b2:=a2 ⟨j.1,L⟩;cases hb:(d.getD a.1 aO).b j.1;{rfl};{exact absurd hb b2}};{rw[(e.2.1 _ I).2 j.1 (by omega)];rfl});omega);rcases c0 with⟨b,hb⟩;exact⟨h.1 b,by dsimp only[C,dI];rw[dj];exact⟨a,b,rfl,rfl,hb⟩⟩}
   have n:cU C=jZ h.1 aW:=by
    ext j;simp only[cU,cD,aU,bZ,kB]
    constructor;{rintro⟨i,hi⟩;dsimp only[C,dI]at hi;rw[dj]at hi;rcases hi with⟨_,b,_,hb,_⟩;exact⟨b,hb⟩};{rintro⟨b,rfl⟩;obtain⟨r,hr,b3⟩:=e.2.2.1 b.1 b.2;rcases n9.mp hr with⟨a,T,R⟩;have B:a < ar:=(by have:=e.1;omega);refine⟨l.1 ⟨a,B⟩,?_⟩;dsimp only[C,dI];rw[dj];refine⟨⟨a,B⟩,b,rfl,rfl,?_⟩;simp[aD,T,R,b3]}
   have g:(cV C).card=ar:=(by rw[o,wI _ y.injective];simp);have s:(cU C).card=ac:=(by rw[n,wI _ w.injective];simp);have t:∀(S:ad (K m))(a:Z)(f:K a->K m)(hf:StrictMono f),S=jZ f aW->S.card=a->∀k (E:k < S.card)(z:k < a),S.orderEmbOfFin rfl ⟨k,E⟩=f ⟨k,z⟩:=(by intro S a f hf hS b1;let f1:K a->K m:=fun i=>S.orderEmbOfFin rfl ⟨i.1,by omega⟩;have F:StrictMono f1:=fun u v b4=>(S.orderEmbOfFin rfl).strictMono (qc.mpr b4);have a7:e0 f1=e0 f:=(by have h1:e0 f1=e0 (S.orderEmbOfFin rfl):=(by ext x;constructor<;>rintro⟨i,rfl⟩<;>exact⟨⟨i.1,by omega⟩,rfl⟩);rw[h1,gA,hS];ext x;simp);have b0:=vM F hf a7;intro k E z;exact k4 b0 ⟨k,z⟩);have p:=t (cV C) ar l.1 y o g;have q:=t (cU C) ac h.1 w n s;apply w7;{exact g};{exact s};{change cl (fc C ((cV C).orderEmbOfFin rfl) ((cU C).orderEmbOfFin rfl))=d;apply ej (by simp only[ds,e.1];exact g);intro i c4 A;simp only[eM];have P:i < ar:=(by rw[<-e.1];exact A);have c:∀j:Z,(fc C ((cV C).orderEmbOfFin rfl) ((cU C).orderEmbOfFin rfl) ⟨i,by omega⟩).b j=(d[i]'A).b j:=(by intro j;rw[lc (by omega:(cU C).card<=5)];split_ifs with L;{rw[p i _ P,q j L (by omega)];dsimp only[C];rw[mo d l.1 h.1 y.injective w.injective];simp[aD,A]};{exact((e.2.1 _ (bK A)).2 j (by omega)).symm});have h0:=c 0;have h1:=c 1;have h2:=c 2;have h3:=c 3;have h4:=c 4;cases a1:d[i]'A;simp only[a1,R5.b]at h0 h1 h2 h3 h4;rw[R5.mk.injEq];exact⟨h0,h1,h2,h3,h4⟩};{change cl (fun k:K ((cV C).card-1)=>decide ((((cV C).orderEmbOfFin rfl) ⟨k.1,by omega⟩).1+1<(((cV C).orderEmbOfFin rfl) ⟨k.1+1,by omega⟩).1))=rg;apply ej (by simp only[ds,a6];exact al (· - 1) g);intro k E z;simp only[eM];rw[p k _ (by omega),p (k+1) _ (by omega)];have N:k < ar-1:=(by omega);exact(l.2.2 ⟨k,N⟩).trans (by simp[aD,z])};{change cl (fun k:K ((cU C).card-1)=>decide ((((cU C).orderEmbOfFin rfl) ⟨k.1,by omega⟩).1+1<(((cU C).orderEmbOfFin rfl) ⟨k.1+1,by omega⟩).1))=cg;apply ej (by simp only[ds,a5];exact al (· - 1) s);intro k E z;simp only[eM];rw[q k _ (by omega),q (k+1) _ (by omega)];have a0:k < ac-1:=(by omega);exact(h.2.2 ⟨k,a0⟩).trans (by simp[aD,z])};{exact p};{exact q}
open Classical in
lemma hF (m:Z)(a:2<=m)(b:m<=10):PM 5 m=kd.b m:=by rw[qC a,ey (qB m)];exact qA m a b
lemma lB {b:Type}(a c:J b)(f:b->bS):ee (a++c) f=(ee a f).add (ee c f):=by
 have e:∀x:bS,g4.add x=x:=fun⟨_,_,_,_,_,_,_,_,_⟩=>by simp[bS.add,g4]
 have d:∀x y z:bS,(x.add y).add z=x.add (y.add z):=
  fun⟨_,_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_,_⟩=>by simp only[bS.add];congr 1<;>omega
 induction a with | nil=>exact(e _).symm | cons x h g=>simp only[ei,ee,g,d]
lemma i0:kd=⟨0,65,628,2495,6752,14767,28196,48983,79360⟩:=by
 have c:∀a,df a [1,2,3,4,5]=(df a [1,2,3]).add ((df a [4]).add (df a [5])):=fun a=>
  (al (df a) (rfl:([1,2,3,4,5]:J Z)=[1,2,3]++([4]++[5]))).trans ((lB [1,2,3] ([4]++[5]) _).trans (al _ (lB [4] [5] _)))
 have e:df 5 [1,2,3,4,5]=(df 5 [1,2,3]).add (df 5 [4,5]):=
  (al (df 5) (rfl:([1,2,3,4,5]:J Z)=[1,2,3]++[4,5])).trans (lB [1,2,3] [4,5] _)
 have d:kd=(ee [1,2] (fun b=>df b [1,2,3,4,5])).add (ee [3,4,5] (fun b=>df b [1,2,3,4,5])):=
  (al (fun l=>ee l (fun b=>df b [1,2,3,4,5])) (rfl:([1,2,3,4,5]:J Z)=[1,2]++[3,4,5])).trans (lB [1,2] [3,4,5] _)
 rw[d,uR];simp only[ee,c 3,c 4,e,uS,uT,uU,uV,uW,uX,uY,uZ];rfl
lemma qH:PM 5 2=0:=(hF 2 (by omega) (by omega)).trans (al (fun v=>v.b 2) i0)
lemma qI:PM 5 3=65:=(hF 3 (by omega) (by omega)).trans (al (fun v=>v.b 3) i0)
lemma qJ:PM 5 4=628:=(hF 4 (by omega) (by omega)).trans (al (fun v=>v.b 4) i0)
lemma qK:PM 5 5=2495:=(hF 5 (by omega) (by omega)).trans (al (fun v=>v.b 5) i0)
lemma nR:PM 5 6=6752:=(hF 6 (by omega) (by omega)).trans (al (fun v=>v.b 6) i0)
lemma nS:PM 5 7=14767:=(hF 7 (by omega) (by omega)).trans (al (fun v=>v.b 7) i0)
lemma nT:PM 5 8=28196:=(hF 8 (by omega) (by omega)).trans (al (fun v=>v.b 8) i0)
lemma nU:PM 5 9=48983:=(hF 9 (by omega) (by omega)).trans (al (fun v=>v.b 9) i0)
lemma nQ:PM 5 10=79360:=(hF 10 (by omega) (by omega)).trans (al (fun v=>v.b 10) i0)
lemma l9 (n:Z)(f:Z->Z):((bu n).map f).sum=∑i∈be n,f i:=by induction n with | zero=>rfl | succ n a=>rw[nk,jX,ir,List.map_singleton,lV,a,fS]
lemma dw {a b:Type}(l:J a)(h:a->b)(f:b->Z):Q (l.map h) f=Q l (fun x=>f (h x)):=by induction l with | nil=>rfl | cons x xs ih=>simp[Q,ih]
lemma bA {a:Type}(l:J a)(f g:a->Z)(h:∀x∈l,f x=g x):Q l f=Q l g:=by induction l with | nil=>rfl | cons x xs ih=>simp[Q,h x cy,ih (fun y b=>h y (cx x b))]
lemma fg {a:Type}(l:J a)(c:Z)(f:a->Z):Q l (fun x=>c*f x)=c*Q l f:=by induction l with | nil=>simp[Q] | cons x xs ih=>simp[Q,ih];ring
lemma lz {a:Type}(l:J a)(c:Z)(f:a->Z):Q l (fun x=>f x*c)=Q l f*c:=by induction l with | nil=>simp[Q] | cons x xs ih=>simp[Q,ih];ring
lemma lx {a:Type}(l:J a)(f g:a->Z):Q l (fun x=>f x+g x)=Q l f+Q l g:=by induction l with | nil=>simp[Q] | cons x xs ih=>simp[Q,ih];omega
lemma gp {a:Type}(l:J a):Q l (fun _=>0)=0:=by induction l with | nil=>rfl | cons _ xs ih=>simp[Q,ih]
lemma vS {a:Type}(l:J a)(c:Z):Q l (fun _=>c)=l.length*c:=by induction l with | nil=>simp[Q] | cons _ xs ih=>simp[Q,ih,qh];omega
lemma ko {c:Type}(a b:J c)(f:c->Z):Q (a++b) f=Q a f+Q b f:=by induction a with | nil=>simp[Q] | cons x xs ih=>simp[Q,ih];omega
lemma ly {a b:Type}(l:J a)(g:a->J b)(f:b->Z):Q (l.flatMap g) f=Q l (fun x=>Q (g x) f):=by induction l with | nil=>rfl | cons x xs ih=>simp[dM,ko,Q,ih]
lemma jR {h i:Type}(e:J h)(g:J i)(f:h->i->Z):Q e (fun a=>Q g (fun b=>f a b))=Q g (fun b=>Q e (fun a=>f a b)):=by induction e with | nil=>{induction g with | nil=>rfl | cons _ j c=>simp only[Q,eN]at c ⊢;exact c} | cons a as d=>simp only[Q,d,<-lx]
def dv (f:bm->Z):ce->Z
 | ce.leaf=>0 | ce.node s _ w l r=>dv f l+w*f s+dv f r
lemma vQ (t:ce)(a:J (bm×Z))(f:bm->Z):Q (ju t a) (fun p=>p.2*f p.1)=dv f t+Q a (fun p=>p.2*f p.1):=by induction t generalizing a with | leaf=>simp[ju,dv] | node s _ w l r c b=>simp only[ju,dv];rw[c,Q,b];ring
lemma pz (t:ce)(f:bm->Z):Q (md t) (fun p=>p.2*f p.1)=dv f t:=by unfold md;rw[vQ];simp[Q]
lemma mc (s:bm)(k w:Z)(t:ce)(f:bm->Z):dv f (fH s k w t)=w*f s+dv f t:=by induction t with | leaf=>simp[fH,dv] | node s' k' w' l r b a=>{unfold fH;split_ifs with d e c;{simp only[dv,b];ring};{simp only[dv,a];ring};{rw[bW]at c;subst c;simp only[dv];ring};{simp only[dv,a];ring}}
lemma vW (b:bm->bm×Z)(l:J bm)(f:bm->Z)(g:∀x∈l,f (b x).1=f x):Q (gI (l.map b)) (fun p=>p.2*f p.1)=Q l f:=by unfold gI;rw[pz];have c:∀(d:J bm)(t:ce),(∀x∈d,f (b x).1=f x)->dv f ((d.map b).foldl (fun a p=>fH p.1 p.2 1 a) t)=Q d f+dv f t:=(by intro d;induction d with | nil=>intro t _;simp[Q] | cons x d h=>intro t e;simp only[cb,it];rw[h (fH (b x).1 (b x).2 1 t) (fun y i=>e y (cx x i)),mc,e x cy];simp only[Q];ring);rw[c l ce.leaf g];simp[dv]
lemma jd (a b:bm×Z):gM a b=a\/gM a b=b:=by unfold gM;split_ifs<;>simp
lemma ro (s:bm):(dQ s).1=s\/(dQ s).1=cG s\/(dQ s).1=fe s\/(dQ s).1=cG (fe s)\/(dQ s).1=d5 s\/(dQ s).1=cG (d5 s)\/(dQ s).1=fe (d5 s)\/(dQ s).1=cG (fe (d5 s)):=by unfold dQ;dsimp only;rcases jd _ _ with h|h<;>rw[h];{rcases jd _ _ with b|b<;>rw[b];{rcases jd _ _ with a|a<;>rw[a]<;>simp};{rcases jd _ _ with a|a<;>rw[a]<;>simp}};{rcases jd _ _ with b|b<;>rw[b];{rcases jd _ _ with a|a<;>rw[a]<;>simp};{rcases jd _ _ with a|a<;>rw[a]<;>simp}}
lemma rp (P:bm->Prop)(s:bm)(e:P s)(d:P (cG s))(i:P (fe s))(f:P (cG (fe s)))(b:P (d5 s))(c:P (cG (d5 s)))(g:P (fe (d5 s)))(a:P (cG (fe (d5 s)))):P (dQ s).1:=by rcases ro s with h|h|h|h|h|h|h|h;{exact h.symm ▸ e};{exact h.symm ▸ d};{exact h.symm ▸ i};{exact h.symm ▸ f};{exact h.symm ▸ b};{exact h.symm ▸ c};{exact h.symm ▸ g};{exact h.symm ▸ a}
open Classical in
noncomputable def dq (m:Z)(C:aM m):Z:=bV {x:dd (m+4) // (aT (m:=m) x.1).2.2=C}
def j8 {m:Z}(C:aM m):aM m:=fun i j=>C i j.rev
def kO {m:Z}(C:aM m):aM m:=fun i j=>C j i
open Classical in
lemma nW (k m:Z)(g:2<=m):PM k m=∑C:{C:aM m // aS C=k/\fk C},dq m C.1:=by
 unfold PM dq
 let e:{x:dd (m+4) // aS (aT x.1).2.2=k} ≃
   Σ C:{C:aM m // aS C=k/\fk C},{x:dd (m+4) // (aT x.1).2.2=C.1}:=
  {
   toFun:=fun⟨x,c⟩=>
    have a:fk (aT x.1).2.2:=by have f:=fN (m:=m) x.1;have d:=(kj g _ _ _ _ _ _ _ _ _).mp (by rw[f];exact x.2.2);exact d.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨⟨(aT x.1).2.2,c,a⟩,⟨x,rfl⟩⟩
   invFun:=fun⟨⟨C,b,_⟩,⟨x,c⟩⟩=>⟨x,by rw[c];exact b⟩
   left_inv:=fun⟨_,_⟩=>rfl
   right_inv:=fun⟨⟨C,b,a⟩,⟨x,c⟩⟩=>by
    dsimp only at c;subst C;rfl }
 rw[ey e,gv]
open Classical in
lemma rJ (m:Z)(C:aM m):dq m (j8 C)=dq m C:=by
 unfold dq
 have f:∀x:K (m+4)->K (m+4)->U,(aT (m:=m) (fun i j=>x i j.rev)).2.2=j8 (aT (m:=m) x).2.2:=by
  intro x;let b:=aT (m:=m) x;have g:=fN (m:=m) x
  have h:(fun i j:K (m+4)=>x i j.rev)=fun(i j:K (m+4))=>
    ax b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2
     b.2.1.1 b.2.1.2.1 b.2.1.2.2.1 b.2.1.2.2.2
     b.2.2 i j.rev:=by conv_lhs=>rw[<-g]
  rw[h,fv,ig];rfl
 have e:∀k:aM m,j8 (j8 k)=k:=(by intro k;funext i j;simp[j8]);apply ey
 exact
  {
   toFun:=fun⟨⟨x,d,a⟩,c⟩=>
    ⟨⟨fun i j=>x i j.rev,om d,gK a⟩,by
     rw[f,c,e]⟩
   invFun:=fun⟨⟨x,d,a⟩,c⟩=>
    ⟨⟨fun i j=>x i j.rev,om d,gK a⟩,by
     rw[f,c]⟩
   left_inv:=fun⟨⟨x,_,_⟩,_⟩=>by apply b9;apply b9;funext i j;simp
   right_inv:=fun⟨⟨x,_,_⟩,_⟩=>by apply b9;apply b9;funext i j;simp }
open Classical in
lemma rK (m:Z)(C:aM m):dq m (kO C)=dq m C:=by
 unfold dq
 have d:∀x:K (m+4)->K (m+4)->U,(aT (m:=m) (fun i j=>x j i)).2.2=kO (aT (m:=m) x).2.2:=by
  intro x;have e:=fN (m:=m) x
  have f:(fun i j=>x j i)=fun i j=>
    ax (aT x).1.1 (aT x).1.2.1 (aT x).1.2.2.1 (aT x).1.2.2.2 (aT x).2.1.1 (aT x).2.1.2.1 (aT x).2.1.2.2.1 (aT x).2.1.2.2.2 (aT x).2.2 j i:=by conv_lhs=>rw[<-e]
  rw[f,kl,ig];rfl
 apply ey
 exact
  {
   toFun:=fun⟨⟨x,c,a⟩,b⟩=>
    ⟨⟨fun i j=>x j i,oo c,l4 a⟩,by
     rw[d,b];rfl⟩
   invFun:=fun⟨⟨x,c,a⟩,b⟩=>
    ⟨⟨fun i j=>x j i,oo c,l4 a⟩,by
     rw[d,b]⟩
   left_inv:=fun⟨⟨x,_,_⟩,_⟩=>by apply b9;apply b9;funext i j;rfl
   right_inv:=fun⟨⟨x,_,_⟩,_⟩=>by apply b9;apply b9;funext i j;rfl }
def b5 (b:Z)(e d:J (b7×b7×Z))(y l t h k i j v:U)(q:b6):Z:=
 let(tl,tr,bl,br):=q
 if tl.sum>b||tr.sum>b||bl.sum>b||br.sum>b then 0 else
 let f:=b-tl.sum
 let r:=e.map fun(g,B,w)=>
  (g.c tl.e tl.b tl.k bl.e bl.b bl.k,B.c tr.e tr.b tr.k br.e br.b br.k,w)
 let p:=d.map fun(P,N,w)=>
  (P.c tl.d tl.b tl.j tr.d tr.b tr.j,N.c bl.d bl.b bl.j br.d br.b br.j,w)
 az tl.l tl.b l y fun z o=>
  az tr.l tr.b h t fun m x=>
   az bl.l bl.b i k fun n u=>
    az br.l br.b v j fun s A=>
     let a (g:Z):Z:=
      let c:=Q r fun(I,F,w)=>
       w*bd (I.b z n) (F.b m s) tl.f tl.g tr.f tr.g g
      if c==0 then 0 else
       c*Q p fun(E,L,w)=>
        w*bd (E.b o x) (L.b u A) tl.h tl.i bl.h bl.i (f-g)
     match f with
     | 0=>a 0 | 1=>a 0+a 1 | 2=>a 0+a 1+a 2 | 3=>a 0+a 1+a 2+a 3 | 4=>a 0+a 1+a 2+a 3+a 4 | 5=>a 0+a 1+a 2+a 3+a 4+a 5 | _=>0
lemma oE (b:Z)(y x A z:b7)(m j k f i g h l:U)(q:b6):b5 b [(y,x,1)] [(A,z,1)] m j k f i g h l q=let(a,d,c,e):=q
  if a.sum>b||d.sum>b||c.sum>b||e.sum>b then 0 else
  let r:=b-a.sum
  let F:=y.c a.e a.b a.k c.e c.b c.k
  let E:=x.c d.e d.b d.k e.e e.b e.k
  let B:=A.c a.d a.b a.j d.d d.b d.j
  let I:=z.c c.d c.b c.j e.d e.b e.j
  az a.l a.b j m fun v p=>
   az d.l d.b f k fun n t=>
    az c.l c.b g i fun o u=>
     az e.l e.b l h fun s w=>
      ja (F.b v o) (E.b n s) (B.b p t) (I.b u w)
       a.f a.g d.f d.g a.h a.i c.h c.i r:=by
 rcases q with⟨a,d,c,e⟩;unfold b5 ja;dsimp only;split_ifs with L;{rfl};{simp only[cb,dN,Q,e7,aY]}
lemma fr (b:Z)(r s:J (b7×b7×Z))(a5 a2 a4 a6 a8 a7 a1 b0:U)(q:b6):b5 b r s a5 a2 a4 a6 a8 a7 a1 b0 q=Q r fun e=>Q s fun d=>e.2.2*d.2.2*b5 b [(e.1,e.2.1,1)] [(d.1,d.2.1,1)] a5 a2 a4 a6 a8 a7 a1 b0 q:=by
 rcases q with⟨w,L,I,T⟩;have p:∀o n m k,az o n m k (fun _ _=>0)=0:=fun o n m k=>(by cases o<;>cases n<;>cases m<;>cases k<;>simp[az])
 have f:∀{α:Type}(l:J α)(o n m k:U)(g:α->a9 U->a9 U->Z),az o n m k (fun S o2=>Q l fun a=>g a S o2)=Q l fun a=>az o n m k (g a):=by
   intro α l o n m k g;have a3:∀f1 f2:a9 U->a9 U->Z,az o n m k (fun S o2=>f1 S o2+f2 S o2)=az o n m k f1+az o n m k f2:=fun f1 f2=>(by cases o<;>cases n<;>cases m<;>cases k<;>(simp[az];try omega))
   induction l with | nil=>simp[Q,p] | cons x xs ih=>simp only[Q];rw[a3,ih]
 have i:∀(c:Z)(o n m k:U)(g:a9 U->a9 U->Z),az o n m k (fun S o2=>c*g S o2)=c*az o n m k g:=fun c o n m k g=>(by cases o<;>cases n<;>cases m<;>cases k<;>(simp[az];try ring))
 unfold b5;dsimp only;split_ifs with b1;{simp only[e6,gp]}
 . simp only[cb,dN,Q,e7,aY,dw]
   let P (E u t z:a9 U) (sL:Z) (e:b7×b7×Z):Z:=
    bd ((e.1.c w.e w.b w.k I.e I.b I.k).b E u) ((e.2.1.c L.e L.b L.k T.e T.b T.k).b t z) w.f w.g L.f L.g sL
   let R (v B A F:a9 U) (sT:Z) (d:b7×b7×Z):Z:=
    bd ((d.1.c w.d w.b w.j L.d L.b L.j).b v B) ((d.2.1.c I.d I.b I.j T.d T.b T.j).b A F) w.h w.i I.h I.i sT
   have j:∀E v t B u A z F sL sT,(let a0:=Q r fun e=>e.2.2*P E u t z sL e;if a0==0 then 0 else a0*Q s fun d=>d.2.2*R v B A F sT d) =
     Q r fun e=>Q s fun d=>
      e.2.2*d.2.2*(let w1:=P E u t z sL e;if w1==0 then 0 else w1*R v B A F sT d):=by
    intro E v t B u A z F sL sT;have N:∀x y:Z,(if(x==0)=V then 0 else x*y)=x*y:=(by intro x y;split_ifs with h;{simp only[bW]at h;rw[h,eB]};{rfl});dsimp only;rw[N,<-lz];apply bA;intro e _;rw[<-fg];apply bA;intro d _;rw[N];ring
   dsimp only[P,R]at j
   match b-w.sum with | 0=>simp only[j,f,i] | 1 | 2 | 3 | 4 | 5=>simp only[j,<-lx,<-kI,f,i] | _+6=>simp only[e6,p,gp]
lemma O.k {a b:O}(h:∀i e,i+e<=5->a.b i e=b.b i e):a=b:=by
 rcases a with⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩;rcases b with⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩;have z:=h 0 0 (by omega);have m:=h 0 1 (by omega);have f:=h 0 2 (by omega);have t:=h 0 3 (by omega);have u:=h 0 4 (by omega);have p:=h 0 5 (by omega);have g:=h 1 0 (by omega);have r:=h 1 1 (by omega);have c:=h 1 2 (by omega);have w:=h 1 3 (by omega);have j:=h 1 4 (by omega);have y:=h 2 0 (by omega);have q:=h 2 1 (by omega);have v:=h 2 2 (by omega);have o:=h 2 3 (by omega);have d:=h 3 0 (by omega);have n:=h 3 1 (by omega);have k:=h 3 2 (by omega);have s:=h 4 0 (by omega);have x:=h 4 1 (by omega);have l:=h 5 0 (by omega);simp only[O.b]at z m f t u p g r c w j y q v o d n k s x l
 subst_vars;rfl
lemma aq.p {a b:aq}(h:∀j f i g d c,d+c<=5->(a.g j f i g).b d c=(b.g j f i g).b d c):a=b:=by rcases a with⟨_,_,_,_,_,_,_,_,_,_⟩;rcases b with⟨_,_,_,_,_,_,_,_,_,_⟩;congr 1;{exact O.k (fun d c e=>h W W W W d c e)};{exact O.k (fun d c e=>h V V W W d c e)};{exact O.k (fun d c e=>h W V W W d c e)};{exact O.k (fun d c e=>h W V W V d c e)};{exact O.k (fun d c e=>h W V V W d c e)};{exact O.k (fun d c e=>h W V V V d c e)};{exact O.k (fun d c e=>h V W W W d c e)};{exact O.k (fun d c e=>h V W W V d c e)};{exact O.k (fun d c e=>h V W V W d c e)};{exact O.k (fun d c e=>h V W V V d c e)}
lemma sE (b a d c:U):c5 b a d c eD=dk:=by apply O.k;intro i h _;rw[iG,O.i];apply aX;intro g _;apply aX;intro e _;apply aX;intro f _;split_ifs<;>simp[aq.o,O.i]
lemma sz (d c f e:U)(a b:aq):c5 d c f e (a.add b)=(c5 d c f e a).add (c5 d c f e b):=by apply O.k;intro k j _;rw[O.l,iG,iG,iG];simp only[<-iP];apply ao rfl;intro i _;apply ao rfl;intro g _;apply ao rfl;intro h _;split_ifs<;>simp[aq.n]
lemma mx (i h k:O)(d f c e j:Z):bd (i.add h) k d f c e j=bd i k d f c e j+bd h k d f c e j:=by by_cases g:j<=5;{rw[eG _ _ _ _ _ _ _ g,eG _ _ _ _ _ _ _ g,eG _ _ _ _ _ _ _ g];simp only[<-iP];apply ao rfl;intro a _;apply ao rfl;intro b _;split_ifs<;>simp[O.l,add_mul]};{match j with | 0 | 1 | 2 | 3 | 4 | 5=>omega | _+6=>rfl}
lemma my (k j i:O)(d f c e h:Z):bd k (j.add i) d f c e h=bd k j d f c e h+bd k i d f c e h:=by by_cases g:h<=5;{rw[eG _ _ _ _ _ _ _ g,eG _ _ _ _ _ _ _ g,eG _ _ _ _ _ _ _ g];simp only[<-iP];apply ao rfl;intro a _;apply ao rfl;intro b _;split_ifs<;>simp[O.l,kI]};{match h with | 0 | 1 | 2 | 3 | 4 | 5=>omega | _+6=>rfl}
lemma mz (i:O)(d f c e h:Z):bd dk i d f c e h=0:=by by_cases g:h<=5;{rw[eG _ _ _ _ _ _ _ g];apply aX;intro a _;apply aX;intro b _;split_ifs<;>simp[O.i]};{match h with | 0 | 1 | 2 | 3 | 4 | 5=>omega | _+6=>rfl}
lemma mA (i:O)(e f c d h:Z):bd i dk e f c d h=0:=by by_cases g:h<=5;{rw[eG _ _ _ _ _ _ _ g];apply aX;intro a _;apply aX;intro b _;split_ifs<;>simp[O.i]};{match h with | 0 | 1 | 2 | 3 | 4 | 5=>omega | _+6=>rfl}
lemma ck (e d f c:U)(i g:a9 U->a9 U->Z)(h:∀a b,i a b=g a b):az e d f c i=az e d f c g:=by cases e<;>cases d<;>cases f<;>cases c<;>simp[az,h]
lemma eJ (d c b a:U):az d c b a (fun _ _=>0)=0:=by cases d<;>cases c<;>cases b<;>cases a<;>simp[az]
lemma pt (c b d a:U)(h f:a9 U->a9 U->Z):az c b d a (fun g e=>h g e+f g e)=az c b d a h+az c b d a f:=by cases c<;>cases b<;>cases d<;>cases a<;>(simp[az];try omega)
lemma pw (d c e b:U)(g:U->a9 U->a9 U->Z):az d c e b (fun h f=>∑a:U,g a h f)=∑a:U,az d c e b (g a):=by cases d<;>cases c<;>cases e<;>cases b<;>simp[az,iP]
lemma vF (c b d a:U)(P:Prop)[Decidable P](g:a9 U->a9 U->Z):az c b d a (fun f e=>if P then g f e else 0)=if P then az c b d a g else 0:=by by_cases h:P;{simp[h]};{simp[h,eJ]}
lemma vG (n1 L m1 u n2 w T N n3 I m3 E n4 z m4 R:U)(g:U->U->U->U->U->U->U->U->Z):(az n1 L m1 u fun x v=>az n2 w T N fun F B=>az n3 I m3 E fun y S=>az n4 z m4 R fun t A=>∑l:U,∑h:U,if au x l/\au v h then ∑k:U,∑o:U,if au F k/\au B o then ∑n:U,∑m:U,if au y n/\au S m then ∑j:U,∑i:U,if au t j/\au A i then g l h k o n m j i else 0 else 0 else 0 else 0)=∑l:U,∑h:U,∑k:U,∑o:U,∑n:U,∑m:U,∑j:U,∑i:U,if(n1=V->l=L\/h=L)/\(m1=V->l=u\/h=u)/\(n2=V->k=w\/o=w)/\(T=V->k=N\/o=N)/\(n3=V->n=I\/m=I)/\(m3=V->n=E\/m=E)/\(n4=V->j=z\/i=z)/\(m4=V->j=R\/i=R)then g l h k o n m j i else 0:=by have e:∀(r q s p:U)(P:U->U->Prop)[∀a b,Decidable (P a b)](f:U->U->a9 U->a9 U->Z),(az r q s p fun oa ob=>∑a:U,∑b:U,if P a b then f a b oa ob else 0)=∑a:U,∑b:U,if P a b then az r q s p (f a b)else 0:=(by intro r q s p P _ f;rw[pw];apply ao rfl;intro a _;rw[pw];apply ao rfl;intro b _;exact vF r q s p (P a b) (f a b));simp only[e,vE];have d:∀(P:Prop)[Decidable P](c:U->U->Prop)[∀a b,Decidable (c a b)](f:U->U->Z),(if P then ∑a:U,∑b:U,if c a b then f a b else 0 else 0)=∑a:U,∑b:U,if P/\c a b then f a b else 0:=(by intro P _ c _ f;rw[mv];apply ao rfl;intro a _;rw[mv];apply ao rfl;intro b _;exact oN P (c a b) (f a b));apply ao rfl;intro l _;apply ao rfl;intro h _;rw[d];apply ao rfl;intro k _;apply ao rfl;intro o _;rw[d];apply ao rfl;intro n _;apply ao rfl;intro m _;rw[d];apply ao rfl;intro j _;apply ao rfl;intro i _;exact ite_congr (propext (by tauto)) (fun _=>rfl) (fun _=>rfl)
set_option maxHeartbeats 800000 in
lemma oA (k m:Z)(hm:2<=m)(hk:k<=5)(C:aM m)(v6:aS C=k)(y5:fk C):let F:1<=m:=by omega
   let sL:=aB (fun t0 t1 tn A=>cZ (fun c=>if c=0 then t0 else t1) tn A F (fun i=>C i ⟨0,by omega⟩) (dU hm C))
   let sR:=aB (fun t0 t1 tn A=>cZ (fun c=>if c=0 then t0 else t1) tn A F (fun i=>C i ⟨m-1,by omega⟩) (dV hm C))
   let sT:=aB (fun t0 t1 tn A=>cZ (fun c=>if c=0 then t0 else t1) tn A F (fun j=>C ⟨0,by omega⟩ j) (dW hm C))
   let sB:=aB (fun t0 t1 tn A=>cZ (fun c=>if c=0 then t0 else t1) tn A F (fun j=>C ⟨m-1,by omega⟩ j) (dT hm C))
   let t4:=C ⟨0,by omega⟩ ⟨0,by omega⟩
   let v0:=!aV C ⟨0,by omega⟩ ⟨0,by omega⟩
   let r4:=C ⟨0,by omega⟩ ⟨m-1,by omega⟩
   let v2:=!aV C ⟨0,by omega⟩ ⟨m-1,by omega⟩
   let s5:=C ⟨m-1,by omega⟩ ⟨0,by omega⟩
   let s0:=!aV C ⟨m-1,by omega⟩ ⟨0,by omega⟩
   let s6:=C ⟨m-1,by omega⟩ ⟨m-1,by omega⟩
   let v1:=!aV C ⟨m-1,by omega⟩ ⟨m-1,by omega⟩
   dq m C=Q dl (b5 (5-k) [(sL,sR,1)] [(sT,sB,1)] t4 v0 r4 v2 s5 s0 s6 v1):=by
 classical
 intro F sL sR sT sB t4 v0 r4 v2 s5 s0 s6 v1;rw[<-pG];have n:∀c:C4,bv c.c=c.sum/\dm c.c 0=c.f/\dm c.c 1=c.g/\dp c.c 0=c.h/\dp c.c 1=c.i/\hK c.c=c.k/\hJ c.c=c.j/\gJ c.c=c.l/\hO c.c=c.m:=(by intro⟨a0,a1,a2,a3⟩;cases a0<;>cases a1<;>cases a2<;>cases a3<;>decide);have d1:∀c:C4,hO c.c=c.m:=fun c=>(n c).2.2.2.2.2.2.2.2;have c2:∀c:C4,gJ c.c=c.l:=fun c=>(n c).2.2.2.2.2.2.2.1;have r0:∀(c:C4),(fun k:K 2=>if k=0 then c.e else c.b)=(fun k:K 2=>c.c 1 k)/\(fun k:K 2=>if k=0 then c.d else c.b)=(fun r:K 2=>c.c r 1):=by intro c;constructor<;>(funext i;rcases cF i with rfl|rfl<;>rfl)
 let v9 (q:b6) (p:aG m×aG m×aG m×aG m):Prop:=
   gZ q.1.c q.2.1.c q.2.2.1.c q.2.2.2.c p.1 p.2.1 p.2.2.1 p.2.2.2 C/\k5 hm q.1.c q.2.1.c q.2.2.1.c q.2.2.2.c p.1 p.2.1 p.2.2.1 p.2.2.2 C
 have x2:dq m C=∑q:{q:b6 // eE q},bV {p // v9 q.1 p}:=by
   unfold dq
   let e:{x:dd (m+4) // (aT (m:=m) x.1).2.2=C} ≃
     Σ q:{q:b6 // eE q},{p // v9 q.1 p}:=
    {
     toFun:=fun⟨⟨x,y7,y4⟩,x3⟩=>
      let b:=aT (m:=m) x;let q:b6:=(dD b.1.1,dD b.1.2.1,dD b.1.2.2.1,dD b.1.2.2.2)
      have hx:ax q.1.c q.2.1.c q.2.2.1.c q.2.2.2.c
         b.2.1.1 b.2.1.2.1 b.2.1.2.2.1 b.2.1.2.2.2 C=x:=by
        dsimp only[q];rw[ii,ii,ii,ii,<-x3];exact fN x
      have z:=(gG _ _ _ _ _ _ _ _ _).mp (by rw[hx];exact y7);have d4:=(kj hm _ _ _ _ _ _ _ _ _).mp (by rw[hx];exact y4)
      have y9:eE q:=
        ⟨z.1,d1 q.1 ▸ d4.1,d1 q.2.1 ▸ d4.2.1,d1 q.2.2.1 ▸ d4.2.2.1,d1 q.2.2.2 ▸ d4.2.2.2.1⟩
      ⟨⟨q,y9⟩,⟨(b.2.1.1,b.2.1.2.1,b.2.1.2.2.1,b.2.1.2.2.2),z,d4⟩⟩
     invFun:=fun⟨⟨q,_⟩,⟨⟨L,R,T,B⟩,z,d4⟩⟩=>
      ⟨⟨ax q.1.c q.2.1.c q.2.2.1.c q.2.2.2.c L R T B C,(gG _ _ _ _ _ _ _ _ _).mpr z,(kj hm _ _ _ _ _ _ _ _ _).mpr d4⟩,by rw[ig]⟩
     left_inv:=fun⟨⟨x,_,_⟩,x3⟩=>(by apply b9;apply b9;dsimp only;rw[ii,ii,ii,ii,<-x3];exact fN x)
     right_inv:=fun⟨⟨⟨f,s,o,E⟩,hq⟩,⟨⟨L,R,T,B⟩,z,d4⟩⟩=>by
      have v4:∀(a b:Σ q:{q:b6 // eE q},{p // v9 q.1 p}),a.1=b.1->a.2.1=b.2.1->a=b:=(by rintro⟨q1',⟨p1,_⟩⟩ ⟨q2',⟨p2,_⟩⟩ h1 h2;dsimp only at h1 h2;subst h1;subst h2;rfl);apply v4;{apply b9;dsimp only;rw[ig];exact bP (f6.left_inv f) (bP (f6.left_inv s) (bP (f6.left_inv o) (f6.left_inv E)))}
      . dsimp only;rw[ig] }
   rw[ey e,gv]
 rw[x2];apply ao rfl;rintro⟨⟨f,s,o,E⟩,hq⟩ _;rw[oE];dsimp only;by_cases y3:(decide (f.sum>5-k)||decide (s.sum>5-k)||decide (o.sum>5-k)||decide (E.sum>5-k))=V;{rw[aN y3,jT];refine⟨fun⟨⟨L,R,T,B⟩,z,_⟩=>?_⟩;have h4:=oz z;rw[(n f).1,(n s).1,(n o).1,(n E).1,v6]at h4;simp only[d7,cd]at y3;omega}
 . have y6:(decide (f.sum>5-k)||decide (s.sum>5-k)||decide (o.sum>5-k)||decide (E.sum>5-k))=W:=(by cases h:(decide (f.sum>5-k)||decide (s.sum>5-k)||decide (o.sum>5-k)||decide (E.sum>5-k))<;>simp_all);rw[aJ (by simp[y6])];have y1:f.sum<=5-k/\s.sum<=5-k/\o.sum<=5-k/\E.sum<=5-k:=(by simp only[fV,d9]at y6;omega);let t3:=5-k - f.sum;have v3:t3<=5:=(by omega);let z0:K m:=⟨0,by omega⟩;let zm:K m:=⟨m-1,by omega⟩
   let n0 (tR bR:K 2->U) (tN bN:U) (vI rI:K m->U) (A I:U) (c0 c1:Z):Z:=
    bV {S:aG m // fF tR bR tN bN F vI rI S/\S z0 1=A/\S zm 1=I/\am S 0=c0/\am S 1=c1}
   let m3:=n0 (fun c=>f.c 1 c) (fun c=>o.c 1 c) f.k o.k (fun i=>C i z0) (dU hm C);let l0:=n0 (fun c=>s.c 1 c) (fun c=>E.c 1 c) s.k E.k (fun i=>C i zm) (dV hm C);let m1:=n0 (fun r=>f.c r 1) (fun r=>s.c r 1) f.j s.j (fun j=>C z0 j) (dW hm C);let k1:=n0 (fun r=>o.c r 1) (fun r=>E.c r 1) o.j E.j (fun j=>C zm j) (dT hm C)
   have j1:∀A I c0 c1,c0+c1<=5->(c5 o.e o.b o.k I (cZ (fun c=>if c=0 then f.e else f.b) f.k A F (fun i=>C i z0) (dU hm C))).b c0 c1=m3 A I c0 c1:=
    fun A I c0 c1 hc=>by rw[(r0 f).1];exact kY (fun c=>f.c 1 c) (fun c=>o.c 1 c) f.k o.k A I F (fun i=>C i z0) (dU hm C) hc
   have h8:∀A I c0 c1,c0+c1<=5->(c5 E.e E.b E.k I (cZ (fun c=>if c=0 then s.e else s.b) s.k A F (fun i=>C i zm) (dV hm C))).b c0 c1=l0 A I c0 c1:=
    fun A I c0 c1 hc=>by rw[(r0 s).1];exact kY (fun c=>s.c 1 c) (fun c=>E.c 1 c) s.k E.k A I F (fun i=>C i zm) (dV hm C) hc
   have h9:∀A I c0 c1,c0+c1<=5->(c5 s.d s.b s.j I (cZ (fun c=>if c=0 then f.d else f.b) f.j A F (fun j=>C z0 j) (dW hm C))).b c0 c1=m1 A I c0 c1:=
    fun A I c0 c1 hc=>by rw[(r0 f).2];exact kY (fun r=>f.c r 1) (fun r=>s.c r 1) f.j s.j A I F (fun j=>C z0 j) (dW hm C) hc
   have j2:∀A I c0 c1,c0+c1<=5->(c5 E.d E.b E.j I (cZ (fun c=>if c=0 then o.d else o.b) o.j A F (fun j=>C zm j) (dT hm C))).b c0 c1=k1 A I c0 c1:=
    fun A I c0 c1 hc=>by rw[(r0 o).2];exact kY (fun r=>o.c r 1) (fun r=>E.c r 1) o.j E.j A I F (fun j=>C zm j) (dT hm C) hc
   let m4 (v w y t:K 6):Prop:=
    v.1+w.1+y.1+t.1=t3/\s.g<=v.1+f.f/\s.f<=w.1+f.g/\o.i<=y.1+f.h/\o.h<=t.1+f.i
   let Q8 (c4 N d2 c3 d0 b0 e2 e3:U):Prop:=
    (f.l=V->c4=f.b\/N=f.b)/\(v0=V->c4=t4\/N=t4)/\(s.l=V->d2=s.b\/c3=s.b)/\(v2=V->d2=r4\/c3=r4)/\(o.l=V->d0=o.b\/b0=o.b)/\(s0=V->d0=s5\/b0=s5)/\(E.l=V->e2=E.b\/e3=E.b)/\(v1=V->e2=s6\/e3=s6)
   have w1:∀v w y t:K 6,m4 v w y t->v.1+w.1<=5/\(w.1+f.g-s.f)+(v.1+f.f-s.g)<=5/\y.1+t.1<=5/\(t.1+f.i-o.h)+(y.1+f.h-o.i)<=5:=by rintro v w y t ⟨h5,h1,h2,h3,h4⟩;have y0:∀c:C4,c.f+c.g=c.sum/\c.h+c.i=c.sum:=fun c=>(by simp only[C4.f,C4.g,C4.h,C4.i,C4.sum];omega);have:=y0 f;have:=y0 s;have:=y0 o;omega
   let e1 (c4 N d2 c3 d0 b0 e2 e3:U):Z:=
    ∑v:K 6,∑w:K 6,∑y:K 6,∑t:K 6,if m4 v w y t then
      m3 c4 d0 v.1 w.1*l0 d2 e2 (w.1+f.g-s.f) (v.1+f.f-s.g)*m1 N c3 y.1 t.1*k1 b0 e3 (t.1+f.i-o.h) (y.1+f.h-o.i)
     else 0
   let cL f2 e4:=(sL.c f.e f.b f.k o.e o.b o.k).b f2 e4;let cR g0 g3:=(sR.c s.e s.b s.k E.e E.b E.k).b g0 g3;let cT g1 f1:=(sT.c f.d f.b f.j s.d s.b s.j).b g1 f1;let cB f0 h0:=(sB.c o.d o.b o.j E.d E.b E.j).b f0 h0
   have v5 :
     (az f.l f.b v0 t4 fun f2 g1=>az s.l s.b v2 r4 fun g0 f1=>az o.l o.b s0 s5 fun e4 f0=>az E.l E.b v1 s6 fun g3 h0=>ja (cL f2 e4) (cR g0 g3) (cT g1 f1) (cB f0 h0) f.f f.g s.f s.g f.h f.i o.h o.i t3) =
     ∑c4:U,∑N:U,∑d2:U,∑c3:U,∑d0:U,∑b0:U,∑e2:U,∑e3:U,if Q8 c4 N d2 c3 d0 b0 e2 e3 then e1 c4 N d2 c3 d0 b0 e2 e3 else 0:=by
    have y2:∀f2 g1 g0 f1 e4 f0 g3 h0:a9 U,ja (cL f2 e4) (cR g0 g3) (cT g1 f1) (cB f0 h0)
        f.f f.g s.f s.g f.h f.i o.h o.i t3 =
      ∑c4:U,∑N:U,if au f2 c4/\au g1 N then
      ∑d2:U,∑c3:U,if au g0 d2/\au f1 c3 then
      ∑d0:U,∑b0:U,if au e4 d0/\au f0 b0 then
      ∑e2:U,∑e3:U,if au g3 e2/\au h0 e3 then
        e1 c4 N d2 c3 d0 b0 e2 e3
      else 0 else 0 else 0 else 0:=by
     intro f2 g1 g0 f1 e4 f0 g3 h0;rw[oD _ _ _ _ _ _ _ _ _ _ _ _ _ v3]
     have v7 :
        (∑v:K 6,∑w:K 6,∑y:K 6,∑t:K 6,if m4 v w y t then(cL f2 e4).b v.1 w.1*(cR g0 g3).b (w.1+f.g-s.f) (v.1+f.f-s.g)*(cT g1 f1).b y.1 t.1*(cB f0 h0).b (t.1+f.i-o.h) (y.1+f.h-o.i)else 0) =
        ∑v:K 6,∑w:K 6,∑y:K 6,∑t:K 6,∑c4:U,∑N:U,if au f2 c4/\au g1 N then
         ∑d2:U,∑c3:U,if au g0 d2/\au f1 c3 then
         ∑d0:U,∑b0:U,if au e4 d0/\au f0 b0 then
         ∑e2:U,∑e3:U,if au g3 e2/\au h0 e3 then
          if m4 v w y t then
           m3 c4 d0 v.1 w.1*l0 d2 e2 (w.1+f.g-s.f) (v.1+f.f-s.g)*m1 N c3 y.1 t.1*k1 b0 e3 (t.1+f.i-o.h) (y.1+f.h-o.i)
          else 0
         else 0 else 0 else 0 else 0:=by
      apply ao rfl;intro v _;apply ao rfl;intro w _;apply ao rfl;intro y _;apply ao rfl;intro t _;by_cases h7:m4 v w y t
      . rw[aN h7];simp only[aN h7];have d3:=w1 v w y t h7;dsimp only[cL,cR,cT,cB,sL,sR,sT,sB];rw[fI,fI,fI,fI,g6,g6,g6,g6]
        have r3:∀(ot ob:a9 U)(a b c d:O)(g:U->U->Z)(c0 c1:Z),a.b c0 c1=g W W->b.b c0 c1=g W V->c.b c0 c1=g V W->d.b c0 c1=g V V->(∑A:U,∑I:U,if au ot A/\au ob I then(match A,I with | false,false=>a | false,true=>b | true,false=>c | true,true=>d).b c0 c1 else 0) =
          ∑A:U,∑I:U,if au ot A/\au ob I then g A I else 0:=
         fun ot ob a b c d g c0 c1 h1 h2 h3 h4=>
          ao rfl fun A _=>ao rfl fun I _=>(by split_ifs;cases A<;>cases I<;>assumption;rfl)
        dsimp only[z0,zm]at j1 h8 h9 j2;rw[r3 f2 e4 _ _ _ _ (fun A I=>m3 A I v.1 w.1) _ _ (j1 W W _ _ d3.1) (j1 W V _ _ d3.1) (j1 V W _ _ d3.1) (j1 V V _ _ d3.1),r3 g0 g3 _ _ _ _ (fun A I=>l0 A I _ _) _ _ (h8 W W _ _ d3.2.1) (h8 W V _ _ d3.2.1) (h8 V W _ _ d3.2.1) (h8 V V _ _ d3.2.1),r3 g1 f1 _ _ _ _ (fun A I=>m1 A I y.1 t.1) _ _ (h9 W W _ _ d3.2.2.1) (h9 W V _ _ d3.2.2.1) (h9 V W _ _ d3.2.2.1) (h9 V V _ _ d3.2.2.1),r3 f0 h0 _ _ _ _ (fun A I=>k1 A I _ _) _ _ (j2 W W _ _ d3.2.2.2) (j2 W V _ _ d3.2.2.2) (j2 V W _ _ d3.2.2.2) (j2 V V _ _ d3.2.2.2)];exact vd f2 e4 g0 g3 g1 f1 f0 h0 _ _ _ _
      . rw[aJ h7];simp only[aJ h7,nC,qa]
     rw[v7];have k0:∀{ι:Type}[ae ι](P:U->U->Prop)[∀a b,Decidable (P a b)](g:ι->U->U->Z),(∑x:ι,∑a:U,∑b:U,if P a b then g x a b else 0)=∑a:U,∑b:U,if P a b then ∑x:ι,g x a b else 0:=(by intro ι _ P _ g;rw[dY];apply ao rfl;intro a _;rw[dY];apply ao rfl;intro b _;by_cases hp:P a b<;>simp[hp]);have h6:∀(P:U->U->Prop)[∀a b,Decidable (P a b)](g:K 6->K 6->K 6->K 6->U->U->Z),(∑i:K 6,∑j:K 6,∑k':K 6,∑l:K 6,∑a:U,∑b:U,if P a b then g i j k' l a b else 0)=∑a:U,∑b:U,if P a b then ∑i:K 6,∑j:K 6,∑k':K 6,∑l:K 6,g i j k' l a b else 0:=fun P _ g=>(by rw[ao rfl fun i _=>ao rfl fun j _=>ao rfl fun k' _=>k0 P (g i j k'),ao rfl fun i _=>ao rfl fun j _=>k0 P fun k' a b=>∑l,g i j k' l a b,ao rfl fun i _=>k0 P fun j a b=>∑k',∑l,g i j k' l a b,k0 P fun i a b=>∑j,∑k',∑l,g i j k' l a b]);rw[h6];apply ao rfl;intro c4 _;apply ao rfl;intro N _;by_cases hA:au f2 c4/\au g1 N;{rw[aN hA,aN hA,h6];apply ao rfl;intro d2 _;apply ao rfl;intro c3 _;by_cases hB:au g0 d2/\au f1 c3;{rw[aN hB,aN hB,h6];apply ao rfl;intro d0 _;apply ao rfl;intro b0 _;by_cases hC:au e4 d0/\au f0 b0;{rw[aN hC,aN hC,h6]};{rw[aJ hC,aJ hC]}};{rw[aJ hB,aJ hB]}};{rw[aJ hA,aJ hA]}
    rw[ck _ _ _ _ _ _ (fun f2 g1=>ck _ _ _ _ _ _ (fun g0 f1=>ck _ _ _ _ _ _ (fun e4 f0=>ck _ _ _ _ _ _ (fun g3 h0=>y2 f2 g1 g0 f1 e4 f0 g3 h0))))]
    exact vG f.l f.b v0 t4 s.l s.b v2 r4
     o.l o.b s0 s5 E.l E.b v1 s6 e1
   rw[v5];let B8:=U×U×U×U×U×U×U×U;let F4:=K 6×K 6×K 6×K 6;let m2:=B8×F4
   let P8:m2->Prop:=fun((a1,a2,a3,a4,a5,a6,a7,a8),(b1,b2,b3,b4))=>
    Q8 a1 a2 a3 a4 a5 a6 a7 a8/\m4 b1 b2 b3 b4
   let u0:m2->Type:=fun((a1,a2,a3,a4,a5,a6,a7,a8),(b1,b2,b3,b4))=>
    {S:aG m // fF (fun c=>f.c 1 c) (fun c=>o.c 1 c) f.k o.k F (fun i=>C i z0) (dU hm C) S/\S z0 1=a1/\S zm 1=a5/\am S 0=b1.1/\am S 1=b2.1}×{S:aG m // fF (fun c=>s.c 1 c) (fun c=>E.c 1 c) s.k E.k F (fun i=>C i zm) (dV hm C) S/\S z0 1=a3/\S zm 1=a7/\am S 0=b2.1+f.g-s.f/\am S 1=b1.1+f.f-s.g}×{S:aG m // fF (fun r=>f.c r 1) (fun r=>s.c r 1) f.j s.j F (fun j=>C z0 j) (dW hm C) S/\S z0 1=a2/\S zm 1=a4/\am S 0=b3.1/\am S 1=b4.1}×{S:aG m // fF (fun r=>o.c r 1) (fun r=>E.c r 1) o.j E.j F (fun j=>C zm j) (dT hm C) S/\S z0 1=a6/\S zm 1=a8/\am S 0=b4.1+f.i-o.h/\am S 1=b3.1+f.h-o.i}
   let _:∀u,ae (u0 u):=fun⟨⟨_,_,_,_,_,_,_,_⟩,⟨_,_,_,_⟩⟩=>by dsimp only[u0];infer_instance
   have w2:∀S:aG m,aw S=am S 0+am S 1:=fun _=>rfl;have g2:∀b:U,(!b)=V<->b=W:=fun b=>by cases b<;>decide
   have w4:v0=V<->aV C z0 z0=W:=g2 _;have x0:v2=V<->aV C z0 zm=W:=g2 _;have x1:s0=V<->aV C zm z0=W:=g2 _;have w3:v1=V<->aV C zm zm=W:=g2 _
   have q0:bV {p // v9 (f,s,o,E) p}=bV (Σ u:{u:m2 // P8 u},u0 u.1):=by
    apply ey
    refine {
      toFun:=fun⟨⟨L,R,T,B⟩,z,d4⟩=>
        have z1:f.sum+am L 0+am L 1+am T 0+am T 1+k=5:=(by have h:=z.2.2.2;rw[(n f).1,v6,w2 L,w2 T]at h;omega);have z4:am R 1+s.g=am L 0+f.f:=(by have h:=z.2.2.1 0;simp only[cW,n]at h;exact h);have z3:am R 0+s.f=am L 1+f.g:=(by have h:=z.2.2.1 1;simp only[cO,n]at h;exact h);have z5:am B 1+o.i=am T 0+f.h:=(by have h:=z.2.1 0;simp only[cW,n]at h;exact h);have z2:am B 0+o.h=am T 1+f.i:=by have h:=z.2.1 1;simp only[cO,n]at h;exact h
        let u:m2:=
         ((L z0 1,T z0 1,R z0 1,T zm 1,L zm 1,B z0 1,R zm 1,B zm 1),(⟨am L 0,by omega⟩,⟨am L 1,by omega⟩,⟨am T 0,by omega⟩,⟨am T 1,by omega⟩))
        have hu:P8 u:=by rcases d4 with⟨_,_,_,_,i1,i2,i3,i4,_,_,_,_,_,n1,n2,n3,n4⟩;exact⟨⟨fun h=>i1 (c2 f ▸ h),fun h=>n1 (w4.mp h),fun h=>i2 (c2 s ▸ h),fun h=>n2 (x0.mp h),fun h=>i3 (c2 o ▸ h),fun h=>n3 (x1.mp h),fun h=>i4 (c2 E ▸ h),fun h=>n4 (w3.mp h)⟩,⟨by dsimp[u,t3];omega,by dsimp[u];omega,by dsimp[u];omega,by dsimp[u];omega,by dsimp[u];omega⟩⟩
        ⟨⟨u,hu⟩,⟨L,by rcases d4 with⟨_,_,_,_,_,_,_,_,s1,_⟩;simpa only[n]using s1,rfl,rfl,rfl,rfl⟩,⟨R,by rcases d4 with⟨_,_,_,_,_,_,_,_,_,s2,_⟩;simpa only[n]using s2,rfl,rfl,by dsimp only[u];omega,by dsimp only[u];omega⟩,⟨T,by rcases d4 with⟨_,_,_,_,_,_,_,_,_,_,s3,_⟩;simpa only[n]using s3,rfl,rfl,rfl,rfl⟩,⟨B,by rcases d4 with⟨_,_,_,_,_,_,_,_,_,_,_,s4,_⟩;simpa only[n]using s4,rfl,rfl,by dsimp only[u];omega,by dsimp only[u];omega⟩⟩
      invFun:=fun⟨⟨⟨⟨_a1,_a2,_a3,_a4,_a5,_a6,_a7,_a8⟩,⟨_b1,_b2,_b3,_b4⟩⟩,hu⟩,⟨L,hL⟩,⟨R,hR⟩,⟨T,hT⟩,⟨B,hB⟩⟩=>
        have z:gZ f.c s.c o.c E.c L R T B C:=(by have p0:=hu.2;dsimp only[m4,t3]at p0;refine⟨hq.1,fun r=>by rcases cF r with rfl|rfl<;>simp only[cW,cO,n,hB.2.2.2.1,hB.2.2.2.2,hT.2.2.2.1,hT.2.2.2.2]<;>omega,fun c=>by rcases cF c with rfl|rfl<;>simp only[cW,cO,n,hR.2.2.2.1,hR.2.2.2.2,hL.2.2.2.1,hL.2.2.2.2]<;>omega,?_⟩;have h1:=p0.1;have h2:=y1.1;rw[w2 L,w2 T,(n f).1,v6,hL.2.2.2.1,hL.2.2.2.2,hT.2.2.2.1,hT.2.2.2.2];omega);have d4:k5 hm f.c s.c o.c E.c L R T B C:=by rcases hu.1 with⟨p1,p2,p3,p4,p5,p6,p7,p8⟩;exact⟨(d1 f).symm ▸ hq.2.1,(d1 s).symm ▸ hq.2.2.1,(d1 o).symm ▸ hq.2.2.2.1,(d1 E).symm ▸ hq.2.2.2.2,fun h=>by rw[hL.2.1,hT.2.1];exact p1 ((c2 f).symm ▸ h),fun h=>by rw[hR.2.1,hT.2.2.1];exact p3 ((c2 s).symm ▸ h),fun h=>by rw[hL.2.2.1,hB.2.1];exact p5 ((c2 o).symm ▸ h),fun h=>by rw[hR.2.2.1,hB.2.2.1];exact p7 ((c2 E).symm ▸ h),by simpa only[n]using hL.1,by simpa only[n]using hR.1,by simpa only[n]using hT.1,by simpa only[n]using hB.1,y5,fun h=>by rw[hL.2.1,hT.2.1];exact p2 (w4.mpr h),fun h=>by rw[hR.2.1,hT.2.2.1];exact p4 (x0.mpr h),fun h=>by rw[hL.2.2.1,hB.2.1];exact p6 (x1.mpr h),fun h=>by rw[hR.2.2.1,hB.2.2.1];exact p8 (w3.mpr h)⟩
        ⟨(L,R,T,B),z,d4⟩
      left_inv:=fun⟨⟨_,_,_,_⟩,_,_⟩=>rfl
      right_inv:=fun⟨⟨⟨⟨_a1,_a2,_a3,_a4,_a5,_a6,_a7,_a8⟩,⟨_b1,_b2,_b3,_b4⟩⟩,_hu⟩,⟨_L,hL⟩,⟨_R,hR⟩,⟨_T,hT⟩,⟨_B,hB⟩⟩=>by
        have v4:∀(a b:Σ u:{u:m2 // P8 u},u0 u.1),a.1=b.1->a.2.1.1=b.2.1.1->a.2.2.1.1=b.2.2.1.1->a.2.2.2.1.1=b.2.2.2.1.1->a.2.2.2.2.1=b.2.2.2.2.1->a=b:=(by rintro⟨u1,⟨l1,_⟩,⟨r1,_⟩,⟨t1,_⟩,⟨b1,_⟩⟩ ⟨u2,⟨l2,_⟩,⟨r2,_⟩,⟨t2,_⟩,⟨b2,_⟩⟩ hu hl hr ht hb;dsimp only at hu hl hr ht hb;subst hu;subst hl;subst hr;subst ht;subst hb;rfl);exact v4 _ _ (b9 (bP (bP hL.2.1 (bP hT.2.1 (bP hR.2.1 (bP hT.2.2.1 (bP hL.2.2.1 (bP hB.2.1 (bP hR.2.2.1 hB.2.2.1))))))) (bP (M hL.2.2.2.1) (bP (M hL.2.2.2.2) (bP (M hT.2.2.2.1) (M hT.2.2.2.2)))))) rfl rfl rfl rfl }
   rw[q0,gv];refine(lD _ (fun u:m2=>bV (u0 u))).trans ?_;have y8:∀g:m2->Z,(∑u,g u)=∑a1,∑a2,∑a3,∑a4,∑a5,∑a6,∑a7,∑a8,∑b1,∑b2,∑b3,∑b4,g ((a1,a2,a3,a4,a5,a6,a7,a8),(b1,b2,b3,b4)):=fun g=>(by dsimp only[m2,B8,F4];simp_rw[ew]);rw[y8];apply ao rfl;intro c4 _;apply ao rfl;intro N _;apply ao rfl;intro d2 _;apply ao rfl;intro c3 _;apply ao rfl;intro d0 _;apply ao rfl;intro b0 _;apply ao rfl;intro e2 _;apply ao rfl;intro e3 _;by_cases v8:Q8 c4 N d2 c3 d0 b0 e2 e3;{rw[aN v8];apply ao rfl;intro v _;apply ao rfl;intro w _;apply ao rfl;intro y _;apply ao rfl;intro t _;by_cases p0:m4 v w y t;{rw[aN ⟨v8,p0⟩,aN p0];simp only[u0,q5,m3,l0,m1,k1,n0];ring};{rw[aJ (fun h=>p0 h.2),aJ p0]}};{rw[aJ v8];apply aX;intro v _;apply aX;intro w _;apply aX;intro y _;apply aX;intro t _;rw[aJ (fun h=>v8 h.1)]}
lemma O.b9 (a:O):a.c 0=dk:=by rcases a with⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩;simp[O.c,dk]
lemma O.b8 (w:Z)(a:O):a.c (w+1)=a.add (a.c w):=by rcases a with⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩;simp only[O.c,O.add,qh,n5]
lemma aq.b9 (a:aq):a.c 0=eD:=by rcases a with⟨_,_,_,_,_,_,_,_,_,_⟩;simp[aq.c,eD,O.b9]
lemma aq.b8 (w:Z)(a:aq):a.c (w+1)=a.add (a.c w):=by rcases a with⟨_,_,_,_,_,_,_,_,_,_⟩;simp[aq.c,aq.add,O.b8]
def gQ {a:Type}(l:J a)(f:a->aq):aq:=
 match l with
 | []=>eD | x::b=>(f x).add (gQ b f)
lemma k9 (m n:U->U->U->U->aq)(l i h g e k:U)(f j:a9 U):((aB (fun a b c d=>(m a b c d).add (n a b c d))).c l i h g e k).b f j=(((aB m).c l i h g e k).b f j).add (((aB n).c l i h g e k).b f j):=by rw[fI,fI,fI];apply O.k;intro r q _;rw[O.l,g6,g6,g6];simp only[<-iP];apply ao rfl;intro p _;apply ao rfl;intro o _;split_ifs;{cases p<;>cases o<;>simp[sz,O.l]};{simp}
lemma ka (j g f c a i:U)(b h:a9 U):((aB (fun _ _ _ _=>eD)).c j g f c a i).b b h=dk:=by rw[fI];apply O.k;intro l k _;rw[O.i,g6];apply aX;intro e _;apply aX;intro d _;split_ifs;{cases e<;>cases d<;>simp[sE,O.i]};{rfl}
lemma fo (x y:Z):(if(x==0)=V then 0 else x*y)=x*y:=by split_ifs with h;{simp only[bW]at h;rw[h,eB]};{rfl}
lemma kV (s q z p m A v n o w B x y t r l:U)(f g h:a9 U->a9 U->a9 U->a9 U->a9 U->a9 U->a9 U->a9 U->Z)(u:∀b j i k d a e c,f b j i k d a e c=g b j i k d a e c+h b j i k d a e c):(az s q z p fun b j=>az m A v n fun i k=>az o w B x fun d a=>az y t r l fun e c=>f b j i k d a e c)=(az s q z p fun b j=>az m A v n fun i k=>az o w B x fun d a=>az y t r l fun e c=>g b j i k d a e c)+(az s q z p fun b j=>az m A v n fun i k=>az o w B x fun d a=>az y t r l fun e c=>h b j i k d a e c):=by
 simp only[<-pt]
 exact ck _ _ _ _ _ _ fun _ _=>ck _ _ _ _ _ _ fun _ _=>
  ck _ _ _ _ _ _ fun _ _=>ck _ _ _ _ _ _ fun _ _=>u _ _ _ _ _ _ _ _
lemma s7 (b:Z)(o r:U->U->U->U->aq)(k:b7)(a:J (b7×b7×Z))(f d e g i h c j:U)(q:b6):b5 b [(aB (fun n m p l=>(o n m p l).add (r n m p l)),k,1)] a f d e g i h c j q=b5 b [(aB o,k,1)] a f d e g i h c j q+b5 b [(aB r,k,1)] a f d e g i h c j q:=by
 rcases q with⟨s,v,t,u⟩;unfold b5;dsimp only;split_ifs;{rfl}
 . simp only[cb,dN,Q,e7,aY,k9,fo]
   match b-s.sum with | 0 | 1 | 2 | 3 | 4 | 5=>exact kV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ _ _=>by simp only[mx,add_mul];try omega | _+6=>simp only[eJ,aY]
lemma sb (b:Z)(k:b7)(a:J (b7×b7×Z))(j i g c f d e h:U)(q:b6):b5 b [(aB (fun _ _ _ _=>eD),k,1)] a j i g c f d e h q=0:=by
 rcases q with⟨l,n,m,o⟩;unfold b5;dsimp only;split_ifs;{rfl}
 . simp only[cb,dN,Q,e7,aY,ka,fo]
   match b-l.sum with | 0 | 1 | 2 | 3 | 4 | 5 | _+6=>simp only[mz,eB,aY,eJ]
lemma s8 (b:Z)(k:b7)(o r:U->U->U->U->aq)(a:J (b7×b7×Z))(f d e g i h c j:U)(q:b6):b5 b [(k,aB (fun n m p l=>(o n m p l).add (r n m p l)),1)] a f d e g i h c j q=b5 b [(k,aB o,1)] a f d e g i h c j q+b5 b [(k,aB r,1)] a f d e g i h c j q:=by
 rcases q with⟨s,v,t,u⟩;unfold b5;dsimp only;split_ifs;{rfl}
 . simp only[cb,dN,Q,e7,aY,k9,fo]
   match b-s.sum with | 0 | 1 | 2 | 3 | 4 | 5=>exact kV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ _ _=>by simp only[my,add_mul];try omega | _+6=>simp only[eJ,aY]
lemma sd (b:Z)(l:b7)(a:J (b7×b7×Z))(j i g c f d e h:U)(q:b6):b5 b [(l,aB (fun _ _ _ _=>eD),1)] a j i g c f d e h q=0:=by
 rcases q with⟨k,n,m,o⟩;unfold b5;dsimp only;split_ifs;{rfl}
 . simp only[cb,dN,Q,e7,aY,ka,fo]
   match b-k.sum with | 0 | 1 | 2 | 3 | 4 | 5 | _+6=>simp only[mA,eB,aY,eJ]
lemma s9 (b:Z)(a:J (b7×b7×Z))(o r:U->U->U->U->aq)(k:b7)(f d e g i h c j:U)(q:b6):b5 b a [(aB (fun n m p l=>(o n m p l).add (r n m p l)),k,1)] f d e g i h c j q=b5 b a [(aB o,k,1)] f d e g i h c j q+b5 b a [(aB r,k,1)] f d e g i h c j q:=by
 rcases q with⟨s,v,t,u⟩;unfold b5;dsimp only;split_ifs;{rfl}
 . simp only[cb,dN,Q,e7,aY,k9,fo]
   match b-s.sum with | 0 | 1 | 2 | 3 | 4 | 5=>exact kV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ _ _=>by simp only[mx,kI];try omega | _+6=>simp only[eJ,aY]
lemma se (b:Z)(a:J (b7×b7×Z))(l:b7)(j i g c f d e h:U)(q:b6):b5 b a [(aB (fun _ _ _ _=>eD),l,1)] j i g c f d e h q=0:=by
 rcases q with⟨k,n,m,o⟩;unfold b5;dsimp only;split_ifs;{rfl}
 . simp only[cb,dN,Q,e7,aY,ka,fo]
   match b-k.sum with | 0 | 1 | 2 | 3 | 4 | 5 | _+6=>simp only[mz,e6,aY,eJ]
lemma rZ (b:Z)(a:J (b7×b7×Z))(k:b7)(o r:U->U->U->U->aq)(f d e g i h c j:U)(q:b6):b5 b a [(k,aB (fun n m p l=>(o n m p l).add (r n m p l)),1)] f d e g i h c j q=b5 b a [(k,aB o,1)] f d e g i h c j q+b5 b a [(k,aB r,1)] f d e g i h c j q:=by
 rcases q with⟨s,v,t,u⟩;unfold b5;dsimp only;split_ifs;{rfl}
 . simp only[cb,dN,Q,e7,aY,k9,fo]
   match b-s.sum with | 0 | 1 | 2 | 3 | 4 | 5=>exact kV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ _ _=>by simp only[my,kI];try omega | _+6=>simp only[eJ,aY]
lemma sa (b:Z)(a:J (b7×b7×Z))(l:b7)(j i g c f d e h:U)(q:b6):b5 b a [(l,aB (fun _ _ _ _=>eD),1)] j i g c f d e h q=0:=by
 rcases q with⟨k,n,m,o⟩;unfold b5;dsimp only;split_ifs;{rfl}
 . simp only[cb,dN,Q,e7,aY,ka,fo]
   match b-k.sum with | 0 | 1 | 2 | 3 | 4 | 5 | _+6=>simp only[mA,e6,aY,eJ]
lemma l7 {j:Type}(F:(U->U->U->U->aq)->Z)(m:F (fun _ _ _ _=>eD)=0)(e:∀n o,F (fun a b c d=>(n a b c d).add (o a b c d))=F n+F o)(l:J j)(w:j->Z)(g:j->U->U->U->U->aq):F (fun a b c d=>gQ l (fun x=>(g x a b c d).c (w x)))=Q l (fun x=>w x*F (g x)):=by have h:∀(k:Z)(f:U->U->U->U->aq),F (fun a b c d=>(f a b c d).c k)=k*F f:=(by intro k f;induction k with | zero=>simp only[aq.b9,eB];exact m | succ k i=>simp only[aq.b8,qh];rw[e,i];omega);induction l with | nil=>exact m | cons x p i=>simp only[gQ,Q];rw[e (fun a b c d=>(g x a b c d).c (w x)) (fun a b c d=>gQ p (fun y=>(g y a b c d).c (w y))),h,i]
def b8 (a:J (U×U))(i h g f:U):aq:=
 match a with
 | []=>eD
 | (d,c)::b=>b.foldl (fun e p=>dK p.1 p.2 e) (cX i h g f d c)
lemma vp (a:J (U×U))(b:a≠[])(v r g f e d:U):b8 (a++[(v,r)]) g f e d=dK v r (b8 a g f e d):=by cases a with | nil=>exact absurd rfl b | cons p c=>simp[b8,nl]
lemma jN:∀{m:Z}(j:1<=m)(b a:K m->U)(h f e g:U),b8 (cl (fun i:K m=>(b i,a i))) h f e g=cZ (fun c=>if c=0 then h else f) e g j b a
 | 0,j,_,_,_,_,_,_=>absurd j (by omega)
 | 1,_,b,a,h,f,e,g=>by simp[b8,cZ,List.ofFn_succ]
 | n+2,_,b,a,h,f,e,g=>by
  have d:cl (fun i:K (n+2)=>(b i,a i))=cl (fun i:K (n+1)=>(b i.castSucc,a i.castSucc))++[(b ⟨n+1,by omega⟩,a ⟨n+1,by omega⟩)]:=by
   rw[List.ofFn_succ',List.concat_eq_append];rfl
  rw[d,vp _ (by simp),jN (by omega)];rfl
lemma pm (m:Z)(g:1<=m)(f e d b:U):b8 (bw m (W,W)) f e d b=ch (m-1) (cX f e d b W W):=by have a:bw m (W,W)=cl (fun _:K m=>(W,W)):=(by apply ej (by simp) (by intros;simp));rw[a,jN g (fun _=>W) (fun _=>W)];exact mM (fun c=>if c=0 then f else e) d b m g
def gf (b:b7)(a:J bc)(m:Z):J (b7×b7×Z):=
 let c:=fb W a;let f:=fb V a
 if !c&&!f then
  let w:=fw a m;if w==0 then[]else[(b,b,w)]
 else if c&&!f then
  let e:=aC a m;[(aB (fun k h j i=>gQ e fun(g,_,w)=>(b8 g k h j i).c w),b,1)]
 else if !c&&f then
  let e:=aC a m;[(b,aB (fun k h j i=>gQ e fun(_,d,w)=>(b8 d k h j i).c w),1)]
 else(aC a m).map fun(g,d,w)=>
   (aB (b8 g),aB (b8 d),w)
lemma iD (u:J bc)(m:Z)(b:U)(g:fb b u=W):∀p∈aC u m,(if !b then p.1 else p.2.1)=bw m (W,W):=by induction u generalizing m with | nil=>{intro p e;cases m with | zero=>simp[aC,aC.go]at e;subst e;cases b<;>rfl | succ _=>simp[aC,aC.go]at e} | cons t n s=>{have f:fb b n=W:=(by unfold fb at g ⊢;simp only[wJ,fV]at g;exact g.2);cases t with | act z y v x=>{have h:(if !b then z||y else v||x)=W:=(by unfold fb at g;simp only[wJ,fV]at g;exact g.1);intro p e;cases m with | zero=>simp[aC,aC.go]at e | succ m'=>{simp only[aC,aC.go,e5,bW,↓ag,dL,dH]at e;rcases e with⟨⟨o,q,w⟩,c,rfl⟩;have a:=s m' f (o,q,w) c;cases b<;>(simp only[di,d8,aI,↓ag,fV]at h a ⊢;rw[h.1,h.2,a];rfl)}} | gap j l=>intro p e;unfold aC aC.go at e;by_cases r:l=0;{subst r;simp only[eO,↓ag]at e;by_cases i:m < j;{rw[aN i]at e;simp at e};{rw[aJ i,dH]at e;rcases e with⟨⟨o,q,w⟩,c,rfl⟩;have a:=s (m-j) f (o,q,w) c;cases b<;>simp only[di,d8,aI,↓ag]at a ⊢<;>rw[a,<-qi,show j+(m-j)=m by omega]}};{simp only[show(l==0)=W by simp[r],aI,↓ag]at e;by_cases i:m < j+l;{rw[aN i]at e;simp at e};{rw[aJ i,dZ]at e;rcases e with⟨d,A,c⟩;simp only[dy]at A;rw[dH]at c;rcases c with⟨⟨o,q,w⟩,k,rfl⟩;have a:=s (m-(j+l+d)) f (o,q,w) k;cases b<;>simp only[di,d8,aI,↓ag]at a ⊢<;>rw[a,<-qi,show j+l+d+(m-(j+l+d))=m by omega]}}}
lemma pC (h:J bc)(m:Z):Q (aC h m) (fun p=>p.2.2)=fw h m:=by induction h generalizing m with | nil=>cases m<;>simp[aC,aC.go,fw,fw.go,Q] | cons g i f=>{cases g with | act l n j k=>{cases m with | zero=>simp[aC,aC.go,fw,fw.go,Q] | succ m'=>simp only[aC,aC.go,fw,fw.go,e5,bW,↓ag,dL,dw];exact f m'} | gap c e=>unfold aC aC.go fw fw.go;by_cases b:e=0;{subst b;simp only[eO,↓ag];by_cases a:m < c;{rw[aN a,aN a];rfl};{rw[aJ a,aJ a,dw];exact f (m-c)}};{simp only[show(e==0)=W by simp[b],aI,↓ag];by_cases a:m < c+e;{rw[aN a,aN a];rfl};{rw[aJ a,aJ a,ly];apply bA;intro d _;rw[dw,fg];exact al _ (f (m-(c+e+d)))}}}
lemma rX (b m:Z)(S:1<=m)(p:J bc)(c:J (b7×b7×Z))(g j k d h e i l:U)(q:b6):let o:=aB (fun F E A B=>ch (m-1) (cX F E A B W W));b5 b (gf o p m) c g j k d h e i l q=b5 b ((aC p m).map fun(u,v,w)=>(aB (b8 u),aB (b8 v),w))
     c g j k d h e i l q:=by
 intro o;have n:aB (b8 (bw m (W,W)))=o:=(by congr 1;funext F E A B;exact pm m S F E A B);unfold gf;dsimp only;cases L:fb W p<;>cases R:fb V p
 . simp only[di,iY,↓ag];rw[fr,fr,dw]
   have y:(Q (aC p m) fun x=>Q c fun a=>x.2.2*a.2.2*b5 b [(aB (b8 x.1),aB (b8 x.2.1),1)] [(a.1,a.2.1,1)] g j k d h e i l q) =
     fw p m*Q c fun a=>
      a.2.2*b5 b [(o,o,1)] [(a.1,a.2.1,1)] g j k d h e i l q:=by
    have T:∀x∈aC p m,(Q c fun a=>x.2.2*a.2.2*b5 b [(aB (b8 x.1),aB (b8 x.2.1),1)] [(a.1,a.2.1,1)] g j k d h e i l q) =
      x.2.2*Q c fun a=>a.2.2*b5 b [(o,o,1)] [(a.1,a.2.1,1)] g j k d h e i l q:=by
     intro x N;have r:=iD p m W L x N;have t:=iD p m V R x N;simp only[di,d8,aI,↓ag]at r t;rw[r,t,n,<-fg];apply bA;intro a _;ring
    rw[bA _ _ _ T,lz,pC]
   rw[y];split_ifs with P;{simp only[bW]at P;rw[P,eB];rfl};{simp only[Q,aY,<-fg];apply bA;intro a _;ring}
 . simp only[di,d8,ji,iY,aI,↓ag];rw[l7 (fun f=>b5 b [(o,aB f,1)] c g j k d h e i l q) (sd b o c g j k d h e i l q) (fun z I=>s8 b o z I c g j k d h e i l q) (aC p m) (fun x=>x.2.2) (fun x=>b8 x.2.1)];rw[fr b ((aC p m).map _),dw];apply bA;rintro⟨u,v,w⟩ s;have r:=iD p m W L (u,v,w) s;simp only[di,↓ag]at r;rw[r,n,fr b [(o,aB (b8 v),1)]];simp only[Q,e7,aY,<-fg];apply bA;intro a _;ring
 . simp only[di,d8,kC,iY,aI,↓ag];rw[l7 (fun f=>b5 b [(aB f,o,1)] c g j k d h e i l q) (sb b o c g j k d h e i l q) (fun z I=>s7 b z I o c g j k d h e i l q) (aC p m) (fun x=>x.2.2) (fun x=>b8 x.1)];rw[fr b ((aC p m).map _),dw];apply bA;rintro⟨u,v,w⟩ s;have t:=iD p m V R (u,v,w) s;simp only[d8,aI,↓ag]at t;rw[t,n,fr b [(aB (b8 u),o,1)]];simp only[Q,e7,aY,<-fg];apply bA;intro a _;ring
 . simp only[d8,ji,kC,aI,↓ag]
lemma rY (b m:Z)(T:1<=m)(a:J (b7×b7×Z))(p:J bc)(k d e l h g j i:U)(q:b6):let o:=aB (fun B A F I=>ch (m-1) (cX B A F I W W));b5 b a (gf o p m) k d e l h g j i q=b5 b a ((aC p m).map fun(v,u,w)=>(aB (b8 v),aB (b8 u),w))
     k d e l h g j i q:=by
 intro o;have n:aB (b8 (bw m (W,W)))=o:=(by congr 1;funext B A F I;exact pm m T B A F I);unfold gf;dsimp only;cases S:fb W p<;>cases R:fb V p
 . simp only[di,iY,↓ag];rw[fr,fr]
   have z:(Q a fun c=>Q ((aC p m).map fun(v,u,w)=>(aB (b8 v),aB (b8 u),w)) fun y=>c.2.2*y.2.2*b5 b [(c.1,c.2.1,1)] [(y.1,y.2.1,1)] k d e l h g j i q)=Q a fun c=>c.2.2*fw p m*b5 b [(c.1,c.2.1,1)] [(o,o,1)] k d e l h g j i q:=by
    apply bA;intro c _;rw[dw]
    have h1:∀x∈aC p m,c.2.2*x.2.2*b5 b [(c.1,c.2.1,1)]
       [(aB (b8 x.1),aB (b8 x.2.1),1)] k d e l h g j i q =
      x.2.2*(c.2.2*b5 b [(c.1,c.2.1,1)] [(o,o,1)] k d e l h g j i q):=by
     intro x N;have t:=iD p m W S x N;have s:=iD p m V R x N;simp only[di,d8,aI,↓ag]at t s;rw[t,s,n];ring
    rw[bA _ _ _ h1,lz,pC];ring
   rw[z];split_ifs with P;{simp only[bW]at P;rw[P];simp only[e6,eB,Q,gp]};{simp only[Q,aY]}
 . simp only[di,d8,ji,iY,aI,↓ag];rw[l7 (fun f=>b5 b a [(o,aB f,1)] k d e l h g j i q) (sa b a o k d e l h g j i q) (fun E L=>rZ b a o E L k d e l h g j i q) (aC p m) (fun x=>x.2.2) (fun x=>b8 x.2.1)];rw[fr b a ((aC p m).map _),jR,dw];apply bA;rintro⟨v,u,w⟩ r;have t:=iD p m W S (v,u,w) r;simp only[di,↓ag]at t;rw[t,n,fr b a [(o,aB (b8 u),1)],<-fg];apply bA;intro c _;simp only[Q,mul_one,aY];ring
 . simp only[di,d8,kC,iY,aI,↓ag];rw[l7 (fun f=>b5 b a [(aB f,o,1)] k d e l h g j i q) (se b a o k d e l h g j i q) (fun E L=>s9 b a E L o k d e l h g j i q) (aC p m) (fun x=>x.2.2) (fun x=>b8 x.1)];rw[fr b a ((aC p m).map _),jR,dw];apply bA;rintro⟨v,u,w⟩ r;have s:=iD p m V R (v,u,w) r;simp only[d8,aI,↓ag]at s;rw[s,n,fr b a [(aB (b8 v),o,1)],<-fg];apply bA;intro c _;simp only[Q,mul_one,aY];ring
 . simp only[d8,ji,kC,aI,↓ag]
lemma R3.ext {x y:R3}(b:x.f=y.f)(a:x.d=y.d)(c:x.e=y.e):x=y:=by cases x;cases y;simp_all
def k6 (k c b:Z)(a:J R3):Prop:=a.length=c/\(∀r∈a,0 < r.c/\∀j:Z,b<=j->r.b j=W)/\(∀j:Z,j < b->∃r∈a,r.b j=V)/\(a.map R3.c).sum=k
lemma ra (h g:Z):(iz h g).Nodup:=by have e:([W,V]:J U).Nodup:=(by decide);unfold iz;refine gz.mpr ⟨fun j _=>gz.mpr ⟨fun i _=>?_,?_⟩,?_⟩;{refine List.Nodup.filterMap ?_ e;intro a b r f hb';dsimp only at f hb';split_ifs at f hb'<;>simp at f hb';rw[<-hb']at f;cases f;rfl};{exact e.imp_of_mem fun {a b} _ _ hne r c d=>(by simp only[fW]at c d;rcases c with⟨_,_,c⟩;rcases d with⟨_,_,d⟩;split_ifs at c d;simp at c d;rw[<-d]at c;cases c;exact hne rfl)};{exact e.imp_of_mem fun {a b} _ _ hne r c d=>(by simp only[dZ,fW]at c d;rcases c with⟨_,_,_,_,c⟩;rcases d with⟨_,_,_,_,d⟩;split_ifs at c d;simp at c d;rw[<-d]at c;cases c;exact hne rfl)}
lemma oT (f g:Z)(u:1<=f)(v:f<=3)(r:R3):r∈iz f g<->(0 < r.c/\r.c<=g/\∀j:Z,f<=j->r.b j=W):=by
 rcases r with⟨s,p,o⟩
 have m:(∀j:Z,f<=j->(R3.mk s p o).b j=W)<->((f<=1->p=W/\o=W)/\(f<=2->o=W)):=by
  constructor;{intro h;refine⟨fun k=>⟨h 1 (by omega),h 2 (by omega)⟩,fun i=>h 2 (by omega)⟩}
  . rintro⟨k,i⟩ j z
    match j with | 0=>omega | 1=>exact(k (by omega)).1 | 2=>exact i (by omega) | _+3=>rfl
 rw[m];unfold iz;have e:∀(P c:U)(a b:R3),(if P=V then(G:a9 R3)else if c=V then H a else G)=H b<->P=W/\c=V/\a=b:=(by intro P c a b;cases P<;>cases c<;>simp);simp only[dZ,fW,eL,lJ,or_false,e];constructor;{rintro⟨A,_,x,_,y,_,d,l,n⟩;simp only[R3.mk.injEq]at n;rcases n with⟨rfl,rfl,rfl⟩;simp only[fV,gW,d9,cq,cd]at d l;refine⟨by omega,by omega,fun k=>?_,fun i=>?_⟩;{rcases d.1 with h1'|q;{omega};{exact q}};{rcases d.2 with h2'|h2';{omega};{exact h2'}}};{rintro⟨w,t,k,i⟩;refine⟨s,by cases s<;>simp,p,by cases p<;>simp,o,by cases o<;>simp,?_,?_,rfl⟩;{simp only[fV,gW,d9];constructor;{by_cases h:f<=1;{right;simp[k h]};{left;exact h}};{by_cases h:f<=2;{right;exact i h};{left;exact h}}};{simp only[cq,cd];omega}}
lemma sI (k f e:Z):(fu k f e).Nodup:=by have w:∀(b s:Z)(i:R3)(a:J R3),(fu.go k (iz e (k-(f-1))) (R3.i e) b s i a).Nodup/\∀l∈fu.go k (iz e (k-(f-1))) (R3.i e) b s i a,∃c:J R3,c.length=b/\l=c++a:=(by intro b;induction b with | zero=>intro s i a;unfold fu.go;split_ifs;{exact⟨wK _,fun l j=>by simp at j;exact⟨[],rfl,by simpa using j⟩⟩};{exact⟨wM,fun _ h=>by simp at h⟩} | succ b q=>intro s i a;unfold fu.go;constructor;{refine gz.mpr ⟨?_,?_⟩;{intro r _;split_ifs;{exact(q (s+r.c) (i.j r) (r::a)).1};{exact wM}};{exact(ra e (k-(f-1))).imp_of_mem fun {r1 r2} _ _ hne l h1 h2=>(by dsimp only at h1 h2;split_ifs at h1 h2;{obtain⟨z,v,o⟩:=(q _ _ _).2 l h1;obtain⟨y,t,g⟩:=(q _ _ _).2 l h2;have n:z.length=y.length:=v.trans t.symm;have m:z++r1::a=y++r2::a:=o.symm.trans g;have x:=(List.append_inj m n).2;simp only[List.cons.injEq]at x;exact hne x.1};{simp at h2};{simp at h1};{simp at h1})}};{intro l j;rw[dZ]at j;rcases j with⟨r,_,d⟩;split_ifs at d;{obtain⟨p,A,u⟩:=(q _ _ _).2 l d;exact⟨p++[r],by simp[A],by simpa[eA]using u⟩};{simp at d}});exact(w f 0 ap []).1
lemma mC (k P A:Z)(_hk:1<=k)(d2:1<=P)(d1:P<=k)(b0:1<=A)(a7:A<=3)(m:J R3):m∈fu k P A<->k6 k P A m:=by
 have N:∀(a b:R3)(j:Z),(a.j b).b j=(a.b j||b.b j):=(by intro a b j;match j with | 0 | 1 | 2 | _+3=>rfl);have z:∀B:R3,(∀j:Z,A<=j->B.b j=W)->((B==R3.i A)=V<->∀j:Z,j < A->B.b j=V):=(by intro B q;rw[bW];constructor;{intro h j hj;subst h;match j with | 0 | 1 | 2=>simp[R3.i,R3.b,hj] | _+3=>omega};{intro h;rcases B with⟨x0,x1,x2⟩;have F:∀j:Z,j<3->(R3.mk x0 x1 x2).b j=(R3.i A).b j:=(by intro j hj;by_cases b1:j < A;{rw[h j b1];match j with | 0 | 1 | 2=>simp[R3.i,R3.b,b1] | _+3=>omega};{rw[q j (by omega)];match j with | 0 | 1 | 2=>simp[R3.i,R3.b];omega | _+3=>omega});exact R3.ext (F 0 (by omega)) (F 1 (by omega)) (F 2 (by omega))})
 have c1:∀(T s:Z)(B:R3)(p:J R3),s=(p.map R3.c).sum->(∀j:Z,B.b j=V<->∃r∈p,r.b j=V)->(∀r∈p,0 < r.c/\∀j:Z,A<=j->r.b j=W)->(m∈fu.go k (iz A (k-(P-1))) (R3.i A) T s B p<->∃d:J R3,m=d++p/\d.length=T/\(∀r∈d,0 < r.c/\r.c<=k-(P-1)/\∀j:Z,A<=j->r.b j=W)/\(∀j:Z,j < A->∃r∈m,r.b j=V)/\(m.map R3.c).sum=k):=by
  intro T;induction T with
  | zero=>{intro s B p hs q o;have E:∀j:Z,A<=j->B.b j=W:=(by intro j hj;cases hb:B.b j with | false=>rfl | true=>obtain⟨r,y,a8⟩:=(q j).mp hb;rw[(o r y).2 j hj]at a8;exact bC a8);unfold fu.go;split_ifs with a4;{simp only[cq,bW]at a4;have g:=(z B E).mp (by rw[bW];exact a4.2);simp only[lT];constructor;{intro c0;subst c0;exact⟨[],rfl,rfl,by simp,fun j hj=>(q j).mp (g j hj),by omega⟩};{rintro⟨d,c,e,_,_,_⟩;have a1:d=[]:=fU e;subst a1;simpa using c}};{simp only[lJ,false_iff];rintro⟨d,c,e,_,g,i⟩;have a1:d=[]:=fU e;subst a1;simp only[iq]at c;subst c;apply a4;simp only[cq,bW];exact⟨by omega,(bW).mp ((z B E).mpr fun j hj=>(q j).mpr (g j hj))⟩}}
  | succ R ih=>
   intro s B p hs q o
   have a0:∀r:R3,(0 < r.c/\r.c<=k-(P-1)/\∀j:Z,A<=j->r.b j=W)->(∀j:Z,(B.j r).b j=V<->∃u∈r::p,u.b j=V)/\(∀u∈r::p,0 < u.c/\∀j:Z,A<=j->u.b j=W):=fun r hr'=>
     ⟨fun j=>by
       rw[N,d7,q j];simp only[eL];exact⟨fun h=>h.elim (fun⟨u,n,S⟩=>⟨u,ak n,S⟩) (fun c2=>⟨r,ai rfl,c2⟩),fun⟨u,n,S⟩=>n.elim (fun he=>ak (he ▸ S)) (fun hu'=>ai ⟨u,hu',S⟩)⟩,
      fun u n=>(eL.mp n).elim (fun he=>he ▸ ⟨hr'.1,hr'.2.2⟩) (o u)⟩
   unfold fu.go;simp only[dZ];constructor
   . rintro⟨r,y,a5⟩;have hr':=(oT A (k-(P-1)) b0 a7 r).mp y;split_ifs at a5 with a6
     . have ⟨hcu',hcur'⟩:=a0 r hr'
       obtain⟨d,c,e,f,g,i⟩:=
        (ih (s+r.c) (B.j r) (r::p) (by simp[hs];omega) hcu' hcur').mp a5
       exact⟨d++[r],by simpa[eA]using c,by simp[e],fun u n=>by simp only[n8,lT]at n;exact n.elim (f u) (fun he=>he ▸ hr'),g,i⟩
     . simp at a5
   . rintro⟨d,c,e,f,g,i⟩;have a2:d≠[]:=(by intro h;subst h;simp at e);obtain⟨pref',r,rfl⟩:=l8 d a2;have hplen':pref'.length=R:=(by simp at e;omega);have hr':=f r (by simp);have a3:R<=(pref'.map R3.c).sum:=(by have h1:∀l:J R3,(∀u∈l,0 < u.c)->l.length<=(l.map R3.c).sum:=fun l=>(by induction l with | nil=>intro _;simp | cons u us c4=>intro hl;simp only[bx,cb,dx];have:=hl u cy;have:=c4 (fun v hv=>hl v (cx u hv));omega);rw[<-hplen'];exact h1 pref' (fun u n=>(f u (by simp[n])).1));have a6:s+r.c+R<=k:=(by rw[c]at i;simp only[eA,fQ,jX,ir,cb,dx]at i;omega);refine⟨r,(oT A (k-(P-1)) b0 a7 r).mpr hr',?_⟩;rw[aN a6];have ⟨hcu',hcur'⟩:=a0 r hr'
     exact(ih (s+r.c) (B.j r) (r::p) (by simp[hs];omega) hcu' hcur').mpr
       ⟨pref',by simpa[eA]using c,hplen',fun u n=>f u (by simp[n]),g,i⟩
 unfold fu;rw[c1 P 0 ap [] rfl (fun j=>by match j with | 0 | 1 | 2 | _+3=>simp[ap,R3.b]) (by simp)];unfold k6;constructor;{rintro⟨d,c,L,f,g,i⟩;simp only[gV]at c;subst c;exact⟨L,fun r y=>⟨(f r y).1,(f r y).2.2⟩,g,i⟩};{rintro⟨L,c,g,i⟩;have I:∀r∈m,r.c<=k-(P-1):=(by intro r y;have b3:∀l:J R3,(∀u∈l,0 < u.c)->∀u∈l,u.c+(l.length-1)<=(l.map R3.c).sum:=(by intro l;induction l with | nil=>intro _ u n;simp at n | cons x xs c3=>{intro hl u n;have b2:xs.length<=(xs.map R3.c).sum:=(by have h1:∀t:J R3,(∀v∈t,0 < v.c)->t.length<=(t.map R3.c).sum:=(by intro t;induction t with | nil=>intro _;simp | cons v vs b4=>intro ht;simp only[bx,cb,dx];have:=ht v cy;have:=b4 (fun w hw=>ht w (cx v hw));omega);exact h1 xs (fun v hv=>hl v (cx x hv)));simp only[eL]at n;simp only[bx,cb,dx];rcases n with rfl|n;{omega};{have hx:=hl x cy;have h2:=c3 (fun v hv=>hl v (cx x hv)) u n;have a2:xs≠[]:=(by intro h;subst h;simp at n);have d0:0 < xs.length:=wE a2;omega}});have:=b3 m (fun u n=>(c u n).1) r y;omega);exact⟨m,by simp,L,fun r y=>⟨(c r y).1,I r y,(c r y).2⟩,g,i⟩}
lemma oh (n:Z):(fn n).Nodup:=by induction n with | zero=>exact wK _ | succ n d=>{unfold fn;dsimp only;rw[List.nodup_append];refine⟨d.map (fun _ _ h=>List.cons.inj h |>.2),d.map (fun _ _ h=>List.cons.inj h |>.2),?_⟩;intro a c b e;simp only[dH]at c e;rcases c with⟨_,_,rfl⟩;rcases e with⟨_,_,rfl⟩;simp}
lemma jc (n:Z)(l:J U):l∈fn n<->l.length=n:=by induction n generalizing l with | zero=>cases l<;>simp[fn] | succ n a=>{cases l with | nil=>simp[fn] | cons b c=>unfold fn;dsimp only;simp only[n8,dH,List.cons.injEq,bx];cases b<;>simp[a]}
lemma oq:∀(d a:Z)(g:J U),g.length=a+1->(aj d a g).length=a+g.count V
 | _,0,[b],_=>by cases b<;>rfl | _,0,[],h=>by simp at h | _,0,_::_::_,h=>by simp at h
 | d,a+1,b::c,h=>by
  have e:c.length=a+1:=by simp at h;omega
  cases b<;>simp[aj,oq (d+1) a c e]<;>omega
 | _,_+1,[],h=>by simp at h
lemma fp (a:Z)(g:J U)(h:g.length=a+1):(D a g).length=a+g.count V:=oq 0 a g h
lemma ov:∀(c d a:Z)(g:J U),(aj c a g).map (fX (·+d))=aj (c+d) a g
 | _,_,0,[]=>rfl | _,_,0,b::_=>by cases b<;>rfl | _,_,_+1,[]=>rfl
 | c,d,a+1,b::e=>by
  cases b<;>simp only[aj,aI,↓ag,cb,lW,iu,ov (c+1) d a e,show c+1+d=c+d+1 by omega]
lemma ou:∀(c a:Z)(g:J U),g.length=a+1->(aj c a g).reverse.map (fX (fun x=>c+(c+a-1)-x))=aj c a g.reverse:=by
 intro c a;induction a generalizing c with
 | zero=>{intro g v;rcases g with _|⟨b,_|_⟩<;>simp at v ⊢;cases b<;>rfl}
 | succ a E=>
  intro g v;rcases g with _|⟨b,d⟩;{simp at v}
  . have z:d.length=a+1:=(by simp at v;omega);have i:∀(o n:Z)(f:J U)(x:Z),H x∈aj o n f->o<=x/\x < o+n:=(by intro o n;induction n generalizing o with | zero=>{intro f x j;cases f with | nil=>simp[aj]at j | cons b _=>cases b<;>simp[aj]at j} | succ n r=>{intro f x j;cases f with | nil=>simp[aj]at j | cons b gs'=>cases b<;>simp only[aj,aI,↓ag,eL,Option.some.injEq]at j;{rcases j with rfl|j;{omega};{have:=r (o+1) gs' x j;omega}};{rcases j with h|rfl|j;{cases h};{omega};{have:=r (o+1) gs' x j;omega}}});have k:∀(o n:Z)(f:J U)(e:U),f.length=n+1->aj o (n+1) (f++[e])=aj o n f++[H (o+n)]++(if e then[G]else[]):=(by intro o n;induction n generalizing o with | zero=>{intro f e m;rcases f with _|⟨w,_|_⟩<;>simp at m;cases w<;>cases e<;>rfl} | succ n r=>{intro f e m;rcases f with _|⟨w,gs'⟩;{simp at m};{have hgs':gs'.length=n+1:=(by simp at m;omega);cases w<;>simp only[ei,aj,aI,↓ag,r (o+1) gs' e hgs',show o+1+n=o+(n+1)by omega]}});rw[nm,k c a d.reverse b (by simp[z])]
    have y:(aj (c+1) a d).reverse.map (fX (fun x=>c+(c+(a+1)-1)-x))=aj c a d.reverse:=by
     have B:=E (c+1) d z;have t:=ov c 1 a d.reverse;rw[<-t]at B;have q:∀l:J (a9 Z),(∀x,H x∈l->c+1<=x/\x < c+1+a)->l.map (fX (fun x=>c+(c+(a+1)-1)-x))=(l.map (fX (fun x=>c+1+(c+1+a-1)-x))).map (fX (· - 1)):=(by intro l A;induction l with | nil=>rfl | cons u F s=>simp only[cb];congr 1;{cases u with | none=>rfl | some x=>have j:=A x cy;simp only[iu];congr 1;omega};{exact s (fun x j=>A x (cx u j))});rw[q _ (fun x j=>i (c+1) a d x (qj.mp j)),B,gX];have p:∀l:J (a9 Z),l.map (fX (· - 1) ∘ fX (·+1))=l:=(by intro l;induction l with | nil=>rfl | cons u F s=>cases u<;>simp only[cb,iX,lW,iu,dL,s]);exact p _
    cases b<;>simp only[aj,nm,jX,cb,dN,lW,iu,↓ag,aI,gV,y,eA,ei,iq,show c+(c+(a+1)-1)-c=c+a by omega]
lemma bp.ext {x y:bp}(c:x.d=y.d)(e:x.b=y.b)(d:x.f=y.f)(a:x.e=y.e)(b:x.c=y.c):x=y:=by cases x;cases y;simp_all
def aH (a:bp)(r c:Z):U:=
 match(D a.d a.e).getD r G,(D a.b a.c).getD c G with
 | some b,some d=>(a.f.getD b ap).b d | _,_=>W
def bO (a:bp)(r c:Z):U:=let R:=(D a.d a.e).length;let C:=(D a.b a.c).length;let v:=aH a r c;(0 < r&&aH a (r-1) c==v)||(r+1 < R&&aH a (r+1) c==v)||(0 < c&&aH a r (c-1)==v)||(c+1 < C&&aH a r (c+1)==v)
def fz (a:bp):U:=
 let R:=(D a.d a.e).length;let C:=(D a.b a.c).length
 2<=R&&2<=C&&(bu R).all fun r=>
  (bu C).all fun c=>
   !(0 < r&&r+1 < R&&0 < c&&c+1 < C)||bO a r c
def ct (a:J (a9 (U×U×U×U))):J bc:=co 0 0 a
def km:a9 (U×U×U×U)->a9 (U×U×U×U)
 | none=>G | some (d,a,c,b)=>H (c,b,d,a)
lemma rA (a:J (a9 (U×U×U×U))):ct (a.map km)=(ct a).map mU:=by have h:∀b c l,co b c (l.map km)=(co b c l).map mU:=(by intro b c l;induction l generalizing b c with | nil=>unfold co;split_ifs<;>rfl | cons x j d=>{cases x with | none=>exact d b (c+1) | some p=>{rcases p with⟨g,i,e,f⟩;cases g<;>cases i<;>cases e<;>cases f<;>simp only[cb,km,co,d]<;>(try split_ifs<;>rfl)}});exact h 0 0 a
def cP:a9 (U×U×U×U)->U
 | none=>V | some (false,false,false,false)=>V | some _=>W
lemma jx (g e:J (a9 (U×U×U×U)))(k:∀x∈g,cP x=V)(i h:Z):co i h (g++e)=co (i+g.count (H (W,W,W,W))) (h+g.count G) e:=by induction g generalizing i h with | nil=>simp | cons x o l=>{have m:=k x cy;have j:=fun y n=>k y (cx x n);cases x with | none=>simp only[ei,co,l j i (h+1),nn];have f:(G==H (W,W,W,W))=W:=rfl;simp only[f,eO,↓ag];congr 1;omega | some p=>{rcases p with⟨a,b,c,d⟩;cases a<;>cases b<;>cases c<;>cases d<;>simp[cP]at m;simp only[ei,co,l j (i+1) h,nn];have f:(H (W,W,W,W)==G)=W:=rfl;simp only[f,eO,↓ag];congr 1;omega}}
lemma rz (l g:J (a9 (U×U×U×U)))(n j k m:U)(o:cP (H (n,j,k,m))=W)(r:∀x∈g,cP x=V)(e f:Z):co e f (l++H (n,j,k,m)::g)=co e f l++[bc.act n j k m]++(if g.count (H (W,W,W,W))>0||g.count G>0 then[bc.gap (g.count (H (W,W,W,W))) (g.count G)]else[]):=by
 have h:∀u t,co u t (H (n,j,k,m)::g)=(if u>0||t>0 then[bc.gap u t]else[])++[bc.act n j k m]++(if g.count (H (W,W,W,W))>0||g.count G>0 then[bc.gap (g.count (H (W,W,W,W))) (g.count G)]else[]):=by
  intro u t
  have i:co 0 0 g=if g.count (H (W,W,W,W))>0||g.count G>0 then
    [bc.gap (g.count (H (W,W,W,W))) (g.count G)]else[]:=by
   have:=jx g [] r 0 0;simpa only[gV,fE,co]using this
  cases n<;>cases j<;>cases k<;>cases m<;>simp[cP]at o<;>(simp only[co,i];split_ifs<;>rfl)
 induction l generalizing e f with | nil=>simpa only[iq,co]using h e f | cons x s q=>{cases x with | none=>exact q e (f+1) | some p=>{rcases p with⟨a,b,c,d⟩;cases a<;>cases b<;>cases c<;>cases d<;>simp only[ei,co,q]<;>(try split_ifs<;>simp)}}
lemma rB (e:J (a9 (U×U×U×U))):ct e.reverse=(ct e).reverse:=by
 have c:∀n,∀l:J (a9 (U×U×U×U)),l.length<=n->ct l.reverse=(ct l).reverse:=by
  intro n;induction n with
  | zero=>intro l A;cases l with | nil=>rfl | cons _ _=>simp at A
  | succ n N=>
   intro l A;by_cases a:∀x∈l,cP x=V;{unfold ct;have F:=jx l [] a 0 0;have L:=jx l.reverse [] (fun x b=>a x (qj.mp b)) 0 0;simp only[gV,fE,jn]at F L;rw[F,L];unfold co;split_ifs<;>rfl}
   . push Not at a;have d:∀w:J (a9 (U×U×U×U)),(∃x∈w,cP x≠V)->∃g x r,w=g++x::r/\(∀u∈g,cP u=V)/\cP x=W:=(by intro w;induction w with | nil=>rintro⟨_,h,_⟩;simp at h | cons y I E=>{intro i;cases B:cP y with | false=>exact⟨[],y,I,rfl,by simp,B⟩ | true=>have hex':∃x∈I,cP x≠V:=(by rcases i with⟨x,b,v⟩;simp only[eL]at b;rcases b with rfl|b;exact absurd B v;exact⟨x,b,v⟩);obtain⟨g,x,r,rfl,z,b⟩:=E hex';exact⟨y::g,x,r,rfl,fun u s=>by simp at s;rcases s with rfl|s;exact B;exact z u s,b⟩});obtain⟨g,x,r,rfl,z,b⟩:=d l a;cases x with
     | none=>simp[cP]at b
     | some p=>
      rcases p with⟨q,f,k,m⟩;have j:r.length<=n:=(by simp at A;omega);have t:(g++H (q,f,k,m)::r).reverse=r.reverse++H (q,f,k,m)::g.reverse:=(by simp[wN,nm]);rw[t];unfold ct;rw[rz r.reverse g.reverse q f k m b (fun u s=>z u (qj.mp s)) 0 0];rw[jx g (H (q,f,k,m)::r) z 0 0];simp only[fE,jn]
      have o:co (g.count (H (W,W,W,W))) (g.count G) (H (q,f,k,m)::r)=(if g.count (H (W,W,W,W))>0||g.count G>0 then[bc.gap (g.count (H (W,W,W,W))) (g.count G)]else[]) ++
        [bc.act q f k m]++co 0 0 r:=by
       cases q<;>cases f<;>cases k<;>cases m<;>simp[cP]at b<;>(simp only[co];split_ifs<;>rfl)
      rw[o,<-ct,<-ct,N r j];split_ifs<;>simp[eA]
 exact c e.length e c8
def bG (a:bp):J (a9 (U×U×U×U)):=
 let b:=D a.d a.e;let R:=b.length;let C:=(D a.b a.c).length
 (bu R).map fun r=>
  match b.getD r G with
  | none=>G
  | some _=>H (aH a r 0,0 < r&&r+1 < R&&!bO a r 0,aH a r (C-1),0 < r&&r+1 < R&&!bO a r (C-1))
def bj (a:bp):J (a9 (U×U×U×U)):=
 let R:=(D a.d a.e).length;let b:=D a.b a.c;let C:=b.length
 (bu C).map fun c=>
  match b.getD c G with
  | none=>G
  | some _=>H (aH a 0 c,0 < c&&c+1 < C&&!bO a 0 c,aH a (R-1) c,0 < c&&c+1 < C&&!bO a (R-1) c)
def bz (a:bp):bm:=let R:=(D a.d a.e).length;let C:=(D a.b a.c).length;⟨ct (bG a),ct (bj a),aH a 0 0,!bO a 0 0,aH a 0 (C-1),!bO a 0 (C-1),aH a (R-1) 0,!bO a (R-1) 0,aH a (R-1) (C-1),!bO a (R-1) (C-1)⟩
def eF (k:Z):J bp:=
 (bu k).flatMap fun d=>
  let e:=d+1
  (bu k).flatMap fun b=>
   let c:=b+1
   (fu k e c).flatMap fun a=>
    (fn (e+1)).flatMap fun h=>
     (fn (c+1)).filterMap fun g=>
      let f:bp:=⟨e,c,a,h,g⟩;if fz f then H f else G
def ay (a:J (a9 Z))(b:J Z):J (a9 Z):=(a.zip b).flatMap fun(o,L)=>bw L o
def bF (a:J (a9 Z))(m:Z):Type:=
 {ls:J Z // ls.length=a.length/\ls.sum=m/\∀i (hi:i < a.length),match a[i]'hi with
  | none=>1<=ls.getD i 0
  | some _=>ls.getD i 0=1}
lemma bF.b {a:J (a9 Z)}{m:Z}(c:bF a m)(i:Z)(b:i < c.1.length):1<=c.1[i]'b:=by have hi':i < a.length:=(by rw[<-c.2.1];exact b);have d:=c.2.2.2 i hi';have e:c.1.getD i 0=c.1[i]'b:=(by simp[aD,b]);rw[e]at d;cases h:a[i]'hi'<;>simp[h]at d<;>omega
lemma bF.c {b:J (a9 Z)}{m:Z}(a:bF b m)(i:Z)(f:i < b.length)(x:Z)(g:b[i]'f=H x):a.1[i]'(by rw[a.2.1];exact f)=1:=by have c:=a.2.2.2 i f;rw[g]at c;have e:i < a.1.length:=(by rw[a.2.1];exact f);have d:a.1.getD i 0=a.1[i]'e:=(by simp[aD,e]);rw[<-d];exact c
lemma mm (b:J (a9 Z))(a:J Z)(h:a.length=b.length):(ay b a).length=a.sum:=by
 induction b generalizing a with
 | nil=>cases a with | nil=>rfl | cons _ _=>simp at h
 | cons o d c=>{cases a with | nil=>simp at h | cons L ls'=>simp only[ay,fi,dM,dt,cz,dx];rw[<-ay,c ls' (by simp at h;omega)]}
lemma sv (b:J (a9 Z))(a:J Z)(h:a.length=b.length):(ay b a).reverse=ay b.reverse a.reverse:=by
 induction b generalizing a with
 | nil=>cases a with | nil=>rfl | cons _ _=>simp at h
 | cons o c d=>{cases a with | nil=>simp at h | cons L ls'=>have h':ls'.length=c.length:=(by simp at h;omega);simp only[ay,fi,dM,wN,List.reverse_replicate,nm];rw[<-ay,d ls' h'];unfold ay;rw[List.zip_append (by simp[h']),qk];simp}
lemma su (a:J (a9 Z))(b:J Z)(f:Z->Z):(ay a b).map (fX f)=ay (a.map (fX f)) b:=by induction a generalizing b with | nil=>simp[ay] | cons o d c=>{cases b with | nil=>simp[ay] | cons L ls'=>simp only[ay,cb,fi,dM,jX,List.map_replicate];rw[<-ay,c ls'];rfl}
lemma fJ (d:J (a9 Z))(b:J Z)(a:b.length=d.length)(c:∀i (g:i < b.length),1<=b[i]'g):∀i (_hi:i < b.sum),∃p,p < d.length/\(b.take p).sum<=i/\i<(b.take (p+1)).sum/\(ay d b).getD i G=d.getD p G:=by
 induction d generalizing b with
 | nil=>intro i g;cases b with | nil=>simp at g | cons _ _=>simp at a
 | cons o j l=>{cases b with | nil=>simp at a | cons L ls'=>intro i g;have q:1<=L:=c 0 (by simp);have hlen':ls'.length=j.length:=(by simp at a;omega);have hpos':∀k (h:k < ls'.length),1<=ls'[k]'h:=fun k h=>c (k+1) (by simp;omega);simp only[dx]at g;by_cases e:i < L;{refine⟨0,by simp,by simp,by simp[e],?_⟩;simp only[ay,fi,dM,aD];rw[lS (by simp[e]),ql,aN e];rfl};{obtain⟨p',hp',m,n,f⟩:=l ls' hlen' hpos' (i-L) (by omega);refine⟨p'+1,by simp;omega,by simp;omega,by simp;omega,?_⟩;simp only[ay,fi,dM,aD];rw[kA (by simp;omega),cz,<-aD,<-ay,f];rfl}}
lemma i5 (c:J (a9 Z))(d:J Z)(b:d.length=c.length)(p:Z)(f:p < c.length)(e:Z)(a:e < d[p]'(by omega)):(ay c d).getD ((d.take p).sum+e) G=c.getD p G:=by induction c generalizing d p with | nil=>simp at f | cons o g h=>{cases d with | nil=>simp at b | cons L ls'=>{cases p with | zero=>simp only[wO,ku,fE,ay,fi,dM,aD];have hoff':e < L:=(by simpa using a);rw[lS (by simp[hoff']),ql,aN hoff'];simp | succ p'=>have hlen':ls'.length=g.length:=(by simp at b;omega);have hp':p' < g.length:=(by simp at f;omega);have hoff':e < ls'[p']'(by omega):=(by simpa using a);simp only[qm,dx,ay,fi,dM,aD,qn];rw[kA (by simp),cz,wP];rw[<-aD,<-ay,h ls' hlen' p' hp' hoff'];simp}}
lemma gi (a:J Z)(c:∀i (e:i < a.length),1<=a[i]'e){p q:Z}(d:p < q)(h:q<=a.length):(a.take p).sum<(a.take q).sum:=by have g:(a.take p).sum+a[p]'(by omega)=(a.take (p+1)).sum:=(by rw[no,bb (by omega),np,ir,lV]);have k:(a.take (p+1)).sum<=(a.take q).sum:=(by have b:a.take q=a.take (p+1)++(a.drop (p+1)).take (q-(p+1)):=(by have:=List.take_add (l:=a) (i:=p+1) (j:=q-(p+1));rw[show p+1+(q-(p+1))=q by omega]at this;exact this);rw[b,ir];omega);have f:=c p (by omega);omega
def bq (a:bp)(b c:J Z){m:Z}:aM m:=
 let e:=ay (D a.d a.e) b;let f:=ay (D a.b a.c) c
 fun i j=>
  match e.getD i.1 G,f.getD j.1 G with
  | some d,some g=>(a.f.getD d ap).b g
  | _,_=>W
lemma oL {m:Z}(c:2<=m)(C:aM m)(i j:K m)(a:∀d:K m,C i d=W):aV C i j=V:=by unfold aV;rw[dj];by_cases b:j.1=0;{refine⟨i,⟨1,by omega⟩,ai ⟨rfl,ai (by dsimp only;omega)⟩,by rw[a,a]⟩};{refine⟨i,⟨j.1-1,by omega⟩,ai ⟨rfl,ak (by dsimp only;omega)⟩,by rw[a,a]⟩}
lemma sN {m:Z}(c:2<=m)(C:aM m)(i j:K m)(a:∀d:K m,C d j=W):aV C i j=V:=by unfold aV;rw[dj];by_cases b:i.1=0;{refine⟨⟨1,by omega⟩,j,ak ⟨rfl,ai (by dsimp only;omega)⟩,by rw[a,a]⟩};{refine⟨⟨i.1-1,by omega⟩,j,ak ⟨rfl,ak (by dsimp only;omega)⟩,by rw[a,a]⟩}
lemma mP (a:bp)(e:2<=(D a.b a.c).length)(r c:Z)(f:c<(D a.b a.c).length)(b:(D a.d a.e).getD r G=G):bO a r c=V:=by
 have d:∀g,aH a r g=W:=fun g=>by unfold aH;rw[b]
 unfold bO;simp only[d,eO,ng,d7,cd];omega
lemma mO (a:bp)(e:2<=(D a.d a.e).length)(r c:Z)(f:r<(D a.d a.e).length)(b:(D a.b a.c).getD c G=G):bO a r c=V:=by have d:∀g,aH a g c=W:=fun g=>(by unfold aH;rw[b];cases(D a.d a.e).getD g G<;>rfl);unfold bO;simp only[d,eO,ng,d7,cd];omega
lemma oX (l:bp){m:Z}(hm:2<=m)(c3:2<=(D l.d l.e).length)(c4:2<=(D l.b l.c).length)(c:bF (D l.d l.e) m)(e:bF (D l.b l.c) m):let C:=bq l c.1 e.1 (m:=m);∀(i j:K m)(p q:Z),p<(D l.d l.e).length->q<(D l.b l.c).length->(c.1.take p).sum<=i.1->i.1<(c.1.take (p+1)).sum->(e.1.take q).sum<=j.1->j.1<(e.1.take (q+1)).sum->C i j=aH l p q/\aV C i j=bO l p q:=by
 intro C i j p q hp hq e2 e1 d4 d3;have c2:∀k (L:k < c.1.length),1<=c.1[k]'L:=c.b;have d0:∀k (L:k < e.1.length),1<=e.1[k]'L:=e.b;have b:∀(d:J Z)(k:Z)(L:k < d.length),(d.take (k+1)).sum=(d.take k).sum+d[k]'L:=by intro d k L;rw[no,bb L,np,ir,lV]
 have a6:(ay (D l.d l.e) c.1).getD i.1 G=(D l.d l.e).getD p G:=by
  have h1:=i5 (D l.d l.e) c.1 c.2.1 p hp (i.1-(c.1.take p).sum) (by
   have:=b c.1 p (by rw[c.2.1];exact hp);omega)
  rw[show(c.1.take p).sum+(i.1-(c.1.take p).sum)=i.1 by omega]at h1;exact h1
 have a4:(ay (D l.b l.c) e.1).getD j.1 G=(D l.b l.c).getD q G:=by
  have h1:=i5 (D l.b l.c) e.1 e.2.1 q hq (j.1-(e.1.take q).sum) (by
   have:=b e.1 q (by rw[e.2.1];exact hq);omega)
  rw[show(e.1.take q).sum+(j.1-(e.1.take q).sum)=j.1 by omega]at h1;exact h1
 have u:C i j=aH l p q:=(by simp only[C,bq,aH,a6,a4]);refine⟨u,?_⟩;cases z:(D l.d l.e).getD p G with
 | none=>rw[mP l c4 p q hq z];exact oL hm C i j (fun j'=>by simp only[C,bq,a6,z])
 | some ri=>
  cases x:(D l.b l.c).getD q G with
  | none=>
   rw[mO l c3 p q hp x]
   exact sN hm C i j (fun i'=>by
    simp only[C,bq,a4,x];cases(ay (D l.d l.e) c.1).getD i'.1 G<;>rfl)
  | some ci=>
   have a0:c.1[p]'(by rw[c.2.1];exact hp)=1:=
    c.c p hp ri (by rw[aD,bb hp,bg]at z;exact z)
   have a2:e.1[q]'(by rw[e.2.1];exact hq)=1:=
    e.c q hq ci (by rw[aD,bb hq,bg]at x;exact x)
   have y:i.1=(c.1.take p).sum:=(by have:=b c.1 p (by rw[c.2.1];exact hp);omega);have w:j.1=(e.1.take q).sum:=(by have:=b e.1 q (by rw[e.2.1];exact hq);omega);have S:∀(g:J (a9 Z))(d:bF g m)(k a:Z),a < g.length->k=(d.1.take a).sum->(0 < k<->0 < a):=fun g d k a n L=>(by constructor;{intro h;by_contra h0;have h0':a=0:=(by omega);subst h0';simp at L;omega};{intro h0;rw[L];have:=gi d.1 d.b h0 (by rw[d.2.1];omega);simp at this;omega});have N:∀(g:J (a9 Z))(d:bF g m)(k a:Z)(n:a < g.length),k=(d.1.take a).sum->d.1[a]'(by rw[d.2.1];exact n)=1->(k+1 < m<->a+1 < g.length):=fun g d k a n L a7=>(by have o:(d.1.take (a+1)).sum=k+1:=(by rw[b d.1 a (by rw[d.2.1];exact n),L,a7]);constructor;{intro h;by_contra d2;have f:a+1=d.1.length:=(by rw[d.2.1];omega);rw[f,gB,d.2.2.1]at o;omega};{intro a5;have:=gi d.1 d.b (show a+1 < d.1.length by rw[d.2.1];exact a5) c8;rw[gB,d.2.2.1,o]at this;exact this});have t:∀(g:J (a9 Z))(d:bF g m)(k a:Z),a < g.length->0 < a->k=(d.1.take a).sum->(ay g d.1).getD (k-1) G=g.getD (a-1) G:=fun g d k a n h0 L=>(by have I:=b d.1 (a-1) (by rw[d.2.1];omega);rw[show a-1+1=a by omega]at I;have d1:=d.b (a-1) (by rw[d.2.1];omega);have f:=i5 g d.1 d.2.1 (a-1) (by omega) (d.1[a-1]'(by rw[d.2.1];omega)-1) (by omega);rwa[show(d.1.take (a-1)).sum+(d.1[a-1]'(by rw[d.2.1];omega)-1)=k-1 by omega]at f);have s:∀(g:J (a9 Z))(d:bF g m)(k a:Z)(n:a < g.length),a+1 < g.length->k=(d.1.take a).sum->d.1[a]'(by rw[d.2.1];exact n)=1->(ay g d.1).getD (k+1) G=g.getD (a+1) G:=fun g d k a n T L a7=>(by have o:(d.1.take (a+1)).sum=k+1:=(by rw[b d.1 a (by rw[d.2.1];exact n),L,a7]);have d1:=d.b (a+1) (by rw[d.2.1];exact T);have f:=i5 g d.1 d.2.1 (a+1) T 0 (by omega);rwa[o,jk]at f);have c0:=S _ c i.1 p hp y;have b3:=S _ e j.1 q hq w;have b4:=N _ c i.1 p hp y a0;have c1:=N _ e j.1 q hq w a2;have b2:∀(h1:0 < i.1)(T:0 < p),C ⟨i.1-1,by omega⟩ j=aH l (p-1) q:=fun _ T=>(by simp only[C,bq,aH,t _ c i.1 p hp T y,a4]);have b1:∀(h1:i.1+1 < m)(T:p+1<(D l.d l.e).length),C ⟨i.1+1,h1⟩ j=aH l (p+1) q:=fun _ T=>(by simp only[C,bq,aH,s _ c i.1 p hp T y a0,a4]);have a5:∀(h1:0 < j.1)(T:0 < q),C i ⟨j.1-1,by omega⟩=aH l p (q-1):=fun _ T=>(by simp only[C,bq,aH,a6,t _ e j.1 q hq T w]);have b0:∀(h1:j.1+1 < m)(T:q+1<(D l.b l.c).length),C i ⟨j.1+1,h1⟩=aH l p (q+1):=fun _ T=>(by simp only[C,bq,aH,a6,s _ e j.1 q hq T w a2]);apply k2.mpr;unfold aV bO;simp only[dj,d7,cq,bW];constructor;{rintro⟨i',j',a8,f⟩;rw[u]at f;rcases a8 with⟨rfl,hj'|hj'⟩|⟨rfl,hi'|hi'⟩;{have v:j.1+1 < m:=(by omega);have B:=c1.mp v;have a3:j'=⟨j.1+1,v⟩:=M hj'.symm;rw[a3,b0 v B]at f;exact ak ⟨B,f⟩};{have P:0 < j.1:=(by omega);have F:=b3.mp P;have a3:j'=⟨j.1-1,by omega⟩:=M (by dsimp;omega);rw[a3,a5 P F]at f;exact ai (ak ⟨F,f⟩)};{have r:i.1+1 < m:=(by omega);have E:=b4.mp r;have a1:i'=⟨i.1+1,r⟩:=M hi'.symm;rw[a1,b1 r E]at f;exact ai (ai (ak ⟨E,f⟩))};{have R:0 < i.1:=(by omega);have A:=c0.mp R;have a1:i'=⟨i.1-1,by omega⟩:=M (by dsimp;omega);rw[a1,b2 R A]at f;exact ai (ai (ai ⟨A,f⟩))}};{rintro(((⟨A,f⟩|⟨E,f⟩)|⟨F,f⟩)|⟨B,f⟩);{have R:=c0.mpr A;exact⟨⟨i.1-1,by omega⟩,j,ak ⟨rfl,ak (by dsimp;omega)⟩,by rw[b2 R A,u,f]⟩};{have r:=b4.mpr E;exact⟨⟨i.1+1,r⟩,j,ak ⟨rfl,ai rfl⟩,by rw[b1 r E,u,f]⟩};{have P:=b3.mpr F;exact⟨i,⟨j.1-1,by omega⟩,ai ⟨rfl,ak (by dsimp;omega)⟩,by rw[a5 P F,u,f]⟩};{have v:=c1.mpr B;exact⟨i,⟨j.1+1,v⟩,ai ⟨rfl,ai rfl⟩,by rw[b0 v B,u,f]⟩}}
def bo (a:U):J (a9 (U×U×U×U))->J Z->J (U×U)
 | [],_=>[] | _,[]=>[] | none::b,L::c=>bw L (W,W)++bo a b c | some (f,g,d,e)::b,_::c=>(if !a then(f,g)else(d,e))::bo a b c
def aK:J (a9 (U×U×U×U))->Z->J (J Z)
 | [],0=>[[]] | [],_+1=>[] | some _::a,m=>if m==0 then[]else(aK a (m-1)).map (1::·)
 | none::a,m=>
  if m==0 then[]else
   (bu m).flatMap fun d=>(aK a (m-(d+1))).map ((d+1)::·)
lemma rQ (a:J (a9 (U×U×U×U)))(m:Z):(aK a m).Nodup:=by induction a generalizing m with | nil=>cases m<;>simp[aK] | cons x e c=>{cases x with | some _=>{cases m with | zero=>simp[aK] | succ m'=>simp only[aK,e5,bW,↓ag,dL];exact(c m').map (fun _ _ h=>(List.cons.inj h).2)} | none=>{cases m with | zero=>simp[aK] | succ m'=>simp only[aK,e5,bW,↓ag];refine gz.mpr ⟨fun d _=>(c _).map (fun _ _ h=>(List.cons.inj h).2),?_⟩;exact List.nodup_range.imp_of_mem fun {d1 d2} _ _ hne l h1 h2=>(by simp only[dH]at h1 h2;rcases h1 with⟨_,_,rfl⟩;rcases h2 with⟨_,_,b⟩;simp only[List.cons.injEq]at b;omega)}}
lemma mB (f:J (a9 (U×U×U×U)))(m:Z)(e:J Z):e∈aK f m<->(e.length=f.length/\e.sum=m/\∀i (k:i < f.length),match f[i]'k with
      | none=>1<=e.getD i 0
      | some _=>e.getD i 0=1):=by
 induction f generalizing m e with
 | nil=>cases m<;>cases e<;>simp[aK]
 | cons x q n=>
  cases x with
  | some v=>
   cases m with
   | zero=>{simp only[aK,eO,↓ag,lJ,false_iff];rintro⟨b,c,a⟩;cases e with | nil=>simp at b | cons L ls'=>have g:=a 0 (by simp);simp only[cI,dz]at g;simp at c;omega}
   | succ m'=>
    simp only[aK,e5,bW,↓ag,dL,dH];constructor;{rintro⟨ls',hls',rfl⟩;obtain⟨p,o,j⟩:=(n m' ls').mp hls';refine⟨by simp[p],by simp[o];omega,fun i k=>?_⟩;cases i with | zero=>rfl | succ i'=>simpa only[cp,cS]using j i' (by simp at k;omega)}
    . rintro⟨b,c,a⟩;cases e with
      | nil=>simp at b
      | cons L ls'=>
       have g:=a 0 (by simp);simp only[cI,dz]at g;subst g
       refine⟨ls',(n m' ls').mpr ⟨by simp at b;omega,by simp at c;omega,fun i' hi'=>by
         have h:=a (i'+1) (by simp;omega);simp only[cp,cS]at h;exact h⟩,rfl⟩
  | none=>
   cases m with
   | zero=>{simp only[aK,eO,↓ag,lJ,false_iff];rintro⟨b,c,a⟩;cases e with | nil=>simp at b | cons L ls'=>have g:=a 0 (by simp);simp only[cI,dz]at g;simp at c;omega}
   | succ m'=>
    simp only[aK,e5,bW,↓ag,dZ,dy,dH];constructor;{rintro⟨d,r,ls',hls',rfl⟩;obtain⟨p,o,j⟩:=(n (m'+1-(d+1)) ls').mp hls';refine⟨by simp[p],by simp[o];omega,fun i k=>?_⟩;cases i with | zero=>simp | succ i'=>simpa only[cp,cS]using j i' (by simp at k;omega)}
    . rintro⟨b,c,a⟩;cases e with
      | nil=>simp at b
      | cons L ls'=>
       have g:=a 0 (by simp);simp only[cI,dz]at g
       refine⟨L-1,by simp at c;omega,ls',(n (m'+1-(L-1+1)) ls').mpr
        ⟨by simp at b;omega,by simp at c;omega,fun i' hi'=>by
          have h:=a (i'+1) (by simp;omega);simp only[cp,cS]at h;exact h⟩,
        by congr 1;omega⟩
lemma kb (g:J (a9 (U×U×U×U)))(A:∀x∈g,cP x=V)(L:Z):(aK g L).length=let h:=g.count (H (W,W,W,W))
   let e:=g.count G
   if e=0 then(if L=h then 1 else 0)
   else if L < h+e then 0 else cC (L-h - 1) (e-1):=by
 have n:∀{α β:Type}(l:J α)(f:α->J β),(l.flatMap f).length=Q l (fun x=>(f x).length):=(by intro α β l f;induction l with | nil=>rfl | cons x v u=>simp[dM,Q,u]);induction g generalizing L with
 | nil=>cases L<;>simp[aK]
 | cons x v u=>
  have E:=A x cy;have s:=fun y P=>A y (cx x P);cases x with
  | some p=>{rcases p with⟨a,b,c,d⟩;cases a<;>cases b<;>cases c<;>cases d<;>simp[cP]at E;have o:(H (W,W,W,W)==G)=W:=rfl;simp only[nn,eO,o,↓ag,aI];cases L with | zero=>{simp only[aK,eO,↓ag,lI];split_ifs<;>first|rfl|(exfalso;omega)} | succ L'=>{simp only[aK,e5,bW,↓ag,dL,cs,u s L'];split_ifs<;>first|rfl|(exfalso;omega)|(congr 1;omega)}}
  | none=>
   have o:(G==H (W,W,W,W))=W:=rfl;simp only[nn,eO,o,↓ag,aI];cases L with
   | zero=>simp[aK]
   | succ L'=>
    simp only[aK,e5,bW,↓ag,n,cs];set h:=v.count (H (W,W,W,W));set e:=v.count G
    have m:Q (bu (L'+1)) (fun d=>(aK v (L'+1-(d+1))).length)=∑d∈be (L'+1),if e=0 then(if L'-d=h then 1 else 0)
        else if L'-d < h+e then 0 else cC (L'-d - h-1) (e-1):=by
      rw[ie,l9];apply ao rfl;intro d _;rw[show L'+1-(d+1)=L'-d by omega,u s (L'-d)]
    rw[m];simp only[jk,dL]
    clear_value h e
    by_cases t:L'+1 < h+(e+1);{rw[aN t];apply aX;intro d q;simp only[d6]at q;split_ifs<;>omega}
    . rw[aJ t];cases e with
      | zero=>simp only[↓ag,pU];rw[kz (L'-h)];{rw[aN (by omega)]};{intro d q hne';simp only[d6]at q;rw[aJ (by omega)]};{intro w;exact absurd (d6.mpr (by omega)) w}
      | succ fl'=>
       simp only[e5,↓ag,dL]
       have F:(∑d∈be (L'+1),if L'-d < h+(fl'+1)then 0 else cC (L'-d - h-1) fl')=∑d∈be (L'+1-h - (fl'+1)),cC (L'-d - h-1) fl':=by
        conv_lhs=>rw[show L'+1=(L'+1-h - (fl'+1))+(h+(fl'+1))by omega,im]
        have r:∑x∈be (h+(fl'+1)),(if L'-(L'+1-h - (fl'+1)+x) < h+(fl'+1)then 0 else cC (L'-(L'+1-h - (fl'+1)+x)-h - 1) fl')=0:=(by apply aX;intro x _;rw[aN (by omega)]);rw[r,aY];apply ao rfl;intro d q;simp only[d6]at q;rw[aJ (by omega)]
       rw[F];have i:=vZ fl' (L'-h - fl'-1);have j:fl'+(L'-h - fl'-1)+1=L'+1-h - 1:=(by omega);rw[j]at i;rw[<-i];rw[show L'-h - fl'-1+1=L'+1-h - (fl'+1)by omega];refine fC (fun d _=>L'-h - fl'-1 - d) (fun d q=>by simp only[d6]at q ⊢;omega) (fun a B b N I=>by simp only[d6]at B N;omega) (fun k z=>⟨L'-h - fl'-1 - k,by simp only[d6]at z ⊢;omega,by simp only[d6]at z;omega⟩) (fun d q=>by simp only[d6]at q;congr 1;omega)
lemma kW (g:J (a9 (U×U×U×U)))(k:∀x∈g,cP x=V)(f:U)(h:J Z)(L:Z)(e:h∈aK g L):bo f g h=bw L (W,W):=by induction g generalizing h L with | nil=>{cases L with | zero=>simp[aK]at e;subst e;rfl | succ _=>simp[aK]at e} | cons x n j=>{have l:=k x cy;have i:=fun y m=>k y (cx x m);cases x with | some p=>{rcases p with⟨a,b,c,d⟩;cases a<;>cases b<;>cases c<;>cases d<;>simp[cP]at l;cases L with | zero=>simp[aK]at e | succ L'=>{simp only[aK,e5,bW,↓ag,dL,dH]at e;rcases e with⟨ls',hls',rfl⟩;simp only[bo,j i ls' L' hls'];cases f<;>rfl}} | none=>{cases L with | zero=>simp[aK]at e | succ L'=>{simp only[aK,e5,bW,↓ag,dZ,dy,dH]at e;rcases e with⟨d,o,ls',hls',rfl⟩;simp only[bo,j i ls' _ hls',<-qi];congr 1;omega}}}
lemma pA (a6:J (a9 (U×U×U×U)))(m:Z)(F:J (U×U)->J (U×U)->Z):Q (aK a6 m) (fun ls=>F (bo W a6 ls) (bo V a6 ls))=Q (aC (ct a6) m) (fun(pL,pR,w)=>w*F pL pR):=by
 have c:=@dw;have t:=@ly;have f:=@vS;have a2:=@fg;have e:=@bA
 have T:∀(a b:J (a9 (U×U×U×U)))(n:Z)(s:J Z->Z),Q (aK (a++b) n) s=Q (bu (n+1)) fun k=>
      Q (aK a k) fun B=>
        Q (aK b (n-k)) fun P=>s (B++P):=by
  intro a b;induction a with
  | nil=>{intro n s;cases n with | zero=>simp[qo,aK,Q] | succ n'=>rw[iq,nq,Q,c];have hz:Q (bu (n'+1)) (fun x=>Q (aK [] (x+1)) (fun B=>Q (aK b (n'+1-(x+1))) fun P=>s (B++P)))=0:=(by have:∀x∈bu (n'+1),Q (aK [] (x+1)) (fun B=>Q (aK b (n'+1-(x+1))) fun P=>s (B++P))=0:=(by intro x _;rfl);rw[e _ _ (fun _=>0) this,f,e6]);rw[hz];simp only[aK,iW,Q,iq,aY]}
  | cons x xs ih=>
   intro n s;cases x with
   | some v=>
     cases n with
     | zero=>simp[qo,aK,Q]
     | succ n'=>
      simp only[ei,aK,e5,bW,↓ag,dL,c];rw[ih n' (fun l=>s (1::l))]
      conv_rhs=>rw[nq,Q,c]
      simp only[↓ag,Q,eN];apply e;intro x _;simp only[e5,↓ag,show x.succ-1=x by omega,wQ,c,ei]
   | none=>
     cases n with
     | zero=>simp[qo,aK,Q]
     | succ n'=>
      simp only[ei,aK,e5,bW,↓ag,t,c]
      have a8:(Q (bu (n'+1)) fun d=>Q (aK (xs++b) (n'+1-(d+1))) fun l=>s ((d+1)::l))=Q (bu (n'+1)) fun d=>
            Q (bu (n'-d+1)) fun k=>
             Q (aK xs k) fun B=>
              Q (aK b (n'-d - k)) fun P=>s ((d+1)::(B++P)):=by
        apply e;intro d _;rw[show n'+1-(d+1)=n'-d by omega,ih (n'-d)]
      have d2:∀(N:Z)(g:Z->Z->Z),Q (bu (N+1)) (fun d=>Q (bu (N-d+1)) (fun k=>g d k))=Q (bu (N+1)) (fun r=>Q (bu (r+1)) (fun d=>g d (r-d))):=by
        intro N g;simp only[ie,l9];induction N with
        | zero=>simp
        | succ N e3=>
          conv_lhs=>rw[fS]
          conv_rhs=>rw[fS]
          have e4:(∑d∈be (N+1),∑k∈be (N+1-d+1),g d k)=(∑d∈be (N+1),∑k∈be (N-d+1),g d k)+∑d∈be (N+1),g d (N+1-d):=(by rw[<-iP];apply ao rfl;intro d hd;simp only[d6]at hd;rw[show N+1-d+1=(N-d+1)+1 by omega,fS];congr 1;congr 1;omega);rw[e4,e3,fh,eN,Finset.sum_range_one,add_assoc]
          conv_rhs=>rw[fS (fun d=>g d (N+1-d)) (N+1),fh]
      rw[a8,d2]
      conv_rhs=>rw[nq,Q,c]
      simp only[↓ag,Q,eN];apply e;intro r hr;simp only[dy]at hr;simp only[e5,↓ag,wQ,t,c];apply e;intro d hd;simp only[dy]at hd;rw[show n'-d - (r-d)=n'-r by omega];apply e;intro B _;apply e;intro P _;simp
 have A:∀a4 (a b:J (a9 (U×U×U×U)))(B P:J Z),B.length=a.length->bo a4 (a++b) (B++P)=bo a4 a B++bo a4 b P:=by
  intro a4 a b;induction a with
  | nil=>intro B P hl;cases B with | nil=>rfl | cons _ _=>simp at hl
  | cons x xs ih=>
   intro B P hl;cases B with
   | nil=>simp at hl
   | cons L ls'=>
     have hl':ls'.length=xs.length:=(by simp at hl;omega);cases x with
     | none=>simp only[ei,bo,ih ls' P hl',eA]
     | some p=>rcases p with⟨_,_,_,_⟩;simp only[ei,bo,ih ls' P hl',ei]
 have b0:∀N,∀r:J (a9 (U×U×U×U)),r.length<=N->∀n (F':J (U×U)->J (U×U)->Z),Q (aK r n) (fun ls=>F' (bo W r ls) (bo V r ls))=Q (aC (ct r) n) (fun(pL,pR,w)=>w*F' pL pR):=by
  intro N;induction N with
  | zero=>{intro r hr n F';cases r with | nil=>cases n<;>simp[aK,ct,co,aC,aC.go,bo,Q] | cons _ _=>simp at hr}
  | succ N ih=>
   intro r hr n F';by_cases R:∀x∈r,cP x=V
   . unfold ct;rw[show r=r++[]from (gV r).symm,jx r [] R 0 0];simp only[gV,fE,co];have a8:Q (aK r n) (fun ls=>F' (bo W r ls) (bo V r ls))=(aK r n).length*F' (bw n (W,W)) (bw n (W,W)):=(by rw[e _ _ (fun _=>F' (bw n (W,W)) (bw n (W,W))) (fun ls d0=>by rw[kW r R W ls n d0,kW r R V ls n d0]),f]);rw[a8,kb r R n];dsimp only;set o:=r.count (H (W,W,W,W));set z:=r.count G
     clear_value o z
     by_cases h0:o=0/\z=0;{rcases h0 with⟨a0,j⟩;simp only[a0,j,lU,wR,↓ag];cases n<;>simp[aC,aC.go,Q]};{have a7:(decide (o>0)||decide (z>0))=V:=(by simp only[d7,cd];omega);rw[aN a7];unfold aC aC.go;by_cases j:z=0;{simp only[j,eO,↓ag];by_cases E:n < o;{rw[aN E,aJ (by omega)];simp[Q]};{rw[aJ E];by_cases c3:n=o;{subst c3;simp[aC.go,Q]};{rw[aJ c3,show n-o=(n-o - 1)+1 by omega];simp[aC.go,Q]}}};{simp only[j,show(z==0)=W by simp[j],aI,↓ag];by_cases E:n < o+z;{rw[aN E,aN E];simp[Q]};{rw[aJ E,aJ E,t];rw[nk,ie,jX,ir];have d1:∀(h:Z->(J (U×U)×J (U×U)×Z)->(J (U×U)×J (U×U)×Z))(g:J (U×U)×J (U×U)×Z->Z),((bu (n-(o+z))).map fun d=>Q ((aC.go [] (n-(o+z+d))).map (h d)) g)=(bu (n-(o+z))).map fun _=>0:=(by intro h g;apply kD;intro d hd;simp only[dy]at hd;rw[show n-(o+z+d)=(n-(o+z)-1 - d)+1 by omega];rfl);rw[d1,List.map_const',List.sum_replicate,smul_zero,eN];simp only[cb,dN,dx,ku,aY];rw[show o+z+(n-(o+z))=n by omega,fh];simp[aC.go,Q]}}}
   . push Not at R;have b3:∀xs:J (a9 (U×U×U×U)),(∃x∈xs,cP x≠V)->∃g x i,xs=g++x::i/\(∀u∈g,cP u=V)/\cP x=W:=(by intro xs;induction xs with | nil=>rintro⟨_,h,_⟩;simp at h | cons y ys d4=>{intro c0;cases hy:cP y with | false=>exact⟨[],y,ys,rfl,by simp,hy⟩ | true=>have hex':∃x∈ys,cP x≠V:=(by rcases c0 with⟨x,hx,I⟩;simp only[eL]at hx;rcases hx with rfl|hx;exact absurd hy I;exact⟨x,hx,I⟩);obtain⟨g,x,i,rfl,hg,hx⟩:=d4 hex';exact⟨y::g,x,i,rfl,fun u hu=>by simp at hu;rcases hu with rfl|hu;exact hy;exact hg u hu,hx⟩});obtain⟨g,x,i,rfl,hg,hx⟩:=b3 r R;cases x with
     | none=>simp[cP]at hx
     | some p=>
      rcases p with⟨vL,rL,vR,rR⟩;have a5:i.length<=N:=by simp at hr;omega
      have c4:ct (g++H (vL,rL,vR,rR)::i)=(if g.count (H (W,W,W,W))>0||g.count G>0 then[bc.gap (g.count (H (W,W,W,W))) (g.count G)]else[]) ++
          bc.act vL rL vR rR::ct i:=by
        unfold ct;rw[jx g (H (vL,rL,vR,rR)::i) hg 0 0,fE,fE];cases vL<;>cases rL<;>cases vR<;>cases rR<;>simp[cP]at hx<;>(simp only[co];split_ifs<;>rfl)
      rw[c4,T g (H (vL,rL,vR,rR)::i) n]
      have S:∀k,Q (aK g k) (fun B=>Q (aK (H (vL,rL,vR,rR)::i) (n-k)) fun P=>F' (bo W (g++H (vL,rL,vR,rR)::i) (B++P)) (bo V (g++H (vL,rL,vR,rR)::i) (B++P))) =
          (aK g k).length*if n-k=0 then 0 else
            Q (aC (ct i) (n-k - 1)) fun(pL,pR,w)=>
             w*F' (bw k (W,W)++(vL,rL)::pL) (bw k (W,W)++(vR,rR)::pR):=by
        intro k
        have h1:∀B∈aK g k,(Q (aK (H (vL,rL,vR,rR)::i) (n-k)) fun P=>F' (bo W (g++H (vL,rL,vR,rR)::i) (B++P)) (bo V (g++H (vL,rL,vR,rR)::i) (B++P))) =
            if n-k=0 then 0 else
            Q (aC (ct i) (n-k - 1)) fun(pL,pR,w)=>
             w*F' (bw k (W,W)++(vL,rL)::pL) (bw k (W,W)++(vR,rR)::pR):=by
          intro B c1;have a1:=((mB g k B).mp c1).1;have e1:=kW g hg W B k c1;have d3:=kW g hg V B k c1;by_cases b1:n-k=0;{rw[aN b1,b1];simp[aK,Q]};{rw[aJ b1];have I:(n-k==0)=W:=(by simp[b1]);simp only[aK,I,aI,↓ag,c];rw[<-ih i a5 (n-k - 1) (fun pL pR=>F' (bw k (W,W)++(vL,rL)::pL) (bw k (W,W)++(vR,rR)::pR))];apply e;intro P _;rw[A W g _ B (1::P) a1,A V g _ B (1::P) a1,e1,d3];rfl}
        rw[e _ _ _ h1,f]
      rw[e _ _ _ (fun k _=>S k)];set o:=g.count (H (W,W,W,W));set z:=g.count G;by_cases h0:o=0/\z=0
      . rcases h0 with⟨a0,j⟩;simp only[a0,j,lU,wR,decide_false,aI,↓ag,iq];rw[nq,Q,c];have c2:∀(s:Z->Z),Q (bu n) (fun x=>(aK g (x+1)).length*s x)=0:=(by intro s;have hz:∀x∈bu n,(aK g (x+1)).length=0:=(by intro x _;rw[kb g hg (x+1)];simp[o,z,a0,j]);rw[e _ _ (fun _=>0) (fun x hx=>by rw[hz x hx,eB]),f,e6]);rw[c2,aY,kb g hg 0];simp only[o,z,a0,j,↓ag,iW,e7,wS,iq]
        conv_rhs=>unfold aC aC.go
        cases n with | zero=>simp[Q] | succ n'=>have I:(n'+1==0)=W:=rfl;simp only[e5,↓ag,dL,I,aI,c];rfl
      . have a7:(decide (o>0)||decide (z>0))=V:=(by simp only[d7,cd];omega);rw[aN a7,fQ]
        conv_rhs=>unfold aC aC.go
        by_cases j:z=0
        . simp only[j,eO,↓ag];have q:∀k,(aK g k).length=if k=o then 1 else 0:=(by intro k;rw[kb g hg k];simp[o,z,j]);by_cases E:n < o;{rw[aN E];rw[e _ _ (fun _=>0) (fun k hk=>by simp at hk;rw[q k,aJ (by omega),eB]),f,e6];rfl}
          . rw[aJ E]
            have b4:Q (bu (n+1)) (fun k=>(aK g k).length*if n-k=0 then 0 else Q (aC (ct i) (n-k - 1)) fun(pL,pR,w)=>w*F' (bw k (W,W)++(vL,rL)::pL) (bw k (W,W)++(vR,rR)::pR)) =
              if n-o=0 then 0 else Q (aC (ct i) (n-o - 1)) fun(pL,pR,w)=>
               w*F' (bw o (W,W)++(vL,rL)::pL) (bw o (W,W)++(vR,rR)::pR):=by
             rw[ie,l9,kz o];{rw[q o,aN rfl,e7]};{intro k _ I;rw[q k,aJ I,eB]};{intro e2;exact absurd (d6.mpr (by omega)) e2}
            rw[b4];by_cases b2:n-o=0;{rw[aN b2,b2];simp[aC.go,Q]};{rw[aJ b2];have I:(n-o==0)=W:=(by simp[b2]);simp only[aC.go,I,aI,↓ag,c];rfl}
        . simp only[show(z==0)=W by simp[j],aI,↓ag];have q:∀k,(aK g k).length=if k < o+z then 0 else cC (k-o - 1) (z-1):=(by intro k;rw[kb g hg k];simp[o,z,j]);by_cases E:n < o+z;{rw[aN E];rw[e _ _ (fun _=>0) (fun k hk=>by simp at hk;rw[q k,aN (by omega),eB]),f,e6];rfl};{rw[aJ E,t];rw[show n+1=(o+z)+(n-(o+z)+1)by omega,List.range_add];rw[ko,e (bu (o+z)) _ (fun _=>0) (fun k hk=>by simp at hk;rw[q k,aN hk,eB]),f,e6,eN,c];apply e;intro d hd;simp only[dy]at hd;rw[q (o+z+d),aJ (by omega),c];by_cases a3:n-(o+z+d)=0;{rw[aN a3,a3];simp[aC.go,Q]};{rw[aJ a3];have I:(n-(o+z+d)==0)=W:=(by simp[a3]);simp only[aC.go,I,aI,↓ag,c];rw[<-a2];apply e;rintro⟨pL,pR,w⟩ _;ring}}
 exact b0 a6.length a6 c8 m F
lemma vj (b:J (a9 Z))(a:J (a9 (U×U×U×U)))(m:Z)(d:a.length=b.length)(_hnone:∀i (f:i < b.length),a[i]'(by omega)=G<->b[i]'f=G)(F:J Z->Z):(∑c:{c:J Z // c∈aK a m},F c.1)=Q (aK a m) F:=by rw[ie,<-lP _ (rQ a m)];refine fC (fun x _=>x.1) (fun x _=>jj.mpr x.2) (fun _ _ _ _ h=>b9 h) (fun x e=>⟨⟨x,jj.mp e⟩,aU _,rfl⟩) (fun _ _=>rfl)
open Classical in
noncomputable local instance instFintypeRawSrcExp (a:J (a9 Z)) (m:Z):ae (bF a m):=by
 let f:J (a9 (U×U×U×U)):=
  a.map fun o=>match o with | none=>G | some _=>H (W,W,W,W)
 have c:∀b:J Z,(b.length=a.length/\b.sum=m/\∀i (g:i < a.length),match a[i]'g with | none=>1<=b.getD i 0 | some _=>b.getD i 0=1)<->b∈aK f m:=by intro b;rw[mB];simp only[f,cs];refine⟨fun⟨j,e,d⟩=>⟨j,e,fun i g=>?_⟩,fun⟨j,e,d⟩=>⟨j,e,fun i g=>?_⟩⟩;{simp only[du];have h:=d i g;cases k:a[i]'g<;>simpa[k]using h};{have h:=d i g;simp only[du]at h;cases k:a[i]'g<;>simpa[k]using h}
 exact jW {b:J Z // b∈aK f m}
  {
   toFun:=fun⟨b,h⟩=>⟨b,(c b).mpr h⟩
   invFun:=fun⟨b,h⟩=>⟨b,(c b).mp h⟩
   left_inv:=fun⟨_,_⟩=>rfl
   right_inv:=fun⟨_,_⟩=>rfl }
lemma pF (a:J (a9 Z))(d:J (a9 (U×U×U×U)))(m:Z)(l:d.length=a.length)(f:∀i (c:i < a.length),d[i]'(by omega)=G<->a[i]'c=G)(F:J Z->Z):(∑b:bF a m,F b.1)=Q (aK d m) F:=by
 have j:∀b:J Z,(b.length=a.length/\b.sum=m/\∀i (c:i < a.length),match a[i]'c with | none=>1<=b.getD i 0 | some _=>b.getD i 0=1)<->b∈aK d m:=(by intro b;rw[mB];refine⟨fun⟨p,g,k⟩=>⟨by omega,g,fun i c=>?_⟩,fun⟨p,g,k⟩=>⟨by omega,g,fun i c=>?_⟩⟩;{have hi':i < a.length:=(by omega);have h:=k i hi';have o:=f i hi';cases n:d[i]'c with | none=>rw[o.mp n]at h;exact h | some _=>{cases q:a[i]'hi' with | none=>have:=o.mpr q;rw[n]at this;cases this | some _=>rw[q]at h;exact h}};{have hi':i < d.length:=(by omega);have h:=k i hi';have o:=f i c;cases q:a[i]'c with | none=>rw[o.mpr q]at h;exact h | some _=>{cases n:d[i]'hi' with | none=>have:=o.mp n;rw[q]at this;cases this | some _=>rw[n]at h;exact h}})
 let e:bF a m ≃ {b:J Z // b∈aK d m}:=
  {
   toFun:=fun⟨b,h⟩=>⟨b,(j b).mp h⟩
   invFun:=fun⟨b,h⟩=>⟨b,(j b).mpr h⟩
   left_inv:=fun⟨_,_⟩=>rfl
   right_inv:=fun⟨_,_⟩=>rfl }
 rw[gr e (fun b=>F b.1) (fun b=>F b.1) (fun _=>rfl)];exact vj a d m l f F
def de (k:Z)(a:bp):Prop:=1<=a.d/\a.d<=k/\1<=a.b/\a.b<=k/\k6 k a.d a.b a.f/\a.e.length=a.d+1/\a.c.length=a.b+1/\fz a=V
lemma r9 (k:Z):(eF k).Nodup:=by unfold eF;refine gz.mpr ⟨fun g _=>gz.mpr ⟨fun e _=>gz.mpr ⟨fun i _=>gz.mpr ⟨fun j _=>?_,?_⟩,?_⟩,?_⟩,?_⟩;{refine List.Nodup.filterMap ?_ (oh (e+1+1));intro a b s f h;dsimp only at f h;split_ifs at f h<;>simp at f h;rw[<-h]at f;cases f;rfl};{exact(oh (g+1+1)).imp_of_mem fun {a b} _ _ hne s c d=>(by simp only[fW]at c d;rcases c with⟨_,_,c⟩;rcases d with⟨_,_,d⟩;split_ifs at c d;simp at c d;rw[<-d]at c;cases c;exact hne rfl)};{exact(sI k (g+1) (e+1)).imp_of_mem fun {a b} _ _ hne s c d=>(by simp only[dZ,fW]at c d;rcases c with⟨_,_,_,_,c⟩;rcases d with⟨_,_,_,_,d⟩;split_ifs at c d;simp at c d;rw[<-d]at c;cases c;exact hne rfl)};{exact List.nodup_range.imp_of_mem fun {a b} _ _ hne s c d=>(by simp only[dZ,fW]at c d;rcases c with⟨_,_,_,_,_,_,c⟩;rcases d with⟨_,_,_,_,_,_,d⟩;split_ifs at c d;simp at c d;rw[<-d]at c;simp only[bp.mk.injEq]at c;omega)};{exact List.nodup_range.imp_of_mem fun {a b} _ _ hne s c d=>(by simp only[dZ,fW]at c d;rcases c with⟨_,_,_,_,_,_,_,_,c⟩;rcases d with⟨_,_,_,_,_,_,_,_,d⟩;split_ifs at c d;simp at c d;rw[<-d]at c;simp only[bp.mk.injEq]at c;omega)}
lemma jE (k:Z)(l:1<=k)(z:k<=3)(u:bp):u∈eF k<->de k u:=by
 unfold eF de;have d:∀(P:U)(a b:bp),(if P=V then H a else G)=H b<->P=V/\a=b:=(by intro P a b;cases P<;>simp);simp only[dZ,fW,dy,d];constructor;{rintro⟨r,x,q,y,c,g,t,h,s,j,i,v⟩;subst v;dsimp only;exact⟨by omega,by omega,by omega,by omega,(mC k (r+1) (q+1) l (by omega) (by omega) (by omega) (by omega) c).mp g,(jc (r+1+1) t).mp h,(jc (q+1+1) s).mp j,i⟩}
 . rintro⟨o,n,m,w,p,h,j,i⟩;rcases u with⟨e,f,c,t,s⟩;dsimp only at *
   refine⟨e-1,by omega,f-1,by omega,c,?_,t,?_,s,?_,?_,?_⟩;{rw[show e-1+1=e by omega,show f-1+1=f by omega];exact(mC k e f l o n m (by omega) c).mpr p};{rw[show e-1+1=e by omega];exact(jc (e+1) t).mpr h};{rw[show f-1+1=f by omega];exact(jc (f+1) s).mpr j};{simp only[show e-1+1=e by omega,show f-1+1=f by omega];exact i};{exact bp.ext (by dsimp only;omega) (by dsimp only;omega) rfl rfl rfl}
lemma dC:∀(e a:Z)(g:J U),g.length=a+1->(∀d,e<=d->d < e+a->∃! p,p<(aj e a g).length/\(aj e a g).getD p G=H d)/\(∀p,p<(aj e a g).length->∀d,(aj e a g).getD p G=H d->e<=d/\d < e+a):=by
 intro e a;induction a generalizing e with
 | zero=>{intro g m;rcases g with _|⟨b,_|_⟩<;>simp at m;refine⟨fun d o t=>by omega,fun p i d h=>?_⟩;cases b<;>simp[aj]at i h}
 | succ a s=>
  intro g m;rcases g with _|⟨b,k⟩;{simp at m}
  . have n:k.length=a+1:=(by simp at m;omega);obtain⟨l,f⟩:=s (e+1) k n;constructor
    . intro d o t;by_cases r:d=e
      . subst r;cases b with
        | false=>{refine⟨0,⟨by simp[aj],rfl⟩,fun p ⟨i,c⟩=>?_⟩;cases p with | zero=>rfl | succ p'=>simp only[aj,aI,↓ag,cS,bx]at i c;have:=f p' (by omega) d c;omega}
        | true=>
         refine⟨1,⟨by simp[aj],rfl⟩,fun p ⟨i,c⟩=>?_⟩
         match p with | 0=>simp[aj]at c | 1=>rfl | p'+2=>simp only[aj,↓ag,cS,bx]at i c;have:=f p' (by omega) d c;omega
      . obtain⟨p',⟨hp',hgp'⟩,j⟩:=l d (by omega) (by omega);cases b with
        | false=>{refine⟨p'+1,⟨by simp[aj];omega,by simpa[aj]using hgp'⟩,fun p ⟨i,c⟩=>?_⟩;cases p with | zero=>simp[aj]at c;omega | succ q=>simp only[aj,aI,↓ag,bx,cS]at i c;exact al Nat.succ (j q ⟨by omega,c⟩)}
        | true=>
         refine⟨p'+2,⟨by simp[aj];omega,by simpa[aj]using hgp'⟩,fun p ⟨i,c⟩=>?_⟩
         match p with
         | 0=>simp[aj]at c
         | 1=>simp[aj]at c;omega
         | q+2=>simp only[aj,↓ag,bx,cS]at i c;exact al (·+2) (j q ⟨by omega,c⟩)
    . intro p i d c;cases b with | false=>{cases p with | zero=>simp[aj]at c;omega | succ p'=>simp only[aj,aI,↓ag,bx,cS]at i c;have:=f p' (by omega) d c;omega} | true=>{match p with | 0=>simp[aj]at c | 1=>simp[aj]at c;omega | p'+2=>simp only[aj,↓ag,bx,cS]at i c;have:=f p' (by omega) d c;omega}
set_option maxHeartbeats 800000 in
lemma oW (k m:Z)(u2:1<=k)(v2:k<=3)(hm:2<=m)(b:bp)(b1:de k b)(f:bF (D b.d b.e) m)(e:bF (D b.b b.c) m):let C:=bq b f.1 e.1 (m:=m);let sg:=bz b;aS C=k/\fk C/\C ⟨0,by omega⟩ ⟨0,by omega⟩=sg.f/\(!aV C ⟨0,by omega⟩ ⟨0,by omega⟩)=sg.b/\C ⟨0,by omega⟩ ⟨m-1,by omega⟩=sg.g/\(!aV C ⟨0,by omega⟩ ⟨m-1,by omega⟩)=sg.c/\C ⟨m-1,by omega⟩ ⟨0,by omega⟩=sg.h/\(!aV C ⟨m-1,by omega⟩ ⟨0,by omega⟩)=sg.d/\C ⟨m-1,by omega⟩ ⟨m-1,by omega⟩=sg.j/\(!aV C ⟨m-1,by omega⟩ ⟨m-1,by omega⟩)=sg.e/\cl (fun i:K m=>(C i ⟨0,by omega⟩,dU hm C i))=bo W (bG b) f.1/\cl (fun i:K m=>(C i ⟨m-1,by omega⟩,dV hm C i))=bo V (bG b) f.1/\cl (fun j:K m=>(C ⟨0,by omega⟩ j,dW hm C j))=bo W (bj b) e.1/\cl (fun j:K m=>(C ⟨m-1,by omega⟩ j,dT hm C j))=bo V (bj b) e.1:=by
 intro C sg;have f1:=b1.2.2.2.2.2.2.2;unfold fz at f1;simp only[cq,cd,k3,dy,d7,gy,gW,d9]at f1;have g3:2<=(D b.d b.e).length:=f1.1.1;have g2:2<=(D b.b b.c).length:=f1.1.2;have a8:=f.b;have b2:=e.b;have c:∀(d:J Z)(p:Z)(l:p < d.length),(d.take (p+1)).sum=(d.take p).sum+d[p]'l:=fun d p l=>(by rw[no,bb l,np,ir,lV]);have t:=oX b hm g3 g2 f e;have f2:∀(s:J (a9 Z))(d:bF s m),2<=s.length->((d.1.take 0).sum<=0/\0<(d.1.take 1).sum)/\(∀p (l:p < s.length),p+1=s.length->m=(d.1.take p).sum+d.1[p]'(by rw[d.2.1];exact l))/\((d.1.take (s.length-1)).sum<=m-1/\m-1<(d.1.take (s.length-1+1)).sum):=(by intro s d h2;have z:=d.b;have h0:(d.1.take 0).sum<=0/\0<(d.1.take 1).sum:=(by have h1:=z 0 (by rw[d.2.1];omega);rw[c d.1 0 (by rw[d.2.1];omega)];simp;omega);have e3:∀p (l:p < s.length),p+1=s.length->m=(d.1.take p).sum+d.1[p]'(by rw[d.2.1];exact l):=fun p l e2=>(by have h2':=c d.1 p (by rw[d.2.1];exact l);have h3:(d.1.take (p+1)).sum=m:=(by rw[show p+1=d.1.length by rw[d.2.1];exact e2,gB];exact d.2.2.1);exact h3.symm.trans h2');have hL:(d.1.take (s.length-1)).sum<=m-1/\m-1<(d.1.take (s.length-1+1)).sum:=(by have h1:=z (s.length-1) (by rw[d.2.1];omega);have h2':=e3 (s.length-1) (by omega) (by omega);rw[show s.length-1+1=d.1.length by rw[d.2.1];omega,gB,d.2.2.1];omega);exact⟨h0,e3,hL⟩);obtain⟨d4,g1,c2⟩:=f2 _ f g3;obtain⟨d0,g0,d3⟩:=f2 _ e g2;have l0:=t ⟨0,by omega⟩ ⟨0,by omega⟩ 0 0 (by omega) (by omega) d4.1 d4.2 d0.1 d0.2;have h6:=t ⟨0,by omega⟩ ⟨m-1,by omega⟩ 0 ((D b.b b.c).length-1) (by omega) (by omega) d4.1 d4.2 d3.1 d3.2;have h8:=t ⟨m-1,by omega⟩ ⟨0,by omega⟩ ((D b.d b.e).length-1) 0 (by omega) (by omega) c2.1 c2.2 d0.1 d0.2;have h4:=t ⟨m-1,by omega⟩ ⟨m-1,by omega⟩ ((D b.d b.e).length-1) ((D b.b b.c).length-1) (by omega) (by omega) c2.1 c2.2 d3.1 d3.2
 have n1:aS C=k:=by
  obtain⟨t4,r3⟩:=dC 0 b.d b.e b1.2.2.2.2.2.1;obtain⟨s5,t3⟩:=dC 0 b.b b.c b1.2.2.2.2.2.2.1
  have a7:∀(a:Z)(g:J U)(d:bF (D a g) m),(∀x,0<=x->x<0+a->∃! idx,idx<(D a g).length/\(D a g).getD idx G=H x)->∀xi:K a,∃! i:K m,(ay (D a g) d.1).getD i.1 G=H xi.1:=by
    intro a g d hu xi;obtain⟨p,⟨l,q2⟩,t0⟩:=hu xi.1 (cw _) (by omega);have z:=d.b
    have n0:d.1[p]'(by rw[d.2.1];exact l)=1:=
     d.c p l xi.1 (by rwa[aD,bb l,bg]at q2)
    have p0:(d.1.take p).sum < m:=(by have:=gi d.1 z (show p < d.1.length by rw[d.2.1];exact l) c8;rw[gB,d.2.2.1]at this;exact this);refine⟨⟨(d.1.take p).sum,p0⟩,?_,fun i hi=>?_⟩;{have h1:=i5 (D a g) d.1 d.2.1 p l 0 (by omega);rw[jk]at h1;exact h1.trans q2};{obtain⟨p',hp',a0,a2,hv⟩:=fJ (D a g) d.1 d.2.1 z i.1 (by rw[d.2.2.1];exact i.2);rw[hi]at hv;have p1:p'=p:=t0 p' ⟨hp',hv.symm⟩;rw[p1]at a0 a2;have m4:=c d.1 p (by rw[d.2.1];exact l);exact M (by dsimp only;omega)}
  have d2:=a7 b.d b.e f t4;have c3:=a7 b.b b.c e s5;classical
  choose rIdx hrIdx hrIdxU using d2
  choose cIdx hcIdx hcIdxU using c3
  have d1:∀E:K b.d,∑j:K m,Y (C (rIdx E) j)=(b.f.getD E.1 ap).c:=by
    intro E
    have q0:(∑j:K m,Y (C (rIdx E) j))=∑ci:K b.b,Y ((b.f.getD E.1 ap).b ci.1):=by
     rw[<-gT (ex (jZ cIdx aW))]
     . rw[nj (fun x _ y _ h=>by
        have hx:=hcIdx x;rw[h,hcIdx y]at hx;exact M (Option.some.inj hx.symm))]
       apply ao rfl;intro ci _;simp only[C,bq,hrIdx E,hcIdx ci]
     . intro j _ e1;cases hv:(ay (D b.b b.c) e.1).getD j.1 G with | none=>simp only[C,bq,hrIdx E,hv];rfl | some ci=>exfalso;obtain⟨q',hq',_,_,p6⟩:=fJ (D b.b b.c) e.1 e.2.1 b2 j.1 (by rw[e.2.2.1];exact j.2);rw[hv]at p6;have c0:=(t3 q' hq' ci p6.symm).2;have e2:=hcIdxU ⟨ci,by omega⟩ j hv;exact e1 (kB.mpr ⟨⟨ci,by omega⟩,aU _,e2.symm⟩)
    rw[q0];have j1:=b1.2.2.2.2.1;have r2:(b.f.getD E.1 ap).c=∑j:K 3,Y ((b.f.getD E.1 ap).b j.1):=(by simp[R3.c,nr,R3.b]);rw[r2,gw (fun j=>Y ((b.f.getD E.1 ap).b j)),gw (fun j=>Y ((b.f.getD E.1 ap).b j))];have o:3=b.b+(3-b.b):=(by have:=b1.2.2.2.1;omega);rw[o,im];have p8:b.f.getD E.1 ap∈b.f:=(by have c0:E.1 < b.f.length:=(by rw[j1.1];exact E.2);simp only[aD,bb c0,bg];exact bK c0);have m1:∑x∈be (3-b.b),Y ((b.f.getD E.1 ap).b (b.b+x))=0:=(by apply aX;intro x _;rw[(j1.2.1 _ p8).2 (b.b+x) (by omega)];rfl);rw[m1,aY]
  unfold aS;rw[<-gT (ex (jZ rIdx aW))]
  . rw[nj (fun x _ y _ h=>by
     have hx:=hrIdx x;rw[h,hrIdx y]at hx;exact M (Option.some.inj hx.symm))]
    simp only[d1];have p5:(cl fun E:K b.d=>(b.f.getD E.1 ap).c)=b.f.map R3.c:=(by apply ej (by simp[b1.2.2.2.2.1.1]);intro i a6 p7;simp only[eM,du,aD,bb (by simpa using p7),bg]);rw[<-kv,p5,b1.2.2.2.2.1.2.2.2]
  . intro i _ e1;apply aX;intro j _;cases hv:(ay (D b.d b.e) f.1).getD i.1 G with | none=>simp only[C,bq,hv];rfl | some E=>exfalso;obtain⟨p',hp',_,_,r0⟩:=fJ (D b.d b.e) f.1 f.2.1 a8 i.1 (by rw[f.2.2.1];exact i.2);rw[hv]at r0;have c0:=(r3 p' hp' E r0.symm).2;have e2:=hrIdxU ⟨E,by omega⟩ i hv;exact e1 (kB.mpr ⟨⟨E,by omega⟩,aU _,e2.symm⟩)
 have p2:fk C:=by
  intro i j a6 p7 b3 v1;obtain⟨p,l,q1,j2,_⟩:=fJ (D b.d b.e) f.1 f.2.1 a8 i.1 (by rw[f.2.2.1];exact i.2);obtain⟨q,w,r1,h7,_⟩:=fJ (D b.b b.c) e.1 e.2.1 b2 j.1 (by rw[e.2.2.1];exact j.2);dsimp only[C];rw[(t i j p q l w q1 j2 r1 h7).2];cases h5:(D b.d b.e).getD p G with
  | none=>exact mP b g2 p q w h5
  | some _=>
    cases l2:(D b.b b.c).getD q G with
    | none=>exact mO b g3 p q l l2
    | some _=>
     have s4:f.1[p]'(by rw[f.2.1];exact l)=1:=
       f.c p l _ (by rwa[aD,bb l,bg]at h5)
     have t2:e.1[q]'(by rw[e.2.1];exact w)=1:=
       e.c q w _ (by rwa[aD,bb w,bg]at l2)
     have s1:0 < p:=(by by_contra h0;have m2:p=0:=(by omega);subst m2;have:=c f.1 0 (by rw[f.2.1];exact l);simp at this j2;omega);have s6:p+1<(D b.d b.e).length:=(by by_contra N;have:=g1 p l (by omega);omega);have s0:0 < q:=(by by_contra h0;have u1:q=0:=(by omega);subst u1;have:=c e.1 0 (by rw[e.2.1];exact w);simp at this h7;omega);have s2:q+1<(D b.b b.c).length:=(by by_contra N;have:=g0 q w (by omega);omega);have p4:=f1.2 p l q w;rcases p4 with (((h|h)|h)|h)|h<;>first|exact h|omega
 have v:∀n (u:J (a9 (U×U×U×U)))(d:J Z),d.length=u.length->(∀i (hi:i < u.length),match u[i]'hi with | none=>True | some _=>d.getD i 0=1)->(bo n u d).length=d.sum:=by
  intro n u;induction u with
  | nil=>intro d hl _;cases d with | nil=>rfl | cons _ _=>simp at hl
  | cons x xs ih=>
    intro d hl o;cases d with
    | nil=>simp at hl
    | cons L ls'=>
     have hl':ls'.length=xs.length:=by simp at hl;omega
     have hsp':∀i (hi:i < xs.length),match xs[i]'hi with | none=>True | some _=>ls'.getD i 0=1:=
       fun i hi=>by have h:=o (i+1) (by simp;omega);simp only[cp,cS]at h;exact h
     cases x with | none=>simp only[bo,dt,cz,dx,ih ls' hl' hsp'] | some p=>{rcases p with⟨_,_,_,_⟩;have h0:=o 0 (by simp);simp only[cI,dz]at h0;subst h0;simp only[bo,bx,dx,ih ls' hl' hsp'];omega}
 have a5:∀n (u:J (a9 (U×U×U×U)))(d:J Z)(hl:d.length=u.length)(o:∀i (hi:i < u.length),match u[i]'hi with | none=>1<=d.getD i 0 | some _=>d.getD i 0=1)(p:Z)(l:p < u.length)(P:Z)(r:P < d[p]'(by omega)),(bo n u d)[(d.take p).sum+P]'(by
     rw[v n u d hl (fun i hi=>by have:=o i hi;cases h:u[i]'hi<;>simp_all)];have m4:=c d p (by omega)
     have v0:(d.take (p+1)).sum<=d.sum:=by
       conv_rhs=>rw[<-lX (p+1) d]
       rw[ir];omega
     omega) =
    match u[p]'l with
    | none=>(W,W)
    | some (vL,rL,vR,rR)=>if !n then(vL,rL)else(vR,rR):=by
  intro n u;induction u with
  | nil=>intro _ _ _ _ l;simp at l
  | cons x xs ih=>
    intro d hl o p l P r;cases d with
    | nil=>simp at hl
    | cons L ls'=>
     have hl':ls'.length=xs.length:=by simp at hl;omega
     have hsp':∀i (hi:i < xs.length),match xs[i]'hi with | none=>1<=ls'.getD i 0 | some _=>ls'.getD i 0=1:=
       fun i hi=>by have h:=o (i+1) (by simp;omega);simp only[cp,cS]at h;exact h
     cases p with | zero=>{cases x with | none=>simp only[wO,ku,fE,bo,cI];have hoff':P < L:=(by simpa using r);rw[pW (by simp[hoff']),List.getElem_replicate] | some q=>{rcases q with⟨vL,rL,vR,rR⟩;have h0:=o 0 (by simp);simp only[cI,dz]at h0;subst h0;have n3:P=0:=(by simp at r;omega);subst n3;simp[bo]}} | succ p'=>{have hp':p' < xs.length:=(by simp at l;omega);have hoff':P < ls'[p']'(by omega):=(by simpa using r);cases x with | none=>simp only[qm,dx,bo,qn,cp];rw[pX (by simp)];simp only[cz,wP];exact ih ls' hl' hsp' p' hp' P hoff' | some q=>{rcases q with⟨vL,rL,vR,rR⟩;have h0:=o 0 (by simp);simp only[cI,dz]at h0;subst h0;simp only[qm,dx,bo,qn,cp];simp only[show 1+((ls'.take p').sum+P)=((ls'.take p').sum+P)+1 by omega,cp];exact ih ls' hl' hsp' p' hp' P hoff'}}
 have I:(bG b).length=(D b.d b.e).length:=(by simp[bG]);have A:(bj b).length=(D b.b b.c).length:=by simp[bj]
 have R:∀p (l:p<(bG b).length),match(bG b)[p]'l with | none=>1<=f.1.getD p 0 | some _=>f.1.getD p 0=1:=by
  intro p l;have n4:p<(D b.d b.e).length:=(by omega);have o:=f.2.2.2 p n4
  have N:(bG b)[p]'l=(match(D b.d b.e).getD p G with
     | none=>G
     | some _=>H (aH b p 0,0 < p&&p+1<(D b.d b.e).length&&!bO b p 0,aH b p ((D b.b b.c).length-1),0 < p&&p+1<(D b.d b.e).length&&!bO b p ((D b.b b.c).length-1))):=by
    simp[bG,du,fj]
  rw[N,aD,bb n4,bg];cases h:(D b.d b.e)[p]'n4<;>simpa[h]using o
 have S:∀q (w:q<(bj b).length),match(bj b)[q]'w with | none=>1<=e.1.getD q 0 | some _=>e.1.getD q 0=1:=by
  intro q w;have p3:q<(D b.b b.c).length:=(by omega);have o:=e.2.2.2 q p3
  have N:(bj b)[q]'w=(match(D b.b b.c).getD q G with
     | none=>G
     | some _=>H (aH b 0 q,0 < q&&q+1<(D b.b b.c).length&&!bO b 0 q,aH b ((D b.d b.e).length-1) q,0 < q&&q+1<(D b.b b.c).length&&!bO b ((D b.d b.e).length-1) q)):=by
    simp[bj,du,fj]
  rw[N,aD,bb p3,bg];cases h:(D b.b b.c)[q]'p3<;>simpa[h]using o
 have T:∀(s:J (a9 Z))(d:bF s m)(p:Z)(l:p < s.length)(x:Z)(hx:s.getD p G=H x)(i:Z)(a0:(d.1.take p).sum<=i)(a2:i<(d.1.take (p+1)).sum),(0 < i<->0 < p)/\(i+1 < m<->p+1 < s.length):=by
  intro s d p l x hx i a0 a2;have z:=d.b
  have n0:d.1[p]'(by rw[d.2.1];exact l)=1:=
    d.c p l x (by rwa[aD,bb l,bg]at hx)
  have e4:i=(d.1.take p).sum:=(by have:=c d.1 p (by rw[d.2.1];exact l);omega);constructor;{constructor;{intro h;by_contra h0;have m2:p=0:=(by omega);subst m2;simp at e4;omega};{intro h;rw[e4];have:=gi d.1 z h (by rw[d.2.1];omega);simp at this;omega}};{constructor;{intro h;by_contra hge';have m4:=c d.1 p (by rw[d.2.1];exact l);have h3:(d.1.take (p+1)).sum=m:=(by rw[show p+1=d.1.length by rw[d.2.1];omega,gB];exact d.2.2.1);omega};{intro c0;have m4:=c d.1 p (by rw[d.2.1];exact l);have:=gi d.1 z (show p+1 < d.1.length by rw[d.2.1];exact c0) c8;rw[gB,d.2.2.1]at this;omega}}
 have F:∀(n:U),cl (fun i:K m=>if !n then(C i ⟨0,by omega⟩,dU hm C i)else(C i ⟨m-1,by omega⟩,dV hm C i))=bo n (bG b) f.1:=by
  intro n;apply ej;{rw[ds,v n (bG b) f.1 (by rw[f.2.1,I]) (fun p l=>by have:=R p l;cases h:(bG b)[p]'l<;>simp_all),f.2.2.1]}
  . intro i c1 _;have a6:i < m:=(by simpa only[ds]using c1);simp only[eM];obtain⟨p,l,a0,a2,_⟩:=fJ (D b.d b.e) f.1 f.2.1 a8 i (by rw[f.2.2.1];exact a6);have r:i-(f.1.take p).sum < f.1[p]'(by rw[f.2.1];exact l):=(by have:=c f.1 p (by rw[f.2.1];exact l);omega);have f0:=a5 n (bG b) f.1 (by rw[f.2.1,I]) R p (by omega) (i-(f.1.take p).sum) r;simp only[show(f.1.take p).sum+(i-(f.1.take p).sum)=i by omega]at f0;rw[f0]
    have N:(bG b)[p]'(by omega)=(match(D b.d b.e).getD p G with
       | none=>G
       | some _=>H (aH b p 0,0 < p&&p+1<(D b.d b.e).length&&!bO b p 0,aH b p ((D b.b b.c).length-1),0 < p&&p+1<(D b.d b.e).length&&!bO b p ((D b.b b.c).length-1))):=by
     simp[bG,du,fj]
    rw[N]
    have a4:∀(j:K m)(q:Z)(w:q<(D b.b b.c).length)(k1:(e.1.take q).sum<=j.1)(k0:j.1<(e.1.take (q+1)).sum),(C ⟨i,a6⟩ j,decide (0 < i/\i+1 < m/\aV C ⟨i,a6⟩ j=W))=match(D b.d b.e).getD p G with
       | none=>(W,W)
       | some _=>(aH b p q,0 < p&&p+1<(D b.d b.e).length&&!bO b p q):=by
     intro j q w k1 k0;have a1:=t ⟨i,a6⟩ j p q l w a0 a2 k1 k0;cases b0:(D b.d b.e).getD p G with | none=>have n2:C ⟨i,a6⟩ j=W:=(by dsimp only[C];rw[a1.1];unfold aH;rw[b0]);have m3:aV C ⟨i,a6⟩ j=V:=(by dsimp only[C];rw[a1.2];exact mP b g2 p q w b0);simp[n2,m3] | some E=>obtain⟨u0,r4⟩:=T _ f p l E b0 i a0 a2;dsimp only[C];refine bP a1.1 (k2.mpr ?_);simp only[dj,cq,gy,a1.2,u0,r4,nE]
    cases n with | false=>have hp':=a4 ⟨0,by omega⟩ 0 (by omega) d0.1 d0.2;cases b0:(D b.d b.e).getD p G<;>simpa only[b0,di,↓ag,dU]using hp' | true=>have hp':=a4 ⟨m-1,by omega⟩ ((D b.b b.c).length-1) (by omega) d3.1 d3.2;cases b0:(D b.d b.e).getD p G<;>simpa only[b0,d8,aI,↓ag,dV]using hp'
 have B:∀(n:U),cl (fun j:K m=>if !n then(C ⟨0,by omega⟩ j,dW hm C j)else(C ⟨m-1,by omega⟩ j,dT hm C j))=bo n (bj b) e.1:=by
  intro n;apply ej;{rw[ds,v n (bj b) e.1 (by rw[e.2.1,A]) (fun q w=>by have:=S q w;cases h:(bj b)[q]'w<;>simp_all),e.2.2.1]}
  . intro j c4 _;have b3:j < m:=(by simpa only[ds]using c4);simp only[eM];obtain⟨q,w,a0,a2,_⟩:=fJ (D b.b b.c) e.1 e.2.1 b2 j (by rw[e.2.2.1];exact b3);have r:j-(e.1.take q).sum < e.1[q]'(by rw[e.2.1];exact w):=(by have:=c e.1 q (by rw[e.2.1];exact w);omega);have f0:=a5 n (bj b) e.1 (by rw[e.2.1,A]) S q (by omega) (j-(e.1.take q).sum) r;simp only[show(e.1.take q).sum+(j-(e.1.take q).sum)=j by omega]at f0;rw[f0]
    have N:(bj b)[q]'(by omega)=(match(D b.b b.c).getD q G with
       | none=>G
       | some _=>H (aH b 0 q,0 < q&&q+1<(D b.b b.c).length&&!bO b 0 q,aH b ((D b.d b.e).length-1) q,0 < q&&q+1<(D b.b b.c).length&&!bO b ((D b.d b.e).length-1) q)):=by
     simp[bj,du,fj]
    rw[N]
    have a3:∀(i:K m)(p:Z)(l:p<(D b.d b.e).length)(l1:(f.1.take p).sum<=i.1)(h9:i.1<(f.1.take (p+1)).sum),(C i ⟨j,b3⟩,decide (0 < j/\j+1 < m/\aV C i ⟨j,b3⟩=W))=match(D b.b b.c).getD q G with
       | none=>(W,W)
       | some _=>(aH b p q,0 < q&&q+1<(D b.b b.c).length&&!bO b p q):=by
     intro i p l l1 h9;have a1:=t i ⟨j,b3⟩ p q l w l1 h9 a0 a2;cases b4:(D b.b b.c).getD q G with | none=>have n2:C i ⟨j,b3⟩=W:=(by dsimp only[C];rw[a1.1];unfold aH;rw[b4];cases(D b.d b.e).getD p G<;>rfl);have m3:aV C i ⟨j,b3⟩=V:=(by dsimp only[C];rw[a1.2];exact mO b g3 p q l b4);simp[n2,m3] | some ci=>obtain⟨t1,s3⟩:=T _ e q w ci b4 j a0 a2;dsimp only[C];refine bP a1.1 (k2.mpr ?_);simp only[dj,cq,gy,a1.2,t1,s3,nE]
    cases n with | false=>have hp':=a3 ⟨0,by omega⟩ 0 (by omega) d4.1 d4.2;cases b4:(D b.b b.c).getD q G<;>simpa only[b4,di,↓ag,dW]using hp' | true=>have hp':=a3 ⟨m-1,by omega⟩ ((D b.d b.e).length-1) (by omega) c2.1 c2.2;cases b4:(D b.b b.c).getD q G<;>simpa only[b4,d8,aI,↓ag,dT]using hp'
 exact⟨n1,p2,l0.1,by dsimp only[C,sg,bz];rw[l0.2],h6.1,by dsimp only[C,sg,bz];rw[h6.2],h8.1,by dsimp only[C,sg,bz];rw[h8.2],h4.1,by dsimp only[C,sg,bz];rw[h4.2],by simpa using F W,by simpa using F V,by simpa using B W,by simpa using B V⟩
def bX (b m:Z)(a:bm):Z:=let e:=aB (fun i h g f=>ch (m-1) (cX i h g f W W));let c:=gf e a.k m;let d:=gf e a.i m;Q dl (b5 b c d a.f a.b a.g a.c a.h a.d a.j a.e)
lemma kq (k m:Z)(a4:1<=k)(a6:k<=3)(A:2<=m)(a:bp)(a5:de k a):(∑d:bF (D a.d a.e) m,∑b:bF (D a.b a.c) m,dq m (bq a d.1 b.1))=bX (5-k) m (bz a):=by
 have g:1<=m:=(by omega);set w:=bz a
 let E (x z F B:J (U×U)) (q:b6):Z:=
  b5 (5-k)
   [(aB (b8 x),aB (b8 z),1)]
   [(aB (b8 F),aB (b8 B),1)]
   w.f w.b w.g w.c w.h w.d w.j w.e q
 let S (x z F B:J (U×U)):Z:=Q dl (E x z F B)
 let ER (d b:J Z):Z:=
  S (bo W (bG a) d) (bo V (bG a) d) (bo W (bj a) b) (bo V (bj a) b)
 have y:∀(d:bF (D a.d a.e) m)(b:bF (D a.b a.c) m),dq m (bq a d.1 b.1)=ER d.1 b.1:=by
  intro d b
  obtain⟨a0,L,T,a3,P,a1,R,a2,N,I,hL,hR,hT,hB⟩:=
   oW k m a4 a6 A a a5 d b
  rw[oA k m A (by omega) _ a0 L,T,a3,P,a1,R,a2,N,I];have hL':(fun n l o h=>cZ (fun c=>if c=0 then n else l) o h g (fun i=>bq a d.1 b.1 i ⟨0,by omega⟩) (dU A (bq a d.1 b.1)))=b8 (bo W (bG a) d.1):=(by funext n l o h;rw[<-hL,jN g]);have hR':(fun n l o h=>cZ (fun c=>if c=0 then n else l) o h g (fun i=>bq a d.1 b.1 i ⟨m-1,by omega⟩) (dV A (bq a d.1 b.1)))=b8 (bo V (bG a) d.1):=(by funext n l o h;rw[<-hR,jN g]);have hT':(fun n l o h=>cZ (fun c=>if c=0 then n else l) o h g (fun j=>bq a d.1 b.1 ⟨0,by omega⟩ j) (dW A (bq a d.1 b.1)))=b8 (bo W (bj a) b.1):=(by funext n l o h;rw[<-hT,jN g]);have hB':(fun n l o h=>cZ (fun c=>if c=0 then n else l) o h g (fun j=>bq a d.1 b.1 ⟨m-1,by omega⟩ j) (dT A (bq a d.1 b.1)))=b8 (bo V (bj a) b.1):=(by funext n l o h;rw[<-hB,jN g]);rw[hL',hR',hT',hB']
 simp only[y];have t:∀i (p:i<(D a.d a.e).length),(bG a)[i]'(by simp[bG];exact p)=G<->(D a.d a.e)[i]'p=G:=(by intro i p;simp only[bG,du,fj,aD,bb p,bg];cases(D a.d a.e)[i]'p<;>simp);have v:∀i (p:i<(D a.b a.c).length),(bj a)[i]'(by simp[bj];exact p)=G<->(D a.b a.c)[i]'p=G:=by intro i p;simp only[bj,du,fj,aD,bb p,bg];cases(D a.b a.c)[i]'p<;>simp
 have u:∀d:J Z,(∑b:bF (D a.b a.c) m,ER d b.1)=Q (aK (bj a) m) (ER d):=
  fun d=>pF (D a.b a.c) (bj a) m (by simp[bj]) v (ER d)
 simp only[u];rw[pF (D a.d a.e) (bG a) m (by simp[bG]) t (fun d=>Q (aK (bj a) m) (ER d))];rw[pA (bG a) m (fun x z=>Q (aK (bj a) m) fun b=>S x z (bo W (bj a) b) (bo V (bj a) b))]
 have s:∀e:J (U×U)×J (U×U)×Z,e.2.2*Q (aK (bj a) m) (fun b=>S e.1 e.2.1 (bo W (bj a) b) (bo V (bj a) b)) =
   Q (aC (ct (bj a)) m) fun f=>
    Q dl (fun q=>e.2.2*f.2.2*E e.1 e.2.1 f.1 f.2.1 q):=by
  rintro⟨x,z,wL⟩;rw[pA (bj a) m (fun F B=>S x z F B),<-fg];apply bA;rintro⟨F,B,wT⟩ _;dsimp only[S];rw[<-fg,<-fg];apply bA;intro q _;ring
 rw[bA _ _ _ (fun e _=>s e)]
 have r :
   (Q (aC (ct (bG a)) m) fun e=>Q (aC (ct (bj a)) m) fun f=>Q dl fun q=>e.2.2*f.2.2*E e.1 e.2.1 f.1 f.2.1 q) =
   Q dl fun q=>
    Q (aC (ct (bG a)) m) fun e=>
     Q (aC (ct (bj a)) m) fun f=>
      e.2.2*f.2.2*E e.1 e.2.1 f.1 f.2.1 q:=by
  rw[bA _ _ _ (fun e _=>jR _ _ _),jR]
 rw[r];unfold bX;dsimp only[E];apply bA;intro q _;rw[rX (5-k) m g,rY (5-k) m g,fr,dw];apply bA;intro e _;rw[dw];rfl
lemma oG:∀(a b:Z)(q p:J U)(m l:J Z),q.length=a+1->p.length=a+1->m.length=(aj b a q).length->l.length=(aj b a p).length->(∀i (F:i<(aj b a q).length),match(aj b a q)[i]'F with | none=>1<=m.getD i 0 | some _=>m.getD i 0=1)->(∀i (F:i<(aj b a p).length),match(aj b a p)[i]'F with | none=>1<=l.getD i 0 | some _=>l.getD i 0=1)->ay (aj b a q) m=ay (aj b a p) l->q=p/\m=l:=by
 intro a;induction a with
 | zero=>
  intro b q p m l s r g j t u d;rcases q with _|⟨T,_|_⟩<;>simp at s;rcases p with _|⟨b2,_|_⟩<;>simp at r;cases T<;>cases b2
  . cases m with
    | nil=>cases l with | nil=>exact⟨rfl,rfl⟩ | cons _ _=>simp[aj]at j
    | cons _ _=>simp[aj]at g
  . rcases m with _|_<;>simp[aj]at g;rcases l with _|⟨P,_|_⟩<;>simp[aj]at j;have w:=u 0 (by simp[aj]);simp only[aj,↓ag,cI,dz]at w;have k:=al qp d;simp[ay,aj]at k;omega
  . rcases l with _|_<;>simp[aj]at j;rcases m with _|⟨I,_|_⟩<;>simp[aj]at g;have v:=t 0 (by simp[aj]);simp only[aj,↓ag,cI,dz]at v;have k:=al qp d;simp[ay,aj]at k;omega
  . rcases m with _|⟨I,_|_⟩<;>simp[aj]at g;rcases l with _|⟨P,_|_⟩<;>simp[aj]at j;have k:=al qp d;simp[ay,aj]at k;exact⟨rfl,by rw[k]⟩
 | succ a ih=>
  intro b q p m l s r g j t u d;rcases q with _|⟨T,r1⟩;· simp at s
  rcases p with _|⟨b2,r2⟩;· simp at r
  have L:r1.length=a+1:=(by simp at s;omega);have S:r2.length=a+1:=(by simp at r;omega);have c:∀(A B:Z)(x:Z)(N R:J (a9 Z)),bw A (G:a9 Z)++H x::N=bw B G++H x::R->A=B/\N=R:=(by intro A;induction A with | zero=>{intro B x N R h;cases B with | zero=>simp at h;exact⟨rfl,h⟩ | succ _=>simp[iU]at h} | succ A a2=>{intro B x N R h;cases B with | zero=>simp[iU]at h | succ B=>simp only[iU,ei,List.cons.injEq]at h;obtain⟨a0,a1⟩:=a2 B x N R h.2;exact⟨al Nat.succ a0,a1⟩});cases T<;>cases b2
  . cases m with | nil=>simp[aj]at g | cons u1 o=>
    cases l with | nil=>simp[aj]at j | cons u2 n=>
    have e:=t 0 (by simp[aj]);simp only[aj,aI,↓ag,cI,dz]at e;subst e;have f:=u 0 (by simp[aj]);simp only[aj,aI,↓ag,cI,dz]at f;subst f;simp only[aj,aI,↓ag,ay,fi,dM,iV,fQ,List.cons.injEq]at d;obtain⟨E,z⟩:=ih (b+1) r1 r2 o n L S (by simp[aj]at g;omega) (by simp[aj]at j;omega) (fun i F=>by simpa only[aj,aI,↓ag,cp,cS]using t (i+1) (by simp[aj];omega)) (fun i F=>by simpa only[aj,aI,↓ag,cp,cS]using u (i+1) (by simp[aj];omega)) d.2;exact⟨al (W::·) E,al (1::·) z⟩
  . cases m with | nil=>simp[aj]at g | cons u1 o=>
    rcases l with _|⟨P,_|⟨u2,n⟩⟩<;>simp[aj]at j;have e:=t 0 (by simp[aj]);simp only[aj,aI,↓ag,cI,dz]at e;subst e;have w:=u 0 (by simp[aj]);simp only[aj,↓ag,cI,dz]at w;have f:=u 1 (by simp[aj]);simp only[aj,↓ag,cp,cI,cS,dz]at f;subst f;simp only[aj,aI,↓ag,ay,fi,dM,iV,fQ]at d;have:=c 0 P b _ _ d;omega
  . rcases m with _|⟨I,_|⟨u1,o⟩⟩<;>simp[aj]at g;cases l with | nil=>simp[aj]at j | cons u2 n=>
    have v:=t 0 (by simp[aj]);simp only[aj,↓ag,cI,dz]at v;have e:=t 1 (by simp[aj]);simp only[aj,↓ag,cp,cI,cS,dz]at e;subst e;have f:=u 0 (by simp[aj]);simp only[aj,aI,↓ag,cI,dz]at f;subst f;simp only[aj,aI,↓ag,ay,fi,dM,iV,fQ]at d;have:=c I 0 b _ _ d;omega
  . rcases m with _|⟨I,_|⟨u1,o⟩⟩<;>simp[aj]at g;rcases l with _|⟨P,_|⟨u2,n⟩⟩<;>simp[aj]at j;have e:=t 1 (by simp[aj]);simp only[aj,↓ag,cp,cI,cS,dz]at e;subst e;have f:=u 1 (by simp[aj]);simp only[aj,↓ag,cp,cI,cS,dz]at f;subst f;simp only[aj,↓ag,ay,fi,dM,iV,fQ]at d;obtain⟨hL,y⟩:=c I P b _ _ d;subst hL;obtain⟨E,z⟩:=ih (b+1) r1 r2 o n L S (by omega) (by omega) (fun i F=>by simpa only[aj,↓ag,cp,cS]using t (i+2) (by simp[aj];omega)) (fun i F=>by simpa only[aj,↓ag,cp,cS]using u (i+2) (by simp[aj];omega)) y;exact⟨al (V::·) E,al (I::1::·) z⟩
def jb (m:Z):∀(_off a:Z),(K a->K m)->Z->J U×J Z
 | _,0,_,b=>if b < m then([V],[m-b])else([W],[])
 | e,a+1,f,b=>
  let d:=(f 0).1;let c:=jb m (e+1) a (fun i=>f i.succ) (d+1);if b < d then(V::c.1,(d-b)::1::c.2)
  else(W::c.1,1::c.2)
lemma oI (m:Z):∀(l a:Z)(f:K a->K m)(b:Z),StrictMono f->b<=m->(∀i:K a,b<=(f i).1)->let n:=jb m l a f b
  n.1.length=a+1/\n.2.length=(aj l a n.1).length/\n.2.sum=m-b/\(∀i (p:i<(aj l a n.1).length),match(aj l a n.1)[i]'p with
   | none=>1<=n.2.getD i 0
   | some _=>n.2.getD i 0=1) /\
  ∀k (_hk:k < m-b),(ay (aj l a n.1) n.2).getD k G=if h:∃i:K a,(f i).1=b+k then H (l+(fD h).1)else G:=by
 intro l a;induction a generalizing l with | zero=>intro f b _ B _;dsimp only[jb];by_cases q:b < m;{rw[aN q];refine⟨rfl,rfl,by simp,fun i p=>?_,fun k A=>?_⟩;{have S:i=0:=(by simp[aj]at p;omega);subst S;simp[aj];omega};{rw[fY (by rintro⟨i,_⟩;exact Fin.elim0 i)];simp[aj,ay,aD,A]}};{rw[aJ q];refine⟨rfl,rfl,by simp;omega,fun i p=>by simp[aj]at p,fun k A=>by omega⟩} | succ a ih=>intro f b o B s;set c:=(f 0).1;have z:b<=c:=s 0;have y:c < m:=(f 0).2;have hsm':StrictMono (fun i:K a=>f i.succ):=fun u v I=>o (Fin.succ_lt_succ_iff.mpr I);have hge':∀i:K a,c+1<=(f i.succ).1:=fun i=>o (Fin.succ_pos i);obtain⟨N,F,L,T,h5⟩:=ih (l+1) (fun i=>f i.succ) (c+1) hsm' (by omega) hge';set r:=jb m (l+1) a (fun i=>f i.succ) (c+1);dsimp only[jb];have g:∀(d:Z)(hd:d < m-(c+1)),(ay (aj (l+1) a r.1) r.2).getD d G=if h:∃i:K (a+1),(f i).1=c+1+d then H (l+(fD h).1)else G:=(by intro d hd;rw[h5 d hd];by_cases e:∃i:K a,(f i.succ).1=c+1+d;{have hex':∃i:K (a+1),(f i).1=c+1+d:=(by rcases e with⟨i,p⟩;exact⟨i.succ,p⟩);rw[dO e,dO hex'];congr 1;have t:=gx e;have hch':=gx hex';have E:=o.injective (M (t.trans hch'.symm));have hv:(fD hex').1=(fD e).1+1:=(by rw[<-E];rfl);omega};{have hex':¬ ∃i:K (a+1),(f i).1=c+1+d:=(by rintro⟨i,p⟩;cases i using Fin.cases with | zero=>omega | succ j=>exact e ⟨j,p⟩);rw[fY e,fY hex']});dsimp only[c,r]at N F L T h5 g;by_cases q:b < c;{rw[aN q];refine⟨by simp[N],by simp[aj,F],by simp[L];omega,fun i p=>?_,fun k A=>?_⟩;{match i with | 0=>simp[aj];omega | 1=>simp[aj] | j+2=>have h:=T j (by simp[aj]at p;omega);simpa only[aj,↓ag,cp,cS]using h};{simp only[aj,↓ag,ay,fi,dM,iV,fQ];by_cases w:k < c-b;{rw[aD,lS (by simp[c,w]),ql,aN w,bg];rw[fY];rintro⟨i,p⟩;have a0:c<=(f i).1:=(by cases i using Fin.cases with | zero=>exact c8 | succ j=>have:=hge' j;omega);omega};{by_cases R:k=c-b;{subst R;rw[aD,kA (by simp[c]),cz,fh,wC,bg];have e:∃i:K (a+1),(f i).1=b+(c-b):=⟨0,by omega⟩;rw[dO e];have t:=gx e;have P:fD e=0:=o.injective (M (by omega));rw[P];simp};{rw[aD,kA (by simp;omega),cz,show k-(c-b)=(k-(c-b)-1)+1 by omega,List.getElem?_cons_succ,<-aD,<-ay];rw[g (k-(c-b)-1) (by omega)];simp only[show(f 0).1+1+(k-(c-b)-1)=b+k by omega]}}}};{rw[aJ q];have x:b=c:=(by omega);subst x;refine⟨by simp[N],by simp[aj,F],by simp[L];omega,fun i p=>?_,fun k A=>?_⟩;{cases i with | zero=>simp[aj] | succ j=>have h:=T j (by simp[aj]at p;omega);simpa only[aj,aI,↓ag,cp,cS]using h};{simp only[aj,aI,↓ag,ay,fi,dM,iV,fQ];cases k with | zero=>simp only[dz,jk];have e:∃i:K (a+1),(f i).1=c:=⟨0,rfl⟩;rw[dO e];have P:fD e=0:=o.injective (M (gx e));rw[P];simp | succ d=>simp only[cS];rw[<-ay,g d (by omega)];simp only[show(f 0).1+1+d=c+(d+1)by omega]}}
set_option maxHeartbeats 800000 in
open Classical in
lemma vY (k m:Z)(h4:1<=k)(h7:k<=3)(hm:2<=m):(∑C:{C:aM m // aS C=k/\fk C},dq m C.1)=Q (eF k) (fun d=>bX (5-k) m (bz d)):=by
 have e1:∀C:aM m,aS C=k->let e:=aW.filter (fun i:K m=>∃j:K m,C i j=V)
   1<=e.card/\e.card<=k:=by
  intro C hk e
  have y5:e.card<=k:=by
   have h1:e.card<=∑i∈e,∑j:K m,Y (C i j):=by
     have:∀i∈e,1<=∑j:K m,Y (C i j):=fun i P=>by
       simp only[e,cD,aU,bZ]at P;rcases P with⟨j,hj⟩
       calc 1=Y (C i j):=by rw[hj];rfl
         _ <= ∑j':K m,Y (C i j'):=gu (f:=fun j'=>Y (C i j')) (fun _ _=>cw _) (aU j)
     calc e.card=∑_∈e,1:=by simp
       _ <= ∑i∈e,∑j:K m,Y (C i j):=jU this
   have h2:∑i∈e,∑j:K m,Y (C i j)<=aS C:=q9 (fun _=>cw _);omega
  have t0:1<=e.card:=(by by_contra h0;have z6:e=∅:=wF.mp (by omega);have hzero:aS C=0:=(by unfold aS;apply aX;intro i _;apply aX;intro j _;cases hb:C i j with | false=>rfl | true=>have:i∈e:=(by simp[e];exact⟨j,hb⟩);rw[z6]at this;exact absurd this (wG _));omega);exact⟨t0,y5⟩
 have h3:∀C:aM m,aS C=k->let e:=aW.filter (fun i:K m=>∃j:K m,C i j=V)
   let F:=aW.filter (fun j:K m=>∃i:K m,C i j=V)
   (1<=e.card/\e.card<=k)/\(1<=F.card/\F.card<=k):=fun C hk=>
  ⟨e1 C hk,e1 (fun j i=>C i j) (by unfold aS at hk ⊢;rw[dY];exact hk)⟩
 let c3:=Σ d:{d:bp // d∈eF k},bF (D d.1.d d.1.e) m×bF (D d.1.b d.1.c) m;have y6:(∑u:c3,dq m (bq u.1.1 u.2.1.1 u.2.2.1))=Q (eF k) (fun d=>bX (5-k) m (bz d)):=(by rw[Fintype.sum_sigma];have t3:∀d:{d:bp // d∈eF k},(∑p:bF (D d.1.d d.1.e) m×bF (D d.1.b d.1.c) m,dq m (bq d.1 p.1.1 p.2.1))=bX (5-k) m (bz d.1):=(by intro d;rw[ew];exact kq k m h4 h7 hm d.1 ((jE k h4 h7 d.1).mp d.2));simp only[t3];rw[ie,<-lP _ (r9 k)];refine fC (fun x _=>x.1) (fun x _=>jj.mpr x.2) (fun _ _ _ _ h=>b9 h) (fun x hx=>⟨⟨x,jj.mp hx⟩,aU _,rfl⟩) (fun _ _=>rfl));rw[<-y6]
 have s3:∀(C:aM m)(g3:aS C=k)(l0:fk C),∃u:c3,bq u.1.1 u.2.1.1 u.2.2.1=C:=by
  intro C g3 l0;let e:=aW.filter (fun i:K m=>∃j:K m,C i j=V);let F:=aW.filter (fun j:K m=>∃i:K m,C i j=V);let ar:=e.card;let ac:=F.card;have f1:=h3 C g3;have har1:1<=ar:=f1.1.1;have hark:ar<=k:=f1.1.2;have y9:1<=ac:=f1.2.1;have hack:ac<=k:=f1.2.2;let s:K ar ↪o K m:=e.orderEmbOfFin rfl;let z:K ac ↪o K m:=F.orderEmbOfFin rfl;let m1:=jb m 0 ar s 0;let k1:=jb m 0 ac z 0;obtain⟨hr1,hr2,hr3,z5,hr5⟩:=oI m 0 ar s 0 s.strictMono (by omega) (fun _=>cw _);obtain⟨hc1,hc2,hc3,z2,hc5⟩:=oI m 0 ac z 0 z.strictMono (by omega) (fun _=>cw _)
  let I (a:K ar):R3:=
   ⟨if h0:0 < ac then C (s a) (z ⟨0,h0⟩)else W,if h1:1 < ac then C (s a) (z ⟨1,h1⟩)else W,if h2:2 < ac then C (s a) (z ⟨2,h2⟩)else W⟩
  let q0:J R3:=cl I;have R:∀(a:K ar)(j:Z),(I a).b j=if hj:j < ac then C (s a) (z ⟨j,hj⟩)else W:=by intro a j;match j with | 0 | 1 | 2=>rfl | j+3=>simp only[R3.b,show ¬(j+3 < ac)by omega,↓aE]
  have f0:∀a:K ar,(I a).c=∑b:K ac,Y (C (s a) (z b)):=by
   intro a;have h3ac:(I a).c=∑j:K 3,Y ((I a).b j.1):=by simp[R3.c,nr,R3.b]
   have hcb:(∑b:K ac,Y (C (s a) (z b)))=∑b:K ac,(if hj:b.1 < ac then Y (C (s a) (z ⟨b.1,hj⟩))else 0):=
     ao rfl fun b _=>by rw[dO b.2]
   rw[h3ac,hcb,gw (fun j=>Y ((I a).b j)),gw (fun j=>if hj:j < ac then Y (C (s a) (z ⟨j,hj⟩))else 0),show 3=ac+(3-ac)by omega,im];have x3:∑x∈be (3-ac),Y ((I a).b (ac+x))=0:=(by apply aX;intro x _;rw[R,fY (by omega)];rfl);rw[x3,aY];apply ao rfl;intro j hj;simp only[d6]at hj;rw[R,dO hj,dO hj]
  have e2:∀a:K ar,∑b:K ac,Y (C (s a) (z b))=∑j:K m,Y (C (s a) j):=by
   intro a
   have s0:(∑b:K ac,Y (C (s a) (z b)))=∑j:F,Y (C (s a) j.1):=by
     refine fC (fun b _=>⟨z b,jm F rfl b⟩) (fun _ _=>aU _) (fun _ _ _ _ h=>z.injective (al qq h))
       (fun⟨j,hj⟩ _=>by
         have d4:j∈e0 z:=(by rw[gA];exact hj);rcases d4 with⟨b,hb⟩;exact⟨b,aU _,b9 hb⟩) (fun _ _=>rfl)
   rw[s0,wU F (fun j=>Y (C (s a) j))];apply gT (ex F);intro j _ p8;cases hb:C (s a) j;{rfl};{exfalso;apply p8;simp[F];exact⟨s a,hb⟩}
  have z0:k6 k ar ac q0:=by
   refine⟨ds,?_,?_,?_⟩
   . intro r hr;rw[lK]at hr;rcases hr with⟨a,rfl⟩;refine⟨?_,fun j hj=>by rw[R,fY (by omega)]⟩;rw[f0,e2];have j2:=jm e rfl a;simp only[e,cD,aU,bZ]at j2;rcases j2 with⟨j,hj⟩
     calc 0 < Y (C (s a) j):=by rw[hj];simp[Y]
       _ <= ∑j':K m,Y (C (s a) j'):=gu (f:=fun j'=>Y (C (s a) j')) (fun _ _=>cw _) (aU j)
   . intro j hj;have m3:=jm F rfl ⟨j,hj⟩;simp only[F,cD,aU,bZ]at m3;rcases m3 with⟨i,P⟩;have s5:i∈e0 s:=(by rw[gA];simp[e];exact⟨z ⟨j,hj⟩,P⟩);rcases s5 with⟨a,ha⟩;exact⟨I a,lK.mpr ⟨a,rfl⟩,by rw[R,dO hj,ha];exact P⟩
   . rw[wH,kv];simp only[iX]
     have:(∑a:K ar,(I a).c)=∑a:K ar,∑j:K m,Y (C (s a) j):=
       ao rfl (fun a _=>(f0 a).trans (e2 a))
     rw[this]
     have s0:(∑a:K ar,∑j:K m,Y (C (s a) j))=∑i∈e,∑j:K m,Y (C i j):=by
       rw[<-wU e]
       refine fC (fun a _=>⟨s a,jm e rfl a⟩) (fun _ _=>aU _) (fun _ _ _ _ h=>s.injective (al qq h))
         (fun⟨i,P⟩ _=>by
          have d4:i∈e0 s:=(by rw[gA];exact P);rcases d4 with⟨a,ha⟩;exact⟨a,aU _,b9 ha⟩) (fun _ _=>rfl)
     rw[s0,<-g3];unfold aS;apply gT (ex e);intro i _ p8;apply aX;intro j _;cases hb:C i j;{rfl};{exfalso;apply p8;simp[e];exact⟨j,hb⟩}
  let d:bp:=⟨ar,ac,q0,m1.1,k1.1⟩;let w:bF (D d.d d.e) m:=⟨m1.2,hr2,by simpa using hr3,z5⟩;let A:bF (D d.b d.c) m:=⟨k1.2,hc2,by simpa using hc3,z2⟩;have q1:bq d w.1 A.1=C:=(by funext i j;simp only[bq,d,w,A,D];rw[hr5 i.1 (by omega),hc5 j.1 (by omega)];simp only[fE];split_ifs with d3 d2;{have x0:=gx d3;have v8:=gx d2;have T:(fD d3).1 < ar:=(fD d3).2;have a8:(fD d2).1 < ac:=(fD d2).2;simp only[q0,aD,qg,T,↓aE,bg,R,a8];have x2:s (fD d3)=i:=M x0;have y2:z (fD d2)=j:=M v8;rw[x2,y2]};{cases e3:C i j with | false=>rfl | true=>{exfalso;apply d2;have hj:j∈e0 z:=(by rw[gA];simp[F];exact⟨i,e3⟩);rcases hj with⟨b,hb⟩;exact⟨b,al aP hb⟩}};{cases e3:C i j with | false=>rfl | true=>{exfalso;apply d3;have P:i∈e0 s:=(by rw[gA];simp[e];exact⟨j,e3⟩);rcases P with⟨a,ha⟩;exact⟨a,al aP ha⟩}};{cases e3:C i j with | false=>rfl | true=>{exfalso;apply d3;have P:i∈e0 s:=(by rw[gA];simp[e];exact⟨j,e3⟩);rcases P with⟨a,ha⟩;exact⟨a,al aP ha⟩}})
  have v6:∀(a:Z)(v1:1<=a)(g:J U)(ls:J Z),g.length=a+1->ls.length=(D a g).length->ls.sum=m->(∀i (P:i<(D a g).length),match(D a g)[i]'P with | none=>1<=ls.getD i 0 | some _=>ls.getD i 0=1)->2<=(D a g).length:=by
   intro a v1 g ls hg hl hs h8;rw[fp a g hg];by_cases ha2:2<=a;{omega}
   . have ha1':a=1:=(by omega);by_contra n3;have q2:∀b∈g,b=W:=fun b hb=>(by cases b with | false=>rfl | true=>have:=List.count_pos_iff.mpr hb;omega);have s6:g.length=2:=(by rw[hg,ha1']);have y3:g=[W,W]:=(by rcases g with _|⟨b0,_|⟨b1,_|_⟩⟩<;>simp at s6;rw[q2 b0 (by simp),q2 b1 (by simp)]);have p3:D a g=[H 0]:=(by rw[ha1',y3];rfl);have z8:ls.length=1:=(by rw[hl,p3];rfl);have h0:ls.getD 0 0=1:=by have:=h8 0 (by rw[p3];simp);simpa only[p3,cI]using this
     match ls,z8,hs,h0 with | [L0],_,hs',h0'=>simp at hs' h0';omega
  have hR2:2<=(D d.d d.e).length:=v6 ar har1 m1.1 m1.2 hr1 hr2 (by simpa using hr3) z5;have hC2:2<=(D d.b d.c).length:=v6 ac y9 k1.1 k1.2 hc1 hc2 (by simpa using hc3) z2
  have n4:fz d=V:=by
   unfold fz;simp only[cq,cd,k3,dy,d7,gy,gW,d9];refine⟨⟨hR2,hC2⟩,fun p hp q hq=>?_⟩;by_cases hp1:0 < p;swap;· left;left;left;left;exact hp1
   by_cases hp2:p+1<(D d.d d.e).length;swap;· left;left;left;right;exact hp2
   by_cases y8:0 < q;swap;· left;left;right;exact y8
   by_cases hq2:q+1<(D d.b d.c).length;swap;· left;right;exact hq2
   right;have v2:∀(y4:J (a9 Z))(ls:bF y4 m)(a7:Z),0 < a7->a7+1 < y4.length->0<(ls.1.take a7).sum/\(ls.1.take a7).sum+1 < m/\(ls.1.take a7).sum<(ls.1.take (a7+1)).sum:=(by intro y4 ls a7 h1 h2;have p7:=ls.b;have ha:0<(ls.1.take a7).sum:=(by have:=gi ls.1 p7 h1 (by rw[ls.2.1];omega);simp at this;exact this);have hts:(ls.1.take (a7+1)).sum=(ls.1.take a7).sum+ls.1[a7]'(by rw[ls.2.1];omega):=(by rw[no,bb (by rw[ls.2.1];omega),np,ir,lV]);have n3:=gi ls.1 p7 (show a7+1 < ls.1.length by rw[ls.2.1];exact h2) c8;have hpi:=p7 a7 (by rw[ls.2.1];omega);rw[gB,ls.2.2.1]at n3;omega);obtain⟨y7,w2,g0⟩:=v2 _ w p hp1 hp2;obtain⟨v9,v7,e4⟩:=v2 _ A q y8 hq2;have hbn:=(oX d hm hR2 hC2 w A ⟨(w.1.take p).sum,by omega⟩ ⟨(A.1.take q).sum,by omega⟩ p q hp hq c8 g0 c8 e4).2;rw[<-hbn,q1];exact l0 ⟨(w.1.take p).sum,by omega⟩ ⟨(A.1.take q).sum,by omega⟩ y7 w2 v9 v7
  have r0:d∈eF k:=
   (jE k h4 h7 d).mpr ⟨f1.1.1,f1.1.2,f1.2.1,f1.2.2,z0,hr1,hc1,n4⟩
  exact⟨⟨⟨d,r0⟩,w,A⟩,q1⟩
 have p2:∀u1 u2:c3,bq u1.1.1 u1.2.1.1 u1.2.2.1 (m:=m)=bq u2.1.1 u2.2.1.1 u2.2.2.1 (m:=m)->u1=u2:=by
  rintro⟨⟨t,z7⟩,E,B⟩ ⟨⟨a5,z1⟩,b3,d1⟩ y0;have b2:=(jE k h4 h7 t).mp z7;have f2:=(jE k h4 h7 a5).mp z1;have h9:∀(d:bp)(hv:de k d)(w:bF (D d.d d.e) m)(A:bF (D d.b d.c) m)(i:K m),(∃j:K m,bq d w.1 A.1 i j=V)<->(ay (D d.d d.e) w.1).getD i.1 G≠G:=(by intro d hv w A i;constructor;{rintro⟨j,hj⟩ h5;unfold bq at hj;rw[h5]at hj;simp at hj};{intro w4;cases d3:(ay (D d.d d.e) w.1).getD i.1 G with | none=>exact absurd d3 w4 | some ri=>{have a0:=w.b;obtain⟨p,hp,_,_,hpv⟩:=fJ (D d.d d.e) w.1 w.2.1 a0 i.1 (by rw[w.2.2.1];exact i.2);rw[d3]at hpv;have T:ri < d.d:=(by have:=((dC 0 d.d d.e hv.2.2.2.2.2.1).2 p hp ri hpv.symm).2;omega);have d4:d.f.getD ri ap∈d.f:=(by have n3:ri < d.f.length:=(by rw[hv.2.2.2.2.1.1];exact T);simp only[aD,bb n3,bg];exact bK n3);have hpop:=(hv.2.2.2.2.1.2.1 _ d4).1;have y1:∃ci < d.b,(d.f.getD ri ap).b ci=V:=(by by_contra z9;push Not at z9;have hz:(d.f.getD ri ap).c=0:=(by have h3p:(d.f.getD ri ap).c=∑j:K 3,Y ((d.f.getD ri ap).b j.1):=(by simp[R3.c,nr,R3.b]);rw[h3p];apply aX;intro j _;by_cases hj:j.1 < d.b;{cases hb:(d.f.getD ri ap).b j.1;{rfl};{exact absurd hb (z9 j.1 hj)}};{rw[(hv.2.2.2.2.1.2.1 _ d4).2 j.1 (by omega)];rfl});omega);rcases y1 with⟨ci,a8,w1⟩;obtain⟨q,⟨hq,w3⟩,_⟩:=(dC 0 d.b d.c hv.2.2.2.2.2.2.1).1 ci (cw _) (by omega);have a3:=A.b;have p4:(A.1.take q).sum < m:=(by have:=gi A.1 a3 (show q < A.1.length by rw[A.2.1];exact hq) c8;rw[gB,A.2.2.1]at this;exact this);have c0:=i5 (D d.b d.c) A.1 A.2.1 q hq 0 (by have:=a3 q (by rw[A.2.1];exact hq);omega);rw[jk]at c0;refine⟨⟨(A.1.take q).sum,p4⟩,?_⟩;unfold bq;dsimp only;rw[d3,c0];change(match H ri,(aj 0 d.b d.c).getD q G with | some r,some c=>(d.f.getD r ap).b c | _,_=>W)=V;rw[w3];exact w1}});have m2:∀(d:bp)(hv:de k d)(w:bF (D d.d d.e) m)(A:bF (D d.b d.c) m)(j:K m),(∃i:K m,bq d w.1 A.1 i j=V)<->(ay (D d.b d.c) A.1).getD j.1 G≠G:=(by intro d hv w A j;constructor;{rintro⟨i,P⟩ h5;unfold bq at P;rw[h5]at P;cases(ay (D d.d d.e) w.1).getD i.1 G<;>simp at P};{intro w4;cases d2:(ay (D d.b d.c) A.1).getD j.1 G with | none=>exact absurd d2 w4 | some ci=>{have a3:=A.b;obtain⟨q,hq,_,_,hqv⟩:=fJ (D d.b d.c) A.1 A.2.1 a3 j.1 (by rw[A.2.2.1];exact j.2);rw[d2]at hqv;have a8:ci < d.b:=(by have:=((dC 0 d.b d.c hv.2.2.2.2.2.2.1).2 q hq ci hqv.symm).2;omega);obtain⟨r,t2,hrc⟩:=hv.2.2.2.2.1.2.2.1 ci a8;rcases n9.mp t2 with⟨ri,T,t1⟩;have v0:ri < d.d:=(by rw[<-hv.2.2.2.2.1.1];exact T);obtain⟨p,⟨hp,x1⟩,_⟩:=(dC 0 d.d d.e hv.2.2.2.2.2.1).1 ri (cw _) (by omega);have a0:=w.b;have r4:(w.1.take p).sum < m:=(by have:=gi w.1 a0 (show p < w.1.length by rw[w.2.1];exact hp) c8;rw[gB,w.2.2.1]at this;exact this);have c4:=i5 (D d.d d.e) w.1 w.2.1 p hp 0 (by have:=a0 p (by rw[w.2.1];exact hp);omega);rw[jk]at c4;refine⟨⟨(w.1.take p).sum,r4⟩,?_⟩;unfold bq;dsimp only;rw[c4,d2];change(match(aj 0 d.d d.e).getD p G,H ci with | some r,some c=>(d.f.getD r ap).b c | _,_=>W)=V;rw[x1];dsimp only;rw[aD,bb T,bg,t1];exact hrc}})
  have N:∀(a1 a2:Z)(g1 g2:J U)(l1 l2:J Z)(z3:g1.length=a1+1)(s6:g2.length=a2+1)(h1:l1.length=(D a1 g1).length/\l1.sum=m/\∀i (P:i<(D a1 g1).length),match(D a1 g1)[i]'P with | none=>1<=l1.getD i 0 | some _=>l1.getD i 0=1)(h2:l2.length=(D a2 g2).length/\l2.sum=m/\∀i (P:i<(D a2 g2).length),match(D a2 g2)[i]'P with | none=>1<=l2.getD i 0 | some _=>l2.getD i 0=1),(∀i:K m,(ay (D a1 g1) l1).getD i.1 G≠G<->(ay (D a2 g2) l2).getD i.1 G≠G)->a1=a2/\ay (D a1 g1) l1=ay (D a2 g2) l2:=by
   have v5:∀(a6 a:Z)(g:J U)(l:J Z),g.length=a+1->l.length=(aj a6 a g).length->(∀i (P:i<(aj a6 a g).length),match(aj a6 a g)[i]'P with | none=>1<=l.getD i 0 | some _=>l.getD i 0=1)->(ay (aj a6 a g) l).filterMap id=qr a6 a:=by
     intro a6 a;induction a generalizing a6 with
     | zero=>{intro g l hg hl h8;cases g with | nil=>simp at hg | cons b _=>{cases b with | false=>cases l<;>simp[aj,ay]at hl ⊢ | true=>{rcases l with _|⟨L,_|_⟩<;>simp[aj]at hl;simp[aj,ay]}}}
     | succ a iha=>
       intro g l hg hl h8;cases g with
       | nil=>simp at hg
       | cons b p0=>
         have z4:p0.length=a+1:=(by simp at hg;omega);cases b with
         | false=>
          cases l with | nil=>simp[aj]at hl | cons u ls=>
          have hu:=h8 0 (by simp[aj]);simp only[aj,aI,↓ag,cI,dz]at hu;subst hu;simp only[aj,aI,↓ag,ay,fi,dM,iV,fQ,wV];rw[nt (rfl:id (H a6)=H a6),<-ay,iha (a6+1) p0 ls z4 (by simp[aj]at hl;omega) (fun i P=>by simpa only[aj,aI,↓ag,cp,cS]using h8 (i+1) (by simp[aj];omega))]
         | true=>{rcases l with _|⟨L,_|⟨u,ls⟩⟩<;>simp[aj]at hl;have hu:=h8 1 (by simp[aj]);simp only[aj,↓ag,cp,cI,cS,dz]at hu;subst hu;have p5:∀n:Z,(bw n (G:a9 Z)).filterMap id=[]:=fun n=>(by induction n with | zero=>rfl | succ k ihk=>rw[iU,qt (f:=id) rfl];exact ihk);simp only[aj,↓ag,ay,fi,dM,iV,fQ,List.filterMap_append,p5 L,iq,wV];rw[nt (f:=id) (rfl:id (H a6)=H a6),<-ay,iha (a6+1) p0 ls z4 (by omega) (fun i P=>by simpa only[aj,↓ag,cp,cS]using h8 (i+2) (by simp[aj];omega))]}
   have n2:∀(x y:J (a9 Z))(hy:x.length=y.length),(∀i (P:i < x.length),x[i]'P≠G<->y[i]'(by omega)≠G)->x.filterMap id=y.filterMap id->x=y:=by
     intro x;induction x with
     | nil=>intro y hy _ _;exact(fU hy.symm).symm
     | cons u xs u0=>
       intro y hy d0 n1;cases y with
       | nil=>simp at hy
       | cons v ys=>
         have h0:=d0 0 (by simp)
         have r3:∀i (P:i < xs.length),xs[i]'P≠G<->ys[i]'(by simp at hy;omega)≠G:=
          fun i P=>d0 (i+1) (by simp;omega)
         cases u with | none=>{cases v with | none=>rw[qt (f:=id) rfl,qt (f:=id) rfl]at n1;exact al (G::·) (u0 ys (by simp at hy;omega) r3 n1) | some _=>simp at h0} | some a=>{cases v with | none=>simp at h0 | some b=>rw[nt (f:=id) rfl,nt (f:=id) rfl]at n1;simp only[List.cons.injEq]at n1;rw[n1.1];exact al (H b::·) (u0 ys (by simp at hy;omega) r3 n1.2)}
   intro a1 a2 g1 g2 l1 l2 z3 s6 h1 h2 d0;have z8:(ay (D a1 g1) l1).length=m:=(by rw[mm _ _ h1.1,h1.2.1]);have hl2:(ay (D a2 g2) l2).length=m:=(by rw[mm _ _ h2.1,h2.2.1]);have v4:(ay (D a1 g1) l1).filterMap id=qr 0 a1:=v5 0 a1 g1 l1 z3 h1.1 h1.2.2;have v3:(ay (D a2 g2) l2).filterMap id=qr 0 a2:=v5 0 a2 g2 l2 s6 h2.1 h2.2.2
   have s4:a1=a2:=by
     have p1:∀(x y:J (a9 Z))(hy:x.length=y.length),(∀i (P:i < x.length),x[i]'P≠G<->y[i]'(by omega)≠G)->(x.filterMap id).length=(y.filterMap id).length:=by intro x;induction x with | nil=>intro y hy _;rw[fU hy.symm] | cons u xs u0=>{intro y hy hs;cases y with | nil=>simp at hy | cons v ys=>have h0:=hs 0 (by simp);have hih:=u0 ys (by simp at hy;omega) (fun i P=>hs (i+1) (by simp;omega));cases u<;>cases v<;>simp_all}
     have h1':=p1 (ay (D a1 g1) l1) (ay (D a2 g2) l2) (by omega)
       (fun i P=>by
         have:=d0 ⟨i,by omega⟩;simpa only[aD,bb P,bb (by omega:i<(ay (D a2 g2) l2).length),bg]using this)
     rw[v4,v3,wW,wW]at h1';exact h1'
   refine⟨s4,n2 _ _ (by omega) (fun i P=>by
     have:=d0 ⟨i,by omega⟩;simpa only[aD,bb P,bb (by omega:i<(ay (D a2 g2) l2).length),bg]using this) (by rw[v4,v3,s4])⟩
  obtain⟨S,j1⟩:=N t.d a5.d t.e a5.e E.1 b3.1
   b2.2.2.2.2.2.1 f2.2.2.2.2.2.1 E.2 b3.2 (fun i=>by
     rw[<-h9 t b2 E B i,<-h9 a5 f2 b3 d1 i,y0])
  obtain⟨a4,m4⟩:=N t.b a5.b t.c a5.c B.1 d1.1
   b2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.1 B.2 d1.2 (fun j=>by
     rw[<-m2 t b2 E B j,<-m2 a5 f2 b3 d1 j,y0])
  have ⟨hrg_eq,hrL_eq⟩:=oG t.d 0 t.e a5.e E.1 b3.1
   b2.2.2.2.2.2.1 (by rw[S];exact f2.2.2.2.2.2.1)
   E.2.1 (by rw[S];exact b3.2.1)
   E.2.2.2 (by rw[S];exact b3.2.2.2)
   (by simpa only[D,S]using j1)
  have ⟨hcg_eq,hcL_eq⟩:=oG t.b 0 t.c a5.c B.1 d1.1
   b2.2.2.2.2.2.2.1 (by rw[a4];exact f2.2.2.2.2.2.2.1)
   B.2.1 (by rw[a4];exact d1.2.1)
   B.2.2.2 (by rw[a4];exact d1.2.2.2)
   (by simpa only[D,a4]using m4)
  have n0:t.f=a5.f:=by
   apply ej (by rw[b2.2.2.2.2.1.1,f2.2.2.2.2.1.1,S]);intro ri k0 p6;have v0:ri < t.d:=by rw[<-b2.2.2.2.2.1.1];exact k0
   have h6:∀ci:Z,(t.f[ri]'k0).b ci=(a5.f[ri]'p6).b ci:=by
     intro ci;by_cases d2:ci < t.b
     . obtain⟨p,⟨hp,x1⟩,_⟩:=(dC 0 t.d t.e b2.2.2.2.2.2.1).1 ri (cw _) (by omega);obtain⟨q,⟨hq,w3⟩,_⟩:=(dC 0 t.b t.c b2.2.2.2.2.2.2.1).1 ci (cw _) (by omega);have a0:=E.b;have a3:=B.b;have r4:(E.1.take p).sum < m:=(by have:=gi E.1 a0 (show p < E.1.length by rw[E.2.1];exact hp) c8;rw[gB,E.2.2.1]at this;exact this);have p4:(B.1.take q).sum < m:=(by have:=gi B.1 a3 (show q < B.1.length by rw[B.2.1];exact hq) c8;rw[gB,B.2.2.1]at this;exact this);have c4:=i5 (D t.d t.e) E.1 E.2.1 p hp 0 (by have:=a0 p (by rw[E.2.1];exact hp);omega);have c0:=i5 (D t.b t.c) B.1 B.2.1 q hq 0 (by have:=a3 q (by rw[B.2.1];exact hq);omega);rw[jk]at c4 c0;have b4:=k4 (k4 y0 ⟨(E.1.take p).sum,r4⟩) ⟨(B.1.take q).sum,p4⟩;unfold bq at b4;dsimp only at b4;rw[<-j1,<-m4,c4,c0]at b4
       change(match(aj 0 t.d t.e).getD p G,(aj 0 t.b t.c).getD q G with
         | some r,some c=>(t.f.getD r ap).b c | _,_=>W)=(match(aj 0 t.d t.e).getD p G,(aj 0 t.b t.c).getD q G with
         | some r,some c=>(a5.f.getD r ap).b c | _,_=>W)at b4
       rw[x1,w3]at b4;dsimp only at b4;simpa only[aD,bb k0,bb p6,bg]using b4
     . rw[(b2.2.2.2.2.1.2.1 _ (bK k0)).2 ci (by omega),(f2.2.2.2.2.1.2.1 _ (bK p6)).2 ci (by omega)]
   exact R3.ext (h6 0) (h6 1) (h6 2)
  have t4:t=a5:=bp.ext S a4 n0 hrg_eq hcg_eq;have hext:∀(a b:c3),a.1.1=b.1.1->a.2.1.1=b.2.1.1->a.2.2.1=b.2.2.1->a=b:=(by rintro⟨⟨s1,_⟩,⟨r1,_⟩,⟨c1,_⟩⟩ ⟨⟨s2,_⟩,⟨r2,_⟩,⟨c2,_⟩⟩ hs hr hc;dsimp only at hs hr hc;subst hs;subst hr;subst hc;rfl);exact hext _ _ t4 hrL_eq hcL_eq
 refine(gr (wf (fun u:c3=>let h:=oW k m h4 h7 hm u.1.1 ((jE k h4 h7 u.1.1).mp u.1.2) u.2.1 u.2.2;(⟨bq u.1.1 u.2.1.1 u.2.2.1,h.1,h.2.1⟩:{C:aM m // aS C=k/\fk C})) ⟨fun u1 u2 h=>p2 u1 u2 (al qq h),fun⟨C,g3,l0⟩=>by
      obtain⟨u,hu⟩:=s3 C g3 l0;exact⟨u,b9 hu⟩⟩) (fun u=>dq m (bq u.1.1 u.2.1.1 u.2.2.1)) (fun C=>dq m C.1) (fun _=>rfl)).symm
def fP (b:Z)(a:J R3):J R3:=
 (bu b).map fun j=>
  ⟨(a.getD 0 ap).b j,(a.getD 1 ap).b j,(a.getD 2 ap).b j⟩
def cv (a:bp):bp:=⟨a.d,a.b,a.f.map (R3.rev a.b),a.e,a.c.reverse⟩
def cH (a:bp):bp:=⟨a.b,a.d,fP a.b a.f,a.c,a.e⟩
lemma R3.g (a:Z)(c:1<=a)(d:a<=3)(r:R3)(j:Z)(b:j < a):(r.rev a).b j=r.b (a-1 - j):=by interval_cases a<;>interval_cases j<;>rfl
lemma R3.k (a:Z)(c:1<=a)(d:a<=3)(r:R3)(j:Z)(b:a<=j):(r.rev a).b j=W:=by interval_cases a<;>match j with | 0 | 1 | 2 | _+3=>first|omega|rfl
lemma R3.h (e:Z)(g:1<=e)(h:e<=3)(r:R3)(d:∀j,e<=j->r.b j=W):(r.rev e).c=r.c:=by rcases r with⟨a,b,c⟩;interval_cases e;{have h1':=d 1 (by omega);have h2':=d 2 (by omega);simp[R3.b]at h1' h2';subst h1';subst h2';rfl};{have h2':=d 2 (by omega);simp[R3.b]at h2';subst h2';simp[R3.rev,R3.c];omega};{simp[R3.rev,R3.c];omega}
lemma me (a:Z)(g:J U)(e:g.length=a+1)(b:Z)(d:b<(D a g).length):(D a g.reverse).getD b G=((D a g).getD ((D a g).length-1 - b) G).map (fun x=>a-1 - x):=by have c:=ou 0 a g e;simp only[fE]at c;have h:(D a g.reverse).length=(D a g).length:=(by rw[fp a g.reverse (by simp[e]),fp a g e,jn]);rw[D,<-c];have f:b<((aj 0 a g).reverse.map (fX fun x=>a-1 - x)).length:=(by rw[cs,wX];exact d);rw[aD,bb f,bg,du,nu];simp only[aD,D];rw[bb (by unfold D at d;omega),bg]
lemma fA (k:Z)(n:k<=3)(a:bp)(b:de k a)(r c:Z)(i:c<(D a.b a.c).length):aH (cv a) r c=aH a r ((D a.b a.c).length-1 - c):=by
 unfold aH cv;dsimp only;rw[me a.b a.c b.2.2.2.2.2.2.1 c i];cases o:(D a.d a.e).getD r G with
 | none=>rfl
 | some m=>
  cases g:(D a.b a.c).getD ((D a.b a.c).length-1 - c) G with
  | none=>rfl
  | some e=>
   have f:e < a.b:=(by have:=((dC 0 a.b a.c b.2.2.2.2.2.2.1).2 _ (by unfold D at i ⊢;omega) e g).2;omega);have d:a.b<=3:=(by have:=b.2.2.2.1;omega);simp only[iu];by_cases h:m < a.f.length;{simp only[aD,lY,bb h,iu,bg];rw[R3.g a.b b.2.2.1 d _ (a.b-1 - e) (by omega),show a.b-1 - (a.b-1 - e)=e by omega]}
   . simp only[aD,lY];rw[jl (by omega)];simp only[lW,jY];have l:∀j,ap.b j=W:=fun j=>by match j with | 0 | 1 | 2 | _+3=>rfl
     rw[l,l]
lemma ed (k:Z)(n:k<=3)(a:bp)(d:de k a)(r c:Z)(l:r<(D a.b a.c).length)(m:c<(D a.d a.e).length):aH (cH a) r c=aH a c r:=by unfold aH cH;dsimp only;cases h:(D a.b a.c).getD r G with | none=>cases(D a.d a.e).getD c G<;>rfl | some g=>{cases i:(D a.d a.e).getD c G with | none=>rfl | some e=>have b:g < a.b:=(by have:=((dC 0 a.b a.c d.2.2.2.2.2.2.1).2 r l g h).2;omega);have f:e < a.d:=(by have:=((dC 0 a.d a.e d.2.2.2.2.2.1).2 c m e i).2;omega);have j:e<3:=(by have:=d.2.1;omega);simp only[fP,aD,bb (show g<((bu a.b).map _).length by simp[b]),bg,du,fj];interval_cases e<;>simp[R3.b]}
lemma ia (k:Z)(d:k<=3)(a:bp)(b:de k a)(r c:Z)(m:c<(D a.b a.c).length):bO (cv a) r c=bO a r ((D a.b a.c).length-1 - c):=by set C:=(D a.b a.c).length;have h:(D (cv a).b (cv a).c).length=C:=(by simp only[cv];rw[fp a.b a.c.reverse (by simp[b.2.2.2.2.2.2.1]),jn,<-fp a.b a.c b.2.2.2.2.2.2.1]);apply k2.mpr;unfold bO;simp only[h,show(D (cv a).d (cv a).e).length=(D a.d a.e).length from rfl,fA k d a b _ c m,d7,cq,cd,bW];constructor;{rintro(((g|i)|⟨l,f⟩)|⟨j,e⟩);{exact ai (ai (ai g))};{exact ai (ai (ak i))};{rw[fA k d a b r (c-1) (by omega),show C-1 - (c-1)=C-1 - c+1 by omega]at f;exact ak ⟨by omega,f⟩};{rw[fA k d a b r (c+1) (by omega),show C-1 - (c+1)=C-1 - c-1 by omega]at e;exact ai (ak ⟨by omega,e⟩)}};{rintro(((g|i)|⟨l,f⟩)|⟨j,e⟩);{exact ai (ai (ai g))};{exact ai (ai (ak i))};{refine ak ⟨by omega,?_⟩;rw[fA k d a b r (c+1) (by omega),show C-1 - (c+1)=C-1 - c-1 by omega];exact f};{refine ai (ak ⟨by omega,?_⟩);rw[fA k d a b r (c-1) (by omega),show C-1 - (c-1)=C-1 - c+1 by omega];exact e}}
lemma ib (k:Z)(b:k<=3)(a:bp)(d:de k a)(r c:Z)(j:r<(D a.b a.c).length)(l:c<(D a.d a.e).length):bO (cH a) r c=bO a c r:=by apply k2.mpr;unfold bO;have q:(D (cH a).d (cH a).e).length=(D a.b a.c).length:=rfl;have o:(D (cH a).b (cH a).c).length=(D a.d a.e).length:=rfl;simp only[q,o,ed k b a d r c j l,d7,cq,cd,bW];constructor;{rintro(((⟨n,e⟩|⟨m,h⟩)|⟨p,g⟩)|⟨i,f⟩);{rw[ed k b a d (r-1) c (by omega) l]at e;exact ai (ak ⟨n,e⟩)};{rw[ed k b a d (r+1) c m l]at h;exact ak ⟨m,h⟩};{rw[ed k b a d r (c-1) j (by omega)]at g;exact ai (ai (ai ⟨p,g⟩))};{rw[ed k b a d r (c+1) j i]at f;exact ai (ai (ak ⟨i,f⟩))}};{rintro(((⟨n,e⟩|⟨m,h⟩)|⟨p,g⟩)|⟨i,f⟩);{refine ai (ak ⟨n,?_⟩);rw[ed k b a d r (c-1) j (by omega)];exact e};{refine ak ⟨m,?_⟩;rw[ed k b a d r (c+1) j m];exact h};{refine ai (ai (ai ⟨p,?_⟩));rw[ed k b a d (r-1) c (by omega) l];exact g};{refine ai (ai (ak ⟨i,?_⟩));rw[ed k b a d (r+1) c i l];exact f}}
lemma pH (k:Z)(t:k<=3)(b:bp)(a:de k b):de k (cv b):=by
 have e:=a.2.2.2.2.2.2.2;unfold fz at e;simp only[cq,cd,k3,dy,d7,gy,gW,d9]at e;set C:=(D b.b b.c).length;have q:(D b.b b.c.reverse).length=C:=(by rw[fp b.b b.c.reverse (by simp[a.2.2.2.2.2.2.1]),jn,<-fp b.b b.c a.2.2.2.2.2.2.1]);have d:b.b<=3:=(by have:=a.2.2.2.1;omega);refine⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,?_,a.2.2.2.2.2.1,by simp[cv,a.2.2.2.2.2.2.1],?_⟩
 . refine⟨by simp[cv,a.2.2.2.2.1.1],?_,?_,?_⟩;{intro r m;simp only[cv,dH]at m;rcases m with⟨l,i,rfl⟩;have u:=a.2.2.2.2.1.2.1 l i;exact⟨by rw[R3.h b.b a.2.2.1 d l u.2];exact u.1,fun j n=>R3.k b.b a.2.2.1 d l j n⟩};{intro j n;have hj':j < b.b:=n;obtain⟨l,i,p⟩:=a.2.2.2.2.1.2.2.1 (b.b-1 - j) (by omega);exact⟨l.rev b.b,dH.mpr ⟨l,i,rfl⟩,by rw[R3.g b.b a.2.2.1 d l j hj'];exact p⟩}
   . simp only[cv,gX]
     have o:b.f.map (R3.c ∘ R3.rev b.b)=b.f.map R3.c:=
      kD fun r m=>R3.h b.b a.2.2.1 d r (a.2.2.2.2.1.2.1 r m).2
     rw[o,a.2.2.2.2.1.2.2.2]
 . unfold fz;simp only[cq,cd,k3,dy,d7,gy,gW,d9];have g:(D (cv b).d (cv b).e).length=(D b.d b.e).length:=rfl;have f:(D (cv b).b (cv b).c).length=C:=q;rw[g,f];refine⟨e.1,fun r m c s=>?_⟩;rw[ia k t b a r c s];have hc':=e.2 r m (C-1 - c) (by omega);rcases hc' with (((h|h)|h)|h)|h;{exact ai (ai (ai (ai h)))};{exact ai (ai (ai (ak h)))};{exact ai (ak (by omega))};{exact ai (ai (ak (by omega)))};{exact ak h}
lemma pI (k:Z)(a1:k<=3)(a:bp)(e:de k a):de k (cH a):=by
 have y:=e.2.2.2.2.2.2.2;unfold fz at y;simp only[cq,cd,k3,dy,d7,gy,gW,d9]at y;have b:=e.2.2.2.2.1
 have g:∀j < a.b,∀i,((fP a.b a.f).getD j ap).b i=if i < a.d then(a.f.getD i ap).b j else W:=by
   intro j q i;simp only[fP,aD,bb (show j<((bu a.b).map _).length by simp[q]),bg,du,fj];have a3:a.d<=3:=(by have:=e.2.1;omega);have w:∀n,a.d<=n->a.f.getD n ap=ap:=fun n hn=>(by rw[aD,jl (by rw[b.1];omega),jY])
   match i with | 0=>{split_ifs with s;{rfl};{exfalso;have:=e.1;omega}} | 1=>{split_ifs with s;{rfl};{change(a.f.getD 1 ap).b j=W;rw[w 1 (by omega)];match j with | 0 | 1 | 2 | _+3=>rfl}} | 2=>{split_ifs with s;{rfl};{change(a.f.getD 2 ap).b j=W;rw[w 2 (by omega)];match j with | 0 | 1 | 2 | _+3=>rfl}} | i'+3=>simp[R3.b,show ¬(i'+3 < a.d)by omega]
 refine⟨e.2.2.1,e.2.2.2.1,e.1,e.2.1,?_,e.2.2.2.2.2.2.1,e.2.2.2.2.2.1,?_⟩
 . refine⟨by simp[cH,fP],?_,?_,?_⟩;{intro r A;simp only[cH,fP,dH,dy]at A;rcases A with⟨j,q,rfl⟩;have N:∀i,a.d<=i->(R3.mk ((a.f.getD 0 ap).b j) ((a.f.getD 1 ap).b j) ((a.f.getD 2 ap).b j)).b i=W:=(by intro i s;have h:=g j q i;rw[aD (l:=fP a.b a.f)]at h;dsimp only[fP]at h;rw[bb (show j<((bu a.b).map _).length by simp[q]),bg,du,fj]at h;rw[h,aJ (by omega)]);refine⟨?_,N⟩;obtain⟨r0,S,B⟩:=b.2.2.1 j q;rcases n9.mp S with⟨i,f,o⟩;have T:i < a.d:=(by rw[<-b.1];exact f);have a4:i<3:=(by have:=e.2.1;omega);have d:(R3.mk ((a.f.getD 0 ap).b j) ((a.f.getD 1 ap).b j) ((a.f.getD 2 ap).b j)).b i=V:=(by interval_cases i;{change(a.f.getD 0 ap).b j=V;rw[aD,bb f,bg,o];exact B};{change(a.f.getD 1 ap).b j=V;rw[aD,bb f,bg,o];exact B};{change(a.f.getD 2 ap).b j=V;rw[aD,bb f,bg,o];exact B});unfold R3.c;interval_cases i;{change(a.f.getD 0 ap).b j=V at d;rw[d];simp[Y]};{change(a.f.getD 1 ap).b j=V at d;rw[d];simp[Y]};{change(a.f.getD 2 ap).b j=V at d;rw[d];simp[Y]}};{intro i s;have p:a.f.getD i ap∈a.f:=(by have u:i < a.f.length:=(by rw[b.1];exact s);simp only[aD,bb u,bg];exact bK u);have a2:=(b.2.1 _ p).1;have F:∃j < a.b,(a.f.getD i ap).b j=V:=(by by_contra L;push Not at L;have hz:(a.f.getD i ap).c=0:=(by have t:(a.f.getD i ap).c=∑j:K 3,Y ((a.f.getD i ap).b j.1):=(by simp[R3.c,nr,R3.b]);rw[t];apply aX;intro j _;by_cases q:j.1 < a.b;{cases hb:(a.f.getD i ap).b j.1;{rfl};{exact absurd hb (L j.1 q)}};{rw[(b.2.1 _ p).2 j.1 (by omega)];rfl});omega);rcases F with⟨j,q,R⟩;have hi':i < a.d:=s;refine⟨(fP a.b a.f).getD j ap,?_,by rw[g j q i,aN hi'];exact R⟩;simp only[cH,fP,aD,bb (show j<((bu a.b).map _).length by simp[q]),bg,du,fj];exact dH.mpr ⟨j,dy.mpr q,rfl⟩}
   . simp only[cH,fP,gX,l9]
     have v:(∑j∈be a.b,(R3.mk ((a.f.getD 0 ap).b j) ((a.f.getD 1 ap).b j) ((a.f.getD 2 ap).b j)).c) =
       ∑i∈be a.d,(a.f.getD i ap).c:=by
      have hl:∀j∈be a.b,(R3.mk ((a.f.getD 0 ap).b j) ((a.f.getD 1 ap).b j) ((a.f.getD 2 ap).b j)).c =
        ∑i∈be a.d,Y ((a.f.getD i ap).b j):=by
       intro j q;simp only[d6]at q;have t:(R3.mk ((a.f.getD 0 ap).b j) ((a.f.getD 1 ap).b j) ((a.f.getD 2 ap).b j)).c=∑i∈be 3,Y ((a.f.getD i ap).b j):=(by simp[R3.c,fS]);rw[t,show 3=a.d+(3-a.d)by have:=e.2.1;omega,im]
       have m:∑x∈be (3-a.d),Y ((a.f.getD (a.d+x) ap).b j)=0:=by
        apply aX;intro x _;rw[aD,jl (by rw[b.1];omega),jY]
        match j with | 0 | 1 | 2 | _+3=>rfl
       rw[m,aY]
      have A:∀i∈be a.d,(a.f.getD i ap).c=∑j∈be a.b,Y ((a.f.getD i ap).b j):=(by intro i s;simp only[d6]at s;have t:(a.f.getD i ap).c=∑j∈be 3,Y ((a.f.getD i ap).b j):=(by simp[R3.c,fS,R3.b]);rw[t,show 3=a.b+(3-a.b)by have:=e.2.2.2.1;omega,im];have p:a.f.getD i ap∈a.f:=(by have u:i < a.f.length:=(by rw[b.1];exact s);simp only[aD,bb u,bg];exact bK u);have m:∑x∈be (3-a.b),Y ((a.f.getD i ap).b (a.b+x))=0:=(by apply aX;intro x _;rw[(b.2.1 _ p).2 (a.b+x) (by omega)];rfl);rw[m,aY]);rw[ao rfl hl,dY,ao rfl (fun i s=>(A i s).symm)]
     simp only[iX];rw[v,<-b.2.2.2];have I:(cl fun i:K a.d=>(a.f.getD i.1 ap).c)=a.f.map R3.c:=(by apply ej (by simp[b.1]);intro i a5 P;simp only[eM,du,aD,bb (by simpa using P),bg]);rw[<-I,kv,gw (fun i=>(a.f.getD i ap).c)]
 . unfold fz;simp only[cq,cd,k3,dy,d7,gy,gW,d9];have z:(D (cH a).d (cH a).e).length=(D a.b a.c).length:=rfl;have E:(D (cH a).b (cH a).c).length=(D a.d a.e).length:=rfl;rw[z,E];refine⟨⟨y.1.2,y.1.1⟩,fun r A c hc=>?_⟩;rw[ib k a1 a e r c A hc];have a0:=y.2 c hc r A;rcases a0 with (((h|h)|h)|h)|h;{exact ai (ai (ak h))};{exact ai (ak h)};{exact ai (ai (ai (ai h)))};{exact ai (ai (ai (ak h)))};{exact ak h}
lemma ic (k:Z)(d:k<=3)(a:bp)(b:de k a):bz (cv a)=cG (bz a):=by have i:=b.2.2.2.2.2.2.2;unfold fz at i;simp only[cq,cd]at i;have q:2<=(D a.d a.e).length:=i.1.1;have s:2<=(D a.b a.c).length:=i.1.2;have g:(D a.b a.c.reverse).length=(D a.b a.c).length:=(by rw[fp a.b a.c.reverse (by simp[b.2.2.2.2.2.2.1]),jn,<-fp a.b a.c b.2.2.2.2.2.2.1]);have f:D (cv a).d (cv a).e=D a.d a.e:=rfl;have e:D (cv a).b (cv a).c=D a.b a.c.reverse:=rfl;have j:bG (cv a)=(bG a).map km:=(by apply ej (by simp[bG,f]);intro r m u;have t:r<(D a.d a.e).length:=(by simp[bG,f]at m;exact m);simp only[bG,du,fj,f,e,g];cases(D a.d a.e).getD r G with | none=>rfl | some _=>simp only[km,fA k d a b r 0 (by omega),fA k d a b r ((D a.b a.c).length-1) (by omega),ia k d a b r 0 (by omega),ia k d a b r ((D a.b a.c).length-1) (by omega),iW,fh]);have l:bj (cv a)=(bj a).reverse:=(by apply ej (by simp[bj,e,g]);intro c n o;have h:c<(D a.b a.c).length:=(by simp[bj,e,g]at n;exact n);simp only[bj,nu,cs,List.length_range,du,fj,f,e,g];rw[me a.b a.c b.2.2.2.2.2.2.1 c h];cases(D a.b a.c).getD ((D a.b a.c).length-1 - c) G with | none=>rfl | some _=>simp only[iu,fA k d a b 0 c h,fA k d a b ((D a.d a.e).length-1) c h,ia k d a b 0 c h,ia k d a b ((D a.d a.e).length-1) c h];have p:(decide (0 < c)&&decide (c+1<(D a.b a.c).length))=(decide (0<(D a.b a.c).length-1 - c)&&decide ((D a.b a.c).length-1 - c+1<(D a.b a.c).length)):=(by apply k2.mpr;simp only[cq,cd];omega);simp only[p]);unfold bz cG;dsimp only;rw[j,l,rA,rB,f,e,g];simp only[fA k d a b 0 0 (by omega),fA k d a b 0 ((D a.b a.c).length-1) (by omega),fA k d a b ((D a.d a.e).length-1) 0 (by omega),fA k d a b ((D a.d a.e).length-1) ((D a.b a.c).length-1) (by omega),ia k d a b 0 0 (by omega),ia k d a b 0 ((D a.b a.c).length-1) (by omega),ia k d a b ((D a.d a.e).length-1) 0 (by omega),ia k d a b ((D a.d a.e).length-1) ((D a.b a.c).length-1) (by omega),iW,fh]
lemma gm (k:Z)(d:k<=3)(a:bp)(b:de k a):bz (cH a)=d5 (bz a):=by have g:=b.2.2.2.2.2.2.2;unfold fz at g;simp only[cq,cd]at g;have p:2<=(D a.d a.e).length:=g.1.1;have q:2<=(D a.b a.c).length:=g.1.2;have f:D (cH a).d (cH a).e=D a.b a.c:=rfl;have e:D (cH a).b (cH a).c=D a.d a.e:=rfl;have j:bG (cH a)=bj a:=(by apply ej (by simp[bG,bj,f]);intro c n o;have h:c<(D a.b a.c).length:=(by simp[bG,f]at n;exact n);simp only[bG,bj,du,fj,f,e];cases(D a.b a.c).getD c G with | none=>rfl | some _=>simp only[ed k d a b c 0 h (by omega),ed k d a b c ((D a.d a.e).length-1) h (by omega),ib k d a b c 0 h (by omega),ib k d a b c ((D a.d a.e).length-1) h (by omega)]);have l:bj (cH a)=bG a:=(by apply ej (by simp[bG,bj,e]);intro r m s;have i:r<(D a.d a.e).length:=(by simp[bj,e]at m;exact m);simp only[bG,bj,du,fj,f,e];cases(D a.d a.e).getD r G with | none=>rfl | some _=>simp only[ed k d a b 0 r (by omega) i,ed k d a b ((D a.b a.c).length-1) r (by omega) i,ib k d a b 0 r (by omega) i,ib k d a b ((D a.b a.c).length-1) r (by omega) i]);unfold bz d5;dsimp only;rw[j,l,f,e];simp only[ed k d a b 0 0 (by omega) (by omega),ed k d a b 0 ((D a.d a.e).length-1) (by omega) (by omega),ed k d a b ((D a.b a.c).length-1) 0 (by omega) (by omega),ed k d a b ((D a.b a.c).length-1) ((D a.d a.e).length-1) (by omega) (by omega),ib k d a b 0 0 (by omega) (by omega),ib k d a b 0 ((D a.d a.e).length-1) (by omega) (by omega),ib k d a b ((D a.b a.c).length-1) 0 (by omega) (by omega),ib k d a b ((D a.b a.c).length-1) ((D a.d a.e).length-1) (by omega) (by omega)]
lemma td (k m:Z)(A:k<=3)(a:bp)(f:de k a)(n:bF (D a.d a.e) m)(b:bF (D a.b a.c) m):bq (cv a) n.1 b.1.reverse (m:=m)=j8 (bq a n.1 b.1 (m:=m)):=by
 funext i j;simp only[bq,j8,cv];have g:=ou 0 a.b a.c f.2.2.2.2.2.2.1;simp only[fE]at g;have c:(ay (D a.b a.c) b.1).length=m:=by rw[mm _ _ b.2.1,b.2.2.1]
 have e:ay (D a.b a.c.reverse) b.1.reverse=(ay (D a.b a.c) b.1).reverse.map (fX fun x=>a.b-1 - x):=by
  conv_lhs=>rw[D,<-g,<-su]
  rw[<-D,<-sv _ _ b.2.1]
 rw[e];have u:j.1<((ay (D a.b a.c) b.1).reverse.map (fX fun x=>a.b-1 - x)).length:=(by rw[cs,wX,c];exact j.2);rw[aD (l:=(ay (D a.b a.c) b.1).reverse.map _),bb u,bg,du,nu];have d:(ay (D a.b a.c) b.1)[(ay (D a.b a.c) b.1).length-1 - j.1]'(by omega)=(ay (D a.b a.c) b.1).getD j.rev.1 G:=(by rw[aD,bb (by rw[c];exact j.rev.2),bg];congr 1;simp only[q8,c];omega);rw[d];cases B:(ay (D a.d a.e) n.1).getD i.1 G with
 | none=>rfl
 | some y=>
  cases z:(ay (D a.b a.c) b.1).getD j.rev.1 G with
  | none=>rfl
  | some r=>
   have h:=b.b;obtain⟨q,w,_,_,o⟩:=fJ (D a.b a.c) b.1 b.2.1 h j.rev.1 (by rw[b.2.2.1];exact j.rev.2);rw[z]at o;have s:r < a.b:=(by have:=((dC 0 a.b a.c f.2.2.2.2.2.2.1).2 q w r o.symm).2;omega);have p:a.b<=3:=(by have:=f.2.2.2.1;omega);simp only[iu];by_cases t:y < a.f.length;{simp only[aD,lY,bb t,iu,bg];rw[R3.g a.b f.2.2.1 p _ (a.b-1 - r) (by omega),show a.b-1 - (a.b-1 - r)=r by omega]}
   . simp only[aD,lY];rw[jl (by omega)];simp only[lW,jY];have v:∀x,ap.b x=W:=fun x=>by match x with | 0 | 1 | 2 | _+3=>rfl
     rw[v,v]
lemma te (k m:Z)(w:k<=3)(a:bp)(e:de k a)(b:bF (D a.d a.e) m)(c:bF (D a.b a.c) m):bq (cH a) c.1 b.1 (m:=m)=kO (bq a b.1 c.1 (m:=m)):=by funext i j;simp only[bq,kO,cH];cases v:(ay (D a.b a.c) c.1).getD i.1 G with | none=>cases(ay (D a.d a.e) b.1).getD j.1 G<;>rfl | some r=>{cases t:(ay (D a.d a.e) b.1).getD j.1 G with | none=>rfl | some n=>have g:=b.b;have f:=c.b;obtain⟨p,x,_,_,l⟩:=fJ (D a.d a.e) b.1 b.2.1 g j.1 (by rw[b.2.2.1];exact j.2);obtain⟨q,u,_,_,h⟩:=fJ (D a.b a.c) c.1 c.2.1 f i.1 (by rw[c.2.2.1];exact i.2);rw[t]at l;rw[v]at h;have o:n < a.d:=(by have:=((dC 0 a.d a.e e.2.2.2.2.2.1).2 p x n l.symm).2;omega);have d:r < a.b:=(by have:=((dC 0 a.b a.c e.2.2.2.2.2.2.1).2 q u r h.symm).2;omega);have s:n<3:=(by have:=e.2.1;omega);simp only[fP,aD,bb (show r<((bu a.b).map _).length by simp[d]),bg,du,fj];interval_cases n<;>simp[R3.b]}
def vk (a:Z)(g:J U)(e:g.length=a+1)(m:Z):bF (D a g) m ≃ bF (D a g.reverse) m:=by
 have n:(D a g.reverse).length=(D a g).length:=by rw[fp a g.reverse (by simp[e]),jn,<-fp a g e]
 have b:∀(p:J U)(q:p.length=a+1)(c:bF (D a p) m),c.1.reverse.length=(D a p.reverse).length/\c.1.reverse.sum=m/\∀i (k:i<(D a p.reverse).length),match(D a p.reverse)[i]'k with
    | none=>1<=c.1.reverse.getD i 0
    | some _=>c.1.reverse.getD i 0=1:=by
  intro p q c;have o:(D a p.reverse).length=(D a p).length:=(by rw[fp a p.reverse (by simp[q]),jn,<-fp a p q]);refine⟨by simp[c.2.1,o],by simp[c.2.2.1],fun i k=>?_⟩;have hi':i<(D a p).length:=(by omega);have f:=me a p q i hi';have l:=c.2.2.2 ((D a p).length-1 - i) (by omega);simp only[aD,bb k,bb (show(D a p).length-1 - i<(D a p).length by omega),bg]at f;rw[f];have d:c.1.reverse.getD i 0=c.1.getD ((D a p).length-1 - i) 0:=(by simp only[aD,bb (show i < c.1.reverse.length by simp[c.2.1];omega),bb (show(D a p).length-1 - i < c.1.length by rw[c.2.1];omega),bg,nu,c.2.1]);rw[d];cases j:(D a p)[(D a p).length-1 - i]'(by omega)<;>simpa[j]using l
 refine {
   toFun:=fun c=>⟨c.1.reverse,b g e c⟩
   invFun:=fun c=>
    have h:=b g.reverse (by simp[e]) c
    ⟨c.1.reverse,by simpa only[qu]using h⟩
   left_inv:=fun⟨_,_⟩=>b9 (qu _)
   right_inv:=fun⟨_,_⟩=>b9 (qu _) }
lemma ow (a:Z)(l:1<=a)(k:a<=3)(g:J U)(i:g.length=a+1):(2<=(D a g).length<->(2<=a||g.getD 0 W||g.getD a W)=V)/\∀b < a,∀r<(D a g).length,(D a g).getD r G=H b->((0 < r<->(0 < b||g.getD 0 W)=V)/\(r+1<(D a g).length<->(b+1 < a||g.getD a W)=V)/\(0 < r->(D a g).getD (r-1) G=if b==1 then(if !g.getD 1 W then H 0 else G)else if b==2 then(if !g.getD 2 W then H 1 else G)else G)/\(r+1<(D a g).length->(D a g).getD (r+1) G=if b==0 then(if 1 < a&&!g.getD 1 W then H 1 else G)else if b==1 then(if 2 < a&&!g.getD 2 W then H 2 else G)else G)):=by interval_cases a;{rcases g with _|⟨f,_|⟨e,_|_⟩⟩<;>simp at i;cases f<;>cases e<;>refine⟨by decide,fun b d r c=>?_⟩<;>(simp only[D,aj,aI,↓ag,bx,lI]at c;interval_cases b;interval_cases r<;>decide)};{rcases g with _|⟨f,_|⟨e,_|⟨h,_|_⟩⟩⟩<;>simp at i;cases f<;>cases e<;>cases h<;>refine⟨by decide,fun b d r c=>?_⟩<;>(simp only[D,aj,aI,↓ag,bx,lI]at c;interval_cases b<;>interval_cases r<;>decide)};{rcases g with _|⟨f,_|⟨e,_|⟨h,_|⟨j,_|_⟩⟩⟩⟩<;>simp at i;cases f<;>cases e<;>cases h<;>cases j<;>refine⟨by decide,fun b d r c=>?_⟩<;>(simp only[D,aj,aI,↓ag,bx,lI]at c;interval_cases b<;>interval_cases r<;>decide)}
lemma vD (c e:Z)(a:J R3)(b d:J U)(h:(2<=c||b.getD 0 W||b.getD c W)=W):jO c e a b d=W:=by unfold jO;change((2<=c||b.getD 0 W||b.getD c W)&&_)=W;rw[h];rfl
lemma pr (k g l:Z)(v4:1<=k)(v3:k<=3)(p3:1<=g)(t0:g<=k)(n4:1<=l)(u0:l<=k)(d:J R3)(s:k6 k g l d)(i f:J U)(e1:i.length=g+1)(d4:f.length=l+1):jO g l d i f=fz ⟨g,l,d,i,f⟩:=by
 have p7:=ow g p3 (by omega) i e1;have p1:=ow l n4 (by omega) f d4
 have P:∀r c,0 < r->r+1<(D g i).length->0 < c->c+1<(D l f).length->aH ⟨g,l,d,i,f⟩ r c=W->bO ⟨g,l,d,i,f⟩ r c=V:=by
   intro r c R E S F s2;by_contra n1;have q:bO ⟨g,l,d,i,f⟩ r c=W:=dh.mpr n1;unfold bO at q;change((((decide (0 < r)&&(aH ⟨g,l,d,i,f⟩ (r-1) c==aH ⟨g,l,d,i,f⟩ r c))||(decide (r+1<(D g i).length)&&(aH ⟨g,l,d,i,f⟩ (r+1) c==aH ⟨g,l,d,i,f⟩ r c)))||(decide (0 < c)&&(aH ⟨g,l,d,i,f⟩ r (c-1)==aH ⟨g,l,d,i,f⟩ r c)))||(decide (c+1<(D l f).length)&&(aH ⟨g,l,d,i,f⟩ r (c+1)==aH ⟨g,l,d,i,f⟩ r c)))=W at q;rw[s2]at q;simp only[fV,gW,d9,nB]at q;have hT:∀r' c',aH ⟨g,l,d,i,f⟩ r' c'≠W->∃m o,(D g i).getD r' G=H m/\(D l f).getD c' G=H o/\m < g/\o < l/\(d.getD m ap).b o=V:=(by intro r' c' l0;have n:aH ⟨g,l,d,i,f⟩ r' c'=V:=Bool.eq_true_of_not_eq_false l0;unfold aH at n;dsimp only at n;cases v5:(D g i).getD r' G with | none=>rw[v5]at n;cases n | some m=>{cases v6:(D l f).getD c' G with | none=>rw[v5,v6]at n;cases n | some o=>rw[v5,v6]at n;dsimp only at n;have d3:m < g:=(by by_contra h8;have hz:d.getD m ap=ap:=(by rw[aD,jl (by rw[s.1];omega),jY]);rw[hz]at n;match o with | 0 | 1 | 2 | _+3=>cases n);have m2:o < l:=(by by_contra h8;have c1:d.getD m ap∈d:=(by have a6:m < d.length:=(by rw[s.1];exact d3);simp only[aD,bb a6,bg];exact bK a6);rw[(s.2.1 _ c1).2 o (by omega)]at n;cases n);exact⟨m,o,rfl,rfl,d3,m2,n⟩});have hu:aH ⟨g,l,d,i,f⟩ (r-1) c≠W:=(by rcases q.1.1.1 with h|h;exact absurd R h;exact h);have hd:aH ⟨g,l,d,i,f⟩ (r+1) c≠W:=(by rcases q.1.1.2 with h|h;exact absurd E h;exact h);have hl:aH ⟨g,l,d,i,f⟩ r (c-1)≠W:=(by rcases q.1.2 with h|h;exact absurd S h;exact h);have v5:aH ⟨g,l,d,i,f⟩ r (c+1)≠W:=(by rcases q.2 with h|h;exact absurd F h;exact h);obtain⟨a1,h7,m3,s1,p0,u1,h6⟩:=hT (r-1) c hu;obtain⟨e4,ci0',g3,r0,q1,_,h5⟩:=hT (r+1) c hd;obtain⟨a2,g1,e3,n2,p6,v2,m1⟩:=hT r (c-1) hl;obtain⟨ri0',p5,L,q0,_,v1,n0⟩:=hT r (c+1) v5;rw[e3]at L;cases L;unfold D at E F m3 s1 g3 r0 e3 n2 q0;have A:=(dC 0 g i e1).1;have e2:=(dC 0 l f d4).1;have h0:a1≠a2:=(by intro N;subst N;obtain⟨_,_,p⟩:=A a1 (cw _) (by omega);have:=(p (r-1) ⟨by omega,m3⟩).trans (p r ⟨by omega,e3⟩).symm;omega);have h9:a2≠e4:=(by intro N;subst N;obtain⟨_,_,p⟩:=A a2 (cw _) (by omega);have:=(p r ⟨by omega,e3⟩).trans (p (r+1) ⟨by omega,g3⟩).symm;omega);have l1:a1≠e4:=(by intro N;subst N;obtain⟨_,_,p⟩:=A a1 (cw _) (by omega);have:=(p (r-1) ⟨by omega,m3⟩).trans (p (r+1) ⟨by omega,g3⟩).symm;omega);have p4:g1≠p5:=(by intro N;subst N;obtain⟨_,_,p⟩:=e2 g1 (cw _) (by omega);have:=(p (c-1) ⟨by omega,n2⟩).trans (p (c+1) ⟨by omega,q0⟩).symm;omega);have p2:g=3:=(by omega);have l2:d.length=3:=(by rw[s.1,p2]);rcases d with _|⟨x0,_|⟨x1,_|⟨x2,_|_⟩⟩⟩<;>simp at l2;have c0:∀(x:R3)(j:Z),j<3->x.b j=V->1<=x.c:=by intro⟨a,b,c'⟩ j hj h;interval_cases j<;>simp[R3.b]at h<;>(simp[R3.c,h,Y];try omega)
   have k1:∀(x:R3)(j1 j2:Z),j1<3->j2<3->j1≠j2->x.b j1=V->x.b j2=V->2<=x.c:=by intro⟨a,b,c'⟩ j1 j2 a4 a3 l0 h1 h2;interval_cases j1<;>interval_cases j2<;>simp[R3.b]at l0 h1 h2<;>(simp[R3.c,h1,h2,Y];try omega)
   have r2:=c0 _ h7 (by omega) h6;have q2:=c0 _ ci0' (by omega) h5;have r4:=k1 _ g1 p5 (by omega) (by omega) p4 m1 n0;have p8:=s.2.2.2;simp only[cb,dN,dx,ku,aY]at p8;have hri0':a2<3:=(by omega);have hri1':a1<3:=(by omega);have hri2':e4<3:=(by omega);interval_cases a2<;>interval_cases a1<;>interval_cases e4<;>simp at h0 h9 l1 r2 q2 r4<;>omega
 have t:∀m<3,∀o<3,mN g l (d.getD 0 ap) (d.getD 1 ap) (d.getD 2 ap) (i.getD 0 W) (i.getD 1 W) (i.getD 2 W) (i.getD g W) (f.getD 0 W) (f.getD 1 W) (f.getD 2 W) (f.getD l W) m o=V<->∀r<(D g i).length,∀c<(D l f).length,(D g i).getD r G=H m->(D l f).getD c G=H o->0 < r->r+1<(D g i).length->0 < c->c+1<(D l f).length->aH ⟨g,l,d,i,f⟩ r c=V->bO ⟨g,l,d,i,f⟩ r c=V:=by
   intro m f0 o g0;have d1:(if m==0 then d.getD 0 ap else if m==1 then d.getD 1 ap else d.getD 2 ap)=d.getD m ap:=(by interval_cases m<;>rfl);unfold mN;dsimp only;rw[d1];cases y:(d.getD m ap).b o with
   | false=>simp only[di,↓ag,true_iff];intro r _ c _ I hc _ _ _ _ n;unfold aH at n;simp only[I,hc,y]at n;cases n
   | true=>
    have z:m < g:=(by by_contra h8;have hz:d.getD m ap=ap:=(by rw[aD,jl (by rw[s.1];omega),jY]);rw[hz]at y;interval_cases o<;>cases y);have a0:o < l:=(by by_contra h8;have c1:d.getD m ap∈d:=(by have a6:m < d.length:=(by rw[s.1];exact z);simp only[aD,bb a6,bg];exact bK a6);rw[(s.2.1 _ c1).2 o (by omega)]at y;cases y);obtain⟨r,⟨c3,v⟩,f2⟩:=(dC 0 g i e1).1 m (cw _) (by omega);obtain⟨c,⟨c2,u⟩,f1⟩:=(dC 0 l f d4).1 o (cw _) (by omega);obtain⟨s0,r3,d2,b3⟩:=p7.2 m z r c3 v;obtain⟨s3,r1,b4,b0⟩:=p1.2 o a0 c c2 u;have B:aH ⟨g,l,d,i,f⟩ r c=V:=(by unfold aH D;dsimp only;rw[v,u];exact y);simp only[d8,aI,↓ag];have w:(((0 < m||i.getD 0 W)&&(m+1 < g||i.getD g W))&&((0 < o||f.getD 0 W)&&(o+1 < l||f.getD l W)))=V<->0 < r/\r+1<(D g i).length/\0 < c/\c+1<(D l f).length:=(by simp only[cq,s0,r3,s3,r1,nE]);by_cases T:(((0 < m||i.getD 0 W)&&(m+1 < g||i.getD g W))&&((0 < o||f.getD 0 W)&&(o+1 < l||f.getD l W)))=V;{simp only[T,d8,aI,↓ag];obtain⟨R,E,S,F⟩:=w.mp T;have m4:bO ⟨g,l,d,i,f⟩ r c=((if m==1 then !i.getD 1 W&&(d.getD 0 ap).b o else if m==2 then !i.getD 2 W&&(d.getD 1 ap).b o else W)||(if m==0 then 1 < g&&!i.getD 1 W&&(d.getD 1 ap).b o else if m==1 then 2 < g&&!i.getD 2 W&&(d.getD 2 ap).b o else W)||(if o==1 then !f.getD 1 W&&(d.getD m ap).f else if o==2 then !f.getD 2 W&&(d.getD m ap).d else W)||(if o==0 then 1 < l&&!f.getD 1 W&&(d.getD m ap).d else if o==1 then 2 < l&&!f.getD 2 W&&(d.getD m ap).e else W)):=(by unfold bO;simp only[B,R,E,S,F,decide_true,Bool.true_and,beq_true];have h6:aH ⟨g,l,d,i,f⟩ (r-1) c=(if m==1 then !i.getD 1 W&&(d.getD 0 ap).b o else if m==2 then !i.getD 2 W&&(d.getD 1 ap).b o else W):=(by unfold aH;dsimp only;rw[d2 R];unfold D;rw[u];interval_cases m;{rfl};{cases i.getD 1 W<;>simp};{cases i.getD 2 W<;>simp});have h5:aH ⟨g,l,d,i,f⟩ (r+1) c=(if m==0 then 1 < g&&!i.getD 1 W&&(d.getD 1 ap).b o else if m==1 then 2 < g&&!i.getD 2 W&&(d.getD 2 ap).b o else W):=(by unfold aH;dsimp only;rw[b3 E];unfold D;rw[u];interval_cases m;{cases decide (1 < g)&&!i.getD 1 W<;>simp};{cases decide (2 < g)&&!i.getD 2 W<;>simp};{rfl});have m1:aH ⟨g,l,d,i,f⟩ r (c-1)=(if o==1 then !f.getD 1 W&&(d.getD m ap).f else if o==2 then !f.getD 2 W&&(d.getD m ap).d else W):=(by unfold aH;dsimp only;rw[b4 S];unfold D;rw[v];interval_cases o;{rfl};{cases f.getD 1 W<;>simp[R3.b]};{cases f.getD 2 W<;>simp[R3.b]});have n0:aH ⟨g,l,d,i,f⟩ r (c+1)=(if o==0 then 1 < l&&!f.getD 1 W&&(d.getD m ap).d else if o==1 then 2 < l&&!f.getD 2 W&&(d.getD m ap).e else W):=(by unfold aH;dsimp only;rw[b0 F];unfold D;rw[v];interval_cases o;{cases decide (1 < l)&&!f.getD 1 W<;>simp[R3.b]};{cases decide (2 < l)&&!f.getD 2 W<;>simp[R3.b]};{rfl});rw[h6,h5,m1,n0]);rw[<-m4];constructor;{intro n1 r' v5 c' v6 b1 b2 _ _ _ _ _;have a8:r'=r:=f2 r' ⟨v5,b1⟩;have c4:c'=c:=f1 c' ⟨v6,b2⟩;subst a8;subst c4;exact n1};{intro a7;exact a7 r c3 c c2 v u R E S F B}}
    . have h3:(((0 < m||i.getD 0 W)&&(m+1 < g||i.getD g W))&&((0 < o||f.getD 0 W)&&(o+1 < l||f.getD l W)))=W:=
       dh.mpr T
      simp only[h3,di,↓ag,true_iff];intro r' v5 c' v6 b1 b2 R E S F _;have a8:r'=r:=f2 r' ⟨v5,b1⟩;have c4:c'=c:=f1 c' ⟨v6,b2⟩;subst a8;subst c4;exact absurd (w.mpr ⟨R,E,S,F⟩) T
 apply k2.mpr;unfold jO fz;dsimp only;simp only[cq,cd,k3,dy,d7,gy,gW,d9,p7.1,p1.1];constructor
 . rintro⟨h4,g2,s6,t3,u2,s4,t2,t1,s5,t4,v0⟩;refine⟨⟨h4,g2⟩,fun r I c hc=>?_⟩;by_cases d0:0 < r;swap;· left;left;left;left;exact d0
   by_cases a5:r+1<(D g i).length;swap;· left;left;left;right;exact a5
   by_cases a4:0 < c;swap;· left;left;right;exact a4
   by_cases a3:c+1<(D l f).length;swap;· left;right;exact a3
   right;cases n:aH ⟨g,l,d,i,f⟩ r c with | false=>exact P r c d0 a5 a4 a3 n | true=>{have hvt':=n;unfold aH at hvt';dsimp only at hvt';cases L:(D g i).getD r G with | none=>rw[L]at hvt';cases hvt' | some m=>{cases k0:(D l f).getD c G with | none=>rw[L,k0]at hvt';cases hvt' | some o=>have z:m < g:=(by have:=((dC 0 g i e1).2 r I m L).2;omega);have a0:o < l:=(by have:=((dC 0 l f d4).2 c hc o k0).2;omega);have f0:m<3:=(by omega);have g0:o<3:=(by omega);have n3:_:=(t m f0 o g0).mp (by interval_cases m<;>interval_cases o<;>assumption);exact n3 r I c hc L k0 d0 a5 a4 a3 n}}
 . rintro⟨⟨h4,g2⟩,a7⟩
   have e:∀m<3,∀o<3,_:=fun m d3 o hci'=>
    (t m d3 o hci').mpr fun r I c hc _ _ d0 a5 a4 a3 _=>(by rcases a7 r I c hc with (((h|h)|h)|h)|h<;>first|exact absurd d0 h|exact absurd a5 h|exact absurd a4 h|exact absurd a3 h|exact h)
   exact⟨h4,g2,e 0 (by omega) 0 (by omega),e 0 (by omega) 1 (by omega),e 0 (by omega) 2 (by omega),e 1 (by omega) 0 (by omega),e 1 (by omega) 1 (by omega),e 1 (by omega) 2 (by omega),e 2 (by omega) 0 (by omega),e 2 (by omega) 1 (by omega),e 2 (by omega) 2 (by omega)⟩
lemma r8 (k:Z)(i:1<=k)(n:k<=3):k7 k=eF k:=by unfold k7 eF;apply nv;intro b m;simp only[dy]at m;apply nv;intro e o;simp only[dy]at o;apply nv;intro d g;have f:=(mC k (b+1) (e+1) i (by omega) (by omega) (by omega) (by omega) d).mp g;apply nv;intro h q;have c:=(jc (b+1+1) h).mp q;by_cases r:(2<=b+1||h.getD 0 W||h.getD (b+1) W)=V;{simp only[r,d8,aI,↓ag];apply List.filterMap_congr;intro l j;have a:=(jc (e+1+1) l).mp j;rw[pr k (b+1) (e+1) i n (by omega) (by omega) (by omega) (by omega) d f h l c a]};{have p:(2<=b+1||h.getD 0 W||h.getD (b+1) W)=W:=dh.mpr r;simp only[p,di,↓ag];symm;rw[List.filterMap_eq_nil_iff];intro l j;have a:=(jc (e+1+1) l).mp j;rw[<-pr k (b+1) (e+1) i n (by omega) (by omega) (by omega) (by omega) d f h l c a,vD _ _ _ _ _ p];rfl}
lemma oF (k m:Z)(f:1<=k)(a:k<=3)(g:2<=m)(c:bp)(b:de k c):bX (5-k) m (cG (bz c))=bX (5-k) m (bz c)/\bX (5-k) m (d5 (bz c))=bX (5-k) m (bz c):=by refine⟨?_,?_⟩;{rw[<-ic k a c b,<-kq k m f a g _ (pH k a c b),<-kq k m f a g c b];apply ao rfl;intro d _;symm;refine gr (vk c.b c.c b.2.2.2.2.2.2.1 m) _ _ (fun e=>?_);change dq m (bq c d.1 e.1)=dq m (bq (cv c) d.1 e.1.reverse);rw[td k m a c b d e,rJ]};{rw[<-gm k a c b,<-kq k m f a g _ (pI k a c b),<-kq k m f a g c b,dY];apply ao rfl;intro d _;apply ao rfl;intro e _;rw[te k m a c b d e,rK]}
lemma qL (k m:Z)(e:1<=k)(a:k<=3)(o:2<=m):PM k m=Q (iO k) (fun p=>p.2*bX (5-k) m p.1):=by
 rw[nW k m o,vY k m e a o,<-dw]
 have n:∀s∈(eF k).map bz,bX (5-k) m (dQ s).1=bX (5-k) m s:=by
  intro s j;rw[dH]at j;rcases j with⟨b,d,rfl⟩;have c:=(jE k e a b).mp d
  have q:∀s,de k s->de k (cv s)/\bX (5-k) m (cG (bz s))=bX (5-k) m (bz s):=
   fun s j=>⟨pH k a s j,(oF k m e a o s j).1⟩
  have t:∀s,de k s->de k (cH s)/\bX (5-k) m (d5 (bz s))=bX (5-k) m (bz s):=
   fun s j=>⟨pI k a s j,(oF k m e a o s j).2⟩
  have ⟨hskH,eH⟩:=q b c;have ⟨hskT,eT⟩:=t b c;have ⟨hskHT,eHT'⟩:=q _ hskT;have h:bX (5-k) m (cG (d5 (bz b)))=bX (5-k) m (bz b):=(by rw[<-gm k a b c];exact eHT'.trans (by rw[gm k a b c];exact eT));have ⟨hskTHT,eV'⟩:=t _ hskHT;have r:bX (5-k) m (fe (bz b))=bX (5-k) m (bz b):=(by change bX (5-k) m (d5 (cG (d5 (bz b))))=_;rw[<-gm k a b c,<-ic k a _ hskT];exact eV'.trans (by rw[ic k a _ hskT,gm k a b c];exact h));have ⟨_,eHV'⟩:=q _ hskTHT;have l:bX (5-k) m (cG (fe (bz b)))=bX (5-k) m (bz b):=(by change bX (5-k) m (cG (d5 (cG (d5 (bz b)))))=_;rw[<-gm k a b c,<-ic k a _ hskT,<-gm k a _ hskHT];exact eHV'.trans (by rw[gm k a _ hskHT,ic k a _ hskT,gm k a b c];exact r));have ⟨hskTH,eVT'⟩:=t _ hskH;have i:bX (5-k) m (fe (d5 (bz b)))=bX (5-k) m (bz b):=(by change bX (5-k) m (d5 (cG (bz b)))=_;rw[<-ic k a b c];exact eVT'.trans (by rw[ic k a b c];exact eH));have ⟨_,eHVT'⟩:=q _ hskTH;have f:bX (5-k) m (cG (fe (d5 (bz b))))=bX (5-k) m (bz b):=(by change bX (5-k) m (cG (d5 (cG (bz b))))=_;rw[<-ic k a b c,<-gm k a _ hskH];exact eHVT'.trans (by rw[gm k a _ hskH,ic k a b c];exact i));exact rp (fun x=>bX (5-k) m x=bX (5-k) m (bz b)) (bz b) rfl eH r l eT h i f
 unfold iO;rw[r8 k e a];have g:((eF k).map bz).map dQ=(eF k).map (fun b=>dQ (kn b)):=(by rw[gX];rfl);rw[<-g];exact(vW dQ ((eF k).map bz) (bX (5-k) m) n).symm
lemma gg (f:U->U->U->U->aq)(g c d b a e:U)(h:d=V->g≠c)(i:e=V->b≠a):(et f).c g c d b a e=(aB f).c g c d b a e:=by cases g<;>cases c<;>cases d<;>cases b<;>cases a<;>cases e<;>first|rfl|exact absurd rfl (h rfl)|exact absurd rfl (i rfl)
lemma C4.p (c:C4)(h:c.k=V):c.e≠c.b:=by rcases c with⟨a,b,c',d⟩;cases a<;>cases b<;>cases c'<;>cases d<;>simp[C4.k]at h ⊢
lemma C4.o (c:C4)(h:c.j=V):c.d≠c.b:=by rcases c with⟨a,b,c',d⟩;cases a<;>cases b<;>cases c'<;>cases d<;>simp[C4.j]at h ⊢
lemma C4.q (c:C4):c.sum<=4:=by rcases c with⟨a,b,c',d⟩;cases a<;>cases b<;>cases c'<;>cases d<;>decide
lemma j6 (m:Z)(t:2<=m):ZM m=fs m:=by
 classical
 unfold ZM;rw[nW 0 m t];let C0:aM m:=fun _ _=>W;have f:aS C0=0:=by unfold aS C0;simp[Y]
 have b:∀i j:K m,aV C0 i j=V:=fun i j=>
  oL t C0 i j (fun _=>rfl)
 have g:fk C0:=fun i j _ _ _ _=>b i j;have u:∀C:aM m,aS C=0->C=C0:=(by intro C h0;funext i j;unfold aS at h0;have hi:=nb.mp h0 i (aU i);have T:=nb.mp hi j (aU j);cases hb:C i j with | false=>rfl | true=>rw[hb]at T;simp[Y]at T);have d:(∑C:{C:aM m // aS C=0/\fk C},dq m C.1)=dq m C0:=(by rw[kz ⟨C0,f,g⟩];{intro x _ R;exact absurd (b9 (u x.1 x.2.1)) R};{intro N;exact absurd (aU _) N});rw[d];have e:=oA 0 m t (by omega) C0 f g;dsimp only at e;have z:dU t C0=fun _=>W:=(by funext i;unfold dU;simp[b]);have y:dV t C0=fun _=>W:=(by funext i;unfold dV;simp[b]);have w:dW t C0=fun _=>W:=(by funext j;unfold dW;simp[b]);have A:dT t C0=fun _=>W:=by funext j;unfold dT;simp[b]
 have L:∀E B F I,cZ (fun c=>if c=0 then E else B) F I (by omega:1<=m) (fun _=>W) (fun _=>W)=ch (m-1) (cX E B F I W W):=fun E B F I=>
  mM (fun c=>if c=0 then E else B) F I m (by omega)
 simp only[z,y,w,A,C0,b,d8,L]at e;rw[e,jt];unfold fs;set s:U->U->U->U->aq:=fun E B F I=>ch (m-1) (cX E B F I W W)
 have r:∀l:J Z,Q (l.map cN) (b5 5 [(aB s,aB s,1)] [(aB s,aB s,1)] W W W W W W W W) =
   Q l (fun n=>ke (et s) (cN n)):=by
  intro l;induction l with | nil=>rfl | cons n ns ih=>{simp only[cb,Q,ih];congr 1;rcases hq:cN n with⟨o,p,h,q⟩;rw[oE];have S:(decide (o.sum>5)||decide (p.sum>5)||decide (h.sum>5)||decide (q.sum>5))=W:=(by have:=o.q;have:=p.q;have:=h.q;have:=q.q;simp only[fV,d9];omega);simp only[S,aI,↓ag,ke];have P:∀a v k,az a v W W k=jP a v k:=fun a v k=>(by cases a<;>rfl);simp only[P,gg s o.e o.b o.k h.e h.b h.k o.p h.p,gg s p.e p.b p.k q.e q.b q.k p.p q.p,gg s o.d o.b o.j p.d p.b p.j o.o p.o,gg s h.d h.b h.j q.d q.b q.j h.o q.o]}
 exact r fy
def aF (a d:Z)(f:Z->Z):Prop:=∃P:ab aa,P.natDegree<=d/\∀k,a<=k->(f k:aa)=P.eval (k:aa)
lemma aF.c (a d c:Z):aF a d (fun _=>c):=⟨bD (c:aa),by simp,fun _ _=>by simp⟩
lemma aF.b {d e c g:Z}(i:d<=e)(j:c<=g){f:Z->Z}(l:aF d c f):aF e g f:=by rcases l with⟨P,a,b⟩;exact⟨P,le_trans a j,fun k h=>b k (le_trans i h)⟩
lemma aF.add {c d:Z}{f g:Z->Z}(j:aF c d f)(l:aF c d g):aF c d (fun k=>f k+g k):=by
 rcases j with⟨P,m,e⟩;rcases l with⟨a,i,b⟩
 exact⟨P+a,(gC P a).trans (jo m i),fun k h=>by
  rw[qv,e k h,b k h,nw]⟩
lemma aF.mul {c h i:Z}{f g:Z->Z}(l:aF c h f)(m:aF c i g):aF c (h+i) (fun k=>f k*g k):=by
 rcases l with⟨P,n,d⟩;rcases m with⟨a,j,b⟩
 exact⟨P*a,io.trans (Nat.add_le_add n j),fun k e=>by
  rw[wp,d k e,b k e,lM]⟩
lemma aF.e {e d:Z}{f:Z->Z}(g:aF e d f):aF (e+1) d (fun k=>f (k-1)):=by
 rcases g with⟨P,h,c⟩
 have b:(cm-1:ab aa).natDegree<=1:=
   (wY _ _).trans (by simp)
 refine⟨P.comp (cm-1),?_,fun k i=>?_⟩
 . calc (P.comp (cm-1)).natDegree<=P.natDegree*(cm-1:ab aa).natDegree:=
     Polynomial.natDegree_comp_le
    _ <= d*1:=Nat.mul_le_mul h b
    _ = d:=Nat.mul_one d
 . have a:(k:aa)-1=((k-1:Z):aa):=(by rw[lL (by omega:1<=k)];simp);rw[Polynomial.eval_comp,pV,n6,Polynomial.eval_one,a];exact c (k-1) (by omega)
lemma aF.congr {a d:Z}{f g:Z->Z}(h:∀k,a<=k->f k=g k)(e:aF a d f):aF a d g:=by rcases e with⟨P,i,b⟩;exact⟨P,i,fun k c=>by rw[<-h k c];exact b k c⟩
lemma aF.h {a:Z}{f:Z->Z}(c:∀k,a<=k->f (k+1)=f k):aF a 0 f:=by refine⟨bD (f a:aa),by simp,fun k g=>?_⟩;simp only[n7];have b:∀d:Z,f (a+d)=f a:=(by intro d;induction d with | zero=>rfl | succ d e=>rw[show a+(d+1)=(a+d)+1 by omega,c (a+d) (by omega),e]);rw[show k=a+(k-a)by omega,b]
lemma aF.f {a:Z}{f g:Z->Z}(e:∀k,f (k+1)=f k+g k)(o:aF a 0 g):aF a 1 f:=by
 rcases o with⟨b,h,l⟩;have m:b=bD (b.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h);set c:=b.coeff 0;let P:ab aa:=bD ((f a:aa)-c*(a:aa))+bD c*cm
 have i:P.natDegree<=1:=by
  have p:(bD ((f a:aa)-c*(a:aa)):ab aa).natDegree<=1:=by rw[wZ];omega
  have n:(bD c*cm:ab aa).natDegree<=1:=
   io.trans (by simp)
  exact(gC _ _).trans (jo p n)
 refine⟨P,i,fun k r=>?_⟩
 have j:∀d:Z,(f (a+d):aa)=P.eval ((a+d:Z):aa):=by
  intro d;induction d with
  | zero=>simp[P]
  | succ d q=>
   rw[show a+(d+1)=(a+d)+1 by omega,e (a+d),qv,q,l (a+d) (by omega),m];simp only[P,nw,lM,n7,n6]
   push_cast;ring
 rw[show k=a+(k-a)by omega];exact j (k-a)
lemma aF.g {b:Z}{f g:Z->Z}(h:∀k,f (k+1)=f k+g k)(s:aF b 1 g):aF b 2 f:=by
 rcases s with⟨a,o,l⟩;have c:∀x:aa,a.eval x=a.coeff 0+a.coeff 1*x:=(by intro x;rw[Polynomial.eval_eq_sum_range' (show a.natDegree<2 by omega)];simp[fS]);set n:=a.coeff 0;set i:=a.coeff 1;set m:=(f b:aa)-(n-i/2)*(b:aa)-(i/2)*(b:aa)^2
 let P:ab aa:=
  bD m+bD (n-i/2)*cm+bD (i/2)*cm^2
 have e:P.natDegree<=2:=by
  have q:(bD m:ab aa).natDegree<=2:=by rw[wZ];omega
  have p:(bD (n-i/2)*cm:ab aa).natDegree<=2:=
   io.trans (by simp)
  have t:(bD (i/2)*cm^2:ab aa).natDegree<=2:=
   io.trans (by simp)
  exact(gC _ _).trans (jo ((gC _ _).trans (jo q p)) t)
 refine⟨P,e,fun k u=>?_⟩
 have j:∀d:Z,(f (b+d):aa)=P.eval ((b+d:Z):aa):=by
  intro d;induction d with
  | zero=>simp[P,m];ring
  | succ d r=>
   rw[show b+(d+1)=(b+d)+1 by omega,h (b+d),qv,r,l (b+d) (by omega),c];simp only[P,nw,lM,n7,n6,Polynomial.eval_pow]
   push_cast;ring
 rw[show k=b+(k-b)by omega];exact j (k-b)
lemma aF.d {c:Type}(s:ad c){b d:Z}(f:c->Z->Z)(e:∀i∈s,aF b d (f i)):aF b d (fun k=>∑i∈s,f i k):=by
 classical
 induction s using wm with | empty=>simpa using aF.c b d 0 | @insert a s g j=>have h:=e a (wn a s);have l:=j (fun i m=>e i (wo m));exact(h.add l).congr (fun k _=>by simp[pZ g])
lemma aF.sumList {b:Type}(l:J b){a d:Z}(f:b->Z->Z)(c:∀x∈l,aF a d (f x)):aF a d (fun k=>Q l (fun x=>f x k)):=by induction l with | nil=>exact aF.c a d 0 | cons x h e=>exact(c x cy).add (e (fun y g=>c y (cx x g)))
lemma oO (k:Z)(a:aq):ch (k+1) a=dK W W (ch k a):=by induction k generalizing a with | zero=>rfl | succ k b=>exact b (dK W W a)
lemma sQ (b0:aq):∀p n m o:U,∀b a:Z,b+a<=5->aF 6 ((b+a)/2) (fun k=>((ch k b0).g p n m o).b b a):=by
 let S (p n m o:U) (b a k:Z):Z:=((ch k b0).g p n m o).b b a
 let R (b a k:Z):Z:=
  S V V W W b a k+S W V W W b a k+S W V V W b a k+S V W W W b a k+S V W W V b a k
 have z:∀b a k,S W W W W b a (k+1)=S W W W W b a k+R b a k:=by intro b a k;simp only[S,R,oO,dK,aq.g,O.l];omega
 have w:∀b a k,b+a<=5->S V V W W b a (k+1)=(if 1<=b/\1<=a then S W W W W (b-1) (a-1) k+S V V W W (b-1) (a-1) k+S W V W W (b-1) (a-1) k+S W V W V (b-1) (a-1) k+S V W W W (b-1) (a-1) k+S V W V W (b-1) (a-1) k else 0) /\
   S W V W W b a (k+1)=(if 1<=a then S W V W W b (a-1) k+S W V W V b (a-1) k+S W V V W b (a-1) k+S W V V V b (a-1) k else 0) /\
   S W V W V b a (k+1)=(if 1<=a then S W W W W b (a-1) k else 0)/\S W V V W b a (k+1)=(if 1<=a then S V V W W b (a-1) k else 0)/\S W V V V b a (k+1)=(if 1<=a then S V W W W b (a-1) k else 0)/\S V W W W b a (k+1)=(if 1<=b then S V V W W (b-1) a k+S V W W W (b-1) a k+S V W W V (b-1) a k+S V W V W (b-1) a k+S V W V V (b-1) a k else 0) /\
   S V W W V b a (k+1)=0/\S V W V W b a (k+1)=(if 1<=b then S W W W W (b-1) a k+S W V W W (b-1) a k else 0)/\S V W V V b a (k+1)=0:=by
  intro b a k hc;simp only[S,oO,dK,aq.g,O.b7 _ hc,O.b5 _ hc,O.b6 _ hc,O.l,O.i,and_self]
 let u (t d s:Z):Prop:=∀p n m o b a,b+a=s->aF t d (S p n m o b a);let l (t d s:Z):Prop:=∀p n m o b a,b+a=s->¬(p=W/\n=W/\m=W/\o=W)->aF t d (S p n m o b a);let PR (t d s:Z):Prop:=∀b a,b+a=s->aF t d (R b a)
 have d0:∀{t d:Z}(g:Z->Z),aF t d g->∀(f:Z->Z),(∀k,f (k+1)=g k)->aF (t+1) d f:=fun g hg f hf=>
  hg.e.congr fun k T=>by conv_rhs=>rw[show k=(k-1)+1 by omega,hf]
 have y:∀(P:Prop)[Decidable P]{t d:Z}(f g:Z->Z),(∀k,f (k+1)=if P then g k else 0)->(P->aF t d g)->aF (t+1) d f:=(by intro P _ t d f g a8 hg;by_cases hp:P;{exact d0 g (hg hp) f fun k=>by rw[a8 k,aN hp]};{exact(aF.c (t+1) d 0).congr fun k T=>by rw[show k=(k-1)+1 by omega,a8 (k-1),aJ hp]});have j:∀t d s,1<=s->s<=5->u t d (s-1)->(2<=s->u t d (s-2))->l (t+1) d s:=by intro t d s d3 c3 x I p n m o b a e F;have i:=fun k=>w b a k (by omega);have r:∀f,(∀k,f k=0)->aF (t+1) d f:=fun f hf=>(aF.c (t+1) d 0).congr fun k _=>(hf k).symm;cases p<;>cases n<;>cases m<;>cases o;{exact absurd ⟨rfl,rfl,rfl,rfl⟩ F};{exact r _ fun k=>by simp[S,aq.g,O.i]};{exact r _ fun k=>by simp[S,aq.g,O.i]};{exact r _ fun k=>by simp[S,aq.g,O.i]};{exact y (1<=a) _ _ (fun k=>(i k).2.1) fun _=>(((x W V W W b (a-1) (by omega)).add (x W V W V b (a-1) (by omega))).add (x W V V W b (a-1) (by omega))).add (x W V V V b (a-1) (by omega))};{exact y (1<=a) _ _ (fun k=>(i k).2.2.1) fun _=>x W W W W b (a-1) (by omega)};{exact y (1<=a) _ _ (fun k=>(i k).2.2.2.1) fun _=>x V V W W b (a-1) (by omega)};{exact y (1<=a) _ _ (fun k=>(i k).2.2.2.2.1) fun _=>x V W W W b (a-1) (by omega)};{exact y (1<=b) _ _ (fun k=>(i k).2.2.2.2.2.1) fun _=>((((x V V W W (b-1) a (by omega)).add (x V W W W (b-1) a (by omega))).add (x V W W V (b-1) a (by omega))).add (x V W V W (b-1) a (by omega))).add (x V W V V (b-1) a (by omega))};{exact(aF.c (t+1) d 0).congr fun k T=>by rw[show k=(k-1)+1 by omega,(i (k-1)).2.2.2.2.2.2.1]};{exact y (1<=b) _ _ (fun k=>(i k).2.2.2.2.2.2.2.1) fun _=>(x W W W W (b-1) a (by omega)).add (x W V W W (b-1) a (by omega))};{exact(aF.c (t+1) d 0).congr fun k T=>by rw[show k=(k-1)+1 by omega,(i (k-1)).2.2.2.2.2.2.2.2]};{exact y (1<=b/\1<=a) _ _ (fun k=>(i k).1) fun d2=>(by have h2':=I (by omega);exact(((((h2' W W W W (b-1) (a-1) (by omega)).add (h2' V V W W (b-1) (a-1) (by omega))).add (h2' W V W W (b-1) (a-1) (by omega))).add (h2' W V W V (b-1) (a-1) (by omega))).add (h2' V W W W (b-1) (a-1) (by omega))).add (h2' V W V W (b-1) (a-1) (by omega)))};{exact r _ fun k=>by simp[S,aq.g,O.i]};{exact r _ fun k=>by simp[S,aq.g,O.i]};{exact r _ fun k=>by simp[S,aq.g,O.i]}
 have v:∀t d s,l t d s->PR t d s:=fun t d s h b a e=>
  ((((h V V W W b a e (by decide)).add (h W V W W b a e (by decide))).add (h W V V W b a e (by decide))).add (h V W W W b a e (by decide))).add
   (h V W W V b a e (by decide))
 have A:∀t d s,2<=s->s<=5->l t d (s-1)->u t d (s-2)->PR (t+1) d s:=by
  intro t d s d4 c3 x I b a e;have i:=fun k=>w b a k (by omega)
  exact((((y (1<=b/\1<=a) _ _ (fun k=>(i k).1) fun _=>(((((I W W W W (b-1) (a-1) (by omega)).add (I V V W W (b-1) (a-1) (by omega))).add (I W V W W (b-1) (a-1) (by omega))).add (I W V W V (b-1) (a-1) (by omega))).add (I V W W W (b-1) (a-1) (by omega))).add (I V W V W (b-1) (a-1) (by omega))).add (y (1<=a) _ _ (fun k=>(i k).2.1) fun _=>(((x W V W W b (a-1) (by omega) (by decide)).add (x W V W V b (a-1) (by omega) (by decide))).add (x W V V W b (a-1) (by omega) (by decide))).add (x W V V V b (a-1) (by omega) (by decide)))).add (y (1<=a) _ _ (fun k=>(i k).2.2.2.1) fun _=>x V V W W b (a-1) (by omega) (by decide))).add (y (1<=b) _ _ (fun k=>(i k).2.2.2.2.2.1) fun _=>((((x V V W W (b-1) a (by omega) (by decide)).add (x V W W W (b-1) a (by omega) (by decide))).add (x V W W V (b-1) a (by omega) (by decide))).add (x V W V W (b-1) a (by omega) (by decide))).add (x V W V V (b-1) a (by omega) (by decide)))).add
   ((aF.c (t+1) d 0).congr fun k T=>by rw[show k=(k-1)+1 by omega,(i (k-1)).2.2.2.2.2.2.1])
 have q:∀t d s,l t d s->(∀b a,b+a=s->aF t d (S W W W W b a))->u t d s:=fun t d s hN c4 p n m o b a e=>(by by_cases h:p=W/\n=W/\m=W/\o=W;{rcases h with⟨rfl,rfl,rfl,rfl⟩;exact c4 b a e};{exact hN p n m o b a e h});have c:∀p n m o k,1<=k->¬(p=W/\n=W/\m=W/\o=W)->S p n m o 0 0 k=0:=by intro p n m o k T F;rw[show k=(k-1)+1 by omega];rcases w 0 0 (k-1) (by omega)with⟨x,I,h3,h4,h5,h6,h7,h8,h9⟩;cases p<;>cases n<;>cases m<;>cases o<;>first|exact absurd ⟨rfl,rfl,rfl,rfl⟩ F|exact h7|exact h9|(simp only[x,I,h3,h4,h5,h6,h8];split_ifs<;>omega)|simp[S,aq.g,O.i]
 have L:u 1 0 0:=q 1 0 0
  (fun p n m o b a e F=>(aF.c 1 0 0).congr fun k T=>by
   have a4:b=0:=(by omega);have a1:a=0:=(by omega);subst a4;subst a1;exact(c p n m o k T F).symm)
  (fun b a e=>aF.h fun k T=>by
   have a4:b=0:=(by omega);have a1:a=0:=(by omega);subst a4;subst a1;rw[z];simp only[R,c V V W W k T (by decide),c W V W W k T (by decide),c W V V W k T (by decide),c V W W W k T (by decide),c V W W V k T (by decide),aY])
 have b1:l 2 0 1:=j 1 0 1 (by omega) (by omega) L (fun h=>by omega);have B:u 2 0 1:=q 2 0 1 b1 fun b a e=>aF.h fun k T=>(by rw[z];have b4:R b a k=0:=(by rw[show k=(k-1)+1 by omega];have a7:=w b a (k-1) (by omega);have a3:(b=0/\a=1)\/(b=1/\a=0):=(by omega);rcases a3 with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{simp only[R,a7,Nat.not_le.mpr (by omega:0<1),j0,↓ag,le_refl,fh,c W V W W (k-1) (by omega) (by decide),c W V W V (k-1) (by omega) (by decide),c W V V W (k-1) (by omega) (by decide),c W V V V (k-1) (by omega) (by decide),c V V W W (k-1) (by omega) (by decide),aY]};{simp only[R,a7,Nat.not_le.mpr (by omega:0<1),kE,↓ag,le_refl,fh,c V V W W (k-1) (by omega) (by decide),c V W W W (k-1) (by omega) (by decide),c V W W V (k-1) (by omega) (by decide),c V W V W (k-1) (by omega) (by decide),c V W V V (k-1) (by omega) (by decide),aY]});rw[b4,aY]);have a6:l 3 0 2:=j 2 0 2 (by omega) (by omega) B (fun _ p n m o b a e=>(L p n m o b a e).b (by omega) c8);have N:u 3 1 2:=q 3 1 2 (fun p n m o b a e F=>(a6 p n m o b a e F).b c8 (by omega)) (fun b a e=>aF.f (z b a) (v 3 0 2 a6 b a e));have d1:PR 4 0 3:=A 3 0 3 (by omega) (by omega) a6 (fun p n m o b a e=>(B p n m o b a e).b (by omega) c8);have c2:l 4 1 3:=j 3 1 3 (by omega) (by omega) N (fun _ p n m o b a e=>(B p n m o b a e).b (by omega) (by omega));have E:u 4 1 3:=q 4 1 3 c2 (fun b a e=>aF.f (z b a) (d1 b a e));have a2:l 5 1 4:=j 4 1 4 (by omega) (by omega) E (fun _ p n m o b a e=>(N p n m o b a e).b (by omega) c8);have a0:u 5 2 4:=q 5 2 4 (fun p n m o b a e F=>(a2 p n m o b a e F).b c8 (by omega)) (fun b a e=>aF.g (z b a) (v 5 1 4 a2 b a e));have b2:PR 6 1 5:=A 5 1 5 (by omega) (by omega) a2 (fun p n m o b a e=>(E p n m o b a e).b (by omega) c8);have b3:l 6 2 5:=j 5 2 5 (by omega) (by omega) a0 (fun _ p n m o b a e=>(E p n m o b a e).b (by omega) (by omega));have a5:u 6 2 5:=q 6 2 5 b3 (fun b a e=>aF.g (z b a) (b2 b a e));intro p n m o b a hc;generalize hs:b+a=s at hc;interval_cases s;{exact(L p n m o b a hs).b (by omega) c8};{exact(B p n m o b a hs).b (by omega) c8};{exact(N p n m o b a hs).b (by omega) c8};{exact(E p n m o b a hs).b (by omega) c8};{exact(a0 p n m o b a hs).b (by omega) c8};{exact(a5 p n m o b a hs).b (by omega) c8}
lemma sA (e f g d:U)(a:aq)(c b:Z)(o:c+b<=5):aF 7 ((c+b)/2) (fun m=>(c5 e f g d (ch (m-1) a)).b c b):=by
 have i:∀k,(c5 e f g d (ch k a)).b c b=∑h:U,∑j:U,∑l:U,if(g=V->h=e)/\(j=V->e=h)/\(l=V->f=d)then
   ((ch k a).g h d j l).b c b
  else 0:=fun k=>iG e f g d (ch k a) c b
 have n:aF 6 ((c+b)/2) (fun k=>(c5 e f g d (ch k a)).b c b):=(by refine(aF.d aW _ fun h _=>aF.d aW _ fun j _=>aF.d aW _ fun l _=>?_).congr (fun k _=>(i k).symm);split_ifs;{exact sQ a h d j l c b o};{exact aF.c 6 _ 0});exact n.e
lemma nY:∃P:ab aa,P.natDegree<=4/\∀m:Z,7<=m->(ZM m:aa)=P.eval (m:aa):=by
 have h:aF 7 4 ZM:=by
  refine(aF.sumList fy (fun n m=>ke (et (fun j i k o=>ch (m-1) (cX j i k o W W))) (cN n)) ?_).congr
   (fun m hm=>(j6 m (by omega)).symm)
  intro n hn;have s:cN n∈dl:=(by rw[jt];exact List.mem_map_of_mem hn);have l:eE (cN n):=(kk (cN n)).mp s;rcases hdec:cN n with⟨b,g,e,p⟩;rw[hdec]at l;have F:b.sum+p.sum=g.sum+e.sum:=(by have h0:=l.1 0 0;have h1:=l.1 0 1;have h2:=l.1 1 0;have h3:=l.1 1 1;simp only[C4.c,C4.sum,cW,cO,iQ,il]at h0 h1 h2 h3 ⊢;omega);have A:∀c:C4,c.f+c.g=c.sum/\c.h+c.i=c.sum:=fun c=>(by simp only[C4.f,C4.g,C4.h,C4.i,C4.sum];omega)
  have r:∀(j i k u t z:U)(ht:k=V->j≠i)(hb:z=V->u≠t)(R L:a9 U)(y w:Z)(hc:y+w<=5),aF 7 ((y+w)/2) (fun m=>(((et (fun j i k o=>ch (m-1) (cX j i k o W W))).c j i k u t z).b R L).b y w):=by
   intro j i k u t z ht hb R L y w hc
   have a3:∀m,(((et (fun j i k o=>ch (m-1) (cX j i k o W W))).c j i k u t z).b R L).b y w =
     ∑o:U,∑B:U,if au R o/\au L B then
       (c5 u t z B (ch (m-1) (cX j i k o W W))).b y w
      else 0:=fun m=>by
    rw[gg _ j i k u t z ht hb,fI,g6];apply ao rfl;intro o _;apply ao rfl;intro B _;split_ifs;{cases o<;>cases B<;>rfl};{rfl}
   refine(aF.d aW _ fun o _=>aF.d aW _ fun B _=>?_).congr (fun m _=>(a3 m).symm);split_ifs;{exact sA u t z B _ y w hc};{exact aF.c 7 _ 0}
  have q:∀(a v:U)(f:a9 U->a9 U->Z->Z),(∀o1 o2,aF 7 4 (f o1 o2))->aF 7 4 (fun m=>jP a v (fun o1 o2=>f o1 o2 m)):=(by intro a v f hf;cases a;{exact hf G G};{exact(hf (H v) G).add (hf (H (!v)) (H v))});unfold ke;dsimp only
  refine q _ _ _ fun b3 a1=>q _ _ _ fun T b2=>
   q _ _ _ fun a0 a8=>q _ _ _ fun S a7=>?_
  have E:5-b.sum<=5:=by omega
  refine(aF.d aW _ fun Lc0:K 6=>fun _=>aF.d aW _ fun Lc1:K 6=>fun _=>aF.d aW _ fun Tc0:K 6=>fun _=>aF.d aW _ fun Tc1:K 6=>fun _=>?_).congr
   (fun m _=>(oD _ _ _ _ _ _ _ _ _ _ _ _ (5-b.sum) E).symm)
  split_ifs with d;{have d3:=A b;have e1:=A g;have c4:=A e;have b4:=b.q;have c2:=p.q;have d1:=d.1;have c3:=d.2.1;have d2:=d.2.2.1;have d0:=d.2.2.2.1;have d4:=d.2.2.2.2;have a6:Lc0.1+Lc1.1<=5:=(by omega);have a4:Tc0.1+Tc1.1<=5:=(by omega);have a2:(Lc1.1+b.g-g.f)+(Lc0.1+b.f-g.g)<=5:=(by omega);have a5:(Tc1.1+b.i-e.h)+(Tc0.1+b.h-e.i)<=5:=(by omega);have x:(Lc0.1+Lc1.1)/2+((Lc1.1+b.g-g.f)+(Lc0.1+b.f-g.g))/2+(Tc0.1+Tc1.1)/2+((Tc1.1+b.i-e.h)+(Tc0.1+b.h-e.i))/2<=4:=(by have N:(Lc0.1+Lc1.1)+(Tc0.1+Tc1.1)<=5:=(by omega);have I:((Lc1.1+b.g-g.f)+(Lc0.1+b.f-g.g))+((Tc1.1+b.i-e.h)+(Tc0.1+b.h-e.i))<=5:=(by omega);omega);have pL:=r b.e b.b b.k e.e e.b e.k b.p e.p b3 a0 Lc0.1 Lc1.1 a6;have pR:=r g.e g.b g.k p.e p.b p.k g.p p.p T S (Lc1.1+b.g-g.f) (Lc0.1+b.f-g.g) a2;have pT:=r b.d b.b b.j g.d g.b g.j b.o g.o a1 b2 Tc0.1 Tc1.1 a4;have pB:=r e.d e.b e.j p.d p.b p.j e.o p.o a8 a7 (Tc1.1+b.i-e.h) (Tc0.1+b.h-e.i) a5;exact(((pL.mul pR).mul pT).mul pB).b c8 x};{exact aF.c 7 4 0}
 exact h
lemma qP:∃P:ab aa,P.natDegree<=4/\∀m:Z,9<=m->(a (m+4):aa)=P.eval (m:aa):=by
 obtain⟨P0,f,j⟩:=nY;obtain⟨b,h,k⟩:=jq 1 (ai rfl);obtain⟨c,n,e⟩:=jq 2 (ak (ai rfl));obtain⟨l,g,d⟩:=jq 3 (ak (ak (ai rfl)));obtain⟨p,i,o⟩:=jq 5 (ak (ak (ak rfl)));refine⟨P0+b+c+l+p,?_,fun m t=>?_⟩;{have s:=(gC P0 b).trans (jo f h);have r:=(gC (P0+b) c).trans (jo s n);have q:=(gC (P0+b+c) l).trans (jo r g);exact(gC (P0+b+c+l) p).trans (jo q i)}
 . rw[m7 m (by omega)]
   push_cast
   rw[j m (by omega),k m (by dsimp[bJ];omega),e m (by dsimp[bJ];omega),d m (by dsimp[bJ];omega),o m (by dsimp[bJ];omega)];simp only[nw]
def mi:Z:=Q dl jA
open Classical in
noncomputable def kR (q:b6):Z:=
 bV {x:dd 5 //
  let b:=aT (m:=1) x.1
  b.1.1=q.1.c/\b.1.2.1=q.2.1.c/\b.1.2.2.1=q.2.2.1.c/\b.1.2.2.2=q.2.2.2.c}
set_option maxHeartbeats 800000 in
lemma oJ {s v r t:C4}(N:s.m=V)(P:v.m=V)(y:r.m=V)(E:t.m=V)(R l1 T S I F A z c:U):iI s v r t R l1 T S I F A z c=V<->dc (ax (m:=1) s.c v.c r.c t.c (fun _ k=>if k=0 then R else l1) (fun _ k=>if k=0 then T else S) (fun _ k=>if k=0 then I else F) (fun _ k=>if k=0 then A else z) (fun _ _=>c)):=by
 let x:=ax (m:=1) s.c v.c r.c t.c (fun _ k=>if k=0 then R else l1) (fun _ k=>if k=0 then T else S) (fun _ k=>if k=0 then I else F) (fun _ k=>if k=0 then A else z) (fun _ _=>c);have f:∀i j:K 5,(∃q:K 5×K 5,Adj (i,j) q/\x q.1 q.2=x i j)<->((∃h:0 < i.1,x ⟨i.1-1,by have:=i.2;omega⟩ j=x i j)\/(∃h:i.1+1<5,x ⟨i.1+1,h⟩ j=x i j)\/(∃h:0 < j.1,x i ⟨j.1-1,by have:=j.2;omega⟩=x i j)\/(∃h:j.1+1<5,x i ⟨j.1+1,h⟩=x i j)):=(by intro i j;have hi:=i.2;have hj:=j.2;constructor;{rintro⟨q,p,a⟩;have w:=q.1.2;have B:=q.2.2;rcases p with⟨n,o|o⟩|⟨n,o|o⟩<;>dsimp only at n o;{right;right;right;have e:j.1+1<5:=(by omega);refine⟨e,?_⟩;have b:q.1=i:=n.symm;have d:q.2=⟨j.1+1,e⟩:=M o.symm;rw[b,d]at a;exact a};{right;right;left;have g:0 < j.1:=(by omega);refine⟨g,?_⟩;have b:q.1=i:=n.symm;have d:q.2=⟨j.1-1,by omega⟩:=M (by dsimp only;omega);rw[b,d]at a;exact a};{right;left;have e:i.1+1<5:=(by omega);refine⟨e,?_⟩;have d:q.2=j:=n.symm;have b:q.1=⟨i.1+1,e⟩:=M o.symm;rw[b,d]at a;exact a};{left;have g:0 < i.1:=(by omega);refine⟨g,?_⟩;have d:q.2=j:=n.symm;have b:q.1=⟨i.1-1,by omega⟩:=M (by dsimp only;omega);rw[b,d]at a;exact a}};{rintro(⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩);{exact⟨(⟨i.1-1,by omega⟩,j),ak ⟨rfl,ak (by dsimp only;omega)⟩,l⟩};{exact⟨(⟨i.1+1,h⟩,j),ak ⟨rfl,ai rfl⟩,l⟩};{exact⟨(i,⟨j.1-1,by omega⟩),ai ⟨rfl,ak (by dsimp only;omega)⟩,l⟩};{exact⟨(i,⟨j.1+1,h⟩),ai ⟨rfl,ai rfl⟩,l⟩}});have L:dc x<->∀i:K 5,∀j:K 5,((∃_:0 < i.1,x ⟨i.1-1,by have:=i.2;omega⟩ j=x i j)\/(∃h:i.1+1<5,x ⟨i.1+1,h⟩ j=x i j)\/(∃_:0 < j.1,x i ⟨j.1-1,by have:=j.2;omega⟩=x i j)\/(∃h:j.1+1<5,x i ⟨j.1+1,h⟩=x i j)):=(by unfold dc;constructor;{intro h i j;exact(f i j).mp (h (i,j))};{rintro h ⟨i,j⟩;exact(f i j).mpr (h i j)});rw[L];rw[l3];simp only[l3,x,ax,C4.c,iQ,il,nh,show(3:K 5).1=3 from rfl,show(4:K 5).1=4 from rfl,show(0:Z)<2 by omega,show(1:Z)<2 by omega,show ¬((2:Z)<2)by omega,show ¬((3:Z)<2)by omega,show ¬((4:Z)<2)by omega,show(2:Z)<1+2 by omega,show ¬((3:Z)<1+2)by omega,show ¬((4:Z)<1+2)by omega,↓aE,lQ,qd,qe,lU,exists_true_left,IsEmpty.exists_iff,nD,or_false,show(⟨0,by omega⟩:K 2)=0 from rfl,show(⟨1,by omega⟩:K 2)=1 from rfl,↓ag,wz,kw];have u:∀{c:C4},c.m=V->c.e=c.n\/c.d=c.n:=fun {c} h=>(by unfold C4.m at h;simp only[d7,bW]at h;rcases h with h|h<;>simp[h]);unfold iI;simp only[cq,d7,bW,nE,u N,u P,u y,u E,bZ,nz,or_assoc]
 repeat' refine and_congr ?_ ?_
 all_goals constructor<;>(first|rintro(h|h|h|h)<;>simp[h]|rintro(h|h|h)<;>simp[h])
lemma rH {q:b6}(hq:eE q):kR q=jA q:=by
 rcases q with⟨o,F,I,br⟩;rcases hq with⟨g2,g3,g1,f2,h7⟩;classical
 unfold kR jA;have l:∀(s0 s1:U),am (fun(_:K 1) k=>if k=0 then s0 else s1) 0=Y s0/\am (fun(_:K 1) k=>if k=0 then s0 else s1) 1=Y s1:=(by intro s0 s1;unfold am;simp);have a5:∀c:C4,bv c.c=c.sum/\dm c.c 0=c.f/\dm c.c 1=c.g/\dp c.c 0=c.h/\dp c.c 1=c.i:=by intro⟨_,_,_,_⟩;exact⟨rfl,rfl,rfl,rfl,rfl⟩
 let S:={p:U×(U×U)×(U×U)×(U×U)×(U×U) //
  let(c,(s,w),(E,y),(v,t),(z,A)):=p
  o.sum+Y s+Y w+Y v+Y t+Y c=5/\Y y+F.g=Y s+o.f/\Y E+F.f=Y w+o.g/\Y A+I.i=Y v+o.h/\Y z+I.h=Y t+o.i/\iI o F I br s w E y v t z A c=V}
 have P:∀N:aG 1,(fun(_:K 1) k=>if k=0 then N 0 0 else N 0 1)=N:=fun N=>(by funext i k;have l2:i=0:=M (by have:=i.2;omega);subst l2;rcases cF k with rfl|rfl<;>simp);have f0:∀N:aM 1,(fun(_ _:K 1)=>N 0 0)=N:=fun N=>(by funext i j;have hi:i=0:=M (by have:=i.2;omega);have hj:j=0:=M (by have:=j.2;omega);subst hi;subst hj;rfl)
 have c0:bV {x:dd 5 //
    let b:=aT (m:=1) x.1
    b.1.1=o.c/\b.1.2.1=F.c/\b.1.2.2.1=I.c/\b.1.2.2.2=br.c}=bV S:=by
  apply ey
  refine {
      toFun:=fun u=>
        let x:=u.1.1;let b:=aT (m:=1) x;let L:=b.2.1.1;let R:=b.2.1.2.1;let T:=b.2.1.2.2.1;let B:=b.2.1.2.2.2;let C:=b.2.2
        have hx:ax (m:=1) o.c F.c I.c br.c (fun _ k=>if k=0 then L 0 0 else L 0 1) (fun _ k=>if k=0 then R 0 0 else R 0 1) (fun _ k=>if k=0 then T 0 0 else T 0 1) (fun _ k=>if k=0 then B 0 0 else B 0 1) (fun _ _=>C 0 0)=x:=by
         rw[P L,P R,P T,P B,f0 C]
         have hp:(o.c,F.c,I.c,br.c)=(b.1.1,b.1.2.1,b.1.2.2.1,b.1.2.2.2):=
          bP u.2.1.symm (bP u.2.2.1.symm (bP u.2.2.2.1.symm u.2.2.2.2.symm))
         exact(al (fun p:aZ×aZ×aZ×aZ=>ax (m:=1) p.1 p.2.1 p.2.2.1 p.2.2.2 L R T B C) hp).trans
          (fN (m:=1) x)
        have a4:=(gG _ _ _ _ _ _ _ _ _).mp (by rw[hx];exact u.1.2.1);have h6:=(oJ g3 g1 f2 h7 _ _ _ _ _ _ _ _ _).mpr (by rw[hx];exact u.1.2.2)
        ⟨(C 0 0,(L 0 0,L 0 1),(R 0 0,R 0 1),(T 0 0,T 0 1),(B 0 0,B 0 1)),by
         have e3:=a4.2.1 0;have c3:=a4.2.1 1;have e4:=a4.2.2.1 0;have d1:=a4.2.2.1 1;have c2:=a4.2.2.2;simp only[cW,cO,l,a5]at e3 c3 e4 d1;have e2:aS (fun(_ _:K 1)=>C 0 0)=Y (C 0 0):=(by unfold aS;simp);unfold aw at c2;rw[(a5 o).1,(l (L 0 0) (L 0 1)).1,(l (L 0 0) (L 0 1)).2,(l (T 0 0) (T 0 1)).1,(l (T 0 0) (T 0 1)).2,e2]at c2;exact⟨by omega,e4,d1,e3,c3,h6⟩⟩
      invFun:=fun⟨(c,(s,w),(E,y),(v,t),(z,A)),c2,e4,d1,e3,c3,j2⟩=>
        let L:aG 1:=fun _ k=>if k=0 then s else w;let R:aG 1:=fun _ k=>if k=0 then E else y;let T:aG 1:=fun _ k=>if k=0 then v else t;let B:aG 1:=fun _ k=>if k=0 then z else A;let C:aM 1:=fun _ _=>c;have a4:gZ o.c F.c I.c br.c L R T B C:=by refine⟨g2,?_,?_,?_⟩;{intro r;rcases cF r with rfl|rfl;{simpa only[cW,L,R,T,B,l,a5]using e3};{simpa only[cO,L,R,T,B,l,a5]using c3}};{intro k;rcases cF k with rfl|rfl;{simpa only[cW,L,R,T,B,l,a5]using e4};{simpa only[cO,L,R,T,B,l,a5]using d1}};{simp only[L,T,C,aw,aS,l,a5,Finset.univ_unique,Fin.default_eq_zero,wq];omega}
        ⟨⟨ax (m:=1) o.c F.c I.c br.c L R T B C,(gG _ _ _ _ _ _ _ _ _).mpr a4,(oJ g3 g1 f2 h7 s w E y v t z A c).mp j2⟩,by rw[ig];exact⟨rfl,rfl,rfl,rfl⟩⟩
      left_inv:=fun⟨⟨x,_,_⟩,h1,h2,h3,h4⟩=>(by apply b9;apply b9;dsimp only;rw[P,P,P,P,f0,<-h1,<-h2,<-h3,<-h4];exact fN (m:=1) x)
      right_inv:=fun⟨(c,(s,w),(E,y),(v,t),(z,A)),_,_,_,_,_,_⟩=>by
        apply b9;dsimp only;rw[ig];rfl }
 rw[c0];rw[Fintype.card_subtype,q3];simp only[ew]
 let P9 (c s w E y v t z A:U):Z:=
  if o.sum+Y s+Y w+Y v+Y t+Y c=5/\Y y+F.g=Y s+o.f/\Y E+F.f=Y w+o.g/\Y A+I.i=Y v+o.h/\Y z+I.h=Y t+o.i/\iI o F I br s w E y v t z A c=V
  then 1 else 0
 have d3:∀(c s w v t:U),(∑E:U,∑y:U,∑z:U,∑A:U,P9 c s w E y v t z A)=(if o.sum+Y s+Y w+Y v+Y t+Y c !=5 then 0 else if F.g>Y s+o.f||F.f>Y w+o.g||I.i>Y v+o.h||I.h>Y t+o.i then 0 else let b2:=Y s+o.f-F.g;let a7:=Y w+o.g-F.f;let a8:=Y v+o.h-I.i;let a6:=Y t+o.i-I.h;if a7>1||b2>1||a6>1||a8>1 then 0 else if iI o F I br s w (a7==1) (b2==1) v t (a6==1) (a8==1) c then 1 else 0):=by
  intro c s w v t;dsimp only[P9];by_cases h5:o.sum+Y s+Y w+Y v+Y t+Y c=5
  . simp only[h5,xa,aI,↓ag,bZ];by_cases m1:F.g<=Y s+o.f/\F.f<=Y w+o.g/\I.i<=Y v+o.h/\I.h<=Y t+o.i
    . have c4:(decide (F.g>Y s+o.f)||decide (F.f>Y w+o.g)||decide (I.i>Y v+o.h)||decide (I.h>Y t+o.i))=W:=(by simp only[fV,d9];omega);simp only[c4,aI,↓ag];set b2:=Y s+o.f-F.g;set a7:=Y w+o.g-F.f;set a8:=Y v+o.h-I.i;set a6:=Y t+o.i-I.h;by_cases b4:a7<=1/\b2<=1/\a6<=1/\a8<=1
      . have f1:(decide (a7>1)||decide (b2>1)||decide (a6>1)||decide (a8>1))=W:=(by simp only[fV,d9];omega);simp only[f1,aI,↓ag];have b3:∀(x:U)(n:Z),n<=1->(Y x=n<->x=(n==1)):=fun x n hn=>by cases x<;>interval_cases n<;>decide
        have d0:∀y:U,Y y+F.g=Y s+o.f<->y=(b2==1):=fun y=>by rw[<-b3 y b2 b4.2.1];omega
        have d4:∀E:U,Y E+F.f=Y w+o.g<->E=(a7==1):=fun E=>by rw[<-b3 E a7 b4.1];omega
        have d2:∀A:U,Y A+I.i=Y v+o.h<->A=(a8==1):=fun A=>by rw[<-b3 A a8 b4.2.2.2];omega
        have e1:∀z:U,Y z+I.h=Y t+o.i<->z=(a6==1):=fun z=>by rw[<-b3 z a6 b4.2.2.1];omega
        simp only[d0,d4,d2,e1];have k0:∀(a0 a1 a2 a3:U),(∑E:U,∑y:U,∑z:U,∑A:U,if y=a1/\E=a0/\A=a3/\z=a2/\iI o F I br s w E y v t z A c=V then 1 else 0)=if iI o F I br s w a0 a1 v t a2 a3 c=V then 1 else 0:=fun a0 a1 a2 a3=>(by cases a0<;>cases a1<;>cases a2<;>cases a3<;>simp only[nf,aI,lN,j0,bZ,kE,↓ag,aY,eN]);exact k0 (a7==1) (b2==1) (a6==1) (a8==1)
      . have h0:(decide (a7>1)||decide (b2>1)||decide (a6>1)||decide (a8>1))=V:=(by simp only[d7,cd];omega);simp only[h0,↓ag];apply aX;intro E _;apply aX;intro y _;apply aX;intro z _;apply aX;intro A _;rw[aJ];rintro⟨h1,h2,h3,h4,_⟩;have:=hG E;have:=hG y;have:=hG z;have:=hG A;omega
    . have j1:(decide (F.g>Y s+o.f)||decide (F.f>Y w+o.g)||decide (I.i>Y v+o.h)||decide (I.h>Y t+o.i))=V:=(by simp only[d7,cd];omega);simp only[j1,↓ag];apply aX;intro E _;apply aX;intro y _;apply aX;intro z _;apply aX;intro A _;rw[aJ];rintro⟨h1,h2,h3,h4,_⟩;omega
  . have g0:(o.sum+Y s+Y w+Y v+Y t+Y c !=5)=V:=(by simp[h5]);simp only[g0,↓ag,h5,j0];simp
 have c1:(∑c,∑s,∑w,∑E,∑y,∑v,∑t,∑z,∑A,P9 c s w E y v t z A)=∑c,∑s,∑w,∑v,∑t,∑E,∑y,∑z,∑A,P9 c s w E y v t z A:=by
  let B9:=U×U×U×U×U×U×U×U×U
  let σ:B9 ≃ B9:=
    {
      toFun:=fun(c,s,w,E,y,v,t,z,A)=>(c,s,w,v,t,E,y,z,A)
      invFun:=fun(c,s,w,v,t,E,y,z,A)=>(c,s,w,E,y,v,t,z,A)
      left_inv:=fun⟨_,_,_,_,_,_,_,_,_⟩=>rfl
      right_inv:=fun⟨_,_,_,_,_,_,_,_,_⟩=>rfl }
  have h9:∀g:U->U->U->U->U->U->U->U->U->Z,(∑a,∑b,∑c,∑d,∑e,∑f,∑h,∑i,∑j,g a b c d e f h i j)=∑p:B9,g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2:=
    fun g=>by simp only[B9,ew]
  rw[h9,h9];exact gr σ _ _ (fun⟨_,_,_,_,_,_,_,_,_⟩=>rfl)
 change(∑c,∑s,∑w,∑E,∑y,∑v,∑t,∑z,∑A,P9 c s w E y v t z A)=_;rw[c1];simp only[d3];have h8:∀g:U->Z,Q [W,V] g=∑x:U,g x:=(by intro g;simp[Q];ring);have k1:∀g:U×U->Z,Q lg g=∑a:U,∑b:U,g (a,b):=(by intro g;simp[Q,lg];ring);simp only[h8,k1]
lemma qQ:a 5=mi:=by
 classical
 rw[m8 (by omega)]
 have n:bV (dd 5)=∑q:{q:b6 // eE q},kR q.1:=by
  have c:∀x:dd 5,let b:=aT (m:=1) x.1
    eE (dD b.1.1,dD b.1.2.1,dD b.1.2.2.1,dD b.1.2.2.2):=by
   intro⟨x,a0,d⟩;have v:=fN (m:=1) x;have F:=(gG _ _ _ _ _ _ _ _ _).mp (by rw[v];exact a0);have f:∀(h P A z:aZ)(L R T B:aG 1)(C:aM 1),dc (ax (m:=1) h P A z L R T B C)->(dD h).m=V:=(by intro h P A z L R T B C hg;obtain⟨q,p,g⟩:=hg (0,0);unfold C4.m dD;have N:ax (m:=1) h P A z L R T B C 0 0=h 0 0:=rfl;have a1:ax (m:=1) h P A z L R T B C 0 1=h 0 1:=rfl;have a2:ax (m:=1) h P A z L R T B C 1 0=h 1 0:=rfl;rcases p with⟨u,t|t⟩|⟨u,t|t⟩<;>simp only[iQ]at u t;{have o:q.1=0:=u.symm;have r:q.2=1:=M (by simp only[il];omega);rw[o,r,a1,N]at g;simp[g]};{omega};{have r:q.2=0:=u.symm;have o:q.1=1:=M (by simp only[il];omega);rw[o,r,a2,N]at g;simp[g]};{omega});refine⟨by simpa only[ii]using F.1,?_,?_,?_,?_⟩;{exact f _ _ _ _ _ _ _ _ _ (by rw[v];exact d)};{have I:dc (fun i j=>x i j.rev):=gK d;rw[<-v,fv]at I;exact f _ _ _ _ _ _ _ _ _ I};{have hV:dc (fun i j=>x i.rev j):=jC d;rw[<-v,iK]at hV;exact f _ _ _ _ _ _ _ _ _ hV};{have I:dc (fun i j=>x i j.rev):=gK d;rw[<-v,fv]at I;have E:=jC I;rw[iK]at E;exact f _ _ _ _ _ _ _ _ _ E}
  let e:dd 5 ≃ Σ q:{q:b6 // eE q},{x:dd 5 //
     let b:=aT (m:=1) x.1
     b.1.1=q.1.1.c/\b.1.2.1=q.1.2.1.c/\b.1.2.2.1=q.1.2.2.1.c/\b.1.2.2.2=q.1.2.2.2.c}:=
   {
    toFun:=fun x=>
     let b:=aT (m:=1) x.1
     ⟨⟨(dD b.1.1,dD b.1.2.1,dD b.1.2.2.1,dD b.1.2.2.2),c x⟩,⟨x,(f6.right_inv _).symm,(f6.right_inv _).symm,(f6.right_inv _).symm,(f6.right_inv _).symm⟩⟩
    invFun:=fun⟨_,⟨x,_⟩⟩=>x
    left_inv:=fun _=>rfl
    right_inv:=fun⟨⟨⟨tl,tr,bl,br⟩,S⟩,⟨x,u,t,h3,h4⟩⟩=>by
     have s:(⟨(dD (aT (m:=1) x.1).1.1,dD (aT (m:=1) x.1).1.2.1,dD (aT (m:=1) x.1).1.2.2.1,dD (aT (m:=1) x.1).1.2.2.2),c x⟩:{q:b6 // eE q})=⟨(tl,tr,bl,br),S⟩:=by apply b9;dsimp only;rw[u,t,h3,h4];exact bP (f6.left_inv tl) (bP (f6.left_inv tr) (bP (f6.left_inv bl) (f6.left_inv br)))
     have w:∀(a b:Σ q:{q:b6 // eE q},{x:dd 5 // let b:=aT (m:=1) x.1;b.1.1=q.1.1.c/\b.1.2.1=q.1.2.1.c/\b.1.2.2.1=q.1.2.2.1.c/\b.1.2.2.2=q.1.2.2.2.c}),
       a.1=b.1->a.2.1=b.2.1->a=b:=by
      rintro⟨q1',⟨x1,_⟩⟩ ⟨q2',⟨x2,_⟩⟩ ha hb;dsimp only at ha hb;subst ha;subst hb;rfl
     exact w _ _ s rfl }
  rw[ey e,gv];rfl
 rw[n,pG];unfold mi;have k:∀l:J b6,(∀q∈l,eE q)->Q l kR=Q l jA:=(by intro l hl;induction l with | nil=>rfl | cons q qs ih=>simp only[Q,rH (hl q cy),ih (fun y hy=>hl y (cx q hy))]);exact k dl (fun q S=>(kk q).mp S)
lemma vi:fy=mG++mH++mI++mJ++mK:=by simp only[mG,mH,mI,mJ,mK,eA];rw[show(360:Z)=270+90 by rfl,<-ni,lX,show(270:Z)=180+90 by rfl,<-ni,lX,show(180:Z)=90+90 by rfl,<-ni,lX,lX]
lemma qY:a 5=235:=by rw[qQ,mi,jt,vi];have b:∀(d g:J Z)(f:b6->Z),Q ((d++g).map cN) f=Q (d.map cN) f+Q (g.map cN) f:=(by intro d g f;induction d with | nil=>simp[Q] | cons x h e=>simp only[ei,cb,Q,e];omega);have c:∀(l:J Z),Q (l.map cN) jA=j9 l:=(by intro l;unfold j9;induction l with | nil=>rfl | cons x h e=>simp[Q,e]);simp only[b,c,rS,rT,rU,rV,rW]
lemma bf.d {f:Type}(a:f):∀(d:Z)(l:J f)(i:Z),i<2^d->(bf.c a d l).b d i=l.getD i a
 | 0,l,i,c=>by
  have e:i=0:=by omega
  subst e;rfl
 | d+1,l,i,c=>by
  unfold bf.c bf.b;dsimp only
  split_ifs with b
  . rw[bf.d a d (l.take (2^d)) i b]
    simp only[aD,List.getElem?_take,aN b]
  . have hi':i-2^d<2^d:=by rw[Nat.pow_succ]at c;omega
    rw[bf.d a d (l.drop (2^d)) (i-2^d) hi']
    simp only[aD,List.getElem?_drop,show 2^d+(i-2^d)=i by omega]
lemma oP {a b:Type}(l:J a)(f:a->b)(c:a)(e:b)(i:Z)(d:i < l.length):(l.map f).getD i e=f (l.getD i c):=by simp only[aD,lY,bb d,iu,bg]
lemma vU {c:Type}(l:J c)(p:c->U)(f:c->Z)(b:∀x∈l,p x=W->f x=0):Q l f=Q (l.filter p) f:=by induction l with | nil=>rfl | cons x g e=>{cases a:p x with | false=>simp only[x4,a,aI,↓ag,Q,b x cy a,eN];exact e (fun y d=>b y (cx x d)) | true=>simp only[x4,a,↓ag,Q];rw[e (fun y d=>b y (cx x d))]}
lemma oR (l m:O)(d f c e i:Z)(j:i<=5)(h:jJ d f c e i=W):bd l m d f c e i=0:=by unfold jJ at h;simp only[x5,dy,cq,cd,not_and]at h;rw[eG _ _ _ _ _ _ _ j];apply aX;intro a _;apply aX;intro b _;rw[aJ];rintro⟨p,o,n⟩;have k:=h a.1 (by omega);have g:i-a.1=b.1:=(by omega);rw[g]at k;exact absurd n (k o)
lemma sh (b:Z)(hb:b<=5)(p s:J (b7×b7×Z))(z v y A E B u L:U)(q:b6)(o:je b q=W):b5 b p s z v y A E B u L q=0:=by
 rcases q with⟨a,d,c,r⟩;unfold je pi at o;simp only[gW,Bool.not_eq_false']at o;unfold b5;dsimp only;split_ifs with a3;{rfl}
 . rcases o with o|o;{exact absurd o a3}
   . simp only[x5,dy,cq,not_and]at o
     set F:=p.map fun(sL',sR',w)=>
      (sL'.c a.e a.b a.k c.e c.b c.k,sR'.c d.e d.b d.k r.e r.b r.k,w)
     set x:=s.map fun(sT,sB,w)=>
      (sT.c a.d a.b a.j d.d d.b d.j,sB.c c.d c.b c.j r.d r.b r.j,w)
     have I:b-a.sum<=5:=by omega
     have f:∀(m i g l h k j n:a9 U)(e:Z),e<=b-a.sum->(let t:=Q F fun(P,S,w)=>w*bd (P.b m h) (S.b g j) a.f a.g d.f d.g e;if t==0 then 0 else t*Q x fun(R,T,w)=>w*bd (R.b i l) (T.b k n) a.h a.i c.h c.i (b-a.sum-e))=0:=by
      intro m i g l h k j n e a5;dsimp only;rw[fo];cases N:jJ a.f a.g d.f d.g e
      . have a1:Q F (fun(P,S,w)=>w*bd (P.b m h) (S.b g j) a.f a.g d.f d.g e)=0:=
         (bA _ _ (fun _=>0) (by
          rintro⟨P,S,w⟩ _;dsimp only;rw[oR _ _ _ _ _ _ _ (by omega) N,e6])).trans (gp _)
        rw[a1,eB]
      . have a0:jJ a.h a.i c.h c.i (b-a.sum-e)=W:=
         dh.mpr (o e (by omega) N)
        have a4:Q x (fun(R,T,w)=>w*bd (R.b i l) (T.b k n) a.h a.i c.h c.i (b-a.sum-e))=0:=
         (bA _ _ (fun _=>0) (by
          rintro⟨R,T,w⟩ _;dsimp only;rw[oR _ _ _ _ _ _ _ (by omega) a0,e6])).trans (gp _)
        rw[a4,e6]
     trans (az a.l a.b v z fun _ _=>az d.l d.b A y fun _ _=>az c.l c.b B E fun _ _=>az r.l r.b L u fun _ _=>0);swap;{simp only[eJ]}
     refine ck _ _ _ _ _ _ fun m i=>ck _ _ _ _ _ _ fun g l=>
      ck _ _ _ _ _ _ fun h k=>ck _ _ _ _ _ _ fun j n=>?_
     generalize hrv:b-a.sum=a2 at I f ⊢;interval_cases a2<;>simp (discharger:=decide) only[f,aY]
lemma lu (c d a b h g:U)(f:a=h)(e:a=V->b=g)(k:a9 U->a9 U->Z):az c d a b k=az c d h g k:=by
 subst f;cases a;· cases c<;>rfl
 . rw[e rfl]
lemma px {e:Type}(c b d a:U)(l:J e)(g:e->a9 U->a9 U->Z):az c b d a (fun h f=>Q l fun x=>g x h f)=Q l fun x=>az c b d a (g x):=by induction l with | nil=>exact eJ c b d a | cons x xs ih=>simp only[Q,pt,ih]
lemma pv (d b e a:U)(c:Z)(g:a9 U->a9 U->Z):az d b e a (fun h f=>c*g h f)=c*az d b e a g:=by cases d<;>cases b<;>cases e<;>cases a<;>(simp[az];try ring)
lemma sV (a:Z):let m:=gL a;((m/2)%2==1)=((a/2)%2==1)/\(((a/2)%2==1)=V->(m%2==1)=(a%2==1))/\((m/8)%2==1)=((a/8)%2==1)/\(((a/8)%2==1)=V->((m/4)%2==1)=((a/4)%2==1))/\((m/32)%2==1)=((a/32)%2==1)/\(((a/32)%2==1)=V->((m/16)%2==1)=((a/16)%2==1))/\((m/128)%2==1)=((a/128)%2==1)/\(((a/128)%2==1)=V->((m/64)%2==1)=((a/64)%2==1)):=by
 have d:∀u:Z,u<4->let t:=if u/2==1 then u else 0
   t<4/\(t/2==1)=(u/2==1)/\((u/2==1)=V->(t%2==1)=(u%2==1)):=by
  intro u k;interval_cases u<;>decide
 have e:=d (a%4) (by omega);have f:=d ((a/4)%4) (by omega);have g:=d ((a/16)%4) (by omega);have i:=d ((a/64)%4) (by omega)
 have j:∀(x y z w:Z),x<4->y<4->z<4->w<4->let v:=x+4*y+16*z+64*w
   v%2=x%2/\(v/2)%2=x/2/\(v/4)%2=y%2/\(v/8)%2=y/2/\(v/16)%2=z%2/\(v/32)%2=z/2/\(v/64)%2=w%2/\(v/128)%2=w/2:=by
  intro x y z w _ _ _ _;dsimp only;omega
 have c:=j _ _ _ _ e.1 f.1 g.1 i.1;have b:a%4/2=(a/2)%2/\(a/4)%4/2=(a/8)%2/\(a/16)%4/2=(a/32)%2/\(a/64)%4/2=(a/128)%2/\a%4 % 2=a%2/\(a/4)%4 % 2=(a/4)%2/\(a/16)%4 % 2=(a/16)%2/\(a/64)%4 % 2=(a/64)%2:=(by omega);dsimp only[gL];rw[<-b.1,<-b.2.1,<-b.2.2.1,<-b.2.2.2.1,<-b.2.2.2.2.1,<-b.2.2.2.2.2.1,<-b.2.2.2.2.2.2.1,<-b.2.2.2.2.2.2.2];exact⟨by rw[c.2.1];exact e.2.1,fun h=>by rw[c.1];exact e.2.2 h,by rw[c.2.2.2.1];exact f.2.1,fun h=>by rw[c.2.2.1];exact f.2.2 h,by rw[c.2.2.2.2.2.1];exact g.2.1,fun h=>by rw[c.2.2.2.2.1];exact g.2.2 h,by rw[c.2.2.2.2.2.2.2];exact i.2.1,fun h=>by rw[c.2.2.2.2.2.2.1];exact i.2.2 h⟩
lemma vV (F:Z->Z->Z->Z)(r c a w:Z)(l:J (Z×Z×Z×Z)):Q (jD r c a w l) (fun(r',c',fl',w')=>w'*F r' c' fl')=w*F r c a+Q l (fun(r',c',fl',w')=>w'*F r' c' fl'):=by induction l with | nil=>simp[jD,Q] | cons x e d=>{rcases x with⟨r',c',fl',w'⟩;unfold jD;split_ifs with b f;{simp only[cq,bW]at b;rcases b with⟨⟨rfl,rfl⟩,rfl⟩;simp only[Q];ring};{simp only[Q]};{simp only[Q,d];ring}}
lemma pD (F:Z->Z->Z->Z)(l:J (Z×Z×Z×Z)):Q (iJ l) (fun(r,c,b,w)=>w*F r c b)=Q l (fun(r,c,b,w)=>w*F r c b):=by
 unfold iJ
 have h:∀(l a:J (Z×Z×Z×Z)),Q (l.foldl (fun a (r,c,b,w)=>jD r c b w a) a) (fun(r,c,b,w)=>w*F r c b)=Q l (fun(r,c,b,w)=>w*F r c b)+Q a (fun(r,c,b,w)=>w*F r c b):=by
  intro l;induction l with
  | nil=>intro a;simp[Q]
  | cons x e d=>intro a;rcases x with⟨r,c,b,w⟩;simp only[it,d,vV,Q];ring
 rw[h l []];simp[Q]
lemma vT (F:Z->Z->Z->Z)(d:J (Z×J (Z×Z)×J (Z×Z))):Q (kf d) (fun(r,c,e,w)=>w*F r c e)=Q d fun(e,A,B)=>Q A fun(r,a)=>Q B fun(c,b)=>a*b*F r c e:=by unfold kf;rw[ly];apply bA;rintro⟨e,A,B⟩ _;rw[ly];apply bA;rintro⟨r,a⟩ _;rw[dw]
lemma rc (p:J (U×U))(h:p.all (fun q=>!q.1&&!q.2)=V):p=bw p.length (W,W):=by induction p with | nil=>rfl | cons x d c=>{rcases x with⟨v,r⟩;simp only[List.all_cons,cq]at h;rcases h with⟨a,b⟩;cases v<;>cases r<;>simp at a;exact al ((W,W)::·) (c b)}
lemma pa (p:J (U×U)):∀i c v r,fd p i=H (c,v,r)->i<=c/\c < i+p.length/\(v||r)=V/\p=bw (c-i) (W,W)++(v,r)::bw (i+p.length-c - 1) (W,W):=by induction p with | nil=>intro i c v r h;simp[fd]at h | cons x f k=>{intro i c v r h;rcases x with⟨a,b⟩;unfold fd at h;cases d:(a||b);{simp only[d,aI,↓ag]at h;have g:a=W:=(by cases a<;>simp at d ⊢);have l:b=W:=(by cases b<;>simp at d ⊢);subst g;subst l;obtain⟨n,o,j,m⟩:=k (i+1) c v r h;refine⟨by omega,by simp;omega,j,?_⟩;rw[show c-i=(c-(i+1))+1 by omega,iU,ei];simp only[bx,show i+(f.length+1)-c - 1=i+1+f.length-c - 1 by omega];exact al ((W,W)::·) m};{simp only[d,↓ag]at h;split_ifs at h with e;simp only[Option.some.injEq,Prod.mk.injEq]at h;rcases h with⟨rfl,rfl,rfl⟩;refine⟨c8,by simp,d,?_⟩;simp only[fh,wS,iq,bx,show i+(f.length+1)-i - 1=f.length by omega];exact al ((a,b)::·) (rc f e)}}
lemma mn (n:J bc):∀m p,p∈aC n m->p.1.length=m/\p.2.1.length=m:=by
 induction n with
 | nil=>
  intro m p b;cases m with
  | zero=>simp[aC,aC.go]at b;rcases b with rfl;exact⟨rfl,rfl⟩
  | succ _=>simp[aC,aC.go]at b
 | cons t o k=>{intro m p b;cases t with | act v r s u=>unfold aC aC.go at b;by_cases f:(m==0)=V;{rw[aN f]at b;simp at b};{rw[aJ f,dH]at b;simp only[bW]at f;rcases b with⟨⟨h,i,w⟩,a,rfl⟩;have c:=k (m-1) (h,i,w) a;dsimp only at c;simp only[bx];omega} | gap j l=>unfold aC aC.go at b;by_cases g:(l==0)=V;{rw[aN g]at b;by_cases e:m < j;{rw[aN e]at b;simp at b};{rw[aJ e,dH]at b;rcases b with⟨⟨h,i,w⟩,a,rfl⟩;have c:=k (m-j) (h,i,w) a;dsimp only at c;simp only[dt,cz];omega}};{rw[aJ g]at b;by_cases e:m < j+l;{rw[aN e]at b;simp at b};{rw[aJ e,dZ]at b;rcases b with⟨d,q,a⟩;rw[dy]at q;rw[dH]at a;rcases a with⟨⟨h,i,w⟩,hmem',rfl⟩;have c:=k (m-(j+l+d)) (h,i,w) hmem';dsimp only at c;simp only[dt,cz];omega}}}
lemma mw {c:Type}(b a e:Z->c)(m:Z):((bu m).flatMap fun i=>[b i,a i,e i]).length=3*m:=by induction m with | zero=>rfl | succ m d=>rw[nk,qk,dt,d,dM,qw,gV];simp;omega
lemma sU {f:Type}(b:f)(g e j:Z->f)(m a k:Z)(h:a < m)(n:k<3):((bu m).flatMap fun i=>[g i,e i,j i]).getD (3*a+k) b=if k=0 then g a else if k=1 then e a else j a:=by induction m with | zero=>omega | succ m l=>rw[nk,qk,dM,qw,gV];by_cases d:a < m;{rw[aD,lS (by rw[mw];omega),<-aD];exact l d};{have c:a=m:=(by omega);subst c;rw[aD,kA (by rw[mw];omega),mw,show 3*a+k-3*a=k by omega];interval_cases k<;>rfl}
lemma op {c:Type}(z:c)(a:c->c)(n:Z)(b:c)(k:Z)(e:k < n):(k8 a n b).getD k z=fM a k b:=by
 induction n generalizing b k with
 | zero=>omega
 | succ n d=>cases k with | zero=>rfl | succ k=>exact d (a b) k (by omega)
lemma kZ {c:Type}(a:U->U->c->c)(n:Z)(b:c):(bw n (W,W)).foldl (fun s p=>a p.1 p.2 s) b=fM (a W W) n b:=by induction n generalizing b with | zero=>rfl | succ n ih=>exact ih (a W W b)
def gl {d:Type}(z:d)(b:U->U->U->U->U->U->d)(e:U->U->d->d)(a:J (U×U))(l k j i:U):d:=
 match a with
 | []=>z | (g,f)::c=>c.foldl (fun h p=>e p.1 p.2 h) (b l k j i g f)
lemma vr {t:Type}(z:t)(b:U->U->U->U->U->U->t)(a:U->U->t->t)(d o:U->U->U->U->bf t)(m:Z)(S:1<=m)(E:m<=16)(p:J (U×U))(I:p.length=m)(h g j f:U)(T:d h g j f=bf.c z 4 (k8 (a W W) m (b h g j f W W)))(hT:o h g j f=bf.c z 6 ((bu m).flatMap fun c=>let A (v r:U):=fM (a W W) (m-c - 1) (if c==0 then b h g j f v r else a v r ((d h g j f).b 4 (c-1)));[A V W,A W V,A V V])):
  iM z b a d o p h g j f=gl z b a p h g j f:=by
 have e:∀k < m,(d h g j f).b 4 k=fM (a W W) k (b h g j f W W):=(by intro k P;rw[T,bf.d _ 4 _ k (by omega),op z _ m _ k P]);unfold iM;cases N:fd p 0 with | some x=>{rcases x with⟨c,v,r⟩;obtain⟨_,u,n,s⟩:=pa p 0 c v r N;simp only[fE,iW,I]at u s;have w:eK v r<3:=(by cases v<;>cases r<;>decide);dsimp only;rw[hT,bf.d _ 6 _ (3*c+eK v r) (by omega),sU _ _ _ _ m c (eK v r) u w,s];have l:∀v' r',fM (a W W) (m-c - 1) (if c==0 then b h g j f v' r' else a v' r' ((d h g j f).b 4 (c-1)))=gl z b a (bw c (W,W)++(v',r')::bw (m-c - 1) (W,W)) h g j f:=(by intro v' r';cases c with | zero=>simp[gl,kZ] | succ q=>simp only[iU,ei,gl,nl,it,kZ,dL,qx (e5 q),aI,↓ag,e q (by omega)]);cases v<;>cases r<;>first|exact absurd n (by decide)|(dsimp only[eK];exact l _ _)} | none=>have B:∀(q:J (U×U))(i:Z),i+q.length=m->iM.go z b a d h g j f q i=gl z b a (bw i (W,W)++q) h g j f:=(by intro q;induction q with | nil=>{intro i y;unfold iM.go;cases i with | zero=>simp at y;omega | succ k=>simp only[qx (e5 k),aI,↓ag,dL,e k (by omega),gV,iU,gl,kZ]} | cons hd tl L=>{intro i y;rcases hd with⟨v,r⟩;unfold iM.go;cases n:(v||r);{simp only[aI,↓ag];have R:v=W:=(by cases v<;>simp at n ⊢);have F:r=W:=(by cases r<;>simp at n ⊢);subst R;subst F;rw[L (i+1) (by simp at y ⊢;omega),List.replicate_succ',eA,fQ]};{simp only[↓ag];cases i with | zero=>simp[gl] | succ k=>simp only[qx (e5 k),aI,↓ag,dL,e k (by omega),iU,ei,gl,nl,it,kZ]}});exact B p 0 (by omega)
lemma w9 {St u:Type}(z:St)(a5:St->St->St)(sc:Z->St->St)(e:bQ St->u)(j:b7->u)(T:aq->St)(I:J (U×U)->bQ St)(R:u)(h:bf u)(S:u->u->Z)(m N:Z)(t:J (J Z))(j1:t.length<=2^N)(d1:J (Z×Z))(g3:∀p∈d1,p.1 < t.length)(a4:∀f g s,S (e (fG a5 f g)) s=S (e f) s+S (e g) s)(a3:∀s f g,S s (e (fG a5 f g))=S s (e f)+S s (e g))(b0:∀w f s,S (e (dF sc w f)) s=w*S (e f) s)(b1:∀w s f,S s (e (dF sc w f))=w*S s (e f))(e3:∀s,S (e (fun _ _ _ _=>z)) s=0)(d4:∀s,S s (e (fun _ _ _ _=>z))=0)(h3:∀f,j (aB f)=e (fun a b c d=>T (f a b c d)))(f0:T eD=z)(d0:∀a b,T (a.add b)=a5 (T a) (T b))(e2:∀w a,T (a.c w)=sc w (T a))(h0:∀a,sc 1 a=a)(d3:R=j (aB fun a b c d=>ch (m-1) (cX a b c d W W)))(b4:∀p,p.length=m->e (I p)=j (aB (b8 p)))(d2:∀p a7 v r,p.length=m->fd p 0=H (a7,v,r)->h.b 6 (3*a7+eK v r)=j (aB (b8 p))):let B:=bf.c [] N (t.map fun h7=>h7.map gh);let fZ:=fun a b c d=>ch (m-1) (cX a b c d W W);Q (hI a5 sc e I R h B N m d1) (fun(sL,sR,w)=>w*S sL sR)=Q d1 fun(a0,i)=>
      i*Q ((gf (aB fZ) ((t.getD a0 []).map gh) m).map fun(sL,sR,w)=>(j sL,j sR,w)) (fun(sL,sR,w)=>w*S sL sR):=by
 intro B fZ;let n (ps:J (u×u×Z)):Z:=Q ps fun(sL,sR,w)=>w*S sL sR;have P:n []=0:=rfl;have E:∀a b w l,n ((a,b,w)::l)=w*S a b+n l:=fun _ _ _ _=>rfl
 have a8:∀(b2:U)(l:J (Z×bQ St))(o:J (u×u×Z)),n (l.foldl (fun o (k,f)=>if b2 then(e f,h.b 6 k,1)::o else(h.b 6 k,e f,1)::o) o)=(Q l fun(k,f)=>if b2 then S (e f) (h.b 6 k)else S (h.b 6 k) (e f))+n o:=by
  intro b2 l;induction l with
  | nil=>intro o;simp[Q]
  | cons x xs ih=>intro o;rcases x with⟨k,f⟩;simp only[it,ih,Q];cases b2<;>simp[E]<;>ring
 have q:∀(A:j4 St u),n (hY e R h A)=(match A.1 with | none=>0 | some f=>S (e f) R)+(match A.2.1 with | none=>0 | some f=>S R (e f))+A.2.2.1*S R R+(Q A.2.2.2.1 fun(k,f)=>S (e f) (h.b 6 k))+(Q A.2.2.2.2.1 fun(k,f)=>S (h.b 6 k) (e f))+n A.2.2.2.2.2:=by
  rintro⟨a2,a1,zW,c0,c2,a6⟩;unfold hY;dsimp only;let o0:=if zW==0 then a6 else(R,R,zW)::a6;let o1:=match a2 with | none=>o0 | some f=>(e f,R,1)::o0
  let o2:=match a1 with | none=>o1 | some f=>(R,e f,1)::o1
  have h1':=a8 W c2 (c0.foldl (fun o (k,f)=>(e f,h.b 6 k,1)::o) o2);have h2':=a8 V c0 o2;simp only[aI,↓ag]at h1' h2';change n (c2.foldl _ (c0.foldl _ o2))=_;rw[h1',h2'];cases a2<;>cases a1<;>(by_cases hz:zW=0<;>simp[o2,o1,o0,hz,E]<;>try ring)
 have c1:∀(b2:U)(k:Z)(f:bQ St)(l:J (Z×bQ St)),(Q (iy a5 k f l) fun(k',g)=>if b2 then S (e g) (h.b 6 k')else S (h.b 6 k') (e g))=(if b2 then S (e f) (h.b 6 k)else S (h.b 6 k) (e f))+(Q l fun(k',g)=>if b2 then S (e g) (h.b 6 k')else S (h.b 6 k') (e g)):=(by intro b2 k f l;induction l with | nil=>simp[iy,Q] | cons x xs ih=>{rcases x with⟨k',g⟩;unfold iy;by_cases hk:(k==k')=V;{rw[aN hk];simp only[bW]at hk;subst hk;simp only[Q];cases b2;{simp only[aI,↓ag,a3];ring};{simp only[↓ag,a4];ring}};{rw[aJ hk];simp only[Q,ih];ring}});have b3:∀(F:u->Z)(_:∀f g,F (e (fG a5 f g))=F (e f)+F (e g))(_:∀w f,F (e (dF sc w f))=w*F (e f))(_:F (e (fun _ _ _ _=>z))=0)(L:J (U×U)×J (U×U)×Z->J (U×U))(eb:J (J (U×U)×J (U×U)×Z)),F (j (aB (fun a b c d=>gQ eb fun x=>(b8 (L x) a b c d).c x.2.2)))=Q eb fun x=>x.2.2*F (j (aB (b8 (L x)))):=by intro F g0 e1 h6 L eb;induction eb with | nil=>simp only[gQ,Q,h3,f0,h6] | cons x xs ih=>{simp only[gQ,Q,h3,d0,e2]at ih ⊢;have h1:=g0 (fun a b c d=>sc x.2.2 (T (b8 (L x) a b c d))) (fun a b c d=>T (gQ xs fun y=>(b8 (L y) a b c d).c y.2.2));unfold fG at h1;dsimp only at h1;rw[h1,ih];have h2:=e1 x.2.2 (fun a b c d=>T (b8 (L x) a b c d));unfold dF at h2;split_ifs at h2 with hw;{simp only[bW]at hw;simp only[hw,h0,e7]};{rw[h2]}}
 have c4:∀(F:u->Z)(_:∀f g,F (e (fG a5 f g))=F (e f)+F (e g))(_:∀w f,F (e (dF sc w f))=w*F (e f))(L:J (U×U)×J (U×U)×Z->J (U×U))(i:Z)(l:J (J (U×U)×J (U×U)×Z))(o:a9 (bQ St)),(∀x∈l,(L x).length=m)->(match l.foldl (fun s x=>match s with | none=>H (dF sc (i*x.2.2) (I (L x))) | some g=>H (fG a5 g (dF sc (i*x.2.2) (I (L x))))) o with
     | none=>0 | some f=>F (e f)) =
    (match o with | none=>0 | some f=>F (e f))+i*Q l fun x=>x.2.2*F (j (aB (b8 (L x)))):=by
  intro F g0 e1 L i l;induction l with | nil=>intro o _;simp[Q] | cons x xs ih=>{intro o hl;simp only[it,Q];rw[ih _ (fun y hy=>hl y (cx _ hy))];have hp:=hl _ cy;cases o with | none=>simp only[e1,b4 _ hp];ring | some g=>simp only[g0,e1,b4 _ hp];ring}
 have hsZ':j (aB fZ)=R:=d3.symm
 have g2:∀(A:j4 St u)(a0 i:Z),a0 < t.length->n (hY e R h (lv a5 sc e I B N m A (a0,i)))=n (hY e R h A)+i*n ((gf (aB fZ) ((t.getD a0 []).map gh) m).map fun(sL,sR,w)=>(j sL,j sR,w)):=by
  intro A a0 i h4;rcases A with⟨a2,a1,zW,c0,c2,a6⟩;unfold lv;dsimp only;have h9:B.b N a0=(t.getD a0 []).map gh:=(by simp only[B];rw[bf.d _ N _ a0 (by omega),oP _ _ [] [] a0 h4]);rw[h9];set cr:=(t.getD a0 []).map gh;unfold gf;dsimp only;cases j2:fb W cr<;>cases k0:fb V cr;{simp only[di,iY,↓ag];split_ifs with hw;{simp[P]};{simp only[cb,dN,q,E,P,aY,hsZ'];ring}};{simp only[di,d8,ji,iY,aI,↓ag,cb,dN,E,P,e7,aY,hsZ'];rw[b3 (S R) (a3 R) (fun w=>b1 w R) (d4 R) (fun x=>x.2.1) (aC cr m)];split_ifs with c3;{simp only[nx]at c3;rw[c3];simp[Q]};{simp only[q,c4 (S R) (a3 R) (fun w=>b1 w R) (fun x=>x.2.1) i _ a1 (fun x hx=>(mn cr m x hx).2)];ring}};{simp only[di,d8,kC,iY,aI,↓ag,cb,dN,E,P,e7,aY,hsZ'];rw[b3 (fun s=>S s R) (fun f g=>a4 f g R) (fun w f=>b0 w f R) (e3 R) (fun x=>x.1) (aC cr m)];split_ifs with c3;{simp only[nx]at c3;rw[c3];simp[Q]};{simp only[q,c4 (fun s=>S s R) (fun f g=>a4 f g R) (fun w f=>b0 w f R) (fun x=>x.1) i _ a2 (fun x hx=>(mn cr m x hx).1)];ring}}
  . simp only[d8,ji,kC,aI,↓ag,gX]
    have e4:∀(l:J (J (U×U)×J (U×U)×Z))(acc':j4 St u),(∀x∈l,x.1.length=m/\x.2.1.length=m)->n (hY e R h (l.foldl (fun(a2,a1,zW,c0,c2,a6) (pL,pR,w)=>match fd pR 0 with
        | some (a7,v,r)=>(a2,a1,zW,iy a5 (3*a7+eK v r) (dF sc (i*w) (I pL)) c0,c2,a6)
        | none=>
         match fd pL 0 with
         | some (a7,v,r)=>(a2,a1,zW,c0,iy a5 (3*a7+eK v r) (dF sc (i*w) (I pR)) c2,a6)
         | none=>(a2,a1,zW,c0,c2,(e (I pL),e (I pR),i*w)::a6)) acc')) =
       n (hY e R h acc')+i*n (l.map ((fun(sL,sR,w)=>(j sL,j sR,w)) ∘ fun(pL,pR,w)=>(aB (b8 pL),aB (b8 pR),w))):=by
      intro l;induction l with | nil=>intro acc' _;simp[P] | cons x xs ih=>{intro acc' hl;rcases x with⟨pL,pR,w⟩;obtain⟨f1,g1⟩:=hl _ cy;simp only[it,cb,iX,E];rw[ih _ (fun y hy=>hl y (cx _ hy))];rcases acc' with⟨aL,aR,zW',bR,bL,rs⟩;cases h5:fd pR 0 with | some xR=>{rcases xR with⟨a7,v,r⟩;have hA:=c1 V (3*a7+eK v r) (dF sc (i*w) (I pL)) bR;simp only[↓ag]at hA;simp only[q,hA,b0,b4 pL f1,d2 pR a7 v r g1 h5];ring} | none=>{cases h8:fd pL 0 with | some xL=>{rcases xL with⟨a7,v,r⟩;have hA:=c1 W (3*a7+eK v r) (dF sc (i*w) (I pR)) bL;simp only[aI,↓ag]at hA;simp only[q,hA,b1,b4 pR g1,d2 pL a7 v r f1 h8];ring} | none=>simp only[q,E,b4 pL f1,b4 pR g1];ring}}
    exact e4 (aC cr m) (a2,a1,zW,c0,c2,a6) (mn cr m)
 have f2:∀(l:J (Z×Z))(A:j4 St u),(∀p∈l,p.1 < t.length)->n (hY e R h (l.foldl (lv a5 sc e I B N m) A))=n (hY e R h A)+Q l fun(a0,i)=>i*n ((gf (aB fZ) ((t.getD a0 []).map gh) m).map fun(sL,sR,w)=>(j sL,j sR,w)):=(by intro l;induction l with | nil=>intro A _;simp[Q] | cons x xs ih=>{intro A hl;rcases x with⟨a0,i⟩;simp only[it,Q];rw[ih _ (fun y hy=>hl y (cx _ hy)),g2 A a0 i (hl _ cy)];ring});change n (hI a5 sc e I R h B N m d1)=_;unfold hI;rw[f2 d1 (G,G,0,[],[],[]) g3,q];simp only[Q,P,eB,aY,eN];rfl
def dG {b d:Type}(a:b->U->U->U->U->U->U->a9 U->a9 U->d)(k:d->d->Z->Z->Z->Z->Z->Z)(l:J (b×b×Z))(c:U)(q:b6)(i e j f:a9 U)(s:Z):Z:=
 let(tl,tr,bl,br):=q
 Q l fun(g,h,w)=>
  if c then w*k (a g tl.d tl.b tl.j tr.d tr.b tr.j i e) (a h bl.d bl.b bl.j br.d br.b br.j j f) tl.h tl.i bl.h bl.i s
  else         w*k (a g tl.e tl.b tl.k bl.e bl.b bl.k i e) (a h tr.e tr.b tr.k br.e br.b br.k j f) tl.f tl.g tr.f tr.g s
lemma oY {d e:Type}(A:J (d×Z))(B:J (e×Z))(f:d->Z)(g:e->Z):(Q A fun(r,a)=>a*f r)*(Q B fun(c,b)=>b*g c)=Q A fun(r,a)=>Q B fun(c,b)=>a*b*(f r*g c):=by rw[<-lz];apply bA;rintro⟨r,a⟩ _;rw[<-fg];apply bA;rintro⟨c,b⟩ _;ring
lemma pu (c e b d:C4)(a:Z)(k:a9 U->a9 U->a9 U->a9 U->a9 U->a9 U->a9 U->a9 U->Z):let m:=gL a;(az c.l c.b ((m/2)%2==1) (m%2==1) fun g o=>az e.l e.b ((m/8)%2==1) ((m/4)%2==1) fun n p=>az b.l b.b ((m/32)%2==1) ((m/16)%2==1) fun j f=>az d.l d.b ((m/128)%2==1) ((m/64)%2==1) fun l i=>k g o n p j f l i) =
  (az c.l c.b ((a/2)%2==1) (a%2==1) fun g o=>az e.l e.b ((a/8)%2==1) ((a/4)%2==1) fun n p=>az b.l b.b ((a/32)%2==1) ((a/16)%2==1) fun j f=>az d.l d.b ((a/128)%2==1) ((a/64)%2==1) fun l i=>k g o n p j f l i):=by
 obtain⟨s,x,q,v,t,w,r,u⟩:=sV a;exact(lu _ _ _ _ _ _ s (fun h=>x (s ▸ h)) _).trans (ck _ _ _ _ _ _ fun _ _=>(lu _ _ _ _ _ _ q (fun h=>v (q ▸ h)) _).trans (ck _ _ _ _ _ _ fun _ _=>(lu _ _ _ _ _ _ t (fun h=>w (t ▸ h)) _).trans (ck _ _ _ _ _ _ fun _ _=>lu _ _ _ _ _ _ r (fun h=>u (r ▸ h)) _)))
lemma nV {St u Cs p2:Type}(z:St)(g1:St->St->St)(sc:Z->St->St)(a1:U->U->U->U->U->U->St)(T:U->U->St->St)(e:bQ St->u)(l:b7->u)(E:aq->St)(m3:(U->U->U->U->bf St)->p2)(S:p2->U->U->U->U->bf St)(h:u->U->U->U->U->U->U->a9 U->a9 U->Cs)(mp:Cs->Cs->Z->Z->Z->Z->Z->Z)(h2:Cs->Cs->Cs)(h8:Z->Cs->Cs)(p4:Cs)(o:J (u×u×Z)->J (u×u×Z)->U->U->U->U->U->U->U->U->b6->Z)(h7 i:U->U->U->Prop)(k L:Z)(s6:1<=k)(u0:k<=3)(m:Z)(u2:2<=m)(s0:m<=16)(j:J (J Z))(a2:J (Z×Z×Z×Z))(p5:J (Z×J (Z×Z)×J (Z×Z)))(d2:J Z)(q0:∀f:bm->Z,Q (iO k) (fun p=>p.2*f p.1)=Q (a2.map (hW j)) (fun p=>p.2*f p.1))(r4:iJ (kf p5)=iJ (a2.map fun(r,c,I,w)=>(r,c,gL I,w)))(v0:∀x∈p5,(∀p∈x.2.1,p.1 < j.length)/\(∀p∈x.2.2,p.1 < j.length))(q2:j.length<=2^L)(s5:dl.filter (je (5-k))=d2.map cN)(k1:∀f a b c d,h7 a b c->S (m3 f) a b c d=f a b c d)(p8:∀f,l (aB f)=e (fun a b c d=>E (f a b c d)))(N:∀f g,(∀a b c d,h7 a b c->f a b c d=g a b c d)->e f=e g)(p3:∀a b c d v r,E (cX a b c d v r)=a1 a b c d v r)(q1:∀n st,E (ch n st)=fM (T W W) n (E st))(j1:∀p a b c d,E (b8 p a b c d)=gl z a1 T p a b c d)(p7:E eD=z)(h5:∀a b,E (a.add b)=g1 (E a) (E b))(m1:∀w a,E (a.c w)=sc w (E a))(r3:∀a,sc 1 a=a)(a5:∀f g t0 t1 tn b0 b1 bn ot ob,i t0 t1 tn->i b0 b1 bn->h (e (fG g1 f g)) t0 t1 tn b0 b1 bn ot ob=h2 (h (e f) t0 t1 tn b0 b1 bn ot ob) (h (e g) t0 t1 tn b0 b1 bn ot ob))(g0:∀w f t0 t1 tn b0 b1 bn ot ob,i t0 t1 tn->i b0 b1 bn->h (e (dF sc w f)) t0 t1 tn b0 b1 bn ot ob=h8 w (h (e f) t0 t1 tn b0 b1 bn ot ob))(h4:∀t0 t1 tn b0 b1 bn ot ob,i t0 t1 tn->i b0 b1 bn->h (e (fun _ _ _ _=>z)) t0 t1 tn b0 b1 bn ot ob=p4)(l2:∀a b c c0 c1 d0 d1 s,mp (h2 a b) c c0 c1 d0 d1 s=mp a c c0 c1 d0 d1 s+mp b c c0 c1 d0 d1 s)(n3:∀c a b c0 c1 d0 d1 s,mp c (h2 a b) c0 c1 d0 d1 s=mp c a c0 c1 d0 d1 s+mp c b c0 c1 d0 d1 s)(n1:∀w a c c0 c1 d0 d1 s,mp (h8 w a) c c0 c1 d0 d1 s=w*mp a c c0 c1 d0 d1 s)(n2:∀w c a c0 c1 d0 d1 s,mp c (h8 w a) c0 c1 d0 d1 s=w*mp c a c0 c1 d0 d1 s)(m2:∀c c0 c1 d0 d1 s,mp p4 c c0 c1 d0 d1 s=0)(m4:∀c c0 c1 d0 d1 s,mp c p4 c0 c1 d0 d1 s=0)(l1:∀c:C4,i c.e c.b c.k)(n0:∀c:C4,i c.d c.b c.j)(h0:∀y t c4 d3 a6 f0 a8 a7 c2 d4 q,q∈d2.map cN->o (y.map fun(sL,sR,w)=>(l sL,l sR,w)) (t.map fun(sT,sB,w)=>(l sT,l sB,w)) c4 d3 a6 f0 a8 a7 c2 d4 q=b5 (5-k) y t c4 d3 a6 f0 a8 a7 c2 d4 q)(f2:∀y t I q,let fm:=gL I;o y t (fm%2==1) ((fm/2)%2==1) ((fm/4)%2==1) ((fm/8)%2==1) ((fm/16)%2==1) ((fm/32)%2==1) ((fm/64)%2==1) ((fm/128)%2==1) q=o y t (I%2==1) ((I/2)%2==1) ((I/4)%2==1) ((I/8)%2==1) ((I/16)%2==1) ((I/32)%2==1) ((I/64)%2==1) ((I/128)%2==1) q)
  (heval_nilL:∀t c4 d3 a6 f0 a8 a7 c2 d4 q,o [] t c4 d3 a6 f0 a8 a7 c2 d4 q=0)
  (heval_nilR:∀y c4 d3 a6 f0 a8 a7 c2 d4 q,o y [] c4 d3 a6 f0 a8 a7 c2 d4 q=0)
  (heval_bilin:∀(y t:J (u×u×Z))(A B:J (Z×Z))(P:Z->J (u×u×Z))(c4 d3 a6 f0 a8 a7 c2 d4:U)(q:b6),(∀o1 o2 o3 o4 sL,dG h mp y W q o1 o2 o3 o4 sL=Q A fun(r,a)=>a*dG h mp (P r) W q o1 o2 o3 o4 sL)->(∀o1 o2 o3 o4 sT,dG h mp t V  q o1 o2 o3 o4 sT=Q B fun(c,bt)=>bt*dG h mp (P c) V  q o1 o2 o3 o4 sT)->o y t c4 d3 a6 f0 a8 a7 c2 d4 q=Q A fun(r,a)=>Q B fun(c,bt)=>a*bt*o (P r) (P c) c4 d3 a6 f0 a8 a7 c2 d4 q):
  PM k m=jB z g1 sc a1 T e m3 S o L j p5 d2 m:=by
 let fZ:bQ aq:=fun a b c d=>ch (m-1) (cX a b c d W W)
 let P (l0:Z):J (u×u×Z):=
  (gf (aB fZ) ((j.getD l0 []).map gh) m).map
   fun(sL',sR',w)=>(l sL',l sR',w)
 let qs:=d2.map cN
 let F (r c I:Z):Z:=
  Q qs (o (P r) (P c) (I%2==1) ((I/2)%2==1) ((I/4)%2==1) ((I/8)%2==1) ((I/16)%2==1) ((I/32)%2==1) ((I/64)%2==1) ((I/128)%2==1))
 have h1:PM k m=Q (a2.map fun(r,c,I,w)=>(r,c,gL I,w)) (fun(r,c,I,w)=>w*F r c I):=(by rw[qL k m s6 u0 u2,q0 (bX (5-k) m),dw,dw];apply bA;rintro⟨iR,iC,I,f1⟩ _;simp only[hW,oC,bX,F,qs];rw[vU dl (je (5-k)) _ (fun q _ hq=>sh (5-k) (by omega) _ _ _ _ _ _ _ _ _ _ q hq),s5];apply al (f1*·);apply bA;intro q hq;rw[<-h0 _ _ _ _ _ _ _ _ _ _ q hq,<-f2]);rw[h1,<-pD F,<-r4,pD F,vT F];unfold jB;dsimp only;set a3:=m3 fun a b c d=>bf.c z 4 (k8 (T W W) m (a1 a b c d W W));set sZ:=e fun a b c d=>(S a3 a b c d).b 4 (m-1)
 set g2:=m3 fun a b c d=>
  let p0:=S a3 a b c d
  bf.c z 6 ((bu m).flatMap fun c3=>let r1 (v r:U):=fM (T W W) (m-c3-1) (if c3==0 then a1 a b c d v r else T v r (p0.b 4 (c3-1)));[r1 V W,r1 W V,r1 V V])
 set a0:=bf.c sZ 6 ((bu (3*m)).map fun k=>e fun a b c d=>(S g2 a b c d).b 6 k);set R:=bf.c [] L (j.map fun u1=>u1.map gh);set a4:=iM z a1 T (S a3) (S g2);have s4:sZ=l (aB fZ):=(by rw[p8];apply N;intro a b c d hc;simp only[a3,k1 _ a b c d hc,fZ,q1,p3];rw[bf.d _ 4 _ (m-1) (by omega),op _ _ m _ (m-1) (by omega)]);have n4:∀p,p.length=m->e (a4 p)=l (aB (b8 p)):=(by intro p hp;rw[p8];apply N;intro a b c d hc;exact(vr z a1 T (S a3) (S g2) m (by omega) s0 p hp a b c d (k1 _ a b c d hc) (k1 _ a b c d hc)).trans (j1 p a b c d).symm);have p6:∀p c3 v r,p.length=m->fd p 0=H (c3,v,r)->a0.b 6 (3*c3+eK v r)=l (aB (b8 p)):=(by intro p c3 v r hp ho;obtain⟨_,s3,_,_⟩:=pa p 0 c3 v r ho;simp only[fE,hp]at s3;have v1:eK v r<3:=(by cases v<;>cases r<;>decide);simp only[a0];rw[bf.d _ 6 _ (3*c3+eK v r) (by omega),oP _ _ 0 sZ _ (by simp;omega),aD,List.getElem?_range (by omega),bg,<-n4 p hp];apply N;intro a b c d _;simp only[a4,iM,ho])
 have p1:∀(g3:J (Z×Z))(_:∀p∈g3,p.1 < j.length)(h3:U)(q:b6)(o1 o2 o3 o4:a9 U)(s:Z),dG h mp (hI g1 sc e a4 sZ a0 R L m g3) h3 q o1 o2 o3 o4 s=Q g3 fun(l0,f1)=>f1*dG h mp (P l0) h3 q o1 o2 o3 o4 s:=by
  intro g3 r2 h3 q o1 o2 o3 o4 s;rcases q with⟨tl,tr,bl,br⟩
  have s2:∀(t1 b1 h6 t2 b2 k0 t3 b3 h9 t4 b4 j2:U)(c0 c1 d0 d1:Z),i t1 b1 h6->i t2 b2 k0->i t3 b3 h9->i t4 b4 j2->Q (hI g1 sc e a4 sZ a0 R L m g3) (fun(sL',sR',w)=>w*mp (h sL' t1 b1 h6 t2 b2 k0 o1 o2) (h sR' t3 b3 h9 t4 b4 j2 o3 o4) c0 c1 d0 d1 s)=Q g3 fun(l0,f1)=>f1*Q (P l0) (fun(sL',sR',w)=>w*mp (h sL' t1 b1 h6 t2 b2 k0 o1 o2) (h sR' t3 b3 h9 t4 b4 j2 o3 o4) c0 c1 d0 d1 s):=
   fun t1 b1 h6 t2 b2 k0 t3 b3 h9 t4 b4 j2 c0 c1 d0 d1 e1 e2 e3 e4=>
    w9 z g1 sc e l E a4 sZ a0 (fun sL' sR'=>mp (h sL' t1 b1 h6 t2 b2 k0 o1 o2) (h sR' t3 b3 h9 t4 b4 j2 o3 o4) c0 c1 d0 d1 s)
     m L j q2 g3 r2
     (fun f g s'=>by simp only[a5 f g _ _ _ _ _ _ _ _ e1 e2,l2])
     (fun s' f g=>by simp only[a5 f g _ _ _ _ _ _ _ _ e3 e4,n3])
     (fun w f s'=>by simp only[g0 w f _ _ _ _ _ _ _ _ e1 e2,n1])
     (fun w s' f=>by simp only[g0 w f _ _ _ _ _ _ _ _ e3 e4,n2])
     (fun s'=>by rw[h4 _ _ _ _ _ _ _ _ e1 e2,m2])
     (fun s'=>by rw[h4 _ _ _ _ _ _ _ _ e3 e4,m4])
     p8 p7 h5 m1 r3 s4 n4 p6
  cases h3;{exact s2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (l1 tl) (l1 bl) (l1 tr) (l1 br)};{exact s2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (n0 tl) (n0 tr) (n0 bl) (n0 br)}
 apply bA;rintro⟨I,A,B⟩ r0;obtain⟨hA,hB⟩:=v0 (I,A,B) r0;set y:=hI g1 sc e a4 sZ a0 R L m A;set t:=hI g1 sc e a4 sZ a0 R L m B;have s1:Q qs (o y t (I%2==1) ((I/2)%2==1) ((I/4)%2==1) ((I/8)%2==1) ((I/16)%2==1) ((I/32)%2==1) ((I/64)%2==1) ((I/128)%2==1))=Q A fun(r,a)=>Q B fun(c,bt)=>a*bt*F r c I:=(by rw[bA _ _ _ (fun q _=>heval_bilin y t A B P _ _ _ _ _ _ _ _ q (p1 A hA W q) (p1 B hB V q)),jR];apply bA;rintro⟨r,a⟩ _;rw[jR];apply bA;rintro⟨c,bt⟩ _;rw[fg]);rw[<-s1];split_ifs with hR hL;{simp only[nx]at hR;rw[hR];rw[bA _ _ (fun _=>0) (fun q _=>heval_nilR _ _ _ _ _ _ _ _ _ q),gp]};{simp only[nx]at hL;rw[hL];rw[bA _ _ (fun _=>0) (fun q _=>heval_nilL _ _ _ _ _ _ _ _ _ q),gp]};{rfl}
def gP (s:b7):dP:=
 let a (t0 t1 tn:U):B6 B9:=
  ⟨s.c t0 t1 tn W W W,s.c t0 t1 tn W V W,s.c t0 t1 tn W V V,s.c t0 t1 tn V W W,s.c t0 t1 tn V W V,s.c t0 t1 tn V V W⟩
 ⟨a W W W,a W V W,a W V V,a V W W,a V W V,a V V W⟩
lemma lq (s:b7)(f c d b a e:U)(g:d=V->f≠c)(h:e=V->b≠a):(gP s).c f c d b a e=s.c f c d b a e:=by cases f<;>cases c<;>cases d<;>cases b<;>cases a<;>cases e<;>first|rfl|exact absurd rfl (g rfl)|exact absurd rfl (h rfl)
lemma rk (f g:bQ aq)(h:∀a b c d,(c=V->a≠b)->f a b c d=g a b c d):et f=et g:=by simp only[et,h W W W W (by decide),h W W W V (by decide),h W V W W (by decide),h W V W V (by decide),h W V V W (by decide),h W V V V (by decide),h V W W W (by decide),h V W W V (by decide),h V W V W (by decide),h V W V V (by decide),h V V W W (by decide),h V V W V (by decide)]
lemma sp (b:Z)(c f:J (b7×b7×Z))(o m n p t s l u:U)(q:b6):f8 b (c.map fun(i,h,w)=>(gP i,gP h,w)) (f.map fun(j,k,w)=>(gP j,gP k,w)) o m n p t s l u q=b5 b c f o m n p t s l u q:=by
 rcases q with⟨a,g,d,e⟩;unfold f8 b5;dsimp only;split_ifs with y;{rfl}
 . have x:(c.map fun(i,h,w)=>(gP i,gP h,w)).map
     (fun(i,h,w)=>(i.c a.e a.b a.k d.e d.b d.k,h.c g.e g.b g.k e.e e.b e.k,w))=c.map fun(i,h,w)=>(i.c a.e a.b a.k d.e d.b d.k,h.c g.e g.b g.k e.e e.b e.k,w):=by
    rw[gX];apply kD;rintro⟨i,h,w⟩ _;simp only[iX,lq i _ _ _ _ _ _ a.p d.p,lq h _ _ _ _ _ _ g.p e.p]
   have v:(f.map fun(j,k,w)=>(gP j,gP k,w)).map
     (fun(j,k,w)=>(j.c a.d a.b a.j g.d g.b g.j,k.c d.d d.b d.j e.d e.b e.j,w))=f.map fun(j,k,w)=>(j.c a.d a.b a.j g.d g.b g.j,k.c d.d d.b d.j e.d e.b e.j,w):=by
    rw[gX];apply kD;rintro⟨j,k,w⟩ _;simp only[iX,lq j _ _ _ _ _ _ a.o g.o,lq k _ _ _ _ _ _ d.o e.o]
   rw[x,v]
   refine ck _ _ _ _ _ _ fun _ _=>ck _ _ _ _ _ _ fun _ _=>
    ck _ _ _ _ _ _ fun _ _=>ck _ _ _ _ _ _ fun _ _=>?_
   rcases b-a.sum with _|_|_|_|_|_|r<;>simp only[fo]<;>ring
lemma sq (b:Z)(c d:J (dP×dP×Z))(a:Z)(q:b6):let m:=gL a;f8 b c d (m%2==1) ((m/2)%2==1) ((m/4)%2==1) ((m/8)%2==1) ((m/16)%2==1) ((m/32)%2==1) ((m/64)%2==1) ((m/128)%2==1) q=f8 b c d (a%2==1) ((a/2)%2==1) ((a/4)%2==1) ((a/8)%2==1) ((a/16)%2==1) ((a/32)%2==1) ((a/64)%2==1) ((a/128)%2==1) q:=by rcases q with⟨g,f,e,h⟩;unfold f8;dsimp only;split_ifs;{rfl};{exact pu g f e h a _}
lemma sr (b:Z)(a:J (dP×dP×Z))(j i g c f d e h:U)(q:b6):f8 b [] a j i g c f d e h q=0:=by
 rcases q with⟨k,m,l,n⟩;unfold f8;dsimp only;split_ifs;{rfl}
 . simp only[dN,Q,e6,nC]
   match b-k.sum with | 0 | 1 | 2 | 3 | 4 | 5 | _+6=>simp only[aY,eJ]
lemma ss (b:Z)(a:J (dP×dP×Z))(j i g c f d e h:U)(q:b6):f8 b a [] j i g c f d e h q=0:=by
 rcases q with⟨k,m,l,n⟩;unfold f8;dsimp only;split_ifs;{rfl}
 . simp only[dN,Q,eO,↓ag]
   match b-k.sum with | 0 | 1 | 2 | 3 | 4 | 5 | _+6=>simp only[aY,eJ]
def i7 (s:dP)(h d e c a g:U)(b f:a9 U):O:=(s.c h d e c a g).b b f
lemma so (b:Z)(d e:J (dP×dP×Z))(A B:J (Z×Z))(P:Z->J (dP×dP×Z))(v k s w y x j L:U)(q:b6)(a0:∀t E z F f,dG i7 bd d W q t E z F f=Q A fun(r,a)=>a*dG i7 bd (P r) W q t E z F f)(T:∀t E z F g,dG i7 bd e V q t E z F g=Q B fun(c,i)=>i*dG i7 bd (P c) V q t E z F g):f8 b d e v k s w y x j L q=Q A fun(r,a)=>Q B fun(c,i)=>a*i*f8 b (P r) (P c) v k s w y x j L q:=by
 rcases q with⟨tl,tr,bl,br⟩;unfold f8;dsimp only;split_ifs with a1;{simp[gp]}
 . simp only[dw,fo,<-pv,<-px]
   refine ck _ _ _ _ _ _ fun R n=>ck _ _ _ _ _ _ fun l N=>
    ck _ _ _ _ _ _ fun m I=>ck _ _ _ _ _ _ fun p S=>?_
   let u f ps:=dG i7 bd ps W (tl,tr,bl,br) R m l p f;let o g ps:=dG i7 bd ps V  (tl,tr,bl,br) n N I S g
   have h:∀f g,o g e*u f d=Q A fun(r,a)=>Q B fun(c,i)=>a*i*(o g (P c)*u f (P r)):=
    fun f g=>(by dsimp only[u,o];rw[nA,a0 R m l p f,T n N I S g,oY A B (fun r=>u f (P r)) (fun c=>o g (P c))];apply bA;rintro⟨r,a⟩ _;apply bA;rintro⟨c,i⟩ _;ring)
   simp only[u,o,dG,i7,aI,↓ag]at h;rcases b-tl.sum with _|_|_|_|_|_|r<;>simp only[h,<-lx,kI,gp,e6]
lemma sM {g:Type}(f:U->U->U->U->g)(c a b d:U)(e:b=V->c≠a):mu (mE f) c a b d=f c a b d:=by cases c<;>cases a<;>cases b<;>cases d<;>first|rfl|exact absurd rfl (e rfl)
lemma iB (w:Z)(a:O)(b c:Z):(a.c w).b b c=w*a.b b c:=by rcases b with _|_|_|_|_|_|b<;>rcases c with _|_|_|_|_|_|c<;>simp[O.c,O.b]
lemma vH (s:aq):s.c 1=s:=by
 have h:∀c:O,c.c 1=c:=fun c=>by apply O.k;intro _ _ _;rw[iB,e7]
 rcases s with⟨_,_,_,_,_,_,_,_,_,_⟩;simp only[aq.c,h]
lemma sC (d c e b:U)(w:Z)(a:aq):c5 d c e b (a.c w)=(c5 d c e b a).c w:=by apply O.k;intro j i _;rw[iB,iG,iG,gU];apply ao rfl;intro h _;rw[gU];apply ao rfl;intro f _;rw[gU];apply ao rfl;intro g _;split_ifs;{cases h<;>cases b<;>cases f<;>cases g<;>simp[aq.c,aq.g,iB,O.i]};{simp}
lemma t8 (w:Z)(i j:O)(d f c e h:Z):bd (i.c w) j d f c e h=w*bd i j d f c e h:=by by_cases g:h<=5;{rw[eG _ _ _ _ _ _ _ g,eG _ _ _ _ _ _ _ g,gU];apply ao rfl;intro a _;rw[gU];apply ao rfl;intro b _;split_ifs<;>simp[iB,mul_assoc]};{match h with | 0 | 1 | 2 | 3 | 4 | 5=>omega | _+6=>simp[bd]}
lemma t9 (w:Z)(i j:O)(d f c e h:Z):bd i (j.c w) d f c e h=w*bd i j d f c e h:=by by_cases g:h<=5;{rw[eG _ _ _ _ _ _ _ g,eG _ _ _ _ _ _ _ g,gU];apply ao rfl;intro a _;rw[gU];apply ao rfl;intro b _;split_ifs<;>(simp[iB];try ring)};{match h with | 0 | 1 | 2 | 3 | 4 | 5=>omega | _+6=>simp[bd]}
lemma rl (j l:bQ aq)(f c d b a e:U)(i:d=V->f≠c)(k:e=V->b≠a)(g h:a9 U):((et (fG aq.add j l)).c f c d b a e).b g h=(((et j).c f c d b a e).b g h).add (((et l).c f c d b a e).b g h):=by rw[gg _ _ _ _ _ _ _ i k,gg _ _ _ _ _ _ _ i k,gg _ _ _ _ _ _ _ i k];exact k9 j l f c d b a e g h
lemma rn (w:Z)(f:bQ aq)(g c d b a e:U)(j:d=V->g≠c)(l:e=V->b≠a)(i h:a9 U):((et (dF aq.c w f)).c g c d b a e).b i h=(((et f).c g c d b a e).b i h).c w:=by unfold dF;split_ifs with k;{simp only[bW]at k;subst k;apply O.k;intro o m _;rw[iB,e7]};{rw[gg _ _ _ _ _ _ _ j l,gg _ _ _ _ _ _ _ j l,fI,fI];apply O.k;intro o m _;rw[iB,g6,g6,gU];apply ao rfl;intro p _;rw[gU];apply ao rfl;intro n _;split_ifs;{cases p<;>cases n<;>simp[sC,iB]};{simp}}
lemma sP (k:Z)(a:aq):fM (dK W W) k a=ch k a:=by induction k generalizing a with | zero=>rfl | succ k ih=>exact ih (dK W W a)
lemma mj (b c:Z)(a:J (J Z))(e f:J (Z×J (Z×Z)×J (Z×Z)))(d:J Z)(m:Z):hZ b c a (e++f) d m=hZ b c a e d m+hZ b c a f d m:=by unfold hZ jB;dsimp only;exact ko _ _ _
lemma nH (k h:Z)(a2:1<=k)(a7:k<=3)(m:Z)(S:2<=m)(z:m<=16)(d:J (J Z))(e:J (Z×Z×Z×Z))(j:J (Z×J (Z×Z)×J (Z×Z)))(i:J Z)(l:iO k=e.map (hW d))(u:iJ (kf j)=iJ (e.map fun(r,c,fl,w)=>(r,c,gL fl,w)))(a0:∀x∈j,(∀p∈x.2.1,p.1 < d.length)/\(∀p∈x.2.2,p.1 < d.length))(o:d.length<=2^h)(a8:dl.filter (je (5-k))=i.map cN):PM k m=hZ (5-k) h d j i m:=
 nV eD aq.add aq.c cX dK et gP id
  mE mu i7 bd O.add (fun w c=>c.c w) dk (f8 (5-k))
  (fun a b n=>n=V->a≠b) (fun a b n=>n=V->a≠b)
  k h a2 a7 m S z d e j i (fun _=>by rw[l]) u a0 o a8
  sM (fun _=>rfl) rk (fun _ _ _ _ _ _=>rfl)
  (fun n st=>(sP n st).symm) (fun _ _ _ _ _=>rfl) rfl (fun _ _=>rfl) (fun _ _=>rfl) vH
  (fun f g F E I B A L P N t v=>rl f g F E I B A L t v P N)
  (fun w f F E I B A L P N t v=>rn w f F E I B A L t v P N)
  (fun F E I B A L P N t v=>by simp only[i7,gg _ _ _ _ _ _ _ t v,ka])
  mx my t8 t9 mz mA
  C4.p C4.o
  (fun s y a3 T a1 a4 a6 a5 R b2 q _=>sp _ s y a3 T a1 a4 a6 a5 R b2 q)
  (sq (5-k)) (sr (5-k)) (ss (5-k)) (so (5-k))
set_option maxRecDepth 8000 in
lemma nG (m:Z)(h:2<=m/\m<=16):PM 1 m=hZ 4 2 kS m9 fy m:=
 nH 1 2 (by omega) (by omega) m h.1 h.2 kS pp m9 fy
  vx (by decide) (by decide) (by decide)
  (by rw[jt,pN];exact al (pO cN) (by rfl))
set_option maxRecDepth 8000 in
lemma kJ (m:Z)(h:2<=m/\m<=16):PM 2 m=hZ 3 5 kT (ek++el++en++eo++es) ln m:=
 nH 2 5 (by omega) (by omega) m h.1 h.2 kT pq (ek++el++en++eo++es) ln
  vy (by decide) (by decide) (by decide) vh
def cK (a:O):an:=⟨a.f,a.g,a.m,a.h,a.j,a.n⟩
lemma rN (a:O)(c b:Z)(f:c+b<=2):(cK a).b c b=a.b c b:=by have e:c<=2:=(by omega);have d:b<=2:=(by omega);interval_cases c<;>interval_cases b<;>first|rfl|omega
lemma an.l (a b:an)(c d:Z):(a.add b).b c d=a.b c d+b.b c d:=by rcases c with _|_|_|c<;>rcases d with _|_|_|d<;>simp[an.add,an.b]
lemma an.i (w:Z)(a:an)(b c:Z):(a.c w).b b c=w*a.b b c:=by rcases b with _|_|_|b<;>rcases c with _|_|_|c<;>simp[an.c,an.b]
def gn (a:aq):bI:=⟨cK a.b,cK a.f,cK a.d,cK a.h,cK a.i,cK a.l,cK a.e,cK a.j,cK a.k,cK a.m⟩
lemma vJ (s:bI):s.c 1=s:=by
 have h:∀c:an,c.c 1=c:=fun⟨_,_,_,_,_,_⟩=>by simp[an.c]
 rcases s with⟨_,_,_,_,_,_,_,_,_,_⟩;simp only[bI.c,h]
lemma oM (f b e d c a:U):gn (cX f b e d c a)=l6 f b e d c a:=by cases f<;>cases b<;>cases e<;>cases d<;>cases c<;>cases a<;>rfl
lemma py (v a:U)(b:aq):gn (dK v a b)=jQ v a (gn b):=by cases v<;>cases a<;>rfl
lemma sD (b a d c:U)(e:aq):cK (c5 b a d c e)=bM b a d c (gn e):=by cases b<;>cases a<;>cases d<;>cases c<;>rfl
lemma sS (k:Z)(a:aq):gn (ch k a)=fM (jQ W W) k (gn a):=by induction k generalizing a with | zero=>rfl | succ k ih=>rw[ch,fM,ih,py]
lemma vq (a:J (U×U))(h e f g:U):gn (b8 a h e f g)=gl iv l6 jQ a h e f g:=by cases a with | nil=>rfl | cons p d=>{rcases p with⟨k,j⟩;simp only[b8,gl];have b:∀(l:J (U×U))(c:aq),gn (l.foldl (fun s q=>dK q.1 q.2 s) c)=l.foldl (fun s q=>jQ q.1 q.2 s) (gn c):=(by intro l;induction l with | nil=>intro _;rfl | cons q m i=>intro c;simp only[it,i,py]);rw[b,oM]}
def dB (b:B9):g5:=⟨cK b.h,cK b.i,cK b.g,cK b.k,cK b.l,cK b.j,cK b.e,cK b.f,cK b.d⟩
lemma kL (b:B9)(c a:a9 U):(dB b).b c a=cK (b.b c a):=by
 cases c<;>cases a<;>try rfl
 all_goals first|cases ‹U›<;>rfl|cases ‹U›<;>cases ‹U›<;>rfl
def fO (s:b7):dA:=
 let a (t0 t1 tn:U):B5 g5:=
  ⟨dB (s.c t0 t1 tn W W W),dB (s.c t0 t1 tn W V W),dB (s.c t0 t1 tn V W W),dB (s.c t0 t1 tn V W V),dB (s.c t0 t1 tn V V W)⟩
 ⟨a W W W,a W V W,a V W W,a V W V,a V V W⟩
lemma vu (f:bQ aq):fO (aB f)=e8 (fun a b c d=>gn (f a b c d)):=by simp only[fO,e8,fI,gN,eI,dB,sD];rfl
lemma lo (s:b7)(f c d b a e:U)(g:d=V->f=V/\c=W)(h:e=V->b=V/\a=W):(fO s).c f c d b a e=dB (s.c f c d b a e):=by cases f<;>cases c<;>cases d<;>cases b<;>cases a<;>cases e<;>first|rfl|exact absurd (g rfl) (by decide)|exact absurd (h rfl) (by decide)
lemma re (f g:bQ bI)(h:∀a b c d,(c=V->a=V/\b=W)->f a b c d=g a b c d):e8 f=e8 g:=by simp only[e8,h W W W W (by decide),h W W W V (by decide),h W V W W (by decide),h W V W V (by decide),h V W W W (by decide),h V W W V (by decide),h V W V W (by decide),h V W V V (by decide),h V V W W (by decide),h V V W V (by decide)]
lemma kN (c:C4)(f:c.m=V)(e:c.sum<=2)(g:c.k=V):c.e=V/\c.b=W:=by rcases c with⟨a,b,c',d⟩;cases a<;>cases b<;>cases c'<;>cases d<;>simp[C4.m,C4.sum,C4.k,Y]at f e g ⊢
lemma kM (c:C4)(f:c.m=V)(e:c.sum<=2)(g:c.j=V):c.d=V/\c.b=W:=by rcases c with⟨a,b,c',d⟩;cases a<;>cases b<;>cases c'<;>cases d<;>simp[C4.m,C4.sum,C4.j,Y]at f e g ⊢
lemma oQ (m l:O)(f g i j k:Z)(n:k+f+g<=2):c7 (cK m) (cK l) f g i j k=bd m l f g i j k:=by have o:k<=2:=(by omega);have e:∀(a b c d x:Z),a+b<=2->(if d<=b&&c<=a then x*(cK l).b (a-c) (b-d)else 0)=(if d<=b&&c<=a then x*l.b (a-c) (b-d)else 0):=(by intro a b c d x p;split_ifs with h;{rw[rN l _ _ (by omega)]};{rfl});interval_cases k<;>simp only[c7,bd,fE,iW,fh,show 2-1=1 by rfl];{exact e _ _ _ _ _ (by omega)};{rw[e _ _ _ _ _ (by omega),e _ _ _ _ _ (by omega)];rfl};{rw[e _ _ _ _ _ (by omega),e _ _ _ _ _ (by omega),e _ _ _ _ _ (by omega)];rfl}
lemma sW (a b h:an)(d f c e g:Z):c7 (a.add b) h d f c e g=c7 a h d f c e g+c7 b h d f c e g:=by rcases g with _|_|_|g<;>(simp only[c7,an.add];try split_ifs)<;>ring
lemma sX (h a b:an)(e f c d g:Z):c7 h (a.add b) e f c d g=c7 h a e f c d g+c7 h b e f c d g:=by rcases g with _|_|_|g<;>(simp only[c7,an.l];try split_ifs)<;>ring
lemma sY (w:Z)(f g:an)(b d a c e:Z):c7 (f.c w) g b d a c e=w*c7 f g b d a c e:=by rcases e with _|_|_|e<;>(simp only[c7,an.c];try split_ifs)<;>ring
lemma t5 (w:Z)(f g:an)(b d a c e:Z):c7 f (g.c w) b d a c e=w*c7 f g b d a c e:=by rcases e with _|_|_|e<;>(simp only[c7,an.i];try split_ifs)<;>ring
lemma t6 (f:an)(b d a c e:Z):c7 cE f b d a c e=0:=by rcases e with _|_|_|e<;>simp[c7,cE]
lemma t7 (h:an)(d f c e g:Z):c7 h cE d f c e g=0:=by
 have i:∀a b,cE.b a b=0:=fun a b=>by rcases a with _|_|_|a<;>rcases b with _|_|_|b<;>rfl
 rcases g with _|_|_|g<;>simp[c7,i]
lemma sj (g k:J (b7×b7×Z))(a4 a0 a2 a5 a7 a6 T b0:U)(q:b6)(b4:q.1.m=V/\q.2.1.m=V/\q.2.2.1.m=V/\q.2.2.2.m=V):f7 (g.map fun(e,z,w)=>(fO e,fO z,w)) (k.map fun(f,A,w)=>(fO f,fO A,w)) a4 a0 a2 a5 a7 a6 T b0 q=b5 2 g k a4 a0 a2 a5 a7 a6 T b0 q:=by
 rcases q with⟨a,c,b,i⟩;rcases b4 with⟨F,N,I,E⟩;unfold f7 b5;dsimp only;split_ifs with a3;{rfl}
 . simp only[d7,cd,lZ,not_lt]at a3;rcases a3 with⟨⟨⟨P,B⟩,R⟩,L⟩;let x:=g.map fun(e,z,w)=>(e.c a.e a.b a.k b.e b.b b.k,z.c c.e c.b c.k i.e i.b i.k,w);let y:=k.map fun(f,A,w)=>(f.c a.d a.b a.j c.d c.b c.j,A.c b.d b.b b.j i.d i.b i.j,w)
   have c1:(g.map fun(e,z,w)=>(fO e,fO z,w)).map
     (fun(e,z,w)=>(e.c a.e a.b a.k b.e b.b b.k,z.c c.e c.b c.k i.e i.b i.k,w))=x.map fun(h,l,w)=>(dB h,dB l,w):=by
    rw[gX,gX];apply kD;rintro⟨e,z,w⟩ _;simp only[iX,lo e _ _ _ _ _ _ (kN a F P) (kN b I R),lo z _ _ _ _ _ _ (kN c N B) (kN i E L)]
   have b2:(k.map fun(f,A,w)=>(fO f,fO A,w)).map
     (fun(f,A,w)=>(f.c a.d a.b a.j c.d c.b c.j,A.c b.d b.b b.j i.d i.b i.j,w))=y.map fun(j,m,w)=>(dB j,dB m,w):=by
    rw[gX,gX];apply kD;rintro⟨f,A,w⟩ _;simp only[iX,lo f _ _ _ _ _ _ (kM a F P) (kM c N B),lo A _ _ _ _ _ _ (kM b I R) (kM i E L)]
   rw[c1,b2];have c4:a.f+a.g=a.sum/\a.h+a.i=a.sum:=by simp only[C4.f,C4.g,C4.h,C4.i,C4.sum];omega
   have d:∀(u p n t o s r v:a9 U)(e f:Z),e+a.sum<=2->f+a.sum<=2->(let a1:=Q (y.map fun(j,m,w)=>(dB j,dB m,w)) fun(j,m,w)=>w*c7 (j.b p t) (m.b s v) a.h a.i b.h b.i f;if a1==0 then 0 else a1*Q (x.map fun(h,l,w)=>(dB h,dB l,w)) fun(h,l,w)=>w*c7 (h.b u o) (l.b n r) a.f a.g c.f c.g e) =
     (let S:=Q x fun(h,l,w)=>w*bd (h.b u o) (l.b n r) a.f a.g c.f c.g e;if S==0 then 0 else S*Q y fun(j,m,w)=>w*bd (j.b p t) (m.b s v) a.h a.i b.h b.i f):=by
    intro u p n t o s r v e f c2 c3;simp only[fo];have c0:Q (x.map fun(h,l,w)=>(dB h,dB l,w)) (fun(h,l,w)=>w*c7 (h.b u o) (l.b n r) a.f a.g c.f c.g e)=Q x (fun(h,l,w)=>w*bd (h.b u o) (l.b n r) a.f a.g c.f c.g e):=(by rw[dw];apply bA;rintro⟨h,l,w⟩ _;dsimp only;rw[kL,kL,oQ _ _ _ _ _ _ _ (by omega)]);have b1:Q (y.map fun(j,m,w)=>(dB j,dB m,w)) (fun(j,m,w)=>w*c7 (j.b p t) (m.b s v) a.h a.i b.h b.i f)=Q y (fun(j,m,w)=>w*bd (j.b p t) (m.b s v) a.h a.i b.h b.i f):=(by rw[dw];apply bA;rintro⟨j,m,w⟩ _;dsimp only;rw[kL,kL,oQ _ _ _ _ _ _ _ (by omega)]);rw[c0,b1,nA]
   refine ck _ _ _ _ _ _ fun u p=>ck _ _ _ _ _ _ fun n t=>
    ck _ _ _ _ _ _ fun o s=>ck _ _ _ _ _ _ fun r v=>?_
   have a8:2-a.sum<=2:=(by omega);generalize hrv:2-a.sum=b3 at a8 ⊢;interval_cases b3<;>dsimp only;{exact d _ _ _ _ _ _ _ _ 0 0 (by omega) (by omega)};{simp only[fh];rw[d _ _ _ _ _ _ _ _ 0 1 (by omega) (by omega),d _ _ _ _ _ _ _ _ 1 0 (by omega) (by omega)]};{simp only[fh,show 2-1=1 by rfl];rw[d _ _ _ _ _ _ _ _ 0 2 (by omega) (by omega),d _ _ _ _ _ _ _ _ 1 1 (by omega) (by omega),d _ _ _ _ _ _ _ _ 2 0 (by omega) (by omega)]}
lemma sl (b c:J (dA×dA×Z))(a:Z)(q:b6):let m:=gL a;f7 b c (m%2==1) ((m/2)%2==1) ((m/4)%2==1) ((m/8)%2==1) ((m/16)%2==1) ((m/32)%2==1) ((m/64)%2==1) ((m/128)%2==1) q=f7 b c (a%2==1) ((a/2)%2==1) ((a/4)%2==1) ((a/8)%2==1) ((a/16)%2==1) ((a/32)%2==1) ((a/64)%2==1) ((a/128)%2==1) q:=by rcases q with⟨f,e,d,g⟩;unfold f7;dsimp only;split_ifs;{rfl};{exact pu f e d g a _}
lemma sm (a:J (dA×dA×Z))(i h f b e c d g:U)(q:b6):f7 [] a i h f b e c d g q=0:=by
 rcases q with⟨j,l,k,m⟩;unfold f7;dsimp only;split_ifs;{rfl}
 . simp only[dN,Q,e6,nC]
   match 2-j.sum with | 0 | 1 | 2 | _+3=>simp only[aY,eJ]
lemma sn (a:J (dA×dA×Z))(i h f b e c d g:U)(q:b6):f7 a [] i h f b e c d g q=0:=by
 rcases q with⟨j,l,k,m⟩;unfold f7;dsimp only;split_ifs;{rfl}
 . simp only[dN,Q,eO,↓ag]
   match 2-j.sum with | 0 | 1 | 2 | _+3=>simp only[aY,eJ]
def iH (s:dA)(h d e c a g:U)(b f:a9 U):an:=(s.c h d e c a g).b b f
lemma si (b d:J (dA×dA×Z))(A B:J (Z×Z))(P:Z->J (dA×dA×Z))(u j p v x w i I:U)(q:b6)(a0:∀s z y E e,dG iH c7 b W q s z y E e=Q A fun(r,a)=>a*dG iH c7 (P r) W q s z y E e)(S:∀s z y E f,dG iH c7 d V q s z y E f=Q B fun(c,h)=>h*dG iH c7 (P c) V q s z y E f):f7 b d u j p v x w i I q=Q A fun(r,a)=>Q B fun(c,h)=>a*h*f7 (P r) (P c) u j p v x w i I q:=by
 rcases q with⟨T,tr,bl,br⟩;unfold f7;dsimp only;split_ifs with a1;{simp[gp]}
 . simp only[dw,fo,<-pv,<-px]
   refine ck _ _ _ _ _ _ fun N m=>ck _ _ _ _ _ _ fun k L=>
    ck _ _ _ _ _ _ fun l F=>ck _ _ _ _ _ _ fun o R=>?_
   let t e ps:=dG iH c7 ps W (T,tr,bl,br) N l k o e;let n f ps:=dG iH c7 ps V  (T,tr,bl,br) m L F R f
   have g:∀e f,n f d*t e b=Q A fun(r,a)=>Q B fun(c,h)=>a*h*(n f (P c)*t e (P r)):=
    fun e f=>(by dsimp only[t,n];rw[nA,a0 N l k o e,S m L F R f,oY A B (fun r=>t e (P r)) (fun c=>n f (P c))];apply bA;rintro⟨r,a⟩ _;apply bA;rintro⟨c,h⟩ _;ring)
   simp only[t,n,dG,iH,aI,↓ag]at g;rcases 2-T.sum with _|_|_|r<;>simp only[g,<-lx,kI,gp,e6]
lemma sK {g:Type}(f:U->U->U->U->g)(c a b d:U)(e:b=V->c=V/\a=W):ms (mD f) c a b d=f c a b d:=by cases c<;>cases a<;>cases b<;>cases d<;>first|rfl|exact absurd (e rfl) (by decide)
lemma sH (a d b c:U):bM a d b c iv=cE:=by cases a<;>cases d<;>cases b<;>cases c<;>rfl
lemma sF (d c f e:U)(a b:bI):bM d c f e (a.add b)=(bM d c f e a).add (bM d c f e b):=by
 have o:∀x y z w:an,(x.add y).add (z.add w)=(x.add z).add (y.add w):=
  fun⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩=>by simp only[an.add];congr 1<;>omega
 have p:∀j c i m l k h g:an,(((j.add c).add l).add h).add (((i.add m).add k).add g)=(((j.add i).add l).add h).add (((c.add m).add k).add g):=
  fun⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩=>(by simp only[an.add];congr 1<;>omega)
 have n:∀x:an,x.add cE=x/\cE.add x=x:=fun⟨_,_,_,_,_,_⟩=>by simp[an.add,cE]
 cases d<;>cases c<;>cases f<;>cases e<;>simp[bM,bI.add,n,o,p]
lemma sG (c b e d:U)(w:Z)(a:bI):bM c b e d (a.c w)=(bM c b e d a).c w:=by
 have g:∀x y:an,(x.add y).c w=(x.c w).add (y.c w):=
  fun⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩=>by simp only[an.c,an.add];congr 1<;>ring
 have f:cE.c w=cE:=(by simp[an.c,cE]);cases c<;>cases b<;>cases e<;>cases d<;>simp[bM,bI.c,g,f]
lemma rj (l j i h g k:U)(e f:a9 U):((e8 (fun _ _ _ _=>iv)).c l j i h g k).b e f=cE:=by have d:∀a b c:U,(eI (bM a b c W iv) (bM a b c V iv) (bM a b c W iv) (bM a b c V iv)).b e f=cE:=fun _ _ _=>(by simp only[sH];rcases e with _|⟨_|_⟩<;>rcases f with _|⟨_|_⟩<;>rfl);unfold e8 dA.c;cases l<;>cases j<;>cases i<;>cases h<;>cases g<;>cases k<;>exact d _ _ _
lemma tb (k g d h f j e i:an)(b c:a9 U):(eI (k.add g) (d.add h) (f.add j) (e.add i)).b b c=((eI k d f e).b b c).add ((eI g h j i).b b c):=by
 have a:∀x y z w:an,(x.add y).add (z.add w)=(x.add z).add (y.add w):=
  fun⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩=>by simp only[an.add];congr 1<;>omega
 rcases b with _|⟨_|_⟩<;>rcases c with _|⟨_|_⟩<;>simp only[eI,g5.b,a]
lemma tc (w:Z)(a b c d:an)(e f:a9 U):(eI (a.c w) (b.c w) (c.c w) (d.c w)).b e f=((eI a b c d).b e f).c w:=by
 have g:∀x y:an,(x.c w).add (y.c w)=(x.add y).c w:=
  fun⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩=>by simp only[an.c,an.add];congr 1<;>ring
 rcases e with _|⟨_|_⟩<;>rcases f with _|⟨_|_⟩<;>simp only[eI,g5.b,g]
lemma rf (f h:bQ bI)(q o n m l p:U)(i j:a9 U):((e8 (fG bI.add f h)).c q o n m l p).b i j=(((e8 f).c q o n m l p).b i j).add (((e8 h).c q o n m l p).b i j):=by
 have k:∀a b c d e g:U,(eI (bM d e g W ((f a b c W).add (h a b c W))) (bM d e g V ((f a b c W).add (h a b c W))) (bM d e g W ((f a b c V).add  (h a b c V)))  (bM d e g V ((f a b c V).add  (h a b c V)))).b i j =
   ((eI (bM d e g W (f a b c W)) (bM d e g V (f a b c W)) (bM d e g W (f a b c V)) (bM d e g V (f a b c V))).b i j).add
   ((eI (bM d e g W (h a b c W)) (bM d e g V (h a b c W)) (bM d e g W (h a b c V)) (bM d e g V (h a b c V))).b i j):=
  fun _ _ _ _ _ _=>by simp only[sF,tb]
 unfold e8 dA.c fG;cases q<;>cases o<;>cases n<;>cases m<;>cases l<;>cases p<;>exact k _ _ _ _ _ _
lemma rh (w:Z)(f:bQ bI)(p m n l k o:U)(i h:a9 U):((e8 (dF bI.c w f)).c p m n l k o).b i h=(((e8 f).c p m n l k o).b i h).c w:=by
 unfold dF;split_ifs with q;{simp only[bW]at q;subst q;rcases((e8 f).c p m n l k o).b i h with⟨_,_,_,_,_,_⟩;simp[an.c]}
 . have j:∀a b c d e g:U,(eI (bM d e g W ((f a b c W).c w)) (bM d e g V ((f a b c W).c w)) (bM d e g W ((f a b c V).c w))  (bM d e g V ((f a b c V).c w))).b i h =
     ((eI (bM d e g W (f a b c W)) (bM d e g V (f a b c W)) (bM d e g W (f a b c V)) (bM d e g V (f a b c V))).b i h).c w:=
    fun _ _ _ _ _ _=>by simp only[sG,tc]
   unfold e8 dA.c;cases p<;>cases m<;>cases n<;>cases l<;>cases k<;>cases o<;>exact j _ _ _ _ _ _
lemma r7:k7 3=(dX 1 1++dX 1 2++dX 1 3++dX 2 1++dX 2 2)++dX 2 3++dX 3 1++dX 3 2++dX 3 3:=by have a:bu 3=[0,1,2]:=rfl;unfold k7;rw[a];simp only[dM,qw,gV,eA];rfl
lemma vX (b d:J (bm×Z))(f:bm->Z):Q (gI (b++d)) (fun p=>p.2*f p.1)=Q (gI b) (fun p=>p.2*f p.1)+Q (gI d) (fun p=>p.2*f p.1):=by unfold gI;simp only[pz,nl];have e:∀(l:J (bm×Z))(t:ce),dv f (l.foldl (fun a p=>fH p.1 p.2 1 a) t)=dv f (l.foldl (fun a p=>fH p.1 p.2 1 a) ce.leaf)+dv f t:=(by intro l;induction l with | nil=>intro t;simp[dv] | cons x g c=>intro t;simp only[it];rw[c,c (fH x.1 x.2 1 ce.leaf),mc,mc];simp[dv];ring);rw[e];ring
lemma vC (f:bm->Z):Q (iO 3) (fun p=>p.2*f p.1)=Q ((lr++iN++iN).map (hW jz)) (fun p=>p.2*f p.1):=by have b:=al (fun l=>Q l (fun p=>p.2*f p.1)) vz;have a:=al (fun l=>Q l (fun p=>p.2*f p.1)) vA;have c:=al (fun l=>Q l (fun p=>p.2*f p.1)) vB;unfold iO;rw[r7];simp only[jX,vX,ko]at b a c ⊢;omega
lemma ml (b a:J (Z×J (Z×Z)×J (Z×Z)))(m:Z):aQ (b++a) m=aQ b m+aQ a m:=by unfold aQ jB;dsimp only;exact ko _ _ _
set_option maxRecDepth 4000 in
lemma kK (m:Z)(h:2<=m/\m<=16):PM 3 m=aQ (eQ++eS++eU++eW++eX++eY++eZ++f3++f5++f4) m:=
 nV iv bI.add bI.c l6 jQ e8 fO gn
  mD ms iH c7 an.add an.c cE f7
  (fun a b n=>n=V->a=V/\b=W) (fun _ _ _=>True)
  3 8 (by decide) (by decide) m h.1 h.2 jz (lr++iN++iN)
  (eQ++eS++eU++eW++eX++eY++eZ++f3++f5++f4) mL
  vC rd (by decide) (by decide) pj
  sK vu re oM sS vq
  rfl (fun _ _=>rfl) (fun _ _=>rfl) vJ
  (fun f g j i l d c p r o _ _=>rf f g j i l d c p r o)
  (fun w f j i l d c p r o _ _=>rh w f j i l d c p r o)
  (fun j i l d c p r o _ _=>rj j i l d c p r o)
  sW sX sY t5 t6 t7
  (fun _=>trivial) (fun _=>trivial)
  (fun e k v t u x z y s A q B=>sj e k v t u x z y s A q (by
   rw[<-pj,List.mem_filter]at B;exact((kk q).mp B.1).2))
  sl sm sn si
lemma pb {m v:Z}(h:2<=m/\m<=16)(a:mh m=v):PM 2 m=v:=(kJ m h).trans a
lemma pc {m d b c:Z}(h:2<=m/\m<=16)(a:ba (ek++el++en) m=d)(e:ba (eo++es) m=b)(f:d+b=c):PM 2 m=c:=by rw[kJ m h];unfold ba at a e;simp only[eA,mj]at a e ⊢;omega
lemma jK {m d b a i e:Z}(h:2<=m/\m<=16)(f:ba (ek++el) m=d)(c:ba en m=b)(j:ba eo m=a)(g:ba es m=i)(k:d+b+a+i=e):PM 2 m=e:=by rw[kJ m h];unfold ba at f c j g;simp only[eA,mj]at f c j g ⊢;omega
lemma pd {m e b a k d f:Z}(h:2<=m/\m<=16)(g:ba ek m=e)(i:ba el m=b)(l:ba en m=a)(j:ba eo m=k)(c:ba es m=d)(n:e+b+a+k+d=f):PM 2 m=f:=by rw[kJ m h];unfold ba at g i l j c;simp only[mj]at g i l j c ⊢;omega
lemma ld {m v:Z}(h:2<=m/\m<=16)(a:kc m=v):PM 3 m=v:=(kK m h).trans a
lemma mF {m c b a d:Z}(h:2<=m/\m<=16)(f:aQ (eQ++eS++eU) m=c)(e:aQ (eW++eX++eY) m=b)(g:aQ (eZ++f3++f5++f4) m=a)(i:c+b+a=d):PM 3 m=d:=by rw[kK m h];simp only[eA,ml]at f e g ⊢;omega
lemma pf {m d b a f c e:Z}(h:2<=m/\m<=16)(i:aQ (eQ++eS) m=d)(j:aQ (eU++eW) m=b)(l:aQ (eX++eY) m=a)(k:aQ (eZ++f3++f5) m=f)(g:aQ f4 m=c)(n:d+b+a+f+c=e):PM 3 m=e:=by rw[kK m h];simp only[eA,ml]at i j l k g ⊢;omega
lemma pe {m a k f j i d e c l g b:Z}(h:2<=m/\m<=16)(r:aQ eQ m=a)(q:aQ eS m=k)(w:aQ eU m=f)(o:aQ eW m=j)(u:aQ eX m=i)(s:aQ eY m=d)(v:aQ eZ m=e)(p:aQ f3 m=c)(n:aQ f5 m=l)(t:aQ f4 m=g)(x:a+k+f+j+i+d+e+c+l+g=b):PM 3 m=b:=by rw[kK m h];simp only[ml]at r q w o u s v p n t ⊢;omega
lemma nL:PM 3 8=214560:=mF (by omega) uJ uK uL rfl
lemma nM:PM 3 9=351096:=pf (by omega) uM uN uO uP uQ rfl
lemma nI:PM 3 10=543696:=pf (by omega) u8 u9 ua ub uc rfl
lemma nJ:PM 3 11=805824:=pe (by omega) ud ue uf ug uh ui uj uk um ul rfl
lemma nK:PM 3 12=1152384:=pe (by omega) un uo uq ur ut uu uv uw uy ux rfl
end E0
namespace F0
open P0
open Y0
open E0
open PowerSeries
lemma ll (P b:ab aa)(q:P.natDegree<=4)(n:b.natDegree<=4)(c:Z)(p:P.eval (c:aa)=b.eval (c:aa))(o:P.eval ((c+1:Z):aa)=b.eval ((c+1:Z):aa))(u:P.eval ((c+2:Z):aa)=b.eval ((c+2:Z):aa))(m:P.eval ((c+3:Z):aa)=b.eval ((c+3:Z):aa))(t:P.eval ((c+4:Z):aa)=b.eval ((c+4:Z):aa)):P=b:=by by_contra f;have l:P-b≠0:=sub_ne_zero.mpr f;have k:(P-b).natDegree<=4:=(wY P b).trans (by omega);let s:ad aa:={(c:aa),((c+1:Z):aa),((c+2:Z):aa),((c+3:Z):aa),((c+4:Z):aa)};have e:s.card=5:=(by simp[s]);have d:s ⊆ (P-b).roots.toFinset:=(by intro r g;rw[Multiset.mem_toFinset,Polynomial.mem_roots l,Polynomial.IsRoot,pV];simp only[s,gR,gq]at g;rcases g with rfl|rfl|rfl|rfl|rfl<;>linarith);have i:s.card<=(P-b).roots.toFinset.card:=Finset.card_le_card d;have h:(P-b).roots.toFinset.card<=(P-b).roots.card:=Multiset.toFinset_card_le _;have j:(P-b).roots.card<=(P-b).natDegree:=Polynomial.card_roots' (P-b);omega
noncomputable def iL (c b e d f:aa):ab aa:=bD c+bD b*cm+bD e*cm^2+bD d*cm^3+bD f*cm^4
lemma lk (c b d e f:aa):(iL c b d e f).natDegree<=4:=by
 unfold iL;have k:(bD c:ab aa).natDegree<=4:=by simp
 have i:(bD b*cm:ab aa).natDegree<=4:=
  (io).trans (by simp)
 have o:(bD d*cm^2:ab aa).natDegree<=4:=
  (io).trans (by simp)
 have l:(bD e*cm^3:ab aa).natDegree<=4:=
  (io).trans (by simp)
 have h:(bD f*cm^4:ab aa).natDegree<=4:=
  (io).trans (by simp)
 have g:=gC (bD c) (bD b*cm);have n:=gC (bD c+bD b*cm) (bD d*cm^2);have m:=gC (bD c+bD b*cm+bD d*cm^2) (bD e*cm^3);have j:=gC (bD c+bD b*cm+bD d*cm^2+bD e*cm^3) (bD f*cm^4);omega
lemma cY (c b e d f x:aa):(iL c b e d f).eval x=c+b*x+e*x^2+d*x^3+f*x^4:=by simp[iL]
lemma nX:∀m:Z,7<=m->(ZM m:aa)=2216-3152*(m:aa)+1784*(m:aa)^2-108*(m:aa)^3+200*(m:aa)^4:=by obtain⟨P,d,c⟩:=nY;let b:=iL 2216 (-3152) 1784 (-108) 200;have e:P=b:=ll P b d (lk _ _ _ _ _) 7 (by rw[<-c 7 (by omega),j6 7 (by omega),lF.2.2];simp[b,cY];norm_num) (by rw[<-c 8 (by omega),j6 8 (by omega),lG.1];simp[b,cY];norm_num) (by rw[<-c 9 (by omega),j6 9 (by omega),lG.2];simp[b,cY];norm_num) (by rw[<-c 10 (by omega),j6 10 (by omega),lH.1];simp[b,cY];norm_num) (by rw[<-c 11 (by omega),j6 11 (by omega),lH.2];simp[b,cY];norm_num);intro m f;rw[c m f,e,cY];ring
lemma m5:∀m:Z,6<=m->(PM 5 m:aa)=-220+328*(m:aa)-77*(m:aa)^2-36*(m:aa)^3+12*(m:aa)^4:=by obtain⟨P,d,c⟩:=jq 5 (ak (ak (ak rfl)));let b:=iL (-220) 328 (-77) (-36) 12;have e:P=b:=ll P b d (lk _ _ _ _ _) 6 (by rw[<-c 6 (by dsimp[bJ];omega),nR];simp[b,cY];norm_num) (by rw[<-c 7 (by dsimp[bJ];omega),nS];simp[b,cY];norm_num) (by rw[<-c 8 (by dsimp[bJ];omega),nT];simp[b,cY];norm_num) (by rw[<-c 9 (by dsimp[bJ];omega),nU];simp[b,cY];norm_num) (by rw[<-c 10 (by dsimp[bJ];omega),nQ];simp[b,cY];norm_num);intro m f;rw[c m (by dsimp[bJ];omega),e,cY];ring
lemma qy:∀m:Z,8<=m->(PM 3 m:aa)=96+120*(m:aa)-216*(m:aa)^2-36*(m:aa)^3+60*(m:aa)^4:=by obtain⟨P,d,c⟩:=jq 3 (ak (ak (ai rfl)));let b:=iL 96 120 (-216) (-36) 60;have e:P=b:=ll P b d (lk _ _ _ _ _) 8 (by rw[<-c 8 (by dsimp[bJ];omega),nL];simp[b,cY];norm_num) (by rw[<-c 9 (by dsimp[bJ];omega),nM];simp[b,cY];norm_num) (by rw[<-c 10 (by dsimp[bJ];omega),nI];simp[b,cY];norm_num) (by rw[<-c 11 (by dsimp[bJ];omega),nJ];simp[b,cY];norm_num) (by rw[<-c 12 (by dsimp[bJ];omega),nK];simp[b,cY];norm_num);intro m f;rw[c m (by dsimp[bJ];omega),e,cY];ring
lemma jF {a b:Z}(h:(a:aa)=(b:aa)):a=b:=Nat.cast_injective h
lemma qN:ZM 12=4181864:=jF (by rw[nX 12 (by omega)];norm_num)
lemma qO:ZM 13=5737660:=jF (by rw[nX 13 (by omega)];norm_num)
lemma qE:PM 5 11=121847:=jF (by rw[m5 11 (by omega)];norm_num)
lemma qF:PM 5 12=179252:=jF (by rw[m5 12 (by omega)];norm_num)
lemma qG:PM 5 13=254671:=jF (by rw[m5 13 (by omega)];norm_num)
lemma qz:PM 3 13=1599720:=jF (by rw[qy 13 (by omega)];norm_num)
lemma gE (m z b c g e v:Z)(d:2<=m/\m<=16)(j:fs m=z)(f:ev m=b)(l:PM 2 m=c)(k:PM 3 m=g)(i:PM 5 m=e)(h:z+b+c+g+e=v):a (m+4)=v:=by dsimp only[ev]at f;rw[m7 m (by omega),j6 m d.1,j,nG m d,f,l,k,i,h]
lemma nZ (m z b c f d v:Z)(h:2<=m/\m<=16)(j:ZM m=z)(e:ev m=b)(l:PM 2 m=c)(k:PM 3 m=f)(i:PM 5 m=d)(g:z+b+c+f+d=v):a (m+4)=v:=by dsimp only[ev]at e;rw[m7 m (by omega),j,nG m h,e,l,k,i,g]
lemma qZ:a 6=9716:=gE 2 _ _ _ _ _ _ (by omega) mY.1 lh.1 (pb (by omega) tH) (ld (by omega) uz) qH rfl
lemma r5:a 7=43201:=gE 3 _ _ _ _ _ _ (by omega) mY.2.1 lh.2.1 (pb (by omega) tI) (ld (by omega) uA) qI rfl
lemma oe:a 8=125064:=gE 4 _ _ _ _ _ _ (by omega) mY.2.2 lh.2.2.1 (pc (by omega) tJ tK rfl) (ld (by omega) uB) qJ rfl
lemma og:a 9=290427:=gE 5 _ _ _ _ _ _ (by omega) lF.1 lh.2.2.2 (pc (by omega) tL tM rfl) (ld (by omega) uC) qK rfl
lemma o9:a 10=583948:=gE 6 _ _ _ _ _ _ (by omega) lF.2.1 li.1 (jK (by omega) tO tP tQ tS rfl) (mF (by omega) uD uE uF rfl) nR rfl
lemma oc:a 11=1060251:=gE 7 _ _ _ _ _ _ (by omega) lF.2.2 li.2.1 (jK (by omega) tT tU tV tW rfl) (mF (by omega) uG uH uI rfl) nS rfl
lemma od:a 12=1783944:=gE 8 _ _ _ _ _ _ (by omega) lG.1 li.2.2.1 (jK (by omega) tX tY tZ u3 rfl) nL nT rfl
lemma qT:a 13=2829619:=gE 9 _ _ _ _ _ _ (by omega) lG.2 li.2.2.2 (jK (by omega) u4 u5 u6 u7 rfl) nM nU rfl
lemma qU:a 14=4281852:=gE 10 _ _ _ _ _ _ (by omega) lH.1 lj.1 (jK (by omega) tj tk tm tp rfl) nI nQ rfl
lemma qV:a 15=6235203:=gE 11 _ _ _ _ _ _ (by omega) lH.2 lj.2.1 (jK (by omega) tq tu tv tw rfl) nJ qE rfl
lemma qW:a 16=8794216:=nZ 12 _ _ _ _ _ _ (by omega) qN lj.2.2.1 (pd (by omega) tx ty tz tA tB rfl) nK qF rfl
lemma qX:a 17=12073419:=nZ 13 _ _ _ _ _ _ (by omega) qO lj.2.2.2 (pd (by omega) tC tD tE tF tG rfl) qz qG rfl
lemma js (n:Z)(j:8<=n):(a n:aa)=155688-127724*(n:aa)+42495*(n:aa)^2-6704*(n:aa)^3+416*(n:aa)^4:=by by_cases i:13<=n;{obtain⟨P,e,c⟩:=qP;let b:=iL 2152 (-3060) 1983 (-48) 416;have g:P=b:=ll P b e (lk _ _ _ _ _) 9 (by rw[<-c 9 (by omega),qT];simp[b,cY];norm_num) (by rw[<-c 10 (by omega),qU];simp[b,cY];norm_num) (by rw[<-c 11 (by omega),qV];simp[b,cY];norm_num) (by rw[<-c 12 (by omega),qW];simp[b,cY];norm_num) (by rw[<-c 13 (by omega),qX];simp[b,cY];norm_num);have h:=c (n-4) (by omega);have f:n-4+4=n:=(by omega);rw[f,g,cY]at h;rw[h];have d:((n-4:Z):aa)=(n:aa)-4:=(by rw[lL (by omega:4<=n)];norm_num);rw[d];ring};{interval_cases n;{rw[oe];norm_num};{rw[og];norm_num};{rw[o9];norm_num};{rw[oc];norm_num};{rw[od];norm_num}}
lemma qS (n:Z)(e:12 < n):(a n:ℤ)=5*a (n-1)-10*a (n-2)+10*a (n-3)-5*a (n-4)+a (n-5):=by
 have c:(a n:aa)=5*(a (n-1):aa)-10*(a (n-2):aa)+10*(a (n-3):aa)-5*(a (n-4):aa)+(a (n-5):aa):=by
  rw[js n (by omega),js (n-1) (by omega),js (n-2) (by omega),js (n-3) (by omega),js (n-4) (by omega),js (n-5) (by omega)];have b:∀k ≤ 5,((n-k:Z):aa)=(n:aa)-(k:aa):=fun k d=>by rw[lL (by omega)]
  rw[b 1 (by omega),b 2 (by omega),b 3 (by omega),b 4 (by omega),b 5 (by omega)];push_cast;ring
 exact_mod_cast c
lemma rx (f:PowerSeries aa)(k n:Z):(ny n) (f*X^k)=if k<=n then(ny (n-k)) f else 0:=by rw[PowerSeries.coeff_mul_X_pow']
lemma xb:x6 (fun n=>if n<4 then(0:aa)else(a n:aa))*(1-X)^5=235*X^5+8541*X^6-3029*X^7+3869*X^8+1132*X^9-1212*X^10+430*X^11+18*X^12:=by
 let f:PowerSeries aa:=x6 (fun n=>if n<4 then(0:aa)else(a n:aa));have q:(1-X:PowerSeries aa)^5=1-5*X^1+10*X^2-10*X^3+5*X^4-X^5:=(by ring);change f*(1-X)^5=_;rw[q];have m:f*(1-5*X^1+10*X^2-10*X^3+5*X^4-X^5)=f-5 • (f*X^1)+10 • (f*X^2)-10 • (f*X^3)+5 • (f*X^4)-f*X^5:=(by simp only[nsmul_eq_mul,x7];ring);rw[m]
 ext n
 have b:∀k:Z,(ny k) f=if k<4 then(0:aa)else(a k:aa):=fun k=>
  PowerSeries.coeff_mk k _
 have y:∀(c:aa)(k:Z),(ny n) (iZ c*X^k)=if n=k then c else 0:=(by intro c k;rw[PowerSeries.coeff_C_mul_X_pow]);simp only[map_sub,map_add,map_nsmul];simp only[rx,b,show(235:PowerSeries aa)=iZ 235 by rfl,show(8541:PowerSeries aa)=iZ 8541 by rfl,show(3029:PowerSeries aa)=iZ 3029 by rfl,show(3869:PowerSeries aa)=iZ 3869 by rfl,show(1132:PowerSeries aa)=iZ 1132 by rfl,show(1212:PowerSeries aa)=iZ 1212 by rfl,show(430:PowerSeries aa)=iZ 430 by rfl,show(18:PowerSeries aa)=iZ 18 by rfl,y,nsmul_eq_mul,x7];by_cases z:n<=12;{interval_cases n<;>simp[qR,qY,qZ,r5,oe,og,o9,oc,od]<;>norm_num};{have w:12 < n:=(by omega);have x:(a n:aa)=5*(a (n-1):aa)-10*(a (n-2):aa)+10*(a (n-3):aa)-5*(a (n-4):aa)+(a (n-5):aa):=(by exact_mod_cast qS n w);have v:¬(n<4):=(by omega);have u:1<=n/\¬(n-1<4):=(by omega);have r:2<=n/\¬(n-2<4):=(by omega);have i:3<=n/\¬(n-3<4):=(by omega);have j:4<=n/\¬(n-4<4):=(by omega);have h:5<=n/\¬(n-5<4):=(by omega);have s:n≠5:=(by omega);have t:n≠6:=(by omega);have l:n≠7:=(by omega);have o:n≠8:=(by omega);have p:n≠9:=(by omega);have e:n≠10:=(by omega);have g:n≠11:=(by omega);have d:n≠12:=(by omega);simp only[v,u.1,u.2,r.1,r.2,i.1,i.2,j.1,j.2,h.1,h.2,s,t,l,o,p,e,g,d,↓ag];linarith}
end F0
theorem OMA.solution : type_of% @OMA.S_oeis_a146126.main :=⟨F0.xb,F0.qS⟩

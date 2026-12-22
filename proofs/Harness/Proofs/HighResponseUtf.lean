import Harness.Proofs.HighResponseUtfOps

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Validation
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Controller.UTF8
open JobChannel.Controller (word word32 octet_wide natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u o : X86.State σ} {x y : UInt8} {bs rest : Bytes} {i j : Nat}

open _root_.JobChannel.Harness

open Transport Decode.Utf

variable [DataModel σ]

theorem fetch (h : Binary.Site code s 0x30a7) (scan : Utf.Scan s (x :: bs)) :
    ∃ t, CertCursor code s t (if x = 0 then 0x3fa9 else 0x30b2) ∧ Utf.Stable s t ∧
      Utf.Scan t (x :: bs) ∧ gpr t 7 = x.toBitVec.setWidth 64 := by
  obtain ⟨a,pa,ga⟩ := at30a7 (CertCursor.start h) (readHere scan.src)
  obtain ⟨b,pb,gb,fb⟩ := at30aa pa
  obtain ⟨t,pt,gt⟩ := at30ac pb
  rw [byteHere scan.src] at ga
  have first : dword a 7 = word32 x.toNat := by rw [dword,ga]; exact byte32 x
  rw [fb,first] at pt
  refine ⟨t,?_,(((Utf.Stable.refl s).write ga).same gb).same gt,⟨?_,scan.size,?_⟩,?_⟩
  · by_cases z : x = 0
    · subst x; exact pt
    rw [byteNonzero z] at pt
    rw [ite_eq_right z]
    exact pt
  · rw [dword,gt,gb,ga]; exact scan.len
  · rw [gt,gb,ga]; exact sameBytes scan.src pt.mem
  · rw [gt,gb,ga]; rfl

theorem readLead (h : Binary.Site code s 0x30b2) (scan : Utf.Scan s (x :: bs))
    (lead : gpr s 7 = x.toBitVec.setWidth 64) :
    ∃ t, CertCursor code s t (if x.toNat < 128 then 0x3167 else 0x30c2) ∧ Utf.Stable s t ∧
      Utf.Tail t bs ∧ gpr t 7 = x.toBitVec.setWidth 64 := by
  obtain ⟨a,pa,ga⟩ := at30b2 (CertCursor.start h)
  obtain ⟨b,pb,gb⟩ := at30b6 pa
  obtain ⟨c,pc,gc,fc⟩ := at30b9 pb
  obtain ⟨t,pt,gt⟩ := at30bc pc
  have sign : octet b 7 = x.toBitVec := by
    rw [octet,gb,ga]
    change (gpr s 7).setWidth 8 = _
    rw [lead,octet_wide]
  have len : dword a 10 = word32 (bs.length+1) := by rw [dword,ga]; exact scan.len
  have small := scan.size
  rw [List.length_cons] at small
  refine ⟨t,?_,((((Utf.Stable.refl s).write ga).write gb).same gc).same gt,
    ⟨⟨?_,by omega,?_⟩,?_⟩,?_⟩
  · rw [fc,sign,BitVec.msb_eq_decide] at pt
    change CertCursor code s t (if !decide (128 ≤ x.toNat) then 0x3167 else 0x30c2) at pt
    simpa using pt
  · rw [dword,gt,gc,gb,len,decrease]
    change ((word32 bs.length).setWidth 64).setWidth 32 = _
    rw [widen32 (by omega),shrink32 (by omega)]
  · rw [gt,gc,gb,ga]; exact sameBytes (scan.src.cut (d := [x]) (raw := bs)) pt.mem
  · rw [gt,gc,gb,ga]; rfl
  · rw [gt,gc,gb,ga]; exact lead

omit [Bindings] in
private theorem rangeTest : ∀ b : UInt8,
    decide (((((b.toBitVec.setWidth 64 + 11).setWidth 32).setWidth 64).setWidth 8).toNat
      < 0xcd) = !decide (0xc2 ≤ b.toNat ∧ b.toNat ≤ 0xf4) := by decide +kernel

theorem gate (h : Binary.Site code s 0x30c2) (scan : Utf.Tail s bs)
    (lead : gpr s 7 = x.toBitVec.setWidth 64) :
    ∃ t, CertCursor code s t (if 0xc2 ≤ x.toNat ∧ x.toNat ≤ 0xf4 then 0x30d0 else 0x3fa9) ∧
      Utf.Stable s t ∧ Utf.Tail t bs ∧ gpr t 7 = x.toBitVec.setWidth 64 := by
  obtain ⟨a,pa,ga⟩ := at30c2 (CertCursor.start h)
  obtain ⟨b,pb,gb,fb⟩ := at30c6 pa
  obtain ⟨t,pt,gt⟩ := at30ca pb
  have gate : cond b 2 = !decide (0xc2 ≤ x.toNat ∧ x.toNat ≤ 0xf4) := by
    rw [fb,octet,ga]
    change decide (((((gpr s 7 + 11).setWidth 32).setWidth 64).setWidth 8).toNat < 0xcd) = _
    rw [lead,rangeTest]
  refine ⟨t,?_,(((Utf.Stable.refl s).write ga).same gb).same gt,⟨⟨?_,scan.size,?_⟩,?_⟩,?_⟩
  · rw [gate] at pt
    by_cases ok : 0xc2 ≤ x.toNat ∧ x.toNat ≤ 0xf4 <;> simp [ok] at pt ⊢ <;> exact pt
  · rw [dword,gt,gb,ga]; exact scan.len
  · rw [gt,gb,ga]; exact sameBytes scan.src pt.mem
  · rw [gt,gb,ga]; exact scan.next
  · rw [gt,gb,ga]; exact lead

omit [Bindings] in
private theorem width (ch : UInt8) :
    ((if decide (ch.toNat < 224) then (1#32)
      else (((3#32) - (0 + BitVec.ofNat 32 (decide (ch.toNat < 240)).toNat)).setWidth 64).setWidth 32).setWidth 64)
      = word (widthAfter ch) := by
  unfold widthAfter
  by_cases p : ch.toNat < 224
  · rw [decide_eq_true p, ite_eq_left p]; rfl
  by_cases q : ch.toNat < 240
  · rw [decide_eq_false p,decide_eq_true q,ite_eq_right p,ite_eq_left q]; rfl
  · rw [decide_eq_false p,decide_eq_false q,ite_eq_right p,ite_eq_right q]; rfl

theorem count (h : Binary.Site code s 0x30d0) (r : Utf.Tail s bs)
    (lead : gpr s 7 = x.toBitVec.setWidth 64) (acc : gpr s 0 = 1) :
    ∃ t, CertCursor code s t 0x30e6 ∧ Utf.Stable s t ∧ Utf.Tail t bs ∧
      gpr t 7 = x.toBitVec.setWidth 64 ∧ gpr t 8 = word (widthAfter x) := by
  obtain ⟨a,pa,ga,fa⟩ := at30d0 (CertCursor.start h)
  obtain ⟨b,pb,gb,fb⟩ := at30d4 pa
  obtain ⟨c,pc,gc⟩ := at30da pb
  obtain ⟨d,pd,gd,fd⟩ := at30de pc
  obtain ⟨t,pt,gt⟩ := at30e2 pd
  have lea : octet c 7 = x.toBitVec := by
    rw [octet,gc,gb,ga]
    change (gpr s 7).setWidth 8 = _
    rw [lead,octet_wide]
  have two : dword d 8 = (((3#32) -
      (0 + BitVec.ofNat 32 (decide (x.toNat < 240)).toNat)).setWidth 64).setWidth 32 := by
    rw [dword,gd,gc,fb,fa,octet,lead,octet_wide,dword,gb]; rfl
  have one : dword d 0 = 1 := by
    rw [dword,gd,gc,gb,ga]
    change (gpr s 0).setWidth 32 = _
    rw [acc]; rfl
  refine ⟨t,pt,(((((Utf.Stable.refl s).same ga).write gb).write gc).same gd).write gt,
    ⟨⟨?_,r.size,?_⟩,?_⟩,?_,?_⟩
  · rw [dword,gt,gd,gc,gb,ga]; exact r.len
  · rw [gt,gd,gc,gb,ga]; exact sameBytes r.src pt.mem
  · rw [gt,gd,gc,gb,ga]; exact r.next
  · rw [gt,gd,gc,gb,ga]; exact lead
  · rw [gt,fd,lea,one,two]; exact width x

variable [StackModel σ]

theorem ranges (h : Binary.Site code s 0x30ef)
    (lead : dword s 7 = word32 x.toNat)
    (src : ByteSource s (gpr s 2) (y :: bs)) :
    ∃ t, CertCursor code s t (if Utf.special x y then 0x313e else 0x3fa9) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,fa⟩ := at30ef (CertCursor.start h)
  obtain ⟨b,pb,gb⟩ := at30f5 pa
  have size := x.toNat_lt
  have nat := natWord32 (i := x.toNat) (by omega)
  rw [fa,lead,BitVec.toInt_eq_toNat_of_lt (by omega),nat] at pb
  unfold Utf.special
  by_cases lo : x.toNat ≤ 239
  · rw [decide_eq_true (by omega)] at pb
    rw [ite_eq_left lo]
    obtain ⟨c,pc,gc,fc⟩ := at30f7 pb
    obtain ⟨d,pd,gd⟩ := at30fd pc
    have v : dword b 7 = word32 x.toNat := by rw [dword,gb,ga]; exact lead
    rw [fc,v,show (word32 x.toNat == 224) = decide (x.toNat = 224) from
      (by decide +kernel : ∀ z : UInt8, (word32 z.toNat == 224) = decide (z.toNat = 224)) x] at pd
    by_cases test : x.toNat = 224
    · rw [decide_eq_true test] at pd
      rw [ite_eq_left test]
      have same := gd.trans (gc.trans (gb.trans ga))
      have r : ByteSource d (gpr d 2) (y :: bs) := by rw [same]; exact sameBytes src pd.mem
      obtain ⟨e,pe,ge,fe⟩ := at312b pd (readHere r)
      obtain ⟨f,pf,gf⟩ := at312e pe
      rw [fe,byteHere r] at pf
      have fixed := gf.trans (ge.trans same)
      change CertCursor code s f (if !decide (y.toNat < 160) then 0x313e else 0x3130) at pf
      cases z : (!decide (y.toNat < 160)) <;> rw [z] at pf
      · obtain ⟨g,pg,gg⟩ := at3130 pf
        exact ⟨g,pg,gg.trans fixed⟩
      · exact ⟨f,pf,fixed⟩
    rw [decide_eq_false test] at pd
    rw [ite_eq_right test]
    obtain ⟨e,pe,ge,fe⟩ := at30ff pd
    obtain ⟨f,pf,gf⟩ := at3105 pe
    have v' : dword d 7 = word32 x.toNat := by rw [dword,gd,gc]; exact v
    rw [fe,v',show (word32 x.toNat == 237) = decide (x.toNat = 237) from
      (by decide +kernel : ∀ z : UInt8, (word32 z.toNat == 237) = decide (z.toNat = 237)) x] at pf
    have fixed := gf.trans (ge.trans (gd.trans (gc.trans (gb.trans ga))))
    by_cases test' : x.toNat = 237
    · rw [decide_eq_true test'] at pf
      rw [ite_eq_left test']
      have r : ByteSource f (gpr f 2) (y :: bs) := by rw [fixed]; exact sameBytes src pf.mem
      obtain ⟨g,pg,gg,fg⟩ := at3107 pf (readHere r)
      obtain ⟨j,pj,gj⟩ := at310a pg
      rw [fg,byteHere r] at pj
      change CertCursor code s j (if decide (y.toNat ≤ 159) then 0x313e else 0x310c) at pj
      cases z : decide (y.toNat ≤ 159) <;> rw [z] at pj
      · obtain ⟨l,pl,gl⟩ := at310c pj
        exact ⟨l,pl,gl.trans (gj.trans (gg.trans fixed))⟩
      · exact ⟨j,pj,gj.trans (gg.trans fixed)⟩
    · rw [decide_eq_false test'] at pf
      rw [ite_eq_right test']
      exact ⟨f,pf,fixed⟩
  · rw [decide_eq_false (by omega)] at pb
    rw [ite_eq_right lo]
    obtain ⟨c,pc,gc,fc⟩ := at3111 pb
    obtain ⟨d,pd,gd⟩ := at3117 pc
    have v : dword b 7 = word32 x.toNat := by rw [dword,gb,ga]; exact lead
    rw [fc,v,show (word32 x.toNat == 240) = decide (x.toNat = 240) from
      (by decide +kernel : ∀ z : UInt8, (word32 z.toNat == 240) = decide (z.toNat = 240)) x] at pd
    by_cases test : x.toNat = 240
    · rw [decide_eq_true test] at pd
      rw [ite_eq_left test]
      have same := gd.trans (gc.trans (gb.trans ga))
      have r : ByteSource d (gpr d 2) (y :: bs) := by rw [same]; exact sameBytes src pd.mem
      obtain ⟨e,pe,ge,fe⟩ := at3135 pd (readHere r)
      obtain ⟨f,pf,gf⟩ := at3138 pe
      rw [fe,byteHere r] at pf
      have fixed := gf.trans (ge.trans same)
      change CertCursor code s f (if decide (y.toNat < 144) then 0x3fa9 else 0x313e) at pf
      cases z : decide (y.toNat < 144) <;> rw [z] at pf <;> exact ⟨f,pf,fixed⟩
    rw [decide_eq_false test] at pd
    rw [ite_eq_right test]
    obtain ⟨e,pe,ge,fe⟩ := at3119 pd
    obtain ⟨f,pf,gf⟩ := at311f pe
    have v' : dword d 7 = word32 x.toNat := by rw [dword,gd,gc]; exact v
    rw [fe,v',show (word32 x.toNat == 244) = decide (x.toNat = 244) from
      (by decide +kernel : ∀ z : UInt8, (word32 z.toNat == 244) = decide (z.toNat = 244)) x] at pf
    have fixed := gf.trans (ge.trans (gd.trans (gc.trans (gb.trans ga))))
    by_cases test' : x.toNat = 244
    · rw [decide_eq_true test'] at pf
      rw [ite_eq_left test']
      have r : ByteSource f (gpr f 2) (y :: bs) := by rw [fixed]; exact sameBytes src pf.mem
      obtain ⟨g,pg,gg,fg⟩ := at3121 pf (readHere r)
      obtain ⟨j,pj,gj⟩ := at3124 pg
      rw [fg,byteHere r] at pj
      change CertCursor code s j (if decide (y.toNat ≤ 143) then 0x313e else 0x3126) at pj
      cases z : decide (y.toNat ≤ 143) <;> rw [z] at pj
      · obtain ⟨l,pl,gl⟩ := at3126 pj
        exact ⟨l,pl,gl.trans (gj.trans (gg.trans fixed))⟩
      · exact ⟨j,pj,gj.trans (gg.trans fixed)⟩
    · rw [decide_eq_false test'] at pf
      rw [ite_eq_right test']
      exact ⟨f,pf,fixed⟩

omit [StackModel σ] in
theorem trail (h : Binary.Site code s 0x314a)
    (src : ByteSource s (gpr s 2 + gpr s 8) (y :: bs))
    (idx : gpr s 8 = word i)
    (counter : dword s 7 = word32 (i+1+bs.length)) (small : i+1+bs.length < 2^32) :
    ∃ t, CertCursor code s t (if (y :: bs).all cont then 0x3164 else 0x3fa9) ∧
      Utf.Stable s t ∧ dword t 10 = dword s 10 ∧ gpr t 6 = gpr s 6 := by
  induction bs generalizing s y i with
  | _ =>
    have addr : gpr s 2 + (gpr s 8 <<< (0 : Nat)) + 0 = gpr s 2 + gpr s 8 + 0 := by
      rw [BitVec.shiftLeft_zero]
    obtain ⟨a,pa,ga⟩ := at314a (CertCursor.start h) (by rw [addr]; exact readHere src)
    obtain ⟨b,pb,gb⟩ := at314e pa
    obtain ⟨c,pc,gc,fc⟩ := at3152 pb
    obtain ⟨d,pd,gd⟩ := at3156 pc
    have first : octet a 9 = y.toBitVec := by
      rw [octet,ga,addr,byteHere src]
      exact narrow _ _
    have cmp : octet b 9 = y.toBitVec &&& 0xc0 := by
      rw [octet,gb,first]
      exact narrow _ _
    rw [fc,cmp,cont_test] at pd
    have fixed := ((((Utf.Stable.refl s).write ga).write gb).same gc).same gd
    rw [List.all_cons]
    cases z : cont y
    · rw [z] at pd
      exact ⟨d,pd,fixed,by rw [dword,gd,gc,gb,ga]; rfl,by rw [gd,gc,gb,ga]; rfl⟩
    rw [z] at pd
    obtain ⟨e,pe,ge⟩ := at315c pd
    obtain ⟨f,pf,gf,ff⟩ := at315f pe
    obtain ⟨g,pg,gg⟩ := at3162 pf
    have width : dword e 7 = dword s 7 := by rw [dword,ge,gd,gc,gb,ga]; rfl
    have len : dword g 10 = dword s 10 := by rw [dword,gg,gf,ge,gd,gc,gb,ga]; rfl
    have ptr : gpr g 6 = gpr s 6 := by rw [gg,gf,ge,gd,gc,gb,ga]; rfl
    have inc : gpr e 8 = word (i+1) := by
      rw [ge,gd,gc,gb,ga]
      change gpr s 8 + 1 = _
      rw [idx,word,word,BitVec.ofNat_add]; rfl
    have inc32 : dword e 8 = word32 (i+1) := by rw [dword,inc,shrink32 (by omega)]
    have stable := ((fixed.write ge).same gf).same gg
    rw [ff,width,counter,inc32] at pg
    simp only [Bool.true_and]
    first
    | rw [List.length_nil,Nat.add_zero,beq_self_eq_true] at pg
      exact ⟨g,pg,stable,len,ptr⟩
    | rename_i y' ys ih
      have ne : word32 (i+1+(y' :: ys).length) ≠ word32 (i+1) := by
        intro eq
        have := congrArg BitVec.toNat eq
        rw [natWord32 small,natWord32 (by omega),List.length_cons] at this
        omega
      rw [beq_eq_false_iff_ne.mpr ne] at pg
      have src' : ByteSource g (gpr g 2 + gpr g 8) (y' :: ys) := by
        have mov : gpr g 2 + gpr g 8 = bump (gpr s 2 + gpr s 8) 1 := by
          rw [gg,gf,ge,gd,gc,gb,ga]
          change gpr s 2 + (gpr s 8 + 1) = _
          rw [← BitVec.add_assoc]; rfl
        rw [mov]; exact sameBytes (src.cut (d := [y]) (raw := y' :: ys)) pg.mem
      have prop : i+1+(y' :: ys).length = i+1+1+ys.length := by rw [List.length_cons]; omega
      obtain ⟨t,pt,st,l,q⟩ := ih pg.toSite src' (i := i+1) (by rw [gg,gf,inc])
        (by rw [dword,gg,gf,← prop]; exact width.trans counter) (by rw [← prop]; exact small)
      exact ⟨t,pg.replyJoin pt,stable.then st,l.trans len,q.trans ptr⟩

theorem scalar (h : Binary.Site code s 0x30e6) (r : Utf.Tail s bs)
    (lead : gpr s 7 = x.toBitVec.setWidth 64) (width : gpr s 8 = word (widthAfter x)) :
    ∃ t, CertCursor code s t (if trails x (bs.take (widthAfter x)) then 0x3167 else 0x3fa9) ∧
      Utf.Stable s t ∧ (trails x (bs.take (widthAfter x)) = true → Utf.Scan t (bs.drop (widthAfter x)) 2) := by
  obtain ⟨a,pa,ga,fa⟩ := at30e6 (CertCursor.start h)
  obtain ⟨b,pb,gb⟩ := at30e9 pa
  have w := widthSize x
  have num : dword s 8 = word32 (widthAfter x) := by rw [dword,width,shrink32 w.2]
  rw [fa,num,r.len,natWord32 r.size,natWord32 w.2] at pb
  have fixed := ((Utf.Stable.refl s).write ga).same gb
  by_cases short : bs.length < widthAfter x
  · rw [decide_eq_true short] at pb
    have len : (bs.take (widthAfter x)).length < widthAfter x := by rw [List.length_take]; omega
    have bad : trails x (bs.take (widthAfter x)) = false := by
      cases eq : bs.take (widthAfter x) with
      | nil => rfl
      | cons y ys =>
        rw [eq] at len
        rw [trails,decide_eq_false (Nat.ne_of_lt len)]
        rfl
    rw [bad]
    exact ⟨b,pb,fixed,by simp⟩
  rw [decide_eq_false short] at pb
  have len : (bs.take (widthAfter x)).length = widthAfter x := by rw [List.length_take]; omega
  have eq := List.take_append_drop (widthAfter x) bs
  cases e : bs.take (widthAfter x) with
  | nil => rw [e,List.length_nil] at len; omega
  | cons y ys =>
    rw [e] at len eq
    have src : ByteSource b (gpr b 2) ((y :: ys) ++ bs.drop (widthAfter x)) := by
      rw [eq,gb,ga]; exact sameBytes r.src pb.mem
    have first : dword b 7 = word32 x.toNat := by
      rw [dword,gb,ga]; change (gpr s 7).setWidth 32 = _
      rw [lead,byte32]
    obtain ⟨c,pc,gc⟩ := ranges pb.toSite first src
    have next := fixed.same gc
    rw [trails,decide_eq_true len,Bool.true_and]
    cases sp : Utf.special x y
    · rw [sp] at pc
      exact ⟨c,pb.replyJoin pc,next,by simp⟩
    rw [sp] at pc
    rw [Bool.true_and]
    have counter : dword c 8 = word32 (ys.length+1) := by
      rw [dword,gc,gb,ga]
      change dword s 8 = _
      rw [num,← len]; rfl
    have small := r.size
    have bound : ys.length < 2^32 := by rw [List.length_cons] at len; omega
    rw [List.length_cons] at len
    obtain ⟨d,pd,gd⟩ := at313e (CertCursor.start pc.toSite)
    rw [counter,widen32 (by omega)] at gd
    obtain ⟨e,pe,ge⟩ := at3141 pd
    obtain ⟨f,pf,gf⟩ := at3144 pe
    obtain ⟨g,pg,gg⟩ := at3147 pf
    rw [BitVec.xor_self] at gg
    have pos : gpr g 6 = bump (gpr b 2) (y :: ys).length := by
      rw [gg,gf,ge,gd,gc]
      change gpr b 6 + word (ys.length+1) + 1 = _
      rw [gb,ga]
      change gpr s 6 + word (ys.length+1) + 1 = bump (gpr s 2) (y :: ys).length
      rw [r.next,BitVec.add_assoc,BitVec.add_comm (word _),← BitVec.add_assoc]; rfl
    have valid : ByteSource g (gpr g 2 + gpr g 8) (y :: ys) := by
      have loc : gpr g 2 + gpr g 8 = gpr b 2 := by
        rw [gg,gf,ge,gd,gc]
        change gpr b 2 + 0#64 = _
        rw [BitVec.add_zero]
      have source := src.take (y :: ys).length
      rw [List.take_left] at source
      rw [loc]; exact sameBytes source (pg.mem.trans pc.mem)
    have eqn : 0 + 1 + ys.length = ys.length + 1 := by omega
    obtain ⟨j,pj,st,left,ptr⟩ := trail pg.toSite valid (i := 0) (by rw [gg]; rfl)
      (by rw [dword,gg,gf,ge,gd,eqn]; exact shrink32 (by omega)) (by omega)
    have fixed' := ((((next.write gd).write ge).write gf).write gg).then st
    have total := pb.replyJoin (pc.replyJoin (pg.replyJoin pj))
    cases ok : (y :: ys).all cont <;> rw [ok] at pj total
    · exact ⟨j,total,fixed',by simp⟩
    obtain ⟨t,pt,gt⟩ := at3164 (CertCursor.start pj.toSite)
    refine ⟨t,total.replyJoin pt,fixed'.write gt,fun _ => ⟨?_,?_,?_⟩⟩
    · have left' : dword t 10 = dword j 10 := by rw [dword,gt]; rfl
      rw [left',left,dword,gg,gf,ge,gd,gc,gb,ga,r.len,num,lower (by omega) w.2,List.length_drop]
      change ((word32 (bs.length - widthAfter x)).setWidth 64).setWidth 32 = _
      rw [widen32 (by omega),shrink32 (by omega)]
    · rw [List.length_drop]; omega
    · have ptr' : gpr t 2 = gpr j 6 := by rw [gt]; rfl
      rw [ptr',ptr,pos]
      exact sameBytes src.cut (pt.mem.trans (pj.mem.trans (pg.mem.trans pc.mem)))

def Result (s : X86.State σ) (v : Bool) : Prop :=
  ∃ t, CertCursor code s t (if v then 0x3173 else 0x3fa9) ∧ Utf.Stable s t

omit [DataModel σ] [StackModel σ] in
theorem Result.before {v : Bool} (r : Result t v) (p : CertCursor code s t i) (fixed : Utf.Stable s t) :
    Result s v := by
  obtain ⟨u,pu,su⟩ := r
  exact ⟨u,p.replyJoin pu,fixed.then su⟩

omit [StackModel σ] in
private theorem resumeLoop (h : Binary.Site code s 0x3167) (r : Utf.Scan s bs 2)
    (one : gpr s 0 = 1)
    (step : ∀ {t : X86.State σ}, Binary.Site code t 0x30a7 → Utf.Scan t bs →
      bs ≠ [] → gpr t 0 = 1 → Result t (text bs)) :
    Result s (text bs) := by
  obtain ⟨z,pz,gz⟩ := at3167 (CertCursor.start h)
  obtain ⟨a,pa,ga,fa⟩ := at316a pz
  obtain ⟨b,pb,gb⟩ := at316d pa
  have scan : Utf.Scan z bs :=
    ⟨by rw [dword,gz]; exact r.len,r.size,by rw [gz]; exact sameBytes r.src pz.mem⟩
  rw [fa,scan.len] at pb
  have st := (((Utf.Stable.refl s).write gz).same ga).same gb
  by_cases pos : bs = []
  · subst bs
    rw [Units.nil.text]
    exact ⟨b,pb,st⟩
  rw [nonzero (List.length_pos_iff.mpr pos) r.size] at pb
  exact (step pb.toSite (scan.same (pb.mem.trans pz.mem.symm) (gb.trans ga)) pos
    (by rw [gb,ga,gz]; exact one)).before pb st

theorem loop (h : Binary.Site code s 0x30a7) (r : Utf.Scan s bs)
    (nonempty : bs ≠ []) (one : gpr s 0 = 1) : Result s (text bs) := by
  suffices ∀ n : Nat, ∀ {s : X86.State σ} {bs : Bytes}, bs.length ≤ n →
      Binary.Site code s 0x30a7 → Utf.Scan s bs → bs ≠ [] → gpr s 0 = 1 → Result s (text bs)
    from this bs.length (Nat.le_refl _) h r nonempty one
  intro n
  induction n with
  | zero =>
    intro _ _ len _ _ ne
    exact False.elim (ne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)))
  | succ n ih =>
    intro s bs size h r ne one
    cases bs with
    | nil => contradiction
    | cons x xs =>
      rw [List.length_cons] at size
      rw [head_eq]
      obtain ⟨a,pa,sa,ra,la⟩ := fetch h r
      by_cases z : x = 0
      · rw [ite_eq_left z] at pa ⊢
        exact ⟨a,pa,sa⟩
      rw [ite_eq_right z] at pa ⊢
      obtain ⟨b,pb,sb,rb,lb⟩ := readLead pa.toSite ra la
      have ab := sa.then sb
      have acc := (ab 0 (by decide)).trans one
      by_cases ascii : x.toNat < 128
      · rw [ite_eq_left ascii] at pb ⊢
        exact (resumeLoop pb.toSite rb.toScan acc (fun site src => ih (by omega) site src)).before
          (pa.replyJoin pb) ab
      rw [ite_eq_right ascii] at pb ⊢
      obtain ⟨c,pc,sc,rc,lc⟩ := gate pb.toSite rb lb
      have abc := ab.then sc
      have front := pa.replyJoin (pb.replyJoin pc)
      by_cases valid : 194 ≤ x.toNat ∧ x.toNat ≤ 244
      · rw [ite_eq_left valid] at pc ⊢
        obtain ⟨d,pd,sd,rd,ld,width⟩ := count pc.toSite rc lc ((sc 0 (by decide)).trans acc)
        obtain ⟨e,pe,se,after⟩ := scalar pd.toSite rd ld width
        have fixed := abc.then (sd.then se)
        cases ok : trails x (xs.take (widthAfter x)) <;> rw [ok] at pe
        · exact ⟨e,front.replyJoin (pd.replyJoin pe),fixed⟩
        rw [Bool.true_and]
        have le : (xs.drop (widthAfter x)).length ≤ n := by rw [List.length_drop]; omega
        exact (resumeLoop pe.toSite (after ok) ((fixed 0 (by decide)).trans one)
          (fun site src => ih le site src)).before (front.replyJoin (pd.replyJoin pe)) fixed
      · rw [ite_eq_right valid] at front ⊢
        exact ⟨c,front,abc⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Validation

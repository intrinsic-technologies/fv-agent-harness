import Harness.Proofs.HighTextSites

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Text.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Controller.UTF8
open JobChannel.Controller (word word32 octet_wide natWord32 widen32 shrink32)
open History.Machine (PrivateCursor privateExec)
open _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u o : X86.State σ} {x y : UInt8} {bs rest : Bytes} {i j : Nat}

variable [DataModel σ]

theorem fetch (h : Binary.Site code s 0x2973) (scan : Scan s (x :: bs)) :
    ∃ t, PrivateCursor code s t (if x = 0 then 0x2a12 else 0x2980) ∧ Stable s t ∧
      Scan t (x :: bs) ∧ gpr t 8 = x.toBitVec.setWidth 64 := by
  obtain ⟨a,pa,ga⟩ := step2973 (PrivateCursor.start h) (readAt scan.src)
  obtain ⟨b,pb,gb,fb⟩ := step2977 pa
  obtain ⟨t,pt,gt⟩ := step297a pb
  rw [firstByte scan.src] at ga
  have first : dword a 8 = word32 x.toNat := by rw [dword,ga]; exact byte32 x
  rw [fb,first] at pt
  refine ⟨t,?_,(((Stable.refl s).write ga).same gb).same gt,⟨?_,scan.size,?_⟩,?_⟩
  · by_cases z : x = 0
    · subst x; exact pt
    rw [byteNonzero z] at pt
    rw [ite_eq_right z]
    exact pt
  · rw [dword,gt,gb,ga]; exact scan.len
  · rw [gt,gb,ga]; exact sameBytes scan.src pt.mem
  · rw [gt,gb,ga]; rfl

theorem advance (h : Binary.Site code s 0x2980) (scan : Scan s (x :: bs))
    (lead : gpr s 8 = x.toBitVec.setWidth 64) :
    ∃ t, PrivateCursor code s t (if x.toNat < 128 then 0x2a05 else 0x298a) ∧ Stable s t ∧
      Scan t bs ∧ gpr t 8 = x.toBitVec.setWidth 64 := by
  obtain ⟨a,pa,ga⟩ := step2980 (PrivateCursor.start h)
  obtain ⟨b,pb,gb⟩ := step2983 pa
  obtain ⟨c,pc,gc,fc⟩ := step2985 pb
  obtain ⟨t,pt,gt⟩ := step2988 pc
  have sign : octet b 8 = x.toBitVec := by
    rw [octet,gb,ga]
    change (gpr s 8).setWidth 8 = _
    rw [lead,octet_wide]
  have len : dword a 6 = word32 (bs.length+1) := by rw [dword,ga]; exact scan.len
  have small := scan.size
  rw [List.length_cons] at small
  refine ⟨t,?_,((((Stable.refl s).write ga).write gb).same gc).same gt,
    ⟨?_,by omega,Controller.UTF8.advance scan.src pt.mem ?_⟩,?_⟩
  · rw [fc,sign,BitVec.msb_eq_decide] at pt
    change PrivateCursor code s t (if !decide (128 ≤ x.toNat) then 0x2a05 else 0x298a) at pt
    simpa using pt
  · rw [dword,gt,gc,gb,len,decrease]
    change ((word32 bs.length).setWidth 64).setWidth 32 = _
    rw [widen32 (by omega),shrink32 (by omega)]
  · rw [gt,gc,gb,ga]; rfl
  · rw [gt,gc,gb,ga]; exact lead

omit [Bindings] in
private theorem rangeTest : ∀ b : UInt8,
    decide (((((b.toBitVec.setWidth 64 + 11).setWidth 32).setWidth 64).setWidth 8).toNat
      < 0xcd) = !decide (0xc2 ≤ b.toNat ∧ b.toNat ≤ 0xf4) := by decide +kernel

theorem gate (h : Binary.Site code s 0x298a) (scan : Scan s bs)
    (lead : gpr s 8 = x.toBitVec.setWidth 64) :
    ∃ t, PrivateCursor code s t (if 0xc2 ≤ x.toNat ∧ x.toNat ≤ 0xf4 then 0x2993 else 0x2a12) ∧
      Stable s t ∧ Scan t bs ∧ gpr t 8 = x.toBitVec.setWidth 64 := by
  obtain ⟨a,pa,ga⟩ := step298a (PrivateCursor.start h)
  obtain ⟨b,pb,gb,fb⟩ := step298e pa
  obtain ⟨t,pt,gt⟩ := step2991 pb
  have gate : cond b 2 = !decide (0xc2 ≤ x.toNat ∧ x.toNat ≤ 0xf4) := by
    rw [fb,octet,ga]
    change decide (((((gpr s 8 + 11).setWidth 32).setWidth 64).setWidth 8).toNat < 0xcd) = _
    rw [lead,rangeTest]
  refine ⟨t,?_,(((Stable.refl s).write ga).same gb).same gt,⟨?_,scan.size,?_⟩,?_⟩
  · rw [gate] at pt
    by_cases ok : 0xc2 ≤ x.toNat ∧ x.toNat ≤ 0xf4 <;> simp [ok] at pt ⊢ <;> exact pt
  · rw [dword,gt,gb,ga]; exact scan.len
  · rw [gt,gb,ga]; exact sameBytes scan.src pt.mem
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

theorem count (h : Binary.Site code s 0x2993) (r : Scan s bs)
    (lead : gpr s 8 = x.toBitVec.setWidth 64) (acc : gpr s 1 = 1) :
    ∃ t, PrivateCursor code s t 0x29a6 ∧ Stable s t ∧ Scan t bs ∧
      gpr t 8 = x.toBitVec.setWidth 64 ∧ gpr t 2 = word (widthAfter x) := by
  obtain ⟨a,pa,ga,fa⟩ := step2993 (PrivateCursor.start h)
  obtain ⟨b,pb,gb,fb⟩ := step2997 pa
  obtain ⟨c,pc,gc⟩ := step299c pb
  obtain ⟨d,pd,gd,fd⟩ := step299f pc
  obtain ⟨t,pt,gt⟩ := step29a3 pd
  have lea : octet c 8 = x.toBitVec := by
    rw [octet,gc,gb,ga]
    change (gpr s 8).setWidth 8 = _
    rw [lead,octet_wide]
  have two : dword d 2 = (((3#32) -
      (0 + BitVec.ofNat 32 (decide (x.toNat < 240)).toNat)).setWidth 64).setWidth 32 := by
    rw [dword,gd,gc,fb,fa,octet,lead,octet_wide,dword,gb]; rfl
  have one : dword d 1 = 1 := by
    rw [dword,gd,gc,gb,ga]
    change (gpr s 1).setWidth 32 = _
    rw [acc]; rfl
  refine ⟨t,pt,(((((Stable.refl s).same ga).write gb).write gc).same gd).write gt,
    ⟨?_,r.size,?_⟩,?_,?_⟩
  · rw [dword,gt,gd,gc,gb,ga]; exact r.len
  · rw [gt,gd,gc,gb,ga]; exact sameBytes r.src pt.mem
  · rw [gt,gd,gc,gb,ga]; exact lead
  · rw [gt,fd,lea,one,two]; exact width x

variable [StackModel σ]

theorem ranges (h : Binary.Site code s 0x29aa)
    (lead : dword s 8 = word32 x.toNat)
    (src : ByteSource s (gpr s 7) (y :: bs)) :
    ∃ t, PrivateCursor code s t (if special x y then 0x29f1 else 0x2a12) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,fa⟩ := step29aa (PrivateCursor.start h)
  obtain ⟨b,pb,gb⟩ := step29b1 pa
  have size := x.toNat_lt
  have nat := natWord32 (i := x.toNat) (by omega)
  rw [fa,lead,BitVec.toInt_eq_toNat_of_lt (by omega),nat] at pb
  unfold special
  by_cases lo : x.toNat ≤ 239
  · rw [decide_eq_true (by omega)] at pb
    rw [ite_eq_left lo]
    obtain ⟨c,pc,gc,fc⟩ := step29b3 pb
    obtain ⟨d,pd,gd⟩ := step29ba pc
    have v : dword b 8 = word32 x.toNat := by rw [dword,gb,ga]; exact lead
    rw [fc,v,show (word32 x.toNat == 224) = decide (x.toNat = 224) from
      (by decide +kernel : ∀ z : UInt8, (word32 z.toNat == 224) = decide (z.toNat = 224)) x] at pd
    by_cases test : x.toNat = 224
    · rw [decide_eq_true test] at pd
      rw [ite_eq_left test]
      have same := gd.trans (gc.trans (gb.trans ga))
      have r : ByteSource d (gpr d 7) (y :: bs) := by rw [same]; exact sameBytes src pd.mem
      obtain ⟨e,pe,ge,fe⟩ := step29e5 pd (readAt r)
      obtain ⟨f,pf,gf⟩ := step29e8 pe
      rw [fe,firstByte r] at pf
      have fixed := gf.trans (ge.trans same)
      change PrivateCursor code s f (if !decide (y.toNat < 160) then 0x29f1 else 0x29ea) at pf
      cases z : (!decide (y.toNat < 160)) <;> rw [z] at pf
      · obtain ⟨g,pg,gg⟩ := step29ea pf
        exact ⟨g,pg,gg.trans fixed⟩
      · exact ⟨f,pf,fixed⟩
    rw [decide_eq_false test] at pd
    rw [ite_eq_right test]
    obtain ⟨e,pe,ge,fe⟩ := step29bc pd
    obtain ⟨f,pf,gf⟩ := step29c3 pe
    have v' : dword d 8 = word32 x.toNat := by rw [dword,gd,gc]; exact v
    rw [fe,v',show (word32 x.toNat == 237) = decide (x.toNat = 237) from
      (by decide +kernel : ∀ z : UInt8, (word32 z.toNat == 237) = decide (z.toNat = 237)) x] at pf
    have fixed := gf.trans (ge.trans (gd.trans (gc.trans (gb.trans ga))))
    by_cases test' : x.toNat = 237
    · rw [decide_eq_true test'] at pf
      rw [ite_eq_left test']
      have r : ByteSource f (gpr f 7) (y :: bs) := by rw [fixed]; exact sameBytes src pf.mem
      obtain ⟨g,pg,gg,fg⟩ := step29c5 pf (readAt r)
      obtain ⟨j,pj,gj⟩ := step29c8 pg
      rw [fg,firstByte r] at pj
      change PrivateCursor code s j (if decide (y.toNat ≤ 159) then 0x29f1 else 0x29ca) at pj
      cases z : decide (y.toNat ≤ 159) <;> rw [z] at pj
      · obtain ⟨l,pl,gl⟩ := step29ca pj
        exact ⟨l,pl,gl.trans (gj.trans (gg.trans fixed))⟩
      · exact ⟨j,pj,gj.trans (gg.trans fixed)⟩
    · rw [decide_eq_false test'] at pf
      rw [ite_eq_right test']
      exact ⟨f,pf,fixed⟩
  · rw [decide_eq_false (by omega)] at pb
    rw [ite_eq_right lo]
    obtain ⟨c,pc,gc,fc⟩ := step29cc pb
    obtain ⟨d,pd,gd⟩ := step29d3 pc
    have v : dword b 8 = word32 x.toNat := by rw [dword,gb,ga]; exact lead
    rw [fc,v,show (word32 x.toNat == 240) = decide (x.toNat = 240) from
      (by decide +kernel : ∀ z : UInt8, (word32 z.toNat == 240) = decide (z.toNat = 240)) x] at pd
    by_cases test : x.toNat = 240
    · rw [decide_eq_true test] at pd
      rw [ite_eq_left test]
      have same := gd.trans (gc.trans (gb.trans ga))
      have r : ByteSource d (gpr d 7) (y :: bs) := by rw [same]; exact sameBytes src pd.mem
      obtain ⟨e,pe,ge,fe⟩ := step29ec pd (readAt r)
      obtain ⟨f,pf,gf⟩ := step29ef pe
      rw [fe,firstByte r] at pf
      have fixed := gf.trans (ge.trans same)
      change PrivateCursor code s f (if decide (y.toNat < 144) then 0x2a12 else 0x29f1) at pf
      cases z : decide (y.toNat < 144) <;> rw [z] at pf <;> exact ⟨f,pf,fixed⟩
    rw [decide_eq_false test] at pd
    rw [ite_eq_right test]
    obtain ⟨e,pe,ge,fe⟩ := step29d5 pd
    obtain ⟨f,pf,gf⟩ := step29dc pe
    have v' : dword d 8 = word32 x.toNat := by rw [dword,gd,gc]; exact v
    rw [fe,v',show (word32 x.toNat == 244) = decide (x.toNat = 244) from
      (by decide +kernel : ∀ z : UInt8, (word32 z.toNat == 244) = decide (z.toNat = 244)) x] at pf
    have fixed := gf.trans (ge.trans (gd.trans (gc.trans (gb.trans ga))))
    by_cases test' : x.toNat = 244
    · rw [decide_eq_true test'] at pf
      rw [ite_eq_left test']
      have r : ByteSource f (gpr f 7) (y :: bs) := by rw [fixed]; exact sameBytes src pf.mem
      obtain ⟨g,pg,gg,fg⟩ := step29de pf (readAt r)
      obtain ⟨j,pj,gj⟩ := step29e1 pg
      rw [fg,firstByte r] at pj
      change PrivateCursor code s j (if decide (y.toNat ≤ 143) then 0x29f1 else 0x29e3) at pj
      cases z : decide (y.toNat ≤ 143) <;> rw [z] at pj
      · obtain ⟨l,pl,gl⟩ := step29e3 pj
        exact ⟨l,pl,gl.trans (gj.trans (gg.trans fixed))⟩
      · exact ⟨j,pj,gj.trans (gg.trans fixed)⟩
    · rw [decide_eq_false test'] at pf
      rw [ite_eq_right test']
      exact ⟨f,pf,fixed⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Text.Checked

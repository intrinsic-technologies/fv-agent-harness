import Harness.Proofs.HighTextFieldSites

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open Transport (CertWalk ProtectedWalk SafeReturn)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {hi lo : UInt8} {v w : BitVec 32}

private def diff (ch : UInt8) (d : Word) :=
  ((((ch.toBitVec.setWidth 64 + d).setWidth 32).setWidth 64).setWidth 8).toNat

private def add (ch : UInt8) (d : BitVec 32) :=
  ((((ch.toBitVec.setWidth 64).setWidth 32 + d).setWidth 64).setWidth 32)

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]
private theorem digits : ∀ ch : UInt8,
    (if diff ch 0xffffffffffffffd0 ≤ 9 then add ch 0xffffffd0
      else if diff ch 0xffffffffffffff9f < 6 then add ch 0xffffffa9 else 0xffffffff)
       = encoded ch := by decide +kernel

end

omit [DataModel σ] in
theorem chain (a : PrivateCursor c s t i) (b : PrivateCursor c t u j) :
    PrivateCursor c s u j := ⟨⟨a.toCursor.join b.toCursor,a.cert.join b.cert⟩,a.secure.join b.secure⟩

variable [StackModel σ]

theorem high (h : Binary.Site code s 0x2b43) (ch : UInt8)
    (value : gpr s 2 = ch.toBitVec.setWidth 64) :
    ∃ t, PrivateCursor code s t 0x2b64 ∧ Keep s t [2,6] ∧ dword t 2 = encoded ch := by
  obtain ⟨a,pa,ga⟩ := step2b43 (PrivateCursor.start h)
  obtain ⟨b,pb,gb,fb⟩ := step2b46 pa
  obtain ⟨c,pc,gc⟩ := step2b4a pb
  have e : (octet a 6).toNat = diff ch 0xffffffffffffffd0 := by
    rw [octet,ga,value]; rfl
  rw [fb,e] at pc
  have dig := digits ch
  have start : gpr c 2 = ch.toBitVec.setWidth 64 := by rw [gc,gb,ga]; exact value
  by_cases num : diff ch 0xffffffffffffffd0 ≤ 9
  · rw [decide_eq_true num] at pc
    rw [ite_eq_left num] at dig
    obtain ⟨d,pd,gd⟩ := step2b4c pc
    obtain ⟨t,pt,gt⟩ := step2b4f pd
    refine ⟨t,pt,?_,?_⟩
    · intro i free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      rw [gt,gd,gc,gb,ga]
      simp only [setReg,ite_eq_right free.1,ite_eq_right free.2]
    · rw [dword,gt,gd,dword,start]; exact dig
  rw [decide_eq_false num] at pc
  rw [ite_eq_right num] at dig
  obtain ⟨d,pd,gd⟩ := step2b51 pc
  obtain ⟨e,pe,ge,fe⟩ := step2b54 pd
  obtain ⟨f,pf,gf⟩ := step2b58 pe
  have letter : (octet d 6).toNat = diff ch 0xffffffffffffff9f := by
    rw [octet,gd,start]; rfl
  rw [fe,letter] at pf
  by_cases alpha : diff ch 0xffffffffffffff9f < 6
  · rw [decide_eq_true alpha] at pf
    rw [ite_eq_left alpha] at dig
    obtain ⟨t,pt,gt⟩ := step2b61 pf
    refine ⟨t,pt,?_,?_⟩
    · intro i free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      rw [gt,gf,ge,gd,gc,gb,ga]
      simp only [setReg,ite_eq_right free.1,ite_eq_right free.2]
    · have v : gpr f 2 = ch.toBitVec.setWidth 64 := by rw [gf,ge,gd]; exact start
      rw [dword,gt,dword,v]; exact dig
  rw [decide_eq_false alpha] at pf
  rw [ite_eq_right alpha] at dig
  obtain ⟨g,pg,gg⟩ := step2b5a pf
  obtain ⟨t,pt,gt⟩ := step2b5f pg
  refine ⟨t,pt,?_,?_⟩
  · intro i free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gg,gf,ge,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right free.1,ite_eq_right free.2]
  · rw [dword,gt,gg]; exact dig

theorem low (h : Binary.Site code s 0x2b68) (ch : UInt8)
    (value : gpr s 6 = ch.toBitVec.setWidth 64) :
    ∃ t, PrivateCursor code s t 0x2b89 ∧ Keep s t [6,7] ∧ dword t 6 = encoded ch := by
  obtain ⟨a,pa,ga⟩ := step2b68 (PrivateCursor.start h)
  obtain ⟨b,pb,gb,fb⟩ := step2b6b pa
  obtain ⟨c,pc,gc⟩ := step2b6f pb
  have e : (octet a 7).toNat = diff ch 0xffffffffffffffd0 := by
    rw [octet,ga,value]; rfl
  rw [fb,e] at pc
  have dig := digits ch
  have start : gpr c 6 = ch.toBitVec.setWidth 64 := by rw [gc,gb,ga]; exact value
  by_cases num : diff ch 0xffffffffffffffd0 ≤ 9
  · rw [decide_eq_true num] at pc
    rw [ite_eq_left num] at dig
    obtain ⟨d,pd,gd⟩ := step2b71 pc
    obtain ⟨t,pt,gt⟩ := step2b74 pd
    refine ⟨t,pt,?_,?_⟩
    · intro i free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      rw [gt,gd,gc,gb,ga]
      simp only [setReg,ite_eq_right free.1,ite_eq_right free.2]
    · rw [dword,gt,gd,dword,start]; exact dig
  rw [decide_eq_false num] at pc
  rw [ite_eq_right num] at dig
  obtain ⟨d,pd,gd⟩ := step2b76 pc
  obtain ⟨e,pe,ge,fe⟩ := step2b79 pd
  obtain ⟨f,pf,gf⟩ := step2b7d pe
  have letter : (octet d 7).toNat = diff ch 0xffffffffffffff9f := by
    rw [octet,gd,start]; rfl
  rw [fe,letter] at pf
  by_cases alpha : diff ch 0xffffffffffffff9f < 6
  · rw [decide_eq_true alpha] at pf
    rw [ite_eq_left alpha] at dig
    obtain ⟨t,pt,gt⟩ := step2b86 pf
    refine ⟨t,pt,?_,?_⟩
    · intro i free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      rw [gt,gf,ge,gd,gc,gb,ga]
      simp only [setReg,ite_eq_right free.1,ite_eq_right free.2]
    · have v : gpr f 6 = ch.toBitVec.setWidth 64 := by rw [gf,ge,gd]; exact start
      rw [dword,gt,dword,v]; exact dig
  rw [decide_eq_false alpha] at pf
  rw [ite_eq_right alpha] at dig
  obtain ⟨g,pg,gg⟩ := step2b7f pf
  obtain ⟨t,pt,gt⟩ := step2b84 pg
  refine ⟨t,pt,?_,?_⟩
  · intro i free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gg,gf,ge,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right free.1,ite_eq_right free.2]
  · rw [dword,gt,gg]; exact dig

theorem pair (h : Binary.Site code s 0x2b40)
    (src : ByteSource s (gpr s 1) (hi :: lo :: xs)) :
    ∃ t, PrivateCursor code s t 0x2b89 ∧ Keep s t [2,6,7] ∧
      dword t 2 = encoded hi ∧ dword t 6 = encoded lo := by
  obtain ⟨a,pa,ga⟩ := step2b40 (PrivateCursor.start h) (src.read 0 (by simp))
  have left : gpr a 2 = hi.toBitVec.setWidth 64 := by
    rw [ga]
    change (memLoad s.external (bump (gpr s 1) 0) 8).setWidth 64 = _
    rw [resident8 src.data 0 (by simp)]; rfl
  obtain ⟨b,pb,kb,hb⟩ := high pa.toSite hi left
  have same : gpr b 1 = gpr s 1 := by rw [kb 1 (by decide),ga]; rfl
  have live : ByteSource b (gpr b 1) (hi :: lo :: xs) := by
    rw [same]; exact Controller.UTF8.sameBytes src (pb.mem.trans pa.mem)
  obtain ⟨c,pc,gc⟩ := step2b64 pb (live.read 1 (by simp))
  have right : gpr c 6 = lo.toBitVec.setWidth 64 := by
    rw [gc]
    change (memLoad b.external (bump (gpr b 1) 1) 8).setWidth 64 = _
    rw [resident8 live.data 1 (by simp)]; rfl
  obtain ⟨t,pt,kt,ht⟩ := low pc.toSite lo right
  refine ⟨t,chain pa (chain pc pt),?_,?_,ht⟩
  · intro r free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [kt _ (by simp; exact free.2),gc,setReg,ite_eq_right free.2.1,
      kb _ (by simp; exact ⟨free.1,free.2.1⟩),ga,setReg,ite_eq_right free.1]
  · rw [dword,kt 2 (by decide),gc]; exact hb

omit [StackModel σ] in
theorem controlGuard (h : Binary.Site code s 0x2b89)
    (ha : dword s 2 = encoded hi) (hb : dword s 6 = encoded lo) :
    ∃ t, PrivateCursor code s t (if (control hi lo).isSome then 0x2b96 else 0x2bb5) ∧ Keep s t [6] := by
  obtain ⟨a,pa,ga,fa⟩ := step2b89 (PrivateCursor.start h)
  obtain ⟨b,pb,gb⟩ := step2b8c pa
  rw [fa,ha] at pb
  simp only [ctrl_iff]
  by_cases small : (encoded hi).toNat ≤ 1
  case neg =>
    rw [decide_eq_false small] at pb
    rw [ite_eq_right (fun ok => small ok.1)]
    exact ⟨b,pb,fun _ _ => by rw [gb,ga]⟩
  rw [decide_eq_true small] at pb
  obtain ⟨c,pc,gc,fc⟩ := step2b8e pb
  obtain ⟨d,pd,gd⟩ := step2b90 pc
  have low : dword b 6 = encoded lo := by rw [dword,gb,ga]; exact hb
  rw [fc,low] at pd
  cases sign : (encoded lo).msb
  case true =>
    rw [sign] at pd
    rw [ite_eq_right (by simp)]
    exact ⟨d,pd,fun _ _ => by rw [gd,gc,gb,ga]⟩
  rw [sign] at pd
  obtain ⟨e,pe,ge,fe⟩ := step2b92 pd
  obtain ⟨t,pt,gt⟩ := step2b94 pe
  have hd : dword d 2 = encoded hi := by rw [dword,gd,gc,gb,ga]; exact ha
  have ld : dword d 6 = encoded lo := by rw [dword,gd,gc]; exact low
  rw [fe,hd,ld] at pt
  refine ⟨t,?_,?_⟩
  · by_cases z : encoded lo ||| encoded hi = 0
    · rw [ite_eq_right (fun ok => ok.2.2 z)]
      rw [z,beq_self_eq_true] at pt; exact pt
    rw [ite_eq_left ⟨small,rfl,z⟩]
    rw [beq_eq_false_iff_ne.mpr z] at pt; exact pt
  · intro r free
    have ne : r ≠ 6 := by simpa using free
    rw [gt,ge,setReg,ite_eq_right ne,gd,gc,gb,ga]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field.Checked

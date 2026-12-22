import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.HighMainCertStablePath
import Harness.Proofs.ProcessTransportBioBranch

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Network.TCP
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
attribute [local instance] SiteScope.noFill

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s u t : X86.State σ} {top bound i : Nat}

structure SenderWalk (top : Nat) (s t : X86.State σ) : Prop where
  path : CleanProtectedWalk s t
  stable : StableWalk top s t

theorem SenderWalk.join (a : SenderWalk top s u) (b : SenderWalk top u t) :
    SenderWalk top s t :=
  ⟨a.path.join b.path,a.stable.join b.stable⟩

theorem SenderWalk.mono (a : SenderWalk top s u) (le : top ≤ bound) :
    SenderWalk bound s u :=
  ⟨a.path,a.stable.mono le⟩

theorem readonly (p : StablePath 0 s t i) : SenderWalk 0 s t :=
  ⟨p.safe,p.stable⟩

end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s : X86.State σ} {q : Queue}

omit [DataModel σ] in
theorem callbackPath {a : X86.State σ} {i : Nat} (p : StablePath 0 a s i) :
    CertPath (zone := SiteScope.all) a s i := by
  obtain ⟨⟨pos,walk,mem⟩,_⟩ := p.toProtectedPath
  exact CertPath.mk (zone := SiteScope.all) pos (CleanProtectedWalk.forgetWalk walk) mem

theorem protectStateGuard (p : At s 0xc22) (m : GlobalAccess s) (state : StateAt s .online) :
    ∃ t, StablePath 0 s t
      (if memLoad s.external Global.state 32 = 4 then 0xcea else 0xc3b) ∧
      Keep s t [0,1] ∧ gpr t 0 = 0xffffffffffffffff := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := opc22 p.wide) 0xc28 1
    ((memLoad s.external Global.state 32).setWidth 64) (pinnedc22 p.wide)
    ⟨p.ip,m.read (x := Global.state) (n := 4) (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opc28 p.wide) 0xc2b 1
    ((dword a 1 + 0xfffffffc).setWidth 64) (pinnedc28 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opc2b p.wide) 0xc32 0 0xffffffffffffffff
    (pinnedc2b p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,ed⟩ := pc.plain (op := opc32 p.wide) 0xc35
    (pinnedc32 p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := opc35 p.wide) 0xcea 0xc3b 2
    (pinnedc35 p.wide) pd.ip rfl rfl
  have f : CoreTransfer.status d = cmpSpec (dword c 1) 0xfffffffe := sameFlags ed.flags
  have n : dword c 1 = memLoad s.external Global.state 32 + 0xfffffffc := by
    have low (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by simp
    rw [dword,gc,gb]
    change ((dword a 1 + 0xfffffffc).setWidth 64).setWidth 32 = _
    rw [low,dword,ga]
    change ((memLoad s.external Global.state 32).setWidth 64).setWidth 32 + _ = _
    rw [low]
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF,n] at pt
  refine ⟨t,?_,?_,by rw [gt,gd,gc]; rfl⟩
  · change memLoad s.external Global.state 32 = 2 ∨
      memLoad s.external Global.state 32 = 3 ∨ memLoad s.external Global.state 32 = 4 at state
    rcases state with x|x|x <;> rw [x] at pt ⊢ <;> exact pt
  · intro r free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2,ite_false]

theorem protectPushStatus (p : At s 0xc9f) :
    ∃ t, StablePath 0 s t (if (dword s 0).msb then 0xcd1 else 0xca3) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (StablePath.start (top := 0) p).plain (op := opc9f p.wide) 0xca1
    (pinnedc9f p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opca1 p.wide) 0xcd1 0xca3 8
    (pinnedca1 p.wide) pa.ip rfl rfl
  have sign : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb := ea.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,sign,BitVec.and_self] at pt
  exact ⟨t,pt,gt.trans ga⟩

omit [DataModel σ] in
theorem protectAdvance (p : At s 0xca3) :
    ∃ t, StablePath 0 s t 0xca6 ∧ gpr t = setReg (gpr s) 13 (gpr s 13 + gpr s 12) :=
  (StablePath.start (top := 0) p).edit (op := opca3 p.wide) 0xca6 13 (gpr s 13 + gpr s 12)
    (pinnedca3 p.wide) p.ip rfl rfl

theorem protectFullGuard (p : At s 0xca6) (m : GlobalAccess s)
    (a : QueueAt s q) (cap : q.buf.length ≤ capacity) :
    ∃ t, StablePath 0 s t (if q.buf.length = capacity then 0xcb6 else 0xcc1) ∧
      gpr t = setReg (gpr s) 7 (BitVec.ofNat 64 q.buf.length) := by
  obtain ⟨b,pb,gb⟩ := (StablePath.start (top := 0) p).edit (op := opca6 p.wide) 0xcad 7
    (memLoad s.external Global.snd_len 64) (pinnedca6 p.wide)
    ⟨p.ip,m.read (x := Global.snd_len) (n := 8) (by decide)⟩ rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := opcad p.wide) 0xcb4
    (pinnedcad p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.branch (op := opcb4 p.wide) 0xcc1 0xcb6 5
    (pinnedcb4 p.wide) pc.ip rfl rfl
  rw [a.len] at gb
  have equal : cond c 5 = !decide (q.buf.length = capacity) := by
    have f : CoreTransfer.status c = cmpSpec (gpr b 7) 0x20000 := sameFlags ec.flags
    have r : gpr b 7 = BitVec.ofNat 64 q.buf.length := by rw [gb]; rfl
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,r]
    congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cap (by decide)),decide_eq_true_eq]
    rfl
  rw [equal] at pt
  refine ⟨t,?_,gt.trans (gc.trans gb)⟩
  by_cases full : q.buf.length = capacity
  · rw [decide_eq_true full] at pt; rw [ite_eq_left full]; exact pt
  · rw [decide_eq_false full] at pt; rw [ite_eq_right full]; exact pt

theorem protectPollStatus [StackModel σ] (p : At s 0xcbb) :
    ∃ t, StablePath 0 s t (if (dword s 0).msb then 0xcd1 else 0xca6) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (StablePath.start (top := 0) p).plain (op := opcbb p.wide) 0xcbd
    (pinnedcbb p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := opcbd p.wide) 0xca6 0xcbf 9
    (pinnedcbd p.wide) pa.ip rfl rfl
  have sign : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb := ea.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_9,sign,BitVec.and_self] at pb
  cases result : (dword s 0).msb with
  | false => rw [result] at pb; exact ⟨b,pb,gb.trans ga⟩
  | true =>
    rw [result] at pb
    obtain ⟨t,pt,gt,_⟩ := pb.plain (op := opcbf p.wide) 0xcd1
      (pinnedcbf p.wide) pb.ip rfl rfl
    exact ⟨t,pt,gt.trans (gb.trans ga)⟩

theorem protectRemaining (p : At s 0xcc1) :
    ∃ t, StablePath 0 s t
      (if (gpr s 13).toNat < (gpr s 14).toNat then 0xc69 else 0xccc) ∧
      gpr t = setReg (setReg (gpr s) 1 (gpr s 15)) 2 (gpr s 3) := by
  obtain ⟨a,pa,ga,ea⟩ := (StablePath.start (top := 0) p).plain (op := opcc1 p.wide) 0xcc4
    (pinnedcc1 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := StablePath.editEffect (op := opcc4 p.wide) pa 0xcc7 1 (gpr a 15)
    (pinnedcc4 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := StablePath.editEffect (op := opcc7 p.wide) pb 0xcca 2 (gpr b 3)
    (pinnedcc7 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.branch (op := opcca p.wide) 0xc69 0xccc 2
    (pinnedcca p.wide) pc.ip rfl rfl
  have fc : CoreTransfer.status c = CoreTransfer.status b :=
    ec.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
  have fb : CoreTransfer.status b = CoreTransfer.status a :=
    eb.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
  have fa : CoreTransfer.status a = cmpSpec (gpr s 13) (gpr s 14) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_2,fc,fb,fa,Refine.cmpSpec_CF] at pt
  simp only [decide_eq_true_eq] at pt
  refine ⟨t,pt,?_⟩
  rw [gt,gc,gb,ga]; rfl
end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s : X86.State σ} {q : Queue}

theorem protectLengthGuard (p : At s 0xc49) :
    ∃ t, StablePath 0 s t (if gpr s 6 == 0 then 0xcda else 0xc55) ∧
      gpr t = setReg (gpr s) 14 (gpr s 6) := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := opc49 p.wide) 0xc4c 14 (gpr s 6)
    (pinnedc49 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := opc4c p.wide) 0xc4f
    (pinnedc4c p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := opc4f p.wide) 0xcda 0xc55 4
    (pinnedc4f p.wide) pb.ip rfl rfl
  have z : (CoreTransfer.status b).ZF = ((gpr a 6 &&& gpr a 6) == 0) := eb.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,ga] at pt
  exact ⟨t,pt,gt.trans (gb.trans ga)⟩

theorem protectInitialArgs (p : At s 0xc55) (m : GlobalAccess s) (a : QueueAt s q) :
    ∃ t, StablePath 0 s t 0xc69 ∧ Keep s t [1,2,7,13] ∧
      gpr t 2 = gpr s 7 ∧ gpr t 7 = BitVec.ofNat 64 q.buf.length ∧
      gpr t 13 = 0 ∧ gpr t 1 = Global.sndbuf := by
  obtain ⟨x,px,gx⟩ := (StablePath.start (top := 0) p).edit (op := opc55 p.wide) 0xc58 2 (gpr s 7)
    (pinnedc55 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := px.edit (op := opc58 p.wide) 0xc5f 7
    (memLoad x.external Global.snd_len 64) (pinnedc58 p.wide)
    ⟨px.ip,(m.read (x := Global.snd_len) (n := 8) (by decide)).of_external_eq px.mem⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opc5f p.wide) 0xc62 13
    ((dword b 13 ^^^ dword b 13).setWidth 64) (pinnedc5f p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := opc62 p.wide) 0xc69 1 Global.sndbuf
    (pinnedc62 p.wide) pc.ip rfl rfl
  rw [px.mem,a.len] at gb
  rw [BitVec.xor_self] at gc
  refine ⟨t,pt,?_,by rw [gt,gc,gb,gx]; rfl,by rw [gt,gc,gb]; rfl,
    by rw [gt,gc]; rfl,by rw [gt]; rfl⟩
  intro r free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gc,gb,gx]
  simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2,ite_false]

omit [DataModel σ] in
theorem protectZeroCode (p : At s 0xcda) :
    ∃ t, StablePath 0 s t 0xcdc ∧ gpr t = setReg (gpr s) 0 0 := by
  obtain ⟨t,pt,gt⟩ := (StablePath.start (top := 0) p).edit (op := opcda p.wide) 0xcdc 0
    ((dword s 0 ^^^ dword s 0).setWidth 64) (pinnedcda p.wide) p.ip rfl rfl
  rw [BitVec.xor_self] at gt
  exact ⟨t,pt,gt⟩

variable [StackModel σ]

theorem protectErrorCode (p : At s 0xcd1) :
    ∃ t, StablePath 0 s t 0xcdc ∧ gpr t = setReg (gpr s) 0 0xffffffffffffffff := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := opcd1 p.wide) 0xcd8 0 0xffffffffffffffff
    (pinnedcd1 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := opcd8 p.wide) 0xcdc
    (pinnedcd8 p.wide) pa.ip rfl rfl
  exact ⟨t,pt,gt.trans ga⟩

theorem protectSuccessCode (p : At s 0xccc) :
    ∃ t, StablePath 0 s t 0xcdc ∧ gpr t = setReg (gpr s) 0 (gpr s 14) := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := opccc p.wide) 0xccf 0 (gpr s 14)
    (pinnedccc p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := opccf p.wide) 0xcdc
    (pinnedccf p.wide) pa.ip rfl rfl
  exact ⟨t,pt,gt.trans ga⟩
end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s : X86.State σ} {used total fill : Nat}

theorem protectCountStep (p : At s 0xc69)
    (done : (gpr s 13).toNat = used) (length : (gpr s 14).toNat = total)
    (queued : (gpr s 7).toNat = fill) (bounded : used ≤ total) (room : fill ≤ capacity) :
    ∃ t, StablePath 0 s t 0xc7e ∧ Keep s t [0,12] ∧
      (gpr t 12).toNat = count used total fill := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := opc69 p.wide) 0xc6e 0 0x20000
    (pinnedc69 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opc6e p.wide) 0xc71 0 (gpr a 0 - gpr a 7)
    (pinnedc6e p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opc71 p.wide) 0xc74 12 (gpr b 14)
    (pinnedc71 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opc74 p.wide) 0xc77 12 (gpr c 12 - gpr c 13)
    (pinnedc74 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := opc77 p.wide) 0xc7a
    (pinnedc77 p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := opc7a p.wide) 0xc7e 12
    (if cond e 3 then gpr e 0 else gpr e 12) (pinnedc7a p.wide) pe.ip rfl rfl
  have remain : (gpr d 12).toNat = total - used := by
    rw [gd,gc,gb,ga]
    change (gpr s 14 - gpr s 13).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,done,length]; exact bounded),length,done]
  have space : (gpr d 0).toNat = capacity - fill := by
    rw [gd,gc,gb,ga]
    change ((0x20000 : Word) - gpr s 7).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,queued]; exact room),queued]; rfl
  have test : cond e 3 = !decide (total - used < capacity - fill) := by
    have flags : CoreTransfer.status e = cmpSpec (gpr d 12) (gpr d 0) := sameFlags ee.flags
    rw [CoreTransfer.cond,condHolds_3,flags,Refine.cmpSpec_CF,remain,space]
  refine ⟨t,pt,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    rw [gt,ge,gd,gc,gb,ga]
    simp only [setReg,hr.1,hr.2,ite_false]
  · rw [gt,ge,test,count]
    change (if !decide (total - used < capacity - fill) then gpr d 0 else gpr d 12).toNat = _
    by_cases lt : total - used < capacity - fill
    · rw [decide_eq_true lt,Nat.min_eq_left (Nat.le_of_lt lt)]; exact remain
    · rw [decide_eq_false lt,Nat.min_eq_right (Nat.le_of_not_gt lt)]; exact space

theorem protectCopyArgs (p : At s 0xc7e) :
    ∃ t, StablePath 0 s t 0xc8e ∧ Keep s t [2,3,6,7,15] ∧
      gpr t 7 = gpr s 7 + gpr s 1 ∧ gpr t 6 = gpr s 2 + gpr s 13 ∧
      gpr t 2 = gpr s 12 ∧ gpr t 3 = gpr s 2 ∧ gpr t 15 = gpr s 1 := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := opc7e p.wide) 0xc81 15 (gpr s 1)
    (pinnedc7e p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opc81 p.wide) 0xc84 7 (gpr a 7 + gpr a 1)
    (pinnedc81 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opc84 p.wide) 0xc87 3 (gpr b 2)
    (pinnedc84 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opc87 p.wide) 0xc8b 6
    (gpr c 2 + (gpr c 13 <<< 0) + 0) (pinnedc87 p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.edit (op := opc8b p.wide) 0xc8e 2 (gpr d 12)
    (pinnedc8b p.wide) pd.ip rfl rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    rw [gt,gd,gc,gb,ga]
    simp only [setReg,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2,ite_false]
  · rw [gt,gd,gc,gb,ga]; rfl
  · rw [gt,gd,gc,gb,ga,BitVec.shiftLeft_zero]
    exact BitVec.add_zero (gpr s 2 + gpr s 13)
  · rw [gt,gd,gc,gb,ga]; rfl
  · rw [gt,gd,gc,gb,ga]; rfl
  · rw [gt,gd,gc,gb,ga]; rfl
end

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio

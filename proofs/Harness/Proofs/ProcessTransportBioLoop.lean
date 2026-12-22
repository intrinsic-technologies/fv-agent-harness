import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportBioOps
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ServiceSecureTimeCheck

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Network.TCP
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s : X86.State σ} {q : Queue}

theorem stateGuard (p : At s 0xc22) (m : GlobalAccess s) (state : StateAt s .online) :
    ∃ t, CertPath s t
      (if memLoad s.external Global.state 32 = 4 then 0xcea else 0xc3b) ∧
      Keep s t [0,1] ∧ gpr t 0 = 0xffffffffffffffff := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opc22 p.wide) 0xc28 1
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

theorem pushStatus (p : At s 0xc9f) :
    ∃ t, CertPath s t (if (dword s 0).msb then 0xcd1 else 0xca3) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := opc9f p.wide) 0xca1
    (pinnedc9f p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opca1 p.wide) 0xcd1 0xca3 8
    (pinnedca1 p.wide) pa.ip rfl rfl
  have sign : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb := ea.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,sign,BitVec.and_self] at pt
  exact ⟨t,pt,gt.trans ga⟩

omit [DataModel σ] in
theorem advance (p : At s 0xca3) :
    ∃ t, CertPath s t 0xca6 ∧ gpr t = setReg (gpr s) 13 (gpr s 13 + gpr s 12) :=
  (CertPath.start p).edit (op := opca3 p.wide) 0xca6 13 (gpr s 13 + gpr s 12)
    (pinnedca3 p.wide) p.ip rfl rfl

theorem fullGuard (p : At s 0xca6) (m : GlobalAccess s)
    (a : QueueAt s q) (cap : q.buf.length ≤ capacity) :
    ∃ t, CertPath s t (if q.buf.length = capacity then 0xcb6 else 0xcc1) ∧
      gpr t = setReg (gpr s) 7 (BitVec.ofNat 64 q.buf.length) := by
  obtain ⟨b,pb,gb⟩ := (CertPath.start p).edit (op := opca6 p.wide) 0xcad 7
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

theorem pollStatus [StackModel σ] (p : At s 0xcbb) :
    ∃ t, CertPath s t (if (dword s 0).msb then 0xcd1 else 0xca6) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := opcbb p.wide) 0xcbd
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

theorem remaining (p : At s 0xcc1) :
    ∃ t, CertPath s t
      (if (gpr s 13).toNat < (gpr s 14).toNat then 0xc69 else 0xccc) ∧
      gpr t = setReg (setReg (gpr s) 1 (gpr s 15)) 2 (gpr s 3) := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := opcc1 p.wide) 0xcc4
    (pinnedcc1 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := CertPath.editEffect (op := opcc4 p.wide) pa 0xcc7 1 (gpr a 15)
    (pinnedcc4 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := CertPath.editEffect (op := opcc7 p.wide) pb 0xcca 2 (gpr b 3)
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

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio

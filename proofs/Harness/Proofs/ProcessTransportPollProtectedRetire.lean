import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollRetire
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessTransportProtectedStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t a : X86.State σ}

theorem ackReset (p : At s 0xf42)
    (retry : DataWritable s 0x10002f2c8 4)
    (interval : DataWritable s 0x10002f2d0 8)
    (read : DataReadable s 0x10002f2bc 4) :
    ∃ t, At t (if memLoad s.external 0x10002f2bc 32 == dword s 3 then 0xf72 else 0xf5f) ∧
      PollWalk 0x100060130 s t ∧ gpr t = gpr s ∧ Binary.Change s t 0x10002f2c8 0x10002f2d8 ∧
      memLoad t.external 0x10002f2c8 32 = 0 ∧ memLoad t.external 0x10002f2d0 64 = 200000000 := by
  obtain ⟨a,pa,wa⟩ := packetStore (op := opf42 p.wide) p 0xf4c 0x10002f2c8
    (0#32) retry (by decide) (pinnedf42 p.wide) ⟨p.ip,retry⟩ rfl rfl
  have slot := wa.change.write interval
  obtain ⟨b,pb,wb⟩ := packetStore (op := opf4c p.wide) pa 0xf57 0x10002f2d0
    (200000000#64) slot (by decide) (pinnedf4c p.wide) ⟨pa.ip,slot⟩ rfl rfl
  have d : Binary.Change s b 0x10002f2c8 0x10002f2d8 :=
    (wa.change.expand (by decide) (by decide)).then (wb.change.expand (by decide) (by decide))
  obtain ⟨c,pc,gc,ec⟩ := (StablePath.start (top := 0) pb).plain (op := opf57 p.wide) 0xf5d
    (pinnedf57 p.wide) ⟨pb.ip,d.read read⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.branch (op := opf5d p.wide) 0xf72 0xf5f 4
    (pinnedf5d p.wide) pc.ip rfl rfl
  have flag : cond c 4 = (memLoad s.external 0x10002f2bc 32 == dword s 3) := by
    have h : CoreTransfer.status c = cmpSpec (memLoad b.external 0x10002f2bc 32)
        (dword b 3) := sameFlags ec.flags
    rw [CoreTransfer.cond,condHolds_4,h,cmpSpec_ZF,
      loadBefore d 0x10002f2bc 32 (by decide) (by decide),dword,wb.regs,wa.regs]
    rfl
  rw [flag] at pt
  refine ⟨t,pt.toAt,(wa.pollNetwork (by decide) (by decide)).join ((wb.pollNetwork (by decide) (by decide)).join pt.pollNet),
    gt.trans (gc.trans (wb.regs.trans wa.regs)),d.then (.still pt.mem),?_,?_⟩
  · rw [pt.mem,loadBefore wb.change 0x10002f2c8 32 (by decide) (by decide)]
    exact readBack wa.toPutBlock (by decide) (by decide)
  · rw [pt.mem]
    exact readBack wb.toPutBlock (by decide) (by decide)

theorem ackDeadline (p : At s 0xf64)
    (interval : DataReadable s 0x10002f2d0 8)
    (slot : DataWritable s 0x100060110 8) :
    ∃ t, At t 0xf72 ∧ PollWalk 0x100060130 s t ∧ Keep s t [0] ∧ Binary.Change s t 0x100060110 0x100060118 ∧
      memLoad t.external 0x100060110 64 = gpr s 0 + memLoad s.external 0x10002f2d0 64 := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := opf64 p.wide) 0xf6b 0
    (gpr s 0 + memLoad s.external 0x10002f2d0 64)
    (pinnedf64 p.wide) ⟨p.ip,interval⟩ rfl rfl
  have room := slot.of_external_eq pa.mem
  obtain ⟨t,pt,w⟩ := packetStore (op := opf6b p.wide) pa.toAt 0xf72 0x100060110
    (gpr a 0) room (by decide) (pinnedf6b p.wide) ⟨pa.ip,room⟩ rfl rfl
  refine ⟨t,pt,pa.pollNet.join (w.pollNetwork (by decide) (by decide)),?_,(Binary.Change.still pa.mem).then w.change,?_⟩
  · intro j free
    rw [w.regs,ga,setReg,ite_eq_right (by simpa using free)]
  · rw [readBack w.toPutBlock (by decide) (by decide),ga]
    rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace

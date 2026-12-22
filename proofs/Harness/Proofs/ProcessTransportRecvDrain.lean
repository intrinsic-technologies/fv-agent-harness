import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportRecvOps
import Harness.Proofs.ServiceHttpBuffer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t : X86.State σ}

structure Drained (s t : X86.State σ) : Prop where
  path : CertWalk s t
  point : At t 0xea4
  changed : Binary.Change s t 0x10002f2a8 0x10002f2b8
  head : memLoad t.external 0x10002f2b0 64 =
    (((dword s 1 + dword s 3).setWidth 16).setWidth 64)
  length : memLoad t.external 0x10002f2a8 64 = gpr s 0 - gpr s 3
  used : gpr t 1 = gpr s 0 - gpr s 3
  kept : Keep s t [1]

theorem drain (p : At s 0xe8b) (head : DataWritable s 0x10002f2b0 8)
    (len : DataWritable s 0x10002f2a8 8) : ∃ t, Drained s t := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := ope8b p.wide) 0xe8d 1
    ((dword s 1 + dword s 3).setWidth 64) (pinnede8b p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := ope8d p.wide) 0xe90 1
    (((gpr a 1).setWidth 16).setWidth 64) (pinnede8d p.wide) pa.ip rfl rfl
  have low : gpr b 1 = ((dword s 1 + dword s 3).setWidth 16).setWidth 64 := by
    rw [gb,ga]
    simp [setReg]
  have first : Binary.Change s b 0x10002f2a8 0x10002f2b8 := .still pb.mem
  have wh := first.write head
  obtain ⟨c,pc,wc⟩ := packetStore pb.toAt (op := ope90 p.wide) 0xe97 0x10002f2b0 (gpr b 1)
    wh (by decide) (pinnede90 p.wide) ⟨pb.ip,wh⟩ rfl rfl
  obtain ⟨d,pd,gd⟩ := (CertPath.start pc).edit (op := ope97 p.wide) 0xe9a 1 (gpr c 0)
    (pinnede97 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := ope9a p.wide) 0xe9d 1 (gpr d 1 - gpr d 3)
    (pinnede9a p.wide) pd.ip rfl rfl
  have next : gpr e 1 = gpr s 0 - gpr s 3 := by rw [ge,gd,wc.regs,gb,ga]; rfl
  have changed := (first.then (wc.change.expand (by decide) (by decide))).then
    (Binary.Change.still pe.mem)
  have wl := changed.write len
  obtain ⟨t,pt,wt⟩ := packetStore pe.toAt (op := ope9d p.wide) 0xea4 0x10002f2a8 (gpr e 1)
    wl (by decide) (pinnede9d p.wide) ⟨pe.ip,wl⟩ rfl rfl
  refine ⟨t,pb.walk.join ((CertWalk.one wc.cert).join (pe.walk.join (CertWalk.one wt.cert))),pt,
    changed.then (wt.change.expand (by decide) (by decide)),?_,?_,?_,?_⟩
  · rw [loadAbove wt.change _ _ (by decide) (by decide),pe.mem,
      readBack wc.toPutBlock (by decide) (by decide),low]
  · exact (readBack wt.toPutBlock (by decide) (by decide)).trans next
  · rw [wt.regs,next]
  intro j free
  simp only [List.mem_singleton] at free
  rw [wt.regs,ge,gd,wc.regs,gb,ga]
  simp only [setReg,free,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv

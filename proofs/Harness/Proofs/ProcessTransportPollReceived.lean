import Harness.Proofs.ProcessTransportPollBranch
import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportCursorQueue

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

def rxBytes : Word := 0x10002f308

structure Updated (s t : X86.State σ) : Prop extends At t 0xa6f where
  walk : CertWalk s t
  keep : Keep s t [1,11]
  stores : ∃ a b, Binary.Change s a rcv_len.toNat (rcv_len.toNat+8) ∧
    Binary.Change a b rcv_nxt.toNat (rcv_nxt.toNat+4) ∧
    Binary.Change b t rxBytes.toNat (rxBytes.toNat+8)
  size : (memLoad t.external rcv_len 64).toNat = (gpr s 1).toNat + (gpr s 0).toNat
  seq : memLoad t.external rcv_nxt 32 = dword s 11 + dword s 0

theorem updateReceived [Separate σ] (p : At s 0xa54) (access : GlobalAccess s)
    (fits : (gpr s 1).toNat + (gpr s 0).toNat ≤ 65536) : ∃ t, Updated s t := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opa54 p.wide) 0xa57 1
    (gpr s 1 + gpr s 0) (pinneda54 p.wide) p.ip rfl rfl
  have len : DataWritable a rcv_len 8 := (access.same pa.mem).write (by decide)
  obtain ⟨b,pb,wb⟩ := packetStore (op := opa57 p.wide) pa.toAt 0xa5e rcv_len (gpr a 1) len
    (by decide) (pinneda57 p.wide) ⟨pa.ip,len⟩ rfl rfl
  have db := (Binary.Change.still pa.mem).then wb.change
  obtain ⟨c,pc,gc⟩ := (CertPath.start pb).edit (op := opa5e p.wide) 0xa61 11
    ((dword b 11 + dword b 0).setWidth 64) (pinneda5e p.wide) pb.ip rfl rfl
  have next : DataWritable c rcv_nxt 4 := ((access.keep db).same pc.mem).write (by decide)
  obtain ⟨d,pd,wd⟩ := packetStore (op := opa61 p.wide) pc.toAt 0xa68 rcv_nxt (dword c 11)
    next (by decide) (pinneda61 p.wide) ⟨pc.ip,next⟩ rfl rfl
  have dd := (Binary.Change.still pc.mem).then wd.change
  have ad := (access.keep db).keep dd
  have stat : DataWritable d rxBytes 8 := ad.write (by decide)
  obtain ⟨t,pt,wt⟩ := packetStore (op := opa68 p.wide) pd 0xa6f rxBytes
    (memLoad d.external rxBytes 64 + gpr d 0) stat (by decide)
    (pinneda68 p.wide) ⟨pd.ip,stat,ad.rmw (x := rxBytes) (by decide)⟩ rfl rfl
  refine ⟨t,pt,pa.walk.join (.cons wb.cert (pc.walk.join (.cons wd.cert (.one wt.cert)))),
    ?_,⟨b,d,db,dd,wt.change⟩,?_,?_⟩
  · intro r free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [wt.regs,wd.regs,gc,wb.regs,ga]
    simp only [setReg,free.1,free.2,ite_false]
  · rw [loadAcross (x := rcv_len) (bits := 64) wt.change (by decide) (by decide),
      loadAcross (x := rcv_len) (bits := 64) dd (by decide) (by decide),
      readBack wb.toPutBlock (by decide) (by decide),ga]
    exact BitVec.toNat_add_of_lt (show (gpr s 1).toNat + (gpr s 0).toNat < 2^64 by omega)
  · rw [loadAcross (x := rcv_nxt) (bits := 32) wt.change (by decide) (by decide),
      readBack wd.toPutBlock (by decide) (by decide),dword,gc]
    change ((dword b 11 + dword b 0).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
    unfold dword
    rw [wb.regs,ga]
    rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll

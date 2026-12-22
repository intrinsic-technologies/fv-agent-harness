import Harness.Proofs.ProcessTransportAppReadAudit

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet serviceBytes_of_resident)
open _root_.Harness.Proofs.ServiceObservable.HttpRoute (ReadSpan)
open _root_.Harness.Proofs
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j a b mask c : Nat} {d f s v : Slot.CPU} {raw : Bytes}

theorem sampledWord (h : Boundary r j s) (g : BitVec 5) (small : g < 16 := by decide) :
    Kernel.Spec.Machine.dword (r.state j).cpu g = dword s g :=
  congrArg (fun x : Word => x.setWidth 32) (h.projection.regs g small)

theorem sampledTime (h : Boundary r (b+1) f) : ReplyHistory.timely r b = timely f := by
  have pr := h.projection
  have mem (addr : Word) : memLoad (slotCpu r (b+1)).external addr 64 =
      memLoad f.external addr 64 := by
    apply memLoad_congr
    intro _ _
    unfold memByte
    rw [pr.bytes]
  change inTime (Kernel.Spec.Machine.gpr (slotCpu r (b+1)) 0)
    (memLoad (slotCpu r (b+1)).external deadlineAddr 64)
    (memLoad (slotCpu r (b+1)).external finishByAddr 64) = _
  rw [pr.regs 0 (by decide),mem,mem]
  rfl

theorem failedRead (h : Boundary r (a+1) d)
    (arrive : serviceArrival r a ServiceSite.readResume = true)
    (bad : ¬ 0 < (dword d 0).toInt) : ReadSpan r a (a+1) [] :=
  .failed arrive (by rw [sampledWord h 0]; exact bad)

theorem received (h : Boundary r (a+1) d)
    (arrive : serviceArrival r a ServiceSite.readResume = true)
    (good : countOK (dword d 0)) (block : Resident d.external inBuf raw)
    (size : raw.length = (dword d 0).toNat) : ReadSpan r a (a+1) [raw] := by
  have count := sampledWord h 0
  have positive := ReadSpan.positive arrive (by rw [count]; exact good.1)
  have data : _root_.Harness.Spec.ServiceSlot.Resident (slotCpu r (a+1)).external inBuf raw :=
    fun x lt => (h.projection.bytes _).trans (block x lt)
  have len : (Kernel.Spec.Machine.dword (r.state (a+1)).cpu 0).toInt.toNat = raw.length :=
    (congrArg (fun v : BitVec 32 => v.toInt.toNat) count).trans
      ((signedLength good.1).trans size.symm)
  rw [len,serviceBytes_of_resident data] at positive
  exact positive

theorem checked (ab : a < b) (bm : b < mask) (mc : mask < c)
    (h : Boundary r (a+1) d) (time : Boundary r (b+1) f)
    (out : Boundary r (mask+1) s) (take : Boundary r (c+1) v)
    (read : serviceArrival r a ServiceSite.readResume = true)
    (good : countOK (dword d 0))
    (clock : serviceArrival r b ServiceSite.clockResult = true)
    (applyMask : (r.state mask).cpu.RIP = pcAt ServiceSite.applyMask)
    (exit : serviceArrival r mask ServiceSite.readExit = true)
    (result : dword s 3 = if timely f then dword d 0 else 0xffffffff)
    (taken : serviceArrival r c ServiceSite.takeResume = true)
    (copy : dword v 0 = dword s 3) (quiet : JournalQuiet r (a+1) (c+1)) :
    ReplyHistory.CheckedRead r a b mask c := by
  refine ⟨ab,bm,mc,read,?_,clock,applyMask,exit,?_,taken,?_,?_⟩
  · rw [sampledWord h 0]; exact good
  · rw [sampledWord out 3,sampledWord h 0,sampledTime time]; exact result
  · rw [sampledWord take 0,sampledWord out 3]; exact copy
  · intro u lo hi
    have silent := quiet u lo hi
    exact ⟨silent.read,silent.post⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead

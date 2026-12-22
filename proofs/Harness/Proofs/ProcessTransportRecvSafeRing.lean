import Harness.Proofs.ProcessTransportCursorQueue
import Harness.Proofs.ProcessTransportRecvSafeControl
import Harness.Proofs.ProcessScrubHelperSpec
import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessTransportRecvPhysical

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

open _root_.Harness.Spec.ServiceSecurity (streamAddr)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t root : Slot.CPU} {n i : Nat} {dst : Word}

abbrev receivePointers (s : Slot.CPU) :=
  (memLoad s.external (streamAddr + 0x68) 64, memLoad s.external (streamAddr + 0xa8) 64)

theorem pointersSame (mem : t.external = s.external) : receivePointers t = receivePointers s := by
  unfold receivePointers
  rw [mem]

theorem pointersAbove {lo hi : Nat} (d : Binary.Change s t lo hi)
    (high : 0x1001601e0 ≤ lo) : receivePointers t = receivePointers s := by
  unfold receivePointers
  exact Prod.ext
    (loadAcross d (x := streamAddr + 0x68) (bits := 64) (by decide)
      (.inl (Nat.le_trans (by decide) high)))
    (loadAcross d (x := streamAddr + 0xa8) (bits := 64) (by decide)
      (.inl (Nat.le_trans (by decide) high)))

theorem safeRingLoad (p : At s 0xe75) (base : gpr s 6 = 0x10004f320) (rd : RingReads s) :
    ∃ t, DepthPath 0 s t 0xe7f ∧ Keep s t [7] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := ope75 p.wide) 0xe78 7
    (((gpr s 1 + (gpr s 2 <<< 0) + 0).setWidth 32).setWidth 64) (pinnede75 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := ope78 p.wide) 0xe7b 7
    (((gpr a 7).setWidth 16).setWidth 64) (pinnede78 p.wide) pa.ip rfl rfl
  have b6 : gpr b 6 = 0x10004f320 := by rw [gb,ga]; exact base
  let addr := gpr b 7 + (gpr b 6 <<< 0) + 0
  have acc : DataReadable b addr 1 := by
    have eq : addr = ((gpr a 7).setWidth 16).setWidth 64 + 0x10004f320 := by
      unfold addr
      rw [b6,gb]
      simp [setReg]
    rw [eq]
    exact (rd _).of_external_eq pb.mem
  obtain ⟨t,pt,gt⟩ := pb.edit (op := ope7b p.wide) 0xe7f 7
    (mergeGPR 8 (memLoad b.external addr 8) (gpr b 7)) (pinnede7b p.wide) ⟨pb.ip,acc⟩ rfl rfl
  refine ⟨t,pt,?_⟩
  intro j free
  simp only [List.mem_singleton] at free
  rw [gt,gb,ga]
  simp only [setReg,free,ite_false]

theorem safeRingContinue (p : At s 0xe83) :
    ∃ t, DepthPath 0 s t (if gpr s 3 = gpr s 2 + 1 then 0xe8b else 0xe75) ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := ope83 p.wide) 0xe86 2 (gpr s 2 + 1)
    (pinnede83 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,ef⟩ := pa.plain (op := ope86 p.wide) 0xe89 (pinnede86 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := ope89 p.wide) 0xe75 0xe8b 5
    (pinnede89 p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (gpr a 3) (gpr a 2) := sameFlags ef.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,ga] at pt
  have site : (if !(setReg (gpr s) 2 (gpr s 2 + 1) 3 ==
      setReg (gpr s) 2 (gpr s 2 + 1) 2) then 0xe75 else 0xe8b : Nat) =
      (if gpr s 3 = gpr s 2 + 1 then 0xe8b else 0xe75) := by
    change (if !(gpr s 3 == gpr s 2 + 1) then 0xe75 else 0xe8b : Nat) = _
    simp
  rw [site] at pt
  exact ⟨t,pt,gt.trans (gb.trans ga)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv

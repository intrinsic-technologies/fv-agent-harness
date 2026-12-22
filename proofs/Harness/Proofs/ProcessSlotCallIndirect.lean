import Harness.Proofs.ProcessSlotStore
import Harness.Proofs.ProcessSlotCallBridge
import Harness.Proofs.ProcessSlotCallTarget
import Kernel.Proofs.BusCallReg
import Kernel.Proofs.BusCallMem

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Proofs.Direct (input bindAt)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

theorem callIndirectStepOfStore (slotSpan : SlotSpan) (storeStep : StoreStep) :
    CallIndirectStep := by
  intro home live guest w e sig b j p s t known bytes boot cov user step event clear root mapped
    ready agree code form gstep
  let x := steppedWith e sig b j
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have h := Kernel.Proofs.Direct.ProcessBoundary.steppedReady boot (cov.mono (Nat.le_succ j)) user
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  have hc := codeIn_guest code
  cases form with
  | reg m mode op pre =>
    have run := call_r64_step s gready [] (by simp) (by simp) rfl rfl rfl m mode op hc.bytesAt
      (hc.below (by simp) (by simp)) pre.2 pre.1.write
    refine stepOfCall slotSpan storeStep false 2
      ((Operand.reg (gprNumber 0 0 (modrmRm m)) : Operand 64).read s)
      ?_ run boot cov user step event clear root mapped agree code pre.2 pre.1 gstep
    rw [callRegister rb]
    exact Kernel.Proofs.Direct.UserStepBus.call_r64 (inst := bindAt e x) _ _ m mode op
  | regRex rex m hr mode op pre =>
    have run := call_r64_step s gready [rex] (by simpa using hr.scanPrefix) (by simp)
      (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
      (by rw [scanContext_rex _ _ hr]; rfl) m mode op hc.bytesAt
      (hc.below (by simp) (by simp)) (by rw [scanContext_rex _ _ hr]; exact pre.2) pre.1.write
    simp only [scanContext_rex _ _ hr] at run
    refine stepOfCall slotSpan storeStep false 3
      ((Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm m)) : Operand 64).read s)
      ?_ run boot cov user step event clear root mapped agree code pre.2 pre.1 gstep
    rw [callRegister rb]
    exact Kernel.Proofs.Direct.UserStepBus.call_r64_rex (inst := bindAt e x) _ _ rex m hr mode op
  | mem am valid hx hb pre =>
    have h5 := am.tail_length_le
    have low : s.RIP.toNat + (2 + am.tail.length) ≤ memoryLimit (Virtual.Slot home live) := by
      have bound := hc.below (by simp [encodeCallM64]) (by simp [encodeCallM64]; omega)
      simp only [encodeCallM64,List.length_cons] at bound
      omega
    have run := call_m64_step s gready [] (by simp) (by simp) rfl rfl rfl am valid
      (AddrContext.legacy _ am hx hb) hc.bytesAt low pre.2 pre.1.2 pre.1.1.write
    refine stepOfCall slotSpan storeStep true (callMemLen am) (callMemPtr s.RIP am s)
      ?_ run boot cov user step event clear root mapped agree code pre.1.2 pre.1.1 gstep
    exact nearCallOfMem (e := e) slotSpan ax h [] am pre.2.mem.1
      (Kernel.Proofs.Direct.UserStepBus.call_m64 (inst := bindAt e x) _ _ am valid hx hb)
  | memRex rex hr am valid hx hb pre =>
    have h5 := am.tail_length_le
    have low : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit (Virtual.Slot home live) := by
      have bound := hc.below (by simp [encodeCallM64]) (by simp [encodeCallM64]; omega)
      simp only [encodeCallM64,List.length_cons] at bound
      omega
    have run := call_m64_step s gready [rex] (by simpa using hr.scanPrefix) (by simp)
      (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
      (by rw [scanContext_rex _ _ hr]; rfl) am valid
      (by rw [scanContext_rex _ _ hr]; exact AddrContext.rex _ _ am hx hb) hc.bytesAt low
      pre.2 pre.1.2 pre.1.1.write
    refine stepOfCall slotSpan storeStep true (callMemRexLen am) (callMemRexPtr s.RIP am s)
      ?_ run boot cov user step event clear root mapped agree code pre.1.2 pre.1.1 gstep
    exact nearCallOfMem (e := e) slotSpan ax h [rex] am pre.2.mem.1
      (Kernel.Proofs.Direct.UserStepBus.call_m64_rex (inst := bindAt e x) _ _ rex hr am valid hx hb)

theorem callIndirectStep : CallIndirectStep := callIndirectStepOfStore slotSpan storeStep

end Harness.Proofs.ProcessSlotTransport

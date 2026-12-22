import Harness.Proofs.ProcessSlotStoreGuest
import Harness.Proofs.ProcessSlotStoreSpec
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Proofs.Direct (pin input bindAt)
open Kernel.Proofs.Direct.UserStepBus (StoreForms storeValue)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

theorem storeStepsOf (physical : StoreForms) (span : SlotSpan)
    (regs : PureStoreRegs) (retire : StoreStep) : StoreSteps := by
  intro home live guest w e sig b j p s t known am len bytes n src enc boot cov user step event
    clear root mapped ready agree code pre gstep
  let x := steppedWith e sig b j
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨effects,exactMem⟩ := guestStoreRules (σ := Virtual.Slot home live) s.RIP enc
  obtain ⟨t',gst',-,ghold⟩ := effects s gready (codeIn_guest code) pre
  have tt : t' = t := by
    have := gst'.symm.trans gstep
    simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at this
    exact this
  subst t'
  let lin := storeAddrAt s.RIP am len s
  have guestRam : t.external = memStore s.external lin (storeValue s src) :=
    exactMem s gready (codeIn_guest code) pre t gstep
  have covered : ∀ k < n / 8, Window.IsMapped live (lin.toNat + k) := pre.write.mem.1
  have linP : am.addrAt (input e x) len = lin := by
    show am.addr (input e x) (BitVec.add (input e x).RIP (BitVec.ofNat 64 len)) = lin
    rw [← rb.rip]
    exact (rb.addr am _).symm
  obtain ⟨armed,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have backed := Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j)) user
  obtain ⟨u,bus,fixed,quiet,rip,gpr,flags,zmm,mxcsr,ram,-⟩ :=
    physical (inst := bindAt e x) (live := live) (i := p) (input e x) (slotSpace p live) enc armed
      (by
        intro q hq
        show (PhysicalMemory.read (raiseSignal (sig j) (traceWith e sig b j)).cpu.external q).isSome = true
        rw [raise_external]
        exact backed q hq)
      (by split
          · exact h.ssCode
          · show x.cpu.DS.is_code.isSome = true
            rw [h.segments.dsRole.code]; rfl)
      (by split
          · exact h.ssData
          · show x.cpu.DS.is_64bit_mode_data_segment.isSome = true
            rw [h.segments.dsRole.data]; rfl)
      (by split
          · show x.cpu.SS.is_stack.isSome = true
            rw [h.roles.stack]; rfl
          · show x.cpu.DS.is_stack.isSome = true
            rw [h.segments.dsRole.stack]; rfl)
      (by rw [← rb.rip]; exact codeIn_bus (st := e.uartStatus x.stepNum) ax code)
      (by rw [linP]; exact covered)
      (by rw [linP]; exact span p covered)
  rw [linP, ← rb.storeValue_eq enc] at ram
  rw [← rb.rip] at rip
  have out : RegAgree known t u :=
    regs (a := lin) (len := n / 8) rb ghold rfl rip gpr flags zmm mxcsr
  exact retire bus fixed quiet out guestRam ram boot cov user step root mapped agree

theorem storeTransportOf (stores : StoreSteps) : StoreTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  obtain ⟨am,len,n,src,enc,pre,rfl⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by
    rw [Kernel.Proofs.Direct.pin_eq_pinned]
    exact hb
  exact stores (guest := guest) (s := s) (t := t) (j := j) (sig := sig) enc
    boot cov user step event clear root mapped ready agree code pre gstep

end Harness.Proofs.ProcessSlotTransport

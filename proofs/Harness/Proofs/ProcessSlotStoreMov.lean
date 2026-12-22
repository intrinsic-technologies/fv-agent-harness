import Harness.Proofs.ProcessSlotForms
import Harness.Proofs.ProcessSlotStore
import Kernel.Proofs.UserStepBusMovStore
import Harness.Proofs.Broker.Fill

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Proofs.Direct (pin input bindAt)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

theorem movStoreStep : MovStoreStep := by
  intro home live guest w e sig b j p s t known rex hrex reg am hv hx hb
    boot cov user step event clear root mapped ready agree code pre gstep
  let x := steppedWith e sig b j
  obtain ⟨armed,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨t',gst',-,ghold⟩ := mov_m64_r64_effect_step_data (σ := Virtual.Slot home live)
    s.RIP rex hrex reg am hv hx hb s gready (codeIn_guest code) pre
  have tt : t' = t := by
    have := gst'.symm.trans gstep
    simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at this
    exact this
  subst t'
  let lin := storeAddrAt s.RIP am (3 + am.tail.length) s
  let src := gprNumber 0 (rexR rex.toBitVec) reg
  let val := (Operand.reg src : Operand 64).read s
  have guestRam : t.external = memStore s.external lin val := by
    have written := mov_m64_r64_effect_exact_data (σ := Virtual.Slot home live)
      s.RIP rex hrex reg am hv hx hb s gready (codeIn_guest code) pre t gstep
    rw [movM64R64Effect, JobChannel.Broker.Linked.Binary.storeResult] at written
    exact written
  have live8 : ∀ k < 8, Window.IsMapped live (lin.toNat + k) := pre.write.mem.1
  have linP : am.addrAt (input e x) (3 + am.tail.length) = lin := by
    show am.addr (input e x) (BitVec.add (input e x).RIP (BitVec.ofNat 64 (3 + am.tail.length))) = lin
    rw [← rb.rip]
    exact (rb.addr am _).symm
  have valP : (Operand.reg src : Operand 64).read (input e x) = val :=
    (rb.reg src (gprNumber_zero_lt _ _)).symm
  have backed := Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j)) user
  obtain ⟨u,bus,fixed,quiet,rip,gpr,flags,xmm,csr,ram,-⟩ :=
    Kernel.Proofs.Direct.UserStepBus.mov_m64_r64 (inst := bindAt e x) (live := live) (i := p)
      (input e x) (slotSpace p live) rex hrex reg am hv hx hb armed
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
      (by rw [linP]; exact live8)
      (by rw [linP]; exact slotSpan (a := lin) p live8)
  rw [linP, valP] at ram
  rw [← rb.rip] at rip
  have regs : RegAgree known t u :=
    pureStoreRegs (a := lin) (len := 8) rb ghold
      (movM64R64Effect_components s.RIP src am s)
      (by rw [movM64R64Effect, storeEffect]; exact rip) gpr flags xmm csr
  exact storeStep (a := lin) (v := val) bus fixed quiet regs guestRam ram
    boot cov user step root mapped agree

end Harness.Proofs.ProcessSlotTransport

import Harness.Proofs.ProcessSlotStackBus
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Proofs.Direct (pin input)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

theorem stackStepOfRules (rules : StackForm.BusRules) (span : SlotSpan)
    (store : StoreStep) (raw : RawStep) : StackStep := by
  intro guest home live w e sig b j p s t known bytes form boot cov user step event clear root
    mapped ready agree code gstep
  let x := steppedWith e sig b j
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨armed,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have backing := Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j)) user
  have backed : Kernel.Proofs.Direct.UserRun.SlotBacked (input e x).external.ram p := by
    intro q hq
    show (PhysicalMemory.read (raiseSignal (sig j) (traceWith e sig b j)).cpu.external q).isSome = true
    rw [raise_external]
    exact backing q hq
  have hc : @CodeIn Uart.Bus _ (Kernel.Proofs.Direct.UserStepBus.userLayout live p)
      (codeRange (input e x).RIP bytes) (input e x) := by
    rw [← rb.rip]
    exact codeIn_bus (st := e.uartStatus x.stepNum) ax code
  rcases form.select rules e p x gready code gstep with
    ⟨r,hr,hw,run,rfl⟩ | ⟨r,hr,run,rfl⟩
  · have live8 : ∀ k < 8, Window.IsMapped live ((pushAddr (input e x)).toNat + k) := by
      rw [← rb.pushAddr_eq]
      exact hw.mem.1
    obtain ⟨u,bus,fixed,quiet,ip,gp,fl,vec,mx,ram,_⟩ :=
      run armed backed h.roles.stack h.roles.cs hc live8 (span p (a := pushAddr (input e x)) live8)
    have same : (Operand.reg r : Operand 64).read s = (Operand.reg r : Operand 64).read (input e x) := by
      simp only [Operand.read_reg64, gprIndex, Fin.getElem_fin]
      exact rb.gpr ⟨r.toNat,hr⟩
    have regs := rb.stackPush (u := u) gready bytes.length ((Operand.reg r : Operand 64).read s)
      ip gp fl vec mx
    refine store (e := e) (sig := sig) (b := b) (j := j) (s := s) (u := u)
      (n := 64) (a := pushAddr s) (v := (Operand.reg r : Operand 64).read s)
      bus fixed quiet regs rfl ?_ boot cov user step root mapped agree
    rw [rb.pushAddr_eq,same]
    exact ram
  · have live8 : ∀ k < 8, Window.IsMapped live ((stackPtr s).toNat + k) := hr.mem.1
    have word := StackForm.word_eq span ax live8
    rw [rb.stackPtr_eq] at live8
    obtain ⟨u,bus,out,fixed,ip,fl,vec,mx,ram,gp⟩ :=
      run armed backed h.roles.stack h.ssCode h.ssData hc live8
        (span p (a := stackPtr (input e x)) live8)
    have regs := rb.stackPop (u := u) gready bytes.length r _ word ip gp fl vec mx
    obtain ⟨-,quiet,-,-⟩ := out
    exact raw (e := e) (sig := sig) (b := b) (j := j) (s := s) (u := u)
      bus fixed quiet regs rfl (congrArg Uart.Bus.ram ram) boot cov user step root mapped agree

theorem stackTransportOfStep (stack : StackStep) : StackTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  obtain ⟨op,rfl⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by
    rw [Kernel.Proofs.Direct.pin_eq_pinned]
    exact hb
  exact stack (guest := guest) (sig := sig) (j := j) (p := p) (s := s) (t := t)
    op boot cov user step event clear root mapped ready agree code gstep

end Harness.Proofs.ProcessSlotTransport

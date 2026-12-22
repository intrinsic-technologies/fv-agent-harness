import Harness.Proofs.ProcessSlotMov
import Kernel.Proofs.UserStepBusRule

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin input bindAt)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

variable {home : Window.Home} {live : Window.Present}

theorem formStep [guest : Bindings] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live}
    {known : Nat → Bool} {bytes : List UInt8}
    {preG : Virtual.Cpu home live → Prop} {effG : Virtual.Cpu home live → Effect}
    {preP : Kernel.Proofs.Direct.BusCpu → Prop} {effP : Kernel.Proofs.Direct.BusCpu → Effect}
    (gRun : StepEffect preG (codeRange s.RIP bytes) effG)
    (pRun : letI : Bindings := bindAt e (steppedWith e sig b j)
      letI := Kernel.Proofs.Direct.UserStepBus.userFetchModel live p
      Kernel.Proofs.Direct.UserStepBus.ArmedEffect preP (codeRange s.RIP bytes) effP)
    (gpre : preG s) (ppre : preP (input e (steppedWith e sig b j)))
    (same : effG s = effP (input e (steppedWith e sig b j)))
    (simple : ∀ w ∈ (effP (input e (steppedWith e sig b j))).writes, SimpleWrite w)
    (noMem : ∀ w ∈ (effP (input e (steppedWith e sig b j))).writes, w.component.isMem = false)
    (boot : Kernel.Spec.Guarantees.Booted pin w e b)
    (cov : CoveredPrefix e sig b (j+1))
    (user : User (traceWith e sig b) j p)
    (step : UserStep e sig (traceWith e sig b) p j)
    (event : (steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
      (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event)
    (clear : ExecClear (traceWith e sig b j).cpu)
    (mapped : WindowMapped live p (traceWith e sig b j).cpu.external)
    (ready : Harness.Spec.Controller.SlotReadyToStep s)
    (agree : Agree p known s (traceWith e sig b j))
    (code : CodeAt s bytes)
    (gstep : stepTo s t) :
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p (after known (effP (input e (steppedWith e sig b j)))) t (traceWith e sig b (j+1)) := by
  let x := steppedWith e sig b j
  have hx : x = raiseSignal (sig j) (traceWith e sig b j) := rfl
  have h := Kernel.Proofs.Direct.ProcessBoundary.steppedReady boot (cov.mono (Nat.le_succ j)) user
  have he := boot.2.1
  have ctl := Kernel.Proofs.Direct.ProcessBoundary.controls h he
  have cx : ExecClear x.cpu := clear.raise (sig j)
  have ax : Agree p known s x := agree.raise (sig j)
  have mx : WindowMapped live p x.cpu.external := by
    rw [hx, raise_external]; exact mapped
  have allowed : Kernel.Proofs.Direct.IRQ.Allowed (input e x) := by
    refine ⟨cx.singleStep,h.task,h.breakpt,h.busLock,?_⟩
    rcases event with ev | ev
    · exact .inl ev
    · exact .inr (.inl ⟨ev,h.masked⟩)
  have quiet : Kernel.Proofs.Direct.IRQ.Quiet (input e x) :=
    ⟨allowed,h.slot.user.active,h.sti,cx.movss,cx.singleStep,h.task,h.breakpt,h.busLock,
      cx.tf,cx.rf,cx.repeatClear,h.msr⟩
  have codeOK : Kernel.Proofs.Direct.UserInstr.CodeOK (input e x) (input e x) := by
    refine ⟨rfl,h.roles.flat,h.roles.nonstack,?_,?_⟩
    · show x.cpu.CS.is_code.isSome = true
      rw [h.roles.code]; rfl
    · show x.cpu.CS.is_64bit_mode_data_segment.isSome = true
      rw [h.roles.data]; rfl
  have armedIn := Kernel.Proofs.Direct.UserStepBus.armed (inst := bindAt e x) (live := live)
    (i := p) ctl.cpu quiet ctl.features ⟨h.slot.hardware he,codeOK,fun v hv => ⟨true,mx v hv⟩⟩
  have hc := codeIn_bus (st := e.uartStatus x.stepNum) ax code
  obtain ⟨u,bus,armedOut,hold⟩ := Kernel.Proofs.Direct.UserStepBus.busStep_of_armedEffect
    (e := e) (b := x) (live := live) (i := p) pRun armedIn hc ppre
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨t',gst',-,ghold⟩ := gRun s gready (codeIn_guest code) gpre
  rw [same] at ghold
  have tt : t' = t := by
    have := gst'.symm.trans gstep
    simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at this
    exact this
  subst tt
  obtain ⟨next,slot⟩ := next_of_bus step bus
  have fixed := by
    letI : MemoryLayout Uart.Bus := Kernel.Proofs.Direct.UserStepBus.userLayout live p
    exact user_of_fixed (u := input e x) (c := x.cpu) rfl next hold.agrees.rest
  have hroot : x.cpu.CR3 = c6iMetalLayout.slotPml4 p := (h.slot.hardware he).root
  have hcpl : x.cpu.CPL = (traceWith e sig b j).cpu.CPL := by rw [hx, raise_CPL]
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · rw [fixed.1, hcpl]; exact user.1
  · have r : x.cpu.CR3 = (traceWith e sig b j).cpu.CR3 := by rw [hx, raise_CR3]
    show c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b (j+1)).cpu.CR3 = some p
    rw [fixed.2, r]
    exact user.2
  · obtain ⟨-,q,-,-⟩ := armedOut
    rw [← next]
    exact ⟨q.movss,q.singleStep,q.tf,q.rf,q.repeatClear⟩
  · rw [fixed.2, hroot]
  · intro v hv
    exact (Kernel.Proofs.Direct.ProcessBoundary.byteAddress boot cov user p v true _).mpr
      (mapped v hv)
  · exact Agree.next simple noMem (st := e.uartStatus x.stepNum) ax mx ghold hold next slot

end Harness.Proofs.ProcessSlotTransport

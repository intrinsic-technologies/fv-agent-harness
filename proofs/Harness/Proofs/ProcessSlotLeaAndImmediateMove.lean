import Harness.Proofs.ProcessSlotForms
import Harness.Proofs.ProcessSlotForm
import Kernel.Proofs.UserStepBusForms
import X86Proofs.Instructions.Lea.Triple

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

theorem leaStep [guest : Bindings] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live}
    {known : Nat → Bool} (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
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
    (code : CodeAt s (rex :: 0x8D :: am.modrm reg :: am.tail))
    (gstep : stepTo s t) :
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1)) := by
  let x := steppedWith e sig b j
  have rb : RegAgree known s (input e x) := (agree.raise (sig j)).regs.bus _
  let E := leaR64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am (input e x)
  have same : leaR64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am s = E := by
    unfold E leaR64Effect
    rw [rb.addr am]
  obtain ⟨simple,noMem⟩ := oneWrite (E := E) rfl (gprNumber_zero_lt _ _)
  have r := formStep (guest := guest) (home := home) (live := live)
    (bytes := rex :: 0x8D :: am.modrm reg :: am.tail)
    (preG := fun s' => s'.RIP = s.RIP) (preP := fun s' => s'.RIP = s.RIP)
    (lea_r64_effect_step s.RIP rex hrex reg am hv hx hb)
    (by
      letI : Bindings := bindAt e x
      letI := Kernel.Proofs.Direct.UserStepBus.userFetchModel live p
      exact Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.lea_r64_effect_step s.RIP rex hrex reg
        am hv hx hb)
    rfl rb.rip.symm same simple noMem boot cov user step event clear mapped ready agree code gstep
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,
    Agree.mono (fun i hi => by unfold after; split <;> exact hi) r.2.2.2.2⟩

theorem movR32ImmStep [guest : Bindings] {w : InitialWorld} {e : PlatformEnv}
    {sig : SignalSchedule} {b : PlatformState} {j : Nat} {p : Fin 16}
    {s t : Virtual.Cpu home live} {known : Nat → Bool} (op : UInt8) (hop : MovImmOpcode op)
    (imm : BitVec 32)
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
    (code : CodeAt s (op :: immBytes 32 imm))
    (gstep : stepTo s t) :
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1)) := by
  let x := steppedWith e sig b j
  have rb : RegAgree known s (input e x) := (agree.raise (sig j)).regs.bus _
  let E := movR32Imm32Effect s.RIP 5 (gprNumber 0 0 (opcodeReg op)) imm (input e x)
  obtain ⟨simple,noMem⟩ := oneWrite (E := E) rfl (gprNumber_zero_lt _ _)
  have r := formStep (guest := guest) (home := home) (live := live)
    (bytes := op :: immBytes 32 imm)
    (preG := fun s' => s'.RIP = s.RIP) (preP := fun s' => s'.RIP = s.RIP)
    (mov_r32_imm32_effect_step s.RIP op hop imm)
    (by
      letI : Bindings := bindAt e x
      letI := Kernel.Proofs.Direct.UserStepBus.userFetchModel live p
      exact Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r32_imm32_effect_step s.RIP op hop imm)
    rfl rb.rip.symm rfl simple noMem boot cov user step event clear mapped ready agree code gstep
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,
    Agree.mono (fun i hi => by unfold after; split <;> exact hi) r.2.2.2.2⟩

end Harness.Proofs.ProcessSlotTransport

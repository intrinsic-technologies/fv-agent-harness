import Harness.Proofs.ProcessSlotCore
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

theorem RegAgree.reg {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ] {known : Nat → Bool}
    {s : X86.State σ} {u : X86.State τ} (h : RegAgree known s u) (r : BitVec 5)
    (hr : r.toNat < 16) :
    (Operand.reg (n := 64) r).read s = (Operand.reg (n := 64) r).read u := by
  have g := h.gpr ⟨r.toNat,hr⟩
  unfold Operand.read
  simp only [gprIndex, Fin.getElem_fin]
  rw [g]

theorem oneWrite {E : Effect} {d : BitVec 5} {v : BitVec 64}
    (hw : E.writes = [⟨(Operand.reg d : Operand 64),v⟩]) (hd : d.toNat < 16) :
    (∀ w ∈ E.writes, SimpleWrite w) ∧ (∀ w ∈ E.writes, w.component.isMem = false) := by
  rw [hw]
  refine ⟨?_,?_⟩ <;> intro w m <;> simp only [List.mem_singleton] at m <;> subst m
  · exact ⟨rfl,hd⟩
  · rfl

variable {home : Window.Home} {live : Window.Present}

theorem movRRStep [guest : Bindings] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live}
    {known : Nat → Bool} (rex modrm : UInt8) (hrex : RexWPrefix rex.toBitVec)
    (hmod : modrmMod modrm = 3)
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
    (code : CodeAt s [rex, 0x89, modrm])
    (gstep : stepTo s t) :
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1)) := by
  let x := steppedWith e sig b j
  have rb : RegAgree known s (input e x) := (agree.raise (sig j)).regs.bus _
  let E := movR64R64Effect s.RIP (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
    (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)) (input e x)
  have same : movR64R64Effect s.RIP (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm))
      (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)) s = E := by
    unfold E movR64R64Effect
    rw [rb.reg _ (gprNumber_zero_lt _ _)]
  obtain ⟨simple,noMem⟩ := oneWrite (E := E) rfl (gprNumber_zero_lt _ _)
  have r := formStep (guest := guest) (home := home) (live := live) (bytes := [rex, 0x89, modrm])
    (preG := fun s' => s'.RIP = s.RIP) (preP := fun s' => s'.RIP = s.RIP)
    (mov_r64_r64_effect_step s.RIP rex modrm hrex hmod)
    (by
      letI : Bindings := bindAt e x
      letI := Kernel.Proofs.Direct.UserStepBus.userFetchModel live p
      exact Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.mov_r64_r64_effect_step s.RIP rex modrm
        hrex hmod)
    rfl rb.rip.symm same simple noMem boot cov user step event clear mapped ready agree code gstep
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,
    Agree.mono (fun i hi => by unfold after; split <;> exact hi) r.2.2.2.2⟩

end Harness.Proofs.ProcessSlotTransport

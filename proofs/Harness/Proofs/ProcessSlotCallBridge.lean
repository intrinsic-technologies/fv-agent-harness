import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotStoreSpec
import Kernel.Proofs.BusCallSpec

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin input bindAt BusCpu)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

variable {home : Window.Home} {live : Window.Present} {known : Nat → Bool}

private theorem RegAgree.pushAddr_eq {σ τ : Type} {s : X86.State σ} {v : X86.State τ}
    (h : RegAgree known s v) : pushAddr s = pushAddr v := by
  unfold pushAddr stackPtr
  exact congrArg (fun x : BitVec 64 => x - 8) (h.gpr ⟨4,by decide⟩)

private theorem callRegs {s : Virtual.Cpu home live} {v u : BusCpu}
    (load : Bool) (len : Nat) (ret target : BitVec 64)
    (h : RegAgree known s v) (ip : u.RIP = target)
    (gpr : u.GPR = Kernel.Proofs.Direct.UserAccess.pushRegs v 64)
    (flags : u.RFLAGS = v.RFLAGS) (zmm : u.ZMM = v.ZMM) (mxcsr : u.MXCSR = v.MXCSR) :
    RegAgree known (afterStep s len fun t => callState (callFrom load t ret) ret target) u := by
  refine ⟨(afterStep_call_rip _ _ _ _ _).trans ip.symm,?_,?_,?_,?_⟩
  · intro g
    have gg : (afterStep s len fun t => callState (callFrom load t ret) ret target).GPR =
        ((Operand.reg 4 : Operand 64).write s (pushAddr s)).GPR := by cases load <;> rfl
    rw [gg,gpr,h.pushAddr_eq]
    change ((Operand.reg 4 : Operand 64).write s (pushAddr v)).GPR[g.val]'(by omega) =
      ((Operand.reg 4 : Operand 64).write v (pushAddr v)).GPR[g.val]'(by omega)
    simp only [Operand.write_reg64,Vector.getElem_set]
    split
    · rfl
    · exact h.gpr g
  · intro bit tracked
    rw [flags]
    cases load <;> exact h.flags bit tracked
  · intro g
    rw [zmm]
    cases load <;> exact h.xmm g
  · rw [mxcsr]
    cases load <;> exact h.mxcsr

theorem stepOfCall (slotSpan : SlotSpan) (storeStep : StoreStep) [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {bytes : List UInt8}
    (load : Bool) (len : Nat) (target : BitVec 64)
    (physical : letI := bindAt e (steppedWith e sig b j)
      Kernel.Proofs.Direct.UserStepBus.NearCall live p (input e (steppedWith e sig b j))
        (slotSpace p live) bytes len target)
    (guestRun : stepTo s (afterStep s len fun v =>
      callState (callFrom load v (offsetBy s.RIP len)) (offsetBy s.RIP len) target))
    (boot : Kernel.Spec.Guarantees.Booted pin w e b)
    (cov : CoveredPrefix e sig b (j+1))
    (user : User (traceWith e sig b) j p)
    (step : UserStep e sig (traceWith e sig b) p j)
    (event : (steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
      (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event)
    (clear : ExecClear (traceWith e sig b j).cpu)
    (root : (traceWith e sig b j).cpu.CR3 = c6iMetalLayout.slotPml4 p)
    (mapped : WindowMapped live p (traceWith e sig b j).cpu.external)
    (agree : Agree p known s (traceWith e sig b j))
    (code : CodeAt s bytes)
    (low : target.toNat < Virtual.ceiling)
    (pre : DataPushPre s.RIP s)
    (gstep : stepTo s t) :
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1)) := by
  let x := steppedWith e sig b j
  obtain ⟨armed,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have live8 : ∀ k < 8, Window.IsMapped live ((pushAddr (input e x)).toNat + k) := by
    rw [← rb.pushAddr_eq]
    exact pre.write.mem.1
  obtain ⟨u,bus,fixed,quiet,ip,gpr,flags,zmm,mxcsr,ram,_⟩ :=
    physical armed (h.memory.slots p) h.roles.stack h.roles.cs
      (by rw [← rb.rip]; exact codeIn_bus (st := e.uartStatus x.stepNum) ax code)
      (Nat.lt_trans low (by decide)) live8 (slotSpan p live8)
  unfold stepTo at guestRun gstep
  have eq := guestRun.symm.trans gstep
  simp only [Option.some.injEq,X86.Machine.StepResult.next.injEq] at eq
  subst t
  have regs := callRegs load len (offsetBy s.RIP len) target rb ip gpr flags zmm mxcsr
  refine storeStep (u := u) (a := pushAddr s) (v := offsetBy s.RIP len)
    bus fixed quiet regs (afterStep_call_external _ _ _ _ _) ?_ boot cov user step root mapped agree
  rw [rb.pushAddr_eq]
  unfold offsetBy
  rw [rb.rip]
  exact ram

end Harness.Proofs.ProcessSlotTransport

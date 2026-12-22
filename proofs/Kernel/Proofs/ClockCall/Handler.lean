import Kernel.Proofs.ProcessClockReceipt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessClock
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (procTF)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (Pick FreshKeep)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (ClockBase selector)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow (PhysTickS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h : PlatformState} {j k l m : Nat} {i : Fin 16} {ip : Addr} {x : View}

def ToReply (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j m : Nat) (i : Fin 16) (ip : Addr) (x : View)
    (h : PlatformState) : Resume.Post := fun t c =>
  HighCert.KernelResult (fun _ => False) w e h (ClockRow.ClockOut x) c ∧
  ∀ {n cost q z}, Span e sig (SysTransition.Driver.Framed.Step w e sig) t c q z →
    t+14 ≤ q → Pick w e sig b j n i ip (view c).regs[0] cost q z →
    Frame (FreshKeep i) (traceWith e sig b j).cpu.external z.cpu.external →
    ClockReceipt e sig b j m q i z.cpu.external (memLoad z.cpu.external (procTF i + 112) 64)

theorem handlerPlan
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (entry : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l h) (delay : k+183 ≤ l)
    (fresh : SysTransition.Fresh i (view a) x)
    (sel : NanoTime.Sys.Selected i 0x123fed8 0x200cae x (view h))
    (base : ClockBase e sig b m h.cpu.external)
    (handler : KernelHandler w e sig) (ready : HighCert.Ready w e h) (kernel : KernelState h)
    (layout : UserMap.LayoutWords x.ram) (backed : UserRun.SlotBacked x.ram i)
    (index : h.stepNum = l) (time : h.tsc = e.clock.sample l) :
    ∃ n, Resume.PlanCost e sig (PhysTickS (i ≠ 0) (UserCopy.Bulk.slotStores true i) w e sig)
      n l h (ToReply w e sig b j m i ip x h) := by
  by_cases ok : (selector x).toNat ≤ 1
  · obtain ⟨n,plan⟩ := targetPlan entry hist fresh sel ok base handler ready kernel
      layout backed index time
    refine ⟨n,(forClockRow plan).weaken ?_⟩
    rintro t c ⟨body,out⟩
    refine ⟨?_,fun reply le pk keep => answered pre entry hist delay fresh sel ok base body out
      reply le pk keep⟩
    obtain ⟨_,_,_,_,_,_,_,_,hc,sc,kc,dc,z,result,rel,st⟩ := out
    exact ⟨hc,sc,kc,dc,z,ClockRow.validOut fresh result,rel,st⟩
  have bad : 1 < (view h).regs[6].toNat := by
    rw [sel.id]
    omega
  have stk : Inside Inputs (view h).regs[4] 8 := by
    rw [sel.sp]
    exact Direct.NanoTime.Sys.dispatchStack.read 64 (by decide)
  have fetch : memLoad (view h).ram (view h).regs[4] 64 = 0x200cae := by
    rw [sel.sp]
    exact sel.word
  have hw := entry.selected.ready.world
  have plan := NanoTime.Sys.ClockRow.invalidPhysS (C := i ≠ 0)
    (J := UserCopy.Bulk.slotStores true i) (i := l) handler ready kernel
    (UserCopy.Bulk.slotStores.protects hw true i) sel.pc bad stk (by decide) fetch
  refine ⟨4,plan.weaken ?_⟩
  intro t c out
  refine ⟨?_,?_⟩
  · obtain ⟨hc,sc,kc,dc,z,result,rel,st⟩ := out
    exact ⟨hc,sc,kc,dc,z,ClockRow.invalidOut sel result,rel,st⟩
  · intro n cost q z reply _ pk keep
    exact rejected m pre entry hist fresh sel bad out reply pk keep

end Kernel.Proofs.Direct.SlotModel.ProcessClock

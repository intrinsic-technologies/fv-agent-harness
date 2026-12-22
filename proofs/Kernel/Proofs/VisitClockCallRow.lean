import Kernel.Proofs.VisitClockCallEntry
import Kernel.Proofs.AssemblyLocalRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ClockRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep Pick Replied)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow (PhysTickS)
open RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {ip : Addr} {j n k : Nat} {o : StepObs} {y z : View}

def ClockTick (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t x y o => PhysTickS (i ≠ 0) (SlotModel.UserCopy.Bulk.slotStores true i) w e sig t x y o ∧
    x.cpu.CR3 = c6iMetalLayout.slotPml4 i

def CallTick (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun t x y o => Prefix w e sig t x y o ∨
  (ClockTick i w e sig t x y o ∧ StrongParkTick w e sig b t x y o)

theorem ClockTick.reads (hit : ClockTick i w e sig k a c o) : SysTransition.ReadsAt e sig k a := by
  by_cases zero : i = 0
  · subst zero
    intro v act ne
    have z0 : c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig k) a).cpu.CR3 = some 0 := by
      rw [(raised_fields (sig k) a).2.2.2.2.2.2.2.1,hit.2]
      exact Direct.Schedule.active_slot 0
    exact absurd (Option.some.inj (act.symm.trans z0)) ne
  · exact hit.1.plain.1.1.2.1.1.2 zero

theorem strongPark (hw : valid w) (base : PlatformState) (hit : ClockTick i w e sig k a c o)
    (model : BootPair.ModelReplay w e sig k a) : StrongParkTick w e sig base k a c o := by
  have strong := ClockCall.Body.strong base hit.1.plain model hit.reads
  have step := ClockCall.Tick.step hw base hit.1.plain
    (fun q v hq => SysTransition.slotStores_dma q v hq)
    (fun q v hq => SysTransition.slotStores_nic hw q v hq)
  exact ⟨⟨strong.1.1,step.rest,step.roles,step.skip,step.cpu,step.channel⟩,strong.2⟩

theorem pairClock {R : Resume.Post} {m l : Nat} (hw : valid w) (base : PlatformState)
    (path : Resume.PlanCost e sig (PhysTickS (i ≠ 0) (SlotModel.UserCopy.Bulk.slotStores true i) w e sig)
      m l c R)
    (root : c.cpu.CR3 = c6iMetalLayout.slotPml4 i) (hm : restricted w c.cpu.external) :
    Resume.PlanCost e sig (fun t x y o => ClockTick i w e sig t x y o ∧
      StrongParkTick w e sig base t x y o) m l c (fun l' d =>
        R l' d ∧ (restricted w d.cpu.external ∧ d.cpu.CR3 = c6iMetalLayout.slotPml4 i)) := by
  have carried := SysTransition.costCarry
    (X := fun t x _ _ => x.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧ BootPair.ModelReplay w e sig t x)
    (H := fun _ x => restricted w x.cpu.external ∧ x.cpu.CR3 = c6iMetalLayout.slotPml4 i) path
    ⟨hm,root⟩ (fun _ hit cur => ⟨⟨cur.2,hit.1.1.1.modelReplay cur.1⟩,
      hit.1.1.1.retain cur.1,hit.1.1.1.root.trans cur.2⟩)
  refine carried.map ?_
  rintro t x y o _ ⟨hit,rt,model⟩
  exact ⟨⟨hit,rt⟩,strongPark hw base ⟨hit,rt⟩ model⟩

def ClockOut (y z : View) : Prop :=
  z.pc = 0x200cae ∧ z.regs[4] = 0x123ff20 ∧ z.regs[3] = y.regs[3] ∧ z.regs[15] = y.regs[15] ∧
    z.regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ Frame (NanoTime.Sys.intact 0x123fed8) y.ram z.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem validOut {tick : Addr} (fresh : SysTransition.Fresh i (view a) y)
    (out : NanoTime.Sys.CopyOutcome i 0x123fed8 0x200cae y tick z) : ClockOut y z := by
  rcases out with ⟨_,d⟩ | ⟨_,f⟩
  · exact ⟨d.exit.pc,by rw [d.exit.sp,fresh.spAt]; decide,d.exit.bx,d.exit.r15,
      by rw [d.exit.ax]; decide,d.frame⟩
  · exact ⟨f.exit.pc,by rw [f.exit.sp,fresh.spAt]; decide,f.exit.bx,f.exit.r15,
      by rw [f.exit.ax]; decide,f.frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem invalidOut {h : View} (sel : NanoTime.Sys.Selected i 0x123fed8 0x200cae y h)
    (out : Direct.NanoTime.Sys.Invalid 0x200cae h z) : ClockOut y z := by
  refine ⟨out.pc,by rw [out.sp,sel.sp]; decide,?_,?_,by rw [out.ax]; decide,?_⟩
  · rw [out.regs 3 (by decide) (by decide)]
    exact sel.regs 3 (by decide) (by decide)
  · rw [out.regs 15 (by decide) (by decide)]
    exact sel.regs 15 (by decide) (by decide)
  · rw [out.ram]
    refine sel.frame.mono fun p hp => ⟨hp.1,fun hw => hp.2 ?_⟩
    unfold Window at *
    rw [NanoTime.Sys.ClockRow.window_nat]
    rw [NanoTime.Sys.ClockRow.stack_nat] at hw
    omega

end Kernel.Proofs.Direct.SlotModel.ClockRow

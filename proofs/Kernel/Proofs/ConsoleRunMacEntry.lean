import Kernel.Proofs.ConsoleRunMacPage
import Kernel.Proofs.ConsoleRunCopyPlan
import Kernel.Proofs.ConsoleRunVersion

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf EntryRestore EntryRestore.Rep
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {z b c f : PlatformState} {s i k l count : Nat} {up : Bool}

def macCost := 6

structure MacCopy (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (up : Bool) (n j : Nat) (a : PlatformState) : Prop where
  ready : HighCert.Ready w e a
  mapped : Handoff.Mapped a
  clear : ¬ Resume.Pending a
  timing : Wipe.Timing sig i (Resume.Pending b) (macCost+6*n) j
  pc : a.cpu.RIP = if n = 6 then 0x208c24 else 0x208c11
  cx : a.cpu.GPR[1] = bump n
  di : a.cpu.GPR[7] = Wipe.page.linear
  si : a.cpu.GPR[6] = 0x62a9c6
  mask : a.cpu.GPR[0].setWidth 8 = if up then 0xff else 0
  keep : KeepsRegs [0,1,2,6,8] b.cpu.GPR a.cpu.GPR
  page : MacAt w.deviceMac up n a
  control : clearStatusFlags a.cpu.RFLAGS = clearStatusFlags b.cpu.RFLAGS
  es : a.cpu.ES = b.cpu.ES
  frame : Frame (OutsidePage w) b.cpu.external a.cpu.external

namespace MacCopy

theorem start (h : Handoff.Entered w e sig s z i b)
    (put : PageStore.Post w e sig i b 0x208bfe (PageStore.dst 0) 1#8 k c)
    (step : Handoff.Timed w e sig 5 k c (MacEntry (view c) up) l f) :
    MacCopy w e sig i b up 0 l f := by
  have fr := step.frame (fun _ q => q.ram)
  have update : Changed w 0 1 b f := changed (b := b) (f := f) (.refl _) put fr (by decide) rfl
  obtain ⟨y,out,mt,_⟩ := step.final
  have control : clearStatusFlags f.cpu.RFLAGS = clearStatusFlags c.cpu.RFLAGS :=
    (congrArg clearStatusFlags mt.flags).trans out.control
  have mapped := step.mapped (put.mapped h.mapped) control (fr.mono fun _ hp => hp.2)
  have regs : f.cpu.GPR = y.regs := mt.regs
  have keep : KeepsRegs [0,1,6] b.cpu.GPR f.cpu.GPR := by
    rw [regs,← put.regs]
    exact out.keep
  have tick := put.timing.append step.timing (by decide) put.clear
  refine ⟨⟨step.ready,mapped.root,mapped.pt,timedBacked step put.ready.backed⟩,mapped,
    step.clear (by decide),tick,mt.pc.trans out.pc,
    ?_,(keep 7 (by decide) (by decide)).trans h.di,?_,?_,
    keep.mono (by simp),.start h.zero update,
    control.trans (congrArg clearStatusFlags put.flags),
    step.es.trans put.es,update.frame⟩
  · rw [regs]; exact out.cx
  · rw [regs]; exact out.si
  · rw [regs]; exact out.mask

theorem enterLoop (he : EnvValid c6iMetalLayout e)
    (fields : Report.Fields w.deviceMac up count b.cpu.external)
    (h : Handoff.Entered w e sig s z i b) (dma : FlowCert.DmaBacked b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (CopyCheck w e sig)) 6 i b
      (MacCopy w e sig i b up 0) := by
  have ready : HighCert.Ready w e b := ⟨h.ready,h.mapped.root,h.mapped.pt,dma⟩
  have op := PageStore.version (x := view b) h.mapped.page h.pc h.di
  apply (fromStore (op.plan (sig := sig) (i := i) he ready)).bind (m := 5)
  intro k c put
  have update : Changed w 0 1 b c :=
    changed (b := b) (f := c) (.refl _) put (.refl _) (by decide) rfl
  have current := fields.frame (update.frame.mono (fieldsOutside h.ready.cpu.world))
  have cert := PC.Checked.Console.Payload.macEntry (x := view c) put.pc current
  have step := Handoff.followPC (sig := sig) (i := k) he put.ready.toReady cert
  exact (fromRead step).weaken fun post => start h put post

end MacCopy
end Kernel.Proofs.Direct.Console.Payload

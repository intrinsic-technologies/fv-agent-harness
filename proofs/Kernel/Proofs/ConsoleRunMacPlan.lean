import Kernel.Proofs.ConsoleRunMacEntry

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
  {z b a c t f : PlatformState} {s i j k l r n count : Nat} {up : Bool}

structure LoadedMac (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (j : Nat) (a : PlatformState) (up : Bool) (n k : Nat) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  mapped : Handoff.Mapped c
  clear : ¬ Resume.Pending c
  timing : Wipe.Timing sig j (Resume.Pending a) 2 k
  pc : c.cpu.RIP = 0x208c16
  byte : c.cpu.GPR[2].setWidth 8 = (deviceByte w.deviceMac up n).toBitVec
  keep : KeepsRegs [2] a.cpu.GPR c.cpu.GPR
  control : clearStatusFlags c.cpu.RFLAGS = clearStatusFlags a.cpu.RFLAGS
  es : c.cpu.ES = a.cpu.ES
  frame : Frame (Resume.StableByte w) a.cpu.external c.cpu.external

namespace MacCopy

theorem loaded (h : MacCopy w e sig i b up n j a)
    (step : Handoff.Timed w e sig 2 j a (MacSelected (view a) w.deviceMac up n) k c) :
    LoadedMac w e sig j a up n k c := by
  have fr := step.frame (fun _ q => q.ram)
  obtain ⟨y,out,mt,_⟩ := step.final
  have control : clearStatusFlags c.cpu.RFLAGS = clearStatusFlags a.cpu.RFLAGS :=
    (congrArg clearStatusFlags mt.flags).trans out.control
  have mapped := step.mapped h.mapped control (fr.mono fun _ hp => hp.2)
  have regs : c.cpu.GPR = y.regs := mt.regs
  refine ⟨⟨step.ready,mapped.root,mapped.pt,timedBacked step h.ready.backed⟩,mapped,
    step.clear (by decide),step.timing,mt.pc.trans out.pc,?_,?_,control,step.es,fr⟩
  · rw [regs]; exact out.dl
  · rw [regs]; exact out.keep

theorem advance (h : MacCopy w e sig i b up n j a) (lt : n < 6)
    (rd : LoadedMac w e sig j a up n k c)
    (put : PageStore.Post w e sig k c 0x208c1d (PageStore.dst (1056+n)) (c.cpu.GPR[2].setWidth 8) l t)
    (step : Handoff.Timed w e sig 3 l t
      (Masked.WithControl (view t) (Borrow.Backedge (view t) n 6 0x208c11 0x208c24)) r f) :
    MacCopy w e sig i b up (n+1) r f := by
  have fr := step.frame (fun _ q => q.1.ram)
  have update := changed (b := a) (f := f) rd.frame put fr (by omega) rd.byte
  obtain ⟨y,⟨out,ctrl⟩,mt,_⟩ := step.final
  have control : clearStatusFlags f.cpu.RFLAGS = clearStatusFlags t.cpu.RFLAGS :=
    (congrArg clearStatusFlags mt.flags).trans ctrl
  have mapped := step.mapped (put.mapped rd.mapped) control (fr.mono fun _ hp => hp.2)
  have regs : f.cpu.GPR = y.regs := mt.regs
  have keep : KeepsRegs [1,2] a.cpu.GPR f.cpu.GPR := by
    have endRegs : KeepsRegs [1] t.cpu.GPR f.cpu.GPR := by rw [regs]; exact out.keep
    rw [put.regs] at endRegs
    exact (rd.keep.mono (by simp)).trans (endRegs.mono (by simp))
  have tick := (rd.timing.append put.timing (by decide) rd.clear).append step.timing
    (by decide) put.clear
  refine ⟨⟨step.ready,mapped.root,mapped.pt,timedBacked step put.ready.backed⟩,mapped,
    step.clear (by decide),?_,mt.pc.trans out.pc,by rw [regs,out.cx],
    (keep 7 (by decide) (by decide)).trans h.di,(keep 6 (by decide) (by decide)).trans h.si,
    by rw [keep 0 (by decide) (by decide),h.mask],h.keep.trans (keep.mono (by simp)),
    h.page.next update,control.trans ((congrArg clearStatusFlags put.flags).trans
      (rd.control.trans h.control)),step.es.trans (put.es.trans (rd.es.trans h.es)),
    h.frame.trans update.frame⟩
  rw [Nat.mul_succ 6 n,← Nat.add_assoc macCost (6*n) 6]
  exact h.timing.append tick (by unfold macCost; omega) h.clear

theorem one (he : EnvValid c6iMetalLayout e)
    (fields : Report.Fields w.deviceMac up count b.cpu.external)
    (h : MacCopy w e sig i b up n j a) (lt : n < 6) :
    Resume.PlanCost e sig (PC.protect (CopyCheck w e sig)) 6 j a
      (MacCopy w e sig i b up (n+1)) := by
  have ip := h.pc.trans (ite_eq_right (Nat.ne_of_lt lt))
  have current := fields.frame (h.frame.mono (fieldsOutside h.ready.cpu.world))
  have load := PC.Checked.Console.Payload.selectMac (x := view a) ip h.si h.cx lt h.mask current
  have rd := Handoff.followPC (sig := sig) (i := j) he h.ready.toReady load
  apply (fromRead rd).bind (m := 4)
  intro k c first
  have read := h.loaded first
  have cx := (read.keep 1 (by decide) (by decide)).trans h.cx
  have di := (read.keep 7 (by decide) (by decide)).trans h.di
  have op := PageStore.mac (x := view c) read.mapped.page lt read.pc di cx
  apply (fromStore (op.plan (i := k) (sig := sig) he read.ready)).bind (m := 3)
  intro l t put
  have index : t.cpu.GPR[1] = bump n := by rw [put.regs,cx]
  have cert := PC.Checked.Console.Masked.advance_mac (x := view t) put.pc index lt
  have last := Handoff.followPC (sig := sig) (i := l) he put.ready.toReady cert
  exact (fromRead last).weaken fun post => h.advance lt read put post

theorem plan (he : EnvValid c6iMetalLayout e) (head : Handoff.Entered w e sig s z i b)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (fields : Report.Fields w.deviceMac up count b.cpu.external) (hi : n ≤ 6) :
    Resume.PlanCost e sig (PC.protect (CopyCheck w e sig)) (macCost+6*n) i b
      (MacCopy w e sig i b up n) := by
  induction n with
  | zero => exact enterLoop he fields head dma
  | succ n ih =>
    rw [Nat.mul_succ 6 n,← Nat.add_assoc macCost (6*n) 6]
    exact (ih (by omega)).bind fun h => h.one he fields (by omega)

end MacCopy
end Kernel.Proofs.Direct.Console.Payload

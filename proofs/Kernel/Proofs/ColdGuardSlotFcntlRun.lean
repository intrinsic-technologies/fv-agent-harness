import Kernel.Proofs.ColdGuardSlotFcntlSearch
import Kernel.Proofs.ColdGuardSlotFcntlRoute

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def command (x : View) (p : Fin 16) : Action :=
  if x.regs[2] = 0 ∨ x.regs[2] = 0x406 then choice x p else
  if x.regs[2] = 1 then .reply (getFlag (flags x.ram p x.regs[6])) else
  if x.regs[2] = 2 then .setfd else .reply (-22)

def commandCost (x : View) (p : Fin 16) : Nat :=
  if x.regs[2] = 0 ∨ x.regs[2] = 0x406 then searchCost x p else
  if x.regs[2] = 1 then 4 else if x.regs[2] = 2 then 7 else 1

def action (x : View) (p : Fin 16) : Action :=
  if lookupResult p x = 0 then command x p else .reply (lookupResult p x)

def cost (x : View) (p : Fin 16) : Nat :=
  lookupCost x + (if lookupResult p x = 0 then routeCost x.regs[2] + commandCost x p else 1)

variable {x y z : View} {p : Fin 16} {ip ax ret : Addr} {m : Ram}

theorem AtRet.before (h : AtRet y ip ax m z) (pre : KeepsRegs [0,8] x.regs y.regs) :
    AtRet x ip ax m z :=
  ⟨h.pc,h.result,(pre.mono (by intro i hi; simp at hi ⊢; omega)).trans h.regs,h.ram⟩

theorem getRun (c : Source x p ret) (h : Checked x 0x202f0a (-22) y) :
    Cert 4 y (Outcome x p ret (.reply (getFlag (flags x.ram p x.regs[6])))) := by
  have fd := h.regs 6 (by decide) (by decide)
  have run := get h.pc ((h.regs 7 (by decide) (by decide)).trans c.arg) (by rw [fd]; exact c.small)
  rw [fd,h.ram] at run
  exact run.bind (m := 1) fun _ a => (a.before h.regs).finish ip202f17 c.stack c.low c.word

theorem setRun (c : Source x p ret) (h : Checked x 0x202f4c (-22) y) :
    Cert 7 y (Outcome x p ret .setfd) := by
  have fd := h.regs 6 (by decide) (by decide)
  have run := set h.pc ((h.regs 7 (by decide) (by decide)).trans c.arg) (by rw [fd]; exact c.small)
  rw [fd,h.ram,h.regs 1 (by decide) (by decide)] at run
  exact run.bind (m := 1) fun _ a => (a.before h.regs).finish ip202f64 c.stack c.low
    ((set_word c.stack c.small p).trans c.word)

theorem reply (c : Caller x p ret) (h : Checked x 0x202ef1 ax y) :
    Cert 1 y (Outcome x p ret (.reply ax)) := by
  have hold : AtRet x 0x202ef1 ax x.ram y :=
    ⟨h.pc,h.result,h.regs.mono (by intro i hi; simp at hi ⊢; omega),h.ram⟩
  exact hold.finish ip202ef1 c.stack c.low c.word

theorem execute (c : Source x p ret) (h : Checked x (target x.regs[2]) (-22) y) :
    Cert (commandCost x p) y (Outcome x p ret (command x p)) := by
  unfold target at h
  unfold command commandCost
  by_cases d : x.regs[2] = 0 ∨ x.regs[2] = 0x406
  · rw [ite_eq_left d] at h
    rw [ite_eq_left d,ite_eq_left d]
    exact search c h
  rw [ite_eq_right d] at h
  rw [ite_eq_right d,ite_eq_right d]
  by_cases g : x.regs[2] = 1
  · rw [ite_eq_left g] at h
    rw [ite_eq_left g,ite_eq_left g]
    exact getRun c h
  rw [ite_eq_right g] at h
  rw [ite_eq_right g,ite_eq_right g]
  by_cases s : x.regs[2] = 2
  · rw [ite_eq_left s] at h
    rw [ite_eq_left s,ite_eq_left s]
    exact setRun c h
  rw [ite_eq_right s] at h
  rw [ite_eq_right s,ite_eq_right s]
  exact reply c.toCaller h

theorem Caller.source (c : Caller x p ret) (good : lookupResult p x = 0) : Source x p ret := by
  unfold lookupResult at good
  split at good
  · exact absurd good (by decide)
  · rename_i small
    refine ⟨c,by omega,?_⟩
    unfold status at good
    split at good
    · assumption
    · exact absurd good (by decide)

theorem run (pc : x.pc = 0x202ec0) (c : Caller x p ret) :
    Cert (cost x p) x (Outcome x p ret (action x p)) := by
  unfold cost action
  refine (lookup pc c.arg).bind ?_
  intro y h
  unfold next at h
  by_cases good : lookupResult p x = 0
  · rw [ite_eq_left good] at h
    rw [ite_eq_left good,ite_eq_left good]
    have go := route h.pc
    rw [h.regs 2 (by decide) (by decide)] at go
    refine go.bind ?_
    intro z a
    exact execute (c.source good) ⟨a.pc,a.result,h.regs.trans a.regs,a.ram.trans h.ram⟩
  · rw [ite_eq_right good] at h
    rw [ite_eq_right good,ite_eq_right good]
    exact reply c h

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl

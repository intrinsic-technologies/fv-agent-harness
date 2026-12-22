import Kernel.Proofs.ColdGuardSlotFcntlDuplicate
import Kernel.Proofs.WordCompareDup

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
  (fcntlRun fcntlCost FcntlPost value dupExit Selected selected)

structure Caller (x : View) (p : Fin 16) (ret : Addr) : Prop where
  arg : x.regs[7] = procAddr p
  stack : Stack x.regs[4]
  low : ret.toNat < 2^30
  word : memLoad x.ram x.regs[4] 64 = ret

structure Source (x : View) (p : Fin 16) (ret : Addr) : Prop extends Caller x p ret where
  small : x.regs[6].toNat < 32
  valid : Valid (file x.ram p x.regs[6])

inductive Action
  | reply (v : Addr)
  | setfd
  | dup (dst : Addr)

def Action.ax : Action → Addr
  | .reply v => v
  | .setfd => 0
  | .dup dst => dst

def Action.memory (x : View) (p : Fin 16) : Action → Ram
  | .reply _ => x.ram
  | .setfd => setRam x.ram p x.regs[6] x.regs[1]
  | .dup dst => dupRam x p dst

def Action.afterSearch : Action → Nat
  | .dup _ => 33
  | _ => 1

def Outcome (x : View) (p : Fin 16) (ret : Addr) (a : Action) :=
  Returned x ret a.ax (a.memory x p)

def choice (x : View) (p : Fin 16) : Action :=
  let i := x.regs[1].toNat
  if 31 < i then .reply (-22) else
  if value x.ram p i = -24 then .reply (-24) else .dup (value x.ram p i)

def searchCost (x : View) (p : Fin 16) :=
  fcntlCost x.ram p x.regs[1].toNat + (choice x p).afterSearch

variable {x y z : View} {p : Fin 16} {dst ret : Addr}

theorem choice_selected (h : choice x p = .dup dst) :
    Selected x.ram p x.regs[1].toNat dst := by
  simp only [choice] at h
  split at h
  · contradiction
  · rename_i bound
    split at h
    · contradiction
    · rename_i good
      cases h
      exact selected (by omega) good

theorem selected_empty {m : Ram} {i : Nat} (h : Selected m p i dst) : file m p dst = 0 := by
  simpa only [cell,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq,file] using h.free

theorem selected_run (c : Source x p ret) (ip : z.pc = 0x202f6d)
    (ax : z.regs[0] = dst) (regs : KeepsRegs [0,1,8] x.regs z.regs)
    (ram : z.ram = x.ram) (found : Selected x.ram p x.regs[1].toNat dst) :
    Cert 33 z (Outcome x p ret (.dup dst)) := by
  have fd := regs 6 (by decide) (by decide)
  have sp := regs 4 (by decide) (by decide)
  refine (duplicate ip ((regs 7 (by decide) (by decide)).trans c.arg)
    (by rw [fd]; exact c.small) (by rw [ram,fd]; exact c.valid) ax found.upper
    (by rw [ram]; exact selected_empty found)
    (by rw [sp]; exact c.stack) c.low (by rw [ram,sp]; exact c.word)).weaken ?_
  intro t out
  refine ⟨out.pc,by rw [out.sp,sp],out.result,?_,out.ram.trans (dupRam_eq p dst regs ram)⟩
  exact (regs.mono (by intro i hi; simp at hi ⊢; omega)).trans out.regs

theorem search (c : Source x p ret) (route : Checked x 0x202f27 (-22) y) :
    Cert (searchCost x p) y (Outcome x p ret (choice x p)) := by
  have run := fcntlRun p route.pc ((route.regs 7 (by decide) (by decide)).trans c.arg) route.result
  simp only [FcntlPost,route.regs 1 (by decide) (by decide),route.ram] at run
  unfold searchCost
  refine run.bind ?_
  intro z h
  simp only [choice]
  by_cases bad : 31 < x.regs[1].toNat
  · rw [ite_eq_left bad] at h
    rw [ite_eq_left bad]
    have hold : AtRet x 0x202ef1 (-22) x.ram z := by
      refine ⟨h.pc,h.value,(route.regs.mono ?_).trans (h.regs.mono ?_),h.ram.trans route.ram⟩
      all_goals intro i hi; simp at hi ⊢; omega
    exact hold.finish ip202ef1 c.stack c.low c.word
  · rw [ite_eq_right bad] at h
    rw [ite_eq_right bad]
    have regs : KeepsRegs [0,1,8] x.regs z.regs := by
      refine (route.regs.mono ?_).trans (h.regs.mono ?_)
      all_goals intro i hi; simp at hi ⊢; omega
    have ip := h.pc
    unfold dupExit at ip
    by_cases full : value x.ram p x.regs[1].toNat = -24
    · rw [ite_eq_left full] at ip
      rw [ite_eq_left full]
      have hold : AtRet x 0x202ef1 (-24) x.ram z :=
        ⟨ip,h.value.trans full,regs,h.ram.trans route.ram⟩
      exact hold.finish ip202ef1 c.stack c.low c.word
    · rw [ite_eq_right full] at ip
      rw [ite_eq_right full]
      exact selected_run c ip h.value regs (h.ram.trans route.ram) (selected (by omega) full)

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl

import Kernel.Proofs.PrepQuietReadCheck
import Kernel.Proofs.PrepQuietReadCopyGuard
import Kernel.Proofs.PrepQuietReadFlags
import Kernel.Proofs.PrepQuietReadPipe
import Kernel.Proofs.HighCopySlotFill

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
local notation "lm" => KernelLinkMap.pinned

def selectedReg (file : Bool) (x : View) := if file then x.regs[12] else x.regs[13]

structure Before (file : Bool) (s ptr len : Addr) (x y : View) : Prop where
  pc : y.pc = accessPC file
  sp : y.regs[4] = s
  proc : y.regs[7] = x.regs[7]
  buf : y.regs[2] = x.regs[2]
  bx : y.regs[3] = len
  ptrReg : selectedReg file y = ptr
  mem : y.ram = spill s x

structure Guarded (file : Bool) (s ret ptr len v : Addr) (x y : View) : Prop where
  pc : y.pc = if v = 0 then transferPC file else 0x202686
  sp : y.regs[4] = s
  ax : y.regs[0] = Direct.UserCopy.Leaf.fault
  bx : y.regs[3] = len
  ptrReg : selectedReg file y = ptr
  va : y.regs[14] = x.regs[2]
  proc : y.regs[15] = x.regs[7]
  words : Direct.UserCopy.Words (s+8) ret x y.ram
  frame : Frame (fun p => ¬ Window (s.toNat-16) 72 p) x.ram y.ram
  keep : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

variable {s ret ptr len v : Addr} {file : Bool} {x y z : View} {i p : Fin 16} {j : Fin 128}

theorem before_file (h : Caller s ret x) (st : Stack s) (pc : y.pc = 0x202672)
    (a : Args s x j y) (ok : mode x.ram j ≠ 1) :
    Cert 4 y (Before true s (openFileAddr lm j.val) (bump (count x)) x) := by
  refine (flags h st pc a).weaken ?_
  rintro z ⟨ip,b⟩
  exact ⟨ip.trans (ite_eq_right ok),b.sp,b.proc,b.buf,b.size,b.ptr,b.mem⟩

theorem before_pipe (a : Probe s x p y) (ne : available x.ram p ≠ 0) :
    Cert 2 y (Before false s (PrepCopy.Pipe.delta p) (bump (amount x p)) x) := by
  refine (a.take ne).weaken ?_
  rintro z ⟨pc,size,kept,ram⟩
  exact ⟨pc,(kept 4 (by decide) (by decide)).trans a.sp,
    (kept 7 (by decide) (by decide)).trans a.proc,(kept 2 (by decide) (by decide)).trans a.buf,
    size,(kept 13 (by decide) (by decide)).trans a.pipe,ram.trans a.mem⟩

theorem Before.after (b : Before file s ptr len x y) (h : Caller s ret x) (st : Stack s)
    (c : Checked file s v y z) (keep : ∀ p, (peek y.ram p).isSome → (peek z.ram p).isSome) :
    Guarded file s ret ptr len v x z := by
  refine ⟨c.pc,c.sp,c.ax,c.bx.trans b.bx,?_,c.r14.trans b.buf,c.r15.trans b.proc,
    c.words h b.mem st,?_,?_⟩
  · rw [← b.ptrReg,selectedReg,selectedReg,c.r12,c.r13]
  · have fr := c.frame
    have lo := st.lo
    rw [b.mem] at fr
    refine (h.frame.mono ?_).trans (fr.mono ?_)
    all_goals intro p hp; unfold Window at hp ⊢; omega
  · intro p hp
    apply keep
    rw [b.mem]
    exact spill_keep _ _ _ hp

theorem guard (file : Bool) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (ptr len : Addr) :
    ∃ n, ∀ {y}, Before file s ptr len x y →
      Cert n y (Guarded file s ret ptr len
        (Direct.UserCopy.Access.result x.ram true i x.regs[2] len) x) := by
  obtain ⟨n,run⟩ := access file h st i ctx.layout x.regs[2] len
  refine ⟨n,?_⟩
  intro y b
  refine (Fill.keep (run b.pc b.sp (b.proc.trans arg) b.buf b.bx b.mem)).weaken ?_
  rintro z ⟨c,keep⟩
  exact b.after h st c keep

theorem Guarded.fault (g : Guarded file s ret ptr len v x y) (h : Caller s ret x)
    (bad : v ≠ 0) :
    Cert 8 y (fun z => Returned s ret Direct.UserCopy.Leaf.fault x z ∧
      Frame (fun p => ¬ Window (s.toNat-16) 72 p) x.ram z.ram) := by
  refine (finish h (g.pc.trans (ite_eq_right bad)) g.sp g.words).weaken ?_
  rintro z ⟨back,mem⟩
  rw [g.ax] at back
  exact ⟨back,by rw [mem]; exact g.frame⟩

end Kernel.Proofs.Direct.SlotModel.SysRead

import Kernel.Proofs.PrepQuietReadBadFd
import Kernel.Proofs.PrepQuietReadSelect
import Kernel.Proofs.FsRecoverySlotFork

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat descriptor_addr)
open Kernel.Proofs.Direct.FsRun.BadFd (ebadf)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
local notation "lm" => KernelLinkMap.pinned

structure Stack (s : Addr) : Prop where
  lo : 0x1220060 ≤ s.toNat
  hi : s.toNat + 64 ≤ 0x123fff8

variable {s ret : Addr} {x y : View} {i : Fin 16} {d : Fin 32}

theorem Stack.area (st : Stack s) : Inside Workspace s 64 := by
  have := st.lo
  have := st.hi
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Caller.descriptor (h : Caller s ret x) (st : Stack s) (i : Fin 16) (d : Fin 32) :
    memLoad (spill s x) (fdAddr lm i d) 16 = memLoad x.ram (fdAddr lm i d) 16 := by
  apply h.frame.load
  have := st.lo
  unfold Inside
  rw [descriptor_nat]
  refine ⟨by omega,by omega,?_⟩
  intro q lo hi inside
  unfold Window at inside
  omega

theorem in_range (pc : x.pc = 0x202535) (small : x.regs[6].toNat < 32) :
    Cert 2 x (fun y => y.pc = 0x20253b ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  have take : condHolds 7 (cmpSpec x.regs[6] 31) = false := by
    rw [Direct.PrepParams.cmp_ja]
    exact decide_eq_false (show ¬ 31 < x.regs[6].toNat by omega)
  apply Cert.atPc pc
  refine .issue ip202535 rfl trivial fun _ => ?_
  change Cert 1 ⟨0x202539,x.regs,(cmpSpec x.regs[6] 31).store x.flags,x.ram⟩ _
  refine Cert.jcc ip202539 0x202551 0x20253b (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  change (if condHolds 7 (StatusFlags.ofRFLAGS ((cmpSpec x.regs[6] 31).store x.flags)) then _ else _) = _
  simp only [StatusFlags.ofRFLAGS_store,take,Bool.false_eq_true,ite_false]

theorem fetch (pc : x.pc = 0x20253b) (arg : x.regs[7] = proc lm i)
    (fd : x.regs[6] = bump d.val) :
    Cert 1 x (fun y => y.pc = 0x202543 ∧
      y.regs[6] = (memLoad x.ram (fdAddr lm i d) 16).setWidth 64 ∧
      KeepsRegs [6] x.regs y.regs ∧ y.ram = x.ram) := by
  have addr : x.regs[7] + (x.regs[6] <<< 2) + 0x308 = fdAddr lm i d := by
    rw [arg,fd,bump,descriptor_addr]
  have rd : Inside Inputs (fdAddr lm i d) 2 := by
    have sub := (FsRecovery.Fork.slot i d).sub 0 2 (by decide)
    rw [show fdAddr lm i d + BitVec.ofNat 64 0 = fdAddr lm i d from BitVec.add_zero _] at sub
    exact sub.mono fun _ => Workspace.input
  apply Cert.atPc pc
  refine .issue ip20253b rfl ?_ fun _ => ?_
  · change Inside Inputs (x.regs[7] + (x.regs[6] <<< 2) + 0x308) 2
    rw [addr]
    exact rd
  · change Cert 0 ⟨0x202543,Vector.set x.regs 6
      ((memLoad x.ram (x.regs[7] + (x.regs[6] <<< 2) + 0x308) 16).setWidth 64),x.flags,x.ram⟩ _
    rw [addr]
    refine .done ⟨rfl,?_,?_,rfl⟩
    · simp
    · intro j hj free
      have ne : 6 ≠ j := fun h => free (by simp [h])
      simp [ne]

structure Fetched (s : Addr) (x : View) (n : BitVec 16) (y : View) : Prop where
  pc : y.pc = 0x202543
  sp : y.regs[4] = s
  ax : y.regs[0] = ebadf
  proc : y.regs[7] = x.regs[7]
  index : y.regs[6] = n.setWidth 64
  buf : y.regs[2] = x.regs[2]
  len : y.regs[1] = x.regs[1]
  mem : y.ram = spill s x

theorem descriptor (h : Caller s ret x) (st : Stack s)
    (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val) :
    Cert 12 x (Fetched s x (memLoad x.ram (fdAddr lm i d) 16)) := by
  refine Cert.bind (m := 3) (enter h) ?_
  intro u e
  have small : u.regs[6].toNat < 32 := by
    rw [e.fd,fd,bump,addr_nat (by omega)]
    exact d.isLt
  refine Cert.bind (m := 1) (in_range e.pc small) ?_
  rintro v ⟨pc,regs,mem⟩
  refine (fetch pc (i := i) (d := d) (by rw [regs,e.proc,arg]) (by rw [regs,e.fd,fd])).weaken ?_
  rintro z ⟨next,index,kept,ram⟩
  rw [regs] at kept
  rw [mem,e.mem,h.descriptor st] at index
  refine ⟨next,?_,?_,?_,index,?_,?_,ram.trans (mem.trans e.mem)⟩
  · exact (kept 4 (by decide) (by decide)).trans e.sp
  · exact (kept 0 (by decide) (by decide)).trans e.ax
  · exact (kept 7 (by decide) (by decide)).trans e.proc
  · exact (kept 2 (by decide) (by decide)).trans e.buf
  · exact (kept 1 (by decide) (by decide)).trans e.len

end Kernel.Proofs.Direct.SlotModel.SysRead

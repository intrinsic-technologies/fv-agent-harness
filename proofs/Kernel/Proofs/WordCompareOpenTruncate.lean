import Kernel.Proofs.WordCompareOpenTruncEffects
import Kernel.Proofs.WordCompareOpenTruncScan

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Truncate
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Direct.FsRecovery.Inode (saved saved_scan scanCost scale size_ea)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {x y z : View} {i words : Nat}

structure Enter (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = 0x20329c
  base : y.regs[0] = BitVec.ofNat 64 (8296*i)
  idx : y.regs[2] = 0
  sp : y.regs[4] = 0x123fec0
  keep : KeepsRegs [0,2,4,5] x.regs y.regs
  ram : y.ram = saved x.ram top x.regs[5]

theorem entry (hi : i < 256) (pc : x.pc = 0x203270) (sp : x.regs[4] = 0x123fec8)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) :
    Cert 6 x (Enter x i) := by
  apply Cert.atPc pc
  slot_step ip203270 with [sp]
  · slot_guard [sp]
  slot_step ip203271 with []
  slot_step ip203274 with []
  slot_step ip203276 with [scale hi arg]
  slot_step ip20327d with []
  refine Cert.jump ip20327f 0x20329c (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,by simp,by simp,by simp,?_,rfl⟩
  intro j hj free
  simp at free
  simp (disch := omega)

structure Post (x : View) (words i : Nat) (y : View) : Prop where
  pc : y.pc = 0x203ea9
  sp : y.regs[4] = 0x123fed0
  regs : KeepsRegs [0,1,2,4,6] x.regs y.regs
  effects : Effects words i x.ram x.regs[5] y.ram

theorem leave (hi : i < 256) (pc : y.pc = 0x2032d6) (sp : y.regs[4] = 0x123fec0)
    (ret : memLoad x.ram 0x123fec8 64 = 0x203ea9)
    (keep : KeepsRegs [0,1,2,4,5,6] x.regs y.regs)
    (out : Effects words i x.ram x.regs[5] y.ram) :
    Cert 2 y (Post x words i) := by
  obtain ⟨old,back⟩ := out.stackWords hi
  apply Cert.atPc pc
  slot_step ip2032d6 with [sp]
  · slot_guard [sp]
  refine Cert.retTo ip2032d7 0x203ea9 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact back.trans ret
  apply Cert.done
  refine ⟨rfl,by simp,?_,out⟩
  intro j hj free
  by_cases bp : j = 5
  · subst j; simpa using old
  have use : j ∉ [0,1,2,4,5,6] := by simp at free; simp; omega
  have ne : 4 ≠ j := fun e => free (by simp [e])
  simpa [ne,Ne.symm bp] using keep j hj use

theorem finish (hi : i < 256) (hw : words ≤ 0x40000)
    (ret : memLoad x.ram 0x123fec8 64 = 0x203ea9)
    (start : Enter x i y) (endLoop : Progress y words x.ram i 2048 z) :
    Cert 3 z (Post x words i) := by
  have pc : z.pc = 0x2032cb := endLoop.pc
  have base := (endLoop.keep 0 (by decide) (by decide)).trans start.base
  have scan := endLoop.scan
  rw [start.ram] at scan
  apply Cert.atPc pc
  slot_step ip2032cb with [base,size_ea]
  · exact (FsRecovery.Inode.inode hi).sub 8 8 (by decide)
  change Cert 2 ⟨0x2032d6,z.regs,z.flags,zeroSize z.ram i⟩ _
  refine leave hi rfl ?_ ret ?_ (clear hi hw scan)
  · exact (endLoop.keep 4 (by decide) (by decide)).trans start.sp
  · exact (start.keep.mono (d := [0,1,2,4,5,6]) (by intro k hk; simp at hk ⊢; omega)).trans
      (endLoop.keep.mono (by intro k hk; simp at hk ⊢; omega))

theorem run (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203270) (sp : x.regs[4] = 0x123fec8)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i)
    (ret : memLoad x.ram 0x123fec8 64 = 0x203ea9) :
    Cert (6 + (scanCost x.ram i 2048 + 3)) x (Post x words i) := by
  refine (entry hi pc sp arg).bind ?_
  intro y start
  have init : Scan words x.ram i 0 y.ram y.ram := by
    rw [start.ram]
    exact saved_scan hi hw stack inv _
  exact (scanLoop hi hw start.base start.pc start.idx init 2048 (by decide)).bind
    (m := 3) fun _ h => finish hi hw ret start h

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Truncate

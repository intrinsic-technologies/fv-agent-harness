import Kernel.Proofs.FsSyscallSeekSites
import Kernel.Proofs.DwordCompareWriteLookup
import Kernel.Proofs.FsSyscallCloseClear

namespace Kernel.Proofs.Direct.SlotModel.SysSeek.Body
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open DwordCompare.Write (ebadf slotWord slotValue bias validIndex)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

local notation "lm" => KernelLinkMap.pinned

abbrev Cert := Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll

variable {x y : View} {i : Fin 16} {d : Fin 32} {v : BitVec 16}

structure Bounded (x y : View) : Prop where
  pc : y.pc = if 31 < x.regs[6].toNat then 0x202b51 else 0x202b3d
  ax : y.regs[0] = ebadf
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem checkFd (pc : x.pc = 0x202b30) : Cert 3 x (Bounded x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202b30 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202b37 rfl unchanged) with []
  refine AvoidCert.jcc (mark _ _ ip202b3b rfl unchanged) 0x202b51 0x202b3d
    (by decide) (by decide) (by decide) rfl (.done ?_)
  refine ⟨?_,by simp [ebadf],?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_ja,decide_eq_true_eq]
    rfl
  intro j hj keep
  have ne : 0 ≠ j := fun e => keep (by simp [e])
  simp [ne]

theorem check202b4b (ip : x.pc = 0x202b4b) (n : BitVec 16)
    (index : x.regs[7].setWidth 16 = ((n.setWidth 64 - 129).setWidth 32).setWidth 16) :
    Cert 2 x (fun y =>
      y.pc = (if 0 < n.toNat ∧ n.toNat ≤ 128 then 0x202b59 else 0x202b51) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  refine .issue (mark _ _ WordCompare.ip202b4b rfl unchanged) ip trivial
    (fun _ => by exact Avoids.nil) fun _ => ?_
  change AvoidCert _ _ 1 {x with pc := x.pc + 4, flags :=
    (cmpSpec (x.regs[7].setWidth 16) 0xff80).store x.flags} _
  rw [ip,index]
  refine AvoidCert.jcc (mark _ _ ip202b4f rfl unchanged) 0x202b59 0x202b51
    (by decide) (by decide) (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,condHolds_3]
  have g := Kernel.Proofs.KernelObjects.FdPipe.lookup_guard n
  cases hc : (cmpSpec (((n.setWidth 64 - 129).setWidth 32).setWidth 16) 65408).CF
  · have ok : 0 < n.toNat ∧ n.toNat ≤ 128 := by
      apply Classical.byContradiction
      intro bad
      have h := g.mpr bad
      rw [hc] at h
      exact Bool.false_ne_true h
    rw [ite_eq_left ok]
    rfl
  · have bad := g.mp hc
    rw [ite_eq_right bad]
    rfl

structure Fetched (x : View) (v : BitVec 16) (y : View) : Prop where
  pc : y.pc = if 0 < v.toNat ∧ v.toNat ≤ 128 then 0x202b59 else 0x202b51
  si : y.regs[6] = v.setWidth 64
  keep : KeepsRegs [6,7] x.regs y.regs
  ram : y.ram = x.ram

theorem readFd (i : Fin 16) (d : Fin 32) (pc : x.pc = 0x202b3d)
    (ptr : x.regs[7] = proc lm i) (fd : x.regs[6] = BitVec.ofNat 64 d.val) :
    Cert 4 x (Fetched x (slotWord x.ram i d)) := by
  have read : Inside Inputs (fdAddr lm i d) 2 := by
    have sub := (FsRecovery.Fork.slot i d).sub 0 2 (by decide)
    rw [show fdAddr lm i d + BitVec.ofNat 64 0 = fdAddr lm i d from BitVec.add_zero _] at sub
    exact sub.mono fun _ => Workspace.input
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202b3d rfl unchanged) with [Direct.FsRecovery.Form16.read16,
    Direct.FsRecovery.Form16.halfword,ptr,fd,Direct.FsRecovery.Fork.slot_addr]
  · exact read
  slot_avoid_step (mark _ _ ip202b45 rfl unchanged) with [Direct.PrepMap.lea32,leaSpec]
  refine AvoidCert.weaken (check202b4b rfl (slotWord x.ram i d) ?_) ?_
  · simpa [slotWord] using bias (slotWord x.ram i d)
  rintro z ⟨ip,regs,ram⟩
  refine ⟨ip,by simp [regs,slotWord],?_,ram⟩
  intro j hj keep
  simp at keep
  simp [regs,Ne.symm keep.1,Ne.symm keep.2]

structure Found (x : View) (n : Nat) (y : View) : Prop where
  pc : y.pc = 0x202b71
  ptr : y.regs[6] = Kernel.Proofs.KernelObjects.Ramfs.ofileAddr (n-1)
  keep : KeepsRegs [0,6,7] x.regs y.regs
  ram : y.ram = x.ram

open Kernel.Proofs.Direct.FsRecovery.Fork (dec_index triple ref_addr)

theorem found (pc : x.pc = 0x202b59) (si : x.regs[6] = v.setWidth 64)
    (valid : 0 < v.toNat ∧ v.toNat ≤ 128) : Cert 7 x (Found x v.toNat) := by
  have hj : v.toNat-1 < 128 := by omega
  have idx := si.trans (validIndex v valid.1)
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202b59 rfl unchanged) with [Direct.RandomRun.dec32,
    Direct.RandomRun.dec_value,idx]
  slot_avoid_step (mark _ _ ip202b5b rfl unchanged) with [dec_index _ hj,triple]
  slot_avoid_step (mark _ _ ip202b5f rfl unchanged) with [dec_index _ hj,triple,ref_addr]
  slot_avoid_step (mark _ _ ip202b67 rfl unchanged) with [PrepCert.Form.immByteX,
    Direct.PrepParams.byteWrite]
  slot_avoid_step (mark _ _ ip202b6a rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202b6c rfl unchanged) with [PrepCert.Form.testBytesX,
    PrepParams.low_byte]
  refine AvoidCert.jcc (mark _ _ ip202b6f rfl unchanged) 0x202b58 0x202b71
    (by decide) (by decide) (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,rfl⟩
  · rw [StatusFlags.ofRFLAGS_store]
    rfl
  · change _ = openFileAddr lm (v.toNat-1)
    simp
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

end Kernel.Proofs.Direct.SlotModel.SysSeek.Body

import Kernel.Proofs.ProcessFilePoolFcntlFrame

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite markOther)
open Kernel.Proofs.Direct.ProcessFilePool (Tracked IncludeHeaders Headers Slots ReleaseStep)
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History (ProtectedByte)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 950000
set_option pp.structureInstances false

variable {x : View} {p : Fin 16} {dst d : Addr} {n : BitVec 16}

private theorem miss {a : Addr} {width : Nat} {v : BitVec width} (peer : p ≠ 1)
    (safe : Avoids (Flags.Region ProtectedByte) (Write.store a v).journal)
    (lo : 0x20d210 + 912 * p.val + 776 ≤ a.toNat)
    (hi : a.toNat + width/8 ≤ 0x20d210 + 912 * p.val + 904) :
    Avoids (IncludeHeaders (Flags.Region ProtectedByte)) (Write.store a v).journal := by
  have := p.isLt
  have other : p.val ≠ 1 := fun eq => peer (Fin.ext eq)
  apply IncludeHeaders.store safe (by omega)
  rintro q win (cell | rows)
  · unfold Slots Window at cell
    unfold Window at win
    omega
  unfold Window at win
  omega

theorem wordMiss (peer : p ≠ 1) (small : d.toNat < 32) (v : BitVec 16) :
    Avoids (Region ProtectedByte) (Write.store (slotAddr (procAddr p) d) v).journal := by
  have := slot_nat p small
  exact miss peer (Flags.avoidWord p small v) (by omega) (by omega)

theorem flagMiss (peer : p ≠ 1) (small : d.toNat < 32) (v : BitVec 8) :
    Avoids (Region ProtectedByte) (Write.store (flagAddr p d) v).journal := by
  have slot := slot_nat p small
  have flag := flag_nat p small
  exact miss peer (Flags.avoidFlag p small v) (by omega) (by omega)

theorem set (peer : p ≠ 1) (pc : x.pc = 0x202f4c) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) :
    Trail 6 x (AtRet x 0x202f64 0 (setRam x.ram p x.regs[6] x.regs[1])) := by
  have safe := flag_inside p small
  apply Tracked.withHeaders
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ Fcntl.ip202f4c rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Direct.Form.read8,arg]
  · exact safe.mono (fun _ => Workspace.input)
  slot_avoid_step (markOther _ _ Fcntl.ip202f54 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Direct.EntryRestore.Nic.andAl,Direct.PrepParams.byteAlu]
  slot_avoid_step (markOther _ _ Fcntl.ip202f56 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [andCL,Direct.PrepParams.byteAlu]
  slot_avoid_step (markOther _ _ Fcntl.ip202f59 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Direct.PrepCert.Form.orBytes,Direct.PrepParams.byteAlu,
    Direct.PrepParams.low_byte]
  slot_avoid_step (markOther _ _ Fcntl.ip202f5b rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [SlotModel.Form.store8,arg,Direct.PrepParams.low_byte]
  · exact safe
  · exact flagMiss peer small _
  slot_avoid_step (markOther _ _ Fcntl.ip202f62 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,?_⟩
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1]
  · rfl

theorem install (peer : p ≠ 1) (pc : x.pc = 0x202fe5) (arg : x.regs[7] = procAddr p)
    (idx : x.regs[12] = dst) (small : dst.toNat < 32) :
    Trail 4 x (fun y => y.pc = 0x202ffd ∧ KeepsRegs [15] x.regs y.regs ∧
      y.ram = put x.ram p dst (x.regs[14].setWidth 16)
        ((x.regs[15].setWidth 8 &&& 2) ||| x.regs[13].setWidth 8)) := by
  apply Tracked.withHeaders
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ Fcntl.ip202fe5 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [andR15,Direct.PrepParams.byteAlu]
  slot_avoid_step (markOther _ _ Fcntl.ip202fe9 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Direct.PrepCert.Form.orBytesX,Direct.PrepParams.byteAlu,
    Direct.PrepParams.low_byte]
  slot_avoid_step (markOther _ _ Fcntl.ip202fec rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [store16X,arg,idx]
  · exact slot_word p small
  · exact wordMiss peer small _
  slot_avoid_step (markOther _ _ Fcntl.ip202ff5 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [SlotModel.Form.store8X,arg,idx,Direct.PrepParams.low_byte]
  · exact flag_inside p small
  · exact flagMiss peer small _
  apply AvoidCert.done
  refine ⟨rfl,?_,rfl⟩
  intro j hj ne
  simp at ne
  simp [Ne.symm ne]

theorem countStep (pc : x.pc = 0x202fa3) (ok : Valid n)
    (live : (openFile x.ram ⟨n.toNat-1,by have := ok.2; omega⟩).refs ≠ 0)
    (addr : (x.regs[1] <<< 3) + 0x211d60#64 = refAddr n) :
    Trail 1 x (fun y => y.pc = 0x202faa ∧ y.regs = x.regs ∧ y.ram = counted x.ram n) := by
  apply Tracked.one
  · apply AvoidCert.atPc pc
    slot_avoid_step (markOther _ _ Fcntl.ip202fa3 rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [FsRecovery.Fork.incMem32,addr]
    · exact ref_inside ok
    · exact Flags.avoidCount ok _
    exact .done ⟨rfl,rfl,rfl⟩
  rintro y ⟨_,_,mem⟩
  rw [mem]
  exact Dup2.Pool.countedStep ok live

theorem increment (pc : x.pc = 0x202f9a) (ok : Valid n)
    (live : (openFile x.ram ⟨n.toNat-1,by have := ok.2; omega⟩).refs ≠ 0)
    (src : x.regs[14] = n.setWidth 64) :
    Trail 4 x (fun y => y.pc = 0x202faa ∧ KeepsRegs [1] x.regs y.regs ∧
      y.ram = counted x.ram n) := by
  apply Tracked.atPc pc
  pool_step (markOther _ _ Fcntl.ip202f9a rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Direct.PrepCert.Form.move32X,src]
  pool_step (markOther _ _ Fcntl.ip202f9d rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value]
  pool_step (markOther _ _ Fcntl.ip202f9f rfl Kernel.Proofs.Registry.PC.Mx.unchanged rfl) with []
  refine (countStep rfl ok ?_ ?_).weaken ?_
  · exact live
  · simp only [Vector.getElem_set_self]
    exact ref_index ok
  rintro y ⟨ip,regs,ram⟩
  refine ⟨ip,?_,ram⟩
  rw [regs]
  intro j hj ne
  simp at ne
  simp [Ne.symm ne]

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool

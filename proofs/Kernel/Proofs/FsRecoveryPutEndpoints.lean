import Kernel.Proofs.FsRecoveryPutCounts

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

variable {x : View} {o : BitVec 32} {j : Fin 128}

def writerCost (m : Ram) (p : Nat) := 2 + (5 + if emptyAfter m p 8 then 3 else 0)
def readerCost (m : Ram) (p : Nat) :=
  2 + (2 + if count m p 4 - 1 = 0 then 2 + (if count m p 8 = 0 then 3 else 0) else 0)

theorem putWriter (pc : x.pc = 0x20222b) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (arg : memLoad x.ram (fileField j 8) 32 = o) (hp : o.toNat < 16) :
    Cert (writerCost x.ram o.toNat) x (PipeExit x (pipeMemory x.ram o.toNat 8)) := by
  unfold writerCost
  apply (pipeIndex row arg 0x202232 0x202239 (by rw [pc]; exact ip20222b)
    ip202232 (by rw [pc]; rfl) rfl).bind
  rintro y ⟨ip,base,keep,ram⟩
  apply (writerCount hp ip base).bind
  rintro z ⟨out,kz,mz⟩
  rw [ram] at out mz
  have regs := (keep.mono (d := [0,1]) (by simp)).trans (kz.mono (by simp))
  simp only [pipeMemory]
  by_cases empty : emptyAfter x.ram o.toNat 8
  · rw [ite_eq_left empty,ite_eq_left empty]
    have b := (kz 0 (by decide) (by decide)).trans base
    apply (freeWriter hp (out.trans (ite_eq_left empty)) b).weaken
    intro t ht
    exact ⟨ht.pc,regs.trans ht.keep,by rw [ht.ram,mz]⟩
  · rw [ite_eq_right empty,ite_eq_right empty]
    exact .done ⟨out.trans (ite_eq_right empty),regs,mz⟩

theorem putReader (pc : x.pc = 0x202276) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (arg : memLoad x.ram (fileField j 8) 32 = o) (hp : o.toNat < 16) :
    Cert (readerCost x.ram o.toNat) x (PipeExit x (pipeMemory x.ram o.toNat 4)) := by
  unfold readerCost
  apply (pipeIndex row arg 0x20227d 0x202284 (by rw [pc]; exact ip202276)
    ip20227d (by rw [pc]; rfl) rfl).bind
  rintro y ⟨ip,base,keep,ram⟩
  apply (readerCount hp ip base).bind
  rintro z ⟨out,kz,mz⟩
  rw [ram] at out mz
  have regs : KeepsRegs [0,1] x.regs z.regs := by rw [kz]; exact keep.mono (by simp)
  simp only [pipeMemory]
  by_cases noReaders : count x.ram o.toNat 4 - 1 = 0
  case neg =>
    have busy : ¬ emptyAfter x.ram o.toNat 4 := fun e => noReaders e.1
    rw [ite_eq_right noReaders,ite_eq_right busy]
    exact .done ⟨out.trans (ite_eq_right noReaders),regs,mz⟩
  rw [ite_eq_left noReaders]
  apply (remaining hp (out.trans (ite_eq_left noReaders)) (by rw [kz]; exact base)).bind
  rintro t ⟨next,kt,mt⟩
  have same : count z.ram o.toNat 8 = count x.ram o.toNat 8 := by
    rw [mz]
    exact other_count _ hp 4 (.inl rfl)
  rw [same] at next
  have regs' : KeepsRegs [0,1] x.regs t.regs := by rw [kt]; exact regs
  by_cases noWriters : count x.ram o.toNat 8 = 0
  · have empty : emptyAfter x.ram o.toNat 4 := ⟨noReaders,noWriters⟩
    rw [ite_eq_left noWriters,ite_eq_left empty]
    apply (freeReader hp (next.trans (ite_eq_left noWriters)) (by rw [kt,kz]; exact base)).weaken
    intro u hu
    exact ⟨hu.pc,regs'.trans hu.keep,by rw [hu.ram,mt,mz]⟩
  · have busy : ¬ emptyAfter x.ram o.toNat 4 := fun e => noWriters e.2
    rw [ite_eq_right noWriters,ite_eq_right busy]
    exact .done ⟨next.trans (ite_eq_right noWriters),regs',mt.trans mz⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close

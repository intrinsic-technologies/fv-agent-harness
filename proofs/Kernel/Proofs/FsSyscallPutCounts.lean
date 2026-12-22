import Kernel.Proofs.FsSyscallPutPipe
import Kernel.Proofs.FsRecoveryPutEndpoints

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
registry_journal SlotModel.FsRecovery.Close.pipeIndex
registry_journal SlotModel.FsRecovery.Close.remaining
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (zext32_low)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

variable {x : View} {o : BitVec 32} {j : Fin 128} {U : Fin 4 → Prop}

theorem writerCountAvoid (hp : o.toNat < 16) (pc : x.pc = 0x202239)
    (base : x.regs[0] = o.setWidth 64 * 4120#64) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 5 x
      (fun y => y.pc = (if emptyAfter x.ram o.toNat 8 then 0x20224f else 0x2022ad) ∧
        KeepsRegs [1] x.regs y.regs ∧ y.ram = reduce x.ram o.toNat 8) := by
  have other : memLoad (reduce x.ram o.toNat 8) (pipeField o.toNat 4) 32 =
      count x.ram o.toNat 4 := other_count x.ram hp 8 (.inr rfl)
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202239 rfl unchanged) with [base,writers_ea]
  · exact (pipe hp (by decide : 8+4 ≤ 20)).mono fun _ => Workspace.input
  slot_avoid_step (mark _ _ ip20223f rfl unchanged) with
    [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,zext32_low]
  slot_avoid_step (mark _ _ ip202241 rfl unchanged) with [base,writers_ea,zext32_low]
  · exact pipe hp (by decide)
  · exact avoid_pipeField hp (by decide) (by decide)
  slot_avoid_step (mark _ _ ip202247 rfl unchanged) with [orLoad32,base,readers_ea,zext32_low]
  · exact (pipe hp (by decide : 4+4 ≤ 20)).mono fun _ => Workspace.input
  refine AvoidCert.jcc (mark _ _ ip20224d rfl unchanged) 0x2022ad 0x20224f
    (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨?_,?_,rfl⟩
  · refine Eq.trans (writer_guard _ (count x.ram o.toNat 8 - 1)
      (memLoad (reduce x.ram o.toNat 8) (pipeField o.toNat 4) 32)) ?_
    rw [other]
    rfl
  · intro k hk free
    have ne : 1 ≠ k := fun e => free (by simp [e])
    simp [ne]

theorem readerCountAvoid (hp : o.toNat < 16) (pc : x.pc = 0x202284)
    (base : x.regs[0] = o.setWidth 64 * 4120#64) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 2 x
      (fun y => y.pc = (if count x.ram o.toNat 4 - 1 = 0 then 0x20228c else 0x2022ad) ∧
        y.regs = x.regs ∧ y.ram = reduce x.ram o.toNat 4) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202284 rfl unchanged) with
    [decMem32,base,readers_ea,Direct.RandomRun.dec_value]
  · exact pipe hp (by decide)
  · exact avoid_pipeField hp (by decide) (by decide)
  refine AvoidCert.jcc (mark _ _ ip20228a rfl unchanged) 0x2022ad 0x20228c
    (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  exact ⟨reader_guard _ _,rfl,rfl⟩

theorem putWriterAvoid (pc : x.pc = 0x20222b) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (arg : memLoad x.ram (fileField j 8) 32 = o) (hp : o.toNat < 16)
    (keep : ∀ q, U q → UsedAt (pipeMemory x.ram o.toNat 8) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (writerCost x.ram o.toNat) x
      (PipeExit x (pipeMemory x.ram o.toNat 8)) := by
  unfold writerCost
  apply (ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.pipeIndex row arg
      0x202232 0x202239 (by rw [pc]; exact mark _ _ ip20222b rfl unchanged)
      (mark _ _ ip202232 rfl unchanged) (by rw [pc]; rfl) rfl)).bind
  rintro y ⟨ip,base,keepRegs,ram⟩
  apply ((writerCountAvoid hp ip base).mono fun _ h => ReleaseAll.of h).bind
  rintro z ⟨out,kz,mz⟩
  rw [ram] at out mz
  have regs := (keepRegs.mono (d := [0,1]) (by simp)).trans (kz.mono (by simp))
  simp only [pipeMemory] at keep ⊢
  by_cases empty : emptyAfter x.ram o.toNat 8
  · rw [ite_eq_left empty,ite_eq_left empty]
    rw [ite_eq_left empty] at keep
    have b := (kz 0 (by decide) (by decide)).trans base
    apply (freeWriterAvoid hp (out.trans (ite_eq_left empty)) b (by rw [mz]; exact keep)).weaken
    intro t ht
    exact ⟨ht.pc,regs.trans ht.keep,by rw [ht.ram,mz]⟩
  · rw [ite_eq_right empty,ite_eq_right empty]
    exact .done ⟨out.trans (ite_eq_right empty),regs,mz⟩

theorem putReaderAvoid (pc : x.pc = 0x202276) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val))
    (arg : memLoad x.ram (fileField j 8) 32 = o) (hp : o.toNat < 16)
    (keep : ∀ q, U q → UsedAt (pipeMemory x.ram o.toNat 4) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (readerCost x.ram o.toNat) x
      (PipeExit x (pipeMemory x.ram o.toNat 4)) := by
  unfold readerCost
  apply (ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.pipeIndex row arg
      0x20227d 0x202284 (by rw [pc]; exact mark _ _ ip202276 rfl unchanged)
      (mark _ _ ip20227d rfl unchanged) (by rw [pc]; rfl) rfl)).bind
  rintro y ⟨ip,base,keepRegs,ram⟩
  apply ((readerCountAvoid hp ip base).mono fun _ h => ReleaseAll.of h).bind
  rintro z ⟨out,kz,mz⟩
  rw [ram] at out mz
  have regs : KeepsRegs [0,1] x.regs z.regs := by rw [kz]; exact keepRegs.mono (by simp)
  simp only [pipeMemory] at keep ⊢
  by_cases noReaders : count x.ram o.toNat 4 - 1 = 0
  case neg =>
    have busy : ¬ emptyAfter x.ram o.toNat 4 := fun e => noReaders e.1
    rw [ite_eq_right noReaders,ite_eq_right busy]
    exact .done ⟨out.trans (ite_eq_right noReaders),regs,mz⟩
  rw [ite_eq_left noReaders]
  apply (ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.remaining hp
      (out.trans (ite_eq_left noReaders)) (by rw [kz]; exact base))).bind
  rintro t ⟨next,kt,mt⟩
  have same : count z.ram o.toNat 8 = count x.ram o.toNat 8 := by
    rw [mz]
    exact other_count _ hp 4 (.inl rfl)
  rw [same] at next
  have regs' : KeepsRegs [0,1] x.regs t.regs := by rw [kt]; exact regs
  by_cases noWriters : count x.ram o.toNat 8 = 0
  · have empty : emptyAfter x.ram o.toNat 4 := ⟨noReaders,noWriters⟩
    rw [ite_eq_left noWriters,ite_eq_left empty]
    rw [ite_eq_left empty] at keep
    apply (freeReaderAvoid hp (next.trans (ite_eq_left noWriters)) (by rw [kt,kz]; exact base)
      (by rw [mt,mz]; exact keep)).weaken
    intro u hu
    exact ⟨hu.pc,regs'.trans hu.keep,by rw [hu.ram,mt,mz]⟩
  · have busy : ¬ emptyAfter x.ram o.toNat 4 := fun e => noWriters e.2
    rw [ite_eq_right noWriters,ite_eq_right busy]
    exact .done ⟨next.trans (ite_eq_right noWriters),regs',mt.trans mz⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close

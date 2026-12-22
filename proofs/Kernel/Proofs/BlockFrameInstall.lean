import Kernel.Proofs.BlockFrameDispatch
import Kernel.Proofs.FsSyscallOpenChannels
import Kernel.Proofs.FsSyscallPipe2Chan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BlockFrame
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.KernelObjects.FdPipe (openFile slotNumber)
open FsRun (RuntimeTables KeepsPipe slot_read active_refs)
open SlotModel.FsRecovery.Close (file_fields)
open SlotModel.FsRun.SysOpen (OpenChan MadeKeep chanSame chanFd fdNat rowKept rowChan)
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {w : InitialWorld} {s : TraceStates} {k l : Nat} {i : Slot}

private theorem History.install (h : History s k) (le : k ≤ l)
    (inside : Interior s k l) (caller : Mutator s i l)
    (rt : RuntimeTables w (s k).cpu.external)
    (keep : ∀ r, Transport.bootPipe link s k r → KeepsPipe s k l r)
    (cells : ∀ q f, q ≠ i →
      ramReadU32 (s l).cpu.external (Transport.fdAddr link q f) =
        ramReadU32 (s k).cpu.external (Transport.fdAddr link q f))
    (old : ∀ o, (openFile (s k).cpu.external o).refs ≠ 0 →
      openFile (s l).cpu.external o = openFile (s k).cpu.external o) : History s l := by
  apply h.step le inside
  intro q j _ lt tracked
  refine Same.of_keep le (fun f => cells q f (caller.other lt tracked)) ?_ keep
  intro f o num
  have slot : slotNumber (s k).cpu.external q f = o.val+1 := by rw [slot_read]; exact num
  have row := old o (active_refs rt.balanced slot)
  obtain ⟨kk,ok⟩ := file_fields (s k).cpu.external o (idx := o.val+1) rfl
  obtain ⟨kl,ol⟩ := file_fields (s l).cpu.external o (idx := o.val+1) rfl
  rw [← kl,← kk,← ol,← ok,row]
  exact ⟨rfl,rfl⟩

theorem History.openChan (h : History s k) (le : k ≤ l)
    (inside : Interior s k l) (caller : Mutator s i l)
    (made : OpenChan i (s k).cpu.external (s l).cpu.external)
    (rt : RuntimeTables w (s k).cpu.external)
    (keep : ∀ r, Transport.bootPipe link s k r → KeepsPipe s k l r) : History s l := by
  rcases made with same | ⟨d,j,mk⟩
  · exact h.channels le inside keep (chanSame same)
  apply h.install le inside caller rt keep
  · intro q f ne
    apply LoaderSpan.word32 mk.frame
    intro r hr
    have base : (Transport.fdAddr link q f).toNat = 0x20d210 + 912*q.val + 776 + 4*f.val :=
      fdNat q f
    have neq : q.val ≠ i.val := fun eq => ne (Fin.ext eq)
    have := q.isLt
    have := i.isLt
    have := f.isLt
    have := d.isLt
    unfold MadeKeep
    refine ⟨(chanFd q f).byte r hr,?_,?_⟩ <;> unfold Window <;>
      rw [addr_sum _ r (by omega),base] <;> omega
  intro o refs
  have neq : o.val ≠ j.val := by
    intro eq
    obtain rfl := Fin.ext eq
    exact refs mk.free
  apply rowKept mk.frame o
  intro x lo hi
  have := i.isLt
  have := d.isLt
  have := o.isLt
  have := j.isLt
  unfold MadeKeep
  refine ⟨rowChan o x lo hi,?_,?_⟩ <;> unfold Window <;> omega

theorem History.pipe2Made (h : History s k) (le : k ≤ l)
    (inside : Interior s k l) (caller : Mutator s i l)
    (made : SlotModel.FsRun.Pipe2.Made i (s k).cpu.external (s l).cpu.external)
    (rt : RuntimeTables w (s k).cpu.external)
    (keep : ∀ r, Transport.bootPipe link s k r → KeepsPipe s k l r) : History s l := by
  obtain ⟨_,_,_,a,b,_,ends,word,_,_,_,z1,z2,_,_⟩ := made.out
  apply h.install le inside caller rt keep
  · intro q f ne
    have bound : (Transport.fdAddr link q f).toNat + 4 ≤ 2^30 := by
      have : (Transport.fdAddr link q f).toNat = 0x20d210 + 912*q.val + 776 + 4*f.val :=
        FsRecovery.descriptor_nat q f
      have := q.isLt
      have := f.isLt
      omega
    exact SlotModel.FsRun.Pipe2.word_read bound (word q f fun bad => ne bad.1)
  intro o refs
  have n1 : o ≠ a := by rintro rfl; exact refs z1
  have n2 : o ≠ b := by rintro rfl; exact refs z2
  exact ends.rows o n1 n2

end Kernel.Proofs.Direct.BlockFrame

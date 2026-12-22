import Kernel.Proofs.FsSyscallOpenPlanTail
import Kernel.Spec.Guarantees.ProcessView.Files

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView (link)
open Kernel.Proofs.KernelObjects.FdPipe (slotAddr firstFree procAddr)
open SlotModel.FsRun.SysOpen (AtSplit OpenResolved)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {p : Fin 16} {fd : Fin 32} {rs : Direct.ProcessRun.Regs}
  {z y u v : View} {i count : Nat}

structure FreeTwo (m : Ram) (p : Fin 16) : Prop where
  zero : ramReadU16 m (Transport.fdAddr link p 0) ≠ 0
  one : ramReadU16 m (Transport.fdAddr link p 1) ≠ 0
  two : ramReadU16 m (Transport.fdAddr link p 2) = 0

theorem FreeTwo.frame (h : FreeTwo m p)
    (fr : Frame (fun a => ∃ fd, Window (Transport.fdAddr link p fd).toNat 2 a) m n) :
    FreeTwo n p := by
  have same (d : Fin 32) : ramReadU16 n (Transport.fdAddr link p d) =
      ramReadU16 m (Transport.fdAddr link p d) := by
    have addr := FsRecovery.descriptor_nat p d
    have hp := p.isLt
    have hd := d.isLt
    apply UInt16.toBitVec_inj.mp
    rw [← (FsRecovery.descriptor_reads n p d).1, ← (FsRecovery.descriptor_reads m p d).1]
    exact fr.load (n := 16) ⟨by omega,by omega,fun _ lo hi => ⟨d,lo,hi⟩⟩
  exact ⟨fun eq => h.zero ((same _).symm.trans eq),fun eq => h.one ((same _).symm.trans eq),
    (same _).trans h.two⟩

theorem FreeTwo.resolved (h : FreeTwo m p) (res : OpenResolved rs m z) :
    FreeTwo z.ram p := by
  refine h.frame (res.frame.mono ?_)
  rintro q ⟨d,range⟩
  rw [FsRecovery.descriptor_nat] at range
  have hp := p.isLt
  have hd := d.isLt
  unfold Window at range
  refine ⟨FsRun.Records.input ⟨by omega,by omega⟩,?_⟩
  unfold SlotModel.FsRun.FamilyFiles.Scratch Window
  omega

theorem scanZero (m : Ram) (p : Fin 16) (fd : Fin 32) :
    memLoad m (slotAddr (procAddr p) (BitVec.ofNat 64 fd.val)) 16 = 0 ↔
      ramReadU16 m (Transport.fdAddr link p fd) = 0 := by
  rw [SlotModel.FsRun.Pipe2.slot_fd,(FsRecovery.descriptor_reads m p fd).1]
  exact ⟨fun h => UInt16.toBitVec_inj.mp h,congrArg UInt16.toBitVec⟩

theorem FreeTwo.first (h : FreeTwo m p) : firstFree m (procAddr p) 0 32 = 2 := by
  have zero := mt (scanZero m p 0).mp h.zero
  have one := mt (scanZero m p 1).mp h.one
  have two := (scanZero m p 2).mpr h.two
  rw [firstFree,ite_eq_right (by exact zero),firstFree,ite_eq_right (by exact one),firstFree,ite_eq_left (by exact two)]
  rfl

theorem selectedTwo (h : FreeTwo m p) (res : OpenResolved rs m z) (split : AtSplit rs p z y) :
    y.regs[2] = 2 :=
  split.fd.trans (h.resolved res).first

end Kernel.Proofs.Direct.ProcessFiles

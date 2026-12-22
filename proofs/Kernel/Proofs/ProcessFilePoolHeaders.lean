import Kernel.Proofs.ProcessFilePoolTrack
import Kernel.Proofs.SlotCloseBody

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def Slots (p : Addr) : Prop := Window (0x20d210 + 912 + 776) 128 p
def Headers (p : Addr) : Prop := Slots p ∨ (0x211d60 ≤ p.toNat ∧ p.toNat < 0x212960)
def IncludeHeaders (P : Addr → Prop) (p : Addr) : Prop := P p ∨ Headers p

variable {m n : Ram} {P : Addr → Prop} {S : Addr → Form → Prop}
  {cost : Nat} {x : View} {Q : View → Prop}

theorem Headers.files {p : Addr} (hp : Headers p) : Registry.fileBytes p := by
  rcases hp with slots | row
  · exact .inl ⟨1,slots⟩
  exact .inr ⟨row.1,by omega⟩

theorem Slots.indices (fr : Frame Slots m n) : Indices m n := by
  intro f
  have cell : Inside Slots (Transport.fdAddr ProcessView.link 1 f) 4 := by
    unfold Inside
    rw [FsRecovery.descriptor_nat,show (1 : Fin 16).val = 1 from rfl]
    exact ⟨by omega,by omega,fun _ lo hi => by unfold Slots Window; omega⟩
  rw [FsRun.fd_low,FsRun.fd_low,LoaderSpan.word32 fr _ cell.byte]

theorem Headers.same (fr : Frame Headers m n) (j : Fin 128) :
    openFile n j = openFile m j := by
  have field (off : Nat) (ho : off ≤ 8) :
      memLoad n (fileField j off) 32 = memLoad m (fileField j off) 32 := by
    have := fileField_toNat (i := j.val) (off := off) (by omega)
    apply fr.load
    exact ⟨by omega,by omega,fun _ _ _ => .inr ⟨by omega,by omega⟩⟩
  rw [openFile_eq,openFile_eq,field 0 (by decide),field 4 (by decide),field 8 (by decide)]

theorem Headers.step (fr : Frame Headers m n) : ReleaseStep m n := by
  refine ⟨Slots.indices (fr.mono fun _ h => .inl h),?_⟩
  intro j live
  rw [same fr j] at live ⊢
  exact ⟨live,rfl,rfl⟩

theorem Tracked.withHeaders (h : AvoidCert (IncludeHeaders P) S cost x Q) :
    Tracked P S cost x Q :=
  (Tracked.ofFrame h (fun fr => Headers.step (fr.mono fun _ hp => .inr hp))).mono
    (fun _ hp => .inl hp)

theorem IncludeHeaders.store {a : Addr} {width : Nat} {v : BitVec width}
    (old : Avoids P (Write.store a v).journal)
    (bound : a.toNat + width/8 ≤ 2^64)
    (away : ∀ p, Window a.toNat (width/8) p → ¬ Headers p) :
    Avoids (IncludeHeaders P) (Write.store a v).journal := by
  have extra : Avoids Headers (Write.store a v).journal := .store old.1 away bound
  exact ⟨old.1,fun p b mem hp => hp.elim (old.2 p b mem) (extra.2 p b mem)⟩

theorem peerStore {a : Addr} {width : Nat} {v : BitVec width} {i : Fin 16} (peer : i ≠ 1)
    (lo : 0x20d210 + 912 * i.val + 776 ≤ a.toNat)
    (hi : a.toNat + width/8 ≤ 0x20d210 + 912 * i.val + 904) :
    Avoids (IncludeHeaders SlotModel.FsRecovery.Close.Reap.ReleaseAll)
      (Write.store a v).journal := by
  have ne : i.val ≠ 1 := fun eq => peer (Fin.ext eq)
  apply IncludeHeaders.store (SlotModel.FsRecovery.Close.Reap.avoid_fdArea i lo hi) (by omega)
  rintro p win (fd | row)
  · unfold Slots Window at fd
    unfold Window at win
    omega
  unfold Window at win
  omega

end Kernel.Proofs.Direct.ProcessFilePool

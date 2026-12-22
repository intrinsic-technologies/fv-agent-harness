import Kernel.Proofs.SysCallDup2Tables

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid refAddr ref_nat counted file flags slot_nat
  flag_nat Stack ref_inside)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x y : View} {m r : Ram} {p : Fin 16} {n : BitVec 16}

theorem frame_words (area : Inside Workspace s 48) (word : memLoad x.ram (s+40) 64 = ret) :
    Words s ret x (frame s x) := by
  have bound := area.1
  constructor <;> unfold frame
  all_goals
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [word64_at,read_past,word]

theorem Words.frame (w : Words s ret x m) (area : Inside Workspace s 48)
    (fr : Frame (Window s.toNat 48) m r) : Words s ret x r := by
  have a : Inside (Window s.toNat 48) s 48 :=
    ⟨area.1,area.2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  have get (j : Nat) (fit : j+8 ≤ 48) :
      memLoad r (s+bump j) 64 = memLoad m (s+bump j) 64 := fr.load (a.sub j 8 fit)
  have zero : memLoad r s 64 = memLoad m s 64 :=
    fr.load ⟨by have := area.1; omega,area.2.1,fun _ lo hi => ⟨lo,by omega⟩⟩
  exact ⟨zero.trans w.bx,(get 8 (by decide)).trans w.r12,(get 16 (by decide)).trans w.r14,
    (get 24 (by decide)).trans w.r15,(get 32 (by decide)).trans w.bp,
    (get 40 (by decide)).trans w.target⟩

theorem stores_keep (low : 0x1220000 ≤ s.toNat) (ok : Valid n) {d : Addr} (small : d.toNat < 32)
    (m : Ram) (a : BitVec 16) (b : BitVec 8) :
    Frame (Window s.toNat 48) m (Fcntl.put (counted m n) p d a b) := by
  have ref := ref_nat ok
  have hi := ok.2
  have addr := slot_nat p small
  have flag := flag_nat p small
  have hp := p.isLt
  unfold Fcntl.put
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ ?_ (by omega) ?_) (by omega) ?_
  · refine (Fcntl.counted_frame m ok).mono ?_
    intro q hq w
    unfold Window at hq w
    omega
  · intro q hq lo up
    unfold Window at hq
    omega
  · intro q hq lo up
    unfold Window at hq
    omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2

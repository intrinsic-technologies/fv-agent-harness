import Kernel.Proofs.PrepMemorySaved
import Kernel.Proofs.PrepCopyRoles

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View}
variable {a d : Addr} {m r t : Ram} {n : Nat}

theorem snapshot_frame (hf : Frame OffStack r t) (src : SafeSpan ⟨a,n⟩)
    (fit : d.toNat+n ≤ 2^64) :
    Frame OffStack (ramWriteBytes r d (ramReadBytes r a n))
      (ramWriteBytes t d (ramReadBytes t a n)) := by
  have eq := hf.read_slice a n fun i hi =>
    off_stack (safe_away src (LoaderSpan.member (safe_fits src) hi))
  rw [eq]
  apply (Region.bytes d (ramReadBytes r a n) (P := fun _ => True) ?_).frame hf
  exact ⟨by rw [read_size]; exact fit,fun _ hn => False.elim (hn trivial)⟩

theorem moveRoles_frame (hw : valid w) (h : l.Valid w e m) (hf : Frame OffStack r t) :
    Frame OffStack (moveRoles l w r) (moveRoles l w t) := by
  obtain ⟨_,s⟩ := service h
  obtain ⟨_,u⟩ := tools h
  obtain ⟨_,c⟩ := controller h
  have bs := hw.1.serviceElfValid.2.1
  have bt := hw.1.toolsElfValid.2.1
  have bc := hw.1.controllerElfValid.2.1
  unfold moveRoles
  rw [source_eq s,source_eq u,source_eq c]
  exact snapshot_frame (d := 0xd00000) (snapshot_frame (d := 0xb00000)
    (snapshot_frame (d := 0x900000) hf s.safe
      (show 0x900000+w.elfService.size ≤ 2^64 by omega)) u.safe
      (show 0xb00000+w.elfTools.size ≤ 2^64 by omega)) c.safe
      (show 0xd00000+w.elfController.size ≤ 2^64 by omega)

theorem moveRoles_outside (hw : valid w) (l : Loader) (r : Ram) :
    Frame (Outside 0x900000 0xe80000) r (moveRoles l w r) := by
  have bs := hw.1.serviceElfValid.2.1
  have bt := hw.1.toolsElfValid.2.1
  have bc := hw.1.controllerElfValid.2.1
  unfold moveRoles
  apply Frame.addBytes
  · refine outside_apart (by decide) ?_ (by decide)
    rw [read_size]
    change 0xd00000 + w.elfController.size ≤ 0xe80000
    omega
  apply Frame.addBytes
  · refine outside_apart (by decide) ?_ (by decide)
    rw [read_size]
    change 0xb00000 + w.elfTools.size ≤ 0xe80000
    omega
  apply Frame.bytes
  refine outside_apart (by decide) ?_ (by decide)
  rw [read_size]
  change 0x900000 + w.elfService.size ≤ 0xe80000
  omega

theorem role_stack (hw : valid w) (post : PrepCopy.RolePost w l x y) :
    Frame (Window 0x123fef0 0x110) x.ram y.ram := by
  refine Frame.trans ((moveRoles_outside hw l x.ram).mono ?_) (post.frame.mono ?_)
  · intro p hp
    unfold Outside
    unfold Window at hp
    omega
  · intro p hp
    unfold Window at *
    omega

theorem Saved.roles (saved : Saved w e r x.ram) (hw : valid w) (h : l.Valid w e m)
    (post : PrepCopy.RolePost w l x y) : Saved w e (moveRoles l w r) y.ram := by
  have keep := role_stack hw post
  refine ⟨(moveRoles_frame hw h saved.image).trans (post.frame.mono off_call),
    saved.params.frame (keep.mono ?_),saved.stack.frame (keep.mono ?_),post.bank⟩
  · intro p hp
    unfold Window at *
    omega
  · intro p hp
    unfold topFrame Window at hp
    unfold Window
    omega

end Kernel.Proofs.Direct.PrepMemory

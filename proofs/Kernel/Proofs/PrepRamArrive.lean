import Kernel.Proofs.PrepRamArguments
import Kernel.Proofs.PrepCertBase
import Kernel.Proofs.LoaderSpan

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure AtPrepare (l : Loader) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x20a4d0
  sp : z.regs[4] = 0x123fff8
  di : z.regs[7] = 0x2badb002
  si : z.regs[6] = l.info
  ret : WordAt z.ram 0x123fff8 0x20034b
  frame : Frame (fun p => Outside 0x123fff8 0x1240000 p ∧ ¬ PrepCert.Scratch p) m z.ram

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m r : Ram} {y z : View}

theorem CallPost.transfer (h : CallPost l m y) (matchView : PrepCert.Matches y z) :
    AtPrepare l m z := by
  refine ⟨matchView.pc.trans h.pc,by rw [matchView.regs,h.sp],by rw [matchView.regs,h.di],
    by rw [matchView.regs,h.si],h.ret.frame matchView.mem ?_,?_⟩
  · intro i hi
    unfold PrepCert.Scratch
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · exact (h.frame.mono fun _ hp => hp.1).trans (matchView.mem.mono fun _ hp => hp.2)

theorem AtPrepare.outside (h : AtPrepare l m z) :
    Frame (Outside 0x1200000 0x1600000) m z.ram := by
  apply h.frame.mono
  intro p hp
  unfold Outside PrepCert.Scratch at *
  omega

theorem AtPrepare.loader (h : AtPrepare l m z) (input : l.Valid w e m) :
    l.Valid w e z.ram := by
  apply LoaderSpan.valid_frame input
  apply h.outside.mono
  rintro p ⟨span,mem,hp⟩
  have sep := (LoaderSpan.safe_disjoint (input.spanLayout.2.1 span mem).1).2.1
  change 0x1600000 ≤ span.base.toNat ∨ span.base.toNat + span.size ≤ 0x1200000 at sep
  unfold PhysRange.contains at hp
  unfold Outside
  omega

end Kernel.Proofs.Direct.PrepRam

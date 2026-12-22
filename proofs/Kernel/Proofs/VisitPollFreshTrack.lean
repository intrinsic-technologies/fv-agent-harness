import Kernel.Proofs.VisitPollFreshPrepare
import Kernel.Proofs.NicAdminMacTrackSRead

variable [Kernel.Proofs.NetworkConfig]

tames_read SlotModel.Borrow.Poll.set_deadlineTX

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (WideKeep widen_kfree)
open SlotModel.Borrow.Poll (Stack invalidAtX invalidExitAt pollJ PollExit count low_unmasked
  input_unmasked slot_pages_low)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {i : Fin 16} {h : PlatformState}

theorem invalid (hw : valid w) (s : HandlerStart w e i h)
    (big : 32 < (count (Direct.HighCert.mask w (view h))).toNat) :
    SlotModel.HighCert.ATrackS w True WideKeep (fun _ => False) (pollJ i) 4
      (Direct.HighCert.mask w (view h))
      (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h))) := by
  have stack : Stack 0x123ff18 := ⟨by decide,by decide⟩
  have pam := SlotModel.Borrow.Poll.PollAt.masked hw s.args
  exact (SlotModel.HighCert.ATrackS.ofStack
    (invalidAtX stack pam.pc pam.top pam.cnt pam.word (by decide) big)
    (fun _ hp => widen_kfree hp)).weaken fun _ q => invalidExitAt q

theorem maskedInputs (hw : valid w) (s : HandlerStart w e i h) :
    Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view h)).ram ∧
    UserState.Tree (Direct.HighCert.mask w (view h)).ram i ∧
    Present (Direct.HighCert.mask w (view h)).ram ∧
    Direct.NanoTime.mhz (Direct.HighCert.mask w (view h)).ram ≠ 0 := by
  have mf := Direct.HighCert.mask_frame w (view h)
  refine ⟨s.layout.frame (mf.mono fun q hq => ?_),
    s.pages.frame (mf.mono fun _ hq => low_unmasked hw (slot_pages_low _ hq)),?_,?_⟩
  · unfold UserMap.layoutArea Window at hq
    exact low_unmasked hw (by omega)
  · intro q hq
    rw [mf q (input_unmasked hw hq)]
    exact s.ready.present q hq
  · have eq : Direct.NanoTime.mhz (Direct.HighCert.mask w (view h)).ram =
        Direct.NanoTime.mhz h.cpu.external :=
      mf.load (a := 0x20d200) (n := 64) ⟨by decide,by decide,fun q _ hq => low_unmasked hw (by
        simp only [BitVec.reduceToNat] at hq; omega)⟩
    rw [eq]
    exact s.rate

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll

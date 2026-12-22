import Kernel.Proofs.NicExecRssLink
import Kernel.Proofs.AssemblyBootPost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat} {r : Regs}

theorem PostedRss.bootSpan (post : PostedRss w e sig b r i x j y)
    (hb : Booted pin w e b) (prep : RunService.Preparing e sig b i x) :
    Span e sig (RunIngress.BootCheck e sig) i x j y := by
  obtain ⟨_,_,done,_,link⟩ := post.cut
  obtain ⟨_,_,pre,posted⟩ := link.posted
  have lead := (done.trans pre.branch).map (Q := Quiet w e sig) fun _ _ _ _ _ q => q.1.1
  obtain ⟨_,_,_,before⟩ := prep.noBuffers.coverFree prep.idle.admin lead fun q => by
    obtain ⟨m,mem,fr⟩ := q.retired
    exact ⟨q.tracked.quiet.2.2,.quiet q.tracked.quiet.2.2 ⟨m,mem,fr.mono fun _ hit => .inr hit⟩⟩
  exact before.trans (posted.bootSpan hb pre.history.tx pre.ready)

theorem PostedRss.active (post : PostedRss w e sig b r i x j y) :
    RunService.Active e sig b 0 [] j y := by
  obtain ⟨_,_,_,_,link⟩ := post.cut
  exact link.rx.active

end Kernel.Proofs.Direct.NicExec.Queue

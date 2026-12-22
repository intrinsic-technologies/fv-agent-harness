import Kernel.Proofs.NicBarDisableWatch
import Kernel.Proofs.NicBarLinkSample

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.World Kernel.Spec.Statement
open NicAdmin.Submit (CallReturned ReturnKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start i j h : Nat} {up : Bool}

theorem replyFrame (out : CallReturned w e 0x123fe88 0x123ff60 0x123fed8 0x209322 10 x y) :
    Drain.word y = Drain.word x ∧ Frame RunService.CounterBytes x.cpu.external y.cpu.external := by
  have hw := out.ready.cpu.world
  have saved : Inside Workspace 0x123ffa4 4 := by direct_guard []
  have keep {p : Addr} (protected' : NicAdmin.Protected w p)
      (region : Window 0x123ffa4 4 p ∨ Window 0x62a9e8 4 p) :
      ReturnKept w 0x123fe88 0x123ff60 0x123fed8 p := by
    unfold Window at region
    change NicAdmin.Protected w p ∧ ¬ Window 0x123fe28 96 p ∧
      (¬ Window 0x123ff60 2 p ∧ p ≠ 0x123ff63) ∧
      ¬ Window 0x123fed8 64 p ∧ ¬ Window 0x62a9e0 2 p
    have skip : p ≠ 0x123ff63 := by
      intro hit
      have address : p.toNat = 0x123ff63 := congrArg BitVec.toNat hit
      omega
    refine ⟨protected',?_,⟨?_,skip⟩,?_,?_⟩
    all_goals try unfold Window
    all_goals omega
  refine ⟨out.frame.load (n := 32) (a := 0x123ffa4) ⟨saved.1,saved.2.1,?_⟩,
    out.frame.mono ?_⟩
  · intro p lo hi
    exact keep (NicExec.protectedOfWorkspace hw (saved.2.2 p lo hi)) (.inl ⟨lo,hi⟩)
  · intro p hp
    refine keep (NicExec.counterProtected hw ?_) (.inr hp)
    unfold RunService.CounterBytes Window at hp
    unfold Window
    omega

theorem Watch.success (watch : Watch e sig b start h up j y)
    (pre : Ack.Settled e sig b start h up i x) (rx : RunService.BootRx e sig b i x)
    (out : CallReturned w e 0x123fe88 0x123ff60 0x123fed8 0x209322 10 x y)
    (le : i ≤ j) (ok : y.cpu.GPR[0].setWidth 32 ≠ 0) :
    Ack.Settled e sig b start h up j y ∧ RunService.BootRx e sig b j y ∧
      LinkDrain.Queues y ∧ ∃ d, DisabledAt (traceWith e sig b) (obsWith e sig b) d j := by
  obtain ⟨head,clean,idle⟩ := out.clean (by decide) ok
  rcases watch.status with ⟨_,pending⟩ | ⟨ans,off⟩
  · rw [idle] at pending; contradiction
  obtain ⟨word,frame⟩ := replyFrame out
  refine ⟨pre.transfer ?_ le (watch.credits.trans pre.paid.symm),⟨watch.rx,rx.words.frame frame⟩,
    ⟨ans.tx,head,clean⟩,off clean⟩
  refine ⟨watch.rx.scheduled.actual,watch.covered,watch.history,
    ⟨watch.rx.scheduled.dma,ans.idle,watch.ring,watch.rx.aenq,watch.rx.rxReady.toProgrammed⟩,by rw [word]; exact pre.bit,
    by rw [word]; exact pre.phase,?_⟩
  intro one
  obtain ⟨u,c,p,lo,hi,link,store⟩ := pre.seen (word.symm.trans one)
  exact ⟨u,c,p,lo,Nat.lt_of_lt_of_le hi le,link,store⟩

end Kernel.Proofs.Direct.NicBar.LinkDisable

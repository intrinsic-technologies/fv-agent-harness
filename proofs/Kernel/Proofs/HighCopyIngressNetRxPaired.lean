import Kernel.Proofs.HighCopyIngressNetRxEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.NetRun.DenialVisit (Leaf)
open Direct.RunIngress (PairedAll CopyRead)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k h : Nat} {o : StepObs} {x : View}
  {pkt : RxCompletion} {live : List RxCompletion} {va cap : Addr} {m : Ram}

def RxPaired (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  fun k u v obs => PairedAll w e sig b k u v obs ∨
    ∃ i start h pkt live f, RxFilterTick w e sig b i start h pkt live f k u v obs

theorem rxSqPublic : CopyRead w e sig b k NicBar.RxRing := by
  rintro p _ ring (⟨_,lo,_⟩ | ⟨stack,_⟩ | ⟨_,hi,_⟩) <;>
    change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at ring
  · change 0x1610000 ≤ p.toNat at lo
    omega
  · change _ ∧ p.toNat < 0x1209000 at stack
    omega
  · change p.toNat < 0x1606000 at hi
    omega

theorem RxSqTick.paired (tick : RxSqTick w e sig k a c o) : PairedAll w e sig b k a c o :=
  .any (.inl (.inr (.inr (.inr (.inr ⟨_,_,tick.secure.kernel,rxSqPublic⟩)))))

theorem RxCopyTick.paired (tick : RxCopyTick w e sig b j h pkt live va cap m k a c o) :
    PairedAll w e sig b k a c o :=
  .any (.inl (.inr (.inr (.inr (.inr ⟨_,_,tick.secure.1.kernel,tick.secure.2⟩)))))

theorem RxBellTick.paired (tick : RxBellTick w e sig b h pkt live k a c o) :
    PairedAll w e sig b k a c o := by
  cases tick with
  | issue _ _ _ _ done => exact .bar done
  | enter _ p => exact .any (.inl (.inl (.inl (.enter p))))
  | leave _ p => exact .any (.inl (.inl (.inl (.leave p))))

theorem RxProbeTick.paired (hw : valid w) (tick : RxProbeTick w e sig b k a c o) :
    PairedAll w e sig b k a c o := by
  rcases tick with leaf | load
  · exact (Leaf.checked hw leaf).1.2
  exact load.passive.strong.2

theorem RxHitTick.paired (hw : valid w) (tick : RxHitTick w e sig b j h pkt live x k a c o) :
    RxPaired w e sig b k a c o := by
  rcases tick with probe | ⟨i,start,f,filter|leaf⟩ | ⟨_,(leaf|copy)|((leaf|sq)|bell)⟩
  · exact .inl (RxProbeTick.paired hw probe)
  · exact .inr ⟨i,start,h,pkt,live,f,filter⟩
  · exact .inl (Leaf.checked hw leaf).1.2
  · exact .inl (Leaf.checked hw leaf).1.2
  · exact .inl copy.paired
  · exact .inl (Leaf.checked hw leaf).1.2
  · exact .inl sq.paired
  · exact .inl bell.paired

theorem RxCallTick.paired (hw : valid w) (tick : RxCallTick w e sig b j k a c o) :
    RxPaired w e sig b k a c o := by
  rcases tick with ⟨pre,_⟩|⟨leaf,_⟩|⟨_,⟨probe,_⟩|⟨_,leaf|⟨_,_,hit⟩⟩⟩
  · exact .inl (Prefix.passive hw pre).2.1.2
  · exact .inl (Leaf.checked hw leaf).1.2
  · exact .inl (RxProbeTick.paired hw probe)
  · exact .inl (Leaf.checked hw leaf).1.2
  · exact RxHitTick.paired hw hit

end Kernel.Proofs.Direct.SlotModel.NetRow

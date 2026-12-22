import Kernel.Proofs.HighCopyIngressNetRxReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open Direct.Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n h : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion} {ip va cap : Addr} {m : Ram}

theorem RxPayloadTick.answer (s : RxPayloadTick w e sig b j h pkt live va cap m k a c o) :
    RxAnswerTick sig k a c o := by
  have keep := s.toRxCopyTick.files
  have step := s.toRxCopyTick.secure.1
  exact ⟨⟨.inl (keep.mono fun _ hp => .inl hp),s.skip,keep.mono fun _ hp => .inr hp⟩,
    step.kernel.descriptors,s.mx,fun _ => step.prior⟩

theorem RxRestTick.answer (hw : valid w) (s : RxRestTick w e sig b j k a c o) :
    RxAnswerTick sig k a c o := by
  have edge := s.1.edge
  rcases RxCallTick.site s.1.tick with
    pre|leaf|load|⟨_,_,_,_,_,_,filter⟩|⟨_,_,_,_,_,_,copy⟩|sq|⟨_,_,_,bell⟩
  · exact rxPrefixAnswer hw edge pre
  · exact (RxTrack.ordinary hw edge (rxLeafOrdinary leaf)).answer
  · exact load.track.answer
  · exact filter.answer hw
  · exact copy.answer
  · exact sq.answer
  · exact bell.answer hw

end Kernel.Proofs.Direct.SlotModel.NetRow

import Kernel.Proofs.HighCopyIngressNetRxFilterCall
import Kernel.Proofs.FamilyVmRxCopyHistory
import Kernel.Proofs.HighCopyIngressNetRxSpill

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open Kernel.Proofs.Direct.RunService (Reading Held Payload)
open Kernel.Proofs.Direct.RunIngress.RxCopy (RxArrived RingFrom RxLive rxAccept)
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert (RxStart)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {k h : Nat} {u v x y z : View} {va cap : Addr}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}

structure SavedArgs (va cap : Addr) (m : Ram) : Prop where
  dest : memLoad m 0x123fed0 64 = va
  proc : memLoad m 0x123fed8 64 = Transport.proc Direct.ProcessRun.lm 0
  size : memLoad m 0x123fee0 64 = cap

theorem SavedArgs.spill (s : Spilled h x y)
    (proc : x.regs[7] = Transport.proc Direct.ProcessRun.lm 0) :
    SavedArgs x.regs[6] x.regs[2] y.ram :=
  ⟨s.words.1,s.words.2.1.trans proc,s.words.2.2⟩

theorem savedInputs (p : Addr) (hp : Window 0x123fed0 24 p) : Direct.Inputs p := by
  unfold Window at hp
  exact SlotModel.Workspace.input (.inr (.inl (by omega)))

theorem SavedArgs.frame {m n : Ram} (s : SavedArgs va cap m)
    (fr : Frame (Window 0x123fed0 24) m n) : SavedArgs va cap n := by
  have block : Inside (Window 0x123fed0 24) 0x123fed0 24 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(fr.load (n := 64) (block.sub 0 8 (by decide))).trans s.dest,
    (fr.load (n := 64) (block.sub 8 8 (by decide))).trans s.proc,
    (fr.load (n := 64) (block.sub 16 8 (by decide))).trans s.size⟩

variable [Kernel.Proofs.NetworkConfig]

theorem FilterStart.copyStart (s : FilterStart pkt x y) (mt : Matches y (view a))
    (args : SavedArgs va cap x.ram) (bp : x.regs[5] = 0x123ff10)
    (bx : x.regs[3] = bump pkt.len)
    (ret : Direct.IngressFilter.Returned (effectiveCfg pin w.deviceMac) f (view a) (view c))
    (mask : Masked (view c) z) (copy : z.pc = 0x2097c5) (post : Matches z (view d)) :
    RxStart pkt va cap (view d) := by
  have stk : (view a).sp = 0x123fec8 := by
    change (view a).regs[4] = _
    rw [mt.regs,s.sp]
  have sp : (view c).regs[4] = 0x123fed0 := by
    change (view c).sp = _
    rw [ret.sp,stk]
    rfl
  have words : SavedArgs va cap (view d).ram := by
    apply args.frame
    have after : Frame Direct.Inputs z.ram (view d).ram := post.mem
    rw [mask.ram] at after
    refine (s.frame.mono ?_).trans ((mt.mem.trans (ret.frame.trans after)).mono savedInputs)
    intro p hp
    unfold Window at *
    omega
  refine ⟨post.pc.trans copy,?_,?_,?_,?_,words.dest,words.proc,words.size⟩
  · rw [post.regs,mask.keep 4 (by decide) (by decide),sp]
  · rw [post.regs,mask.keep 5 (by decide) (by decide),ret.keep 5 (by decide) (by decide),
      mt.regs,s.keep 5 (by decide) (by decide),bp]
  · rw [post.regs,mask.keep 3 (by decide) (by decide),ret.keep 3 (by decide) (by decide),
      mt.regs,s.keep 3 (by decide) (by decide),bx]
  · rw [post.regs,mask.keep 12 (by decide) (by decide),ret.keep 12 (by decide) (by decide),
      mt.regs,s.r12]

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx

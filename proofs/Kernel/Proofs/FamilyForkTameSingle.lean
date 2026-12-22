import Kernel.Proofs.FamilyForkTameCuts
import Kernel.Proofs.LiveSamplePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.HighCert (ForkTrack LoggedCheck KernelPauseStep KernelCode)
open Direct.UserImage (journal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev ForkLog (K : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p c : Fin 16) : Check :=
  HighCert.ForkControl (p ≠ 0) e sig (KernelCode.Checked (fun _ => False) (journal c) w e sig
    (LoggedCheck (p ≠ 0) K w e sig))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {x : View} {K : Addr → Prop} {T : Check} {Q : View → Prop} {I : Resume.Post}
  {i : Nat} {b : PlatformState}

theorem singleStore (proof : ForkTrack w (p ≠ 0) (fun _ => False) (journal c) K 1 x Q)
    (handler : KernelHandler w e sig) (ready : HighCert.Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches (fun _ => False) x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : HighCert.Policy e sig (HighCert.Trace (fun _ => False) (journal c) w e sig) (fun _ => False) I)
    (inv : I i b)
    (paused : ∀ {k a d o}, CopyLog w e sig p c k a d o → T k a d o)
    (ordinary : ∀ {k a d o}, ForkLog K w e sig p c k a d o → Direct.Matches x (view a) →
      ∀ y, Q y → Direct.Matches y (view d) → T k a d o) :
    Resume.PlanCost e sig T 1 i b
      (fun j d => I j d ∧ HighCert.KernelResult (fun _ => False) w e b Q d) := by
  let J := journal c
  let D : Addr → Prop := fun _ => False
  have code := proof.one.code (e := e) (sig := sig) (Direct.UserImage.journal_protects ready.world c)
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => HighCert.Ready w e a ∧ KernelState a ∧ Kept b a ∧ DataKept b a ∧
      I k a ∧ Direct.HighCert.Matches D x (view a) ∧ Frame (Resume.StableByte w) x.ram a.cpu.external)
    ⟨ready,state,.refl _,.refl _,inv,same,fr⟩ ?_ ?_
  · rintro k a _ _ ⟨h,sa,prior,data,ia,hy,fy⟩ blocked
    have cur : KernelCode.Cursor D J w e sig (LoggedCheck (p ≠ 0) K w e sig) b I Q 1 k a :=
      ⟨h,sa,prior,data,ia,x,code,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur (by decide)
    obtain ⟨m,d,o,mv,edge,chk,⟨post,sd,prior',data',inv',z,last,hz,fz⟩,carry⟩ :=
      KernelCode.normal policy cur (by decide) blocked
    obtain rfl : m = 0 := by omega
    cases last with
    | done result =>
      exact ⟨d,o,edge,ordinary ⟨chk,⟨fun _ => text,h.masked⟩,
        fun eq => proof.headOther (hy.pc.symm.trans eq),proof.replay h hy blocked⟩ hy.direct z result hz.direct,
        ⟨inv',post,sd,prior',data',z,result,hz,fz⟩,carry⟩
  · rintro k a _ _ ⟨h,sa,prior,data,ia,hy,fy⟩ go
    have cur : KernelCode.Cursor D J w e sig (LoggedCheck (p ≠ 0) K w e sig) b I Q 1 k a :=
      ⟨h,sa,prior,data,ia,x,code,hy,fy⟩
    have text := NanoTime.Sys.cursorText cur (by decide)
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq => proof.cut.headSkip (hy.pc.symm.trans eq)
    obtain ⟨d,z,o,r,trip⟩ := handler h.toReady sa.segments text go
    obtain ⟨post,kept,inv',res⟩ := KernelCode.resume trip h policy ia
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      intro eq
      rw [trip.trip.delivery.rip] at eq
      exact absurd eq (by decide)
    have otherD : d.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc := by
      rw [trip.trip.delivery.rip]
      decide
    have en : KernelPauseStep w e sig k a d o := ⟨.enter h sa.segments (HighCert.phase trip),.enter trip⟩
    have lv : KernelPauseStep w e sig (k+1) d z r := ⟨.leave h sa.segments (HighCert.phase trip),.leave trip⟩
    exact ⟨_,z,trip.trip.detour
        (paused ⟨⟨.pause en,LoggedCheck.pause en (pauseAvoid en) skipA⟩,⟨fun _ => text,h.masked⟩,
          fun eq => proof.headOther (hy.pc.symm.trans eq),fun _ => ForkTame.Replay.pause en⟩)
        (paused ⟨⟨.pause lv,LoggedCheck.pause lv (pauseAvoid lv) skipD⟩,NanoTime.Sys.pauseLeaveControl trip,otherD,
          fun _ => ForkTame.Replay.pause lv⟩),
      ⟨post,trip.kernel sa,prior.trans kept,data.trans trip.data,inv',hy.trans res,
        fy.trans trip.trip.restore.frame⟩,trip.consumes⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

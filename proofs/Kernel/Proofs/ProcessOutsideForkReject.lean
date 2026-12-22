import Kernel.Proofs.ProcessOutsideForkCopy
import Kernel.Proofs.ProcessOutsideForkPlan

namespace Kernel.Proofs.Direct.ProcessOutside.Fork
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open SlotModel (Selected DataKept kernelHandler)
open SlotModel.ProcessRun (CopySource copyRam ForkLive)
open SlotModel.ProcessRun.Family (CopyLog ForkLog CopyTameTick copyReads)
open Direct.Schedule (stackTF)
open Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (forkRejectTame)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b : PlatformState} {rs : Regs} {p c : Fin 16}

variable [Kernel.Proofs.NetworkConfig]

theorem reject (he : EnvValid c6iMetalLayout e) (sel : Selected w e p b)
    (dma : FlowCert.DmaBacked b.cpu.external) (a : CopySource rs p c (view b))
    (bx : rs[3] = stackTF) (r15 : rs[15] = SlotModel.Schedule.stride p)
    (ret : memLoad b.cpu.external 0x123ff48 64 = 0x2070b2)
    (run : memLoad b.cpu.external (fieldAddr p 688) 32 = 1) (dz : c ≠ 0)
    (mem : restricted w b.cpu.external) (bad : ¬ Direct.UserImage.acceptable (copyRam b.cpu.external) p c) :
    ∃ n, 3 ≤ n ∧ Cost e sig (CopyTameTick w e sig model p c) n k b (fun l d =>
      Span e sig (CopyTameTick w e sig model p c) k b l d ∧ k+n ≤ l ∧
      restricted w d.cpu.external ∧ Selected w e p d ∧ FlowCert.DmaBacked d.cpu.external ∧
      SlotModel.Kept b d ∧ DataKept b d ∧ SlotModel.SysTransition.AtSchedule (view d) ∧
      ForkLive w rs p c (view b) (view d)) := by
  have ready := SlotModel.HighCert.Ready.ofImage sel.ready sel.image dma
  obtain ⟨n,big,track⟩ := forkRejectTame (D := fun _ => False) ready.world a bx r15 ret run dz bad
  have runCopy := SlotModel.HighCert.ForkTrack.follow (i := k) (sig := sig) track
    (Direct.UserImage.journal_protects ready.world c) (kernelHandler he) ready sel.kernel (.refl _)
    (.refl _) (SlotModel.HighCert.policyBacking b.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩ (fun q => pause q)
  have rich := runCopy.mapState (Q := fun t x d o =>
      CopyTameTick w e sig model p c t x d o ∧ test e sig t x)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 p)
    ⟨mem,sel.root⟩ (by
      intro t x d o _ log cur
      have chk : CopyLog w e sig p c t x d o := ForkLog.mono log fun _ h => trackedOld h
      exact ⟨⟨CopyTameTick.ofLog ready.world chk (chk.1.1.modelReplay cur.1) (copyReads chk cur.2),
        logged ready.world log fun _ h => .inl (.inr h)⟩,chk.1.1.retain cur.1,chk.1.1.root.trans cur.2⟩)
  refine ⟨n,big,rich.history.weaken ?_⟩
  rintro l d ⟨span,lo,⟨⟨_,back⟩,rd,st,kd,dd,t,⟨y,eq,h⟩,mt,stable⟩,res,_⟩
  have live : ForkLive w rs p c (view b) (view d) := ⟨y,t,eq,h,mt.direct,stable⟩
  exact ⟨span.map fun _ _ _ _ _ g => g.1,lo,res,
    live.selected a.pre.diff sel rd.toReady st kd dd back,rd.aperture,kd,dd,live.schedule,live⟩

end Kernel.Proofs.Direct.ProcessOutside.Fork

import Kernel.Proofs.ProcessFilePoolForkSuccess
import Kernel.Proofs.FamilyForkQueueSuccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.Pool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (pidCounter)
open Direct.Schedule (stackTF)
open Direct.UserImage (acceptable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {k n l initial : Nat} {b d model : PlatformState} {rs : Regs}

open Kernel.Proofs.Direct.SlotModel.HighCert.PoolFork (KeepsFile)

theorem successTameStages (he : EnvValid c6iMetalLayout e) (sel : Selected w e p b)
    (dma : FlowCert.DmaBacked b.cpu.external) (a : CopySource rs p c (view b))
    (bx : rs[3] = stackTF) (r15 : rs[15] = Schedule.stride p)
    (ret : memLoad b.cpu.external 0x123ff48 64 = 0x2070b2)
    (run : memLoad b.cpu.external (fieldAddr p 688) 32 = 1) (dz : c ≠ 0)
    (mem : restricted w b.cpu.external) (ok : acceptable (copyRam b.cpu.external) p c)
    (peer : c ≠ 1) (bal : Direct.FsRun.Balanced b.cpu.external) :
    ∃ n, 3 ≤ n ∧ Resume.PlanCost e sig (fun i a d o =>
      SuccessTameTick w e sig model p c (pidCounter b) i a d o ∧ Direct.ProcessOutside.Fork.test e sig i a ∧ KeepsFile a d) n k b (fun l d =>
      Span e sig (SuccessTameTick w e sig model p c (pidCounter b)) k b l d ∧ k+n ≤ l ∧
      restricted w d.cpu.external ∧ Selected w e p d ∧ FlowCert.DmaBacked d.cpu.external ∧
      Kept b d ∧ DataKept b d ∧ SysTransition.AtSchedule (view d) ∧
      ForkLive w rs p c (view b) (view d) ∧ d.cpu.MXCSR = b.cpu.MXCSR ∧
      ChosenStages w rs p c (view b) (view d)) := by
  have ready := HighCert.Ready.ofImage sel.ready sel.image dma
  have start : ForkPoint w e (view b) b := ⟨ready,sel.kernel,.refl _,.refl _⟩
  obtain ⟨n,big,plan⟩ := Direct.ProcessOutside.Fork.Pool.successInterval (k := k) (sig := sig) (kernelHandler he)
    start a bx r15 ret run dz ok peer bal
  have carried := plan.mapState (Q := fun i a d o =>
      SuccessTameTick w e sig model p c (pidCounter b) i a d o ∧ Direct.ProcessOutside.Fork.test e sig i a ∧ KeepsFile a d)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 p)
    ⟨mem,sel.root⟩ (by
      rintro t x z o _ ⟨h,fr,kept⟩ cur
      exact ⟨⟨SuccessTameTick.ofLog ready.world h cur.1 cur.2,fr,kept⟩,
        h.1.1.1.retain cur.1,h.1.1.1.root.trans cur.2⟩)
  refine ⟨n,big,carried.history.weaken ?_⟩
  rintro l d ⟨history,lo,⟨rd,st,kd,dd,s,⟨t,post,stop,ram⟩,mt,stable⟩,res,_⟩
  have span : Span e sig (SuccessTameTick w e sig model p c (pidCounter b)) k b l d :=
    history.map fun _ _ _ _ _ step => step.1
  obtain ⟨back,mx⟩ := successFrames span
  obtain ⟨y,eq,result⟩ := post.reply ok
  have live : ForkLive w rs p c (view b) (view d) :=
    ⟨y,s,eq,⟨t,result,stop,ram⟩,mt.direct,stable⟩
  refine ⟨span,lo,res,live.selected a.pre.diff sel rd.toReady st kd dd back,rd.aperture,kd,dd,
    live.schedule,live,mx,?_⟩
  obtain ⟨arg,v,child,root,bp,copy,image,stages,keep⟩ := post
  exact ⟨arg,v,child,root,bp,t,s,copy,image,stages,keep sel.ready.present,stop,ram,mt.direct,stable⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.Pool

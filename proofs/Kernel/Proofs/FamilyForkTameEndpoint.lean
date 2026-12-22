import Kernel.Proofs.FamilyForkTameIntervals

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (pidCounter)
open Direct.Schedule (stackTF)
open Direct.UserImage (acceptable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {k n l initial : Nat} {b d model : PlatformState} {rs : Regs}

theorem successIntervalStages (handler : KernelHandler w e sig) (start : ForkPoint w e (view b) b)
    (a : CopySource rs p c (view b))
    (bx : rs[3] = stackTF) (r15 : rs[15] = Schedule.stride p)
    (ret : memLoad b.cpu.external 0x123ff48 64 = 0x2070b2)
    (run : memLoad b.cpu.external (fieldAddr p 688) 32 = 1) (dz : c ≠ 0)
    (ok : acceptable (copyRam b.cpu.external) p c) :
    ∃ n, 3 ≤ n ∧ ForkInterval w e sig p c (pidCounter b) n k b
      (AfterAnswer p (StageReply rs p c (view b))) := by
  obtain ⟨n,big,head⟩ := toIncrementStages (D := fun _ => False) start.ready.world a dz ok
  refine ⟨n+(1+(childCost (copyRam b.cpu.external) p+(1+21))),by omega,?_⟩
  apply bindInterval (ordinaryInterval handler start head)
  intro i u x inc point
  apply bindInterval (incrementInterval handler point inc)
  rintro j v y ⟨eq,setup⟩ next
  apply bindInterval (setupInterval handler next inc eq setup)
  rintro t z viewZ ⟨pub,count⟩ atStore
  have reply : ∀ t, StageReply rs p c (view b) t → ForkReply rs p c (view b) t :=
    fun _ h => h.reply ok
  have parent := publicationParent (pub.weaken reply) ok
  apply bindInterval (publicationInterval handler atStore pub count parent)
  rintro r s post rfl after
  exact ordinaryInterval handler after (afterPublishWith pub reply a.pre.diff bx r15 ret run)

theorem successFrames (span : Span e sig (SuccessTameTick w e sig model p c initial) k b l d) :
    Direct.HighCert.Backing b.cpu.external d.cpu.external ∧ d.cpu.MXCSR = b.cpu.MXCSR := by
  apply span.fold (fun _ y => Direct.HighCert.Backing b.cpu.external y.cpu.external ∧
    y.cpu.MXCSR = b.cpu.MXCSR) ⟨fun _ h => h,rfl⟩
  intro _ _ _ _ prev _ step
  exact ⟨fun q h => step.secure.present q (prev.1 q h),step.mxcsr.trans prev.2⟩

def ChosenStages (w : InitialWorld) (rs : Regs) (p c : Fin 16) (x d : View) : Prop :=
  ∃ (y v a u : View) (bp : Addr) (t s : View),
    y.ram = copyRam x.ram ∧ Direct.UserImage.Post p c y v ∧ ForkStages rs p c v a u bp t ∧
    Direct.Present u.ram ∧ SysTransition.AtSchedule s ∧
    s.ram = memStore t.ram (SysTransition.raxCell p) t.regs[0] ∧
    Direct.Matches s d ∧ Frame (Resume.StableByte w) s.ram d.ram

theorem successTameStages (he : EnvValid c6iMetalLayout e) (sel : Selected w e p b)
    (dma : FlowCert.DmaBacked b.cpu.external) (a : CopySource rs p c (view b))
    (bx : rs[3] = stackTF) (r15 : rs[15] = Schedule.stride p)
    (ret : memLoad b.cpu.external 0x123ff48 64 = 0x2070b2)
    (run : memLoad b.cpu.external (fieldAddr p 688) 32 = 1) (dz : c ≠ 0)
    (mem : restricted w b.cpu.external) (ok : acceptable (copyRam b.cpu.external) p c) :
    ∃ n, 3 ≤ n ∧ Resume.PlanCost e sig (SuccessTameTick w e sig model p c (pidCounter b)) n k b (fun l d =>
      Span e sig (SuccessTameTick w e sig model p c (pidCounter b)) k b l d ∧ k+n ≤ l ∧
      restricted w d.cpu.external ∧ Selected w e p d ∧ FlowCert.DmaBacked d.cpu.external ∧
      Kept b d ∧ DataKept b d ∧ SysTransition.AtSchedule (view d) ∧
      ForkLive w rs p c (view b) (view d) ∧ d.cpu.MXCSR = b.cpu.MXCSR ∧
      ChosenStages w rs p c (view b) (view d)) := by
  have ready := HighCert.Ready.ofImage sel.ready sel.image dma
  have start : ForkPoint w e (view b) b := ⟨ready,sel.kernel,.refl _,.refl _⟩
  obtain ⟨n,big,plan⟩ := successIntervalStages (k := k) (sig := sig) (kernelHandler he)
    start a bx r15 ret run dz ok
  have carried := plan.mapState (Q := SuccessTameTick w e sig model p c (pidCounter b))
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 p)
    ⟨mem,sel.root⟩ (by
      intro t x z o _ h cur
      exact ⟨SuccessTameTick.ofLog ready.world h cur.1 cur.2,
        h.1.1.1.retain cur.1,h.1.1.1.root.trans cur.2⟩)
  refine ⟨n,big,carried.history.weaken ?_⟩
  rintro l d ⟨span,lo,⟨rd,st,kd,dd,s,⟨t,post,stop,ram⟩,mt,stable⟩,res,_⟩
  obtain ⟨back,mx⟩ := successFrames span
  obtain ⟨y,eq,result⟩ := post.reply ok
  have live : ForkLive w rs p c (view b) (view d) :=
    ⟨y,s,eq,⟨t,result,stop,ram⟩,mt.direct,stable⟩
  refine ⟨span,lo,res,live.selected a.pre.diff sel rd.toReady st kd dd back,rd.aperture,kd,dd,
    live.schedule,live,mx,?_⟩
  obtain ⟨arg,v,child,root,bp,copy,image,stages,keep⟩ := post
  exact ⟨arg,v,child,root,bp,t,s,copy,image,stages,keep sel.ready.present,stop,ram,mt.direct,stable⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

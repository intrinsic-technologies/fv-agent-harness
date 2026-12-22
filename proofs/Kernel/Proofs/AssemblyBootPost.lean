import Kernel.Proofs.AssemblyBootService
import Kernel.Proofs.AssemblyRxSeed
import Kernel.Proofs.NicExecPrePostGuards
import Kernel.Proofs.FlowCertAdminBar

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open RunIngress (BootCheck)
open EgressRun (BeforeTx QuietTx)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j k : Nat} {t : BusCpu}

namespace RunService

theorem Preparing.noBuffers (a : Preparing e sig b i x) : NicExec.NoBuffers x :=
  ⟨a.dma,a.empty.pool,a.empty.pending,a.programmed.admin,a.programmed.aenq,
    a.idle.read,a.idle.tail,a.idle.pending⟩

theorem Preparing.firstInputs (a : Preparing e sig b k x)
    (tx : BeforeTx e sig b k x) (bus : BusStep e (raiseSignal (sig k) x) t)
    (store : t.external.ram = NicBar.store x.cpu.external Reg.rxSqDb 32)
    (entries : NicBar.RxEntries x.cpu.external 32) :
    RunIngress.BootInputsAt e (raiseSignal (sig k) x) := by
  have programmed := a.firstProgrammed store
  have targets := (a.firstOwned store entries).targets a.dma (e.nicInput x.stepNum) programmed
  apply RunIngress.BootInputsAt.of_raised bus
  refine DmaRun.Guards.ofService targets ?_ (fun _ => programmed.safeAdmin)
  refine bootInputs _ tx.idle targets programmed ?_ ?_
  · intro _ _ _ q base queue sq
    rw [a.empty.queue] at queue
    obtain rfl := Option.some.inj queue
    exact ⟨(Option.some.inj sq).symm,rfl⟩
  · intro ev hit
    rw [store,rx_events a.armed.events (by decide)] at hit
    rw [List.mem_singleton.mp hit]
    decide

end RunService

variable [Kernel.Proofs.NetworkConfig]

theorem NicBar.Posted.bootSpan (post : NicBar.Posted w e sig b i x j y)
    (hb : Booted pin w e b) (tx : BeforeTx e sig b i x)
    (prep : RunService.Preparing e sig b i x) :
    Span e sig (BootCheck e sig) i x j y := by
  obtain ⟨_,v,before,_,result⟩ := post.doorbell
  obtain ⟨l,z,o,rfl,path,mt,_,edge,ret⟩ := result.last
  obtain ⟨_,_,_,setup⟩ := prep.noBuffers.coverFree prep.idle.admin before.path fun q => by
    obtain ⟨_,bus,bar⟩ := q.1.retiredBar
    exact ⟨q.1.live.quiet.2.2,.quiet q.1.live.quiet.2.2 ⟨_,bus.ram,bar⟩⟩
  obtain ⟨_,_,_,pauses⟩ := before.prep.noBuffers.coverFree before.prep.idle.admin path fun q => by
    obtain ⟨m,mem,fr⟩ := q.quiet.retired
    exact ⟨q.quiet.tracked.quiet.2.2,
      .quiet q.quiet.tracked.quiet.2.2 ⟨m,mem,fr.mono fun _ hit => .inr hit⟩⟩
  have silent : Span e sig QuietTx i x l z := by
    refine (before.path.map (Q := QuietTx) ?_).trans (path.map ?_)
    · intro _ _ _ _ _ q
      unfold QuietTx Tx.txDoorbellWrites
      rw [q.1.live.quiet.2.2]
      rfl
    · intro _ _ _ _ _ q
      unfold QuietTx Tx.txDoorbellWrites
      rw [q.quiet.tracked.quiet.2.2]
      rfl
  obtain ⟨pre,kept⟩ := before.prep.through (w := w) (path.map fun _ _ _ _ _ irq => irq.quiet)
  obtain ⟨t,issue,_,_⟩ := ret.bus
  have store : t.external.ram = NicBar.store z.cpu.external Reg.rxSqDb 32 := by
    rw [issue.ram,view_raise,(raised_fields (sig l) z).2.2.2.2.1]
    change NicBar.store z.cpu.external Reg.rxSqDb (((view z).reg 0).setWidth 32) = _
    have val : ((view z).reg 0).setWidth 32 = 32 := by
      rw [View.reg,mt.regs]
      change v.cpu.GPR[0].setWidth 32 = _
      rw [before.word]
      rfl
    rw [val]
  exact (setup.trans pauses).snoc edge
    (pre.firstInputs (tx.span hb silent) issue.step store (before.entries.frame kept))

end Kernel.Proofs.Direct

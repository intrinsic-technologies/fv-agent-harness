import Kernel.Proofs.FamilyVectorIOWritePark
import Kernel.Proofs.ProcessRingsParkStep
import Kernel.Proofs.NicAdminMacWriteSteps

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a c : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n d j m l : Nat} {J : Addr → UInt8 → Prop}

theorem parkSpan (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag d x j a)
    (hw : valid w) (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (path : Span e sig (SegCheck w e sig (Schedule.roundSlot first n ≠ 0) J j a) j a l c) :
    Span e sig (RunGuardCold.ParkTick w e sig b) j a l c ∧
    Span e sig (HighCert.TrapSecure NoDev J w e sig) j a l c ∧
    (FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) := by
  refine ⟨?_,path.map fun _ _ _ _ _ hit => hit.1.1.1,
    RunGuardCold.mxcsrSpan path fun hit => hit.1.2.1.1.2⟩
  suffices restricted w c.cpu.external ∧ c.cpu.CR3 = a.cpu.CR3 ∧
      Span e sig (RunGuardCold.ParkTick w e sig b) j a l c from this.2.2
  refine path.fold (fun k y => restricted w y.cpu.external ∧ y.cpu.CR3 = a.cpu.CR3 ∧
    Span e sig (RunGuardCold.ParkTick w e sig b) j a k y)
    ⟨h.facts.available,rfl,.zero _ _⟩ ?_
  rintro k y z o ⟨privateMem,root,pre⟩ edge hit
  have step := hit.1.1.1
  have tame := hit.1.2.1
  have reads : ReadsAt e sig k y := by
    by_cases service : Schedule.roundSlot first n = 0
    · apply reads_service
      intro v active
      rw [(Kept.raise y (sig k)).root,root] at active
      exact SysTransition.ParkHandler.serviceRoot h service v active
    exact tame.2 service
  have tick : ParkRich w e sig b k y z o :=
    ⟨⟨⟨step.priv.1,hit.1.1.2,step.run,step.modelReplay privateMem,.inl step.live.uart⟩,
      trap_guard_at step reads⟩,NonRow.parkStep step hw tame.1.1 hit.2 tame.1.2 dma nic⟩
  exact ⟨step.retain privateMem,step.kept.root.trans root,pre.snoc edge tick.tick⟩

theorem readReturn (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag d x j a)
    (hw : valid w)
    (path : Span e sig (SegCheck w e sig (Schedule.roundSlot first n ≠ 0)
      (UserCopy.Bulk.slotStores true (Schedule.roundSlot first n)) j a) j a l c)
    (elapsed : j + m ≤ l)
    (res : HighCert.TrapResult NoDev w e a
      (ReadvDoneS w (Schedule.retrySp idle - 376) 0x20858a (view a)) c)
    (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    RunGuardCold.ParkReturn w e sig b u ret idle flag 2 j a m l c := by
  obtain ⟨history,secure,mx⟩ := parkSpan h hw slotStores_dma (slotStores_nic hw) path
  have st := retrySp_cases idle
  have low := readvLowFrame st res
  have high := readvHighFrame st res
  exact RunGuardCold.ParkReturn.ofEffects h.facts history elapsed
    (readvRetryReturn st h.facts.back (TrapResult.done res))
    (HighCert.TrapSecure.priorBlock secure h.facts.prior) mx
    (fun v _ => readvPreserved low high v) (fun v => .inl (readState low v))
    (readvEffects h.facts st secure res)
    (readOrigin h.facts res kc fun p hp => high p (area_highV hp))

theorem writeReturn (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag d x j a)
    (hw : valid w)
    (path : Span e sig (SegCheck w e sig (Schedule.roundSlot first n ≠ 0)
      (HighCopy.PoolLog w) j a) j a l c)
    (elapsed : j + m ≤ l)
    (res : HighCert.TrapResult NoDev w e a
      (Writev.WritevDone w (Schedule.retrySp idle - 376) 0x20858a (view a)) c)
    (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    RunGuardCold.ParkReturn w e sig b u ret idle flag 3 j a m l c := by
  obtain ⟨history,secure,mx⟩ := parkSpan h hw (fun _ _ hp => PoolLog.not_dma hp)
    (fun _ _ hp => PoolLog.not_nic hw hp) path
  have st := retrySp_cases idle
  have fr := Writev.writevKeptFrame res
  have low := writeLowFrame fr
  have boot := writeBootFrame fr
  have kb : Kept a c := res.2.2.1
  have backing : Direct.HighCert.Backing a.cpu.external c.cpu.external := res.2.2.2.2.2.1
  obtain ⟨y,out,rel,_⟩ := res.2.2.2.2.2.2
  have mem : Frame Inputs y.ram (view c).ram :=
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  have driver : Frame RunService.DriverWord a.cpu.external c.cpu.external :=
    (out.drv.mono fun _ hp => ⟨hp.range.1,hp.range.2⟩).trans (mem.mono fun _ hp => hp.input)
  have tab := out.tables.frame (mem.mono fun _ hp => FsRun.Records.input hp)
  have ch := out.chan.trans (FsRun.TableBytes.channels (mem.mono fun _ hp =>
      FsRun.Records.input (FsRun.TableBytes.records hp)))
  exact RunGuardCold.ParkReturn.ofEffects h.facts history elapsed
    (Writev.writevRetryReturn st h.facts.back res)
    (HighCert.TrapSecure.priorBlock secure h.facts.prior) mx
    (fun v _ => peerFrameOf low boot v) (fun v => .inl (readState low v))
    (parkEffectsOf h.facts secure kb backing low boot driver tab ch)
    (readOrigin h.facts res kc boot)

end Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed

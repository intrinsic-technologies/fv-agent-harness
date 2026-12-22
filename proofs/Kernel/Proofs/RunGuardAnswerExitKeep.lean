import Kernel.Proofs.RunGuardAnswerSweep
import Kernel.Proofs.FsSyscallReleaseAvoid
import Kernel.Proofs.ProcessDescriptorsAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel (KernelChecked)
open SlotModel.FaultDispatch (ExitStack CleanupStep)
open SlotModel.FaultDispatch.PrepCleanup (Tick)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.ProcessRun (OrphanEntry exitStatus)
open SlotModel.SysTransition (RestoreRoot)
open SlotModel.FsRecovery.Close (Retains UsedAt ReleaseP NoAllocationOn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y c z u d : PlatformState} {i : Fin 16} {a ret : Addr} {l j t n m : Nat}

theorem exitRestoreRoot (stack : ExitStack a) (out : OrphanEntry w e i a ret y z)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y))) d.cpu.external) :
    RestoreRoot d.cpu.external none := by
  obtain ⟨_,released,clean⟩ := out.cleanup
  have layout := clean.paging stack released.paging
  have keep := SlotModel.ProcessRun.Orphan.result_fixed z.cpu.external i (exitStatus (view y))
  have cur : memLoad d.cpu.external 0x20d1f0 32 = memLoad z.cpu.external 0x20d1f0 32 := by
    refine (mem.load (a := 0x20d1f0) (n := 32) (by direct_bounds)).trans (keep.load ?_)
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at hi
    unfold SlotModel.ProcessRun.Orphan.fixed Window
    exact ⟨fun _ => by omega,by omega⟩
  have word : memLoad d.cpu.external 0x20d010 64 = memLoad z.cpu.external 0x20d010 64 := by
    refine (mem.load (a := 0x20d010) (n := 64) (by direct_bounds)).trans (keep.load ?_)
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at hi
    unfold SlotModel.ProcessRun.Orphan.fixed Window
    exact ⟨fun _ => by omega,by omega⟩
  refine ⟨cur.trans out.slot,word.trans ?_,True.intro⟩
  rw [PrepMap.load64 _ (by decide)]
  exact layout.root.value

theorem exitKeep (ha : ExitStack a) (entry : OrphanEntry w e i a ret y z)
    (path : Span e sig (CleanupStep w e sig) l y t z)
    (scan : Span e sig (Log.Step w e sig) t z n u)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y)))
      u.cpu.external)
    (tail : Span e sig (Registry.PC.Journal.Step w e sig) n u m d)
    (fr : Frame Inputs u.cpu.external d.cpu.external)
    (hb : Booted pin w e b) (reg : RunService.Registration e sig b l y)
    (post : SlotModel.Ready w e d) (later : n < m) (keep : SlotModel.Kept z d) :
    RunService.Registration e sig b m d ∧ UserRun.Prior sig m d ∧
    UserState.Image d.cpu.external ∧ RestoreRoot d.cpu.external none ∧
    UserRun.TableFrame y d ∧ UserRun.UserMemory d.cpu.external := by
  have result := mem.trans fr
  have body := scan.map (Q := KernelChecked w e sig) fun _ _ _ _ _ h => h.1.kernel
  have pop := tail.map (Q := KernelChecked w e sig) fun _ _ _ _ _ h => h.1.kernel
  have last := body.trans pop
  exact ⟨(CleanupStep.registration path reg hb).kernel hb last,
    SlotModel.Schedule.prior_of_scan pop later,
    post.image entry.machine.image (SlotModel.ProcessRun.Orphan.final_tables result),
    exitRestoreRoot (d := d) ha entry result,
    (CleanupStep.tables path).trans (UserRun.TableFrame.block last),
    KernelChecked.memory last entry.machine.ready post keep entry.machine.memory⟩

theorem exitCommons {owner : FsRun.Owners} {Q : Check}
    (history : Registry.ChannelState (traceWith e sig b) l owner)
    (atY : traceWith e sig b l = y) (cov : CoveredPrefix e sig b l)
    (release : Span e sig Q l y j c)
    (priv : ∀ {k x f o}, Q k x f o → x.cpu.CPL = 0)
    (project : ∀ {k x f o}, Q k x f o →
      Frame (ReleaseP (UsedAt c.cpu.external)) x.cpu.external f.cpu.external ∧
      Registry.PC.skip x ∧ RunMac.BeforeStore e (raiseSignal (sig k) x))
    (kept : Retains y.cpu.external c.cpu.external)
    (unmap : Span e sig (Tick w e sig) j c t z)
    (scan : Span e sig (Log.Step w e sig) t z n u)
    (tail : Span e sig (Registry.PC.Journal.Step w e sig) n u m d)
    (rt : FsRun.RuntimeTables w d.cpu.external)
    (tables : UserRun.TableFrame b y) (frame : UserRun.TableFrame y d)
    (memory : UserRun.UserMemory d.cpu.external) (dev : Assembly.Device w e sig b m d)
    {i : Fin 16} (fix0 : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l)
    (others : ∀ q : Fin 16, q ≠ i → ∀ f : Fin 32,
      ramReadU32 c.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f) =
        ramReadU32 y.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f))
    (dead : ¬ Transport.live KernelLinkMap.pinned d i) :
    Assembly.Commons w e sig b m d := by
  have sweep : Span e sig (AnswerChannels.Pass (UsedAt c.cpu.external)) l y j c := by
    apply release.map
    intro _ _ _ _ _ h
    obtain ⟨fr,skip,_⟩ := project h
    exact ⟨.inl (fr.mono fun _ hp => .inl hp),skip,
      NoAllocationOn.ofFrame (fr.mono fun _ hp => .inr hp)⟩
  have fixed : Span e sig AnswerChannels.Fixed j c t z :=
    unmap.map fun _ _ _ _ _ step =>
      ⟨.inl (step.frame.mono fun _ hp => .inl hp),step.kept.skip,step.files⟩
  have pop : Span e sig AnswerChannels.Fixed n u m d :=
    tail.map fun _ _ _ _ _ h => ⟨.inl h.1.roles,h.2,h.1.files⟩
  have last := fixed.trans ((AnswerChannels.orphan scan).trans pop)
  have clocks := ((((release.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => priv hit).trans
    (unmap.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.kept.cleanup.priv.1)).trans
    (scan.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.1.kernel.priv.1)).trans
    (tail.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.1.kernel.priv.1))
  have fresh := AnswerChannels.channels history atY cov (.zero _ _) sweep kept last rt
  exact ⟨fresh.roles,⟨owner,fresh.channels⟩,rt.files,rt.balanced,rt.ends,tables.trans frame,
    memory,dev,ProcessDescriptors.Fixed.answerSweep fix0 history.seen atY cov
      (BlockFrame.Interior.span atY cov clocks (fun hit => hit)) (.zero _ _) sweep
      kept last rt others dead⟩

end Kernel.Proofs.Direct.RunGuardCold

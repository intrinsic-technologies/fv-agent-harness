import Kernel.Proofs.ProcessOutWritePlan
import Kernel.Proofs.ProcessFilesScalarInput
import Kernel.Proofs.RunGuardFreshWrite
import Kernel.Proofs.SysTransitionStrongPark
import Kernel.Proofs.ProcessRingsParkStep

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open SlotModel.SysTransition RunGuardCold.Fresh
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c h : PlatformState} {j num l t : Nat} {i : Fin 16} {ip : Addr}

theorem sameDescription (same : FsRun.SameChannels m n) (i : Fin 16) (d : Fin 32) (k : Fin 128) :
    slotNumber m i d = slotNumber n i d ∧ ofKind m k.val = ofKind n k.val ∧
    ofObj m k.val = ofObj n k.val := by
  have slot : slotNumber m i d = slotNumber n i d := by
    rw [FsRun.slot_read,FsRun.slot_read,FsRun.fd_low,FsRun.fd_low,same.fd]
  have bound := ofileAddr_bounds k.isLt
  have field (off : Nat) (le : off ≤ 8) :
      memLoad m (ofileAddr k.val + BitVec.ofNat 64 off) 32 =
        (ramReadU32 m (Transport.openFileAddr FsRun.lm k.val + BitVec.ofNat 64 off)).toBitVec ∧
      memLoad n (ofileAddr k.val + BitVec.ofNat 64 off) 32 =
        (ramReadU32 n (Transport.openFileAddr FsRun.lm k.val + BitVec.ofNat 64 off)).toBitVec := by
    have hi : (ofileAddr k.val + BitVec.ofNat 64 off).toNat + 4 ≤ 2^30 := by
      rw [addr_sum _ _ (by omega)]
      omega
    exact ⟨PrepMap.load32 _ hi,PrepMap.load32 _ hi⟩
  have tag : ofKind m k.val = ofKind n k.val :=
    (field 4 (by decide)).1.trans ((congrArg UInt32.toBitVec (same.kind k)).trans
      (field 4 (by decide)).2.symm)
  have obj : ofObj m k.val = ofObj n k.val :=
    (field 8 (by decide)).1.trans ((congrArg UInt32.toBitVec (same.obj k)).trans
      (field 8 (by decide)).2.symm)
  exact ⟨slot,tag,obj⟩

theorem WriteTargets.channels (old : WriteTargets m i) (same : FsRun.SameChannels m n) :
    WriteTargets n i := by
  intro d k fd kind
  obtain ⟨slot,tag,obj⟩ := sameDescription same i d k
  rw [← obj]
  exact old d k (slot.trans fd) (tag.trans kind)

theorem WriteTargets.frame (old : WriteTargets m i) (fr : Frame FsRun.TableBytes m n) :
    WriteTargets n i :=
  old.channels (FsRun.TableBytes.channels fr)

variable [Kernel.Proofs.NetworkConfig]

theorem WriteTargets.atArrived (old : WriteTargets (traceWith e sig b j).cpu.external i)
    (arrived : ProcessFiles.Arrived w e sig b j i ip num l h) : WriteTargets h.cpu.external i :=
  old.frame arrived.scalar.tables

theorem writeBody (arrived : ProcessFiles.Arrived w e sig b j i ip num l h)
    (path : Span e sig (WriteCheck w e sig (i ≠ 0)) l h t c) :
    Span e sig (Tick w e sig b) l h t c ∧
    Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (SlotModel.HighCopy.PoolLog w) w e sig) l h t c ∧
    (FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) ∧
    ProcessFiles.Update h.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,src,_,rd,_,kp,_,hm,_⟩ := arrived
  have hw := rd.world
  refine ⟨?_,path.map fun _ _ _ _ _ hit => hit.1.1.1.1,
    RunGuardCold.mxcsrSpan path (fun hit => hit.1.1.2.1.2),?_⟩
  · suffices restricted w c.cpu.external ∧ c.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧
        Span e sig (Tick w e sig b) l h t c from this.2.2
    refine path.fold (fun r y => restricted w y.cpu.external ∧
      y.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧ Span e sig (Tick w e sig b) l h r y)
      ⟨hm,kp.root.trans src.selected.root,.zero _ _⟩ ?_
    rintro r a y o ⟨mem,root,prior⟩ edge ⟨hit,_⟩
    have secure := hit.1.1.1
    have read : ReadsAt e sig r a := by
      by_cases z : i = 0
      · apply reads_service
        intro slot active
        rw [(SlotModel.Kept.raise a (sig r)).root,root,Direct.Schedule.active_slot] at active
        exact (Option.some.inj active).symm.trans z
      exact hit.1.2.2 z
    have park : ParkRich w e sig b r a y o :=
      ⟨⟨⟨secure.priv.1,hit.1.1.2,secure.run,secure.modelReplay mem,.inl secure.live.uart⟩,
        trap_guard_at secure read⟩,
        NonRow.parkStep secure hw hit.1.2.1.1 hit.2 hit.1.2.1.2
          (fun _ _ hp => PoolLog.not_dma hp) (fun _ _ hp => PoolLog.not_nic hw hp)⟩
    exact ⟨secure.retain mem,secure.kept.root.trans root,
      prior.snoc edge (.inr (.inr ⟨park.tick,CodeCheck.paired hit⟩))⟩
  exact path.fold (fun _ y => ProcessFiles.Update h.cpu.external y.cpu.external)
    ⟨fun _ _ _ _ _ => rfl,id⟩ fun _ _ _ _ old _ hit => old.trans hit.2

end Kernel.Proofs.Direct.ProcessOutside

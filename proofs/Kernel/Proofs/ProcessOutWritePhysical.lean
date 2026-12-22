import Kernel.Proofs.ProcessOutWriteRamfs
import Kernel.Proofs.ProcessOutWriteRow

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open _root_.Kernel.Proofs.Direct.ProcessOutside.Write (Keep Watched)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a c : PlatformState}
  {k : Nat} {i : Fin 16} {s ret p : Addr} {x : View} {C : Prop} {o : StepObs}

theorem Write.calls (hw : valid w) (C : Prop) (src : SlotModel.DwordCompare.Write.Source w i s ret x)
    (targets : WriteTargets x.ram i) :
    Kernel.Proofs.WriteOutside.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileCallsTameP
      w C x i s ret := by
  intro k reg
  obtain ⟨d,_,slot⟩ := reg.slot
  have lo : 4 ≤ SlotModel.DwordCompare.Write.fileIndex x k := targets d k slot reg.tag
  obtain ⟨n,v,_,path⟩ := SlotModel.RamfsWrite.Outside.run hw
    (SlotModel.RamfsWrite.Outside.scratchSafe w) C (s-64) _ lo x.ram
    (SlotModel.DwordCompare.Write.filePos x.ram k) (SlotModel.DwordCompare.Write.size x)
  exact ⟨n,v,fun _ h => path _ (SlotModel.RamfsWrite.fileStart src reg h)⟩

theorem Write.Keep.nmi (hp : Keep p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  have := hp.bounds
  rw [InterruptFrame.inside]
  omega

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem Write.Watched.nic (hw : valid w) (hp : Watched p) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  have := hp.bounds
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem Write.tick (hw : valid w)
    (check : CodeCheck (fun _ => False) (SlotModel.HighCopy.PoolLog w) w e sig
      (TameKcR C (NonRow Keep) e sig) k a c o) : WriteCheck w e sig C k a c o := by
  have secure := check.1.1.1
  have avoid := check.1.2.1.1
  refine ⟨⟨⟨check.1.1,⟨⟨fun q v mem hp => avoid q v mem ⟨.inl hp.1,hp.2⟩,
    check.1.2.1.2⟩,check.1.2.2⟩⟩,check.2⟩,Write.update ?_⟩
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame (D := Watched) secure.replays
    (fun q v mem hp => avoid q v mem (Write.Watched.offPipes.nonRow hp))
  exact fr.trans (device_frame_on secure.edge ret secure.dma (trap_bar secure)
    fun _ hp => Write.Watched.nic hw hp)

theorem Write.targetsAfter (src : SlotModel.DwordCompare.Write.Source w i s ret (view a))
    (targets : WriteTargets a.cpu.external i)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e a
      (SlotModel.DwordCompare.Write.RawPost w (view a) i s ret) c) :
    WriteTargets c.cpu.external i := by
  obtain ⟨_,_,_,_,_,_,z,post,rel,_⟩ := res
  have same : FsRun.SameChannels a.cpu.external z.ram := (post.tables src).2
  exact (targets.channels same).frame (rel.mem.mono fun _ hp =>
    Direct.HighCert.Support.inputs _ (FsRun.Records.input (FsRun.TableBytes.records hp)))

theorem writePlan : WritePlan := by
  intro w e sig a i s ret k C he hw Ci src targets ready seg kc
  obtain ⟨n,path⟩ :=
    Kernel.Proofs.WriteOutside.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.sys_writeTameP
      hw Ci src (Write.calls hw C src targets)
  have pos := SlotModel.DwordCompare.Write.ATrackTP.pos path (SlotModel.DwordCompare.Write.RawPost.not_entry src)
  have plan := followCodeK (i := k) (ATrackTP.trapCodeR (e := e) (sig := sig) path)
    (SlotModel.Trap.handler he) ready seg (.refl _) (.refl _)
    (SlotModel.HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun pause => TameKcR.pause pause fun _ hp => Write.Keep.nmi hp.1) kc
  refine ⟨n,pos,(plan.map (Q := WriteCheck w e sig C) (fun _ _ _ _ _ h =>
    Write.tick hw h)).weaken ?_⟩
  rintro _ _ ⟨⟨_,post⟩,code⟩
  exact ⟨⟨post,code⟩,Write.targetsAfter src targets post⟩

theorem scalarWrite (enter : Enter) (reply : WriteReply) (targets : WriteTargetsAtEntry) :
    WriteRow :=
  writeRow enter reply targets writePlan

end Kernel.Proofs.Direct.ProcessOutside

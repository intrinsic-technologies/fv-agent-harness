import Kernel.Proofs.ProcessFilePoolWriteRamfs
import Kernel.Proofs.ProcessOutWriteSpan
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.ProcessOutVectorMoves

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Writes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open ProcessOutside (VectorPolicy)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a c : PlatformState}
  {k : Nat} {i : Fin 16} {s ret p : Addr} {x : View} {C : Prop} {o : StepObs}

def policy : VectorPolicy where
  eligible := fun _ _ _ => True
  channels := fun _ _ => trivial
  check := fun w e sig C k a c o =>
    ProcessOutside.OutSeg w e sig C (SlotModel.HighCopy.PoolLog w) k a c o ∧
    Frame IdentityByte a.cpu.external c.cpu.external
  step := fun hit fr _ => ⟨hit,fr.mono fun _ hp => tableBytes hp.ofFileKeep⟩
  keep := fun _ => True
  frame := fun _ _ => trivial

omit [Kernel.Proofs.NetworkConfig] in
private theorem calls (hw : valid w) (C : Prop) (src : SlotModel.DwordCompare.Write.Source w i s ret x) :
    Kernel.Proofs.FilePoolWrites.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileCallsTameP
      w C x i s ret := by
  intro k reg
  obtain ⟨n,v,_,path⟩ := SlotModel.RamfsWrite.PoolIdentity.run hw
    (scratch w) C (s-64) (SlotModel.DwordCompare.Write.fileIndex x k) x.ram
    (SlotModel.DwordCompare.Write.filePos x.ram k) (SlotModel.DwordCompare.Write.size x)
  exact ⟨n,v,fun _ h => path _ (SlotModel.RamfsWrite.fileStart src reg h)⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem Keep.nmi (hp : Keep p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  have := hp.bounds
  rw [InterruptFrame.inside]
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem identityNic (hw : valid w) (hp : IdentityByte p) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  have := hp.bounds
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

private theorem tick (hw : valid w)
    (check : CodeCheck (fun _ => False) (SlotModel.HighCopy.PoolLog w) w e sig
      (TameKcR C (NonRow Keep) e sig) k a c o) : policy.check w e sig C k a c o := by
  have secure := check.1.1.1
  have avoid := check.1.2.1.1
  refine ⟨⟨⟨check.1.1,⟨⟨fun q v mem hp => avoid q v mem ⟨.inl hp.1,hp.2⟩,
    check.1.2.1.2⟩,check.1.2.2⟩⟩,check.2⟩,?_⟩
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame (D := IdentityByte) secure.replays
    (fun q v mem hp => avoid q v mem (offPipes.nonRow hp))
  exact fr.trans (device_frame_on secure.edge ret secure.dma (trap_bar secure)
    fun _ hp => identityNic hw hp)

theorem scalar : policy.Scalar := by
  intro w e sig a i s ret k C he hw Ci src _ ready seg kc
  obtain ⟨n,path⟩ :=
    Kernel.Proofs.FilePoolWrites.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.sys_writeTameP
      hw Ci src (calls hw C src)
  have pos := SlotModel.DwordCompare.Write.ATrackTP.pos path (SlotModel.DwordCompare.Write.RawPost.not_entry src)
  have plan := followCodeK (i := k) (ATrackTP.trapCodeR (e := e) (sig := sig) path)
    (SlotModel.Trap.handler he) ready seg (.refl _) (.refl _)
    (SlotModel.HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun pause => TameKcR.pause pause fun _ hp => Keep.nmi hp.1) kc
  refine ⟨n,pos,⟨(plan.map (Q := policy.check w e sig C) (fun _ _ _ _ _ h =>
    tick hw h)).weaken ?_⟩⟩
  rintro _ _ ⟨⟨_,post⟩,code⟩
  exact ⟨⟨post,code⟩,id⟩

theorem vector : policy.Vector :=
  SlotModel.VectorIO.Writev.Outside.replay scalar

end Kernel.Proofs.Direct.ProcessFilePool.Writes

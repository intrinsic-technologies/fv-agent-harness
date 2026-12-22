import Kernel.Proofs.ProcessOutWriteNoFileBody

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a c : PlatformState}
  {k : Nat} {C : Prop} {o : StepObs}

theorem NoFile.nmi {p : Addr} (hp : NoFile.Keep p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  have := NoFile.bounds hp
  rw [InterruptFrame.inside]
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem NoFile.tick (hw : valid w)
    (check : CodeCheck (fun _ => False) (fun _ _ => False) w e sig
      (TameKcR C (NonRow NoFile.Keep) e sig) k a c o) : NoFileCheck w e sig C k a c o := by
  have secure := check.1.1.1
  have avoid := check.1.2.1.1
  have fields : Frame FsRun.Metadata a.cpu.external c.cpu.external := by
    obtain ⟨_,ret,fr⟩ := RunService.cpu_frame (D := FsRun.Metadata) secure.replays
      (fun q v mem hp => avoid q v mem (NoFile.offPipes.nonRow hp))
    refine fr.trans (device_frame_on secure.edge ret secure.dma (trap_bar secure) ?_)
    intro p hp
    have := NoFile.bounds (.inr hp)
    unfold NicMemory
    rw [nic_addr hw]
    change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
      (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
    omega
  have watched : Frame Write.Watched a.cpu.external c.cpu.external :=
    fields.mono fun _ hp => .inr ⟨hp.bounds.1,by have := hp.bounds; omega⟩
  refine ⟨⟨?_,Write.update watched⟩,secure.priv.1,fields,NoFile.pool hw secure⟩
  exact ⟨⟨⟨NoFile.widen secure,check.1.1.2⟩,⟨⟨fun q v mem hp => avoid q v mem ⟨.inl hp.1,hp.2⟩,
      check.1.2.1.2⟩,check.1.2.2⟩⟩,check.2⟩

theorem noFilePlan : NoFilePlan := by
  intro w e sig a i s ret k C he hw Ci src eligible ready seg kc
  rcases Kernel.Proofs.WriteNoFile.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.chooseP
    (C := C) hw Ci src.toInput src.tables with ⟨n,low⟩ | ⟨d,reg,_⟩
  · have path := low.weaken (R := SlotModel.DwordCompare.Write.RawPost w (view a) i s ret)
      fun _ h => .inl h
    have pos := SlotModel.DwordCompare.Write.ATrackTP.pos path
      (SlotModel.DwordCompare.Write.RawPost.not_entry src)
    have plan := followCodeK (i := k) (ATrackTP.trapCodeR (e := e) (sig := sig) path)
      (SlotModel.Trap.handler he) ready seg (.refl _) (.refl _)
      (fun _ _ (h : False) => h.elim) Direct.HighCert.Policy.none trivial
      (fun pause => TameKcR.pause pause fun _ hp => NoFile.nmi hp.1) kc
    refine ⟨n,pos,(plan.map (Q := NoFileCheck w e sig C) (fun _ _ _ _ _ h =>
      NoFile.tick hw h)).weaken ?_⟩
    rintro _ _ ⟨⟨_,post⟩,code⟩
    refine ⟨⟨post,code⟩,?_⟩
    obtain ⟨z,out,rel,_⟩ := post.2.2.2.2.2.2
    exact (eligible.channels (out.tables src).2).frame (rel.mem.mono fun _ hp =>
      Direct.HighCert.Support.inputs _ (FsRun.Records.input (FsRun.TableBytes.records hp)))
  obtain ⟨f,arg,slot⟩ := reg.slot
  exact (eligible f d arg slot reg.tag).elim

end Kernel.Proofs.Direct.ProcessOutside

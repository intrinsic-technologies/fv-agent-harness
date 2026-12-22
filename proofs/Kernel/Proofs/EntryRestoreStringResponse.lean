import Kernel.Proofs.EntryRestoreStringFlow
import Kernel.Proofs.EntryRestoreStringStart
import Kernel.Proofs.EntryRestoreStringTrigger
import Kernel.Proofs.RamfsScheduled
import Kernel.Proofs.BootContinuationGuarded
import Kernel.Proofs.BootContinuationHighTrace
import Kernel.Proofs.BootContinuationNicCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k i : Nat}

theorem beforeBar (cur : RunMac.Cursor w e sig b i a) (he : EnvValid c6iMetalLayout e)
    (h : NicExec.Start w e a) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 13 i a (fun j c =>
      StringStep a c ∧ RunMac.Cursor w e sig b j c ∧ NicExec.BeforeBar w e a c) := by
  have cert := LoaderBoundary.Direction.Checked.NicExec.prologue (x := view a) h.pc h.sp h.fresh
  apply (guarded (sig := sig) (i := i) he h.live cert.direction).history.weaken
  rintro j c ⟨path,_,step,live,y,⟨pc,setup,fr⟩,mt,stable⟩
  have cpu := path.map (Q := NicExec.Guarded w e sig) fun _ _ _ _ _ g => g.1
  have quiet := cpu.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ g => g.1
  obtain ⟨cold,_⟩ := NicExec.coldThrough quiet h.cold
  have frame : Frame (fun p => Resume.StableByte w p ∧ NicExec.OffSetup p)
      a.cpu.external c.cpu.external :=
    (fr.mono fun _ hp => hp.2).trans (stable.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area a.cpu.external c.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable h.live.cpu.world (Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold NicExec.OffSetup Window
    omega
  exact ⟨step,cur.prologue h.live.cpu.world h.cold cpu,
    ⟨live,(NicExec.cr3Through quiet).trans h.root,h.boot.frame tables,h.slots.frame tables,
      .cold cold,NicExec.dmaThrough quiet h.cold.dma h.backed⟩,cold,mt.pc.trans pc,
    setup.transfer mt.regs mt.mem,frame⟩

theorem response (h : Ramfs.Returned w e sig b k i a) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (PC.protect (BootPair.Paired w e sig (NicExec.InitCheck w e sig))) 15 i a
      (fun j c => StringStep a c ∧ RunGuardCold.Response w e sig b i a j c ∧
        Ramfs.Ready w c.cpu.external) := by
  have prior : k ≤ i := Nat.le_trans (Nat.le_add_right _ _) h.lower
  have pre := BootPair.BeforeRoles.ramfs hb h.paging.1 h.afterAt.base h.ret h.out.rows
  obtain ⟨l,lo,hi,session⟩ :=
    ColdGuard.Session.ofCold hb h.afterAt.base h.ret.paging prior h.out.clock
  have call := beforeBar (h.afterAt.mac hb) hb.2.1 (h.start hb)
  refine (call.history.map (Q := PC.protect (BootPair.Paired w e sig (NicExec.InitCheck w e sig)))
    fun _ _ _ _ _ q => ⟨⟨.inl q.1,q.1.modelReplay⟩,q.2⟩).bind (m := 2) ?_
  rintro r d ⟨path,_,step,cur,before⟩
  have send := cur.responsePlan hb.2.1 before.ready (.cold before.cold) before.pc before.setup.base
  have writes := barPlan send before.ready.cpu.free
    (fun eq => NicBar.ip208cbe.notExec (before.pc.symm.trans eq))
  apply (writes.history.map (Q := PC.protect (BootPair.Paired w e sig (NicExec.InitCheck w e sig)))
    fun _ _ _ _ _ q => ⟨⟨.inr q.1,q.1.modelReplay⟩,q.2⟩).weaken
  rintro j c ⟨device,_,preserved,after,prog,addr⟩
  have out := before.programmed prog addr
  have cpu := path.map (Q := NicExec.Guarded w e sig) fun _ _ _ _ _ g => g.1
  have bars := device.map (Q := NicBar.Checked w e sig) fun _ _ _ _ _ g => g.1
  obtain ⟨cov,atR,_⟩ := cpu.traced h.afterAt.reached.actual h.afterAt.reached.covered
  refine ⟨step.trans preserved,?_,h.ready.response hb.1 out⟩
  exact ⟨after,.ofParts h.afterAt.base h.ret.pc cpu bars,
    ⟨out,pre.frame hb.1 out.frame,r,d,cpu,before,bars⟩,
    l,lo,hi,session.response out,r,d,cpu,before,bars,
    (session.beforeBar before).barTrace hb.1 bars atR cov⟩

end Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep

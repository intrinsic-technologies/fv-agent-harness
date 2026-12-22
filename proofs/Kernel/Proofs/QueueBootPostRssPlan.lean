import Kernel.Proofs.QueueBootPostRssFill
import Kernel.Proofs.NicBarControlPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Ena Kernel.Proofs.Registry
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {b x y : PlatformState} {o : StepObs}

namespace Rx

open FlowCert

theorem controlBeforeBothCq {R : View → Prop} (he : EnvValid c6iMetalLayout e) (h : Ready w e x)
    (prep : RunService.Preparing e sig b i x) (pc : x.cpu.RIP = 0x20913c)
    (count : tail x.cpu.external 0) (events : EventState 0 false x)
    (prog : PC.GuardPath 548 (view x) R) (hb : Booted pin w e b)
    (src : EgressRun.BootCq e sig b i x) :
    Resume.PlanCost e sig (PC.protect (FlowCert.Guarded w e sig)) 548 i x
      (fun j y => ((∃ u, R u ∧ Matches u (view y)) ∧
        Prepared w e sig b i x j y ∧ y.cpu.GPR[15] = 0x1607000 ∧
        ControlRun 0 false e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) ∧
        EgressRun.BootCq e sig b j y) := by
  have initial : Idle x := ⟨prep.dma,prep.empty,prep.enabled,prep.idle,prep.programmed⟩
  have cert := cqFill (x := view x) pc count h.dmaBacked
  have run := Cq.followCqBoth (i := i) (sig := sig) (stage w) he h.toReady initial
    h.dmaBacked cert prog
  apply (run.history.map (Q := PC.protect (FlowCert.Guarded w e sig))
    (fun _ _ _ _ _ chk => ⟨chk.1.1.1,chk.2⟩)).weaken
  rintro j y ⟨cqs,_,out,live,post,back,z,⟨done,r15⟩,mt,mem⟩
  have ring : EgressRun.BootCq e sig b j y := by
    apply src.through hb cqs
    intro l a c r dma chk
    refine ⟨?_,chk.1.2 dma⟩
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [chk.1.1.2.1]
    rfl
  have full := cqs.map (Q := ControlChecked w e sig) (fun _ _ _ _ _ chk => chk.1.1)
  have path := full.map (Q := FlowCert.Guarded w e sig) (fun _ _ _ _ _ chk => chk.1)
  have history := events.through (full.map fun _ _ _ _ _ chk => chk.2)
  have idle : Idle y := post
  have traced : Span e sig (FlowCert.Tracked w e sig) i x j y :=
    path.map fun _ _ _ _ _ chk => chk.1
  obtain ⟨sched,root⟩ := scheduled prep.toScheduled traced
  have tables : Frame BootPT.area x.cpu.external y.cpu.external := by
    refine Frame.trans (done.frame.mono ?_) (mt.mem.mono fun _ hp => Direct.Inputs.tables hp)
    intro p hp
    unfold BootPT.area at hp
    change (¬ (0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000)) ∧ ¬ Window 0x62a9ea 2 p
    unfold Window
    omega
  have ready : Ready w e y :=
    ⟨live,root.trans h.root,h.boot.frame tables,h.slots.frame tables,
      h.backed.through h.cpu.world traced (fun _ _ _ _ chk => chk.live),back⟩
  have cq : Frame RunService.CqPage x.cpu.external y.cpu.external := by
    refine Frame.trans (done.frame.mono ?_) (mem.mono ?_)
    · intro p hp
      unfold RunService.CqPage Window at hp
      change (¬ (0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000)) ∧ ¬ Window 0x62a9ea 2 p
      unfold Window
      omega
    · intro p hp
      right
      unfold RunService.CqPage Window at hp
      unfold Window
      omega
  have rring : Frame RxRing z.ram y.cpu.external := by
    apply mem.mono
    intro p hp
    right
    change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at hp
    unfold Window
    omega
  have regs : y.cpu.GPR = z.regs := mt.regs
  refine ⟨⟨out,?_,(by rw [regs]; exact r15),history⟩,ring⟩
  refine ⟨ready,⟨sched,idle.enabled,idle.empty,prep.zero.frame cq,idle.programmed,idle.idle⟩,
    mt.pc.trans done.pc,?_,?_,?_,done.entries.frame rring,?_,path⟩
  · rw [regs]; exact done.word
  · exact (mt.mem.load (n := 16) tailInput).trans done.count
  · rw [regs]; exact done.keep
  · exact (done.frame.mono fun _ hp =>
      ⟨fun inside => hp.2.1 (.inl inside.dma),hp.2.2⟩).trans
      (mem.mono fun _ hp => .inl hp.1)

end Rx

end Kernel.Proofs.Direct.NicBar

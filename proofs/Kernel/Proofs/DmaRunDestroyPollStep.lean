import Kernel.Proofs.SysCallAdminXPoll
import Kernel.Proofs.AssemblyAdminCut
import Kernel.Proofs.DmaRunOrder

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j h r : Nat} {c : DestroyCommand} {live : List RxCompletion}

theorem Bell.destroyPoll (run : Bell w e sig 0x209e16 Reg.aqDb 0 i x j y)
    (cut : NetRun.DenialVisit.AdminCut w e sig b c r live i x)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (c.index + 1))
    (data : NetRun.Destroy.Bytes c x.cpu.external) (clear : Marker c.index x.cpu.external) :
    Polling c.index y := by
  have empty := cut.idle.empty
  rw [cut.active.scheduled.actual] at empty
  exact run.poll cut.active.scheduled.dma tail empty cut.pending data clear
    (.idle empty cut.active.programmed cut.active.rxReady.toProgrammed cut.active.rxReady.cqId)

omit [Kernel.Proofs.NetworkConfig] in
theorem acceptedWord {m n : Ram} {a d : Addr}
    (same : memLoad m a 64 = memLoad n d 64) (ok : NicAdmin.Accepted m a h) :
    NicAdmin.Accepted n d h := by
  have part (off len : Nat) (bound : off*8+len ≤ 64) (size : len % 8 = 0) :
      memLoad n (d + bump off) len = memLoad m (a + bump off) len := by
    have hx := X86Proofs.Refine.extractLsb'_memLoad m a (n := 64) (off*8) len
      (by omega) size bound
    have hy := X86Proofs.Refine.extractLsb'_memLoad n d (n := 64) (off*8) len
      (by omega) size bound
    rw [same] at hx
    rw [show off*8/8 = off by omega] at hx hy
    exact hy.symm.trans hx
  have id := part 0 16 (by decide) (by decide)
  change memLoad n (d+0#64) 16 = memLoad m (a+0#64) 16 at id
  rw [BitVec.add_zero,BitVec.add_zero] at id
  exact ⟨id.trans ok.ident,(part 2 8 (by decide) (by decide)).trans ok.status,
    (part 3 8 (by decide) (by decide)).trans ok.flags,
    (part 4 16 (by decide) (by decide)).trans ok.extended⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Polling.acceptedThrough (p : Polling h x)
    (ok : NicAdmin.Accepted x.cpu.external (bump (NicAdmin.slot h)) h)
    (rest : Span e sig (AcqCheck e sig) i x j y) :
    y.nic.dev.adminHead = h+1 ∧ y.nic.dev.ctrl.failed = false ∧
      y.nic.dev.ctrl.adminTail = none := by
  obtain ⟨head,clean,empty⟩ := p.accepted ok
  have same := (acq_through p.dma empty rest p.ready).1
  exact ⟨(congrArg Ena.Device.adminHead same).trans head,
    (congrArg (fun d => d.ctrl.failed) same).trans clean,
    (congrArg (fun d => d.ctrl.adminTail) same).trans empty⟩

end Kernel.Proofs.Direct.DmaRun

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j : Nat} {o : StepObs}

theorem PollTick.acq (hit : PollTick w e sig i b c o) : DmaRun.AcqCheck e sig i b c o := by
  rcases hit with leaf | ⟨pause,_⟩ | ⟨pc,op,t,_⟩
  · exact .kernel leaf.1.1.kernel
  · exact .kernel (w := w) (.inl pause.slot)
  · obtain ⟨_,_,svc⟩ := t.bus
    refine ⟨svc.quiet.2.2,RunService.cpu_frame t.replays ?_⟩
    intro p v mem
    rw [t.stores] at mem
    contradiction

theorem acqSpan (path : Span e sig (PollTick w e sig) i b j c) :
    Span e sig (DmaRun.AcqCheck e sig) i b j c :=
  path.map fun _ _ _ _ _ hit => hit.acq

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X

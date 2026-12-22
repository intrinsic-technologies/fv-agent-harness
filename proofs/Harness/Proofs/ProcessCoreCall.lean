import Harness.Proofs.ProcessCorePosition
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessLaunchVisit
import Kernel.Proofs.ProcessSwitchCallClear

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false
namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution Kernel.Spec.Platform Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Gate JobChannel.CoreTransfer
open _root_.JobChannel.Harness (Pipe)
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct (pin_eq_pinned)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)
variable {r : KernelRun} {k n i j : Nat} {s t origin : CPU} {d : Pipe}
  {a : BitVec 64} {pre b : Bytes}

private theorem single_zero {f : BitVec 64} {bit : Nat} (h : f.getLsbD bit = false) :
    f.extractLsb' bit 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain rfl : j = 0 := by omega
  simp [h]

private theorem returned_flags (f : BitVec 64) :
    Prelude.RFLAGS.TrapFlagClear (returnFlags (savedFlags f)) ∧
    Prelude.RFLAGS.ResumeFlagClear (returnFlags (savedFlags f)) := by
  refine ⟨⟨single_zero ?_⟩,⟨single_zero ?_⟩⟩
  · simp only [returnFlags,savedFlags,BitVec.getLsbD_or,BitVec.getLsbD_and]
    change ((((_ && false) || false) && true) || false) = false
    simp
  · simp only [returnFlags,BitVec.getLsbD_or,BitVec.getLsbD_and]
    change ((_ && false) || false) = false
    simp

private theorem first_flags {f : BitVec 64} (mask : f &&& 0x3f7fd5 = 0) :
    Prelude.RFLAGS.TrapFlagClear f ∧ Prelude.RFLAGS.ResumeFlagClear f := by
  have zero (i : Nat) (h : (0x3f7fd5 : BitVec 64).getLsbD i = true) : f.getLsbD i = false := by
    have eq := congrArg (fun v : BitVec 64 => v.getLsbD i) mask
    simp only [BitVec.getLsbD_and,h,Bool.and_true] at eq
    exact eq.trans BitVec.getLsbD_zero
  exact ⟨⟨single_zero (zero 8 rfl)⟩,⟨single_zero (zero 16 rfl)⟩⟩

theorem Position.first (visits : Kernel.Proofs.Direct.ProcessLaunch.FreshVisits)
    (trace : Scheduled r k n) (hi : i ≤ n) (visit : FirstVisit r.state 2 (k+i))
    (aligned : Aligned (fun _ => true) (r.state (k+i)) s) :
    Silent r k 0 i ∧ Position r k n i s := by
  have fetch := Kernel.Proofs.Direct.ProcessLaunch.firstVisitClear visits (boot_fixed r)
    trace.first trace.covered 2 (by decide) (k+i) (by omega) visit
  have launch := trace.view.launch.initial 2 (by decide) (k+i) (by omega) visit
  obtain ⟨tf,rf⟩ := first_flags launch.1.flags
  have live : Aligned (LiveFlags s) (r.state (k+i)) s :=
    { aligned with flags := fun i _ => aligned.flags i rfl }
  obtain ⟨idle,z⟩ := Boundary.first hi visit live
  exact ⟨idle,z,fetch.1,fetch.2.1,tf,rf,fetch.2.2⟩

private theorem after_call {x : PlatformState} {known : Nat → Bool}
    (h : Aligned known x t) (dead : Compiled.incoming t.RIP = 0) :
    Aligned (LiveFlags t) x t := by
  refine ⟨h.ip,h.regs,?_,h.mem,h.xmm,h.mxcsr⟩
  intro i hi
  rw [LiveFlags,dead] at hi
  exact Bool.noConfusion ((show (0#64).getLsbD i = false from BitVec.getLsbD_zero).symm.trans hi)

theorem Position.returned (p : Position r k n i s) (trace : Scheduled r k n)
    (req : Request origin d a s pre b)
    (sp : Window.Span Slot2.pages a.toNat (pre.length + b.length))
    (sep : d.writes = false → Virtual.Separate origin a (pre.length + b.length))
    (call : Call large r.state 2 (k+i))
    (ep : ProcessView.Endpoint r.state 2 (k+i) (Pipes.index d) d.writes)
    (hi : j ≤ n) (visit : ProcessView.Next r.state 2 (k+i) (k+j))
    (pc : (r.state (k+i+1)).cpu.GPR[1] = (r.state (k+i)).cpu.RIP + 2) :
    ∃ t xs, Core.Contact (Pipes.processTape r k) i j d xs ∧
      Core.Return d s t (r.state (k+j)).cpu.GPR[0] xs ∧ Position r k n j t := by
  have callPin : Call Kernel.Proofs.Direct.pin r.state 2 (k+i) := by
    rw [pin_eq_pinned]
    exact call
  have fetch := Kernel.Proofs.Direct.ProcessSwitch.callClear (boot_fixed r)
    (trace.covered.mono (show k+j ≤ k+n by omega)) visit callPin
  have num := (p.matched.scalar_call req).1
  have regs := (scalar_resume (d := d) trace.kernel trace.covered trace.view hi call visit num).1
  have flags := returned_flags (r.state (k+i)).cpu.RFLAGS
  rw [← regs.flags] at flags
  obtain ⟨t,xs,contact,ret,aligned⟩ :=
    returning trace.kernel trace.first trace.covered trace.view p.matched req sp sep call ep hi visit pc
  have live : Compiled.incoming t.RIP = 0 := by
    rw [←aligned.ip,regs.ip,pc,p.matched.ip,req.trap.here.ip]
    unfold sysOff
    split <;> kernel_rfl
  have hist := p.before.advance visit (by rw [num]; unfold scalar; split <;> simp)
  have next := after_call aligned live
  exact ⟨t,xs,contact,ret,⟨hi,visit.stop,hist,next⟩,fetch.1,fetch.2.1,flags.1,flags.2,fetch.2.2⟩

end JobChannel.HTTPS.Agent.ProcessCore

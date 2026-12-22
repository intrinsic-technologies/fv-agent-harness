import Kernel.Proofs.ResumeEvents
import Kernel.Proofs.RunConclusions

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
variable {i : Nat} {b c d b₀ : PlatformState}
variable {w : InitialWorld} {o r : StepObs} {I : Invariant}

def Delivered (b d : PlatformState) : Prop :=
  b.cpu.Event_Blocked.NMI_BLOCKED = false ∧ d.cpu.Event_Blocked.NMI_BLOCKED = true

def StableByte (w : InitialWorld) (p : Addr) : Prop :=
  ¬ NmiFrameBytes awsInterruptProfile p ∧ ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p

omit [Kernel.Proofs.NetworkConfig] in
theorem stable_frame {m m' : Ram}
    (save : Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p) b.cpu.external m)
    (service : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m d.cpu.external)
    (restore : Frame (fun _ => True) d.cpu.external m')
    (service' : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m' c.cpu.external) :
    Frame (StableByte w) b.cpu.external c.cpu.external :=
  (save.mono (fun _ hp => hp.1)).trans
    ((service.mono (fun _ hp => hp.2)).trans
      ((restore.mono (fun _ _ => trivial)).trans (service'.mono (fun _ hp => hp.2))))

structure Delivery (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d : PlatformState) (o : StepObs) : Prop where
  quiet : CpuNicQuiet o
  uart : o.uartWrites = []
  reads : CpuNoMmioReads w e (raiseSignal (sig i) b)
  stores : ((storesAt e (raiseSignal (sig i) b)).map Prod.fst).Perm
    (nmiFrameAddresses awsInterruptProfile)
  rsp : regRsp d.cpu = BitVec.ofNat 64
    (awsInterruptProfile.nmiStack.base.toNat + awsInterruptProfile.nmiStack.size - 40)
  rip : d.cpu.RIP = KernelLinkMap.pinned.nmiIretqPc
  saved : NmiSavedFrameAt awsInterruptProfile b.cpu d.cpu.external

structure Restoration (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d c : PlatformState) (r : StepObs) : Prop where
  stores : storesAt e (raiseSignal (sig (i+1)) d) = []
  quiet : CpuNicQuiet r
  uart : r.uartWrites = []
  reads : CpuNoMmioReads w e (raiseSignal (sig (i+1)) d)
  unblocked : c.cpu.Event_Blocked.NMI_BLOCKED = false
  resumes : ResumesAs b.cpu c.cpu
  tail : ramReadU32 c.cpu.external (w.nicMmioBase + BitVec.ofNat 64 Ena.Reg.acqTail) = 0
  frame : Frame (StableByte w) b.cpu.external c.cpu.external

structure RoundTrip (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d c : PlatformState) (o r : StepObs) : Prop where
  enter : Edge e sig i b d o
  block : Delivered b d
  delivery : Delivery w e sig i b d o
  leave : Edge e sig (i+1) d c r
  restore : Restoration w e sig i b d c r

omit [Kernel.Proofs.NetworkConfig] in
theorem RoundTrip.detour (h : RoundTrip w e sig i b d c o r)
    (p : P i b d o) (q : P (i+1) d c r) : Detour e sig P i b (i+2) c :=
  .two h.enter p h.leave q

omit [Kernel.Proofs.NetworkConfig] in
theorem RoundTrip.actual (h : RoundTrip w e sig i b d c o r)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) :
    CoveredPrefix e sig b₀ (i+2) ∧ Kernel.Proofs.Checked.NmiDeliveredAt e sig b₀ i ∧
    traceWith e sig b₀ (i+1) = d ∧ traceWith e sig b₀ (i+2) = c ∧
    obsWith e sig b₀ i = o ∧ obsWith e sig b₀ (i+1) = r := by
  obtain ⟨cv,atD,obs⟩ := h.enter.actual atI cov
  obtain ⟨cv',atC,obs'⟩ := h.leave.actual atD cv
  refine ⟨cv',?_,atD,atC,obs,obs'⟩
  unfold Kernel.Proofs.Checked.NmiDeliveredAt
  rw [atI,atD]
  exact h.block

omit [Kernel.Proofs.NetworkConfig] in
theorem RoundTrip.noNested (h : RoundTrip w e sig i b d c o r) :
    ¬ Eligible sig (i+1) d ∧ ¬ Delivered d c :=
  ⟨blocked h.block.2,fun nested => Bool.noConfusion (h.block.2.symm.trans nested.1)⟩

structure Boundary (I : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (i : Nat) (b : PlatformState) : Prop where
  boot : Booted pin w e b₀
  covered : CoveredPrefix e sig b₀ i
  atIndex : traceWith e sig b₀ i = b
  inv : I w e sig b₀ i b
  intact : Intact w b₀ b
  cfg : b.nic.cfg = b₀.nic.cfg

theorem Boundary.of_run (run : InductiveRun I) (hb : Booted pin w e b₀)
    (cov : CoveredPrefix e sig b₀ i) : Boundary I w e sig b₀ i (traceWith e sig b₀ i) := by
  obtain ⟨inv,intact,cfg⟩ := run.atBoundary hb cov
  exact ⟨hb,cov,rfl,inv,intact,cfg⟩

theorem Boundary.next (h : Boundary I w e sig b₀ i b) (run : InductiveRun I)
    (edge : Edge e sig i b d o) : Boundary I w e sig b₀ (i+1) d := by
  obtain ⟨cov,atD,_⟩ := edge.actual h.atIndex h.covered
  exact atD ▸ Boundary.of_run run h.boot cov

def LocalReturns (I : Invariant) : Prop :=
  ∀ {w e sig b₀ i b d o}, Boundary I w e sig b₀ i b → Edge e sig i b d o → Delivered b d →
    ∃ c r, RoundTrip w e sig i b d c o r

end Kernel.Proofs.Direct.Resume

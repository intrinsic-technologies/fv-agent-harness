import Kernel.Proofs.RunGuardPhysicalTeardownRetire
import Kernel.Proofs.RunServiceCpuDma
import Kernel.Proofs.DmaRunPollInputs
import Kernel.Proofs.EgressRunFlight
import Kernel.Proofs.RunServiceTrigger
import Kernel.Proofs.NetRunDestroyTrace
import Kernel.Proofs.EgressRunRegisterKernel
import Kernel.Proofs.EgressRunRegisterStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun RunService
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j h r p : Nat} {o : StepObs}
  {f : ByteArray} {live : List RxCompletion}

variable {A B : Prop} {l : Nat}

structure SetupStep (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  priv : x.cpu.CPL = 0
  empty : o.mmioWrites = []
  register : RegisterStep e sig k x y o
  rx : x.nic.dev.ctrl.adminTail = none → Preserves e sig k x y o
  source : ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧
    Frame Source x.cpu.external m

omit [Kernel.Proofs.NetworkConfig] in
theorem SetupStep.ofCpu (priv : x.cpu.CPL = 0) (empty : o.mmioWrites = [])
    (cpu : CpuDma e sig k x) (reg : RegisterStep e sig k x y o) : SetupStep e sig k x y o := by
  obtain ⟨m,ret,fr⟩ := cpu
  exact ⟨priv,empty,reg,fun _ => CpuDma.preserves ⟨m,ret,fr⟩ empty reg,m,ret,
    fr.mono fun _ hp => DmaRun.input_dma _ hp.1⟩

theorem SetupStep.kernel (s : SlotModel.KernelChecked w e sig k x y o) :
    SetupStep e sig k x y o :=
  .ofCpu s.priv.1 s.live.quiet.2.2 (.kernel s) (.kernel s)

theorem Track.setup (old : Track A w e sig b j p f k x)
    (hb : Booted pin w e b) (idle : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) k)
    (edge : Edge e sig k x y o) (s : SetupStep e sig k x y o) :
    Track A w e sig b j p f (k+1) y := by
  have empty : x.nic.dev.ctrl.adminTail = none := by rw [← old.actual]; exact idle.empty
  refine (old.retire (B := A) hb edge (s.rx empty) (Passive.empty s.empty).noTx s.source ?_).1
  intro m _ ev i
  exact old.phase.view (prepared_passive i (by rw [ev]; exact .empty s.empty)
    (by rw [← old.actual]; exact idle.history.read) (by rw [← old.actual]; exact idle.empty))

theorem Track.through (old : Track A w e sig b j p f k x)
    (hb : Booted pin w e b) (idle : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) k)
    (path : Span e sig (SetupStep e sig) k x l y) :
    Track A w e sig b j p f l y ∧ DmaRun.Idle (traceWith e sig b) (obsWith e sig b) l ∧
    DmaRun.adminView y.nic.dev = DmaRun.adminView x.nic.dev := by
  refine path.fold (fun u z => Track A w e sig b j p f u z ∧
    DmaRun.Idle (traceWith e sig b) (obsWith e sig b) u ∧
    DmaRun.adminView z.nic.dev = DmaRun.adminView x.nic.dev) ⟨old,idle,rfl⟩ ?_
  rintro u v z obs ⟨pre,hist,prev⟩ edge check
  have tick : Span e sig DmaRun.KernelData u v (u+1) z := by
    refine .snoc (.zero _ _) edge ⟨check.priv,?_⟩
    rw [check.empty]
    intro _ mem
    contradiction
  obtain ⟨next,eq⟩ := hist.through hb pre.actual pre.covered tick
  exact ⟨pre.setup hb hist edge check,next,eq.trans prev⟩

open Direct.NetRun.Destroy (Pending)
variable {cmd : DestroyCommand}

theorem Track.issue (old : Track A w e sig b j p f k x) (hb : Booted pin w e b)
    (idle : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) k)
    (pending : Pending cmd (DmaRun.post x.nic.dev cmd))
    (data : Direct.NetRun.Destroy.Bytes cmd x.cpu.external)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (cmd.index+1))
    (edge : Edge e sig k x y o)
    (slot : NicBar.SlotRetirement w e sig 0x209e16 Reg.aqDb 0 k x y o) :
    Track True w e sig b j p f (k+1) y := by
  have hit : Reg.aqDb ∈ triggers := by decide
  have ev : o.mmioWrites = [DmaRun.bell cmd] := by
    rw [slot.trigger hit,tail]
    cases cmd <;> rfl
  have silent : Tx.txDoorbellWrites o = [] := by
    rw [Tx.txDoorbellWrites,ev]
    cases cmd <;> rfl
  have reg := RegisterStep.slot slot hit (by decide)
  have bound : Reg.aqDb + 4 ≤ 0x2000 := by decide
  have fr := Direct.NetRun.bar_preserves (m := x.cpu.external) bound
    ((NicBar.Source.reg 0).value (view x))
  obtain ⟨_,active⟩ := old.receiver
  have empty : x.nic.dev.ctrl.adminTail = none := by rw [← old.actual]; exact idle.empty
  have store := slot.ram
  rw [tail] at store
  have safe := active.scheduled.teardown edge cmd store empty pending.head
    (pending.owed active.scheduled.dma data)
  refine (old.retire (B := True) hb edge safe silent
    ⟨_,slot.ram,fr.mono fun _ hp => hp.1⟩ ?_).1
  intro m ret events i
  have dma : x.nic.cfg.dma = c6iMetalLayout.nicDma := by
    have nic : (steppedWith e sig b k).nic = x.nic := (raised_fields _ _).1.trans
      (congrArg PlatformState.nic old.actual)
    rw [← nic]
    exact (DmaRun.config hb sig k).1
  obtain ⟨_,hc,config⟩ := reg.2
  rw [Option.some.inj (hc.symm.trans ret)] at config
  have regs : NicBar.AdminRegs x.nic.cfg m := NicBar.AdminRegs.keep old.reg config
  refine old.phase.bell i dma regs (by rw [← old.actual]; exact idle.history.read)
    empty (events.trans ev) pending ?_ active.tx (old.openAQ hb)
  rw [Option.some.inj (ret.symm.trans slot.ram)]
  exact data.frame fr

def Before (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop :=
  DmaRun.Idle (traceWith e sig b) (obsWith e sig b) k ∧
    ∃ j p f, Track False w e sig b j p f k x

theorem Before.start (flight : InFlight w e sig b j p f k x) (reg : Registered x) :
    Before w e sig b k x := by
  refine ⟨flight.idle,j,p,f,flight.actual,flight.cover,reg,flight.origin.pub,flight.earlier,
    ?_,flight.posted,.start flight.phase,flight.receiver⟩
  rw [← flight.actual]
  exact flight.origin.wire

theorem Before.kernel (start : Before w e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (SlotModel.KernelChecked w e sig) k x l y) : Before w e sig b l y := by
  obtain ⟨idle,j,p,f,old⟩ := start
  obtain ⟨next,hist,_⟩ := old.through hb idle (path.map fun _ _ _ _ _ s => .kernel s)
  exact ⟨hist,j,p,f,next⟩

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown

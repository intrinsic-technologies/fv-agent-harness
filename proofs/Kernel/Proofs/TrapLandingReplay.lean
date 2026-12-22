import Kernel.Proofs.TrapLandingShadow
import Kernel.Proofs.SlotModelLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

structure Masked (b : PlatformState) : Prop where
  mask : b.cpu.RFLAGS.extractLsb' 9 1 = 0
  active : b.cpu.Thread_Status = .THREAD_ACTIVE
  event : b.cpu.Current_Event = .No_Event ∨ b.cpu.Current_Event = .Interrupt_Event ∨
    b.cpu.Current_Event = .NMI_Event

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c d y : PlatformState} {o r : StepObs} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem normalize_raise (s : Option AsyncSignal) (a : PlatformState) :
    raiseSignal s (normalized a) = normalized (raiseSignal s a) := by
  rcases s with _ | (_ | _) <;> rfl

theorem Masked.ofReady (h : Ready w e (normalized b)) : Masked b :=
  ⟨h.masked,h.run.active,h.event⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.raise (h : Masked b) (s : Option AsyncSignal) : Masked (raiseSignal s b) := by
  rcases s with _ | (_ | _)
  · exact h
  · exact ⟨h.mask,h.active,.inr (.inr rfl)⟩
  · exact ⟨h.mask,h.active,.inr (.inl rfl)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.alternate (h : Masked b) {P : Addr → Prop} (same : StatesAgreeOutside P b y) :
    Masked y ∧ StatesAgreeOutside P (normalized b) (normalized y) := by
  obtain ⟨nic,k,clock,cursor,eq,mem⟩ := same
  refine ⟨?_,nic,k,clock,cursor,congrArg clearSti eq,mem⟩
  constructor <;> rw [← eq]
  · exact h.mask
  · exact h.active
  · exact h.event

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.instruction (h : Masked b) [Bindings] (st : UInt8) (m : Ram) :
    Uart.instruction {b.cpu with external := m} st =
      Uart.instruction {(normalized b).cpu with external := m} st :=
  step_sti {b.cpu with external := Uart.Bus.mk m st [] []} h.mask h.active h.event

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.cpu (h : Masked b) [Bindings] (st : UInt8) (m : Ram) :
    Uart.runCpu {b.cpu with external := m} st =
      Uart.runCpu {(normalized b).cpu with external := m} st := by
  unfold Uart.runCpu
  rw [h.instruction]

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.bus (h : Masked b) (step : BusStep e (normalized b) t) : BusStep e b t := by
  letI : Bindings := bindAt e b
  exact (h.instruction (e.uartStatus b.stepNum) b.cpu.external).trans step

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.uniform (h : Masked b) (u : InterruptReplay.Uniform e (normalized b) t) :
    InterruptReplay.Uniform e b t := by
  refine ⟨h.bus u.1,?_⟩
  intro m st P sep same
  letI : Bindings := bindAt e b
  obtain ⟨v,hv,pair⟩ := u.2 st sep same
  exact ⟨v,(h.instruction st m).trans hv,pair⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.next (h : Masked b) (step : Kernel.Proofs.Checked.Platform.step e (normalized b) = .next c o) :
    Kernel.Proofs.Checked.Platform.step e b = .next c o := by
  obtain ⟨v,hv,rfl,rfl⟩ := retired_iff.mp step
  exact (h.bus hv).retire

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.edge (h : Masked b) (step : Edge e sig i (normalized b) c o) :
    Edge e sig i b c o := by
  unfold Edge at step
  rw [normalize_raise] at step
  exact (h.raise _).next step

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.stores (h : Masked b) (e : PlatformEnv) :
    storesAt e b = storesAt e (normalized b) := by
  letI : Bindings := bindAt e b
  have eq : Uart.instruction b.cpu (e.uartStatus b.stepNum) =
      Uart.instruction (normalized b).cpu (e.uartStatus b.stepNum) :=
    h.instruction _ b.cpu.external
  unfold storesAt Uart.stores
  rw [eq]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.safe (h : Masked b) (s : Ring0StepSafe e (normalized b)) :
    Ring0StepSafe e b := by
  letI : Bindings := bindAt e b
  obtain ⟨cs,v,hv,post⟩ := s
  exact ⟨cs,v,(congrArg Prod.fst (h.cpu (e.uartStatus b.stepNum) b.cpu.external)).trans hv,post⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.noMmio (h : Masked b) (s : CpuNoMmioReads w e (normalized b)) :
    CpuNoMmioReads w e b := by
  letI : Bindings := bindAt e b
  obtain ⟨v,wr,hv,pair⟩ := s
  refine ⟨v,wr,(h.cpu (e.uartStatus b.stepNum) b.cpu.external).trans hv,?_⟩
  intro st m back same
  obtain ⟨u,hu,rest⟩ := pair st m back same
  exact ⟨u,(h.cpu st m).trans hu,rest⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.privateStep (h : Masked b) (s : PrivateStep w e (normalized b) c o) :
    PrivateStep w e b c o := by
  constructor
  intro a pair
  obtain ⟨ha,rel⟩ := h.alternate pair
  obtain ⟨z,step,agree,logs,frame⟩ := s.paired _ rel
  exact ⟨z,ha.next step,agree,(h.stores e).trans (logs.trans (ha.stores e).symm),frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.roundTrip (h : Masked b)
    (trip : Resume.RoundTrip w e sig i (normalized b) d c o r) :
    Resume.RoundTrip w e sig i b d c o r := by
  have f := trip.delivery
  have g := trip.restore
  have rd := f.reads
  have wr := f.stores
  rw [normalize_raise] at rd wr
  refine ⟨h.edge trip.enter,trip.block,
    ⟨f.quiet,f.uart,(h.raise _).noMmio rd,?_,f.rsp,f.rip,f.saved⟩,trip.leave,
    ⟨g.stores,g.quiet,g.uart,g.reads,g.unblocked,g.resumes,g.tail,g.frame⟩⟩
  rw [(h.raise _).stores]
  exact wr

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.tracked (h : Masked b) (tr : Live.Tracked w e sig i (normalized b) c o) :
    Live.Tracked w e sig i b c o := by
  have safe := tr.safe
  have priv := tr.fileStep
  have reads := tr.noMmio
  rw [normalize_raise] at safe priv reads
  have ha := h.raise (sig i)
  have source : Live.FileStep w e (raiseSignal (sig i) b) c o := by
    cases priv with
    | independent step => exact .independent (ha.privateStep step)
    | service ring root step => exact .service ring root (ha.next step)
  refine ⟨ha.safe safe,source,ha.noMmio reads,tr.quiet,tr.uart,tr.frame,
    tr.precise,tr.cfg,?_⟩
  intro del
  obtain ⟨z,r,trip⟩ := tr.round del
  exact ⟨z,r,h.roundTrip trip⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding

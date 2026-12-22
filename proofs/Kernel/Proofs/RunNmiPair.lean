import Kernel.Proofs.RunNmiArrival

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {a b c d : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {i : Nat} {o r : StepObs} {t : BusCpu}
variable {x y : X86.State Ram}

structure SavedRegs (x y : X86.State Ram) : Prop where
  gpr : y.GPR = Vector.set x.GPR (gprIndex 4) 0x1208fd8
  fp : VectorFpRegsEq y x
  cr2 : y.CR2 = x.CR2
  dr6 : y.DR6 = x.DR6
  ss : y.SS = tempSS x.CPL x.SS
  ds : y.DS = x.DS
  es : y.ES = x.ES
  fs : y.FS = x.FS
  gs : y.GS = x.GS
  mx : y.FXSAVE_MXCSR_Mask = x.FXSAVE_MXCSR_Mask
  debugctl : y.IA32_DEBUGCTL = x.IA32_DEBUGCTL
  sys : SystemRegistersEq x y

theorem Arrival.saved (h : Arrival w e sig i b d o) : SavedRegs b.cpu d.cpu := by
  rw [h.cpu]
  unfold deliveryCpu
  rcases sig i with _ | (_ | _) <;> exact
    ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem SavedRegs.raise (h : SavedRegs x d.cpu) (signal : Option AsyncSignal) :
    SavedRegs x (raiseSignal signal d).cpu := by
  rcases signal with _ | (_ | _) <;> exact
    ⟨h.gpr,h.fp,h.cr2,h.dr6,h.ss,h.ds,h.es,h.fs,h.gs,h.mx,h.debugctl,h.sys⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem SavedRegs.stack (h : SavedRegs x y) (zero : x.CPL = 0) : y.SS = x.SS := by
  rw [h.ss,zero]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem SavedRegs.restore (h : SavedRegs x y) :
    Vector.set y.GPR (gprIndex 4) (regRsp x) = x.GPR := by
  rw [h.gpr,Nmi.restore_gpr]

omit [Kernel.Proofs.NetworkConfig] in
theorem SavedRegs.data (h : SavedRegs x y) (d : Segments x) : Segments y :=
  ⟨h.ds ▸ d.ds,h.es ▸ d.es,h.fs ▸ d.fs,h.gs ▸ d.gs,h.fs ▸ d.fsBase,h.gs ▸ d.gsBase⟩

theorem Arrival.cleared (h : Arrival w e sig i b d o) : d.cpu.Current_Event = .No_Event := by
  rw [h.cpu]
  rfl

theorem Arrival.pending (h : Arrival w e sig i b d o)
    (ev : c.cpu.Current_Event = (raiseSignal (sig (i+1)) d).cpu.Current_Event) :
    Resume.Pending c ↔ sig (i+1) = some .nmi := by
  have clear : ¬ Resume.Pending d := by
    unfold Resume.Pending
    rw [h.cleared]
    decide
  have eq : Resume.Pending c ↔ Resume.Pending (raiseSignal (sig (i+1)) d) := by
    unfold Resume.Pending
    rw [ev]
  rw [eq,Resume.pending_raised]
  exact ⟨fun p => p.resolve_right (fun q => clear q.2),Or.inl⟩

theorem Arrival.trip (h : Arrival w e sig i b d o)
    (u : Uniform e (raiseSignal (sig (i+1)) d) t)
    (lv : Nmi.LiveServiced w e (raiseSignal (sig (i+1)) d) t c r)
    (bus : t.external = (input e (raiseSignal (sig (i+1)) d)).external)
    (free : t.Event_Blocked.NMI_BLOCKED = false) (reg : ResumesAs b.cpu c.cpu) :
    Resume.RoundTrip w e sig i b d c o r := by
  have save := enter_frame e (raiseSignal (sig i) b)
  rw [(raised_fields (sig i) b).2.2.2.2.1] at save
  refine ⟨h.edge,h.block,h.delivery,lv.exactStep,
    ⟨leave_stores u.1 bus,lv.quiet,lv.uart,lv.noMmio,?_,reg,lv.tail,
      Resume.stable_frame (b := b) (d := d) (c := c) save h.frame ?_ lv.frame⟩⟩
  · rw [lv.cpu]; exact free
  · rw [bus]
    change Frame _ _ (raiseSignal (sig (i+1)) d).cpu.external
    rw [(raised_fields (sig (i+1)) d).2.2.2.2.1]
    exact Frame.refl _

theorem Arrival.service (h : Arrival w e sig i b d o)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (u : Uniform e (raiseSignal (sig (i+1)) d) t)
    (priv : t.CPL = 0 ∨ t.CPL = 3)
    (bus : t.external = (input e (raiseSignal (sig (i+1)) d)).external)
    (log : NoPort (raiseSignal (sig (i+1)) d).cpu.traceEventsRev t.traceEventsRev) :
    let y := raiseSignal (sig (i+1)) d
    Nmi.LiveServiced w e y t (complete e y t).1 (complete e y t).2 := by
  let y := raiseSignal (sig (i+1)) d
  have cfg : y.nic.cfg = b.nic.cfg := by
    unfold y
    rw [(raised_fields (sig (i+1)) d).1,h.edge.timing.2.2.1]
  have cs : y.cpu.CS = kcs := by
    have eq : d.cpu.CS = kcs := by rw [h.cpu]; rfl
    unfold y
    rcases sig (i+1) with _ | (_ | _) <;> exact eq
  refine SlotModel.liveService h.world (h.precise.raise (sig (i+1)))
    (by rw [cfg,dma]) (by rw [cfg,bar]) u ?_ priv ?_ ?_ log
  · change y.cpu.CS.selector.extractLsb' 0 2 = 0
    rw [cs]
    decide
  · rw [bus]; exact Frame.refl _
  · rw [bus]; rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem trackedEnter (hw : valid w) (trip : Resume.RoundTrip w e sig i b d c o r)
    (en : Nmi.LiveServiced w e (raiseSignal (sig i) b) (deliveryCpu e sig i b) d o) :
    Live.Tracked w e sig i b d o := by
  refine ⟨en.safe,en.privateStep,en.noMmio,en.quiet,en.uart,?_,en.precise,
    trip.enter.timing.2.2.1,fun _ => ⟨c,r,trip⟩⟩
  rw [← (raised_fields (sig i) b).2.2.2.2.1]
  exact en.fixedFrame hw ((enter_frame e _).mono (fixed_outside hw))

omit [Kernel.Proofs.NetworkConfig] in
theorem trackedLeave (hw : valid w) (trip : Resume.RoundTrip w e sig i b d c o r)
    (lv : Nmi.LiveServiced w e (raiseSignal (sig (i+1)) d) t c r)
    (bus : t.external = (input e (raiseSignal (sig (i+1)) d)).external) :
    Live.Tracked w e sig (i+1) d c r := by
  refine ⟨lv.safe,lv.privateStep,lv.noMmio,lv.quiet,lv.uart,?_,lv.precise,
    trip.leave.timing.2.2.1,fun nested => (trip.noNested.2 nested).elim⟩
  rw [← (raised_fields (sig (i+1)) d).2.2.2.2.1]
  apply lv.fixedFrame hw
  rw [bus]
  exact Frame.refl _

end Kernel.Proofs.Direct.RunNmi

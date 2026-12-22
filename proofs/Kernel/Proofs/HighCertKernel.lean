import Kernel.Proofs.HighCertSlotSecure
import Kernel.Proofs.SlotModelKernelPlan
import Kernel.Proofs.BootContinuationSlotInterrupt
import Kernel.Proofs.BootContinuationHighTrace
import Kernel.Proofs.HighCertPrivate

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {x : View} {pc : Addr} {op : Form}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

namespace Witness
variable (h : Witness D J w e sig i b c o x pc op)
include h

theorem fixed : fixedPart c.cpu = fixedPart (raiseSignal (sig i) b).cpu := by
  obtain ⟨_,issued,svc⟩ := h.bus
  exact issued.fixed svc

theorem data : DataKept b c := (DataKept.raise b (sig i)).trans (.fixed h.fixed)

theorem kernel (state : KernelState b) : KernelState c :=
  (state.raise (sig i)).fixed h.fixed

theorem root : c.cpu.CR3 = b.cpu.CR3 :=
  Eq.trans (congrArg (·.CR3) h.fixed) (Kept.raise b (sig i)).root

theorem priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 :=
  ⟨h.ready.core.priv,Eq.trans (congrArg (·.CPL) h.fixed) (h.ready.raise (sig i)).core.priv⟩

theorem paired (hm : restricted w b.cpu.external) : BootPair.ModelReplay w e sig i b :=
  h.site.modelReplay h.ready.toReady h.clear hm h.ready.root h.ready.aperture h.ip h.same h.guard

end Witness

structure KernelPauseStep (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  high : Interruption w e sig i b c o
  slot : SlotModel.KernelInterruption w e sig i b c o

theorem phase (p : KernelPause w e sig i b d c o r) : Pause w e sig i b d c o r :=
  ⟨p.toPause,p.enterReplays,p.leaveReplays⟩

theorem kernelDetour (p : KernelPause w e sig i b d c o r)
    (h : Ready w e b) (seg : Segments b) :
    Resume.Detour e sig (KernelPauseStep w e sig) i b (i+2) c :=
  p.trip.detour ⟨.enter h seg (phase p),.enter p⟩ ⟨.leave h seg (phase p),.leave p⟩

inductive KernelTrace (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check where
  | issue {i : Nat} {b c : PlatformState} {o : StepObs} {x : View} {pc : Addr} {op : Form} :
      Witness D J w e sig i b c o x pc op → KernelTrace D J w e sig i b c o
  | pause {i : Nat} {b c : PlatformState} {o : StepObs} : KernelPauseStep w e sig i b c o → KernelTrace D J w e sig i b c o

namespace KernelTrace
variable (h : KernelTrace D J w e sig i b c o)
include h

theorem trace : Trace D J w e sig i b c o := by
  cases h with
  | issue step => exact .issue step
  | pause p => exact p.high.trace

theorem edge : Edge e sig i b c o := h.trace.edge

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) := h.trace.replays

theorem root : c.cpu.CR3 = b.cpu.CR3 := by
  cases h with
  | issue step => exact step.root
  | pause p => exact p.slot.root

theorem priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 := by
  cases h with
  | issue step => exact step.priv
  | pause p => exact p.slot.priv

theorem modelReplay (hm : restricted w b.cpu.external) : BootPair.ModelReplay w e sig i b := by
  cases h with
  | issue step => exact step.paired hm
  | pause p => exact p.slot.modelReplay

theorem retain (hm : restricted w b.cpu.external) : restricted w c.cpu.external :=
  h.trace.retain hm

end KernelTrace

structure KernelSecure (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  kernel : KernelTrace D J w e sig i b c o
  live : Live.Tracked w e sig i b c o

theorem KernelSecure.run (h : KernelSecure D J w e sig i b c o) : RunEdge w e sig i b c o :=
  .live h.live

theorem KernelSecure.issue (h : Witness D J w e sig i b c o x pc op)
    (safe : Protects w J) (pub : PublicAt w D x op) : KernelSecure D J w e sig i b c o :=
  ⟨.issue h,h.live safe pub⟩

theorem KernelSecure.direct (h : Witness D J w e sig i b c o x pc op)
    (site : SlotModel.Site pc op) (safe : Protects w J) : KernelSecure D J w e sig i b c o :=
  .issue h safe ((Direct.HighCert.Public.direct site.stable).atView h.site.stable)

theorem KernelSecure.pause (p : KernelPauseStep w e sig i b c o) :
    KernelSecure D J w e sig i b c o := ⟨.pause p,p.slot.live⟩

theorem afterPausesKernel {P : Check} {R : Resume.Post} (handler : KernelHandler w e sig)
    (h : Ready w e b) (state : KernelState b) (text : inText b.cpu.RIP)
    (check : ∀ k a c o, Edge e sig k a c o → KernelPauseStep w e sig k a c o → P k a c o)
    (step : ∀ {k a}, i ≤ k → Span e sig (KernelPauseStep w e sig) i b k a →
      Ready w e a → KernelState a → Kept b a → DataKept b a →
      Matches (fun _ => False) (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ P k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig P 1 i b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (KernelPauseStep w e sig) i b k a ∧ Ready w e a ∧
        KernelState a ∧ Kept b a ∧ DataKept b a ∧ Matches (fun _ => False) (view b) (view a) ∧
        Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,h,state,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a le _ ⟨path,ha,sa,kept,data,mt,hf⟩ blocked
    have raised := ha.raise (sig k)
    exact step le path ha sa kept data mt hf (fun p => blocked ⟨p,raised.free,raised.run.movss⟩)
  · rintro k a _ _ ⟨path,ha,sa,kept,data,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨d,c,o,r,p⟩ := handler ha.toReady sa.segments (ip.symm ▸ text) go
    obtain ⟨post,keep,res⟩ := (phase p).resume ha sa.segments
    have det := kernelDetour p ha sa.segments
    exact ⟨_,c,det.map check,⟨path.trans det.span,post,p.kernel sa,kept.trans keep,
      data.trans p.data,mt.trans res,hf.trans p.trip.restore.frame⟩,p.consumes⟩

end Kernel.Proofs.Direct.SlotModel.HighCert

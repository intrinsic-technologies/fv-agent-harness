import Kernel.Proofs.RunNmiShadowIngress
import Kernel.Proofs.TrapLandingChecks
import Kernel.Proofs.IngressRunControl
import Kernel.Proofs.LocalInv

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RunIngress
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {I : Invariant} {J : Strengthening} {w : InitialWorld} {e : PlatformEnv}
variable {rx : Rx} {sig : SignalSchedule} {k : Nat} {o : StepObs}
variable {a b c x y : PlatformState} {sp fl : Addr} {t u : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem ist_public {p : Addr} (h : Window 0x121ffd8 40 p) : ¬ Excluded p := by
  unfold Window at h
  rintro (⟨dma,_⟩ | ⟨stack,_⟩ | ⟨lo,_,_⟩)
  · change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at dma
    omega
  · change _ ∧ p.toNat < 0x1209000 at stack
    omega
  · change 0x1605000 ≤ p.toNat at lo
    omega

theorem Returning.publicInput [inst : Bindings] {s : BusCpu}
    (h : Returning inst sp fl s) (v : Uart.Bus)
    (same : AgreeOutside Excluded v.ram s.external.ram) :
    Returning inst sp fl {s with external := v} := by
  let z := {s with external := v}
  have hf : Frame Support s.external.ram v.ram := fun p hp => same p (support_public p hp)
  have desc : Frame Descriptors.Area s.external.ram v.ram := by
    intro p hp
    exact same p fun hit => hp.off_nmi (regionExcluded (.inr (.inl hp)) hit)
  have saved : Frame (Window 0x121ffd8 40) s.external.ram v.ram :=
    fun p hp => same p (ist_public hp)
  have hc : Direct.Schedule.SlotCore inst s := h.armed.model
  have ht : Direct.Schedule.SlotCore inst z :=
    hc.transfer rfl (hf.mono fun _ hp => .inr (.inl hp))
  have f := ht.machine.env.features z
  have q := h.armed.ready
  have cpu := h.armed.cpu
  have tab := h.tables
  exact ⟨⟨⟨cpu.cs,cpu.efer,cpu.cr4,cpu.debug,cpu.aet⟩,
    ⟨q.event,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      q.tf,q.rf,q.repeatClear,q.msr⟩,⟨f _,f _,f _,f _,f _,f _⟩,ht⟩,
    h.code.frame (hf.mono fun _ hp => .inl hp),h.pc,
    ⟨tab.gdtr,tab.idtr,tab.tr,tab.ldtr,tab.installed.frame desc⟩,
    h.saved.frame saved,h.nt,h.vmx,h.cs,h.load,h.rsp,h.ordered⟩

theorem Returning.twin (h : Returning (bindAt e a) sp fl (input e a))
    {m : Ram} (st : UInt8) (same : AgreeOutside Excluded m a.cpu.external) :
    letI : Bindings := bindAt e a
    ∃ v, Uart.instruction {a.cpu with external := m} st = some (.next v) ∧
      Replay Excluded (result e a sp fl) v ⟨m,st,[],[]⟩ := by
  letI : Bindings := bindAt e a
  let other : Uart.Bus := ⟨m,st,[],[]⟩
  exact ⟨land {input e a with external := other} sp fl,(h.publicInput other same).step,
    ⟨rfl,rfl,fun p hp => (same p hp).symm⟩,fun _ _ => rfl,rfl⟩

theorem Resumed.effects (r : Resumed w e (raiseSignal (sig k) x) sp fl c o)
    (ctx : RunIngress.Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (RunIngress.Outside J)) w e rx sig b k x y t u := by
  have eq := RunSecurity.bus_unique left r.iret.bus
  subst t
  have mem := (raised_fields (sig k) x).2.2.2.2.1
  have frame : Frame Excluded x.cpu.external (raiseSignal (sig k) x).cpu.external := by
    rw [mem]
    exact Frame.refl _
  have twin := ctx.pair.twinOfReplay same (t := result e (raiseSignal (sig k) x) sp (maskedFlags fl))
    frame right (fun st agree => r.iret.twin st agree)
  exact ctx.twinAfter same left right twin (pre.frame frame) (.inl rfl)

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RunIngress
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {I : Invariant} {J : Strengthening} {w : InitialWorld} {e : PlatformEnv}
variable {rx : Rx} {sig : SignalSchedule} {k : Nat} {o : StepObs}
variable {b c x y : PlatformState} {t u : BusCpu}

theorem UserStep.effects (h : UserStep w e sig k x c o)
    (ctx : RunIngress.Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (RunIngress.Outside J)) w e rx sig b k x y t u :=
  RunNmi.landingEffects h ctx normal pre left right

theorem Debug.Step.effects (h : Debug.Step w e sig k x c o)
    (ctx : RunIngress.Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (RunIngress.Outside J)) w e rx sig b k x y t u :=
  h.elim (fun q => RunNmi.trapEffects q ctx normal pre left right)
    fun ⟨_,_,r⟩ => r.effects ctx (normal.elim And.left And.left) pre left right

end Kernel.Proofs.Direct.SlotModel.TrapLanding

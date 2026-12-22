import Kernel.Proofs.NmiRetained
import Kernel.Proofs.ServiceTail

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay
variable {w : InitialWorld} {e : PlatformEnv} {b₀ b d c : PlatformState}
variable {sig : SignalSchedule} {i : Nat}

abbrev deliveryCpu (e : PlatformEnv) (sig : SignalSchedule) (i : Nat) (b : PlatformState) :=
  enter (input e (raiseSignal (sig i) b))

abbrev restoreCpu (e : PlatformEnv) (sig : SignalSchedule) (i : Nat) (b d : PlatformState) :=
  returnedCpu b.cpu (input e (raiseSignal (sig (i+1)) d))

theorem stable (en : Serviced w e (raiseSignal (sig i) b) (deliveryCpu e sig i b) d)
    (lv : Serviced w e (raiseSignal (sig (i+1)) d) (restoreCpu e sig i b d) c) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  have keep := enter_frame e (raiseSignal (sig i) b)
  rw [(raised_fields (sig i) b).2.2.2.2.1] at keep
  have after : c.cpu.external = d.cpu.external := by
    rw [lv.cpu]
    exact (raised_fields (sig (i+1)) d).2.2.2.2.1
  rw [after,en.cpu]
  exact keep.mono (fun _ hp => hp.1)

theorem saved_before (en : Serviced w e (raiseSignal (sig i) b) (deliveryCpu e sig i b) d) :
    NmiSavedFrameAt awsInterruptProfile b.cpu d.cpu.external := by
  have sv := (InterruptFrame.saved_raised (sig i) b).mp (enter_saved e (raiseSignal (sig i) b))
  rw [en.cpu]
  exact sv.spec

theorem resumes (ctx : ContextAt e b)
    (en : Serviced w e (raiseSignal (sig i) b) (deliveryCpu e sig i b) d)
    (lv : Serviced w e (raiseSignal (sig (i+1)) d) (restoreCpu e sig i b d) c) :
    ResumesAs b.cpu c.cpu := by
  have ret : Retained b.cpu d.cpu := by rw [en.cpu]; exact retained e b (sig i)
  exact (ret.raise (sig (i+1))).resumes ctx.ss lv

theorem consumed_event (go : Resume.Eligible sig i b)
    (en : Serviced w e (raiseSignal (sig i) b) (deliveryCpu e sig i b) d)
    (lv : Serviced w e (raiseSignal (sig (i+1)) d) (restoreCpu e sig i b d) c) :
    Resume.Consumes sig i b (i+2) c := by
  refine Resume.Consumes.two (d := d) go.1 ?_ ?_
  · unfold Resume.Pending
    rw [en.cpu]
    change Asynchronous_Event_Type.No_Event ≠ .NMI_Event
    decide
  · intro p
    unfold Resume.Pending at p
    rw [lv.cpu] at p
    exact p

variable [Kernel.Proofs.NetworkConfig]

theorem handler (hb : Booted pin w e b₀) :
    Handler w e sig b₀ (ColdEdge w e sig) (ContextAt e) := by
  intro i b reach ctx ip go
  have h := reach.hb
  have hw := h.world
  have he : EnvValid c6iMetalLayout e := hb.2.1
  let a := raiseSignal (sig i) b
  have ha : Boundary w e a := h.raise (sig i)
  have xa : ContextAt e a := Context.raise ctx (sig i)
  have ip' : inText a.cpu.RIP := by
    unfold a
    rw [(raised_fields (sig i) b).2.2.2.2.2.1]; exact ip
  let d := (complete e a (deliveryCpu e sig i b)).1
  have en : Serviced w e a (deliveryCpu e sig i b) d := entered ha xa go.1
  have pa : Paused e b.cpu (input e d) :=
    Paused.beforeRaise (sig i) (paused ha xa ip' en)
  let y := raiseSignal (sig (i+1)) d
  have py : Paused e b.cpu (input e y) := pa.raise (sig (i+1))
  have cy : Service.Cold w y := en.cold.raise (sig (i+1))
  let c := (complete e y (restoreCpu e sig i b d)).1
  have lv : Serviced w e y (restoreCpu e sig i b d) c := left hw py he cy
  have im : Immutable y.cpu.external := by
    unfold y
    rw [(raised_fields (sig (i+1)) d).2.2.2.2.1,en.cpu]
    exact enterImmutable ha.toCpuBoundary
  have endState := boundary hw py lv im
  have first : Edge e sig i b d {} := en.exactStep
  have second : Edge e sig (i+1) d c {} := lv.exactStep
  have u := uniform_enter ha.toCpuBoundary xa go.1
  have v := uniform_leave py he
  have code : d.cpu.RIP = 0x207290 := pa.rip
  have loc : inText d.cpu.RIP := by rw [code]; exact ⟨by decide,by decide⟩
  have priv : d.cpu.CPL = 0 := by rw [en.cpu]; exact ha.core.priv
  have saved := enter_bus e a
  refine ⟨d,c,{},{},?_,endState.1,endState.2,
    u.coldEnter hw ha.cold first ip en.safe priv pa.masked a.cpu saved,
    v.coldLeave hw cy second loc lv.safe endState.1.core.priv endState.1.masked rfl,
    consumed_event go en lv⟩
  exact ⟨first,⟨h.free,pa.block⟩,
    ⟨⟨rfl,rfl,rfl⟩,rfl,u.noMmio hw,enter_stores a.cpu u.1 saved,
      pa.restore.sp,code,saved_before en⟩,second,
    ⟨leave_stores v.1 rfl,⟨rfl,rfl,rfl⟩,rfl,v.noMmio hw,endState.1.free,
      resumes ctx en lv, Service.cold_tail hw lv.cold,stable en lv⟩⟩

theorem coldRules (hb : Booted pin w e b₀) :
    Rules w e sig b₀ (ColdEdge w e sig) (ContextAt e) :=
  rules (handler hb)

end Kernel.Proofs.Direct.Nmi

import Kernel.Proofs.HighCertTrapSecure
import Kernel.Proofs.SlotModelMxcsr
import Kernel.Proofs.UserRunTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
variable {b c : PlatformState} {o : StepObs} {x : View} {op : Form} {pc : Addr}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {len : Nat} {use : Use} {f : Addr → Bool}

theorem Witness.trapWitness (h : Witness D J w e sig i b c o x pc op) :
    TrapWitness D J w e sig i b c o x pc op :=
  ⟨h.ready,h.clear,h.site,h.ip,h.same,h.guard,h.bus⟩

theorem TrapWitness.book (h : TrapWitness D J w e sig i b c o x pc op) :
    residue c.cpu = op.book (eraseBus (input e (raiseSignal (sig i) b))) := by
  let a := raiseSignal (sig i) b
  letI : Bindings := bindAt e a
  have ready := h.ready.raise (sig i)
  have same : Matches D x (view (raiseSignal (sig i) b)) := by
    rw [view_raise]
    exact h.same
  obtain ⟨_,_,v,step,bk,_⟩ := h.site.checked a.tsc rfl (input e a)
    (ready.cpuInput h.clear) ready.aperture ready.vmx h.ip same h.guard
  obtain ⟨t,issued,svc⟩ := h.bus
  have eq := RunSecurity.bus_unique issued.uniform.1 (show BusStep e a v from step)
  rw [svc.cpu,eq]
  exact bk

theorem TrapWitness.mxcsrOf (h : TrapWitness D J w e sig i b c o x pc op)
    (unchanged : ∀ s, (op.book s).MXCSR = s.MXCSR) : c.cpu.MXCSR = b.cpu.MXCSR :=
  Eq.trans (congrArg (·.MXCSR) h.book)
    ((unchanged (eraseBus (input e (raiseSignal (sig i) b)))).trans (raised_mxcsr b (sig i)))

theorem TrapWitness.mxcsr (h : TrapWitness D J w e sig i b c o x pc op)
    (book : op.book = record len use f) : c.cpu.MXCSR = b.cpu.MXCSR := by
  apply h.mxcsrOf
  rw [book]
  exact record_mxcsr _ _ _

theorem Witness.mxcsrOf (h : Witness D J w e sig i b c o x pc op)
    (unchanged : ∀ s, (op.book s).MXCSR = s.MXCSR) : c.cpu.MXCSR = b.cpu.MXCSR :=
  h.trapWitness.mxcsrOf unchanged

theorem Witness.mxcsr (h : Witness D J w e sig i b c o x pc op)
    (book : op.book = record len use f) : c.cpu.MXCSR = b.cpu.MXCSR :=
  h.trapWitness.mxcsr book

theorem KernelTrace.descriptors (h : KernelTrace D J w e sig i b c o) : UserRun.TableFrame b c := by
  cases h with
  | issue t => exact t.trapWitness.descriptors
  | pause p => exact .kernel (.inl p.slot)

theorem KernelTrace.tables (path : Span e sig (KernelTrace D J w e sig) i b j c) :
    UserRun.TableFrame b c :=
  path.fold (fun _ s => UserRun.TableFrame b s) (Frame.refl _) fun _ _ _ _ prev _ h =>
    prev.trans h.descriptors

theorem KernelSecure.tables (path : Span e sig (KernelSecure D J w e sig) i b j c) :
    UserRun.TableFrame b c :=
  KernelTrace.tables (path.map fun _ _ _ _ _ h => h.kernel)

theorem TrapSecure.tables (path : Span e sig (TrapSecure D J w e sig) i b j c) :
    UserRun.TableFrame b c :=
  path.fold (fun _ s => UserRun.TableFrame b s) (Frame.refl _) fun _ _ _ _ prev _ h =>
    prev.trans h.descriptors

end Kernel.Proofs.Direct.SlotModel.HighCert

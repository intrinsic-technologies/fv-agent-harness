import Kernel.Proofs.EntryRestoreHandoffRoles
import Kernel.Proofs.LoaderBoundarySegments
import Kernel.Proofs.ConsoleRunReportCheck
import Kernel.Proofs.NicExecFlagPlan
import Kernel.Proofs.NicAdminLoadPlan

namespace Kernel.Proofs.Direct.EntryRestore.Handoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d b₀ : PlatformState} {i j : Nat} {o r : StepObs} {pc : Addr}
  {op : Form} {dest : Destination} {t : BusCpu} {u : Effect}

structure StringStep (b c : PlatformState) : Prop where
  es : c.cpu.ES = b.cpu.ES
  df : dfBit c.cpu.RFLAGS = dfBit b.cpu.RFLAGS

namespace StringStep

theorem ready (h : StringStep b c) (before : StringReady b) : StringReady c :=
  before.transfer h.es h.df

theorem trans (h : StringStep a b) (g : StringStep b c) : StringStep a c :=
  ⟨g.es.trans h.es,g.df.trans h.df⟩

theorem through {P : Check} (path : Span e sig P i b j c)
    (each : ∀ k x y z, P k x y z → StringStep x y) : StringStep b c :=
  path.fold (fun _ x => StringStep b x) ⟨rfl,rfl⟩
    (fun _ _ _ _ prev _ step => prev.trans (each _ _ _ _ step))

theorem issued (edge : Edge e sig i b c o) (bus : BusStep e (raiseSignal (sig i) b) t)
    (iss : Realizes (input e (raiseSignal (sig i) b)) t u)
    (df : dfBit u.flags = dfBit b.cpu.RFLAGS) : StringStep b c :=
  let fields := LoaderBoundary.issuedFields edge bus iss
  ⟨fields.1,(congrArg dfBit fields.2).trans df⟩

theorem unchanged (edge : Edge e sig i b c o) (bus : BusStep e (raiseSignal (sig i) b) t)
    (iss : Realizes (input e (raiseSignal (sig i) b)) t u)
    (same : u.flags = (view (raiseSignal (sig i) b)).flags) : StringStep b c :=
  issued edge bus iss (congrArg dfBit (same.trans (congrArg View.flags (view_raise (sig i) b))))

variable [Kernel.Proofs.NetworkConfig]

theorem pause (h : Console.Pause w e sig i b c o) : StringStep b c :=
  let fields := LoaderBoundary.pauseFields h
  ⟨fields.1,congrArg dfBit fields.2⟩

theorem leave (trip : Nmi.LiveRoundTrip w e sig i b d c o r) : StringStep d c :=
  ⟨quietES (.leave trip),congrArg dfBit
    (trip.registers.1.trans (Nmi.liveRetained trip.enter).flags.symm)⟩

theorem irq (h : NicBar.Interruption w e sig i b c o) : StringStep b c := by
  cases h with
  | enter pre trip => exact pause (.enter pre trip)
  | leave trip => exact leave trip

theorem bar (h : NicBar.Checked w e sig i b c o) : StringStep b c := by
  rcases h with hit | ⟨_,_,_,ret⟩
  · exact irq hit
  obtain ⟨_,iss,rfl,rfl⟩ := ret.bus
  exact unchanged (e := e) (sig := sig) (i := i) iss.step.retire iss.step iss.raw rfl

theorem flag {v : BitVec 32} (h : NicExec.FlagStep w e sig pc v i b c o) :
    StringStep b c := by
  rcases h with hit | store
  · exact irq hit
  obtain ⟨_,iss,svc⟩ := store.service
  exact unchanged (e := e) (sig := sig) (i := i) svc.exactStep iss.uniform.1 iss.raw rfl

theorem uart {act : Console.Op}
    (h : Console.Serviced act w e (raiseSignal (sig i) b) c o) : StringStep b c := by
  obtain ⟨_,iss,_⟩ := h.issued
  refine unchanged (e := e) (sig := sig) (i := i) h.step iss.step iss.raw ?_
  cases act <;> rfl

theorem access (h : Console.Access dest w e sig b₀ i b c o) : StringStep b c := by
  rcases h with paused | ⟨_,⟨_,svc⟩,_⟩
  · exact pause paused
  exact uart (sig := sig) (i := i) svc

theorem live (h : Live.Witness w e sig pc op i b c o)
    (df : ∀ x sample, dfBit (op.eval x sample).flags = dfBit x.flags) : StringStep b c := by
  obtain ⟨_,iss,bus,_⟩ := h.issued
  exact issued h.edge bus iss.raw (df _ _)

theorem cpuid {regs : Cpuid.Registers} (h : Console.Leaf.Retired w e sig i b c o regs) :
    StringStep b c := live h.witness (fun _ _ => rfl)

theorem reportES (h : Console.Report.Check dest w e sig b₀ i b c o) : c.cpu.ES = b.cpu.ES := by
  rcases h with (guard | device) | ⟨_,leaf⟩
  · exact quietES guard.1
  · exact (access device).es
  · exact (cpuid leaf).es

theorem read {p : Addr} (h : NicAdmin.LoadWitness w e sig p op i b c o)
    (df : ∀ x sample, dfBit (op.eval x sample).flags = dfBit x.flags) : StringStep b c := by
  obtain ⟨_,iss,_⟩ := h.issued
  exact issued h.edge iss.step iss.raw (df _ _)

theorem load (h : NicAdmin.LoadResult w e sig pc op i b j c)
    (df : ∀ x sample, dfBit (op.eval x sample).flags = dfBit x.flags) : StringStep b c := by
  obtain ⟨_,_,_,_,path,_,_,wit⟩ := h.last
  refine (through path ?_).trans (read wit df)
  intro _ _ _ _ irq
  cases irq with
  | enter pre trip => exact pause (.enter pre trip)
  | leave trip => exact leave trip

end StringStep
end Kernel.Proofs.Direct.EntryRestore.Handoff

import Kernel.Proofs.ConsoleRunCpuid
import Kernel.Proofs.LiveSampleWitness

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Leaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {a b c : PlatformState} {r : Cpuid.Registers} {o : StepObs} {hv : Bool}

def form (r : Cpuid.Registers) : Form where
  bytes := [0x0f,0xa2]
  book := record 2 .pure (fun _ => false)
  guard := fun x => x.regs[0].setWidth 32 = 1
  eval := fun x _ => effect x r

def AnswerAt (e : PlatformEnv) (a : PlatformState) (r : Cpuid.Registers) : Prop :=
  cpuidResult e.staticBindings.processor a.cpu 1 (a.cpu.GPR[1].setWidth 32) = .ok r

theorem issue (cpu : CpuBoundary w e a) (clear : ¬ Resume.Pending a)
    (ip : a.cpu.RIP = 0x208aec) (leaf : a.cpu.GPR[0].setWidth 32 = 1)
    (ans : AnswerAt e a r) :
    ∃ t, Live.Issued e a t (effect (view a) r) := by
  letI : Bindings := bindAt e a
  have h := cpu.cpuInput clear
  obtain ⟨t,step,book,raw⟩ := run (r := r) h cpu.vmx ip leaf ans
  refine ⟨t,InterruptReplay.leaveUniform (e := e) (a := a) step raw.bus ?_,trivial,raw⟩
  intro m st fr
  let other : Uart.Bus := ⟨m,st,[],[]⟩
  have alt := h.alternate other (fr.mono fun _ => Or.inl)
  obtain ⟨u,step',book',raw'⟩ := run (r := r) alt cpu.vmx ip leaf ans
  exact ⟨u,step',raw'.bus,raw.full raw' (book.trans book'.symm)⟩

structure Retired (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b c : PlatformState) (o : StepObs) (r : Cpuid.Registers) : Prop where
  witness : Live.Witness w e sig 0x208aec (form r) i b c o
  answer : AnswerAt e (raiseSignal (sig i) b) r

theorem measure (pre : Live.Ready w e b) (ip : b.cpu.RIP = 0x208aec)
    (leaf : b.cpu.GPR[0].setWidth 32 = 1) (hyper : Hypervisor e hv)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b)) :
    ∃ c o r, Retired w e sig i b c o r ∧ r.2.2.1.getLsbD 31 = hv ∧
      Live.Ready w e c ∧ Resume.Carries sig i b c := by
  let a := raiseSignal (sig i) b
  have raised : Live.Ready w e a := pre.raise (sig i)
  have eq : view a = view b := view_raise (sig i) b
  have pc : a.cpu.RIP = 0x208aec := (congrArg View.pc eq).trans ip
  have ax : (view a).regs[0].setWidth 32 = 1 := by rw [eq]; exact leaf
  obtain ⟨r,ans,bit⟩ := query hyper (input e a)
  obtain ⟨t,iss⟩ := issue (r := r) raised.cpu clear pc ax ans
  have svc := iss.service raised
  have ready := iss.ready raised svc
  have result := iss.result pre.cpu.world svc
  have edge : Edge e sig i b (complete e a t).1 (complete e a t).2 := svc.exactStep
  have ev : (complete e a t).1.cpu.Current_Event = a.cpu.Current_Event :=
    congrArg (·.Current_Event) (iss.fixed svc)
  have tracked : Live.Tracked w e sig i b (complete e a t).1 (complete e a t).2 := by
    refine ⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
      edge.timing.2.2.1,?_⟩
    · rw [← (raised_fields (sig i) b).2.2.2.2.1]
      exact svc.fixedFrame pre.cpu.world (iss.frame.mono fun _ => Workspace.fixed pre.cpu.world)
    · intro del
      exact Bool.noConfusion (ready.cpu.free.symm.trans del.2)
  rw [eq] at result iss
  exact ⟨_,_,r,⟨⟨ip,clear,edge,result,tracked,pre,leaf,t,iss,iss.uniform.1,rfl⟩,ans⟩,
    bit,ready,fun pending => ev.symm.trans pending⟩

theorem Retired.stores (h : Retired w e sig i b c o r) :
    storesAt e (raiseSignal (sig i) b) = [] := by
  obtain ⟨_,iss,bus,_⟩ := h.witness.issued
  rw [bus.stores,iss.raw.bus]
  rfl

end Kernel.Proofs.Direct.Console.Leaf

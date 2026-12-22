import Kernel.Proofs.IngressRunPacket
import Kernel.Proofs.IngressRunShadow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y a z l r b : PlatformState} {i : Nat} {o s u v : StepObs} {op : Form}
  {pc : Addr} {J : Strengthening}

omit [Kernel.Proofs.NetworkConfig] in
theorem recordBits (x : X86.State Unit) (n k : Nat) (f : Addr → Bool) :
    record n (.bits k) f x =
    record n (.bits k) (fun _ => f x.RFLAGS) {shadow x with RIP := x.RIP} := by rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem recordPure (x : X86.State Unit) (n : Nat) (f : Addr → Bool) :
    record n .pure f x =
    record n .pure (fun _ => f x.RFLAGS) {shadow x with RIP := x.RIP} := by rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem recordLoad (x : X86.State Unit) (n : Nat) (f : Addr → Bool) :
    record n .load f x =
    record n .load (fun _ => f x.RFLAGS) {shadow x with RIP := x.RIP} := by rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem recordFrom (x : X86.State Unit) (n : Nat) (k : Spend) (f : Addr → Bool) :
    record n k.use f x =
    record n k.use (fun _ => f x.RFLAGS) {shadow x with RIP := x.RIP} := by
  cases k with
  | bits k => exact recordBits x n k f
  | pure => exact recordPure x n f
  | load => exact recordLoad x n f

omit [Kernel.Proofs.NetworkConfig] in
theorem recordEqual {a b : X86.State Unit} (same : shadow a = shadow b)
    (ip : a.RIP = b.RIP) (n : Nat) (k : Spend) {f : Addr → Bool}
    (taken : f a.RFLAGS = f b.RFLAGS) :
    record n k.use f a = record n k.use f b := by
  have h := recordFrom a n k f
  rw [taken,same,ip] at h
  exact h.trans (recordFrom b n k f).symm

omit [Kernel.Proofs.NetworkConfig] in
theorem rejoin (book : residue x.cpu = residue y.cpu) (ip : x.cpu.RIP = y.cpu.RIP)
    (regs : x.cpu.GPR = y.cpu.GPR) (fl : x.cpu.RFLAGS = y.cpu.RFLAGS) : CpuEq x y := by
  let fill := fun (t : X86.State Unit) (a : Addr) (r : Regs) (f : Addr) =>
    ({t with external := y.cpu.external, RIP := a, GPR := r, RFLAGS := f} : X86.State Ram)
  change fill (residue x.cpu) x.cpu.RIP x.cpu.GPR x.cpu.RFLAGS =
    fill (residue y.cpu) y.cpu.RIP y.cpu.GPR y.cpu.RFLAGS
  rw [book,ip,regs,fl]

theorem Aligned.reading_eq (h : Aligned x y) (pair : Pair J w e rx sig b i x y) (op : Form) :
    reading e sig op i x = reading (withRx e rx) sig op i y := by
  have oracle : (raiseSignal (sig i) x).cpu.oracle = (raiseSignal (sig i) y).cpu.oracle :=
    congrArg (·.oracle) (h.raise (sig i)).machine
  have tick : x.tsc = y.tsc := pair.clockL.trans pair.clockR.symm
  unfold reading sampleAt input busOf
  dsimp only
  rw [oracle,tick]

structure Issued (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Nat)
    (x l : PlatformState) (op : Form) : Prop where
  ready : SlotModel.HighCert.Ready w e l
  state : SlotModel.KernelState l
  book : residue l.cpu = op.book (eraseBus (input e (raiseSignal (sig i) x)))
  ip : l.cpu.RIP = (op.eval (view x) (reading e sig op i x)).pc
  regs : l.cpu.GPR = (op.eval (view x) (reading e sig op i x)).regs
  flags : l.cpu.RFLAGS = (op.eval (view x) (reading e sig op i x)).flags

theorem issue (site : SlotModel.Site pc op) (ip : x.cpu.RIP = pc)
    (guard : op.guard (view x)) (read : ∀ q, (op.eval (view x) q).write = .none)
    (ready : SlotModel.HighCert.Ready w e x) (state : SlotModel.KernelState x)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) x))
    {t : BusCpu} (bus : BusStep e (raiseSignal (sig i) x) t) :
    FilterStep (raiseSignal (sig i) x) t ∧
      Issued w e sig i x (complete e (raiseSignal (sig i) x) t).1 op := by
  let a := raiseSignal (sig i) x
  have ha := ready.raise (sig i)
  letI : Bindings := bindAt e a
  have origin : SlotModel.HighCert.Origin (fun _ => False) IngressFilter.readOnly (view x) pc op :=
    .direct site
  have mt : HighCert.Matches (fun _ => False) (view x) (view a) := by
    rw [view_raise]; exact .refl _
  obtain ⟨_,_,t',step,book,raw⟩ := origin.checked a.tsc rfl (input e a)
    (ha.cpuInput clear) ha.aperture ha.vmx ip mt guard
  have unique := RunSecurity.bus_unique (show BusStep e a t' from step) bus
  subst t'
  have tick : a.tsc = x.tsc := (raised_fields (sig i) x).2.1
  rw [tick] at raw
  obtain ⟨c,o,wit,post,_⟩ :=
    SlotModel.HighCert.ordinary ready state.segments clear origin ip (.refl _) guard
  obtain ⟨_,_,svc⟩ := wit.bus
  obtain ⟨eq,_⟩ := PlatformStepResult.next.inj (bus.retire.symm.trans svc.exactStep)
  subst c
  exact ⟨.read raw ha.core.priv (read _),post,wit.kernel state,book,raw.pc,raw.regs,raw.flags⟩

theorem Issued.residue_eq (left : Issued w e sig i x l op)
    (right : Issued w (withRx e rx) sig i y r op) (h : Aligned x y)
    (ip : x.cpu.RIP = y.cpu.RIP) (n : Nat) (k : Spend) (f : Addr → Bool)
    (book : op.book = record n k.use f) (taken : f x.cpu.RFLAGS = f y.cpu.RFLAGS) :
    residue l.cpu = residue r.cpu := by
  rw [left.book,right.book,book]
  refine recordEqual (h.raise (sig i)).machine ?_ n k ?_
  · rcases sig i with _ | (_ | _) <;> exact ip
  · rcases sig i with _ | (_ | _) <;> exact taken

end Kernel.Proofs.Direct.RunIngress

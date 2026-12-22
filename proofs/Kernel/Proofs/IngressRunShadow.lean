import Kernel.Proofs.IngressRunControl
import Kernel.Proofs.RunNmiFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def shadow {σ : Type} (s : X86.State σ) : X86.State Unit :=
  {residue s with Branch_Taken := false, Next_IP := 0}

structure Aligned (x y : PlatformState) : Prop where
  machine : shadow x.cpu = shadow y.cpu
  flags : clearStatusFlags x.cpu.RFLAGS = clearStatusFlags y.cpu.RFLAGS

variable {w : InitialWorld} {e e' : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y a z l r : PlatformState} {i : Nat} {o s u v : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem CpuEq.aligned (h : CpuEq x y) : Aligned x y := by
  have eq := congrArg shadow h
  have fl := congrArg (fun q => clearStatusFlags q.RFLAGS) h
  exact ⟨eq,fl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Aligned.pending (h : Aligned x y) : Resume.Pending x ↔ Resume.Pending y := by
  have eq : x.cpu.Current_Event = y.cpu.Current_Event := congrArg (·.Current_Event) h.machine
  unfold Resume.Pending
  rw [eq]

omit [Kernel.Proofs.NetworkConfig] in
theorem shadow_raise (h : shadow x.cpu = shadow y.cpu) (q : Option AsyncSignal) :
    shadow (raiseSignal q x).cpu = shadow (raiseSignal q y).cpu := by
  rcases q with _ | (_ | k)
  · exact h
  · exact congrArg (fun z => {z with Current_Event := .NMI_Event}) h
  · exact congrArg (fun z => {z with Current_Event := .Interrupt_Event, Interrupt_Vector := Int.ofNat k.val}) h

omit [Kernel.Proofs.NetworkConfig] in
theorem Aligned.raise (h : Aligned x y) (q : Option AsyncSignal) :
    Aligned (raiseSignal q x) (raiseSignal q y) := by
  refine ⟨shadow_raise h.machine q,?_⟩
  rcases q with _ | (_ | _) <;> exact h.flags

omit [Kernel.Proofs.NetworkConfig] in
theorem shadow_enter (h : shadow x.cpu = shadow y.cpu) (e e' : PlatformEnv) :
    shadow (RunNmi.enter (input e x)) = shadow (RunNmi.enter (input e' y)) :=
  congrArg (fun z => shadow (RunNmi.enter {z with external := (input e x).external})) h

omit [Kernel.Proofs.NetworkConfig] in
theorem shadow_leave (h : shadow x.cpu = shadow y.cpu) (e e' : PlatformEnv)
    (p q : X86.State Ram) :
    shadow (RunNmi.leave p (input e x)) = shadow (RunNmi.leave q (input e' y)) :=
  congrArg (fun z => shadow (RunNmi.leave p {z with external := (input e x).external})) h

omit [Kernel.Proofs.NetworkConfig] in
theorem shadow_cpu {t : BusCpu} (h : x.cpu = {t with external := x.cpu.external}) :
    shadow x.cpu = shadow t := by
  have eq := congrArg shadow h
  exact eq

theorem shadow_mid (h : shadow x.cpu = shadow y.cpu)
    (p : SlotModel.KernelPause w e sig i x a l o u)
    (q : SlotModel.KernelPause w e' sig i y z r s v) :
    shadow a.cpu = shadow z.cpu := by
  have left := shadow_cpu (SlotModel.stepCpu p.trip.enter (RunNmi.filterEnter p).1)
  have right := shadow_cpu (SlotModel.stepCpu q.trip.enter (RunNmi.filterEnter q).1)
  exact left.trans ((shadow_enter (shadow_raise h (sig i)) e e').trans right.symm)

theorem Aligned.resume (h : Aligned x y) (p : SlotModel.KernelPause w e sig i x a l o u)
    (q : SlotModel.KernelPause w e' sig i y z r s v) : Aligned l r := by
  have mid := shadow_mid h.machine p q
  have lf : l.cpu.RFLAGS = x.cpu.RFLAGS :=
    (SlotModel.Kept.resume p.before p.ready p.trip p.mx).2.flags
  have rf : r.cpu.RFLAGS = y.cpu.RFLAGS :=
    (SlotModel.Kept.resume q.before q.ready q.trip q.mx).2.flags
  refine ⟨?_,by rw [lf,rf]; exact h.flags⟩
  have eq := shadow_leave (shadow_raise mid (sig (i+1))) e e' x.cpu y.cpu
  exact (shadow_cpu p.returnCpu).trans (eq.trans (shadow_cpu q.returnCpu).symm)

inductive Spend
  | pure
  | bits (n : Nat)
  | load

def Spend.use : Spend → Use
  | .pure => .pure
  | .bits n => .bits n
  | .load => .load

omit [Kernel.Proofs.NetworkConfig] in
theorem shadow_pure (x : X86.State Unit) (n : Nat) (f : Addr → Bool) :
    shadow (record n .pure f x) =
      shadow (record n .pure (fun _ => false) (shadow x)) := by rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem shadow_bits (x : X86.State Unit) (n k : Nat) (f : Addr → Bool) :
    shadow (record n (.bits k) f x) =
      shadow (record n (.bits k) (fun _ => false) (shadow x)) := by rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem shadow_load (x : X86.State Unit) (n : Nat) (f : Addr → Bool) :
    shadow (record n .load f x) =
      shadow (record n .load (fun _ => false) (shadow x)) := by rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem shadow_record {x y : X86.State Unit} (h : shadow x = shadow y)
    (n : Nat) (cost : Spend) (f g : Addr → Bool) :
    shadow (record n cost.use f x) = shadow (record n cost.use g y) := by
  cases cost with
  | pure => exact (shadow_pure x n f).trans ((congrArg
      (fun z => shadow (record n .pure (fun _ => false) z)) h).trans (shadow_pure y n g).symm)
  | bits k => exact (shadow_bits x n k f).trans ((congrArg
      (fun z => shadow (record n (.bits k) (fun _ => false) z)) h).trans (shadow_bits y n k g).symm)
  | load => exact (shadow_load x n f).trans ((congrArg
      (fun z => shadow (record n .load (fun _ => false) z)) h).trans (shadow_load y n g).symm)

omit [Kernel.Proofs.NetworkConfig] in
theorem Aligned.recorded (h : Aligned x y) {f g : Addr → Bool} {n : Nat} {cost : Spend}
    (left : residue l.cpu = record n cost.use f {x.cpu with external := ()})
    (right : residue r.cpu = record n cost.use g {y.cpu with external := ()})
    (lf : clearStatusFlags l.cpu.RFLAGS = clearStatusFlags x.cpu.RFLAGS)
    (rf : clearStatusFlags r.cpu.RFLAGS = clearStatusFlags y.cpu.RFLAGS) : Aligned l r := by
  refine ⟨?_,lf.trans (h.flags.trans rf.symm)⟩
  change shadow (residue l.cpu) = shadow (residue r.cpu)
  rw [left,right]
  exact shadow_record h.machine n cost f g

omit [Kernel.Proofs.NetworkConfig] in
theorem Aligned.overwrite (h : Aligned x y) (fl : StatusFlags) :
    fl.store x.cpu.RFLAGS = fl.store y.cpu.RFLAGS := by
  apply rflags_eq_of
  · rw [clearStatusFlags_store,clearStatusFlags_store,h.flags]
  · rw [StatusFlags.ofRFLAGS_store,StatusFlags.ofRFLAGS_store]
  · simpa only [dfBit_store,dfBit_clearStatusFlags] using congrArg dfBit h.flags

end Kernel.Proofs.Direct.RunIngress

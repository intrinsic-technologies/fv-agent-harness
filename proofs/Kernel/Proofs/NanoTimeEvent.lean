import Kernel.Proofs.NanoTimeOrigin
import Kernel.Proofs.NanoTimeKeep
import Kernel.Proofs.NanoTimeHighSample

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b c : PlatformState} {i k a : Nat} {u : Fin 16}
variable {id va s ret p : Addr} {x y z : View} {m : Ram} {v : UInt8}
variable {J : Addr → UInt8 → Prop} {o : StepObs}

structure Event (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (a : Nat) : Prop where
  pc : (traceWith e sig model a).cpu.RIP = 0x2074f0
  clear : ¬ Resume.Pending (raiseSignal (sig a) (traceWith e sig model a))
  edge : Edge e sig a (traceWith e sig model a) (traceWith e sig model (a+1))
    (obsWith e sig model a)
  stores : storesAt e (raiseSignal (sig a) (traceWith e sig model a)) = []
  time : (traceWith e sig model a).tsc = e.clock.sample a
  low : (traceWith e sig model (a+1)).cpu.GPR[0] =
    ((e.clock.sample a).extractLsb' 0 32).setWidth 64
  high : (traceWith e sig model (a+1)).cpu.GPR[2] =
    ((e.clock.sample a).extractLsb' 32 32).setWidth 64

theorem Sample.event (sample : Sample J w e sig model a)
    (time : (traceWith e sig model a).tsc = e.clock.sample a) : Event e sig model a := by
  obtain ⟨pc,t,step⟩ := sample
  have trace : JournalTrace J w e sig a (traceWith e sig model a)
      (traceWith e sig model (a+1)) (obsWith e sig model a) := .issue step
  obtain ⟨_,ins,svc⟩ := step.bus
  have regs : (traceWith e sig model (a+1)).cpu.GPR =
      ClockRead.stamp t.regs (traceWith e sig model a).tsc :=
    (congrArg (·.GPR) svc.cpu).trans ins.raw.regs
  exact ⟨pc,step.clear,trace.edge,ins.log,time,
    by rw [regs,time]; simp [ClockRead.stamp],
    by rw [regs,time]; simp [ClockRead.stamp]⟩

def Authorized (m : Ram) (u : Fin 16) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (i k : Nat) (id va p : Addr) (v : UInt8) :=
  id.toNat ≤ 1 ∧ Accepts m u va ∧ ∃ a d, i+196 ≤ a ∧ Event e sig model a ∧
    d < 16 ∧ userByteAddress m u (va.toNat+d) true p ∧ v = timespecByte e k a id d

omit [Kernel.Proofs.NetworkConfig] in
theorem Authorized.target (h : Authorized m u e sig model i k id va p v) :
    Target m u e k id va p v := by
  obtain ⟨_,_,a,d,_,_,hd,addr,byte⟩ := h
  exact ⟨a,d,hd,addr,byte⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Authorized.protect (hw : valid w) :
    HighCert.Protects w (Authorized m u e sig model i k id va) :=
  fun _ _ h => Target.protect hw _ _ h.target

omit [Kernel.Proofs.NetworkConfig] in
theorem Prepared.authorize (h : Prepared u x y) (im : UserState.Image x.ram)
    (base : ClockBase e sig model k y.ram) (sel : selector y = id) (dst : destination y = va)
    (valid : (selector y).toNat ≤ 1) (good : Writable u y)
    (lo : i+196 ≤ a) (read : Event e sig model a)
    (r : Request u s ret y (e.clock.sample a) z) :
    ∀ p v, Direct.HighCopy.RxLog z.ram u (destination y) (s+16) 16 p v →
      Authorized x.ram u e sig model i k id va p v := by
  intro p v log
  obtain ⟨d,hd,addr,byte⟩ := r.log log
  rw [sel] at valid
  refine ⟨valid,(h.accepts dst).mp good,a,d,lo,read,hd,?_,byte.trans (base.field sel a d)⟩
  have fr : Frame (c6iMetalLayout.slotTables u).contains x.ram y.ram :=
    h.tables.mono fun _ hp => (UserState.PageReads.slot hp).1
  have walk : walkUserVa y.ram (c6iMetalLayout.slotPml4 u) (va.toNat+d) =
      walkUserVa x.ram (c6iMetalLayout.slotPml4 u) (va.toNat+d) :=
    (im.slots u).holds.walk_frame fr _ _ _ _
  unfold userByteAddress at addr
  rw [dst,walk] at addr
  exact addr

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys

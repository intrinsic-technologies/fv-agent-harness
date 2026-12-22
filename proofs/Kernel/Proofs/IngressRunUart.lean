import Kernel.Proofs.ConsoleRunLive
import Kernel.Proofs.IngressRunBar
import Kernel.Proofs.IngressRunCuts
import Kernel.Proofs.LocalInv

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 310000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b a z : PlatformState} {k : Nat} {I : Invariant}
  {t u : BusCpu} {o : StepObs} {op : Console.Op}

omit [Kernel.Proofs.NetworkConfig] in
theorem uartPublic (p : Addr) (hp : UartMemory p) : ¬ Excluded p := by
  change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at hp
  exact above_public (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem uartKeep (issue : Console.Issued op e (raiseSignal (sig k) x) t) :
    Frame Excluded x.cpu.external t.external.ram := by
  have keep := issue.frame
  rw [(raised_fields (sig k) x).2.2.2.2.1] at keep
  exact keep.mono fun p hp hu => uartPublic p hu hp

theorem Pair.uartTwin (h : Pair FilterControl w e rx sig b k x y)
    (same : CpuEq x y) (issue : Console.Issued op e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Twin x y t u := by
  have l := raised_fields (sig k) x
  have r := raised_fields (sig k) y
  have agree : AgreeOutside Excluded (raiseSignal (sig k) y).cpu.external
      (raiseSignal (sig k) x).cpu.external := by
    rw [l.2.2.2.2.1,r.2.2.2.2.1]
    exact fun p hp => (h.ram.1 p hp).symm
  obtain ⟨v,step,rel⟩ := issue.replay (RunSecurity.replacement agree) support_public uartPublic
  have clock := (l.2.1.trans h.clockL).trans (r.2.1.trans h.clockR).symm
  have index := (l.2.2.1.trans h.indexL).trans (r.2.2.1.trans h.indexR).symm
  have eq := same.raise (sig k)
  unfold CpuEq at eq
  have actual : BusStep (withRx e rx) (raiseSignal (sig k) y) v := by
    unfold BusStep
    rw [← clock,← index,← eq]
    exact step
  have unique := RunSecurity.bus_unique actual right
  subst v
  refine ⟨rel.agree.cpu,rel.agree.uart,rel.journal,?_⟩
  intro p
  by_cases excluded : Excluded p
  · refine .inr ⟨uartKeep issue p excluded,?_⟩
    rw [← r.2.2.2.2.1]
    exact rel.untouched p excluded
  · exact .inl (rel.agree.ram p excluded)

theorem Context.uartEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (ready : Live.Ready w e x)
    (svc : Console.Serviced op w e (raiseSignal (sig k) x) z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  apply ctx.splitFilter left right
  intro normal
  have same : CpuEq x y := normal.elim And.left And.left
  obtain ⟨v,issue,_⟩ := svc.issued
  have eq := RunSecurity.bus_unique issue.step left
  subst v
  have free := (congrArg (fun q => q.Event_Blocked.NMI_BLOCKED) issue.raw.fixed).trans
    (ready.raise (sig k)).cpu.free
  exact ctx.twinAfter same left right (ctx.pair.uartTwin same issue right)
    (pre.frame (uartKeep issue)) (.inl free)

end Kernel.Proofs.Direct.RunIngress

import Kernel.Proofs.IngressRunBootMemory
import Kernel.Proofs.KeyIstScrub

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions KeyHandoff
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b c : PlatformState} {k j : Nat} {I : Invariant} {t u : BusCpu} {o : StepObs}

private theorem scrubLog {s : BusCpu} {other : Uart.Bus} (hj : j < 5)
    (h : Realizes s t (scrubEffect j s))
    (alt : Realizes {s with external := other} u (scrubEffect j s))
    (book : residue t = residue u)
    (lmem : s.external.ram = x.cpu.external) (rmem : other.ram = y.cpu.external)
    (log : s.external.storesRev = other.storesRev)
    (out : s.external.writesRev = other.writesRev) : Twin x y t u := by
  have ht : t.external = memStore s.external (scrubAddr j) 0#64 := h.bus
  have hu : u.external = memStore other (scrubAddr j) 0#64 := alt.bus
  have low := (scrubInside hj).1
  have wr := BusMemory.exact_log s.external (scrubAddr j) 0#64 low
  have wr' := BusMemory.exact_log other (scrubAddr j) 0#64 low
  refine ⟨h.full alt book,?_,?_,?_⟩
  · rw [ht,hu,wr.2,wr'.2,out]
  · rw [ht,hu,wr.1,wr'.1,log]
  · rw [ht,hu,bus_store_ram,bus_store_ram,lmem,rmem]
    exact Copy.write_byte (.store (scrubAddr j) 0#64) x y

variable [Kernel.Proofs.NetworkConfig]

theorem Context.scrubTwin (ctx : Context I FilterControl w e rx sig b k x y)
    (same : CpuEq x y) (ready : Live.Ready w e x)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) x))
    (issue : ScrubIssue e (raiseSignal (sig k) x) j t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) : Twin x y t u := by
  let a := raiseSignal (sig k) x
  let d := raiseSignal (sig k) y
  letI : Bindings := bindAt e a
  let alt := (input (withRx e rx) d).external
  have l := raised_fields (sig k) x
  have r := raised_fields (sig k) y
  have clock : a.tsc = d.tsc := (l.2.1.trans ctx.pair.clockL).trans (r.2.1.trans ctx.pair.clockR).symm
  have lm : a.cpu.external = x.cpu.external := l.2.2.2.2.1
  have rm : d.cpu.external = y.cpu.external := r.2.2.2.2.1
  have fr : Frame Support a.cpu.external d.cpu.external := by
    rw [lm,rm]
    exact fun p hp => (ctx.pair.ram.1 p (support_public p hp)).symm
  have cpu := (ready.raise (sig k)).cpu.cpuInput clear
  have back := Nmi.Context.backed ((ctx.otherLive same ready).raise (sig k)).context
  obtain ⟨v,step,bk,raw⟩ := scrubCpu issue.slot (cpu.alternate alt fr) back issue.pc
  have eq : {a.cpu with external := d.cpu.external} = d.cpu := same.raise (sig k)
  have actual : BusStep (withRx e rx) d v := by
    unfold BusStep
    rw [← clock,← eq]
    exact step
  have uniq := RunSecurity.bus_unique actual right
  subst v
  exact scrubLog (other := alt) issue.slot issue.raw raw (issue.book.trans bk.symm) lm rm rfl rfl

theorem Context.scrubEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : ScrubCheck w e sig k x c o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  cases step with
  | store hit =>
    apply ctx.splitFilter left right
    intro normal
    have same := normal.elim And.left And.left
    obtain ⟨v,issue,_⟩ := hit.actual
    have eq := RunSecurity.bus_unique issue.uniform.1 left
    subst v
    have twin := ctx.scrubTwin same hit.before hit.clear issue right
    refine ctx.twinAfter same left right twin ?_ (.inl ?_)
    · rw [issue.ram,(raised_fields (sig k) x).2.2.2.2.1]
      exact pre.write (.store _ 0#64)
    · exact (congrArg (fun q => q.Event_Blocked.NMI_BLOCKED) issue.raw.fixed).trans
        (hit.before.raise (sig k)).cpu.free
  | enter ready trip => exact ctx.quietEffects pre (.enter ready trip) left right
  | leave trip => exact ctx.quietEffects pre (.leave trip) left right

theorem scrubJournal (step : ScrubCheck w e sig k x c o) :
    x.cpu.CPL = 0 ∧ MacLog.Replays e (raiseSignal (sig k) x) := by
  cases step with
  | store hit =>
    obtain ⟨_,issue,_⟩ := hit.actual
    exact ⟨hit.before.cpu.core.priv,MacLog.Replays.realizes issue.uniform.1 issue.raw⟩
  | enter ready trip =>
    exact ⟨ready.cpu.core.priv,.pushes trip.uniformEnter.1 _ (Nmi.enter_bus e _)⟩
  | leave trip =>
    exact ⟨NicExec.Quiet.ring (.leave trip),.unchanged trip.uniformLeave.1 rfl⟩

end Kernel.Proofs.Direct.RunIngress

import Kernel.Proofs.IngressRunQuiet
import Kernel.Proofs.HighCertWitness
import Kernel.Proofs.UserCopyRunPairTrace

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b c : PlatformState} {k : Nat} {I : Invariant}
  {t u : BusCpu} {o : StepObs} {z : View} {pc : Addr} {op : Form}
  {D : Addr → Prop} {L : Addr → UInt8 → Prop}

private theorem bootLog {s : BusCpu} {other : Uart.Bus} {eff : Effect}
    (h : Realizes s t eff) (j : Realizes {s with external := other} u eff)
    (r : residue t = residue u) (al : HighCert.Allowed s.external.ram eff.write)
    (lmem : s.external.ram = x.cpu.external) (rmem : other.ram = y.cpu.external)
    (log : s.external.storesRev = other.storesRev)
    (out : s.external.writesRev = other.writesRev) : Twin x y t u := by
  have wr := al.log s.external
  have wr' := al.log other
  refine ⟨h.full j r,?_,?_,?_⟩
  · rw [h.bus,j.bus,wr.2,wr'.2,out]
  · rw [h.bus,j.bus,wr.1,wr'.1,log]
  · rw [h.bus,j.bus,Write.projection,Write.projection,lmem,rmem]
    exact Copy.write_byte _ _ _

variable [Kernel.Proofs.NetworkConfig]

theorem Pair.bootTwin (h : Pair FilterControl w e rx sig b k x y) (same : CpuEq x y)
    (wit : HighCert.Witness D L w e sig k x c o z pc op)
    (read : Copy.Agree D x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) : Twin x y t u := by
  let a := raiseSignal (sig k) x
  let d := raiseSignal (sig k) y
  letI : Bindings := bindAt e a
  have l := raised_fields (sig k) x
  have r := raised_fields (sig k) y
  have clock : a.tsc = d.tsc := (l.2.1.trans h.clockL).trans (r.2.1.trans h.clockR).symm
  have ready := wit.ready.raise (sig k)
  have cpu := ready.cpuInput wit.clear
  have mt : HighCert.Matches D z (view a) := by rw [view_raise]; exact wit.same
  obtain ⟨allowed,_,t',step,book,raw⟩ :=
    wit.site.checked a.tsc rfl (input e a) cpu ready.backed ready.cpu.vmx wit.ip mt wit.guard
  have uniq : t' = t := RunSecurity.bus_unique (e := e) (a := a) step left
  subst t'
  let alt := (input (withRx e rx) d).external
  let s := {input e a with external := alt}
  have lm : a.cpu.external = x.cpu.external := l.2.2.2.2.1
  have rm : d.cpu.external = y.cpu.external := r.2.2.2.2.1
  have fr : Frame Support a.cpu.external d.cpu.external := by
    rw [lm,rm]
    exact fun p hp => (h.ram.1 p (support_public p hp)).symm
  have back : FlowCert.DmaBacked d.cpu.external := by
    rw [rm]
    exact fun p hp => (h.extra.backing p).mpr (wit.ready.backed p hp)
  have rel : HighCert.Matches D (view a) (project s) := by
    refine ⟨rfl,rfl,rfl,?_⟩
    change Frame (HighCert.Support D) a.cpu.external d.cpu.external
    rw [lm,rm]
    exact h.copySupport read
  obtain ⟨_,_,u',step',book',raw'⟩ :=
    wit.site.checked a.tsc rfl s (cpu.alternate alt fr) back ready.cpu.vmx wit.ip (mt.trans rel) wit.guard
  have eq : {a.cpu with external := d.cpu.external} = d.cpu := same.raise (sig k)
  have actual : BusStep (withRx e rx) d u' := by
    unfold BusStep
    rw [← clock,← eq]
    exact step'
  have uniq' := RunSecurity.bus_unique actual right
  subst u'
  exact bootLog (other := alt) raw raw' (book.trans book'.symm) allowed lm rm rfl rfl

theorem Context.bootMemoryEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (wit : HighCert.Witness D L w e sig k x c o z pc op)
    (read : Copy.Agree D x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  apply ctx.splitFilter left right
  intro normal
  have same := normal.elim And.left And.left
  have twin := ctx.pair.bootTwin same wit read left right
  obtain ⟨v,issue,_⟩ := wit.bus
  have eq := RunSecurity.bus_unique issue.uniform.1 left
  subst v
  refine ctx.twinAfter same left right twin ?_ (.inl ?_)
  · rw [issue.ram,(raised_fields (sig k) x).2.2.2.2.1]
    exact pre.write _
  · exact (congrArg (fun q => q.Event_Blocked.NMI_BLOCKED) issue.raw.fixed).trans
      (wit.ready.raise (sig k)).cpu.free

end Kernel.Proofs.Direct.RunIngress

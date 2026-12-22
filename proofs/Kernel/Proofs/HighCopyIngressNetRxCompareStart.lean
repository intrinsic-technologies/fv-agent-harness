import Kernel.Proofs.IngressRunBoundary
import Kernel.Proofs.IngressRunMaskActual

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b : PlatformState} {j rank h : Nat} {I : Invariant}
  {pkt : RxCompletion} {live ds : List RxCompletion}

theorem Context.compareEntry (ctx : Context I FilterControl w e rx sig b j x y)
    (same : CpuEq x y) (start : FilterEntry w e sig b j x)
    (other : RunService.Running (withRx e rx) sig b j rank ds y)
    (reading : RunService.Reading e sig b h pkt live j x) :
    Comparing w e rx sig b (IngressFilter.callPCs pkt.len) j x y := by
  obtain ⟨p,c,cs,whole,active,ends,flag,data,len⟩ := start.packet
  obtain ⟨_,run⟩ := active
  have current := run.ring.current.1
  obtain ⟨ranks,d,_,d',tail',f,g,bit,hc,hd,read⟩ :=
    ctx.ringRead run.ring other.ring current.ready
  have eq : c = d := (List.cons.inj hc).1
  subst d
  subst ds
  subst rank
  obtain ⟨_,seen⟩ := reading
  have head := (ctx.pair.queueRank seen.ring other.ring).1
  subst h
  have size : c.len = pkt.len :=
    (ctx.pair.fields current (ctx.pair.descriptor seen.ring.current.1)
      run.ring.current.2.small seen.ring.current.2.small
      (by have := run.ring.current.2.fits; omega)
      (by have := seen.ring.current.2.fits; omega)).2.1
  have hits : bit = whole := by
    have hh := read.completeLeft.trans (current.whole.trans ends.symm)
    cases bit <;> cases whole <;> simp at hh ⊢
  subst bit
  rw [← size, ← read.len]
  exact Comparing.start ctx.pair same read flag start.ready (ctx.otherReady same start.ready)
    start.state (same.kernel start.state) run.reading other.reading start.installed start.ip
    data start.config (len.trans read.len.symm) start.stack start.ret

end Kernel.Proofs.Direct.RunIngress

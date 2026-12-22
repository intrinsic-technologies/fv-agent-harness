import Kernel.Proofs.BootBookState
import Kernel.Proofs.BootPairContext
import Kernel.Proofs.InterruptReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot (Suffix)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State} {original : Ram}
  {x y start model : PlatformState} {u v : BusCpu} {sig : SignalSchedule} {k : Nat}
  {J : Relation} {op : Form}

open InterruptReplay (Uniform)

theorem issueBook {e : PlatformEnv} {b : PlatformState}
    (ready : CpuBoundary w e b) (clear : ¬ Resume.Pending b)
    (site : Site b.cpu.RIP op) (guard : op.guard (view b)) :
    let eff := op.eval (view b) (sampleAt (input e b) op.bytes.length b.tsc)
    ∃ t, Uniform e b t ∧ residue t = op.book (eraseBus (input e b)) ∧
      eff.write.allowed ∧ Realizes (input e b) t eff := by
  letI : Bindings := bindAt e b
  have cpu := ready.cpuInput clear
  obtain ⟨allowed,t,step,book,raw⟩ :=
    site.checked b.tsc rfl (input e b) cpu ready.vmx site.bytes guard
  refine ⟨t,⟨step,?_⟩,book,allowed,raw⟩
  intro m status P sep same
  have apart : ∀ p, Support p → ¬ P p := fun p hp => sep p (.inl hp)
  obtain ⟨z,u,hz,hu,rel⟩ := Site.replay (s := input e b) site b.tsc rfl ready.vmx cpu
    guard ⟨m,status,[],[]⟩ apart same rfl rfl
  have unique : z = t := StepResult.next.inj (Option.some.inj (hz.symm.trans step))
  subst z
  exact ⟨u,hu,rel⟩

theorem Rel.issueUniform (r : Rel w s original x y) (suffix : Suffix source tail s)
    (ready : CpuBoundary w tail y) (clear : ¬ Resume.Pending y)
    (site : Site y.cpu.RIP op) (stable : TraceStable op) (guard : op.guard (view y)) :
    ∃ u v, Uniform source x u ∧ Uniform tail y v ∧ BusPair w s original u v := by
  have pc : x.cpu.RIP = y.cpu.RIP := r.matches.pc
  have actual : Site x.cpu.RIP op := pc.symm ▸ site
  obtain ⟨g,eq⟩ := site.stable r.matches guard
  obtain ⟨u,left,lbook,_,lraw⟩ := issueBook (r.cpuBoundary suffix ready) (r.clear clear) actual g
  obtain ⟨v,right,rbook,allowed,rraw⟩ := issueBook ready clear site guard
  rw [eq,r.sample source tail op.bytes.length] at lraw
  exact ⟨u,v,left,right,BusPair.ofEffects r lraw rraw allowed (r.book stable lbook rbook)⟩

theorem Context.issueUniform (h : Context w s source tail start model sig J k x y)
    (ready : CpuBoundary w tail (raiseSignal (sig k) y))
    (clear : ¬ Resume.Pending (raiseSignal (sig k) y))
    (site : Site (raiseSignal (sig k) y).cpu.RIP op)
    (stable : TraceStable op) (guard : op.guard (view (raiseSignal (sig k) y))) :
    ∃ u v, Uniform source (raiseSignal (sig k) x) u ∧ Uniform tail (raiseSignal (sig k) y) v ∧
      BusPair w s start.cpu.external u v :=
  (h.rel.raise (sig k)).issueUniform h.suffix ready clear site stable guard

theorem Context.issue (h : Context w s source tail start model sig J k x y)
    (ready : CpuBoundary w tail (raiseSignal (sig k) y))
    (clear : ¬ Resume.Pending (raiseSignal (sig k) y))
    (site : Site (raiseSignal (sig k) y).cpu.RIP op)
    (stable : TraceStable op) (guard : op.guard (view (raiseSignal (sig k) y))) :
    ∃ u v, BusStep source (raiseSignal (sig k) x) u ∧ BusStep tail (raiseSignal (sig k) y) v ∧
      BusPair w s start.cpu.external u v ∧ CpuNoMmioReads w source (raiseSignal (sig k) x) := by
  obtain ⟨u,v,left,right,bus⟩ := h.issueUniform ready clear site stable guard
  exact ⟨u,v,left.1,right.1,bus,left.noMmio ready.world⟩

theorem Context.issueRetirement (h : Context w s source tail start model sig J k x y)
    (ready : CpuBoundary w tail (raiseSignal (sig k) y))
    (clear : ¬ Resume.Pending (raiseSignal (sig k) y))
    (site : Site (raiseSignal (sig k) y).cpu.RIP op)
    (stable : TraceStable op) (guard : op.guard (view (raiseSignal (sig k) y)))
    (extra : ∀ u v, BusStep source (raiseSignal (sig k) x) u →
      BusStep tail (raiseSignal (sig k) y) v → BusPair w s start.cpu.external u v →
      J (k+1) (complete source (raiseSignal (sig k) x) u).1
        (complete tail (raiseSignal (sig k) y) v).1) :
    ∃ u v, Retirement w s start.cpu.external source tail sig J k x y u v := by
  obtain ⟨u,v,left,right,bus,mmio⟩ := h.issue ready clear site stable guard
  exact ⟨u,v,left,right,bus,fun _ => mmio,extra u v left right bus⟩

end Kernel.Proofs.Direct.BootPair

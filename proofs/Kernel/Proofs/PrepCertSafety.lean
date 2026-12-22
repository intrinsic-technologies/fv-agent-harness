import Kernel.Proofs.PrepCertBoundary
import Kernel.Proofs.LoaderSpanPrefix
import Kernel.Proofs.PrepNmiEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {w : InitialWorld} {l : Loader} {s t : GrubBoot.State} {m original : Ram}
variable {d : Effect} {a : Option AsyncSignal} {pc : Addr} {op : Form}

theorem Permit.preserve {wr : Write} (h : Permit w l wr) (g : Allowed wr)
    (pre : PrefixRamPreserved pin w l original m) :
    PrefixRamPreserved pin w l original (wr.ram m) := by
  cases wr with
  | none => exact pre
  | @store n addr v =>
    have bound : addr.toNat + n / 8 ≤ 2^64 := g.1.1
    apply LoaderSpan.store pre
    intro i hi
    have add := addr_sum addr i (by omega)
    rcases h (addr + BitVec.ofNat 64 i) (by omega) (by omega) with ok | ⟨ok,rfl⟩
    · exact .inl ok
    · exact .inr ⟨ok,by simp [storedByte]⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Site.active (site : Site pc op) (ip : s.cpu.RIP = pc) : terminal s = false := by
  cases h : terminal s with
  | false => rfl
  | true =>
    rcases PrepPlan.terminal_iff.mp h with hi | hi
    · exact (site.running.1 (ip.symm.trans hi)).elim
    · exact (site.running.2 (ip.symm.trans hi)).elim

theorem Realizes.safe (rt : Realizes (raiseCpuSignal a s.cpu) t.cpu d)
    (pre : PrepPlan.Safe w l original s) (g : Allowed d.write)
    (text : inText d.pc) (ok : Permit w l d.write) : PrepPlan.Safe w l original t := by
  have cpl : t.cpu.CPL = (raiseCpuSignal a s.cpu).CPL := congrArg (·.CPL) rt.fixed
  refine ⟨?_,rt.pc.symm ▸ text,?_⟩
  · rw [cpl]
    rcases a with _ | (_ | v) <;> exact pre.ring
  · rw [rt.ram]
    apply ok.preserve g
    rcases a with _ | (_ | v) <;> exact pre.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem Realizes.context {cpu after : X86.State Ram} (rt : Realizes cpu after d)
    (g : Allowed d.write) (ctx : PrepNmi.Context false cpu) : PrepNmi.Context false after := by
  refine ctx.transfer rt.fixed ((rt.frame g).1.mono ?_) (rt.frame g).2 (by intro h; cases h)
  intro p hp
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1202034 at hp
  exact .inr (.inr ⟨hp.1,by omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem restored {s t : GrubBoot.State} (h : PrepNmi.Restored false s t) :
    Matches (project s.cpu) (project t.cpu) :=
  ⟨h.ip,h.gpr,h.flags,h.frame⟩

end Kernel.Proofs.Direct.PrepCert

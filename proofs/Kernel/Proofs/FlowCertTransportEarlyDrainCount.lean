import Kernel.Proofs.FlowCertTransportEarlyAckDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.Drain
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

early_guard_full Kernel.Proofs.Direct.NicBar.Drain.Counter.decGuard
early_guard_full Kernel.Proofs.Direct.NicBar.Drain.Counter.fullGuard

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {p more stop : Addr}

theorem drainCountKept (code : Drain.Counter p more stop) (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e x) (ip : x.cpu.RIP = more)
    (count : x.cpu.GPR[1] = bump (n+1)) (bound : n < 16) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (Counted w e sig p stop n i x) := by
  have cert := Local.Kernel.Proofs.Direct.NicBar.Drain.Counter.decGuard (v := view x) code ip count bound
  apply (groupRegistersKept (i := i) (sig := sig) he ready cert.direction
    (fun _ post => post.2.2)).plan.bind
  rintro k a ⟨part,v,⟨pc,regs,_⟩,mt⟩
  have eq : a.cpu.GPR = Vector.set x.cpu.GPR 1 (bump n) := mt.regs.trans regs
  by_cases done : n = 0
  · have last := Local.Kernel.Proofs.Direct.NicBar.Drain.Counter.fullGuard (v := view a) code (mt.pc.trans (pc.trans (ite_eq_left done)))
    apply (groupRegistersKept (i := k) (sig := sig) he part.ready last.direction
      (fun _ post => post.2.2)).plan.weaken
    rintro j y ⟨tail,u,⟨exit,after,_⟩,matchesY⟩
    have final : y.cpu.GPR = Vector.set a.cpu.GPR 2 2 := matchesY.regs.trans after
    refine ⟨part.trans tail,?_,?_,(matchesY.pc.trans exit).trans (ite_eq_left done).symm,?_⟩
    · intro t ht free
      simp at free
      simp (disch := omega) only [final,eq,Vector.getElem_set_ne]
    · simp [final,eq]
    · intro _
      simp [final]
  refine .here ⟨part,?_,?_,(mt.pc.trans (pc.trans (ite_eq_right done))).trans
    (ite_eq_right done).symm,fun zero => (done zero).elim⟩
  · intro t ht free
    simp at free
    simp (disch := omega) only [eq,Vector.getElem_set_ne]
  · simp [eq]

end Kernel.Proofs.Direct.NetRun.Early

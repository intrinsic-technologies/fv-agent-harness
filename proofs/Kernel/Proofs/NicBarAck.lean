import Kernel.Proofs.NicBarResidual
import Kernel.Proofs.NicBarEventLink
import Kernel.Proofs.NicBarAenqHead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.World
set_option autoImplicit false
set_option maxHeartbeats 300000

def AckPc (pc : Addr) : Prop :=
  pc = KernelLinkMap.pinned.aenqAckWrite1Pc ∨ pc = KernelLinkMap.pinned.aenqAckWrite2Pc

structure Acknowledged (s : TraceStates) (obs : TraceEvents) (k h : Nat) : Prop where
  ring : (s k).cpu.CPL = 0
  pc : AckPc (s k).cpu.RIP
  event : (⟨Reg.aenqHead,(h+16).toUInt32⟩ : MmioWriteEvent) ∈ (obs k).mmioWrites

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j h : Nat} {pc : Addr} {src : Source}

theorem Credit.drainWrites (credit : Credit w e sig pc src h i x j y) :
    Span e sig (fun _ _ _ r => DrainWrites r) i x j y := by
  obtain ⟨k,a,o,rfl,path,ret,ev⟩ := credit.observed
  exact .snoc (path.map fun _ _ _ _ _ irq => .inl irq.tracked.quiet.2.2)
    ret.edge (.inr ⟨_,ev⟩)

theorem Credit.ack (credit : Credit w e sig pc src h i x j y)
    (actual : traceWith e sig b i = x) (cov : CoveredPrefix e sig b i)
    (ip : AckPc x.cpu.RIP) :
    ∃ k, i ≤ k ∧ j = k+1 ∧ Acknowledged (traceWith e sig b) (obsWith e sig b) k h := by
  obtain ⟨t,z,r,idx,resume,mt,_,_⟩ := credit.result.last
  obtain ⟨k,a,o,rfl,path,ret,ev⟩ := credit.observed
  obtain rfl : k = t := Nat.succ.inj idx
  obtain ⟨covered,atK,_⟩ := path.traced actual cov
  obtain ⟨_,_,log⟩ := ret.edge.actual atK covered
  have same : a = z := atK.symm.trans (resume.traced actual cov).2.1
  have rip : z.cpu.RIP = x.cpu.RIP := mt.pc
  refine ⟨_,path.fold (fun l _ => i ≤ l) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev),rfl,?_,?_,?_⟩
  · rw [atK]
    exact ret.before.cpu.core.priv
  · rw [atK,same,rip]
    exact ip
  · rw [log,ev]
    exact List.mem_cons_self

end Kernel.Proofs.Direct.NicBar

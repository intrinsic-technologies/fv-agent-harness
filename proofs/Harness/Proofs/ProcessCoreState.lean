import Harness.Proofs.ProcessCoreResume

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine X86Proofs Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Platform Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Controller.Dispatch
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)
variable {known : Nat → Bool} {s : CPU} {x y : PlatformState} {r : KernelRun} {j k n : Nat} {ed : Edition}

private theorem status_rf {a b : BitVec 64}
    (eq : BitVec.and a (~~~RF_MASK) = BitVec.and b (~~~RF_MASK)) : status a = status b := by
  have keep := congrArg (fun f : BitVec 64 => f &&& 0xcd5) eq
  change (a &&& ~~~RF_MASK) &&& 0xcd5 = (b &&& ~~~RF_MASK) &&& 0xcd5 at keep
  rw [BitVec.and_assoc,BitVec.and_assoc] at keep
  exact keep

theorem Aligned.nmi (h : Aligned known x s) (same : ResumesAs x.cpu y.cpu)
    (stable : Unchanged 2 x y) : Aligned known y s := by
  obtain ⟨_,ip,regs,flags,fp,_⟩ := same
  refine ⟨ip.trans h.ip,?_,?_,h.mem.unchanged stable,?_,fp.2.2.1.trans h.mxcsr⟩
  · intro i hi
    rw [regs]
    exact h.regs i hi
  · intro i hi
    apply Eq.trans _ (h.flags i hi)
    exact congrArg (fun f : BitVec 64 => f.getLsbD i) (status_rf flags)
  · intro g
    rw [fp.1]
    exact h.xmm g

def withVectors (s : CPU) (x : PlatformState) : CPU :=
  {s with
    MXCSR := x.cpu.MXCSR
    oracle := x.cpu.oracle
    ZMM := Vector.ofFn fun g : Fin 32 =>
      xmmMerge (x.cpu.ZMM[g.val].extractLsb' 0 128) s.ZMM[g.val]}

theorem vectors_fixed : fixedPart (withVectors s x) = fixedPart s := by
  have hz : (withVectors s x).ZMM.map xmmClear = s.ZMM.map xmmClear := by
    apply Vector.ext
    intro i hi
    simp only [withVectors,Vector.getElem_map,Vector.getElem_ofFn,xmmClear_xmmMerge]
  unfold fixedPart
  rw [hz]
  simp only [withVectors,beforeFetch,resetStepFields]

theorem vectors_aligned (ip : x.cpu.RIP = s.RIP) (regs : LowRegs x s)
    (flags : status x.cpu.RFLAGS = status s.RFLAGS) (mem : Memory x s) :
    Aligned (fun _ => true) x (withVectors s x) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ip.trans (by kernel_rfl)
  · intro i hi
    exact (regs i hi).trans (by kernel_rfl)
  · intro i _
    exact congrArg (fun f : BitVec 64 => f.getLsbD i) (flags.trans (by kernel_rfl))
  · intro v hit
    exact ⟨(mem v hit).1,Eq.trans (by kernel_rfl) (mem v hit).2⟩
  · intro g
    simp only [withVectors,Vector.getElem_ofFn]
    have eq := xmmMerge_setWidth ((x.cpu.ZMM[g.val]'(by omega)).extractLsb' 0 128)
      (s.ZMM[g.val]'(by omega))
    rw [BitVec.setWidth_eq_extractLsb' (by decide)] at eq
    exact eq.symm
  · kernel_rfl

end JobChannel.HTTPS.Agent.ProcessCore

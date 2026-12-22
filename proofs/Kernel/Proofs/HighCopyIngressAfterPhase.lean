import Kernel.Proofs.HighCopyIngressAfterCleanup
import Kernel.Proofs.NetRunReadyStep
import Kernel.Proofs.IngressRunRing

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.IngressFilter (Low)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

omit [Kernel.Proofs.NetworkConfig] in
theorem probeLocalAt (p : Addr) (code : List UInt8) (k bits : Nat) (am : AddrMode) (v : BitVec bits) :
    Direct.HighCert.Local (fun q => ∃ i, i < bits/8 ∧ q = p + bump i)
      (probe p code k bits am v) := by
  apply Direct.HighCert.Form.local_of_mem
  intro x m fr g
  change Low x.ram (x.ea am k) p (bits/8) at g
  have stable : ∀ i < bits/8, Direct.HighCert.Dma (p+bump i) →
      ∃ j, j < bits/8 ∧ p + bump i = p + bump j := fun i hi _ => ⟨i,hi,rfl⟩
  have other := g.read.transfer (fun _ => id) stable fr
  refine ⟨⟨g.eq,g.bounds,other.present⟩,fun q => ?_⟩
  simp only [probe,Direct.HighCert.Region.load (n := bits) g.read stable fr]

omit [Kernel.Proofs.NetworkConfig] in
theorem test32LocalAt (p : Addr) (am : AddrMode) (v : BitVec 32) :
    Direct.HighCert.Local (fun q => ∃ i, i < 4 ∧ q = p + bump i) (test32 p am v) :=
  probeLocalAt p (0xf7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)) (6+am.tail.length) 32 am v

end Kernel.Proofs.Direct.SlotModel.NetRun

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def phaseSel (h : Nat) (q : Addr) : Prop := ∃ i, i < 4 ∧ q = bump (RunService.cqBase h) + bump i

omit [Kernel.Proofs.NetworkConfig] in
theorem phaseSite (h : Nat) :
    SlotModel.HighCert.Site (phaseSel h) 0x2096b2 (SlotModel.NetRun.Ready.phaseOp h) := by
  have s := SlotModel.NetRun.ip2096b2 (bump (RunService.cqBase h))
  have loc : Direct.HighCert.Local (phaseSel h) (SlotModel.NetRun.Ready.phaseOp h) :=
    SlotModel.NetRun.test32LocalAt (bump (RunService.cqBase h)) (.base 1 (.d32 0x1605000)) 0x1000000
  exact ⟨s.checked,loc,s.bytes,s.trace,s.present⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem phasePublic (h : Nat) {q : Addr} (sel : phaseSel h q) : ¬ Excluded q := by
  obtain ⟨i,hi,rfl⟩ := sel
  have eq : bump (RunService.cqBase h) + bump i = BitVec.ofNat 64 (RunService.cqBase h + i) := by
    unfold bump
    exact (BitVec.ofNat_add (RunService.cqBase h) i).symm
  rw [eq]
  exact cq_public h i (.inl (by omega))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x c : PlatformState} {k h : Nat} {o : StepObs}

theorem phaseCopyRead (h : Nat) : CopyRead w e sig b k (phaseSel h) :=
  fun _ _ sel ex => ((phasePublic h sel) ex).elim

theorem phaseSecure
    (s : SlotModel.NetRun.Sampled w e sig 0x2096b2 (SlotModel.NetRun.Ready.phaseOp h) k x c o) :
    SlotModel.HighCert.TrapSecure (phaseSel h) (fun _ _ => False) w e sig k x c o := by
  have origin : SlotModel.HighCert.Origin (phaseSel h) (fun _ _ => False) (view x) 0x2096b2
      (SlotModel.NetRun.Ready.phaseOp h) :=
    .memory (phaseSite h) (by
      intro q p v mem
      rw [s.none] at mem
      exact (List.not_mem_nil mem).elim)
  exact .issue ⟨s.ready,s.clear,origin,s.ip,.refl _,s.guard,s.bus⟩
    (s.live (SlotModel.NetRun.Ready.publicRead h))

theorem PairedAll.phase
    (s : SlotModel.NetRun.Sampled w e sig 0x2096b2 (SlotModel.NetRun.Ready.phaseOp h) k x c o) :
    PairedAll w e sig b k x c o :=
  PairedAll.trapCopy (phaseSecure s) (phaseCopyRead h)

end Kernel.Proofs.Direct.RunIngress

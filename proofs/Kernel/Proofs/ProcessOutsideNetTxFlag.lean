import Kernel.Proofs.ProcessOutsideNetLeaf
import Kernel.Proofs.NicBarNetTxTeardownPre

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Net
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel (KernelHandler Ready KernelState)
open NetRun.DenialVisit (Widen)
open Registry.PC.Journal (kept)
open Registry.PC.Avoid.TxFlag (FlagTick stopped)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

omit [Kernel.Proofs.NetworkConfig] in
theorem wideInput {P : Addr → Prop} (base : ∀ q, P q → Inputs q) (q : Addr)
    (hit : Wide P q) : Inputs q :=
  hit.elim (Widen.input base q) fun f => FsRun.Records.input (FsRun.TableBytes.records (.inl f))

omit [Kernel.Proofs.NetworkConfig] in
theorem flagMiss : ∀ p v, (p,v) ∈ (Write.store (0x62a9d8 : Addr) (0#32)).journal →
    ¬ Wide kept p := by
  rintro p v mem (old | files)
  · exact Registry.PC.Avoid.TxFlag.flagMiss p v mem old
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff _ p _ v).mp mem
  have addr : (0x62a9d8 : Addr).toNat = 0x62a9d8 := rfl
  unfold FsRun.Metadata Window at files
  rw [addr_sum _ _ (by omega),addr] at files
  omega

copy_replay Kernel.Proofs.OutsideFlag [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.Net.Wide,
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen.input => Kernel.Proofs.Direct.ProcessOutside.Net.wideInput,
  Kernel.Proofs.Registry.PC.Avoid.TxFlag.flagMiss => Kernel.Proofs.Direct.ProcessOutside.Net.flagMiss
] in Kernel.Proofs.Registry.PC.Avoid.TxFlag.followFlag

theorem flag {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
    {b : PlatformState} {x : View}
    (handler : KernelHandler w e sig) (h : Ready w e b) (seg : KernelState b)
    (pc : x.pc = 0x209426) (mt : Matches x (view b)) :
    Cost e sig (FlagTick w e sig) 1 i b (fun _ c => Ready w e c ∧ KernelState c ∧
      SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧ Matches (stopped x) (view c)) := by
  refine (Kernel.Proofs.OutsideFlag.Kernel.Proofs.Registry.PC.Avoid.TxFlag.followFlag
    (i := i) handler h seg pc mt).map ?_
  rintro k a c o _ (⟨⟨log,skip⟩,other⟩ | ⟨store,fr,rest⟩)
  · exact ⟨.inl ⟨⟨log.mono (fun _ hp => .inl hp),skip⟩,other⟩,log.frame.mono fun _ hp => .inr hp⟩
  · exact ⟨.inr ⟨store,fr.mono fun _ hp => .inl hp,rest⟩,fr.mono fun _ hp => .inr hp⟩

outside_cost Kernel.Proofs.OutsideNet [
  Kernel.Proofs.Registry.PC.Avoid.TxFlag.followFlag => Kernel.Proofs.Direct.ProcessOutside.Net.flag
] in Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.Pre.flag

end Kernel.Proofs.Direct.ProcessOutside.Net

import Kernel.Proofs.ProcessOutsideCost
import Kernel.Proofs.HighCopyIngressNetRxCall

namespace Kernel.Proofs.Direct.ProcessOutside.Net
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (raxCell rax_nat)
open NetRun.DenialVisit (Widen)
open Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.Registry.PC.Journal (kept)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert OtherStep)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

def Wide (P : Addr → Prop) (p : Addr) : Prop := Widen P p ∨ FsRun.Metadata p

theorem extendStore {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids (Widen kept) (Write.store a v).journal)
    (bound : a.toNat + n/8 ≤ 2^64)
    (apart : (0x20d008 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x222ae0) ∨ 0x629300 ≤ a.toNat) :
    Avoids (Wide kept) (Write.store a v).journal := by
  have away : Avoids FsRun.Metadata (Write.store a v).journal := by
    refine .store old.1 ?_ bound
    intro p hp hit
    unfold Window at hp
    unfold FsRun.Metadata Window at hit
    omega
  exact ⟨old.1,fun p b mem hit => Or.elim hit (old.2 p b mem) (away.2 p b mem)⟩

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids (Wide kept) (Write.store a v).journal :=
  extendStore (Registry.PC.PhysicalJournal.above lo hi) (by omega) (.inr (by omega))

theorem raxKeptLeaf (i : Fin 16) (v : Addr) :
    Avoids (Wide kept) (Write.store (raxCell i) v).journal := by
  have base := rax_nat i
  have small := i.isLt
  exact extendStore (Registry.PC.PhysicalJournal.raxKeptLeaf i v) (by omega) (.inl (by omega))

theorem rxCallFree {p : Addr} (lo : 0x123fec8 ≤ p.toNat) : ¬ Wide kept p := by
  rintro (old | files)
  · exact SlotModel.NetRow.rxCallFree lo old
  unfold FsRun.Metadata Window at files
  omega

theorem followOther [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
    {b : PlatformState} {n : Nat} {x : View} {Q : View → Prop} {P : Addr → Prop}
    (inp : ∀ p, P p → Inputs p) (handler : SlotModel.KernelHandler w e sig)
    (h : SlotModel.Ready w e b) (seg : SlotModel.KernelState b)
    (proof : OtherCert (fun p => P p ∨ FsRun.Metadata p) n x Q) (mt : Matches x (view b)) :
    Cost e sig (OtherStep P w e sig) n i b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := i)
    (P := fun p => P p ∨ FsRun.Metadata p)
    (fun p hp => hp.elim (inp p) fun f => FsRun.Records.input (FsRun.TableBytes.records (.inl f)))
    handler h seg proof mt
  refine path.map ?_
  rintro k a c o _ ⟨⟨log,skip⟩,other⟩
  exact ⟨⟨⟨log.mono (fun _ hp => .inl hp),skip⟩,other⟩,log.frame.mono fun _ hp => .inr hp⟩

copy_replay Kernel.Proofs.OutsideNet [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.Net.Wide,
  Kernel.Proofs.Registry.PC.PhysicalJournal.above => Kernel.Proofs.Direct.ProcessOutside.Net.above,
  Kernel.Proofs.Registry.PC.PhysicalJournal.raxKeptLeaf =>
    Kernel.Proofs.Direct.ProcessOutside.Net.raxKeptLeaf,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxCallFree => Kernel.Proofs.Direct.ProcessOutside.Net.rxCallFree
] in Kernel.Proofs.Direct.SlotModel.NetRow.rxOfflineLeaf
     Kernel.Proofs.Direct.SlotModel.NetRow.rxToPollLeaf
     Kernel.Proofs.Direct.SlotModel.NetRow.rxHitIndex
     Kernel.Proofs.Direct.SlotModel.NetRow.rxPolledMissLeaf
     Kernel.Proofs.Direct.SlotModel.NetRow.rxReplyLeaf
     Kernel.Proofs.Direct.SlotModel.NetRow.RxInspected.validateSpill
     Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.NetRun.Rx.mask
     Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.NetRun.Rx.discard

end Kernel.Proofs.Direct.ProcessOutside.Net

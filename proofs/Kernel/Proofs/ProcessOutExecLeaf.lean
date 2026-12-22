import Kernel.Proofs.ProcessOutExecCost
import Kernel.Proofs.ProcessOutExecUnmapJournal

namespace Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
open SlotModel (Ready KernelHandler KernelState DataKept)
open SlotModel.ProcessRun.Family (ExecLeafTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def Widen (P : Addr → Prop) (p : Addr) := NetRun.DenialVisit.Widen P p ∨ Direct.FsRun.Metadata p
abbrev kept := Widen Journal.kept
abbrev Cert := ProcessFiles.Ordinary.OtherCert kept

theorem input (p : Addr) (hp : kept p) : Inputs p :=
  hp.elim (NetRun.DenialVisit.Widen.input (fun _ => Journal.kept_input) p) Direct.PrepCopy.Pipe.metaInput

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := by
  have old := PhysicalJournal.above (v := v) lo hi
  have avoidsMetadata : Avoids Direct.FsRun.Metadata (Write.store a v).journal := by
    refine .store old.1 ?_ (by omega)
    intro p hp hit
    unfold Window at hp
    unfold Direct.FsRun.Metadata Window at hit
    omega
  exact ⟨old.1,fun p b mem h => h.elim (old.2 p b mem) (avoidsMetadata.2 p b mem)⟩

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {a b : PlatformState} {o : StepObs} {x : View} {Q : View → Prop}

theorem unmap (p : Unmap.Cert n x Q) : Cert n x Q :=
  p.mono fun _ hp => Or.imp_left Or.inl hp

variable [Kernel.Proofs.NetworkConfig]

theorem tick (h : ProcessFiles.Ordinary.OtherStep kept w e sig i a b o) :
    ProcessOutside.Exec.BeforeMeta (ExecLeafTick w e sig) i a b o := by
  obtain ⟨⟨log,skip⟩,rx,pc⟩ := h
  exact ⟨⟨⟨⟨log.mono (fun _ hp => .inl hp),skip⟩,rx⟩,
    log.frame.mono fun _ hp => .inr hp⟩,pc⟩

theorem follow (handler : KernelHandler w e sig) (h : Ready w e a) (seg : KernelState a)
    (p : Cert n x Q) (mt : Matches x (view a)) :
    Cost e sig (ExecLeafTick w e sig) n i a (fun _ c =>
      Ready w e c ∧ KernelState c ∧ SlotModel.Kept a c ∧ DataKept a c ∧ c.cpu.MXCSR = a.cpu.MXCSR ∧
      ∃ y, Q y ∧ Matches y (view c)) :=
  Resume.PlanCost.map (ProcessFiles.Ordinary.followOther input handler h seg p mt)
    fun _ _ _ _ _ step => tick step

end Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

copy_replay Kernel.Proofs.ProcessOutExecLeaves [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf.Widen,
  Kernel.Proofs.Registry.PC.PhysicalJournal.above => Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf.above,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal.above =>
    Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf.above
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal.save
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal.execUnmapSetup
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal.execLoadSetup
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execFirstPageBack
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execNextPageCall
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execPageBack
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execPageExit
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecElfReturn.first
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecElfReturn.short

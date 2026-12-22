import Kernel.Proofs.ProcessOutsideWaitReply
import Kernel.Proofs.VisitFcntlKeep
import Kernel.Proofs.UserCopyReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Flags
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.FdPipe
open SlotModel.FsRun.Fcntl
open SlotModel.FsRun.Fcntl.History (ProtectedByte)
open NetRun.DenialVisit (Widen PassiveBytes)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def Extra (p : Addr) : Prop := PassiveBytes p ∨ FsRun.Metadata p
def Region (P : Addr → Prop) (p : Addr) : Prop := P p ∨ Extra p

omit [Kernel.Proofs.NetworkConfig] in
theorem input {P : Addr → Prop} (base : ∀ q, P q → Inputs q)
    (q : Addr) (h : Region P q) : Inputs q := by
  rcases h with orig | physical | inode
  · exact base q orig
  · exact physical.input
  exact FsRun.Records.input (FsRun.TableBytes.records (.inl inode))

omit [Kernel.Proofs.NetworkConfig] in
theorem roles {P : Addr → Prop} (q : Addr) (h : ProcessRun.RoleBytes q) : Region P q :=
  .inr (.inl (.inl (.inr h)))

omit [Kernel.Proofs.NetworkConfig] in
theorem away {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids (Widen ProtectedByte) (Write.store a v).journal)
    (bound : a.toNat + n/8 ≤ 2^64)
    (apart : (0x20d008 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x222ae0) ∨ 0x629300 ≤ a.toNat) :
    Avoids (Region ProtectedByte) (Write.store a v).journal := by
  have files : Avoids FsRun.Metadata (Write.store a v).journal := by
    refine .store old.1 ?_ bound
    intro p hp hit
    unfold Window at hp
    unfold FsRun.Metadata Window at hit
    omega
  refine ⟨old.1,?_⟩
  rintro p b mem (orig | physical | inode)
  · exact old.2 p b mem (.inl orig)
  · exact old.2 p b mem (.inr physical)
  exact files.2 p b mem inode

variable {s d : Addr} {n : BitVec 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem avoidWord (p : Fin 16) (small : d.toNat < 32) (v : BitVec 16) :
    Avoids (Region ProtectedByte) (Write.store (slotAddr (procAddr p) d) v).journal := by
  have := slot_nat p small
  exact away (VisitLeaf.avoidWord p small v) (by omega) (.inl (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem avoidFlag (p : Fin 16) (small : d.toNat < 32) (v : BitVec 8) :
    Avoids (Region ProtectedByte) (Write.store (flagAddr p d) v).journal := by
  have word := slot_nat p small
  have flag := flag_nat p small
  exact away (VisitLeaf.avoidFlag p small v) (by omega) (.inl (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem avoidCount (ok : Valid n) (v : BitVec 32) :
    Avoids (Region ProtectedByte) (Write.store (refAddr n) v).journal := by
  have := ref_nat ok
  have hi := ok.2
  exact away (VisitLeaf.avoidCount ok v) (by omega) (.inl (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem avoidPush (area : Inside SlotModel.Workspace s 64) (low : 0x1220000 ≤ s.toNat)
    (a : Addr) (part : s.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.toNat + 64) (v : Addr) :
    Avoids (Region ProtectedByte) (Write.store a v).journal := by
  have := area.1
  exact away (VisitLeaf.avoidPush area low a part v) (by omega) (.inr (by omega))

structure Read (pc : Addr) (op : Form) : Prop where
  site : Registry.PC.Avoid.OtherSite pc op
  quiet : ∀ (x : View) sample, Avoids (Region ProtectedByte) (op.eval x sample).write.journal

omit [Kernel.Proofs.NetworkConfig] in
theorem answer {i : Fin 16} {z : View} (rep : SlotModel.SysTransition.Reply i z)
    (top : memLoad z.ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad z.ram (SlotModel.SysTransition.stateCell i) 32 = 1)
    (value : z.regs[0] ≠ KernelObjects.Dispatch.kBlock) :
    Registry.PC.Avoid.OtherCert (Region SlotModel.SysTransition.History.Protected) 14 z
      (fun t => SlotModel.SysTransition.AtSchedule t ∧
        t.ram = memStore z.ram (SlotModel.SysTransition.raxCell i) z.regs[0]) := by
  apply (replyLeaf (Reject.Safe.Reply.nonblocking rep top ready value)).mono
  rintro p (hist | phys | inode)
  · exact .inl (.inl hist)
  · exact .inr phys
  exact .inl (.inr inode)

def Entry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  WithMetadata (SlotModel.SysTransition.Driver.Framed.Prefix w e sig)

end Kernel.Proofs.Direct.ProcessOutside.Flags

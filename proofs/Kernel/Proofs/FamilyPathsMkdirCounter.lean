import Kernel.Proofs.FamilyPathsMkdirClear
import Kernel.Proofs.AssemblyLeafRule

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (OtherSite)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen widenStore)
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x : View} {n : Nat} {Q : View → Prop} {pc : Addr} {d : BitVec 32}

theorem inodeStore {a : Addr} {v : BitVec n} (lo : 0x222ae0 ≤ a.toNat)
    (hi : a.toNat + n/8 ≤ 0x4292e8) :
    Avoids (Widen Registry.PC.Journal.kept) (Write.store a v).journal := by
  apply widenStore (Registry.PC.Journal.middle lo (by omega)) (by omega)
  intro p hp hit
  have := hit.bounds
  unfold Window at hp
  omega

theorem loadCounter (site : OtherSite pc (Direct.Form.load64 0x48 0 (.rip d)))
    (rip : pc+7+d.signExtend 64 = 0x4292e0) (next : pc+7 = 0x204714) (ip : x.pc = pc)
    (cont : PhysicalJournal.Cert n
      ⟨0x204714,x.put 0 (nextInode x.ram),x.flags,x.ram⟩ Q) :
    PhysicalJournal.Cert (n+1) x Q := by
  refine AvoidCert.issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 8
    rw [ip,rip]
    slot_guard []
  change PhysicalJournal.Cert n ⟨x.pc+7,x.put 0
    (memLoad x.ram (x.pc+7+d.signExtend 64) 64),x.flags,x.ram⟩ Q
  rw [ip,rip,next]
  exact cont

theorem storeCounter (site : OtherSite pc (SlotModel.Form.store64 0x48 0 (.rip d)))
    (rip : pc+7+d.signExtend 64 = 0x4292e0) (next : pc+7 = 0x204725) (ip : x.pc = pc)
    (cont : PhysicalJournal.Cert n
      ⟨0x204725,x.regs,x.flags,memStore x.ram 0x4292e0 x.regs[0]⟩ Q) :
    PhysicalJournal.Cert (n+1) x Q := by
  refine AvoidCert.issue site ip ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.pc+7+d.signExtend 64) 8
    rw [ip,rip]
    slot_guard []
  · change Avoids (Widen Registry.PC.Journal.kept)
      (Write.store (x.pc+7+d.signExtend 64) x.regs[0]).journal
    rw [ip,rip]
    exact inodeStore (by decide) (by decide)
  change PhysicalJournal.Cert n ⟨x.pc+7,x.regs,x.flags,
    memStore x.ram (x.pc+7+d.signExtend 64) x.regs[0]⟩ Q
  rw [ip,rip,next]
  exact cont

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths

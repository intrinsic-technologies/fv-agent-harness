import Kernel.Proofs.NicBarEarlyRule
import Kernel.Proofs.RegistryPCStack

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Registry
set_option autoImplicit false

def Cold.excludesCopy (pc : Addr) : Prop :=
  ∀ i : Fin 13, pc + bump i.val ≠ KernelLinkMap.pinned.rxCopyEntryPc

def Local.Kernel.Proofs.Registry.PC.Stack.SaveSites (pc : Addr) : Prop :=
  _root_.Kernel.Proofs.Registry.PC.Stack.SaveSites pc ∧ Cold.excludesCopy pc

def Local.Kernel.Proofs.Registry.PC.Stack.PopSites (pc : Addr) : Prop :=
  _root_.Kernel.Proofs.Registry.PC.Stack.PopSites pc ∧ Cold.excludesCopy pc

theorem Checked.UserCopy.pushBP {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.SaveSites pc) :
    Site Direct.Site pc (Form.push 0x55) := by
  have site := PC.Checked.UserCopy.pushBP h.1
  exact ⟨site.original,site.skip,by simpa [bump] using h.2 0⟩

theorem Checked.UserCopy.setBP {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.SaveSites pc) :
    Site Direct.Site (pc + 1) (Form.move 0x48 0xe5) := by
  have site := PC.Checked.UserCopy.setBP h.1
  exact ⟨site.original,site.skip,h.2 1⟩

theorem Checked.UserCopy.push15 {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.SaveSites pc) :
    Site Direct.Site (pc + 4) (Form.pushX 0x41 0x57) := by
  have site := PC.Checked.UserCopy.push15 h.1
  exact ⟨site.original,site.skip,h.2 4⟩

theorem Checked.UserCopy.push14 {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.SaveSites pc) :
    Site Direct.Site (pc + 6) (Form.pushX 0x41 0x56) := by
  have site := PC.Checked.UserCopy.push14 h.1
  exact ⟨site.original,site.skip,h.2 6⟩

theorem Checked.UserCopy.push13 {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.SaveSites pc) :
    Site Direct.Site (pc + 8) (Form.pushX 0x41 0x55) := by
  have site := PC.Checked.UserCopy.push13 h.1
  exact ⟨site.original,site.skip,h.2 8⟩

theorem Checked.UserCopy.push12 {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.SaveSites pc) :
    Site Direct.Site (pc + 10) (Form.pushX 0x41 0x54) := by
  have site := PC.Checked.UserCopy.push12 h.1
  exact ⟨site.original,site.skip,h.2 10⟩

theorem Checked.UserCopy.pushBX {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.SaveSites pc) :
    Site Direct.Site (pc + 12) (Form.push 0x53) := by
  have site := PC.Checked.UserCopy.pushBX h.1
  exact ⟨site.original,site.skip,h.2 12⟩

theorem Checked.UserCopy.popBX {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.PopSites pc) :
    Site Direct.Site pc (Form.pop 0x5b) := by
  have site := PC.Checked.UserCopy.popBX h.1
  exact ⟨site.original,site.skip,by simpa [bump] using h.2 0⟩

theorem Checked.UserCopy.pop12 {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.PopSites pc) :
    Site Direct.Site (pc + 1) (Form.popX 0x41 0x5c) := by
  have site := PC.Checked.UserCopy.pop12 h.1
  exact ⟨site.original,site.skip,h.2 1⟩

theorem Checked.UserCopy.pop13 {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.PopSites pc) :
    Site Direct.Site (pc + 3) (Form.popX 0x41 0x5d) := by
  have site := PC.Checked.UserCopy.pop13 h.1
  exact ⟨site.original,site.skip,h.2 3⟩

theorem Checked.UserCopy.pop14 {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.PopSites pc) :
    Site Direct.Site (pc + 5) (Form.popX 0x41 0x5e) := by
  have site := PC.Checked.UserCopy.pop14 h.1
  exact ⟨site.original,site.skip,h.2 5⟩

theorem Checked.UserCopy.pop15 {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.PopSites pc) :
    Site Direct.Site (pc + 7) (Form.popX 0x41 0x5f) := by
  have site := PC.Checked.UserCopy.pop15 h.1
  exact ⟨site.original,site.skip,h.2 7⟩

theorem Checked.UserCopy.popBP {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.PopSites pc) :
    Site Direct.Site (pc + 9) (Form.pop 0x5d) := by
  have site := PC.Checked.UserCopy.popBP h.1
  exact ⟨site.original,site.skip,h.2 9⟩

theorem Checked.UserCopy.returnSite {pc : Addr} (h : Local.Kernel.Proofs.Registry.PC.Stack.PopSites pc) :
    Site Direct.Site (pc + 10) (Form.ret) := by
  have site := PC.Checked.UserCopy.returnSite h.1
  exact ⟨site.original,site.skip,h.2 10⟩

theorem Checked.RoleLoader.commit_pushes : Local.Kernel.Proofs.Registry.PC.Stack.SaveSites 0x2016d0 :=
  ⟨PC.Checked.RoleLoader.commit_pushes,by unfold Cold.excludesCopy; decide⟩

theorem Checked.RoleLoader.commit_pops : Local.Kernel.Proofs.Registry.PC.Stack.PopSites 0x201876 :=
  ⟨PC.Checked.RoleLoader.commit_pops,by unfold Cold.excludesCopy; decide⟩

theorem Checked.RoleLoader.init_pushes : Local.Kernel.Proofs.Registry.PC.Stack.SaveSites 0x200de0 :=
  ⟨PC.Checked.RoleLoader.init_pushes,by unfold Cold.excludesCopy; decide⟩

theorem Checked.ProcRecovery.Validate.pushes : Local.Kernel.Proofs.Registry.PC.Stack.SaveSites 0x205f00 :=
  ⟨PC.Checked.ProcRecovery.Validate.pushes,by unfold Cold.excludesCopy; decide⟩

theorem Checked.ProcRecovery.Validate.pops : Local.Kernel.Proofs.Registry.PC.Stack.PopSites 0x20619f :=
  ⟨PC.Checked.ProcRecovery.Validate.pops,by unfold Cold.excludesCopy; decide⟩

theorem Checked.ProcRecovery.Load.pushes : Local.Kernel.Proofs.Registry.PC.Stack.SaveSites 0x2062b0 :=
  ⟨PC.Checked.ProcRecovery.Load.pushes,by unfold Cold.excludesCopy; decide⟩

theorem Checked.ProcRecovery.Load.pops : Local.Kernel.Proofs.Registry.PC.Stack.PopSites 0x206512 :=
  ⟨PC.Checked.ProcRecovery.Load.pops,by unfold Cold.excludesCopy; decide⟩

end Kernel.Proofs.Direct.NetRun.Early

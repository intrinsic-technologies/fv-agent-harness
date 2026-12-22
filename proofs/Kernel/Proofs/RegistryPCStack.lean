import Kernel.Proofs.RegistryPC
import Kernel.Proofs.RoleLoaderStack
import Kernel.Proofs.ProcRecoveryValidateSites
import Kernel.Proofs.ProcRecoveryLoadStack

namespace Kernel.Proofs.Registry.PC
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def Stack.safe (pc : Addr) := ∀ i : Fin 13, pc + bump i.val ≠ KernelLinkMap.pinned.execCloexecPc
def Stack.SaveSites (pc : Addr) := UserCopy.SaveSites pc ∧ Stack.safe pc
def Stack.PopSites (pc : Addr) := UserCopy.PopSites pc ∧ Stack.safe pc

theorem Checked.UserCopy.pushBP {pc : Addr} (h : Stack.SaveSites pc) : PC.Site Direct.Site pc (Form.push 0x55) :=
  ⟨Direct.UserCopy.pushBP h.1,by simpa [bump] using h.2 0⟩

theorem Checked.UserCopy.setBP {pc : Addr} (h : Stack.SaveSites pc) : PC.Site Direct.Site (pc + 1) (Form.move 0x48 0xe5) :=
  ⟨Direct.UserCopy.setBP h.1,h.2 1⟩

theorem Checked.UserCopy.push15 {pc : Addr} (h : Stack.SaveSites pc) : PC.Site Direct.Site (pc + 4) (Form.pushX 0x41 0x57) :=
  ⟨Direct.UserCopy.push15 h.1,h.2 4⟩

theorem Checked.UserCopy.push14 {pc : Addr} (h : Stack.SaveSites pc) : PC.Site Direct.Site (pc + 6) (Form.pushX 0x41 0x56) :=
  ⟨Direct.UserCopy.push14 h.1,h.2 6⟩

theorem Checked.UserCopy.push13 {pc : Addr} (h : Stack.SaveSites pc) : PC.Site Direct.Site (pc + 8) (Form.pushX 0x41 0x55) :=
  ⟨Direct.UserCopy.push13 h.1,h.2 8⟩

theorem Checked.UserCopy.push12 {pc : Addr} (h : Stack.SaveSites pc) : PC.Site Direct.Site (pc + 10) (Form.pushX 0x41 0x54) :=
  ⟨Direct.UserCopy.push12 h.1,h.2 10⟩

theorem Checked.UserCopy.pushBX {pc : Addr} (h : Stack.SaveSites pc) : PC.Site Direct.Site (pc + 12) (Form.push 0x53) :=
  ⟨Direct.UserCopy.pushBX h.1,h.2 12⟩

theorem Checked.UserCopy.popBX {pc : Addr} (h : Stack.PopSites pc) : PC.Site Direct.Site pc (Form.pop 0x5b) :=
  ⟨Direct.UserCopy.popBX h.1,by simpa [bump] using h.2 0⟩

theorem Checked.UserCopy.pop12 {pc : Addr} (h : Stack.PopSites pc) : PC.Site Direct.Site (pc + 1) (Form.popX 0x41 0x5c) :=
  ⟨Direct.UserCopy.pop12 h.1,h.2 1⟩

theorem Checked.UserCopy.pop13 {pc : Addr} (h : Stack.PopSites pc) : PC.Site Direct.Site (pc + 3) (Form.popX 0x41 0x5d) :=
  ⟨Direct.UserCopy.pop13 h.1,h.2 3⟩

theorem Checked.UserCopy.pop14 {pc : Addr} (h : Stack.PopSites pc) : PC.Site Direct.Site (pc + 5) (Form.popX 0x41 0x5e) :=
  ⟨Direct.UserCopy.pop14 h.1,h.2 5⟩

theorem Checked.UserCopy.pop15 {pc : Addr} (h : Stack.PopSites pc) : PC.Site Direct.Site (pc + 7) (Form.popX 0x41 0x5f) :=
  ⟨Direct.UserCopy.pop15 h.1,h.2 7⟩

theorem Checked.UserCopy.popBP {pc : Addr} (h : Stack.PopSites pc) : PC.Site Direct.Site (pc + 9) (Form.pop 0x5d) :=
  ⟨Direct.UserCopy.popBP h.1,h.2 9⟩

theorem Checked.UserCopy.returnSite {pc : Addr} (h : Stack.PopSites pc) : PC.Site Direct.Site (pc + 10) (Form.ret) :=
  ⟨Direct.UserCopy.returnSite h.1,h.2 10⟩

theorem Checked.RoleLoader.commit_pushes : Stack.SaveSites 0x2016d0 :=
  ⟨Direct.RoleLoader.commit_pushes,by unfold Stack.safe; decide⟩

theorem Checked.RoleLoader.commit_pops : Stack.PopSites 0x201876 :=
  ⟨Direct.RoleLoader.commit_pops,by unfold Stack.safe; decide⟩

theorem Checked.RoleLoader.init_pushes : Stack.SaveSites 0x200de0 :=
  ⟨Direct.RoleLoader.init_pushes,by unfold Stack.safe; decide⟩

theorem Checked.ProcRecovery.Validate.pushes : Stack.SaveSites 0x205f00 :=
  ⟨Direct.ProcRecovery.Validate.pushes,by unfold Stack.safe; decide⟩

theorem Checked.ProcRecovery.Validate.pops : Stack.PopSites 0x20619f :=
  ⟨Direct.ProcRecovery.Validate.pops,by unfold Stack.safe; decide⟩

theorem Checked.ProcRecovery.Load.pushes : Stack.SaveSites 0x2062b0 :=
  ⟨Direct.ProcRecovery.Load.pushes,by unfold Stack.safe; decide⟩

theorem Checked.ProcRecovery.Load.pops : Stack.PopSites 0x206512 :=
  ⟨Direct.ProcRecovery.Load.pops,by unfold Stack.safe; decide⟩

end Kernel.Proofs.Registry.PC

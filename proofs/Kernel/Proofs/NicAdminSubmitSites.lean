import Kernel.Proofs.EntryRestoreNicWaitStack

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86Proofs EntryRestore.Nic
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip209d70 : Site 0x209d70 (Form.push 0x55) :=
  ⟨Wait.ip209c30.checked,Wait.ip209c30.stable,by decide +kernel,Wait.ip209c30.trace⟩

theorem ip209d71 : Site 0x209d71 (Form.move 0x48 0xe5) :=
  ⟨Wait.ip209c31.checked,Wait.ip209c31.stable,by decide +kernel,Wait.ip209c31.trace⟩

theorem ip209d74 : Site 0x209d74 (Form.pushX 0x41 0x57) :=
  ⟨Wait.ip209c34.checked,Wait.ip209c34.stable,by decide +kernel,Wait.ip209c34.trace⟩

theorem ip209d76 : Site 0x209d76 (Form.pushX 0x41 0x56) :=
  ⟨Wait.ip209c36.checked,Wait.ip209c36.stable,by decide +kernel,Wait.ip209c36.trace⟩

theorem ip209d78 : Site 0x209d78 (Form.pushX 0x41 0x55) :=
  ⟨Wait.ip209c38.checked,Wait.ip209c38.stable,by decide +kernel,Wait.ip209c38.trace⟩

theorem ip209d7a : Site 0x209d7a (Form.pushX 0x41 0x54) :=
  ⟨Wait.ip209c3a.checked,Wait.ip209c3a.stable,by decide +kernel,Wait.ip209c3a.trace⟩

theorem ip209d7c : Site 0x209d7c (Form.push 0x53) :=
  ⟨Wait.ip209c3c.checked,Wait.ip209c3c.stable,by decide +kernel,Wait.ip209c3c.trace⟩

theorem ip209d7d : Site 0x209d7d (Form.subImm8 0x48 0xec 0x18) :=
  ⟨Wait.ip209c3d.checked,Wait.ip209c3d.stable,by decide +kernel,Wait.ip209c3d.trace⟩

theorem ip209f18 : Site 0x209f18 (Form.add8 0x48 0xc4 0x18) :=
  ⟨Wait.ip209d5e.checked,Wait.ip209d5e.stable,by decide +kernel,Wait.ip209d5e.trace⟩

theorem ip209f1c : Site 0x209f1c (Form.pop 0x5b) :=
  ⟨Wait.ip209d62.checked,Wait.ip209d62.stable,by decide +kernel,Wait.ip209d62.trace⟩

theorem ip209f1d : Site 0x209f1d (Form.popX 0x41 0x5c) :=
  ⟨Wait.ip209d63.checked,Wait.ip209d63.stable,by decide +kernel,Wait.ip209d63.trace⟩

theorem ip209f1f : Site 0x209f1f (Form.popX 0x41 0x5d) :=
  ⟨Wait.ip209d65.checked,Wait.ip209d65.stable,by decide +kernel,Wait.ip209d65.trace⟩

theorem ip209f21 : Site 0x209f21 (Form.popX 0x41 0x5e) :=
  ⟨Wait.ip209d67.checked,Wait.ip209d67.stable,by decide +kernel,Wait.ip209d67.trace⟩

theorem ip209f23 : Site 0x209f23 (Form.popX 0x41 0x5f) :=
  ⟨Wait.ip209d69.checked,Wait.ip209d69.stable,by decide +kernel,Wait.ip209d69.trace⟩

theorem ip209f25 : Site 0x209f25 (Form.pop 0x5d) :=
  ⟨Wait.ip209d6b.checked,Wait.ip209d6b.stable,by decide +kernel,Wait.ip209d6b.trace⟩

theorem ip209f26 : Site 0x209f26 (Form.ret) :=
  ⟨Wait.ip209d6c.checked,Wait.ip209d6c.stable,by decide +kernel,Wait.ip209d6c.trace⟩

end Kernel.Proofs.Direct.NicAdmin.Submit

import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.UserCopy
open X86Proofs Kernel.Spec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

inductive Kind where
  | fromUser | toUser | string

def Kind.entry : Kind → BitVec 64
  | .fromUser => 0x205970
  | .toUser => 0x205b90
  | .string => 0x205db0

def Kind.pops : Kind → BitVec 64
  | .fromUser => 0x205a67
  | .toUser => 0x205c97
  | .string => 0x205e68

structure SaveSites (pc : Addr) : Prop where
  pushBP : Encoded pc (Form.push 0x55).bytes
  setBP : Encoded (pc + 1) (Form.move 0x48 0xe5).bytes
  push15 : Encoded (pc + 4) (Form.pushX 0x41 0x57).bytes
  push14 : Encoded (pc + 6) (Form.pushX 0x41 0x56).bytes
  push13 : Encoded (pc + 8) (Form.pushX 0x41 0x55).bytes
  push12 : Encoded (pc + 10) (Form.pushX 0x41 0x54).bytes
  pushBX : Encoded (pc + 12) (Form.push 0x53).bytes

theorem saveSites (k : Kind) : SaveSites k.entry := by
  cases k <;> constructor <;> decide +kernel

theorem pushBP {pc : Addr} (h : SaveSites pc) : Site pc (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, h.pushBP, by intro s t; rfl⟩

theorem setBP {pc : Addr} (h : SaveSites pc) : Site (pc + 1) (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, h.setBP, by intro s t; rfl⟩

theorem push15 {pc : Addr} (h : SaveSites pc) : Site (pc + 4) (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), h.push15, by intro s t; rfl⟩

theorem push14 {pc : Addr} (h : SaveSites pc) : Site (pc + 6) (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), h.push14, by intro s t; rfl⟩

theorem push13 {pc : Addr} (h : SaveSites pc) : Site (pc + 8) (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), h.push13, by intro s t; rfl⟩

theorem push12 {pc : Addr} (h : SaveSites pc) : Site (pc + 10) (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), h.push12, by intro s t; rfl⟩

theorem pushBX {pc : Addr} (h : SaveSites pc) : Site (pc + 12) (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, h.pushBX, by intro s t; rfl⟩

structure PopSites (pc : Addr) : Prop where
  popBX : Encoded pc (Form.pop 0x5b).bytes
  pop12 : Encoded (pc + 1) (Form.popX 0x41 0x5c).bytes
  pop13 : Encoded (pc + 3) (Form.popX 0x41 0x5d).bytes
  pop14 : Encoded (pc + 5) (Form.popX 0x41 0x5e).bytes
  pop15 : Encoded (pc + 7) (Form.popX 0x41 0x5f).bytes
  popBP : Encoded (pc + 9) (Form.pop 0x5d).bytes
  returnSite : Encoded (pc + 10) (Form.ret).bytes

theorem popSites (k : Kind) : PopSites k.pops := by
  cases k <;> constructor <;> decide +kernel

theorem popBX {pc : Addr} (h : PopSites pc) : Site pc (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, h.popBX, by intro s t; rfl⟩

theorem pop12 {pc : Addr} (h : PopSites pc) : Site (pc + 1) (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, h.pop12, by intro s t; rfl⟩

theorem pop13 {pc : Addr} (h : PopSites pc) : Site (pc + 3) (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, h.pop13, by intro s t; rfl⟩

theorem pop14 {pc : Addr} (h : PopSites pc) : Site (pc + 5) (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, h.pop14, by intro s t; rfl⟩

theorem pop15 {pc : Addr} (h : PopSites pc) : Site (pc + 7) (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, h.pop15, by intro s t; rfl⟩

theorem popBP {pc : Addr} (h : PopSites pc) : Site (pc + 9) (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, h.popBP, by intro s t; rfl⟩

theorem returnSite {pc : Addr} (h : PopSites pc) : Site (pc + 10) (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, h.returnSite, by intro s t; rfl⟩

end Kernel.Proofs.Direct.UserCopy

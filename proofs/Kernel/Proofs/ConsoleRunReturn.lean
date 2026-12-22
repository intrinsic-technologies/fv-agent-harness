import Kernel.Proofs.ConsoleRunTx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a46c : Site 0x20a46c (Form.addImm32 0x48 0xc4 0x118) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a473 : Site 0x20a473 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a474 : Site 0x20a474 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a476 : Site 0x20a476 (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a478 : Site 0x20a478 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a47a : Site 0x20a47a (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _,
    by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a47c : Site 0x20a47c (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a47d : Site 0x20a47d Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

structure Saved (r : Regs) (m : Ram) : Prop where
  bx : memLoad m 0x123fe58 64 = r[3]
  r12 : memLoad m 0x123fe60 64 = r[12]
  r13 : memLoad m 0x123fe68 64 = r[13]
  r14 : memLoad m 0x123fe70 64 = r[14]
  r15 : memLoad m 0x123fe78 64 = r[15]
  bp : memLoad m 0x123fe80 64 = r[5]
  ret : memLoad m 0x123fe88 64 = 0x208f12

variable {x : View} {m t : Ram} {r : Regs} {w : InitialWorld}

omit [Kernel.Proofs.NetworkConfig] in
theorem Saved.frame (h : Saved r m) (fr : Frame (Window 0x123fe58 56) m t) : Saved r t := by
  have inside : Inside (Window 0x123fe58 56) 0x123fe58 56 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(fr.load (n := 64) (inside.sub 0 8 (by decide))).trans h.bx,
    (fr.load (n := 64) (inside.sub 8 8 (by decide))).trans h.r12,
    (fr.load (n := 64) (inside.sub 16 8 (by decide))).trans h.r13,
    (fr.load (n := 64) (inside.sub 24 8 (by decide))).trans h.r14,
    (fr.load (n := 64) (inside.sub 32 8 (by decide))).trans h.r15,
    (fr.load (n := 64) (inside.sub 40 8 (by decide))).trans h.bp,
    (fr.load (n := 64) (inside.sub 48 8 (by decide))).trans h.ret⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Saved.retained (h : Saved r m) (hw : valid w) (fr : Frame (Tx.Retained w) m t) :
    Saved r t := by
  apply h.frame
  apply fr.mono
  intro p hp
  have ok : Inputs p := .inl (.inr (.inl (by unfold Window at hp; omega)))
  refine ⟨⟨Inputs.stable hw ok,?_⟩,?_⟩
  · unfold Window at *
    omega
  · change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    unfold Window at hp
    omega

structure Restored (r : Regs) (y : View) : Prop where
  pc : y.pc = 0x208f12
  sp : y.regs[4] = 0x123fe90
  bx : y.regs[3] = r[3]
  bp : y.regs[5] = r[5]
  r12 : y.regs[12] = r[12]
  r13 : y.regs[13] = r[13]
  r14 : y.regs[14] = r[14]
  r15 : y.regs[15] = r[15]

omit [Kernel.Proofs.NetworkConfig] in
theorem restore (pc : x.pc = 0x20a46c) (sp : x.regs[4] = 0x123fd40)
    (h : Saved r x.ram) :
    NicExec.GuardCert 8 x (fun y => Restored r y ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc pc
  guard_step ip20a46c with [sp]
  console_read ip20a473
  · direct_guard []
  guard_step ip20a474 with [sp]
  · direct_guard []
  guard_step ip20a476 with [sp]
  · direct_guard []
  guard_step ip20a478 with [sp]
  · direct_guard []
  guard_step ip20a47a with [sp]
  · direct_guard []
  console_read ip20a47c
  · direct_guard []
  refine returnTo ip20a47d 0x208f12 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard []
  · exact h.ret
  refine .done ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  all_goals try simp
  · exact h.bx
  · exact h.bp
  · exact h.r12
  · exact h.r13
  · exact h.r14
  · exact h.r15

end Kernel.Proofs.Direct.Console.Report

import Kernel.Proofs.PrepQuietReadDispatch
import Kernel.Proofs.IngressRunSlotRegs

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.FsRun.BadFd (ebadf)
local notation "lm" => KernelLinkMap.pinned

theorem ip202543 : Site 0x202543 (Direct.PrepMap.lea32X 0x44 0 (.base 6 (.d32 0xffffff7f))) :=
  ⟨PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

variable {s ret : Addr} {x y : View} {n : BitVec 16} {i : Fin 16} {d : Fin 32} {j : Fin 128}

theorem index_check (pc : x.pc = 0x202543) (index : x.regs[6] = n.setWidth 64) :
    Cert 3 x (fun z => z.pc = (if 0 < n.toNat ∧ n.toNat ≤ 128 then 0x20255d else 0x202551) ∧
      KeepsRegs [8] x.regs z.regs ∧ z.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip202543 with [Direct.PrepMap.lea32X,leaSpec,index]
  refine (WordCompare.read20254a rfl n ?_).weaken ?_
  · simp [BitVec.sub_eq_add_neg]
  · rintro z ⟨ip,regs,mem⟩
    refine ⟨ip,?_,mem⟩
    rw [regs]
    intro k hk free
    have ne : 8 ≠ k := fun e => free (by simp [e])
    simp [ne]

theorem missing (h : Caller s ret x) (st : Stack s)
    (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val)
    (bad : ¬ (0 < (memLoad x.ram (fdAddr lm i d) 16).toNat ∧
      (memLoad x.ram (fdAddr lm i d) 16).toNat ≤ 128)) :
    Cert 27 x (fun z => Returned s ret ebadf x z ∧ z.ram = spill s x) := by
  refine Cert.bind (m := 15) (descriptor h st arg fd) ?_
  intro y a
  refine Cert.bind (m := 12) (index_check a.pc a.index) ?_
  rintro z ⟨pc,regs,mem⟩
  exact reject h (pc.trans (ite_eq_right bad))
    ((regs 4 (by decide) (by decide)).trans a.sp)
    ((regs 0 (by decide) (by decide)).trans a.ax) (mem.trans a.mem)

theorem Fetched.hit (a : Fetched s x n y) (slot : n.toNat = j.val+1) :
    Cert 10 y (Selected s x j) := by
  have good : 0 < n.toNat ∧ n.toNat ≤ 128 := by omega
  refine Cert.bind (m := 7) (index_check a.pc a.index) ?_
  rintro u ⟨pc,regs,mem⟩
  have addr : u.regs[6] = BitVec.ofNat 64 (j.val+1) := by
    rw [regs 6 (by decide) (by decide),a.index,← slot,BitVec.ofNat_toNat]
  refine (select j.isLt (pc.trans (ite_eq_left good)) addr).weaken ?_
  rintro z ⟨ip,ptr,kept,ram⟩
  refine ⟨ip,?_,?_,?_,?_,ptr,ram.trans (mem.trans a.mem)⟩
  · rw [kept 4 (by decide) (by decide),regs 4 (by decide) (by decide),a.sp]
  · rw [kept 7 (by decide) (by decide),regs 7 (by decide) (by decide),a.proc]
  · rw [kept 2 (by decide) (by decide),regs 2 (by decide) (by decide),a.buf]
  · rw [kept 1 (by decide) (by decide),regs 1 (by decide) (by decide),a.len]

theorem lookup (h : Caller s ret x) (st : Stack s)
    (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val)
    (slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1) :
    Cert 22 x (Selected s x j) := by
  refine Cert.bind (m := 10) (descriptor h st arg fd) ?_
  intro y a
  exact a.hit slot

theorem branch (h : Caller s ret x) (st : Stack s)
    (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val)
    (slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1) :
    Cert (22+(4+checks (tag x.ram j))) x (fun y =>
      y.pc = destination (tag x.ram j) ∧ Args s x j y) :=
  Cert.bind (lookup h st arg fd slot) fun _ a => dispatch h st a

end Kernel.Proofs.Direct.SlotModel.SysRead

import Kernel.Proofs.PrepQuietReadDescriptor
import Kernel.Proofs.PrepQuietReadKind

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
local notation "lm" => KernelLinkMap.pinned

structure Selected (s : Addr) (x : View) (j : Fin 128) (y : View) : Prop where
  pc : y.pc = 0x202579
  sp : y.regs[4] = s
  proc : y.regs[7] = x.regs[7]
  buf : y.regs[2] = x.regs[2]
  len : y.regs[1] = x.regs[1]
  ptr : y.regs[12] = openFileAddr lm j.val
  mem : y.ram = spill s x

structure Args (s : Addr) (x : View) (j : Fin 128) (y : View) : Prop where
  sp : y.regs[4] = s
  proc : y.regs[7] = x.regs[7]
  buf : y.regs[2] = x.regs[2]
  len : y.regs[1] = x.regs[1]
  ptr : y.regs[12] = openFileAddr lm j.val
  size : y.regs[3] = bump (count x)
  mem : y.ram = spill s x

variable {s ret : Addr} {x y z : View} {j : Fin 128}

theorem Args.kept (a : Args s x j y) (reg : KeepsRegs [0] y.regs z.regs)
    (ram : z.ram = y.ram) : Args s x j z :=
  ⟨(reg 4 (by decide) (by decide)).trans a.sp,(reg 7 (by decide) (by decide)).trans a.proc,
    (reg 2 (by decide) (by decide)).trans a.buf,(reg 1 (by decide) (by decide)).trans a.len,
    (reg 12 (by decide) (by decide)).trans a.ptr,(reg 3 (by decide) (by decide)).trans a.size,
    ram.trans a.mem⟩

theorem Caller.field (h : Caller s ret x) (st : Stack s) (j : Fin 128)
    (off bits : Nat) (fit : off + bits / 8 ≤ 24) :
    memLoad (spill s x) (openFileAddr lm j.val + bump off) bits =
    memLoad x.ram (openFileAddr lm j.val + bump off) bits := by
  have lo := st.lo
  have addr := Direct.FsRecovery.reference_nat j.isLt
  refine h.frame.load (Inside.plus (by omega) (by omega) ?_)
  intro q qlo qhi inside
  unfold Window at inside
  omega

theorem spill_keep (s : Addr) (x : View) (p : Addr) (hp : (peek x.ram p).isSome) :
    (peek (spill s x) p).isSome := by
  unfold spill Direct.UserCopy.saved
  repeat' apply memStore_isSome
  exact hp

theorem Selected.clamp (a : Selected s x j y) :
    Cert 3 y (fun z => z.pc = 0x202589 ∧ Args s x j z) := by
  refine (SysRead.clamp a.pc).weaken ?_
  rintro z ⟨ip,size,regs,ram⟩
  have eq : count y = count x := by rw [count,a.len]; rfl
  rw [eq] at size
  exact ⟨ip,(regs 4 (by decide) (by decide)).trans a.sp,
    (regs 7 (by decide) (by decide)).trans a.proc,(regs 2 (by decide) (by decide)).trans a.buf,
    (regs 1 (by decide) (by decide)).trans a.len,(regs 12 (by decide) (by decide)).trans a.ptr,
    size,ram.trans a.mem⟩

theorem read_kind (h : Caller s ret x) (st : Stack s) (a : Selected s x j y) :
    Cert 4 y (fun z => z.pc = 0x20258e ∧ Args s x j z ∧ z.regs[0].setWidth 32 = tag x.ram j) := by
  refine Cert.bind (m := 1) a.clamp ?_
  rintro u ⟨pc,b⟩
  refine (load_kind (j := j) pc b.ptr).weaken ?_
  rintro z ⟨ip,ax,regs,mem⟩
  rw [b.mem] at ax
  exact ⟨ip,b.kept regs mem,ax.trans (h.field st j 4 32 (by decide))⟩

theorem dispatch (h : Caller s ret x) (st : Stack s) (a : Selected s x j y) :
    Cert (4 + checks (tag x.ram j)) y (fun z => z.pc = destination (tag x.ram j) ∧
      Args s x j z) := by
  refine Cert.bind (read_kind h st a) ?_
  rintro u ⟨pc,b,ax⟩
  refine (classify pc _ ax).weaken ?_
  rintro z ⟨ip,regs,ram⟩
  exact ⟨ip,b.kept (by rw [regs]; exact .refl _ _) ram⟩

end Kernel.Proofs.Direct.SlotModel.SysRead

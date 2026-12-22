import Kernel.Proofs.FsRecoverySysCloseSites
import Kernel.Proofs.FsRecoveryCloseRuntime

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

open Kernel.Proofs.Direct.FsRecovery.Fork (slot_addr)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (status status_eq)
local notation "lm" => KernelLinkMap.pinned
variable {x y : View} {i : Fin 16} {d : Fin 32}

def index (x : View) : Fin 32 := ⟨x.regs[6].toNat % 32, Nat.mod_lt _ (by decide)⟩

def result (x : View) (i : Fin 16) : Addr :=
  if 31 < x.regs[6].toNat then -9 else status (Close.handle x.ram i (index x))

def lookupCost (x : View) : Nat := 3 + (if 31 < x.regs[6].toNat then 0 else 7) + 2

def target (ax : Addr) : Addr := if ax = 0 then 0x202af0 else 0x202aef

theorem index_eq (small : x.regs[6].toNat < 32) :
    x.regs[6] = BitVec.ofNat 64 (index x).val := by
  simp only [index,Nat.mod_eq_of_lt small,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem success (h : result x i = 0) :
    x.regs[6] = BitVec.ofNat 64 (index x).val ∧ Close.handle x.ram i (index x) ≠ 0 := by
  unfold result at h
  split at h
  · exact absurd h (by decide)
  next small =>
    refine ⟨index_eq (by omega),?_⟩
    intro eq
    rw [eq] at h
    exact absurd h (by decide)

theorem failed (h : result x i ≠ 0) : result x i = -9 := by
  unfold result status at h ⊢
  split
  · rfl
  next small =>
    rw [ite_eq_right small] at h
    split at h
    next ok => exact False.elim (h rfl)
    next no => exact ite_eq_right no

structure Checked (x : View) (ip ax : Addr) (y : View) : Prop where
  pc : y.pc = ip
  ax : y.regs[0] = ax
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

theorem bound (pc : x.pc = 0x202ac0) :
    Cert 3 x (Checked x (if 31 < x.regs[6].toNat then 0x202aea else 0x202acd) (-9)) := by
  apply Cert.atPc pc
  slot_step ip202ac0 with []
  slot_step ip202ac7 with []
  refine Cert.jcc ip202acb 0x202aea 0x202acd (by decide) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_ja,decide_eq_true_eq,BitVec.reduceToNat]
    rfl
  · simp
  · intro k hk free
    simp at free
    simp [Ne.symm free.1]

theorem validate (pc : x.pc = 0x202acd) (arg : x.regs[7] = proc lm i)
    (fd : x.regs[6] = BitVec.ofNat 64 d.val) :
    Cert 7 x (Checked x 0x202aea (status (Close.handle x.ram i d))) := by
  apply Cert.atPc pc
  slot_step ip202acd with []
  slot_step ip202ad2 with [Direct.RandomRun.addLoad32,arg,fd,slot_addr]
  · exact (Fork.slot i d).mono fun _ => Workspace.input
  slot_step ip202ad9 with []
  slot_step WordCompare.ip202adb with [Direct.WordCompare.regImm8]
  slot_step ip202adf with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  slot_step ip202ae2 with []
  slot_step ip202ae6 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self]
    exact status_eq x.ram (fdAddr lm i d)
  · intro k hk free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem branch (pc : x.pc = 0x202aea) :
    Cert 2 x (fun y => y.pc = target x.regs[0] ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip202aea with []
  refine Cert.jcc ip202aed 0x202af0 0x202aef (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [target,StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,beq_iff_eq]

theorem lookup (pc : x.pc = 0x202ac0) (arg : x.regs[7] = proc lm i) :
    Cert (lookupCost x) x (Checked x (target (result x i)) (result x i)) := by
  have first : Cert (3 + if 31 < x.regs[6].toNat then 0 else 7) x
      (Checked x 0x202aea (result x i)) := by
    apply (bound pc).bind
    intro y h
    have ip := h.pc
    unfold result
    by_cases bad : 31 < x.regs[6].toNat
    · rw [ite_eq_left bad] at ip
      rw [ite_eq_left bad,ite_eq_left bad]
      exact .done ⟨ip,h.ax,h.keep,h.ram⟩
    rw [ite_eq_right bad] at ip
    rw [ite_eq_right bad,ite_eq_right bad]
    have fd := (h.keep 6 (by decide) (by decide)).trans (index_eq (x := x) (by omega))
    have checked := validate (d := index x) ip ((h.keep 7 (by decide) (by decide)).trans arg) fd
    rw [h.ram] at checked
    exact checked.weaken fun _ r => ⟨r.pc,r.ax,h.keep.trans r.keep,r.ram.trans h.ram⟩
  refine first.bind fun y h => (branch h.pc).weaken ?_
  rintro z ⟨ip,regs,mem⟩
  exact ⟨by rw [ip,h.ax],by rw [regs,h.ax],by rw [regs]; exact h.keep,mem.trans h.ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose

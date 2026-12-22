import Kernel.Proofs.ColdGuardSlotFcntlSites
import Kernel.Proofs.WordCompareRegs

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Valid (n : BitVec 16) : Prop := 0 < n.toNat ∧ n.toNat ≤ 128
instance (n : BitVec 16) : Decidable (Valid n) := by unfold Valid; infer_instance

def file (m : Ram) (p : Fin 16) (fd : Addr) : BitVec 16 :=
  memLoad m (slotAddr (procAddr p) fd) 16

def status (n : BitVec 16) : Addr := if Valid n then 0 else -9

theorem status_eq (m : Ram) (a : Addr) :
    let t := ((0xffffff7f#32 + memLoad m a 32).setWidth 64).setWidth 16
    let r := mergeGPR 8 (setccSpec (condHolds 3 (cmpSpec t 0xff80))) 0
    r + (r <<< 3) + 0xfffffffffffffff7 = status (memLoad m a 16) := by
  have low := extractLsb'_memLoad m a (n := 32) 0 16 (by decide) (by decide) (by decide)
  change _ = memLoad m (a + 0) 16 at low
  rw [show a + (0 : Addr) = a from BitVec.add_zero _] at low
  have eq (d : BitVec 32) : ((0xffffff7f#32 + d).setWidth 64).setWidth 16 =
      ((((d.extractLsb' 0 16).setWidth 64) - 129).setWidth 32).setWidth 16 := by bv_kernel
  dsimp only
  rw [eq,low,condHolds_3]
  have below := lookup_guard (memLoad m a 16)
  unfold status Valid
  by_cases ok : 0 < (memLoad m a 16).toNat ∧ (memLoad m a 16).toNat ≤ 128
  · rw [ite_eq_left ok,Bool.eq_false_iff.mpr (fun h => below.mp h ok)]
    decide
  · rw [ite_eq_right ok,below.mpr ok]
    decide

theorem slot_inside (p : Fin 16) (fd : Addr) (small : fd.toNat < 32) :
    Inside Workspace (slotAddr (procAddr p) fd) 4 := by
  have n := cell_nat p small
  simpa only [cell,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq] using
    (show Inside Workspace (cell p fd.toNat) 4 from
      ⟨by omega, by omega, fun _ _ _ => .inl ⟨by omega,by omega⟩⟩)

structure Checked (x : View) (next ax : Addr) (y : View) : Prop where
  pc : y.pc = next
  result : y.regs[0] = ax
  regs : KeepsRegs [0,8] x.regs y.regs
  ram : y.ram = x.ram

variable {x : View} {p : Fin 16}

theorem checkBound (pc : x.pc = 0x202ec0) :
    Cert 3 x (Checked x (if 31 < x.regs[6].toNat then 0x202eec else 0x202ecd) (-9)) := by
  apply Cert.atPc pc
  slot_step ip202ec0 with []
  slot_step ip202ec7 with []
  refine Cert.jcc ip202ecb 0x202eec 0x202ecd (by decide) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_ja,decide_eq_true_eq,BitVec.reduceToNat]
    rfl
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1]

theorem checkWord (pc : x.pc = 0x202ecd) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) :
    Cert 7 x (Checked x 0x202eec (status (file x.ram p x.regs[6]))) := by
  have safe := (slot_inside p _ small).mono (fun _ => Workspace.input)
  apply Cert.atPc pc
  slot_step ip202ecd with []
  slot_step ip202ed2 with [Direct.RandomRun.addLoad32,arg]
  · exact safe
  slot_step ip202ed9 with [Direct.PrepCert.Form.xor32X]
  slot_step WordCompare.ip202edc with [Direct.WordCompare.regImm8]
  slot_step ip202ee0 with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  slot_step ip202ee4 with []
  slot_step ip202ee8 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self]
    exact status_eq x.ram (slotAddr (procAddr p) x.regs[6])
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

def next (ax : Addr) : Addr := if ax = 0 then 0x202ef2 else 0x202ef1

theorem testResult (pc : x.pc = 0x202eec) :
    Cert 2 x (fun y => y.pc = next x.regs[0] ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip202eec with []
  refine Cert.jcc ip202eef 0x202ef2 0x202ef1 (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [next,StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,beq_iff_eq]

def lookupResult (p : Fin 16) (x : View) : Addr :=
  if 31 < x.regs[6].toNat then -9 else status (file x.ram p x.regs[6])

def lookupCost (x : View) : Nat := 3 + (if 31 < x.regs[6].toNat then 0 else 7) + 2

theorem lookup (pc : x.pc = 0x202ec0) (arg : x.regs[7] = procAddr p) :
    Cert (lookupCost x) x (Checked x (next (lookupResult p x)) (lookupResult p x)) := by
  have first : Cert (3 + (if 31 < x.regs[6].toNat then 0 else 7)) x
      (Checked x 0x202eec (lookupResult p x)) := by
    refine (checkBound pc).bind ?_
    intro y h
    have ip := h.pc
    unfold lookupResult
    by_cases bad : 31 < x.regs[6].toNat
    · rw [ite_eq_left bad] at ip
      rw [ite_eq_left bad,ite_eq_left bad]
      exact .done ⟨ip,h.result,h.regs,h.ram⟩
    · rw [ite_eq_right bad] at ip
      rw [ite_eq_right bad,ite_eq_right bad]
      have fd := h.regs 6 (by decide) (by decide)
      have w := checkWord ip ((h.regs 7 (by decide) (by decide)).trans arg)
        (by rw [fd]; omega)
      rw [fd,h.ram] at w
      exact w.weaken fun _ r => ⟨r.pc,r.result,h.regs.trans r.regs,r.ram.trans h.ram⟩
  refine first.bind fun y h => (testResult h.pc).weaken ?_
  rintro z ⟨ip,reg,mem⟩
  exact ⟨by rw [ip,h.result],by rw [reg,h.result],by rw [reg]; exact h.regs,mem.trans h.ram⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl

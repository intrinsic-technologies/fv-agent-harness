import Kernel.Proofs.EgressRunCharge

namespace Kernel.Proofs.Direct.SlotModel.EgressRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def incFrame (y : View) : View :=
  ⟨0x207818,y.put 2 (y.regs[2]+1),
    (incSpec (StatusFlags.ofRFLAGS y.flags) y.regs[2]).2.store y.flags,y.ram⟩

def putFrame (y : View) : View :=
  ⟨0x20781f,y.regs,y.flags,memStore y.ram 0x62a988 y.regs[2]⟩

def addBytes (y : View) : View :=
  ⟨0x207822,y.put 1 (y.regs[1]+y.regs[7]),
    (addSpec y.regs[1] y.regs[7]).2.store y.flags,y.ram⟩

def putBytes (y : View) : View :=
  ⟨0x207829,y.regs,y.flags,memStore y.ram 0x62a990 y.regs[1]⟩

def approve (y : View) : View := ⟨0x20782e,y.put 0 1,y.flags,y.ram⟩

variable {x y : View}

theorem inc_frame (ip : y.pc = 0x207815) : Cert 1 y (fun z => z = incFrame y) := by
  apply Cert.atPc ip
  exact .issue ip207815 rfl trivial fun _ => .done rfl

theorem store_frame (ip : y.pc = 0x207818) : Cert 1 y (fun z => z = putFrame y) := by
  refine Cert.store64Rip ip207818 0x62a988 0x20781f (by decide +kernel) rfl ip ?_ (.done rfl)
  unfold Workspace
  direct_bounds

theorem add_bytes (ip : y.pc = 0x20781f) : Cert 1 y (fun z => z = addBytes y) := by
  apply Cert.atPc ip
  exact .issue ip20781f rfl trivial fun _ => .done rfl

theorem store_bytes (ip : y.pc = 0x207822) : Cert 1 y (fun z => z = putBytes y) := by
  refine Cert.store64Rip ip207822 0x62a990 0x207829 (by decide +kernel) rfl ip ?_ (.done rfl)
  unfold Workspace
  direct_bounds

theorem success (ip : y.pc = 0x207829) : Cert 1 y (fun z => z = approve y) := by
  apply Cert.atPc ip
  exact .issue ip207829 rfl trivial fun _ => .done rfl

def charged (x : View) :=
  memStore (memStore x.ram 0x62a988 (frames x.ram + 1)) 0x62a990 (bytes x.ram + x.regs[7])

def changes (x : View) := if denied x then 0 else 5

structure Updated (x z : View) : Prop where
  pc : z.pc = 0x20782e
  ax : z.regs[0] = if denied x then 0 else 1
  regs : KeepsRegs [0,1,2,6,8] x.regs z.regs
  ram : z.ram = if denied x then x.ram else charged x

theorem store_values (h : Tested x y) :
    (incFrame y).regs[2] = frames x.ram + 1 ∧
    (addBytes (putFrame (incFrame y))).regs[1] = bytes x.ram + x.regs[7] ∧
    (putBytes (addBytes (putFrame (incFrame y)))).ram = charged x := by
  have di := h.regs 7 (by decide) (by decide)
  simp [incFrame,putFrame,addBytes,putBytes,charged,View.put,h.cx,h.dx,di,h.ram]

def acceptedExit (y : View) := approve (putBytes (addBytes (putFrame (incFrame y))))

theorem updated_exit (h : Tested x y) (ok : denied x = false) :
    Updated x (acceptedExit y) := by
  unfold acceptedExit
  refine ⟨rfl,by simp [ok,approve,View.put],?_,by simpa [ok,approve] using (store_values h).2.2⟩
  intro j hj free
  have same := h.regs j hj free
  simp at free
  obtain ⟨a0,a1,a2,_,_⟩ := free
  simp [approve,putBytes,addBytes,putFrame,incFrame,View.put,
    Ne.symm a0,Ne.symm a1,Ne.symm a2,same]

theorem charged_counts (ok : denied x = false) :
    (frames (charged x)).toNat = (frames x.ram).toNat + 1 ∧
    (bytes (charged x)).toNat = (bytes x.ram).toNat + x.regs[7].toNat ∧
    (frames (charged x)).toNat ≤ 1048576 ∧ (bytes (charged x)).toNat ≤ 1073741824 := by
  have hf : frames (charged x) = frames x.ram + 1 := by
    unfold charged frames
    rw [read_past _ _ _ _ _ (by decide),word64_at]
  have hb : bytes (charged x) = bytes x.ram + x.regs[7] := by
    unfold charged bytes
    rw [word64_at]
  rw [hf,hb]
  exact accepted ok

end Kernel.Proofs.Direct.SlotModel.EgressRun

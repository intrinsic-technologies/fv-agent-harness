import Kernel.Proofs.ColdGuardRngWriteLimit

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def entryCost (x : View) : Nat :=
  if x.regs[1] = 0 then 21 else
  if 0x7fffff < x.regs[6].toNat then 23 else
  if 0x800000 < x.regs[6].toNat + x.regs[1].toNat then 28 else 20

def Entry (x : View) (s : Addr) : View → Prop :=
  if x.regs[1] = 0 then Returned x s 0 (saved s x) else
  if 0x800000 < x.regs[6].toNat + x.regs[1].toNat then
    Returned x s noSpace (saved s x)
  else Limited x s

variable {x y : View} {s : Addr}

theorem check (h : Pushed x s y) (nz : x.regs[1] ≠ 0) : Cert 6 y (Position x s) := by
  refine (testLength h).bind (m := 4) ?_
  rintro z ⟨ip,regs,ram⟩
  exact testPosition h (ip.trans (ite_eq_right nz)) regs ram

theorem emptyWrite (st : Stack s) (pc : x.pc = 0x203470) (sp : x.regs[4] = s+136)
    (fetch : memLoad x.ram (s+136) 64 = 0x20283e) (zero : x.regs[1] = 0) :
    Cert 21 x (Returned x s 0 (saved s x)) := by
  refine (push pc sp st).bind (m := 12) fun _ h => ?_
  refine (testLength h).bind (m := 10) ?_
  rintro z ⟨ip,regs,ram⟩
  have eq := ram.trans h.ram
  have words : Words x s z.ram := eq.symm ▸ st.words fetch
  have top : Upper x z := by intro j hj high; rw [regs]; exact h.upper j hj high
  rw [← eq]
  exact empty (ip.trans (ite_eq_left zero)) (by rw [regs,h.sp]) st words top

theorem entry (st : Stack s) (pc : x.pc = 0x203470) (sp : x.regs[4] = s+136)
    (fetch : memLoad x.ram (s+136) 64 = 0x20283e) :
    Cert (entryCost x) x (Entry x s) := by
  unfold entryCost Entry
  by_cases z : x.regs[1] = 0
  · rw [ite_eq_left z,ite_eq_left z]
    exact emptyWrite st pc sp fetch z
  rw [ite_eq_right z,ite_eq_right z]
  have beginWrite : Cert 15 x (Position x s) :=
    (push pc sp st).bind (m := 6) fun _ h => check h z
  by_cases large : 0x7fffff < x.regs[6].toNat
  · have endLarge : 0x800000 < x.regs[6].toNat + x.regs[1].toNat := by
      have nz : x.regs[1].toNat ≠ 0 := by
        intro eq
        exact z (BitVec.eq_of_toNat_eq eq)
      omega
    rw [ite_eq_left large,ite_eq_left endLarge]
    refine beginWrite.bind (m := 8) fun y h => ?_
    rw [← h.ram]
    exact restore (h.pc.trans (ite_eq_left large)) h.sp st h.ax
      (by rw [h.ram]; exact st.words fetch) h.upper
  rw [ite_eq_right large]
  have limited : Cert 20 x (Limited x s) :=
    beginWrite.bind (m := 5) fun _ h => testRoom h (Nat.le_of_not_lt large)
  by_cases over : 0x800000 < x.regs[6].toNat + x.regs[1].toNat
  · rw [ite_eq_left over,ite_eq_left over]
    refine limited.bind (m := 8) fun y h => ?_
    rw [← h.ram]
    exact restore (h.pc.trans (ite_eq_left over)) h.sp st h.ax
      (by rw [h.ram]; exact st.words fetch) h.upper
  rw [ite_eq_right over,ite_eq_right over]
  exact limited

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite

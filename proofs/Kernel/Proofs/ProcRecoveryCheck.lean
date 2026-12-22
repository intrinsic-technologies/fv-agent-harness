import Kernel.Proofs.ProcRecoveryCheckScan
import Kernel.Proofs.UserMapRunRegs

namespace Kernel.Proofs.Direct.ProcRecovery.Check
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem ip20629c : Site 0x20629c (UserMap.sub64 0x48 0xf7) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

variable {s ph size : Addr} {x y : View}

theorem remaining (r : AtLimit s ph x y) :
    Cert 1 y (fun z => Address s ph (userMmapBase - phVa x.ram ph) x z ∧ z.pc = 0x20629f) := by
  obtain ⟨a,pc⟩ := r
  apply Cert.atPc pc
  reg_step ip20629c with [UserMap.sub64,UserMap.sub_value,a.di,a.va]
  apply Cert.done
  refine ⟨⟨⟨?_,a.regs.trans ?_,a.mem,?_⟩,?_,?_,?_⟩,rfl⟩
  · simpa using a.sp
  · intro j hj keep
    have di : 7 ≠ j := fun e => keep (by simp [scratch,e])
    simp [di]
  · simpa using a.error
  · simp
  · simpa using a.va
  · simpa using a.len

def tailCost (m : Ram) (ph : Addr) := 1 + (2 + if overflow m ph then 2 else 5)

theorem finish (h : Caller s ph size x) (r : AtLimit s ph x y) :
    Cert (tailCost x.ram ph) y (Post s ph x (!overflow x.ram ph)) := by
  unfold tailCost
  refine (remaining r).bind ?_
  rintro z ⟨a,pc⟩
  refine (endBound a pc).bind ?_
  rintro t ⟨b,ip⟩
  cases e : overflow x.ram ph with
  | true =>
    exact reject h b.toActive (by simpa [target,e] using ip)
  | false =>
    exact accept h b.toActive (by simpa [target,e] using ip) b.len b.va

def cost (m : Ram) (ph size : Addr) :=
  scanCost m ph size + if early m ph size then 0 else tailCost m ph

theorem run (h : Caller s ph size x) :
    Cert (cost x.ram ph size) x (Post s ph x (valid x.ram ph size)) := by
  have first := scan h
  rw [cost,valid_eq]
  by_cases e : early x.ram ph size = true
  · rw [ite_eq_left e] at first
    rw [ite_eq_left e,Nat.add_zero,e,Bool.true_or]
    exact first
  rw [ite_eq_right e] at first
  rw [ite_eq_right e,Bool.eq_false_iff.mpr e,Bool.false_or]
  exact first.bind fun _ r => finish h r

theorem accepted (h : Caller s ph size x) (v : PhdrValid x.ram ph size) :
    Cert 27 x (Post s ph x true) := by
  have ok := (valid_iff x.ram ph size).mpr v
  have guards : big x.ram ph = false ∧ empty x.ram ph = false ∧
      offsetBad x.ram ph size = false ∧ shortFile x.ram ph size = false ∧
      outside x.ram ph = false ∧ overflow x.ram ph = false := by
    simpa [valid,and_assoc] using ok
  obtain ⟨b,e,o,f,a,r⟩ := guards
  have result := run h
  rw [ok] at result
  simpa only [cost,scanCost,early,tailCost,b,e,o,f,a,r,Bool.false_or,
    Bool.false_eq_true,↓reduceIte] using result

end Kernel.Proofs.Direct.ProcRecovery.Check

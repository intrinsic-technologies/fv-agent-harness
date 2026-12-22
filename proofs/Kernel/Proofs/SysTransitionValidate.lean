import Kernel.Proofs.SysTransitionCheckSites
import Kernel.Proofs.ScheduleRunValidate

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs
open Kernel.Proofs.Direct.SlotModel.Schedule (AtFrame userIP userCS userSS cmp_ne shr47)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {m : Ram}

def ValidReturn (m : Ram) : Prop :=
  userCS m = 0x2b ∧ userSS m = 0x23 ∧ (userIP m).toNat < 2^47

theorem sysret_cs (pc : x.pc = 0x2070c8) (tf : x.regs[7] = 0x123ff50) :
    Cert 3 x (AtFrame x.ram (if userCS x.ram = 0x2b then 0x2070da else 0x2071c8)) := by
  apply Cert.atPc pc
  slot_step ip2070c8 with [tf]
  slot_step ip2070cb with [tf]
  · slot_guard [tf]
  refine Cert.jcc32 ip2070d4 0x2071c8 0x2070da (by decide +kernel) (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,rfl⟩
  · simp [cmp_ne,userCS]
  · simp

theorem sysret_ss (h : AtFrame m 0x2070da x) :
    Cert 2 x (AtFrame m (if userSS m = 0x23 then 0x2070e9 else 0x2071c8)) := by
  apply Cert.atPc h.pc
  slot_step ip2070da with [h.sp]
  · slot_guard [h.sp]
  refine Cert.jcc32 ip2070e3 0x2071c8 0x2070e9 (by decide +kernel) (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,h.sp,h.ram⟩
  simp [cmp_ne,userSS,h.ram]

theorem sysret_ip (h : AtFrame m 0x2070e9 x) :
    Cert 4 x (fun y =>
      AtFrame m (if (userIP m).toNat < 2^47 then 0x2070fe else 0x2071c8) y ∧
      y.regs[1] = userIP m) := by
  apply Cert.atPc h.pc
  slot_step ip2070e9 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip2070f1 with []
  slot_step ip2070f4 with []
  refine Cert.jcc32 ip2070f8 0x2071c8 0x2070fe (by decide +kernel) (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨?_,?_,h.ram⟩,?_⟩
  · simp [shr47,userIP,h.ram]
    split <;> split <;> first | rfl | omega
  · simp [h.sp]
  · simp [userIP,h.ram]

theorem validate_sysret (pc : x.pc = 0x2070c8) (tf : x.regs[7] = 0x123ff50)
    (ok : ValidReturn x.ram) :
    Cert 9 x (fun y => AtFrame x.ram 0x2070fe y ∧ y.regs[1] = userIP x.ram) := by
  have a := sysret_cs pc tf
  rw [ite_eq_left ok.1] at a
  refine a.bind (m := 6) fun _ ha => ?_
  have b := sysret_ss ha
  rw [ite_eq_left ok.2.1] at b
  refine b.bind (m := 4) fun _ hb => ?_
  have c := sysret_ip hb
  rw [ite_eq_left ok.2.2] at c
  exact c

def rejectionCost (m : Ram) : Nat :=
  if userCS m = 0x2b then (if userSS m = 0x23 then 9 else 5) else 3

theorem reject_sysret (pc : x.pc = 0x2070c8) (tf : x.regs[7] = 0x123ff50)
    (bad : ¬ValidReturn x.ram) :
    Cert (rejectionCost x.ram) x (AtFrame x.ram 0x2071c8) := by
  unfold rejectionCost
  have a := sysret_cs pc tf
  by_cases cs : userCS x.ram = 0x2b
  · rw [ite_eq_left cs] at a
    have b : Cert 5 x (AtFrame x.ram (if userSS x.ram = 0x23 then 0x2070e9 else 0x2071c8)) :=
      a.bind (m := 2) fun _ => sysret_ss
    by_cases ss : userSS x.ram = 0x23
    · rw [ite_eq_left ss] at b
      have hi : ¬(userIP x.ram).toNat < 2^47 := fun ip => bad ⟨cs,ss,ip⟩
      rw [ite_eq_left cs,ite_eq_left ss]
      refine b.bind (m := 4) fun _ hb => ?_
      have c := sysret_ip hb
      rw [ite_eq_right hi] at c
      exact c.weaken fun _ h => h.1
    · rw [ite_eq_right ss] at b
      rw [ite_eq_left cs,ite_eq_right ss]
      exact b
  · rw [ite_eq_right cs] at a
    rw [ite_eq_right cs]
    exact a

end Kernel.Proofs.Direct.SlotModel.SysTransition

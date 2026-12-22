import Kernel.Proofs.ScheduleRunIretSites
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

slot_rule Schedule.ip20715c
slot_rule Schedule.ip20715f
slot_rule Schedule.ip207168
slot_rule Schedule.ip20716a
slot_rule Schedule.ip207173
slot_rule Schedule.ip207175
slot_rule Schedule.ip20717d
slot_rule Schedule.ip207181
slot_rule Schedule.ip207183
slot_rule Schedule.ip20718b
slot_rule Schedule.ip20718f
slot_rule Schedule.ip207191
slot_rule Schedule.ip20719f
slot_rule Schedule.ip2071a3

structure AtFrame (m : Ram) (ip : Addr) (y : View) : Prop where
  pc : y.pc = ip
  sp : y.regs[4] = 0x123ff50
  ram : y.ram = m

abbrev userIP (m : Ram) := memLoad m 0x123ffd8 64
abbrev userCS (m : Ram) := memLoad m 0x123ffe0 64
abbrev userSP (m : Ram) := memLoad m 0x123fff0 64
abbrev userSS (m : Ram) := memLoad m 0x123fff8 64

abbrev ValidFrame (m : Ram) : Prop :=
  userCS m = 0x2b ∧ userSS m = 0x23 ∧
    (userIP m).toNat < 2^47 ∧ (userSP m).toNat < 2^47

theorem cmp_ne (v k : Addr) : condHolds 5#4 (cmpSpec v k) = !(v == k) := neq_branch _ _

theorem shr47 (old : StatusFlags) (of af : Bool) (x : Addr) :
    condHolds 5#4 (shrSpec old of af 47 x).2 = decide (¬ x.toNat < 2^47) := by
  change (!(x >>> 47 == 0)) = _
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
  simp only [Ne,← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.reduceToNat,
    Nat.shiftRight_eq_div_pow]
  omega

variable {x : View} {m : Ram}

theorem check_cs (pc : x.pc = 0x20715c) (tf : x.regs[7] = 0x123ff50) :
    Cert 3 x (AtFrame x.ram (if userCS x.ram = 0x2b then 0x20716a else 0x2071c8)) := by
  apply Cert.atPc pc
  slot_step ip20715c with [tf]
  slot_step ip20715f with [tf]
  · slot_guard [tf]
  refine Cert.jcc ip207168 0x2071c8 0x20716a (by decide +kernel) (by decide) (by decide)
    (by rfl) ?_
  apply Cert.done
  refine ⟨?_,?_,rfl⟩
  · simp [cmp_ne,userCS]
  · simp

theorem check_ss (h : AtFrame m 0x20716a x) :
    Cert 2 x (AtFrame m (if userSS m = 0x23 then 0x207175 else 0x2071c8)) := by
  apply Cert.atPc h.pc
  slot_step ip20716a with [h.sp]
  · slot_guard [h.sp]
  refine Cert.jcc ip207173 0x2071c8 0x207175 (by decide +kernel) (by decide) (by decide)
    (by rfl) ?_
  apply Cert.done
  refine ⟨?_,h.sp,h.ram⟩
  simp [cmp_ne,userSS,h.ram]

theorem check_ip (h : AtFrame m 0x207175 x) :
    Cert 3 x (AtFrame m (if (userIP m).toNat < 2^47 then 0x207183 else 0x2071c8)) := by
  apply Cert.atPc h.pc
  slot_step ip207175 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip20717d with [h.sp]
  refine Cert.jcc ip207181 0x2071c8 0x207183 (by decide +kernel) (by decide) (by decide)
    (by rfl) ?_
  apply Cert.done
  refine ⟨?_,?_,h.ram⟩
  · simp [shr47,userIP,h.ram]
    split <;> split <;> first | rfl | omega
  · simp [h.sp]

theorem check_sp (h : AtFrame m 0x207183 x) :
    Cert 3 x (AtFrame m (if (userSP m).toNat < 2^47 then 0x207191 else 0x2071c8)) := by
  apply Cert.atPc h.pc
  slot_step ip207183 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip20718b with [h.sp]
  refine Cert.jcc ip20718f 0x2071c8 0x207191 (by decide +kernel) (by decide) (by decide)
    (by rfl) ?_
  apply Cert.done
  refine ⟨?_,?_,h.ram⟩
  · simp [shr47,userSP,h.ram]
    split <;> split <;> first | rfl | omega
  · simp [h.sp]

theorem validate (pc : x.pc = 0x20715c) (tf : x.regs[7] = 0x123ff50)
    (ok : ValidFrame x.ram) : Cert 11 x (AtFrame x.ram 0x207191) := by
  have a := check_cs pc tf
  rw [ite_eq_left ok.1] at a
  refine a.bind (m := 8) fun _ ha => ?_
  have b := check_ss ha
  rw [ite_eq_left ok.2.1] at b
  refine b.bind (m := 6) fun _ hb => ?_
  have c := check_ip hb
  rw [ite_eq_left ok.2.2.1] at c
  refine c.bind (m := 3) fun _ hc => ?_
  have d := check_sp hc
  rw [ite_eq_left ok.2.2.2] at d
  exact d

end Kernel.Proofs.Direct.SlotModel.Schedule

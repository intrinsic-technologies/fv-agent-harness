import Kernel.Proofs.SysTransitionTarget
import Kernel.Proofs.SysTransitionRegisters

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

variable {x y : View} {i : Fin 16} {s : TraceStates} {j : Nat} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem Fresh.savedAt (h : Fresh i x y) (k : Nat) (small : k < 22) :
    saved y (512 + 8*k) = trapWord x.regs k := by
  unfold saved
  rw [h.proc,← bump_add,← BitVec.add_assoc]
  exact (h.words k small).read

omit [Kernel.Proofs.NetworkConfig] in
theorem Fresh.arguments (h : Fresh i x y) :
    number y = x.regs[0] ∧ saved y 0x248 = x.regs[7] ∧ saved y 0x250 = x.regs[6] ∧
    saved y 0x258 = x.regs[2] ∧ saved y 0x228 = x.regs[10] ∧ saved y 0x238 = x.regs[8] :=
  ⟨h.savedAt 14 (by decide),h.savedAt 9 (by decide),h.savedAt 10 (by decide),
    h.savedAt 11 (by decide),h.savedAt 5 (by decide),h.savedAt 7 (by decide)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Fresh.user (h : Fresh i x y) (old : X86.State Ram)
    (r : x.regs = Direct.SysTransition.savedRegs old ip) :
    number y = regRax old ∧ saved y 0x248 = regRdi old ∧ saved y 0x250 = regRsi old ∧
    saved y 0x258 = regRdx old ∧ saved y 0x228 = old.GPR[10] ∧ saved y 0x238 = old.GPR[8] := by
  obtain ⟨a,b,c,d,e,f⟩ := h.arguments
  obtain ⟨ax,_,dx,_,si,di,r8,r10,_⟩ := Direct.SysTransition.saved_arguments old ip
  rw [r] at a b c d e f
  exact ⟨a.trans ax,b.trans di,c.trans si,d.trans dx,e.trans r10,f.trans r8⟩

structure Origin (s : TraceStates) (j : Nat) (i : Fin 16) (ip : Addr) (x : View) : Prop where
  entered : Transport.entered pin s j i
  roles : Roles s j
  runnable : field (s j) i lm.procStateOff = 1
  current : ramReadU32 (s j).cpu.external lm.currentSlotAddr = i.val.toUInt32
  guards : Frame GuardBytes (s j).cpu.external x.ram
  regs : x.regs = Direct.SysTransition.savedRegs (s j).cpu ip
  pc : x.pc = 0x207070

theorem Origin.fresh (o : Origin s j i ip x) : Cert 162 x (Fresh i x) :=
  entry_to_target o.pc ((same_current o.guards).trans o.current)

theorem Origin.denied (o : Origin s j i ip x) (other : ¬Transport.service lm s j)
    (raw : ServiceNumber (regRax (s j).cpu)) :
    Cert 186 x (fun z => ∃ y, Fresh i x y ∧ Rejected y 0x200cae SysTransition.denied z) := by
  apply Cert.bind (m := 24) o.fresh
  intro y h
  exact (raw_denied_at h.toCaller o.roles o.entered o.runnable o.current other raw
    (h.user _ o.regs).1).weaken fun _ post => ⟨y,h,post⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

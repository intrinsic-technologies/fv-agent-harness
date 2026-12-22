import Kernel.Proofs.RoleLoaderLengthSites
import Kernel.Proofs.RoleLoaderEnter
import Kernel.Proofs.ProcRecoveryMagic

noncomputable section

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Role.nameSize : Role → Nat
  | .service => 7
  | .tools => 5
  | .core => 4

theorem Role.short (r : Role) : 0 < r.nameSize ∧ r.nameSize ≤ 7 := by cases r <;> decide

theorem Role.rom (r : Role) : Inside inRO r.argv0 (r.nameSize+1) := by
  cases r <;> simp [Role.argv0,Role.nameSize,Inside,inRO] <;> intros <;> omega

theorem Role.fixed (r : Role) : Inside fixedRO r.argv0 (r.nameSize+1) := by
  cases r <;> simp [Role.argv0,Role.nameSize,Inside,fixedRO,inRO,configurable,filterOffset] <;>
    intros <;> omega

theorem Role.end_byte (r : Role) (i : Nat) (hi : i ≤ r.nameSize) :
    ((fixedAt (r.argv0 + bump i)).toBitVec == 0) = decide (i = r.nameSize) := by
  have bytes : ∀ j : Fin (r.nameSize+1),
      ((pinnedByte ((r.argv0 + bump j.val).toNat - 0x1ff000)).toBitVec == 0) =
        decide (j.val = r.nameSize) := by
    cases r <;> decide +kernel
  rw [fixedAt]
  exact bytes ⟨i,by omega⟩

def romCmp (am : AddrMode) : Form where
  bytes := (ProcRecovery.Magic.cmpByte am 0).bytes
  book := (ProcRecovery.Magic.cmpByte am 0).book
  guard x := Inside fixedRO (x.ea am (3+am.tail.length)) 1
  eval x _ :=
    let k := 3+am.tail.length
    let byte := (fixedAt (x.ea am k)).toBitVec
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,(cmpSpec byte 0).store x.flags,.none⟩

theorem romCmp_ok (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (romCmp am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside fixedRO (am.addrAt s k) 1 := ea.symm ▸
    (show Inside fixedRO ((project s).ea am k) 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8 guard.1
  have val := h.code.byte guard
  have len : (romCmp am).bytes.length = k := by
    simp [romCmp,ProcRecovery.Magic.cmpByte,k]; omega
  have safe : DataReadable s (am.addrAt s k) 1 := by
    refine ⟨guard.1,guard.2.1,fun i hi => ?_⟩
    change (peek s.external.ram _).isSome
    exact h.present _ (Inputs.rom (guard.byte i hi).1)
  have step := IRQ.Library.X86Proofs.cmp_m8_imm8_step s h.armed [] (by simp) (by decide)
    rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg 0
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) safe
  let out := fun t : BusCpu => cmpSpec (memLoad t.external (am.addrAt s k) 8) 0
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_loadFlags s k out 0
    (BitVec.add s.RIP (BitVec.ofNat 64 k)),advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  change (out s).store s.RFLAGS = _
  unfold out
  rw [rd,val,ea]
  rfl

theorem ip207000 : Site 0x207000 (romCmp (.sib 7 (some 0) 0 .none)) :=
  ⟨romCmp_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem name_check {x : View} {r : Role} {i : Nat}
    (pc : x.pc = 0x207000) (src : x.regs[7] = r.argv0) (idx : x.regs[0] = bump i)
    (hi : i ≤ r.nameSize) : Cert 2 x (fun y =>
      y.pc = (if i = r.nameSize then 0x207011 else 0x207006) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  have addr : x.ea (.sib 7 (some 0) 0 .none) 4 = r.argv0 + bump i := by
    simp [View.ea,View.reg,Disp.value,idx,src]
  refine Cert.issue ip207000 pc ?_ fun _ => ?_
  · change Inside fixedRO (x.ea (.sib 7 (some 0) 0 .none) 4) 1
    rw [addr]
    exact r.fixed.sub i 1 (by omega)
  change Cert 1 ⟨x.pc+4,x.regs,(cmpSpec (fixedAt
    (x.ea (.sib 7 (some 0) 0 .none) 4)).toBitVec 0).store x.flags,x.ram⟩ _
  rw [addr,pc]
  refine Cert.jcc ip207004 0x207011 0x207006 (by decide) (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  have eq (x : BitVec 8) : condHolds 4 (cmpSpec x 0) = (x == 0) := by
    change (x - 0#8 == 0) = _
    rw [BitVec.sub_zero]
  simp only [StatusFlags.ofRFLAGS_store,eq,r.end_byte i hi,decide_eq_true_eq]

end Kernel.Proofs.Direct.RoleLoader

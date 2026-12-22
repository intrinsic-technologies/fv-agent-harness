import Kernel.Proofs.ProcRecoveryRegs
import Kernel.Proofs.ProcRecoveryCountForms
import Kernel.Proofs.ProcRecoveryMagic
import Kernel.Proofs.ProcRecoveryIdent
import Kernel.Proofs.WordCompareElf
import Kernel.Proofs.ProcRecoveryCount
import Kernel.Proofs.ProcRecoveryRd64
import Kernel.Proofs.ProcRecoverySrcSites
import Kernel.Proofs.ProcRecoverySrcStack
import Kernel.Proofs.ProcRecoverySrcFlags
import Kernel.Proofs.ProcRecoverySrcArgs
import Kernel.Proofs.ProcRecoverySrcDispatch
import Kernel.Proofs.ProcRecoveryTableSites
import Kernel.Proofs.ProcRecoveryTableRead
import Kernel.Proofs.ProcRecoveryTableArgs
import Kernel.Proofs.ProcRecoveryTableFlow
import Kernel.Proofs.ProcRecoveryTableBoot
import Kernel.Proofs.ProcRecoveryValidateSites
import Kernel.Proofs.ProcRecoveryValidateStack
import Kernel.Proofs.ProcRecoveryValidateEnter
import Kernel.Proofs.ProcRecoveryValidateArgs
import Kernel.Proofs.ProcRecoveryHeader
import Kernel.Proofs.NetRunTxCursorSites
import Kernel.Proofs.FamilyVmMmapSites
import Kernel.Proofs.NicAdminStrnlen
import Kernel.Proofs.SlotModelReuse
import Kernel.Proofs.SlotStackCert
import Kernel.Proofs.ProcRecoveryColdEntry

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
slot_rule ProcRecovery.movzx16X_ok
slot_rule ProcRecovery.movzx16_local
slot_rule ProcRecovery.movzx16X_local
slot_rule ProcRecovery.ip20601a
slot_rule ProcRecovery.ip20605c
slot_rule ProcRecovery.imul32Imm8X_ok
slot_rule ProcRecovery.test16X_ok
slot_rule ProcRecovery.ip206016
slot_rule ProcRecovery.ip206044
slot_rule ProcRecovery.ip206063
slot_rule ProcRecovery.Magic.cmpByte_local
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Magic
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.ProcRecovery.Magic (cmpByte)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

structure Pair (pc a next : Addr) (v : BitVec 8) : Prop where
  run : ∀ {x : View}, x.pc = pc → Cert 2 x (fun y =>
    y.pc = (if memLoad x.ram a 8 = v then next else 0x206198) ∧
    y.regs = x.regs ∧ y.ram = x.ram)

theorem pair {pc a mid next : Addr} {disp jump : BitVec 32} {v : UInt8}
    (cmp : Site pc (cmpByte (.rip disp) v)) (jne : Site mid (Form.jcc32 5 jump))
    (ea : pc+7+disp.signExtend 64 = a) (afterCmp : pc+7 = mid)
    (dest : mid+6+jump.signExtend 64 = 0x206198) (fall : mid+6 = next)
    (inp : Inside Inputs a 1) : Pair pc a next v.toBitVec := by
  constructor
  intro x ip
  refine Cert.issue cmp ip ?_ fun _ => ?_
  · change Inside Inputs (x.pc+7+disp.signExtend 64) 1
    rw [ip,ea]; exact inp
  change Cert 1 ⟨x.pc+7,x.regs,(cmpSpec (memLoad x.ram
    (x.pc+7+disp.signExtend 64) 8) (v.toBitVec.signExtend 8)).store x.flags,x.ram⟩ _
  rw [ip,ea,afterCmp]
  refine Cert.jcc32 jne 0x206198 next dest fall (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  have ne (b c : BitVec 8) : condHolds 5#4 (cmpSpec b c) = !(b == c) := neq_branch b c
  simp [ne]

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Magic
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Magic
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Magic (cmpByte)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

theorem checkElfMagicPrefix : Pair 0x205f7e 0x629580 0x205f8b 0x7f := by
  have cmp : Site 0x205f7e (cmpByte (.rip 0x4235fb) 0x7f) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205f85 (Form.jcc32 5 0x20d) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact pair cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Inputs 0x629580 1 by direct_bounds)

theorem checkElfMagicE : Pair 0x205f8b 0x629581 0x205f98 0x45 := by
  have cmp : Site 0x205f8b (cmpByte (.rip 0x4235ef) 0x45) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205f92 (Form.jcc32 5 0x200) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact pair cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Inputs 0x629581 1 by direct_bounds)

theorem checkElfMagicL : Pair 0x205f98 0x629582 0x205fa5 0x4c := by
  have cmp : Site 0x205f98 (cmpByte (.rip 0x4235e3) 0x4c) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205f9f (Form.jcc32 5 0x1f3) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact pair cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Inputs 0x629582 1 by direct_bounds)

theorem checkElfMagicF : Pair 0x205fa5 0x629583 0x205fb2 0x46 := by
  have cmp : Site 0x205fa5 (cmpByte (.rip 0x4235d7) 0x46) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205fac (Form.jcc32 5 0x1e6) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact pair cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Inputs 0x629583 1 by direct_bounds)

theorem checkElfClass64 : Pair 0x205fb2 0x629584 0x205fbf 0x2 := by
  have cmp : Site 0x205fb2 (cmpByte (.rip 0x4235cb) 0x2) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205fb9 (Form.jcc32 5 0x1d9) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact pair cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Inputs 0x629584 1 by direct_bounds)

theorem checkElfLittleEndian : Pair 0x205fbf 0x629585 0x205fcc 0x1 := by
  have cmp : Site 0x205fbf (cmpByte (.rip 0x4235bf) 0x1) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205fc6 (Form.jcc32 5 0x1cc) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact pair cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Inputs 0x629585 1 by direct_bounds)

structure Post (dst : Addr) (ok : Bool) (x y : View) : Prop where
  pc : y.pc = if ok then dst else 0x206198
  regs : y.regs = x.regs
  ram : y.ram = x.ram

structure Chain (pc dst : Addr) where
  valid : Ram → Bool
  cost : Ram → Nat
  run : ∀ {x : View}, x.pc = pc → Cert (cost x.ram) x (Post dst (valid x.ram) x)

def stop (dst : Addr) : Chain dst dst :=
  ⟨fun _ => true,fun _ => 0,fun ip => .done ⟨ip,rfl,rfl⟩⟩

def Pair.thenCheck {pc a next dst : Addr} {v : BitVec 8}
    (test : Pair pc a next v) (tail : Chain next dst) : Chain pc dst where
  valid m := (memLoad m a 8 == v) && tail.valid m
  cost m := if memLoad m a 8 = v then 2 + tail.cost m else 2
  run := by
    intro x ip
    by_cases e : memLoad x.ram a 8 = v
    · rw [ite_eq_left e,beq_iff_eq.mpr e,Bool.true_and]
      refine (test.run ip).bind ?_
      rintro y ⟨p,r,m⟩
      rw [ite_eq_left e] at p
      have t := tail.run p
      rw [m] at t
      exact t.weaken fun _ z => ⟨z.pc,z.regs.trans r,z.ram.trans m⟩
    · rw [ite_eq_right e,beq_eq_false_iff_ne.mpr e,Bool.false_and]
      refine (test.run ip).weaken ?_
      rintro y ⟨p,r,m⟩
      rw [ite_eq_right e] at p
      exact ⟨p,r,m⟩

def checks : Chain 0x205f7e 0x205fcc :=
  checkElfMagicPrefix.thenCheck (checkElfMagicE.thenCheck (checkElfMagicL.thenCheck (checkElfMagicF.thenCheck
    (checkElfClass64.thenCheck (checkElfLittleEndian.thenCheck (stop 0x205fcc))))))

def Valid (m : Ram) : Prop :=
  memLoad m 0x629580 8 = 0x7f ∧ memLoad m 0x629581 8 = 0x45 ∧
  memLoad m 0x629582 8 = 0x4c ∧ memLoad m 0x629583 8 = 0x46 ∧
  memLoad m 0x629584 8 = 2 ∧ memLoad m 0x629585 8 = 1

theorem valid_iff (m : Ram) : checks.valid m = true ↔ Valid m := by
  simp [checks,Pair.thenCheck,stop,Valid]

theorem steps (m : Ram) (valid : Valid m) : checks.cost m = 12 := by
  obtain ⟨a,b,c,d,e,f⟩ := valid
  simp only [checks,Pair.thenCheck,stop,a,b,c,d,e,f,↓reduceIte]

theorem run {x : View} (ip : x.pc = 0x205f7e) :
    Cert (checks.cost x.ram) x (Post 0x205fcc (checks.valid x.ram) x) := checks.run ip

theorem accepted {x : View} (ip : x.pc = 0x205f7e) (valid : EhdrMagicValid x.ram) :
    Cert 12 x (Post 0x205fcc true x) := by
  obtain ⟨a,b,c,d,e,f,_⟩ := valid
  have v : Valid x.ram := ⟨a,b,c,d,e,f⟩
  have cert := run ip
  rw [(valid_iff _).mpr v,steps _ v] at cert
  exact cert

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Magic
namespace Kernel.Proofs.Direct.SlotModel

slot_rule PrepPci.cmpAx_ok
slot_rule ProcRecovery.Count.ip205ff6
slot_rule ProcRecovery.Count.ip205ffe
slot_rule ProcRecovery.Count.ip206002
slot_rule ProcRecovery.Count.ip206006
slot_rule ProcRecovery.Count.accepted_iff
slot_rule ProcRecovery.Count.area
slot_rule ProcRecovery.Count.load
slot_rule ProcRecovery.Count.branch
slot_rule ProcRecovery.Count.run
slot_rule ProcRecovery.Rd64.ip206240
slot_rule ProcRecovery.Rd64.ip206241
slot_rule ProcRecovery.Rd64.ip206244
slot_rule ProcRecovery.Rd64.ip206247
slot_rule ProcRecovery.Rd64.ip206248
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Rd64
open X86 X86.Machine X86Proofs
open Kernel.Proofs.Direct.ProcRecovery.Rd64 (Post ReadAt)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s ret a : Addr} {x : View}
structure Caller (s ret a : Addr) (x : View) : Prop where
  pc : x.pc = 0x206240
  sp : x.regs[4] = s + 8
  arg : x.regs[7] = a
  area : Inside Inputs a 8
  stack : Inside Workspace s 16
  apart : Separate s 8 a 8
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s + 8) 64 = ret

theorem run (h : Caller s ret a x) : Cert 5 x (Post s ret a x) := by
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  have top : Inside Workspace s 8 :=
    ⟨by have := h.stack.1; omega, h.stack.2.1, fun p lo hi => h.stack.2.2 p lo (by omega)⟩
  have saved : Inside Inputs s 8 := top.mono fun _ => Workspace.input
  have second : Inside Inputs (s + 8) 8 :=
    (h.stack.sub 8 8 (by decide)).mono fun _ => Workspace.input
  have get : memLoad (memStore x.ram s x.regs[5]) (s + 8) 64 = ret := by
    rw [read_past _ _ _ _ _ ?_, h.fetch]
    have limit := h.stack.1
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega
  have past : memLoad (memStore x.ram s x.regs[5]) a 64 = memLoad x.ram a 64 :=
    read_past x.ram s x.regs[5] a 64 h.apart
  apply Cert.atPc h.pc
  slot_step ip206240 with []
  · rw [off]; exact top
  slot_step ip206241 with []
  refine Cert.issue ip206244 ?_ ?_ (fun _ => ?_)
  case refine_1 => first | rfl | (direct_wide; done)
  all_goals try direct_wide
  · rw [h.arg]; exact h.area
  slot_step ip206247 with []
  · rw [off]; exact saved
  refine Cert.retTo ip206248 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,off] using second
  · simpa [View.sp,View.reg,off] using get
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · simp [View.put,View.sp,View.reg,off,BitVec.add_assoc]
  · simp [View.put,off,h.arg,past]
  · intro j hj keep
    simp at keep
    obtain ⟨na,sp⟩ := keep
    by_cases bp : j = 5
    · subst j
      simp [View.put,off,word64_at]
    · simp [View.put,Ne.symm sp,Ne.symm bp,Ne.symm na]
  · simp [off]

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Rd64
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Rd64
open X86 X86.Machine X86Proofs
open Kernel.Proofs.Direct.ProcRecovery.Rd64 (Post ReadAt)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s ret a : Addr} {x : View}
theorem atCall (site : ReadAt ret a) (low : 0x123fe10 ≤ s.toNat)
    (high : s.toNat ≤ 0x123fec0)
    (pc : x.pc = 0x206240) (sp : x.regs[4] = s + 8)
    (arg : x.regs[7] = a) (fetch : memLoad x.ram (s + 8) 64 = ret) :
    Cert 5 x (Post s ret a x) := by
  have within : 0x629580 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x629940 := by
    cases site with
    | offset | entry => decide
    | segment i =>
      have addr := addr_sum (0x6295c0 : Addr) (56 * i.val)
        (by simp only [BitVec.reduceToNat]; omega)
      simp only [BitVec.reduceToNat] at addr
      rw [BitVec.toNat_add, addr]
      simp only [BitVec.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  refine run ⟨pc,sp,arg,?_,?_,?_,?_,fetch⟩
  · exact ⟨by omega, by omega, fun _ lo hi => .inl (.inl ⟨by omega,by omega⟩)⟩
  · exact ⟨by omega, by omega, fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
  · unfold Separate
    omega
  · cases site <;> decide

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Rd64
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Rd64.execve
slot_rule ProcRecovery.Source.ip2061b0
slot_rule ProcRecovery.Source.ip2061b1
slot_rule ProcRecovery.Source.ip2061b4
slot_rule ProcRecovery.Source.ip2061b5
slot_rule ProcRecovery.Source.ip2061b6
slot_rule ProcRecovery.Source.ip2061b9
slot_rule ProcRecovery.Source.ip2061bb
slot_rule ProcRecovery.Source.ip2061d5
slot_rule ProcRecovery.Source.ip2061df
slot_rule ProcRecovery.Source.ip2061e1
slot_rule ProcRecovery.Source.ip2061e4
slot_rule ProcRecovery.Source.ip2061e7
slot_rule ProcRecovery.Source.ip2061ec
slot_rule ProcRecovery.Source.ip2061ee
slot_rule ProcRecovery.Source.ip2061fe
slot_rule ProcRecovery.Source.ip206208
slot_rule ProcRecovery.Source.ip206239
slot_rule ProcRecovery.Source.ip20623d
slot_rule ProcRecovery.Source.ip20623e
slot_rule ProcRecovery.Source.ip20623f
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Source (Called Caller Compared Copy Dispatched Entered Ramfs ReadStatus Ready Rejected Returned Selected Words borrow called first flag next pushed saved scratch short spill target)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s src off : Addr} {n : Nat} {x y : View}
theorem Caller.stack (h : Caller s src off n x) : Inside Workspace s 32 := by
  have := h.low
  have := h.high
  exact ⟨by omega,by omega,fun p lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Source.Caller.savedFrame
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Source (Called Caller Compared Copy Dispatched Entered Ramfs ReadStatus Ready Rejected Returned Selected Words borrow called first flag next pushed saved scratch short spill target)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s src off : Addr} {n : Nat} {x y : View}
theorem Caller.desc (h : Caller s src off n x) :
    Inside Inputs src 24 ∧ Inside (spill s) src 24 := by
  have := h.low
  have := h.afterSp
  have := h.fits
  constructor
  · exact ⟨by omega,by omega,fun p lo hi => .inl (.inr (.inl ⟨by omega,by omega⟩))⟩
  · exact ⟨by omega,by omega,fun p lo _ w => by have := w.2; omega⟩

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Source.Caller.readSize
slot_rule ProcRecovery.Source.Caller.readIno
slot_rule ProcRecovery.Source.Caller.readKind
slot_rule ProcRecovery.Source.enter
slot_rule ProcRecovery.Source.Caller.words
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Source (Called Caller Compared Copy Dispatched Entered Ramfs ReadStatus Ready Rejected Returned Selected Words borrow called first flag next pushed saved scratch short spill target)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s src off : Addr} {n : Nat} {x y : View}
theorem leave (h : Caller s src off n x) (pc : y.pc = 0x206239) (sp : y.regs[4] = s)
    (regs : KeepsRegs scratch x.regs y.regs) (w : Words s x y.ram) :
    Cert 4 y (Direct.ProcRecovery.Source.Returned s x y) := by
  have bx : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have bp : Inside Inputs (s+16) 8 := (h.stack.sub 16 8 (by decide)).mono fun _ => .inl
  have ret : Inside Inputs (s+24) 8 := (h.stack.sub 24 8 (by decide)).mono fun _ => .inl
  apply Cert.atPc pc
  slot_step ip206239 with []
  simp only [Form.add_value,sp]
  slot_step ip20623d with []
  · exact bx
  slot_step ip20623e with []
  · simpa [BitVec.add_assoc] using bp
  refine Cert.retTo ip20623f 0x20602d (by decide) rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,BitVec.add_assoc] using ret
  · simpa [View.sp,View.reg,BitVec.add_assoc] using w.ret
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put]
  · intro j hj keep
    have np : 4 ≠ j := fun e => keep (by simp [e])
    by_cases b : j = 3
    · subst j; simpa [View.put] using w.bx
    by_cases p : j = 5
    · subst j; simpa [View.put,BitVec.add_assoc] using w.bp
    simp [View.put,np,Ne.symm b,Ne.symm p]
    exact regs j hj (by simp [scratch,b,p]; simpa using keep)

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Source.ip2061bf
slot_rule ProcRecovery.Source.ip2061c2
slot_rule ProcRecovery.Source.ip2061c6
slot_rule ProcRecovery.Source.ip2061c9
slot_rule ProcRecovery.Source.ip2061dc
slot_rule ProcRecovery.Source.ip2061f1
slot_rule ProcRecovery.Source.ip2061f4
slot_rule ProcRecovery.Source.ip2061fc
slot_rule ProcRecovery.Source.ip206205
slot_rule ProcRecovery.Source.inBounds
slot_rule ProcRecovery.Source.compare
slot_rule ProcRecovery.Source.status
slot_rule ProcRecovery.Source.readStatus
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Source (Called Caller Compared Copy Dispatched Entered Ramfs ReadStatus Ready Rejected Returned Selected Words borrow called first flag next pushed saved scratch short spill target)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s src off a ret : Addr} {n : Nat} {x y : View}
theorem Caller.push (h : Caller s src off n x) : Inside Workspace (s-8) 8 := by
  have e : (s - 8).toNat = s.toNat - 8 := h.below 8 (by decide)
  have := h.low
  have := h.high
  exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Source.ramfsArgs
slot_rule ProcRecovery.Source.ip2061cd
slot_rule ProcRecovery.Source.ip2061d0
slot_rule ProcRecovery.Source.ip2061d3
slot_rule ProcRecovery.Source.Caller.flag
slot_rule ProcRecovery.Source.select
slot_rule ProcRecovery.Source.testFlag
slot_rule ProcRecovery.Source.memory
slot_rule ProcRecovery.Source.filesystem
slot_rule ProcRecovery.Source.dispatch
slot_rule ProcRecovery.Source.Dispatched.ready
slot_rule ProcRecovery.Source.reject
slot_rule ProcRecovery.Source.ramfs
slot_rule ProcRecovery.Table.ip20600c
slot_rule ProcRecovery.Table.ip206011
slot_rule ProcRecovery.Table.ip20601d
slot_rule ProcRecovery.Table.ip206022
slot_rule ProcRecovery.Table.ip206025
slot_rule ProcRecovery.Table.ip206028
slot_rule ProcRecovery.Table.ip20602d
slot_rule ProcRecovery.Table.ip206036
slot_rule ProcRecovery.Table.ip20603b
slot_rule ProcRecovery.Table.ip206030
slot_rule ProcRecovery.Table.Stack.slot
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Table
open X86 X86.Machine X86Proofs
open Kernel.Proofs.Direct.ProcRecovery.Table (Called Descriptor Fetch Post Prepared Setup Stack Tested clobbered keep length outside startOff steps)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s ret a : Addr} {x y : View}
theorem Stack.store (h : Stack s x) : Inside Workspace (s+24) 8 := by
  have := h.low
  have := h.high
  exact Inside.plus (k := 24) (by omega) (by omega)
    (fun p lo hi => .inr (.inl ⟨by omega,by omega⟩))

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Table
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Table.offsetArgs
slot_rule ProcRecovery.Table.entryArgs
slot_rule ProcRecovery.Table.finish
slot_rule ProcRecovery.Table.offset
slot_rule ProcRecovery.Table.entry
slot_rule ProcRecovery.Table.args
slot_rule ProcRecovery.Table.Called.frame
slot_rule ProcRecovery.Table.test
slot_rule ProcRecovery.Table.start
slot_rule ProcRecovery.Table.afterRead
slot_rule ProcRecovery.Validate.pushes
slot_rule ProcRecovery.Validate.pops
slot_rule ProcRecovery.Validate.ip205f0d
slot_rule ProcRecovery.Validate.ip205f11
slot_rule ProcRecovery.Validate.ip205f18
slot_rule ProcRecovery.Validate.ip205f1d
slot_rule ProcRecovery.Validate.ip205f23
slot_rule ProcRecovery.Validate.ip205f26
slot_rule ProcRecovery.Validate.ip205f29
slot_rule ProcRecovery.Validate.ip205f2b
slot_rule ProcRecovery.Validate.ip205f2e
slot_rule ProcRecovery.Validate.ip205f31
slot_rule ProcRecovery.Validate.ip205f36
slot_rule ProcRecovery.Validate.ip205f3b
slot_rule ProcRecovery.Validate.ip205f3d
slot_rule ProcRecovery.Validate.ip205f42
slot_rule ProcRecovery.Validate.ip205f46
slot_rule ProcRecovery.Validate.ip205f48
slot_rule ProcRecovery.Validate.ip206198
slot_rule ProcRecovery.Validate.ip20619b
slot_rule ProcRecovery.Validate.Caller.execve
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Validate (Caller Copy Nested Ramfs Released Returned Selected Sized initial)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s ret src info : Addr} {x y : View}
theorem Caller.saved (h : Caller s ret src info x) : Inside Workspace (s+104) 56 := by
  have := h.low
  have := h.high
  exact Inside.plus (a := s) (k := 104) (by omega) (by omega)
    fun _ l u => .inr (.inl ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Validate (Caller Copy Nested Ramfs Released Returned Selected Sized initial)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s ret src info : Addr} {x y : View}
theorem Caller.input (h : Caller s ret src info x) : Inside Inputs src 24 := by
  have := h.low
  have := h.descriptor.afterSp
  have := h.fits
  exact ⟨by omega,by omega,fun _ l u => .inl (.inr (.inl ⟨by omega,by omega⟩))⟩

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
open Kernel.Proofs.Direct.ProcRecovery.Validate (Caller Copy Nested Ramfs Released Returned Selected Sized initial)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable {s ret src info : Addr} {x y : View}
theorem Caller.localArea (h : Caller s ret src info x) : Inside Workspace s 160 := by
  have := h.low
  have := h.high
  exact ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩

end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate
namespace Kernel.Proofs.Direct.SlotModel

slot_rule ProcRecovery.Validate.Caller.savedFrame
slot_rule ProcRecovery.Validate.Caller.descriptorFrame
slot_rule ProcRecovery.Validate.Caller.words
slot_rule ProcRecovery.Validate.save
slot_rule ProcRecovery.Validate.release
slot_rule ProcRecovery.Validate.leave
slot_rule ProcRecovery.Validate.testSize
slot_rule ProcRecovery.Validate.sized
slot_rule ProcRecovery.Validate.small
slot_rule ProcRecovery.Validate.select
slot_rule ProcRecovery.Validate.enter
slot_rule ProcRecovery.Validate.Nested.frame
slot_rule ProcRecovery.Validate.Caller.area
slot_rule ProcRecovery.Validate.ramfsArgs
slot_rule ProcRecovery.Validate.ramfs
slot_rule ProcRecovery.Validate.readStatus
slot_rule ProcRecovery.Header.all_iff
slot_rule ProcRecovery.Header.run
slot_rule ProcRecovery.Header.accepted
end Kernel.Proofs.Direct.SlotModel

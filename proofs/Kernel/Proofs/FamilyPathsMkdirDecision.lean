import Kernel.Proofs.FamilyPathsMkdirTests

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {rs : Regs} {m n : Ram} {x y z : View}

theorem cmpRipZero {here next addr : Addr} {disp : BitVec 32} {cost : Nat} {Q : View → Prop}
    (site : Registry.PC.Site Registry.PC.Mx.Fixed here (Direct.Form.cmpMem8Imm8 (.rip disp) 0))
    (pc : x.pc = here) (fall : here + 7 = next) (ea : next + disp.signExtend 64 = addr)
    (read : Inside Inputs addr 1)
    (cont : Registry.PC.Journal.Cert cost
      ⟨next,x.regs,(cmpSpec (memLoad x.ram addr 8) 0).store x.flags,x.ram⟩ Q) :
    Registry.PC.Journal.Cert (cost+1) x Q := by
  have len : (Direct.Form.memCmpByte [] (.rip disp) 0).bytes.length = 7 := by
    simp [Direct.Form.memCmpByte,AddrMode.tail]
  have step : here + BitVec.ofNat 64 7 = next := fall
  refine AvoidCert.issue site pc ?_ (fun _ => .nil) fun _ => ?_
  all_goals simp only [Direct.Form.cmpMem8Imm8,Direct.Form.memCmp,len]
  all_goals simp only [Direct.Form.memCmpByte,View.ea,pc,step,ea]
  · exact read
  exact cont

theorem mkdirEmpty (pc : x.pc = 0x204651) :
    Registry.PC.Journal.Cert 2 x (fun y =>
      y.pc = (if memLoad x.ram 0x629400 8 = 0 then 0x20462d else 0x20465a) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  refine cmpRipZero (mark _ _ ip204651 rfl unchanged) pc (next := 0x204658)
    (addr := 0x629400) rfl (by decide +kernel) ?_ ?_
  · exact ⟨by decide,by decide,fun p lo hi => Workspace.input (.inl (by
      simp only [BitVec.reduceToNat] at lo hi
      omega))⟩
  refine AvoidCert.jcc (mark _ _ ip204658 rfl unchanged) 0x20462d 0x20465a
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]

structure MkdirParent (i : Fin 16) (rs : Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x20465a
  sp : z.regs[4] = 0x123fec0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = entryAddr i
  mode : z.regs[14] = rs[2]
  ram : z.ram = m

theorem MkdirResolved.tests (h : MkdirResolved i rs m x) :
    (∃ cost r, r ≠ 0x4000000000000000 ∧
      Registry.PC.Journal.Cert cost x (PathReturn rs r x.ram)) ∨
    ((memLoad x.ram 0x123fedc 32).toNat < 256 ∧
      Registry.PC.Journal.Cert 7 x (MkdirParent i rs x.ram)) := by
  have test := mkdirTest h.pc
  by_cases ok : x.regs[0] = 0
  case neg =>
    refine .inl ⟨2+8,_,h.nonblocking,test.bind ?_⟩
    rintro y ⟨pc,regs,mem⟩
    rw [ite_eq_right ok] at pc
    rw [← regs,← mem]
    exact mkdirReturn pc (by rw [regs,h.sp]) (by rw [mem]; exact h.saved) (by rw [mem]; exact h.ret)
  have check : Registry.PC.Journal.Cert (2+3) x (fun y =>
      y.pc = (if memLoad x.ram 0x123fee0 32 = 0xffffffff then 0x204651 else 0x20462d) ∧
      y.regs[0] = 0xffffffffffffffef ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
    refine test.bind ?_
    rintro y ⟨pc,regs,mem⟩
    rw [ite_eq_left ok] at pc
    rw [← regs,← mem]
    exact mkdirExists pc (by rw [regs,h.bp])
  have ret : ∀ y : View, y.pc = 0x20462d → y.regs[0] = 0xffffffffffffffef →
      KeepsRegs [0] x.regs y.regs → y.ram = x.ram →
      Registry.PC.Journal.Cert 8 y (PathReturn rs 0xffffffffffffffef x.ram) := by
    intro y pc value keep mem
    rw [← value,← mem]
    exact mkdirReturn pc ((keep 4 (by decide) (by decide)).trans h.sp)
      (by rw [mem]; exact h.saved) (by rw [mem]; exact h.ret)
  by_cases absent : memLoad x.ram 0x123fee0 32 = 0xffffffff
  case neg =>
    refine .inl ⟨5+8,0xffffffffffffffef,by decide,check.bind ?_⟩
    rintro y ⟨pc,value,keep,mem⟩
    exact ret y (pc.trans (ite_eq_right absent)) value keep mem
  have full : Registry.PC.Journal.Cert (5+2) x (fun y =>
      y.pc = (if memLoad x.ram 0x629400 8 = 0 then 0x20462d else 0x20465a) ∧
      y.regs[0] = 0xffffffffffffffef ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
    refine check.bind ?_
    rintro y ⟨pc,value,keep,mem⟩
    refine (mkdirEmpty (pc.trans (ite_eq_left absent))).weaken ?_
    rintro z ⟨ip,regs,ram⟩
    rw [regs,ram,mem]
    rw [mem] at ip
    exact ⟨ip,value,keep,rfl⟩
  by_cases empty : memLoad x.ram 0x629400 8 = 0
  · refine .inl ⟨7+8,0xffffffffffffffef,by decide,full.bind ?_⟩
    rintro y ⟨pc,value,keep,mem⟩
    exact ret y (pc.trans (ite_eq_left empty)) value keep mem
  · refine .inr ⟨h.success ok,full.weaken ?_⟩
    rintro y ⟨pc,_,keep,mem⟩
    exact ⟨pc.trans (ite_eq_right empty),(keep 4 (by decide) (by decide)).trans h.sp,
      (keep 5 (by decide) (by decide)).trans h.bp,(keep 3 (by decide) (by decide)).trans h.bx,
      (keep 14 (by decide) (by decide)).trans h.mode,mem⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths

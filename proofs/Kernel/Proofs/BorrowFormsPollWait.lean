import Kernel.Proofs.BorrowFormsPollScan
import Kernel.Proofs.ColdGuardRngWriteForms
import Kernel.Proofs.ProcessRunSlot
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule (procAddr)
open Kernel.Proofs.Direct.ProcessRun (field_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip20886a : Site 0x20886a (Direct.ProcessRun.cmpDword (.base 5 (.d8 0xc0)) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20886e : Site 0x20886e (Form.jcc 4 0x1f) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208870 : Site 0x208870 (Form.test64 0x4d 0xff) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208873 : Site 0x208873 (Form.jcc 5 0x1a) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20887a : Site 0x20887a (Direct.Form.cmpRegMem64 0x49 0 (.base 14 (.d32 0x300))) :=
  ⟨Form.cmpRegMem64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Direct.Form.cmpRegMem64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208881 : Site 0x208881 (Form.jcc 3 0x0c) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208883 : Site 0x208883 (Form.imm64 0x48 0xb8 0x4000000000000000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20888d : Site 0x20888d (Form.jmp8 0x25) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

variable {i : Fin 16} {t ret r : Addr} {x y z : View} {m n : Ram}

theorem check_timeout (st : Stack t) (pc : y.pc = 0x20886a) (bp : y.regs[5] = t-8)
    (args : Arguments t x y.ram) :
    Cert 2 y (Decision (if (timeout x).setWidth 32 = 0 then 0x20888f else 0x208870) y) := by
  have a : t - 8#64 + 0xffffffffffffffc0#64 = t-72#64 := by
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  apply Cert.atPc pc
  slot_step ip20886a with [Direct.ProcessRun.cmpDword,bp,a]
  · exact (st.inside 72 4 (by decide) (by decide)).mono fun _ hp => hp.input
  refine Cert.jcc ip20886e 0x20888f 0x208870 (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  change (if condHolds 4 (StatusFlags.ofRFLAGS
    ((cmpSpec (memLoad y.ram (t-72) 32) 0).store y.flags)) then
      (0x20888f : Addr) else 0x208870) = _
  simp only [args.dword,StatusFlags.ofRFLAGS_store,condHolds_4,cmpSpec_ZF,beq_iff_eq]
  rfl

theorem check_ready (pc : y.pc = 0x208870) :
    Cert 2 y (Decision (if y.regs[15] = 0 then 0x208875 else 0x20888f) y) := by
  apply Cert.atPc pc
  slot_step ip208870 with []
  refine Cert.jcc ip208873 0x20888f 0x208875 (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store]
  change (if condHolds 5#4 (testSpec _ y.regs[15] y.regs[15]) then
    (0x20888f : Addr) else 0x208875) = _
  rw [Direct.UserCopy.Bulk.test_ne]
  by_cases eq : y.regs[15] = 0#64 <;> simp [eq]

theorem check_clock (pc : y.pc = 0x20887a) (proc : y.regs[14] = procAddr i) :
    Cert 2 y (Decision (if (deadline i y.ram).toNat ≤ y.regs[0].toNat then 0x20888f
      else 0x208883) y) := by
  apply Cert.atPc pc
  slot_step ip20887a with [Direct.Form.cmpRegMem64,Direct.Form.memCmp,Direct.PrepMap.Compare.regMem64,proc]
  · exact (proc_inside i (off := 768) (k := 8) (by decide)).mono fun _ hp => hp.input
  refine Cert.jcc ip208881 0x20888f 0x208883 (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  change (if condHolds 3 (StatusFlags.ofRFLAGS
    ((cmpSpec y.regs[0] (deadline i y.ram)).store y.flags)) then
      (0x20888f : Addr) else 0x208883) = _
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_jae,decide_eq_true_eq]
  rfl

theorem block_value (pc : y.pc = 0x208883) :
    Cert 2 y (fun z => z.pc = 0x2088b4 ∧ z.regs[0] = KernelObjects.Dispatch.kBlock ∧
      z.regs[4] = y.regs[4] ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip208883 with []
  refine Cert.jump ip20888d 0x2088b4 (by decide) (by decide) rfl (.done ⟨rfl,?_,?_,rfl⟩)
  · rw [Vector.getElem_set_self]
  · simp

def offClock (t p : Addr) := ¬ Window (t-368).toNat 24 p

theorem Stack.clock_off (st : Stack t) (p : Addr) (h : offStack t p) : offClock t p := by
  have := st.lo
  unfold offClock Window
  rw [st.shift368]
  unfold offStack Window at h
  omega

theorem Stack.deadline_off (st : Stack t) (i : Fin 16) (fr : Frame (offClock t) m n) :
    deadline i n = deadline i m :=
  (fr.mono st.clock_off).load (n := 64) (st.field i (off := 768) (by decide))

theorem Saved.after_clock (h : Saved i t ret x m) (st : Stack t) (fr : Frame (offClock t) m n) :
    Saved i t ret x n := by
  have := st.lo
  refine ⟨UserCopy.Words.frame h.words st.saves (fr.mono ?_),h.args.frame st (fr.mono ?_),?_,
    h.frame.trans (fr.mono fun p hp => st.clock_off p hp.1)⟩
  · intro p hp
    rw [st.shift48] at hp
    unfold Window at hp
    unfold offClock Window
    rw [st.shift368]
    omega
  · intro p hp
    unfold Window at hp
    unfold offClock Window
    rw [st.shift368]
    omega
  · rw [st.deadline_off i fr]
    exact h.clock

structure Scanned (i : Fin 16) (t ret r : Addr) (x y : View) : Prop extends Saved i t ret x y.ram where
  sp : y.regs[4] = t-344
  bp : y.regs[5] = t-8
  proc : y.regs[14] = procAddr i
  ready : y.regs[15] = r

theorem AtScan.empty (h : AtScan i t ret x y) (zero : count x = 0) :
    y.pc = 0x20886a ∧ Scanned i t ret 0 x y :=
  ⟨by rw [h.pc,ite_eq_left zero],h.toSaved,h.sp,h.bp,h.proc,h.ready⟩

theorem Scanned.keep (h : Scanned i t ret r x y) (st : Stack t)
    (regs : KeepsRegs [0,1,2,6] y.regs z.regs) (fr : Frame (offClock t) y.ram z.ram) :
    Scanned i t ret r x z :=
  ⟨h.toSaved.after_clock st fr,(regs 4 (by decide) (by decide)).trans h.sp,
    (regs 5 (by decide) (by decide)).trans h.bp,(regs 14 (by decide) (by decide)).trans h.proc,
    (regs 15 (by decide) (by decide)).trans h.ready⟩

theorem Scanned.block (h : Scanned i t ret r x y) (st : Stack t)
    (low : ret.toNat < 2^30) (ip : y.pc = 0x208883) :
    Cert 10 y (fun z => Returned t ret KernelObjects.Dispatch.kBlock x z ∧ z.ram = y.ram) := by
  apply (block_value ip).bind (m := 8)
  rintro z ⟨pc,ax,sp,mem⟩
  have words : Direct.UserCopy.Words (t-48) ret x z.ram := by rw [mem]; exact h.words
  apply (restore st low pc (sp.trans h.sp) words).weaken
  intro u q
  exact ⟨⟨q.pc,q.sp,q.ax.trans ax,q.bx,q.bp,q.r12,q.r13,q.r14,q.r15⟩,q.ram.trans mem⟩

theorem Saved.mhz (h : Saved i t ret x m) (st : Stack t) :
    Direct.NanoTime.mhz m = Direct.NanoTime.mhz x.ram := by
  refine h.frame.load (a := 0x20d200) (n := 64) ⟨by decide,by decide,?_⟩
  intro p _ hp
  have := st.lo
  change p.toNat < 0x20d200 + 8 at hp
  unfold pollFrame offStack Window deadlineAddr
  rw [field_nat i (by decide)]
  omega

theorem Saved.boot (h : Saved i t ret x m) (st : Stack t) :
    Direct.NanoTime.boot m = Direct.NanoTime.boot x.ram := by
  refine h.frame.load (a := 0x629968) (n := 64) ⟨by decide,by decide,?_⟩
  intro p lo hp
  have := st.lo
  change 0x629968 ≤ p.toNat at lo
  change p.toNat < 0x629968 + 8 at hp
  unfold pollFrame offStack Window deadlineAddr
  rw [field_nat i (by decide)]
  omega

def waitCost (x : View) (r : Addr) : Nat :=
  if (timeout x).setWidth 32 = 0 then 2 else if r = 0 then 25 else 4

def waitTarget (i : Fin 16) (x : View) (r : Addr) (m : Ram) (tick : Addr) : Addr :=
  if (timeout x).setWidth 32 = 0 then 0x20888f
  else if r = 0 then
    if (deadline i m).toNat ≤ (sampleTime x.ram tick).toNat then 0x20888f else 0x208883
  else 0x20888f

structure Waited (i : Fin 16) (t ret r : Addr) (x y z : View) : Prop
    extends Scanned i t ret r x z where
  pc : ∃ tick, z.pc = waitTarget i x r y.ram tick
  spill : Frame (offClock t) y.ram z.ram

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

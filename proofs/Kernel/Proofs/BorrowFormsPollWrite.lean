import Kernel.Proofs.BorrowFormsPollWait

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule (procAddr)
open Kernel.Proofs.Direct.ProcessRun (field_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip20888f : Site 0x20888f (Form.lea 0x48 2 (.base 5 (.d32 0xfffffeb0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208896 : Site 0x208896 (Form.move 0x4c 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208899 : Site 0x208899 (Form.load64 0x48 6 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20889d : Site 0x20889d (Form.load64 0x48 1 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.load64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2088a6 : Site 0x2088a6 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2088a9 : Site 0x2088a9 (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2088b0 : Site 0x2088b0 (Form.cmov64 0x49 4 0xc7) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

variable {i : Fin 16} {t ret r : Addr} {x y z u : View} {m n : Ram}

theorem Stack.poll_layout (st : Stack t) (fr : Frame (pollFrame i t) m n)
    (data : Direct.UserMap.LayoutWords m) : Direct.UserMap.LayoutWords n := by
  apply data.frame
  apply fr.mono
  intro p hp
  have := st.lo
  unfold Direct.UserMap.layoutArea Window at hp
  unfold pollFrame offStack Window deadlineAddr
  rw [field_nat i (by decide)]
  omega

theorem Stack.poll_pages (st : Stack t) (fr : Frame (pollFrame i t) m n) :
    Frame (SlotInit.pages i) m n := by
  apply fr.mono
  intro p hp
  have area := UserState.pages_area i p hp
  have := st.hi
  unfold BootPT.area at area
  unfold pollFrame offStack Window deadlineAddr
  rw [field_nat i (by decide)]
  omega

structure BeforeWrite (i : Fin 16) (t r : Addr) (x y z : View) : Prop where
  pc : z.pc = 0x2088a1
  sp : z.regs[4] = t-344
  di : z.regs[7] = procAddr i
  si : z.regs[6] = buffer x
  dx : z.regs[2] = t-344
  cx : z.regs[1] = bytes x
  ready : z.regs[15] = r
  ram : z.ram = y.ram

theorem Scanned.before_write (h : Scanned i t ret r x y) (st : Stack t)
    (pc : y.pc = 0x20888f) : Cert 4 y (BeforeWrite i t r x y) := by
  have a : t - 8#64 + 0xfffffffffffffeb0#64 = t-344#64 := by
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have b : t - 8#64 + 0xffffffffffffffc8#64 = t-64#64 := by
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have c : t - 8#64 + 0xffffffffffffffd0#64 = t-56#64 := by
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  apply Cert.atPc pc
  slot_step ip20888f with [h.bp,a]
  slot_step ip208896 with [h.proc]
  slot_step ip208899 with [h.bp,b]
  · exact (st.inside 64 8 (by decide) (by decide)).mono fun _ hp => hp.input
  slot_step ip20889d with [h.bp,c]
  · exact (st.inside 56 8 (by decide) (by decide)).mono fun _ hp => hp.input
  refine .done ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.ready]
  · exact h.args.ptr.read
  · exact h.args.len.read

structure WriteCall (i : Fin 16) (t r : Addr) (x y z : View) : Prop where
  req : UserCopy.Bulk.Request x.ram true i (buffer x) (bytes x) (t-424) 0x2088a6 z
  kernel : z.regs[2] = t-344
  ready : z.regs[15] = r
  ram : z.ram = memStore y.ram (t-352) (0x2088a6#64)

def answer (v r : Addr) := if v = 0 then r else Direct.UserCopy.Leaf.fault

theorem write_status (pc : y.pc = 0x2088a6) :
    Cert 3 y (fun z => z.pc = 0x2088b4 ∧ z.regs[0] = answer y.regs[0] y.regs[15] ∧
      z.regs[4] = y.regs[4] ∧ z.ram = y.ram) := by
  refine .issue ip2088a6 pc trivial fun sample => ?_
  let flags := (testSpec (oracleBit sample.oracle) y.regs[0] y.regs[0]).store y.flags
  have next : y.pc + 3 = 0x2088a9 := congrArg (fun a : Addr => a + 3) pc
  change Cert 2 ⟨y.pc+3,y.regs,flags,y.ram⟩ _
  refine .issue ip2088a9 next trivial fun _ => ?_
  let regs := Vector.set y.regs 0 Direct.UserCopy.Leaf.fault
  change Cert 1 ⟨y.pc+3+7,regs,flags,y.ram⟩ _
  have last : y.pc + 3 + 7 = 0x2088b0 := congrArg (fun a : Addr => a + 7) next
  refine .issue ip2088b0 last trivial fun _ => ?_
  let cond := condHolds 4 (StatusFlags.ofRFLAGS flags)
  change Cert 0 ⟨y.pc+3+7+4,Vector.set regs 0 (if cond then regs[15] else regs[0]),flags,y.ram⟩ _
  refine .done ⟨congrArg (fun a : Addr => a + 4) last,?_,?_,rfl⟩
  · have eq : cond = (y.regs[0] == 0) := by
      unfold cond flags
      rw [StatusFlags.ofRFLAGS_store]
      exact Direct.Form.test_equal _ _
    simp [regs,eq,answer]
  · simp [regs]

abbrev WritePost (i : Fin 16) (t : Addr) (x y z : View) :=
  Direct.UserCopy.Bulk.Result true i (buffer x) (t-344) (bytes x) (t-424) 0x2088a6 y z

noncomputable def writeCode (i : Fin 16) (x : View) :=
  Direct.UserCopy.Access.result x.ram true i (buffer x) (bytes x)

theorem WriteCall.value (h : WriteCall i t r x y z) (p : WritePost i t x z u) :
    u.regs[0] = writeCode i x :=
  p.result.trans (Direct.UserCopy.Access.result_frame h.req.frame true (buffer x) (bytes x))

theorem Stack.after_write (st : Stack t) (p : WritePost i t x z u) :
    Frame (Window (t-48).toNat 56) z.ram u.ram := by
  apply p.frame.mono
  intro a ha
  rw [st.shift48] at ha
  unfold Window at ha
  have := st.hi
  refine ⟨fun hs => ?_,fun dest => ?_⟩
  · have := st.scratch a hs
    omega
  · have := Direct.UserCopy.Bulk.slot_high (i := i) (a := a) dest
    omega

theorem WriteCall.finish (h : WriteCall i t r x y z) (st : Stack t)
    (low : ret.toNat < 2^30) (w : Direct.UserCopy.Words (t-48) ret x y.ram)
    (p : WritePost i t x z u) :
    Cert 11 u (fun v => Returned t ret (answer (writeCode i x) r) x v ∧ v.ram = u.ram) := by
  have word : Direct.UserCopy.Words (t-48) ret x z.ram := by
    rw [h.ram]; exact st.call_words w _
  apply (write_status p.pc).bind (m := 8)
  rintro v ⟨pc,ax,sp,mem⟩
  have saved : Direct.UserCopy.Words (t-48) ret x v.ram := by
    rw [mem]; exact UserCopy.Words.frame word st.saves (st.after_write p)
  have top : v.regs[4] = t-344 := by
    rw [sp,p.sp]; simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [h.value p,p.r15,h.ready] at ax
  apply (restore st low pc top saved).weaken
  intro a q
  exact ⟨⟨q.pc,q.sp,q.ax.trans ax,q.bx,q.bp,q.r12,q.r13,q.r14,q.r15⟩,q.ram.trans mem⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

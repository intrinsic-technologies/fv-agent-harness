import Kernel.Proofs.SysTransitionDenied
import Kernel.Proofs.SysTransitionAbi
import Kernel.Proofs.ProcessRunSlot

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem ip2084a2 : Site 0x2084a2 (Direct.ProcessRun.cmpDword (.rip 0x4d47) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by trivial) rfl rfl,Direct.ProcessRun.cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2084a9 : Site 0x2084a9 (Form.jcc32 5 0xfffffde9) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2084af : Site 0x2084af (Direct.ProcessRun.cmpDword (.rip 0x500a) 1) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by trivial) rfl rfl,Direct.ProcessRun.cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2084b6 : Site 0x2084b6 (Form.jcc32 5 0xfffffddc) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2084bc : Site 0x2084bc (Direct.ProcessRun.cmpDword (.rip 0x500d) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by trivial) rfl rfl,Direct.ProcessRun.cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2084c3 : Site 0x2084c3 (Form.jcc32 4 0xfffffdcf) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

variable {x y : View} {ret pc branch fall address dst : Addr}

def Guarded (pc : Addr) (x y : View) : Prop := Selected pc x y ∧ y.regs[0] = denied

theorem read_guard (call : Caller 0 ret x)
    (low : 0x20d1f0 ≤ address.toNat) (high : address.toNat ≤ 0x20d4d0) :
    memLoad (pushed x) address 32 = memLoad x.ram address 32 := by
  unfold pushed
  apply read_past
  unfold Separate
  rw [call.sp]
  have := call.lo
  have := call.hi
  omega

theorem gate_step {d rel : BitVec 32} {v : BitVec 8} {cc : BitVec 4}
    (call : Caller 0 ret x) (h : Guarded pc x y)
    (cmp : Site pc (Direct.ProcessRun.cmpDword (.rip d) v))
    (jump : Site branch (Form.jcc32 cc rel))
    (next : pc+7 = branch) (toError : branch+6+rel.signExtend 64 = 0x208298)
    (toNext : branch+6 = fall) (atWord : pc+7+d.signExtend 64 = address)
    (low : 0x20d1f0 ≤ address.toNat) (high : address.toNat ≤ 0x20d4d0)
    (choice : (if condHolds cc (cmpSpec (memLoad x.ram address 32) (v.signExtend 32))
                then (0x208298 : Addr) else fall) = dst) :
    Cert 2 y (Guarded dst x) := by
  obtain ⟨h,value⟩ := h
  refine Cert.issue cmp h.pc ?_ (fun _ => ?_)
  · change Inside Inputs (y.pc+7+d.signExtend 64) 4
    rw [h.pc,atWord]
    exact ⟨by omega,by omega,fun _ _ _ => Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  change Cert 1 ⟨y.pc+7,y.regs,(cmpSpec (memLoad y.ram (y.pc+7+d.signExtend 64) 32)
    (v.signExtend 32)).store y.flags,y.ram⟩ _
  rw [h.pc,atWord,next]
  have rd : memLoad y.ram address 32 = memLoad x.ram address 32 := by
    rw [h.mem,read_guard call low high]
  rw [rd]
  refine Cert.jcc32 jump 0x208298 fall toError toNext (by decide) rfl ?_
  refine .done ⟨⟨⟨⟨h.sp,h.proc,h.preserved,h.mem⟩,h.first,h.second,h.third⟩,
    ?_,h.nr⟩,value⟩
  change (if condHolds cc (StatusFlags.ofRFLAGS
    ((cmpSpec (memLoad x.ram address 32) (v.signExtend 32)).store y.flags))
      then (0x208298 : Addr) else fall) = dst
  rw [StatusFlags.ofRFLAGS_store,choice]

theorem check_current (call : Caller 0 ret x) (path : Cert 19 x (Selected 0x20848e x)) :
    Cert 24 x (Guarded (if memLoad x.ram 0x20d1f0 32 = 0 then 0x2084af else 0x208298) x) := by
  apply Cert.bind (m := 5) path
  intro y h
  have ptr := pointer_check h
  have eq : afterPointer x.regs[7] = 0x2084a2 := by rw [call.proc]; rfl
  rw [eq] at ptr
  apply Cert.bind (m := 2) ptr
  intro z hz
  refine gate_step (fall := 0x2084af) (address := 0x20d1f0) call hz ip2084a2 ip2084a9
    rfl (by decide +kernel) rfl (by decide +kernel) (by decide) (by decide) ?_
  rw [neq_branch]
  change (if !(memLoad x.ram 0x20d1f0 32 == 0) then (0x208298 : Addr) else 0x2084af) = _
  simp

theorem check_state (call : Caller 0 ret x) (path : Cert 19 x (Selected 0x20848e x))
    (current : memLoad x.ram 0x20d1f0 32 = 0) :
    Cert 26 x (Guarded (if memLoad x.ram 0x20d4c0 32 = 1 then 0x2084bc else 0x208298) x) := by
  have prev := check_current call path
  rw [ite_eq_left current] at prev
  apply Cert.bind (m := 2) prev
  intro z hz
  refine gate_step (fall := 0x2084bc) (address := 0x20d4c0) call hz ip2084af ip2084b6
    rfl (by decide +kernel) rfl (by decide +kernel) (by decide) (by decide) ?_
  rw [neq_branch]
  change (if !(memLoad x.ram 0x20d4c0 32 == 1) then (0x208298 : Addr) else 0x2084bc) = _
  simp

theorem check_cap (call : Caller 0 ret x) (nr : number x = 34 ∨ number x = 35)
    (current : memLoad x.ram 0x20d1f0 32 = 0) (state : memLoad x.ram 0x20d4c0 32 = 1) :
    Cert 28 x (Guarded (if memLoad x.ram 0x20d4d0 32 = 0 then 0x208298 else 0x2084c9) x) := by
  have prev := check_state call (select_raw call nr) current
  rw [ite_eq_left state] at prev
  apply Cert.bind (m := 2) prev
  intro z hz
  refine gate_step (fall := 0x2084c9) (address := 0x20d4d0) call hz ip2084bc ip2084c3
    rfl (by decide +kernel) rfl (by decide +kernel) (by decide) (by decide) ?_
  change (if condHolds 4 (cmpSpec (memLoad x.ram 0x20d4d0 32) 0) then
    (0x208298 : Addr) else 0x2084c9) = _
  simp only [Direct.ProcessRun.cap_zero,beq_iff_eq]

end Kernel.Proofs.Direct.SlotModel.SysTransition

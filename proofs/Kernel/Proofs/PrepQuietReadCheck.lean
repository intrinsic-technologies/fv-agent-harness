import Kernel.Proofs.PrepQuietReadAccess
import Kernel.Proofs.PrepQuietReadReturns

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

variable {s ret v : Addr} {x y z u : View} {file : Bool} {i : Fin 16}

def transferPC (file : Bool) : Addr := if file then 0x2026ba else 0x2025fe

structure Checked (file : Bool) (s v : Addr) (x y : View) : Prop where
  pc : y.pc = if v = 0 then transferPC file else 0x202686
  sp : y.regs[4] = s
  ax : y.regs[0] = Direct.UserCopy.Leaf.fault
  bx : y.regs[3] = x.regs[3]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[2]
  r15 : y.regs[15] = x.regs[7]
  frame : Frame (fun p => ¬ Window (s.toNat-16) 16 p) x.ram y.ram

theorem Called.scratch (st : Stack s) (c : Called file s x y)
    (r : Direct.UserCopy.Access.Post (s-16) (afterAccess file) v y z) :
    Frame (fun p => ¬ Window (s.toNat-16) 16 p) x.ram z.ram := by
  have lo := st.lo
  have base : (s-16).toNat = s.toNat-16 := st.sub_nat 16 (by decide)
  refine Frame.trans ?_ (r.frame.mono ?_)
  · rw [c.mem]
    refine (st.push_frame _ _).mono ?_
    intro p hp
    unfold Window at hp ⊢
    omega
  · intro p hp
    unfold Window at hp ⊢
    omega

theorem check_result (st : Stack s) (c : Called file s x y)
    (r : Direct.UserCopy.Access.Post (s-16) (afterAccess file) v y z) :
    Cert 4 z (Checked file s v x) := by
  have sp : z.regs[4] = s := by rw [r.sp,BitVec.sub_add_cancel]
  have bx := (r.regs 3 (by decide) (by decide)).trans c.bx
  have r12 := (r.regs 12 (by decide) (by decide)).trans c.r12
  have r13 := (r.regs 13 (by decide) (by decide)).trans c.r13
  have r14 := (r.regs 14 (by decide) (by decide)).trans c.r14
  have r15 := (r.regs 15 (by decide) (by decide)).trans c.r15
  have test (af : Bool) : condHolds 5#4 (testSpec af v v) = !(v == 0) :=
    Direct.UserCopy.Bulk.test_ne af v
  have fr := c.scratch st r
  apply Cert.atPc r.pc
  cases file
  case' false =>
    slot_step ip2025eb with [r.value]
    slot_step ip2025ee with []
    slot_step ip2025f5 with []
    refine Cert.jcc32 ip2025f8 0x202686 0x2025fe (by decide) rfl (by decide) rfl ?_
  case' true =>
    slot_step ip2026ab with [r.value]
    slot_step ip2026ae with []
    slot_step ip2026b5 with []
    refine Cert.jcc ip2026b8 0x202686 0x2026ba (by decide) rfl (by decide) rfl ?_
  all_goals
    apply Cert.done
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,fr⟩
    · simp [StatusFlags.ofRFLAGS_store,test,transferPC]
    all_goals simp [sp,bx,r12,r13,r14,r15,Direct.UserCopy.Leaf.fault]

theorem access (file : Bool) (h : Caller s ret x) (st : Stack s) (i : Fin 16)
    (data : Direct.UserMap.LayoutWords x.ram) (va len : Addr) :
    ∃ n, ∀ {y : View}, y.pc = accessPC file → y.regs[4] = s →
      y.regs[7] = proc .pinned i → y.regs[2] = va → y.regs[3] = len →
      y.ram = spill s x →
      Cert n y (Checked file s (Direct.UserCopy.Access.result x.ram true i va len) y) := by
  obtain ⟨n,run⟩ := UserCopy.Access.uaccess_frame x.ram true i va len
  refine ⟨6+(n+4),?_⟩
  intro y pc sp arg buf bx mem
  refine Cert.bind (call_access st pc sp) ?_
  intro z c
  have req := c.request st h arg data mem
  rw [buf,bx] at req
  refine Cert.bind (run req) ?_
  intro u r
  exact check_result st c r

theorem Checked.words (c : Checked file s v y z) (h : Caller s ret x)
    (mem : y.ram = spill s x) (st : Stack s) :
    Direct.UserCopy.Words (s+8) ret x z.ram := by
  have before : Direct.UserCopy.Words (s+8) ret x y.ram := by rw [mem]; exact h.words
  have lo := st.lo
  have hi := st.hi
  have addr : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  refine UserCopy.Words.frame before h.upper (c.frame.mono ?_)
  intro p hp
  unfold Window at hp ⊢
  omega

end Kernel.Proofs.Direct.SlotModel.SysRead

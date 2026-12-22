import Kernel.Proofs.PrepQuietReadSend
import Kernel.Proofs.UserCopyRunLow

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf)

def stable (s p : Addr) :=
  ¬ Window (s.toNat-96) 152 p ∧ ¬ Window 0x629980 4096 p

structure Resident (m : Ram) (i : Fin 16) : Prop where
  layout : Direct.UserMap.LayoutWords m
  tree : UserState.Tree m i
  backed : UserRun.SlotBacked m i
  present : Direct.Present m

structure Source (m : Ram) (i : Fin 16) (s va len : Addr) (x : View) : Prop where
  sp : x.regs[4] = s
  proc : x.regs[7] = Transport.proc .pinned i
  dst : x.regs[6] = va
  src : x.regs[2] = buf
  length : x.regs[1] = len
  frame : Frame (stable s) m x.ram
  keep : ∀ p, (peek m p).isSome → (peek x.ram p).isSome

variable {m : Ram} {i : Fin 16} {s va len : Addr} {x y : View} {file : Bool}

theorem Stack.call_addr (s : Addr) : s-80+72 = s-8 := by
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl

theorem Stack.bottom (st : Stack s) : (s-80-16).toNat = s.toNat-96 := by
  have eq : s-80-16 = s-96 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  rw [eq]
  exact st.sub_nat 96 (by decide)

theorem Stack.layout (st : Stack s) {p : Addr} (hp : Direct.UserMap.layoutArea p) : stable s p := by
  have lo := st.lo
  unfold Direct.UserMap.layoutArea Window at hp
  unfold stable Window
  omega

theorem Stack.tables (st : Stack s) {p : Addr} (hp : SlotInit.pages i p) : stable s p := by
  have hi := st.hi
  have lo := st.lo
  have pages := (BootPT.slot_bounds i).1
  unfold SlotInit.pages Window at hp
  unfold stable Window
  omega

theorem Source.stored (src : Source m i s va len x) (st : Stack s) (c : Sent file s x y) :
    Frame (stable s) m y.ram := by
  rw [c.mem]
  refine src.frame.trans ((st.push_frame _ _).mono ?_)
  intro p hp
  have lo := st.lo
  unfold stable Window at hp
  unfold Window
  omega

theorem Source.request (src : Source m i s va len x) (st : Stack s) (ctx : Resident m i)
    (c : Sent file s x y) :
    UserCopy.Bulk.Request m true i va len (s-80) (copyRet file) y := by
  have lo := st.lo
  have hi := st.hi
  have base : (s-80).toNat = s.toNat-80 := st.sub_nat 80 (by decide)
  have frame := src.stored st c
  refine ⟨⟨c.pc,c.sp.trans (Stack.call_addr s).symm,st.below 80 (by decide),?_,?_⟩,
    (c.regs 7 (by decide) (by decide)).trans src.proc,?_,
    (c.regs 1 (by decide) (by decide)).trans src.length,
    ctx.layout.frame (frame.mono (fun _ => st.layout)),frame.mono (fun _ => st.tables),
    by omega,by omega⟩
  · rw [Stack.call_addr,c.mem,read_back _ _ _ (by decide) (by decide)]
  · cases file <;> decide
  · exact (c.regs 6 (by decide) (by decide)).trans src.dst

theorem Source.low (src : Source m i s va len x) (st : Stack s) (ctx : Resident m i)
    (c : Sent file s x y) (size : len.toNat ≤ 4096) :
    UserCopy.Bulk.Low i buf len (s-80) y.ram := by
  have frame := src.stored st c
  have keep (p : Addr) (hp : (peek m p).isSome) : (peek y.ram p).isSome := by
    rw [c.mem]
    exact memStore_isSome _ _ _ _ (src.keep p hp)
  have area : Inside Workspace buf len.toNat := by
    have addr : buf.toNat = 0x629980 := rfl
    unfold Inside
    rw [addr]
    exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩
  refine UserCopy.Bulk.Low.ofPresent (ctx.tree.frame (frame.mono (fun _ => st.tables)))
    (fun p hp => keep p (ctx.backed p hp)) area ?_ ?_ (fun p hp => keep p (ctx.present p hp))
  · have addr : buf.toNat = 0x629980 := rfl
    omega
  · have addr : buf.toNat = 0x629980 := rfl
    have lo := st.lo
    have hi := st.hi
    unfold Separate
    rw [st.bottom]
    omega

end Kernel.Proofs.Direct.SlotModel.SysRead

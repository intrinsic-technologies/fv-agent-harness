import Kernel.Proofs.FamilyExecPreLoopMem

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem slot_byte (j : Nat) (hj : j < 8) : ((0x123fec0 : Addr) + bump j).toNat = 0x123fec0 + j := by
  have e0 : (0x123fec0 : Addr).toNat = 0x123fec0 := by decide
  have := addr_sum (0x123fec0 : Addr) j (by rw [e0]; omega)
  unfold bump
  rw [this,e0]

theorem ret_frame (m : Ram) (v : Addr) :
    Frame (fun p => ¬ Window 0x123fe98 8 p) m (memStore m 0x123fe98 v) :=
  Frame.afterWrite m _ v (Frame.refl _) (by decide) fun p hp lo hi => by
    have e : (0x123fe98 : Addr).toNat = 0x123fe98 := by decide
    rw [e] at lo hi
    exact hp ⟨lo,by omega⟩

theorem LoopMem.ret {i : Fin 16} {rs : Direct.ProcessRun.Regs} {m : Ram} (h : LoopMem i rs m)
    (v : Addr) : LoopMem i rs (memStore m 0x123fe98 v) := by
  have fr := ret_frame m v
  have e18 : (0x210b18 : Addr).toNat = 0x210b18 := by decide
  refine h.step (keep_ret m v) ?_ fun j hj => ?_
  · rw [fr.load ⟨by decide,by decide,fun _ l u => by unfold Window; omega⟩]
    exact h.len
  · rw [fr _ (by have := slot_byte j hj; unfold Window; omega)]
    exact h.present j hj

theorem LoopMem.ptr {i : Fin 16} {rs : Direct.ProcessRun.Regs} {va ret : Addr} {x y : View}
    (h : LoopMem i rs x.ram)
    (r : Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x y) :
    LoopMem i rs y.ram := by
  have e3 : ((0x123fe50 : Addr) - 16).toNat = 0x123fe40 := by decide
  have e4 : (0x123fec0 : Addr).toNat = 0x123fec0 := by decide
  have e5 : (8 : Addr).toNat = 8 := by decide
  have e18 : (0x210b18 : Addr).toNat = 0x210b18 := by decide
  refine h.step (keep_ptr r) ?_ fun j hj => ?_
  · rw [r.frame.load ⟨by decide,by decide,fun p l u => by
      unfold Direct.UserCopy.Bulk.scratch Direct.UserCopy.Bulk.dest Window
      simp only [Bool.false_eq_true, ↓reduceIte, e3, e4, e5]
      omega⟩]
    exact h.len
  · exact r.keep _ (by
      have := slot_byte j hj
      unfold Direct.UserCopy.Bulk.scratch Window
      rw [e3]
      omega) (h.present j hj)

theorem LoopMem.str {i : Fin 16} {rs : Direct.ProcessRun.Regs} {L ret : Addr} {x y : View}
    (h : LoopMem i rs x.ram) (post : Direct.UserCopy.Str.Post i 0x123fe60 ret x y)
    (dst : x.regs[6] = L + 0x210b20) (room : x.regs[1] = 0x1000 - L) (len : L.toNat ≤ 0x1000) :
    LoopMem i rs y.ram := by
  obtain ⟨e1, e2⟩ := strbuf_bounds len
  have e3 : ((0x123fe60 : Addr) - 16).toNat = 0x123fe50 := by decide
  have e18 : (0x210b18 : Addr).toNat = 0x210b18 := by decide
  refine h.step (keep_str post dst room len) ?_ fun j hj => ?_
  · rw [post.frame.load ⟨by decide,by decide,fun p l u => by
      unfold Direct.UserCopy.Str.outside Direct.UserCopy.Str.scratch Window
      rw [dst,room,e1,e2,e3]
      omega⟩]
    exact h.len
  · exact post.keep _ (by
      have := slot_byte j hj
      unfold Direct.UserCopy.Str.scratch Window
      rw [e3]
      omega) (h.present j hj)

theorem LoopMem.next {i : Fin 16} {rs : Direct.ProcessRun.Regs} {m n : Ram} (h : LoopMem i rs m)
    (fr : Frame (fun p => ¬ Window 0x210b10 4 p ∧ ¬ Window 0x210b18 8 p ∧
      ¬ Window 0x211b20 0x100 p) m n)
    (len : (memLoad n 0x210b18 64).toNat ≤ 0x1000) : LoopMem i rs n := by
  refine h.step (keep_next fr) len fun j hj => ?_
  rw [fr _ (by have := slot_byte j hj; unfold Window; omega)]
  exact h.present j hj

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre

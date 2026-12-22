import Kernel.Proofs.FamilyExecPreStrCaller
import Kernel.Proofs.UserCopyRunComplete

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def ExecWin (p : Addr) : Prop := Window 0x1220000 0x20000 p ∨ Window 0x210b10 0x1250 p

structure CallMem (i : Fin 16) (m : Ram) : Prop where
  layout : Direct.UserMap.LayoutWords m
  tree : UserState.Tree m i
  backed : UserRun.SlotBacked m i

theorem CallMem.frame {i : Fin 16} {m n : Ram} (h : CallMem i m)
    (fr : Frame (fun p => ¬ ExecWin p) m n) : CallMem i n := by
  refine ⟨h.layout.frame (fr.mono fun p hp => ?_),h.tree.frame (fr.mono fun p hp => ?_),
    h.backed.frame (fr.mono fun p hp => ?_)⟩
  · unfold Direct.UserMap.layoutArea Window at hp
    unfold ExecWin Window
    omega
  · have := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at hp
    unfold ExecWin Window
    omega
  · have := Direct.UserCopy.Bulk.slot_high hp
    unfold ExecWin Window
    omega

theorem execWin_store {m : Ram} (a : Addr) {k : Nat} (v : BitVec k)
    (win : ∀ p, a.toNat ≤ p.toNat → p.toNat < a.toNat + k/8 → ExecWin p)
    (bounded : a.toNat + k/8 ≤ 2^64) :
    Frame (fun p => ¬ ExecWin p) m (memStore m a v) :=
  Frame.afterWrite m a v (Frame.refl _) bounded fun p hp lo hi => hp (win p lo hi)

def LoopKeep (p : Addr) : Prop := ¬ ExecWin p ∨ Window 0x123fee0 0x40 p

structure LoopMem (i : Fin 16) (rs : Direct.ProcessRun.Regs) (m : Ram) : Prop where
  call : CallMem i m
  ew : memLoad m 0x123fee0 64 = rs[1]
  sf : SavedFrame rs m
  len : (memLoad m 0x210b18 64).toNat ≤ 0x1000
  present : ∀ j, j < 8 → (peek m (0x123fec0 + bump j)).isSome

theorem keepWord {m n : Ram} (fr : Frame LoopKeep m n) (a : Addr) (lo : 0x123fee0 ≤ a.toNat)
    (hi : a.toNat + 8 ≤ 0x123ff20) : memLoad n a 64 = memLoad m a 64 :=
  fr.load ⟨by omega,by omega,fun _ l u => .inr ⟨by omega,by omega⟩⟩

theorem LoopMem.step {i : Fin 16} {rs : Direct.ProcessRun.Regs} {m n : Ram} (h : LoopMem i rs m)
    (fr : Frame LoopKeep m n) (len : (memLoad n 0x210b18 64).toNat ≤ 0x1000)
    (present : ∀ j, j < 8 → (peek n (0x123fec0 + bump j)).isSome) : LoopMem i rs n := by
  have kw := keepWord fr
  refine ⟨h.call.frame (fr.mono fun _ hp => .inl hp),?_,?_,len,present⟩
  · rw [kw _ (by decide) (by decide)]
    exact h.ew
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [kw _ (by decide) (by decide)]; exact h.sf.bxWord
    · rw [kw _ (by decide) (by decide)]; exact h.sf.r12Word
    · rw [kw _ (by decide) (by decide)]; exact h.sf.r13Word
    · rw [kw _ (by decide) (by decide)]; exact h.sf.r14Word
    · rw [kw _ (by decide) (by decide)]; exact h.sf.r15Word
    · rw [kw _ (by decide) (by decide)]; exact h.sf.bpWord
    · rw [kw _ (by decide) (by decide)]; exact h.sf.retWord

theorem keep_ret (m : Ram) (v : Addr) : Frame LoopKeep m (memStore m 0x123fe98 v) :=
  Frame.afterWrite m _ v (Frame.refl _) (by decide) fun p hp lo hi => by
    have e : (0x123fe98 : Addr).toNat = 0x123fe98 := by decide
    rw [e] at lo hi
    rcases hp with hp | hp
    · exact hp (.inl ⟨by omega,by omega⟩)
    · unfold Window at hp
      omega

theorem keep_ptr {i : Fin 16} {va ret : Addr} {x y : View}
    (r : Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x y) :
    Frame LoopKeep x.ram y.ram := by
  have e3 : ((0x123fe50 : Addr) - 16).toNat = 0x123fe40 := by decide
  have e4 : (0x123fec0 : Addr).toNat = 0x123fec0 := by decide
  have e5 : (8 : Addr).toNat = 8 := by decide
  refine r.frame.mono fun p hp => ?_
  unfold Direct.UserCopy.Bulk.scratch Direct.UserCopy.Bulk.dest Window
  simp only [Bool.false_eq_true, ↓reduceIte, e3, e4, e5]
  rcases hp with hp | hp <;> unfold ExecWin Window at * <;> omega

theorem keep_str {i : Fin 16} {x y : View} {L ret : Addr}
    (post : Direct.UserCopy.Str.Post i 0x123fe60 ret x y) (dst : x.regs[6] = L + 0x210b20)
    (room : x.regs[1] = 0x1000 - L) (len : L.toNat ≤ 0x1000) :
    Frame LoopKeep x.ram y.ram := by
  obtain ⟨e1, e2⟩ := strbuf_bounds len
  have e3 : ((0x123fe60 : Addr) - 16).toNat = 0x123fe50 := by decide
  refine post.frame.mono fun p hp => ?_
  unfold Direct.UserCopy.Str.outside Direct.UserCopy.Str.scratch Window
  rw [dst,room,e1,e2,e3]
  rcases hp with hp | hp <;> unfold ExecWin Window at * <;> omega

theorem keep_next {m n : Ram}
    (fr : Frame (fun p => ¬ Window 0x210b10 4 p ∧ ¬ Window 0x210b18 8 p ∧
      ¬ Window 0x211b20 0x100 p) m n) : Frame LoopKeep m n :=
  fr.mono fun p hp => by
    unfold Window
    rcases hp with hp | hp
    · unfold ExecWin Window at hp
      omega
    · unfold Window at hp
      omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre

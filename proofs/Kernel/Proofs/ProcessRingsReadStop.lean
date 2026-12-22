import Kernel.Proofs.SysTransitionReadBody

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.PrepCopy.Pipe (countAddr headAddr consumeRam)
set_option autoImplicit false
set_option maxRecDepth 4096

variable {s ret : Addr} {x y z : View} {i p : Fin 16} {n : Nat} {pending : Bool}
  {Q R : View → Prop}

def ReadStop (pending : Bool) (Q : View → Prop) (z : View) : Prop :=
  if pending then
    ∃ (p : Fin 16) (n : Nat) (s ret : Addr) (x : View),
      z.pc = 0x20264f ∧ z.regs[12] = countAddr p ∧ z.regs[3] = bump n ∧
      0 < n ∧ n ≤ 4096 ∧ n ≤ (PrepCopy.Pipe.count z.ram p).toNat ∧
      Caller s ret x ∧ Stack s ∧ z.regs[4] = s ∧ Direct.UserCopy.Words (s+8) ret x z.ram ∧
      ∀ t, Returned s ret (bump n) x t → t.ram = consumeRam p n z.ram → Q t
  else Q z

theorem ReadStop.map (h : ReadStop pending Q z)
    (f : ∀ t, Q t → (∀ a, (peek z.ram a).isSome → (peek t.ram a).isSome) → R t) :
    ReadStop pending R z := by
  cases pending
  · exact f z h (fun _ ha => ha)
  unfold ReadStop at h ⊢
  rw [ite_eq_left rfl] at h ⊢
  obtain ⟨p,n,s,ret,x,pc,ptr,bx,pos,cap,le,call,st,sp,words,done⟩ := h
  refine ⟨p,n,s,ret,x,pc,ptr,bx,pos,cap,le,call,st,sp,words,fun t r m => f t (done t r m) ?_⟩
  intro a ha
  rw [m]
  exact memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ ha)

theorem ReadStop.weaken (h : ReadStop pending Q z) (f : ∀ t, Q t → R t) :
    ReadStop pending R z := h.map fun t q _ => f t q

theorem ReadStop.post (h : ReadStop pending (ReadEffect i s ret x) z)
    (keep : ∀ a, (peek x.ram a).isSome → (peek z.ram a).isSome) :
    ReadStop pending (Post i s ret x) z :=
  h.map fun _ eff pres => ⟨eff.back,eff,fun a ha => pres a (keep a ha)⟩

theorem Buffered.beforeConsume (b : Buffered false i s ret (countAddr p) (bump n) x y)
    (h : Caller s ret x) (st : Stack s) (c : CopyPost false x.ram i s x.regs[2] (bump n) y z)
    (ok : copyValue x.ram i x.regs[2] (bump n) = 0) (pos : 0 < n) (cap : n ≤ 4096)
    (le : n ≤ available x.ram p) : ReadStop true (Piped i p s ret n x) z := by
  have frame := b.outside st c
  have headAddrEq := PrepCopy.Pipe.head_nat p
  have countAddrEq := PrepCopy.Pipe.count_nat p
  have head : PrepCopy.Pipe.head z.ram p = PrepCopy.Pipe.head x.ram p :=
    frame.load (a := headAddr p) (n := 32) ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  have cnt : PrepCopy.Pipe.count z.ram p = PrepCopy.Pipe.count x.ram p :=
    frame.load (a := countAddr p) (n := 32) ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  unfold ReadStop
  rw [ite_eq_left rfl]
  refine ⟨p,n,s,ret,x,c.pc.trans (ite_eq_left ok),c.r12.trans b.ptrReg,c.bx.trans b.bx,
    pos,cap,by rw [cnt]; exact le,h,st,c.sp,b.words_after h st c,?_⟩
  intro u back mem
  have fr : Frame (fun q => ¬ Window (headAddr p).toNat 8 q) z.ram u.ram := by
    rw [mem]
    exact PrepCopy.Pipe.consume_frame _ _ _
  refine ⟨back,(frame.mono fun _ ha => ha.1).trans (fr.mono fun _ ha => ha.2),?_,?_⟩
  · rw [PrepCopy.Pipe.head,mem,consumeRam,read_past _ _ _ _ _ (by unfold Separate; omega),
      read_back _ _ _ (by decide) (by decide),PrepCopy.Pipe.newHead,head]
    rfl
  · rw [PrepCopy.Pipe.count,mem,consumeRam,read_back _ _ _ (by decide) (by decide),cnt]

end Kernel.Proofs.Direct.SlotModel.SysRead

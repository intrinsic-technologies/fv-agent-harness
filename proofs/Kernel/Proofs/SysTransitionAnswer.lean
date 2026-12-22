import Kernel.Proofs.SysTransitionSchedule
import Kernel.Proofs.SysTransitionReload

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z v : View} {i : Fin 16} {r ip : Addr} {s : TraceStates} {j : Nat}
  {m n : Ram}

def AnswerWords (i : Fin 16) (x : View) (r : Addr) (m : Ram) : Prop :=
  ∀ k, k < 22 → WordAt m (cell (procTF i) k) (if k = 14 then r else trapWord x.regs k)

theorem answer_write
    (saved : ∀ k, k < 22 → WordAt m (cell (procTF i) k) (trapWord x.regs k)) (result : Addr) :
    AnswerWords i x result (memStore m (raxCell i) result) := by
  intro k hk
  by_cases ax : k = 14
  · subst k
    rw [rax_field,ite_eq_left rfl]
    exact WordAt.write _ _ _
  rw [ite_eq_right ax]
  apply (saved k hk).past
  have ra := rax_nat i
  have tf := procTF_nat i
  have ck : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k := addr_sum _ _ (by omega)
  unfold Separate
  omega

theorem AnswerWords.transfer (h : AnswerWords i x r m) (fr : Frame Inputs m n) :
    AnswerWords i x r n := by
  intro k hk
  apply (h k hk).frame fr
  have b := (Schedule.procTF_inside i).mono (Q := Inputs) fun _ a => a.input
  exact (b.sub (8*k) 8 (by omega)).byte

theorem AnswerWords.result (h : AnswerWords i x r m) :
    WordAt m (procTF i + 112) r := h 14 (by decide)

theorem AnswerWords.valid (h : AnswerWords i x r m) :
    CanResume i m ↔ x.regs[1].toNat < 2^47 := by
  have cs : procWord i m 18 = 0x2b := (h 18 (by decide)).read
  have ss : procWord i m 21 = 0x23 := (h 21 (by decide)).read
  have pc : procWord i m 17 = x.regs[1] := (h 17 (by decide)).read
  simp [CanResume,cs,ss,pc]

theorem AnswerWords.user (h : AnswerWords i x r m) (old : X86.State Ram)
    (regs : x.regs = Direct.SysTransition.savedRegs old ip) :
    procWord i m 17 = ip ∧ procWord i m 19 = Direct.SysTransition.fetchedFlags old.RFLAGS ∧
      procWord i m 20 = regRsp old ∧ memLoad m (procTF i + 112) 64 = r := by
  have pc : procWord i m 17 = x.regs[1] := (h 17 (by decide)).read
  have fl : procWord i m 19 = x.regs[11] := (h 19 (by decide)).read
  have sp : procWord i m 20 = x.regs[4] := (h 20 (by decide)).read
  rw [regs] at pc fl sp
  obtain ⟨_,rcx,_,rsp,_,_,_,_,r11⟩ := Direct.SysTransition.saved_arguments old ip
  exact ⟨pc.trans rcx,fl.trans r11,sp.trans rsp,h.result.read⟩

theorem Rejected.savedWords (d : Rejected y 0x200cae r z) (f : Fresh i x y) :
    ∀ k, k < 22 → WordAt z.ram (cell (procTF i) k) (trapWord x.regs k) := by
  intro k hk
  rw [d.mem,pushed,f.spAt,show (0x123ff18 : Addr) - 8 = 0x123ff10 from rfl]
  apply (f.words k hk).past
  have tf := procTF_nat i
  have ck : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k := addr_sum _ _ (by omega)
  unfold Separate
  simp only [BitVec.reduceToNat]
  omega

theorem Rejected.frame (d : Rejected y 0x200cae r z) (f : Fresh i x y) :
    Frame (OutsideCall i) x.ram (memStore z.ram (raxCell i) r) := by
  have ra := rax_nat i
  refine Frame.afterWrite _ _ _ ?_ (by omega) ?_
  · rw [d.mem,pushed,f.spAt,show (0x123ff18 : Addr) - 8 = 0x123ff10 from rfl]
    refine Frame.afterWrite _ _ _ f.frame (by decide) ?_
    intro p hp lo hi
    apply hp.2.1
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega
  · intro p hp lo hi
    apply hp.1
    unfold Window
    rw [procTF_nat]
    omega

structure Answer (i : Fin 16) (x : View) (r : Addr) (v : View) : Prop extends AtSchedule v where
  words : AnswerWords i x r v.ram
  frame : Frame (OutsideCall i) x.ram v.ram

variable [Kernel.Proofs.NetworkConfig]

theorem Rejected.answer (d : Rejected y 0x200cae r z) (f : Fresh i x y)
    (o : Origin s j i ip x) (nonblock : r ≠ KernelObjects.Dispatch.kBlock) :
    Cert 14 z (Answer i x r) := by
  have c := (d.reply f).nonblocking (d.stack f) (d.state f o) (by rw [d.value]; exact nonblock)
  refine c.weaken fun _ post => ⟨post.1,?_,?_⟩
  · rw [post.2,d.value]
    exact answer_write (d.savedWords f) r
  · rw [post.2,d.value]
    exact d.frame f

theorem Origin.deny_answer (o : Origin s j i ip x) (other : ¬Transport.service KernelLinkMap.pinned s j)
    (raw : ServiceNumber (regRax (s j).cpu)) :
    Cert 200 x (Answer i x SysTransition.denied) := by
  refine (o.denied other raw).bind (m := 14) ?_
  rintro _ ⟨_,f,d⟩
  exact d.answer f o (by decide)

theorem Origin.unknown_answer (o : Origin s j i ip x) (nr : 37 ≤ (regRax (s j).cpu).toNat) :
    Cert 184 x (Answer i x noSys) := by
  refine o.fresh.bind (m := 22) fun _ f => ?_
  have c := unknown f.toCaller (by rw [(f.user _ o.regs).1]; exact nr)
  exact c.bind (m := 14) fun _ d => d.answer f o (by decide)

end Kernel.Proofs.Direct.SlotModel.SysTransition

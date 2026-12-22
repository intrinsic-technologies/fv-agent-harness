import Kernel.Proofs.FsRunResolveArgs
import Kernel.Proofs.FsRunResolveReturn

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Failed (v : Addr) : Prop := v = 0xffffffffffffffea ∨ v = 0xfffffffffffffff2

structure Terminated (m : Ram) (a : Addr) (j : Nat) : Prop where
  small : j < 256
  nul : peek m (a+bump j) = some 0
  before : ∀ l, l < j → ∃ b, peek m (a+bump l) = some b ∧ b ≠ 0

def OutsideCopy (x : View) (s p : Addr) : Prop :=
  ¬ Window s.toNat 184 p ∧ ¬ Window x.regs[2].toNat 256 p

structure Copied (x : View) (s ret : Addr) (y : View) : Prop where
  pc : y.pc = 0x203f41
  sp : y.regs[4] = s+80
  bp : y.regs[5] = s+176
  name : y.regs[3] = x.regs[9]
  buf : y.regs[12] = x.regs[2]
  ino : y.regs[14] = x.regs[8]
  dir : y.regs[15] = x.regs[1]
  caller : memLoad y.ram (s+96) 64 = x.regs[7]
  words : Words x s ret y.ram
  frame : Frame (OutsideCopy x s) x.ram y.ram
  outcome : Failed y.regs[0] ∨ ∃ j, y.regs[0] = bump j ∧ Terminated y.ram x.regs[2] j

variable {x y z : View} {i : Fin 16} {s ret : Addr}

theorem outcome {v : Addr} {n : Nat} {m : Ram} (call : Called x s z)
    (copy : Direct.UserCopy.Str.Prefix i (s+16) z n m)
    (result : Direct.UserCopy.Str.Outcome i z n v) :
    Failed v ∨ ∃ j, v = bump j ∧ Terminated m x.regs[2] j := by
  cases result with
  | full => exact .inl (.inl rfl)
  | miss => exact .inl (.inr rfl)
  | nul j lt before zero =>
    rw [call.count] at lt
    refine .inr ⟨j,rfl,lt,?_,?_⟩
    · rw [← call.buf,← zero]
      exact (copy.bytes j (by omega)).2.2
    · intro l hl
      rw [← call.buf]
      exact ⟨_,(copy.bytes l (by omega)).2.2,before l hl⟩

theorem Called.copied (call : Called x s z) (st : Stack s) (buf : Buffer x.regs[2])
    (target : memLoad x.ram (s+184) 64 = ret)
    (post : Direct.UserCopy.Str.Post i (s+16) 0x203f41 z y) :
    Copied x s ret y := by
  obtain ⟨n,pr,result⟩ := post.result
  have lo := st.lo
  have hi := st.hi
  have top := buf.2
  have fr : Frame (fun p => ¬ Window s.toNat 72 p ∧ ¬ Window x.regs[2].toNat 256 p)
      z.ram y.ram := by
    have eq := post.frame
    unfold Direct.UserCopy.Str.outside Direct.UserCopy.Str.scratch at eq
    rw [BitVec.add_sub_cancel,call.buf,call.count] at eq
    exact eq
  refine ⟨post.pc,?_,post.bp.trans call.bp,post.bx.trans call.name,post.r12.trans call.r12,
    post.r14.trans call.ino,post.r15.trans call.dir,?_,(call.words st target).frame st
      (fr.mono ?_),((call.frame st).mono fun _ hp => hp.1).trans (fr.mono ?_),
    outcome call pr result⟩
  · rw [post.sp,BitVec.add_assoc]; rfl
  · refine (fr.load (n := 64) (a := s+96) ?_).trans (call.proc_word st)
    exact Inside.plus (k := 96) (by omega) (by omega) fun _ _ _ => by unfold Window; omega
  · intro p hp; unfold Window at hp ⊢; omega
  · intro p hp; unfold OutsideCopy Window at hp; unfold Window; omega

theorem branch (pc : y.pc = 0x203f41) :
    Cert 2 y (fun t => t.pc = (if y.regs[0].msb then 0x20423f else 0x203f4a) ∧
      t.regs = y.regs ∧ t.ram = y.ram) := by
  have sign (v : Addr) (af : Bool) : condHolds 8 (testSpec af v v) = v.msb := by
    change (v &&& v).msb = _
    rw [BitVec.and_self]
  apply Cert.atPc pc
  slot_step ip203f41 with []
  refine Cert.jcc32 ip203f44 0x20423f 0x203f4a (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,sign]
  exact Cert.done ⟨rfl,rfl,rfl⟩

theorem Copied.failed (c : Copied x s ret y) (st : Stack s) (low : ret.toNat < 2^30)
    (bad : Failed y.regs[0]) :
    Cert 10 y (fun z => Returned x y s ret z ∧ Failed z.regs[0] ∧
      z.regs[0] ≠ 0x4000000000000000 ∧ Frame (OutsideCopy x s) x.ram z.ram) := by
  have neg : y.regs[0].msb = true := by rcases bad with h|h <;> rw [h] <;> decide
  refine (branch c.pc).bind (m := 8) ?_
  rintro t ⟨pc,regs,ram⟩
  rw [neg] at pc
  have words : Words x s ret t.ram := ram.symm ▸ c.words
  refine (restore pc (by rw [regs,c.sp]) st low words).weaken ?_
  intro z r
  have ax : z.regs[0] = y.regs[0] := by rw [r.ax,regs]
  have mem := r.ram.trans ram
  refine ⟨⟨r.pc,r.sp,ax,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,mem⟩,?_,?_,?_⟩
  · rw [ax]; exact bad
  · rw [ax]; rcases bad with h|h <;> rw [h] <;> decide
  · rw [mem]; exact c.frame

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve

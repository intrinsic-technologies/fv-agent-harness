import Kernel.Proofs.ProcRecoveryScanCall
import Kernel.Proofs.ProcRecoveryCheck

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Waiting (s src info : Addr) (i : Nat) (x : View) : Prop extends Base s src info x where
  row : x.regs[12] = phAt i
  index : x.regs[14] = bump (i+1)
  dil : memLoad x.ram (s+103) 8 = 1

structure Checked (s src info : Addr) (i : Nat) (x : View) (ok : Bool) (y : View) : Prop
    extends Waiting s src info i y where
  pc : y.pc = 0x2060cc
  result : y.regs[0] = if ok then 0 else negEnoexec
  frame : Frame (stable s) x.ram y.ram
  last : ok = true → memLoad y.ram (s+48) 64 = Check.endVal x.ram (phAt i)

variable {s src info ret : Addr} {x y z w : View} {n : BitVec 16} {i : Nat} {ok : Bool}

theorem Called.scratch (a : Called s src i x y) (h : Validate.Caller s ret src info w) :
    Frame ProcRecovery.scratch x.ram y.ram :=
  scratch_frame h.low ((a.frame h.localArea).mono fun _ => Or.inl)

theorem Called.valid (a : Called s src i x y) (h : Validate.Caller s ret src info w)
    (hi : i < 16) :
    PhdrValid y.ram (phAt i) (elfSrcSize x.ram src) ↔
      PhdrValid x.ram (phAt i) (elfSrcSize x.ram src) := by
  obtain ⟨_,off,va,fs,ms⟩ := row_frame (a.scratch h) i hi
  simp only [PhdrValid,off,va,fs,ms]

theorem Called.returned (a : Called s src i x y) (h : Validate.Caller s ret src info w)
    (c : Cursor s src info n i x) (hi : i < 16)
    (r : Check.Post (s+16) (phAt i) y ok z) : Checked s src info i x ok z := by
  have := h.high
  have := h.low
  have off : (s+16).toNat = s.toNat+16 := addr_sum s 16 (by omega)
  have f := r.frame a.caller
  have byte : Inside (Check.kept (s+16)) (s+103) 1 :=
    Inside.plus (a := s) (k := 103) (by omega) (by omega) fun _ l u => by
      unfold Check.kept Window
      omega
  have g : KeepsRegs [0,1,2,4,6,7,8] x.regs z.regs := by
    refine KeepsRegs.trans (a.regs.mono ?_) (r.regs.mono ?_) <;>
      intro j hj <;> simp at hj <;> simp <;> grind
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,(f.load byte).trans (a.dil h.localArea)⟩,r.pc,r.val,?_,?_⟩
  · simp [r.sp,BitVec.add_assoc]
  · exact (g 5 (by decide) (by decide)).trans c.bp
  · exact (g 3 (by decide) (by decide)).trans c.error
  · exact (g 13 (by decide) (by decide)).trans c.r13
  · exact (g 15 (by decide) (by decide)).trans c.r15
  · exact (g 12 (by decide) (by decide)).trans c.row
  · exact (g 14 (by decide) (by decide)).trans c.index
  · refine (a.frame h.localArea).trans (f.mono ?_)
    intro p hp
    unfold stable outside saved totals Window at hp
    unfold Check.kept Window
    omega
  · intro e
    subst ok
    obtain ⟨_,_,va,_,ms⟩ := row_frame (a.scratch h) i hi
    simpa [BitVec.add_assoc,Check.endVal,ms,va] using r.success.2

theorem accepted (h : Validate.Caller s ret src info w) (c : Cursor s src info n i x)
    (pc : x.pc = 0x2060b0) (hi : i < 16)
    (v : PhdrValid x.ram (phAt i) (elfSrcSize x.ram src)) :
    Cert 33 x (Checked s src info i x true) := by
  refine (setup h c pc hi).bind (m := 27) fun _ a => ?_
  exact (Check.accepted a.caller ((a.valid h hi).mpr v)).weaken fun _ r =>
    a.returned h c hi r

def checkCost (s src : Addr) (i : Nat) (m : Ram) :=
  6 + Check.cost (prepared s m) (phAt i) (elfSrcSize m src)

theorem checkRow (h : Validate.Caller s ret src info w) (c : Cursor s src info n i x)
    (pc : x.pc = 0x2060b0) (hi : i < 16) :
    Cert (checkCost s src i x.ram) x
      (Checked s src info i x (Check.valid x.ram (phAt i) (elfSrcSize x.ram src))) := by
  unfold checkCost
  refine (setup h c pc hi).bind fun y a => ?_
  have eq : Check.valid y.ram (phAt i) (elfSrcSize x.ram src) =
      Check.valid x.ram (phAt i) (elfSrcSize x.ram src) := by
    apply Bool.eq_iff_iff.mpr
    rw [Check.valid_iff,Check.valid_iff,a.valid h hi]
  rw [← a.mem,← eq]
  exact (Check.run a.caller).weaken fun _ r => a.returned h c hi r

end Kernel.Proofs.Direct.ProcRecovery.Scan

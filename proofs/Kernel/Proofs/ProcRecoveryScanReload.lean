import Kernel.Proofs.ProcRecoveryScanChecked
import Kernel.Proofs.ProcRecoveryScanAdvance

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Routed (s src info : Addr) (i : Nat) (x : View) (ok : Bool) (y : View) : Prop
    extends Waiting s src info i y where
  pc : y.pc = if ok then 0x2060d6 else 0x206119
  code : y.regs[1] = 1
  mem : y.ram = x.ram

structure Loaded (s src info : Addr) (i : Nat) (x y : View) : Prop
    extends Waiting s src info i y where
  pc : y.pc = 0x2060e0
  va : y.regs[0] = phVa x.ram (phAt i)
  last : memLoad y.ram (s+48) 64 = Check.endVal x.ram (phAt i)
  frame : Frame (stable s) x.ram y.ram

variable {s src info entry : Addr} {x y z : View} {i : Nat} {ok bad : Bool} {n : BitVec 16}

theorem route (c : Checked s src info i x ok y) : Cert 3 y (Routed s src info i y ok) := by
  apply Cert.atPc c.pc
  direct_step ip2060cc
  reg_step ip2060d1 with [Form.test64]
  direct_jcc ip2060d4 to 0x206119 else 0x2060d6
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,c.dil⟩,?_,?_,rfl⟩
  · simpa using c.sp
  · simpa using c.bp
  · simpa using c.error
  · simpa using c.r13
  · simpa using c.r15
  · simpa using c.row
  · simpa using c.index
  · change (if (!(y.regs[0] &&& y.regs[0] == 0))
        then _ else _) = _
    rw [c.result]
    cases ok <;> decide
  · simp

theorem reload (stack : Inside Inputs s 160) (c : Waiting s src info i x)
    (pc : x.pc = 0x206119) (code : x.regs[1] = flag bad) (l : Fixed s src entry n x.ram) :
    Cert 5 x (fun y => Bottom s src info n i bad y ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  direct_step ip206119
  byte_step ip20611c with [c.bp,BitVec.add_assoc,c.dil]
  · exact stack.sub 103 1 (by decide)
  wide_step ip206120
  · simp [c.bp,BitVec.add_assoc]; exact stack.sub 56 8 (by decide)
  wide_step ip206124
  · simp [c.bp,BitVec.add_assoc]; exact stack.sub 64 8 (by decide)
  wide_step ip206128
  · simp [c.bp,BitVec.add_assoc]; exact stack.sub 32 8 (by decide)
  apply Cert.done
  refine ⟨⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,rfl,?_,?_⟩,rfl⟩
  · simpa using c.sp
  · simpa using c.bp
  · simpa using c.error
  · simpa using c.r13
  · simp [c.bp,BitVec.add_assoc]; exact l.source
  · simp; exact c.dil
  · simp [c.bp,BitVec.add_assoc]; exact l.len
  · simp [c.bp,BitVec.add_assoc]; exact l.neg
  · simpa using c.row
  · simpa using c.index
  · simpa using c.r13
  · cases bad <;> simp [code,flag]

theorem failed (stack : Inside Workspace s 160) (c : Checked s src info i x false y)
    (l : Fixed s src entry n x.ram) :
    Cert 10 y (fun z => End s info true z ∧ Frame (stable s) x.ram z.ram) := by
  refine (route c).bind (m := 7) fun z a => ?_
  have fields : Fixed s src entry n z.ram := by
    rw [a.mem]
    exact l.frame stack (c.frame.mono fun _ h => .inr (.inl h))
  have st : Inside Inputs s 160 := stack.mono fun _ => .inl
  refine (reload (bad := true) st a.toWaiting a.pc a.code fields).bind (m := 2) ?_
  rintro u ⟨b,mem⟩
  refine (fail b).weaken fun v r => ⟨r.1,?_⟩
  rw [r.2,mem,a.mem]
  exact c.frame

theorem fetch (low : 0x123fe00 ≤ s.toNat) (high : s.toNat ≤ 0x123feb0)
    (c : Checked s src info i x true y) (hi : i < 16) :
    Cert 10 y (Loaded s src info i x) := by
  refine (route c).bind (m := 7) fun z a => ?_
  have st : Table.Stack s z := ⟨a.sp,low,high⟩
  refine (segment st a.pc a.row hi).weaken fun u r => ?_
  have get (k len : Nat) (l : 32 ≤ k) (h : k+len ≤ 104) :
      Inside (Table.keep s) (s+bump k) len :=
    Inside.plus (a := s) (k := k) (by omega) (by omega) fun _ b e => by
      unfold Table.keep Window
      omega
  refine ⟨⟨⟨r.sp,?_,?_,?_,?_⟩,?_,?_,?_⟩,r.pc,?_,?_,?_⟩
  · exact (r.regs 5 (by decide) (by decide)).trans a.bp
  · exact (r.regs 3 (by decide) (by decide)).trans a.error
  · exact (r.regs 13 (by decide) (by decide)).trans a.r13
  · exact (r.regs 15 (by decide) (by decide)).trans a.r15
  · exact (r.regs 12 (by decide) (by decide)).trans a.row
  · exact (r.regs 14 (by decide) (by decide)).trans a.index
  · exact (r.frame.load (n := 8) (get 103 1 (by decide) (by decide))).trans a.dil
  · rw [r.result,a.mem]
    exact (row_frame (scratch_frame low (c.frame.mono fun _ => Or.inl)) i hi).2.2.1
  · have eq := r.frame.load (n := 64) (get 48 8 (by decide) (by decide))
    rw [a.mem] at eq
    exact eq.trans (c.last rfl)
  · refine Frame.trans ?_ (r.frame.mono ?_)
    · rw [a.mem]; exact c.frame
    · intro p hp
      unfold stable saved totals outside Window at hp
      unfold Table.keep Window
      omega

end Kernel.Proofs.Direct.ProcRecovery.Scan

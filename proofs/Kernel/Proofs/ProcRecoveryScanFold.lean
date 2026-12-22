import Kernel.Proofs.ProcRecoveryScanMark

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def recorded (s : Addr) (a : Acc) (m : Ram) :=
  memStore (memStore (marked s a m) (s+80) a.high) (s+96) (BitVec.ofNat 32 a.loads)

structure Folded (s src info : Addr) (i : Nat) (a : Acc) (x y : View) : Prop
    extends Waiting s src info i y where
  pc : y.pc = 0x206119
  code : y.regs[1] = 0
  mem : y.ram = recorded s a x.ram

variable {s src info entry last : Addr} {x y z : View} {m : Ram} {i : Nat}
  {n : BitVec 16} {a b : Acc}

theorem recorded_values (stack : Inside Workspace s 160) : Values s a (recorded s a m) := by
  have bound := stack.1
  constructor <;> unfold recorded marked
  all_goals
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [word64_at,dword_at,read_past]

theorem recorded_frame (stack : Inside Workspace s 160) :
    Frame (fun p => ¬ totals s p) m (recorded s a m) := by
  have bound := stack.1
  unfold recorded marked
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [totals,Window,BitVec.toNat_add]; intros; omega)

theorem Marked.high (r : Marked s last b x y) (stack : Inside Workspace s 160)
    (v : Values s a x.ram) : memLoad y.ram (s+80#64) 64 = a.high := by
  have bound := stack.1
  rw [r.mem,marked,read_past _ _ _ _ _ (by unfold Separate; simp [BitVec.toNat_add]; omega)]
  exact v.high

theorem Marked.inc (r : Marked s last b x y) (stack : Inside Workspace s 160)
    (v : Values s a x.ram) :
    memLoad (memStore y.ram (s+80#64) b.high) (s+96#64) 32 + 1#32 =
      BitVec.ofNat 32 (a.loads+1) := by
  have bound := stack.1
  have cnt : memLoad x.ram (s+96#64) 32 = BitVec.ofNat 32 a.loads := v.loads
  rw [r.mem,marked]
  simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only [read_past,cnt]
  exact (BitVec.ofNat_add a.loads 1).symm

structure Stored (s value : Addr) (count : Nat) (x y : View) : Prop where
  pc : y.pc = 0x206119
  code : y.regs[1] = 0
  regs : KeepsRegs [0,1] x.regs y.regs
  mem : y.ram = memStore (memStore x.ram (s+80) value) (s+96) (BitVec.ofNat 32 count)

theorem storeTotals {old : Addr} {count : Nat} (stack : Inside Workspace s 160)
    (pc : x.pc = 0x206105) (bp : x.regs[5] = s+144)
    (high : memLoad x.ram (s+80#64) 64 = old) (top : x.regs[1] = last)
    (inc : memLoad (memStore x.ram (s+80#64) (higher old last)) (s+96#64) 32 + 1#32 =
      BitVec.ofNat 32 count) :
    Cert 6 x (Stored s (higher old last) count x) := by
  have st : Inside Inputs s 160 := stack.mono fun _ => .inl
  have pick := higher_value old last
  simp [cmovSpec] at pick
  apply Cert.atPc pc
  wide_step ip206105
  · simp [bp,BitVec.add_assoc]; exact st.sub 80 8 (by decide)
  byte_step ip206109 with [bp,BitVec.add_assoc,high,top]
  reg_step ip20610c with [top,pick]
  wide_step ip206110
  · simp [bp,BitVec.add_assoc]; exact stack.sub 80 8 (by decide)
  reg_step ip206114 with [FsRecovery.Fork.incMem32,bp,BitVec.add_assoc]
  · exact stack.sub 96 4 (by decide)
  direct_step ip206117
  apply Cert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp [Form.xor_self]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [inc]

theorem finishMark (stack : Inside Workspace s 160) (c : Waiting s src info i x)
    (v : Values s a x.ram)
    (r : Marked s (Check.endVal m (phAt i)) (a.update entry m i) x y) :
    Cert 6 y (Folded s src info i (a.update entry m i) x) := by
  have bp := (r.regs 5 (by decide) (by decide)).trans c.bp
  have run := storeTotals (count := a.loads+1) stack r.pc bp (r.high stack v) r.top (r.inc stack v)
  refine run.weaken fun z out => ?_
  have mem : z.ram = recorded s (a.update entry m i) x.ram := by
    rw [out.mem,r.mem]
    rfl
  have g : KeepsRegs [0,1,2,6,7,8] x.regs z.regs := by
    refine KeepsRegs.trans (r.regs.mono ?_) (out.regs.mono ?_) <;>
      intro j hj <;> simp at hj <;> simp <;> grind
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,out.pc,out.code,mem⟩
  · exact (g 4 (by decide) (by decide)).trans c.sp
  · exact (g 5 (by decide) (by decide)).trans c.bp
  · exact (g 3 (by decide) (by decide)).trans c.error
  · exact (g 13 (by decide) (by decide)).trans c.r13
  · exact (g 15 (by decide) (by decide)).trans c.r15
  · exact (g 12 (by decide) (by decide)).trans c.row
  · exact (g 14 (by decide) (by decide)).trans c.index
  · have := stack.1
    rw [mem,recorded,marked]
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only [read_past]
    exact c.dil

end Kernel.Proofs.Direct.ProcRecovery.Scan

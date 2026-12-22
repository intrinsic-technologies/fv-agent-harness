import Kernel.Proofs.ProcRecoveryScanFields
import Kernel.Proofs.ProcRecoveryScanLoadSites
import Kernel.Proofs.ProcRecoveryCheckCalls

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def prepared (s : Addr) (m : Ram) :=
  memStore (memStore (memStore m (s+103) 1#8) (s+48) 0#64) (s+24) 0x2060cc#64

structure Called (s src : Addr) (i : Nat) (x y : View) : Prop where
  caller : Check.Caller (s+16) (phAt i) (elfSrcSize x.ram src) y
  regs : KeepsRegs [2,4,6,7] x.regs y.regs
  mem : y.ram = prepared s x.ram

variable {s src info ret : Addr} {x y z : View} {n : BitVec 16} {i : Nat}

theorem Called.frame (c : Called s src i x y) (stack : Inside Workspace s 160) :
    Frame (stable s) x.ram y.ram := by
  have bound := stack.1
  rw [c.mem,prepared]
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 =>
         simp [stable,saved,totals,outside,Window,BitVec.toNat_add]; intros; omega)

theorem Called.dil (c : Called s src i x y) (stack : Inside Workspace s 160) :
    memLoad y.ram (s+103) 8 = 1 := by
  have bound := stack.1
  rw [c.mem,prepared]
  simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only [read_past]
  exact read_back _ _ _ rfl (by decide)

theorem setup (h : Validate.Caller s ret src info z) (c : Cursor s src info n i x)
    (pc : x.pc = 0x2060b0) (hi : i < 16) : Cert 6 x (Called s src i x) := by
  have st : Table.Stack s x := ⟨c.sp,h.low,h.high⟩
  have := h.low
  have := h.high
  have off : (s+16).toNat = s.toNat+16 := addr_sum s 16 (by omega)
  have length :
      memLoad (memStore (memStore x.ram (s+103) 1#8) (s+48) 0#64) (src+16) 64 =
        elfSrcSize x.ram src := by
    have := h.afterSp
    have := h.separate
    have := h.fits
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [elfSrcSize,read_past]
  apply Cert.atPc pc
  byte_step ip2060b0 with [c.bp,c.dil,BitVec.add_assoc]
  · exact h.localArea.sub 103 1 (by decide)
  direct_step ip2060b4
  · simp [c.bp,BitVec.add_assoc]; exact h.localArea.sub 48 8 (by decide)
  wide_step ip2060bc
  · rw [c.r15]; exact h.input.sub 16 8 (by decide)
  direct_step ip2060c0
  reg_step ip2060c3 with [c.bp,BitVec.add_assoc]
  direct_call ip2060c7 to 0x206250 return 0x2060cc
  · rw [st.slot]; exact st.store
  apply Cert.done
  refine ⟨Check.Caller.atRow hi rfl ?_ ?_ ?_ ?_ ?_ (by omega) (by omega),?_,?_⟩
  · simp [st.slot,BitVec.add_assoc]
  · simpa using c.row
  · simpa [c.r15] using length
  · simp [BitVec.add_assoc]
  · simp [st.slot,BitVec.add_assoc,word64_at]
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,d,e⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm d,Ne.symm e]
  · simp [prepared,st.slot]

theorem segmentArgs (st : Table.Stack s x) (pc : x.pc = 0x2060d6)
    (row : x.regs[12] = phAt i) : Cert 2 x (Table.Setup s 0x2060e0 (phAt i+16) x) := by
  apply Cert.atPc pc
  reg_step ip2060d6 with [row]
  direct_call ip2060db to 0x206240 return 0x2060e0
  · rw [st.slot]; exact st.store
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [st.slot]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [st.slot]

theorem segment (st : Table.Stack s x) (pc : x.pc = 0x2060d6)
    (row : x.regs[12] = phAt i) (hi : i < 16) :
    Cert 7 x (Table.Fetch s 0x2060e0 (phAt i+16) x) :=
  (segmentArgs st pc row).bind (m := 5) fun _ a => Table.finish st a (.segment ⟨i,hi⟩)

end Kernel.Proofs.Direct.ProcRecovery.Scan

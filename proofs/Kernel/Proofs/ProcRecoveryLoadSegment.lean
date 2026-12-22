import Kernel.Proofs.ProcRecoveryLoadFields
import Kernel.Proofs.ProcRecoveryCheckFrame

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def firstPage (m : Ram) (j : Nat) := phVa m (phAt j) &&& 0xfffffffffffff000#64

structure MapAt (i : Fin 16) (s pc page stop : Addr) (y : View) : Prop extends Base i s y where
  ip : y.pc = pc
  addr : y.regs[3] = page
  last : y.regs[14] = stop

structure Page (va stop : Addr) : Prop where
  aligned : va.toNat % 4096 = 0
  low : 0x100000000 ≤ va.toNat
  more : va.toNat < stop.toNat
  high : stop.toNat ≤ 0x102000000

variable {i : Fin 16} {s src info page stop size : Addr} {x y z u : View} {j : Nat} {m : Ram}

theorem firstValid (v : PhdrValid m (phAt j) size) :
    Page (firstPage m j) (Check.endVal m (phAt j)) := by
  obtain ⟨_,pos,_,_,lo,hi,sz⟩ := v
  obtain ⟨a,b,_,_,c,d,_⟩ := va_page_start_bounds pos lo hi sz
  exact ⟨a,b,c,d⟩

theorem rowAddress (j k : Nat) :
    bump (56*j) + bump (0x6295c0+k) = phAt j + bump k := by
  rw [← bump_add 0x6295c0 k,← BitVec.add_assoc]
  exact congrArg (· + bump k) (phdr_base_comm j)

theorem fields (h : Caller i s src info x) (a : Selected i s info j y z)
    (hi : j < 16) (load : phType y.ram (phAt j) = 1) :
    Cert 12 z (fun u =>
      MapAt i s 0x206333 (firstPage y.ram j) (Check.endVal y.ram (phAt j)) u ∧
      u.ram = segmentMem s j y.ram) := by
  have pc : z.pc = 0x2062f5 := by rw [a.pc,ite_eq_left load]
  have b80 : s+0xffffffffffffffb0#64 = s-80 := by bv_omega
  have b88 : s+0xffffffffffffffa8#64 = s-88 := by bv_omega
  have b96 : s+0xffffffffffffffa0#64 = s-96 := by bv_omega
  have b104 : s+0xffffffffffffff98#64 = s-104 := by bv_omega
  have b112 : s+0xffffffffffffff90#64 = s-112 := by bv_omega
  have o : bump (56*j)+0x6295c8#64 = phAt j+8#64 := rowAddress j 8
  have v : bump (56*j)+0x6295d0#64 = phAt j+16#64 := rowAddress j 16
  have f : bump (56*j)+0x6295e0#64 = phAt j+32#64 := rowAddress j 32
  have l : bump (56*j)+0x6295e8#64 = phAt j+40#64 := rowAddress j 40
  obtain ⟨off,va,file,len⟩ := segmentReads h y.ram hi
  simp [fileMem,offsetMem,indexMem] at off va file len
  apply Cert.atPc pc
  read_step ip2062f5 with [a.bp,b80,a.index,a.mem]
  · exact h.stackArea 80 8 (by decide) (by decide)
  read_step ip2062f9 with [a.offset,o,off]
  · exact (rowArea hi).sub 8 8 (by decide)
  read_step ip206300 with [a.bp,b88]
  · exact h.stackArea 88 8 (by decide) (by decide)
  read_step ip206304 with [a.offset,v,va]
  · exact (rowArea hi).sub 16 8 (by decide)
  read_step ip20630b with [a.offset,f,file]
  · exact (rowArea hi).sub 32 8 (by decide)
  read_step ip206312 with [a.bp,b96]
  · exact h.stackArea 96 8 (by decide) (by decide)
  read_step ip206316 with [a.offset,l,len]
  · exact (rowArea hi).sub 40 8 (by decide)
  direct_step ip20631d
  reg_step ip206320 with [UserAlloc.and64Imm32,UserAlloc.and_value]
  read_step ip206327 with [a.bp,b104]
  · exact h.stackArea 104 8 (by decide) (by decide)
  read_step ip20632b with [a.bp,b112]
  · exact h.stackArea 112 8 (by decide) (by decide)
  reg_step ip20632f with [Form.lea]
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_⟩,rfl,?_,?_⟩,?_⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.proc
  · simp [firstPage]
  · simp [Check.endVal]
  · rfl

theorem mapStart (a : MapAt i s 0x206333 page stop z) (p : Page page stop) :
    Cert 3 z (fun u => MapAt i s 0x206340 page stop u ∧ u.ram = z.ram) := by
  have more : condHolds 3 (cmpSpec page stop) = false := by
    rw [PrepParams.cmp_jae,decide_eq_false_iff_not]
    exact Nat.not_le.mpr p.more
  apply Cert.atPc a.ip
  reg_step ip206333 with [Form.cmp64,a.addr,a.last]
  direct_jcc ip206336 to 0x206360 else 0x206338
  refine Cert.atPc (pc := 0x206338) ?_ ?_
  · apply ite_eq_right
    exact Bool.eq_false_iff.mp more
  direct_step ip206338
  exact .done ⟨⟨⟨a.sp,a.bp,a.proc⟩,rfl,a.addr,a.last⟩,rfl⟩

theorem segment (h : Caller i s src info x) (a : Selected i s info j y z)
    (hi : j < 16) (load : phType y.ram (phAt j) = 1) (v : PhdrValid y.ram (phAt j) size) :
    Cert 15 z (fun u =>
      MapAt i s 0x206340 (firstPage y.ram j) (Check.endVal y.ram (phAt j)) u ∧
      Fields s j y.ram u.ram ∧ Frame (fun p => ¬ spills s p) y.ram u.ram) := by
  refine (fields h a hi load).bind (m := 3) ?_
  rintro t ⟨map,mem⟩
  refine (mapStart map (firstValid v)).weaken ?_
  rintro u ⟨next,after⟩
  refine ⟨next,?_⟩
  rw [after,mem]
  exact ⟨segmentFields h j y.ram,(spillFrames h j y.ram).2.2.2⟩

end Kernel.Proofs.Direct.ProcRecovery.Load

import Kernel.Proofs.PrepParamsCompareLoop

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

structure Compared (ret : Addr) (matched : Bool) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123fee0
  zero : (y.regs[0].setWidth 32 == 0) = matched
  keep : KeepsRegs [0,1,4,5,8] x.regs y.regs
  mem : y.ram = compareStack x.ram ret

def compareCost (n : Nat) (matched : Bool) : Nat := 7 + ((if matched then 7*n else 4) + 3)

variable {w : InitialWorld} {l : Loader} {x y : View} {n : Nat} {pc a b ret : Addr}
variable {matched : Bool} {disp : BitVec 32}

theorem Compared.writes (s : Compared ret matched x y) : Writes 0x123fec0 x.ram y.ram := by
  rw [s.mem]
  exact (compare_slots x.ram ret).1

theorem compare_entry (site : PrepCert.Site pc (PrepCert.Form.call disp))
    (hd : pc + 5 + disp.signExtend 64 = 0x206f10) (hf : pc+5 = ret)
    (h : CompareInput pc a b n x) :
    PrepCert.Cert w l 7 x (CompareLoop ret n x 0) := by
  have bank : Bank (memStore x.ram 0x123feb8 ret) := LoaderSpan.backed_store h.bank _ _
  refine PrepCert.Cert.call site 0x206f10 ret hd hf (by unfold inText; decide) h.pcEq ?_ ?_ ?_
  · change PrepCert.Store x.ram (x.regs[4]-8) 8
    rw [h.sp]
    exact PrepRam.stack_store h.bank (by decide) (by decide)
  · change PrepCert.Permit w l (.store (x.regs[4]-8) ret)
    rw [h.sp]
    exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip206f10 with [h.sp,h.bp]
  · exact PrepRam.stack_store bank (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip206f11
  prep_step ip206f14 with [h.len]
  prep_jcc ip206f17 to 0x206f36 else 0x206f19
  have nz := PrepCopy.bump_ne h.small (Nat.ne_of_gt h.pos)
  have test (af : Bool) : condHolds 4#4 (testSpec af (bump n) (bump n)) = false :=
    (test_je _ _).trans (beq_eq_false_iff_ne.mpr nz)
  simp only [test,Bool.false_eq_true,ite_false]
  prep_step ip206f19
  prep_step ip206f1b
  apply PrepCert.Cert.done
  refine ⟨by simp [PrepCopy.next,Nat.ne_of_lt h.pos],by simp [bump],by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  obtain ⟨_,nc,ns,nb,_⟩ := keep
  simp [Ne.symm nc,Ne.symm ns,Ne.symm nb]

private theorem compare_leave {pop : Addr}
    (popSite : PrepCert.Site pop (PrepCert.Form.pop 0x5d))
    (retSite : PrepCert.Site (pop+1) PrepCert.Form.ret) (text : inText (pop+1))
    (target : inText ret) (bank : Bank x.ram) (ip : y.pc = pop)
    (sp : y.regs[4] = 0x123feb0) (zero : (y.regs[0].setWidth 32 == 0) = matched)
    (keep : KeepsRegs [0,1,4,5,8] x.regs y.regs)
    (mem : y.ram = compareStack x.ram ret) : PrepCert.Cert w l 2 y (Compared ret matched x) := by
  obtain ⟨wr,bp,rd⟩ := compare_slots x.ram ret
  rw [← mem] at wr bp rd
  have back := wr.backed bank
  have saved : memLoad y.ram 0x123feb0#64 64 = 0x123fee0#64 := bp.read
  apply PrepCert.Cert.atPc ip
  refine .issue popSite rfl ?_ (fun _ => ⟨text,trivial,?_⟩)
  · change PrepCert.Read y.ram y.regs[4] 8
    rw [sp]
    exact PrepRam.stack_read back (by decide) (by decide)
  prep_regs [sp,saved]
  refine PrepCert.Cert.retTo retSite ret target rfl ?_ ?_ ?_
  · prep_regs []
    exact PrepRam.stack_read back (by decide) (by decide)
  · prep_regs []
    exact rd.read
  prep_regs []
  apply PrepCert.Cert.done
  refine ⟨rfl,by simp,by simp,by simpa using zero,?_,mem⟩
  intro j hj off
  have ns : 4 ≠ j := fun eq => off (by simp [eq])
  have nb : 5 ≠ j := fun eq => off (by simp [eq])
  simp [ns,nb]
  exact keep j hj off

theorem compare_equal (h : CompareInput pc a b n x) (s : CompareLoop ret n x n y)
    (target : inText ret) : PrepCert.Cert w l 3 y (Compared ret true x) := by
  have ip : y.pc = 0x206f36 := s.pc.trans (by simp [PrepCopy.next])
  apply PrepCert.Cert.atPc ip
  prep_step ip206f36
  refine compare_leave ip206f38 ip206f39 (by unfold inText; decide) target h.bank
    rfl (by simp [s.sp]) (by simp) ?_ s.mem
  intro j hj off
  have na : 0 ≠ j := fun eq => off (by simp [eq])
  simp [na]
  exact s.keep j hj off

theorem compare_miss {c d : UInt8} (h : CompareInput pc a b n x)
    (s : CompareLoop ret n x 0 y) (target : inText ret) (src : Bytes x.ram a [c])
    (tag : Bytes x.ram b [d]) (ne : c ≠ d) :
    PrepCert.Cert w l 7 y (Compared ret false x) := by
  obtain ⟨branch,nz⟩ := mismatch ne
  refine s.fetch h h.pos src tag (by simp) (by simp) true branch ?_
  intro flags
  prep_step ip206f3a with [loaded,PrepMap.sub32X]
  refine compare_leave ip206f3d ip206f3e (by unfold inText; decide) target h.bank
    rfl (by simp [s.sp]) ?_ ?_ s.mem
  · simp
    exact nz
  · intro j hj off
    have na : 0 ≠ j := fun eq => off (by simp [eq])
    have n8 : 8 ≠ j := fun eq => off (by simp [eq])
    simp [na,n8]
    exact s.keep j hj off

theorem memcmp (site : PrepCert.Site pc (PrepCert.Form.call disp))
    (hd : pc + 5 + disp.signExtend 64 = 0x206f10) (hf : pc+5 = ret)
    (target : inText ret) (h : CompareInput pc a b n x)
    (p : Probe x.ram a b n matched) :
    PrepCert.Cert w l (compareCost n matched) x (Compared ret matched x) := by
  unfold compareCost
  refine (compare_entry site hd hf h).bind ?_
  intro y start
  cases p with
  | @same tag src lit pos =>
    have all := PrepCert.Cert.iterate (w := w) (l := l) (limit := tag.length) (cost := 7)
      (CompareLoop ret tag.length x) (fun lt s => CompareLoop.cycle h src lit s lt)
      tag.length (Nat.zero_add _) start
    exact all.bind fun _ s => compare_equal h s target
  | miss src lit _ ne => exact compare_miss h start target src lit ne

end Kernel.Proofs.Direct.PrepParams

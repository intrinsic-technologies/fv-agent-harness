import Kernel.Proofs.PrepPciBlock
import Kernel.Proofs.PrepPciCall
import Kernel.Proofs.PortCodecCfgSites

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem ip2074ce : PrepCert.Site 0x2074ce (Form.move32 0xf0) :=
  ⟨PrepCert.Form.move32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip2074d0 : PrepCert.Site 0x2074d0 (Form.move32 0xfa) :=
  ⟨PrepCert.Form.move32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip2074d4 : PrepCert.Site 0x2074d4 PrepCert.Form.ret :=
  ⟨PrepCert.Form.ret_ok,PrepCert.Form.ret_local,by decide +kernel,by decide,
    ⟨1,.load,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip2074eb : PrepCert.Site 0x2074eb PrepCert.Form.ret :=
  ⟨PrepCert.Form.ret_ok,PrepCert.Form.ret_local,by decide +kernel,by decide,
    ⟨1,.load,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

structure IOResult (x : View) (pc : Addr) (v : UInt32) (y : View) : Prop where
  ip : y.pc = pc
  sp : y.sp = 0x123fec0
  eax : y.regs[0] = v.toBitVec.setWidth 64
  keep : KeepsRegs [0,2,6,7] x.regs y.regs
  kept : Kept 0x123fec0 x.ram y.ram

structure ReturnSlot (x : View) (ret : Addr) (y : View) : Prop where
  sp : y.sp = 0x123feb8
  rd : memLoad y.ram 0x123feb8 64 = ret
  keep : KeepsRegs [0,2,4,6,7] x.regs y.regs
  kept : Kept 0x123fec0 x.ram y.ram

variable {x y : View} {w : InitialWorld} {l : Loader} {g : Setup} {p r : Pci}
variable {pc ret dest : Addr} {port : UInt16} {v : UInt32}

theorem ReturnSlot.input (h : ReturnSlot x ret y) (v : UInt32) :
    ReturnSlot x ret {y with pc := 0x2074eb, regs := Vector.set y.regs 0 (v.toBitVec.setWidth 64)} := by
  refine ⟨?_,h.rd,?_,h.kept⟩
  · change (Vector.set y.regs 0 _)[4] = _
    simpa using (show y.regs[4] = _ from h.sp)
  · intro i hi keep
    have ne : 0 ≠ i := by rintro rfl; simp at keep
    exact (Vector.getElem_set_ne (by decide) hi ne).trans (h.keep i hi keep)

theorem ReturnSlot.exit (h : ReturnSlot x ret y) (sp : x.sp = 0x123fec0)
    (site : PrepCert.Site pc PrepCert.Form.ret) (ip : y.pc = pc)
    (ok : inText ret) (eax : y.regs[0] = v.toBitVec.setWidth 64) :
    PrepCert.Cert w l 1 y (IOResult x ret v) := by
  refine PrepCert.Cert.retTo site ret ok ip ?_ ?_ (.done ?_)
  · rw [h.sp]
    exact PrepRam.stack_read h.kept.back (by decide) (by decide)
  · rw [h.sp,h.rd]
  · rw [h.sp]
    change IOResult x ret v ⟨ret,Vector.set y.regs 4 0x123fec0,y.flags,y.ram⟩
    refine ⟨rfl,?_,?_,?_,h.kept⟩
    · change (Vector.set y.regs 4 (0x123fec0#64))[4] = _
      simp
    · simpa using eax
    · intro i hi keep
      by_cases atSp : i = 4
      · subst i
        simpa using (show x.regs[4] = _ from sp).symm
      · rw [Vector.getElem_set_ne (by decide) hi (Ne.symm atSp)]
        apply h.keep i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep ⊢
        exact ⟨keep.1,keep.2.1,atSp,keep.2.2⟩

def inRegs (rs : Regs) : Regs :=
  (Vector.set rs 4 0x123feb8).set 2 ((rs[7].setWidth 32).setWidth 64)

def outRegs (rs : Regs) : Regs :=
  (Vector.set (Vector.set rs 4 0x123feb8) 0 ((rs[6].setWidth 32).setWidth 64)).set 2
    ((rs[7].setWidth 32).setWidth 64)

def ioStart (x : View) (ret dest : Addr) (regs : Regs) : View :=
  ⟨dest,regs,x.flags,memStore x.ram 0x123feb8 ret⟩

theorem io_in (code : CallCode pc 0x2074e8) (ip : x.pc = pc)
    (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    PrepCert.Cert w l 2 x (fun y => y = ioStart x (pc+5) 0x2074ea (inRegs x.regs)) := by
  refine code.cert (slotAddr := 0x123feb8) (by unfold inText; decide) ip
    (by rw [sp]; rfl) (by decide) (by decide) back ?_
  refine PrepCert.Cert.issue PortCodec.ip2074e8 rfl trivial fun _ => ⟨?_,trivial,.done ?_⟩
  · change inText 0x2074ea
    unfold inText; decide
  · let rs := Vector.set x.regs 4 (0x123feb8#64)
    change ioStart x (pc+5) 0x2074ea (rs.set 2 ((rs[7].setWidth 32).setWidth 64)) = _
    simp [rs,inRegs]

theorem io_out (code : CallCode pc dest) (ip : x.pc = pc)
    (sp : x.sp = 0x123fec0) (back : Low x.ram)
    (movA : PrepCert.Site dest (Form.move32 0xf0))
    (movD : PrepCert.Site (dest+2) (Form.move32 0xfa))
    (lo : inText dest) (mid : inText (dest+2)) (hi : inText (dest+4)) :
    PrepCert.Cert w l 3 x (fun y => y = ioStart x (pc+5) (dest+4) (outRegs x.regs)) := by
  refine code.cert (slotAddr := 0x123feb8) lo ip
    (by rw [sp]; rfl) (by decide) (by decide) back ?_
  refine PrepCert.Cert.issue movA rfl trivial fun _ => ⟨mid,trivial,?_⟩
  refine PrepCert.Cert.issue movD rfl trivial fun _ => ⟨?_,trivial,.done ?_⟩
  · change inText (dest+2+2)
    rw [BitVec.add_assoc]; exact hi
  · let rs := Vector.set x.regs 4 (0x123feb8#64)
    let ax := rs.set 0 ((rs[6].setWidth 32).setWidth 64)
    change ioStart x (pc+5) (dest+2+2) (ax.set 2 ((ax[7].setWidth 32).setWidth 64)) = _
    rw [BitVec.add_assoc]
    simp [ax,rs,outRegs]

theorem inputSlot (ret : Addr) (back : Low x.ram) :
    ReturnSlot x ret (ioStart x ret 0x2074ea (inRegs x.regs)) := by
  refine ⟨?_,read_back _ _ _ (by decide) (by decide),?_,
    (Kept.refl _ back).push _ _ (by decide)⟩
  · change (inRegs x.regs)[4] = _
    simp [inRegs]
  · intro i hi keep
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
    simp (disch := omega) only [ioStart,inRegs,Vector.getElem_set_ne]

theorem outputSlot (ret dest : Addr) (back : Low x.ram) :
    ReturnSlot x ret (ioStart x ret dest (outRegs x.regs)) := by
  refine ⟨?_,read_back _ _ _ (by decide) (by decide),?_,
    (Kept.refl _ back).push _ _ (by decide)⟩
  · change (outRegs x.regs)[4] = _
    simp [outRegs]
  · intro i hi keep
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
    simp (disch := omega) only [ioStart,outRegs,Vector.getElem_set_ne]

variable [Kernel.Proofs.NetworkConfig]

theorem CallCode.input (code : CallCode pc 0x2074e8) (ip : x.pc = pc)
    (sp : x.sp = 0x123fec0) (back : Low x.ram) (di : x.regs[7] = 0xcfc)
    (sel : p.selected = true) :
    Block g x p (fun y q => IOResult x (pc+5) (p.read g.h) y ∧ q = p) := by
  refine Block.exactView (io_in code ip sp back) ?_
  refine Block.inl rfl ?_ sel ?_
  · simp [ioStart,inRegs,di]
  refine Block.cert (((inputSlot (pc+5) back).input (p.read g.h)).exit (v := p.read g.h) sp ip2074eb rfl
    code.2.2.2.2 (by simp)) ?_
  exact fun out => Block.done ⟨out,rfl⟩

theorem CallCode.output (code : CallCode pc 0x2074d5) (ip : x.pc = pc)
    (sp : x.sp = 0x123fec0) (back : Low x.ram)
    (di : x.regs[7] = port.toBitVec.setWidth 64) (si : x.regs[6] = v.toBitVec.setWidth 64)
    (ok : transaction g.h p [] [⟨port,4,v⟩] = some r) :
    Block g x p (fun y q => IOResult x (pc+5) v y ∧ q = r) := by
  refine Block.exactView (io_out code ip sp back PortCodec.ip2074d5 PortCodec.ip2074d7
    (by unfold inText; decide) (by unfold inText; decide) (by unfold inText; decide)) ?_
  have eax : (outRegs x.regs)[0] = v.toBitVec.setWidth 64 := by simp [outRegs,si]
  refine Block.outl port v rfl ?_ ?_ ok ?_
  · simp [ioStart,outRegs,di]
  · change (outRegs x.regs)[0].setWidth 32 = _
    simp [eax]
  refine Block.cert ((outputSlot (pc+5) 0x2074da back).exit (v := v) sp PortCodec.ip2074da rfl
    code.2.2.2.2 eax) ?_
  exact fun out => Block.done ⟨out,rfl⟩

theorem CallCode.command (code : CallCode pc 0x2074ce) (ip : x.pc = pc)
    (sp : x.sp = 0x123fec0) (back : Low x.ram) (di : x.regs[7] = 0xcfc)
    (si : x.regs[6] = 6) :
    Block g x (commandState 0) (fun y q => IOResult x (pc+5) 6 y ∧ q = commandState 6) := by
  refine Block.exactView (io_out code ip sp back ip2074ce ip2074d0
    (by unfold inText; decide) (by unfold inText; decide) (by unfold inText; decide)) ?_
  have eax : (outRegs x.regs)[0] = 6 := by simp [outRegs,si]
  refine Block.outw rfl ?_ ?_ ?_
  · simp [ioStart,outRegs,di]
  · change (outRegs x.regs)[0].setWidth 16 = _
    rw [eax]; rfl
  refine Block.cert ((outputSlot (pc+5) 0x2074d4 back).exit (v := 6) sp ip2074d4 rfl
    code.2.2.2.2 eax) ?_
  exact fun out => Block.done ⟨out,rfl⟩

end Kernel.Proofs.Direct.PrepPci

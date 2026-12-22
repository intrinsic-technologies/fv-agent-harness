import Kernel.Proofs.PrepPciIO

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {l : Loader} {g : Setup} {p r : Pci}
variable {x y z : View} {pc next : Addr} {a v : UInt32} {port : UInt16}

omit [Kernel.Proofs.NetworkConfig] in
theorem IOResult.prepend (out : IOResult y pc v z) (keep : KeepsRegs [0,2,6,7] x.regs y.regs)
    (kept : Kept 0x123fec0 x.ram y.ram) (eq : pc = next) : IOResult x next v z :=
  ⟨out.ip.trans eq,out.sp,out.eax,keep.trans out.keep,kept.trans out.kept⟩

def outputArgs (x : View) (pc : Addr) (port : UInt16) (v : UInt32) : View :=
  ⟨pc+10,(Vector.set x.regs 7 (port.toBitVec.setWidth 64)).set 6 (v.toBitVec.setWidth 64),
    x.flags,x.ram⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem output_args (di : Immediate pc 0xbf (port.toBitVec.setWidth 32))
    (si : Immediate (pc+5) 0xbe v.toBitVec) (ip : x.pc = pc) :
    PrepCert.Cert w l 2 x (fun y => y = outputArgs x pc port v) := by
  refine di.cert (by decide) ip ?_
  refine si.cert (by decide) rfl (.done ?_)
  change (⟨pc+5+5,(Vector.set x.regs 7 ((port.toBitVec.setWidth 32).setWidth 64)).set 6
    (v.toBitVec.setWidth 64),x.flags,x.ram⟩ : View) = _
  rw [BitVec.add_assoc]
  simp [outputArgs]

omit [Kernel.Proofs.NetworkConfig] in
theorem output_keep (x : View) (pc : Addr) (port : UInt16) (v : UInt32) :
    KeepsRegs [0,2,6,7] x.regs (outputArgs x pc port v).regs := by
  intro i hi keep
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
  simp (disch := omega) only [outputArgs,Vector.getElem_set_ne]

theorem write_immediate (di : Immediate pc 0xbf (port.toBitVec.setWidth 32))
    (si : Immediate (pc+5) 0xbe v.toBitVec) (call : CallCode (pc+10) 0x2074d5)
    (ip : x.pc = pc) (sp : x.sp = 0x123fec0) (back : Low x.ram)
    (ok : transaction g.h p [] [⟨port,4,v⟩] = some r) :
    Block g x p (fun y q => IOResult x (pc+15) v y ∧ q = r) := by
  refine Block.exactView (output_args di si ip) ?_
  have st : (outputArgs x pc port v).sp = 0x123fec0 := by
    change (outputArgs x pc port v).regs[4] = _
    exact (output_keep x pc port v 4 (by decide) (by decide)).trans sp
  refine Block.weaken (call.output (g := g) rfl st back ?_ ?_ ok) ?_
  · simp [outputArgs]
  · simp [outputArgs]
  · rintro y q ⟨out,eq⟩
    exact ⟨out.prepend (output_keep x pc port v) (.refl _ back) (BitVec.add_assoc _ _ _),eq⟩

def inputArg (x : View) (pc : Addr) : View :=
  ⟨pc+5,Vector.set x.regs 7 0xcfc,x.flags,x.ram⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem input_arg (di : Immediate pc 0xbf 0xcfc) (ip : x.pc = pc) :
    PrepCert.Cert w l 1 x (fun y => y = inputArg x pc) :=
  di.cert (by decide) ip (.done rfl)

omit [Kernel.Proofs.NetworkConfig] in
theorem input_keep (x : View) (pc : Addr) : KeepsRegs [0,2,6,7] x.regs (inputArg x pc).regs := by
  intro i hi keep
  exact Vector.getElem_set_ne (by decide) hi (by rintro rfl; simp at keep)

theorem read_selected (di : Immediate pc 0xbf 0xcfc) (call : CallCode (pc+5) 0x2074e8)
    (ip : x.pc = pc) (sp : x.sp = 0x123fec0) (back : Low x.ram)
    (sel : p.selected = true) :
    Block g x p (fun y q => IOResult x (pc+10) (p.read g.h) y ∧ q = p) := by
  refine Block.exactView (input_arg di ip) ?_
  have st : (inputArg x pc).sp = 0x123fec0 :=
    (input_keep x pc 4 (by decide) (by decide)).trans sp
  refine Block.weaken (call.input (g := g) rfl st back ?_ sel) ?_
  · simp [inputArg]
  · rintro y q ⟨out,eq⟩
    exact ⟨out.prepend (input_keep x pc) (.refl _ back) (BitVec.add_assoc _ _ _),eq⟩

theorem ReadCode.run (code : ReadCode pc a) (ip : x.pc = pc)
    (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x p (fun y q => IOResult x (pc+25) (({p with latch := a} : Pci).read g.h) y ∧
      q = {p with latch := a}) := by
  obtain ⟨di,si,write,cfc,readCall,sel⟩ := code
  refine Block.bind (write_immediate (port := 0xcf8) (v := a) (g := g)
    di si write ip sp back (select p a sel)) ?_
  rintro y q ⟨out,rfl⟩
  have call : CallCode (pc+15+5) 0x2074e8 := by rw [BitVec.add_assoc]; exact readCall
  refine Block.weaken (read_selected (p := {p with latch := a}) (g := g)
    cfc call out.ip out.sp out.kept.back sel) ?_
  rintro z r ⟨value,eq⟩
  exact ⟨value.prepend out.keep out.kept (BitVec.add_assoc _ _ _),eq⟩

end Kernel.Proofs.Direct.PrepPci

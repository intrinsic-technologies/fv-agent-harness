import Kernel.Proofs.PrepPciConfig
import Kernel.Proofs.PrepPciForms

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure Configured (g : Setup) (m : Ram) (x : View) (p : Pci) : Prop where
  ip : x.pc = 0x20b6cd
  sp : x.sp = 0x123fec0
  kept : Kept 0x123fec0 m x.ram
  out : (x.regs[3] = 1 ∧ p = commandState 6 ∧ g.h.Supported) ∨
        (x.regs[3] = 0 ∧ p.command = 0 ∧ p.bars = resetBars ∧ ¬ g.h.Supported)

variable {w : InitialWorld} {l : Loader} {x : View} {g : Setup} {p : Pci} {Q : Post}

theorem Block.withCode (cont : Immutable x.ram → Block g x p Q) : Block g x p Q := by
  intro s cur
  refine cont ?_ cur
  intro addr hp
  have off : ¬ PrepNmi.Scratch false addr := fun inside => inside.off_code hp
  exact (cur.matchView.mem addr off).symm.trans (cur.ready.boundary.code addr hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem Configured.prepend {m r : Ram} (out : Configured g r x p)
    (kept : Kept 0x123fec0 m r) : Configured g m x p :=
  ⟨out.ip,out.sp,kept.trans out.kept,out.out⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem imm20b61d : Immediate 0x20b61d 0xbf 0xcf8 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem imm20b622 : Immediate 0x20b622 0xbe 0x80300004 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem call20b627 : CallCode 0x20b627 0x2074d5 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem imm20b62c : Immediate 0x20b62c 0xbf 0xcfc := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem imm20b631 : Immediate 0x20b631 0xbe 6 := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem call20b636 : CallCode 0x20b636 0x2074ce := by decide +kernel
omit [Kernel.Proofs.NetworkConfig] in
theorem imm20b654 : Immediate 0x20b654 0xbb 1 := by decide +kernel

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20b659 : PrepCert.Site 0x20b659 (cmpAx 6) :=
  ⟨cmpAx_prep _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨4,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20b65d : PrepCert.Site 0x20b65d (Form.jcc 4 0x6e) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.jcc_local _ _,
    by decide +kernel,by decide,⟨2,.pure,fun f => condHolds 4 (StatusFlags.ofRFLAGS f),rfl⟩,
    by prep_upper,by prep_df⟩

theorem command_call (ip : x.pc = 0x20b62c) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x (commandState 0) (fun y q => IOResult x 0x20b63b 6 y ∧ q = commandState 6) := by
  refine Block.exactView (output_args (port := 0xcfc) (v := 6) imm20b62c imm20b631 ip) ?_
  let y := outputArgs x 0x20b62c 0xcfc 6
  have keep := output_keep x 0x20b62c 0xcfc 6
  have stack : y.sp = 0x123fec0 := (keep 4 (by decide) (by decide)).trans sp
  refine Block.weaken (call20b636.command (g := g) rfl stack back ?_ ?_) ?_
  · simp [outputArgs]
  · simp [outputArgs]
  · rintro t q ⟨out,eq⟩
    exact ⟨out.prepend keep (.refl _ back) rfl,eq⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem command_check (ip : x.pc = 0x20b654) (sp : x.sp = 0x123fec0)
    (eax : x.regs[0] = ((commandState 6).read g.h).toBitVec.setWidth 64) :
    PrepCert.Cert w l 3 x (fun y => y.pc = 0x20b6cd ∧ y.sp = 0x123fec0 ∧
      y.regs[3] = 1 ∧ y.ram = x.ram) := by
  refine imm20b654.cert (by decide) ip ?_
  let rs := Vector.set x.regs 3 (1#64)
  have ax : rs[0] = ((commandState 6).read g.h).toBitVec.setWidth 64 := by simp [rs,eax]
  refine PrepCert.Cert.issue ip20b659 rfl trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText 0x20b65d
    unfold inText; decide
  change PrepCert.Cert w l 1 ⟨0x20b65d,rs,(cmpSpec (rs[0].setWidth 16)
    ((6#8).signExtend 16)).store x.flags,x.ram⟩ _
  rw [ax]
  refine PrepCert.Cert.jcc ip20b65d 0x20b6cd 0x20b65f rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,?_,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,command_branch,↓reduceIte]
  · change rs[4] = _
    simpa [rs] using (show x.regs[4] = _ from sp)
  · change rs[3] = _
    simp [rs]

theorem enable_run {a : UInt32} (ip : x.pc = 0x20b61d) (sp : x.sp = 0x123fec0)
    (back : Low x.ram) (ok : g.h.Supported) :
    Block g x {latch := a,bars := placed} (Configured g x.ram) := by
  have sel : (query 0x80300004).selected = true := by decide +kernel
  refine Block.bind (write_immediate (port := 0xcf8) (v := 0x80300004) (g := g)
    imm20b61d imm20b622 call20b627 ip sp back (select {latch := a,bars := placed} 0x80300004 sel)) ?_
  rintro y q ⟨out,rfl⟩
  refine Block.bind (command_call (g := g) out.ip out.sp out.kept.back) ?_
  rintro z r ⟨cmd,rfl⟩
  refine Block.bind (read_20b63b.run (g := g) (p := commandState 6) cmd.ip cmd.sp cmd.kept.back) ?_
  rintro t u ⟨rd,rfl⟩
  refine Block.cert (command_check (g := g) rd.ip rd.sp rd.eax) ?_
  rintro v ⟨pc,stack,bx,mem⟩
  exact Block.done ⟨pc,stack,by rw [mem]; exact (out.kept.trans cmd.kept).trans rd.kept,
    .inl ⟨bx,rfl,ok⟩⟩

end Kernel.Proofs.Direct.PrepPci

import Kernel.Proofs.ConsoleRunPiece
import Kernel.Proofs.ConsoleRunFields
import Kernel.Proofs.FsRecoveryForms

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a24a : Site 0x20a24a (Form.lea 0x49 7 (.base 14 (.d8 0xfc))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a24e : Site 0x20a24e (Form.imm32 0xbe 0x20c4fe) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a253 : Site 0x20a253 (Form.imm32 0xba 4) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a25d : Site 0x20a25d (Form.lea 0x48 0 (.base 5 (.d32 0xfffffe99))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a264 : Site 0x20a264 (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a266 : Site 0x20a266 (Form.nop [0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a34d : Site 0x20a34d (Form.lea 0x49 7 (.base 14 (.d8 0xed))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a351 : Site 0x20a351 (Form.imm32 0xbe 0x20c503) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a356 : Site 0x20a356 (Form.imm32 0xba 20) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a360 : Site 0x20a360 (FsRecovery.Form16.read16 0 (.rip 0x420679)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a367 : Site 0x20a367 (Form.imm32 0xb9 4) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ip20a36c : Site 0x20a36c (Form.nop [] (.base 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

structure Arguments (pc : Addr) (off : Nat) (src : Addr) (n : Nat) (x y : View) : Prop where
  ip : y.pc = pc
  di : y.regs[7] = Tx.atByte off
  si : y.regs[6] = src
  dx : y.regs[2] = bump n
  keep : KeepsRegs [2,6,7] x.regs y.regs
  ram : y.ram = x.ram

structure Inserted (pc : Addr) (off : Nat) (bytes : List UInt8) (x y : View) : Prop where
  ip : y.pc = pc
  sp : y.regs[4] = 0x123fd40
  keep : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  piece : Piece off bytes x.ram y.ram

variable {x : View} {n off count : Nat} {pc ret src : Addr} {bytes : List UInt8}

theorem insert (chunk : Chunk pc ret off src bytes)
    (args : NicExec.GuardCert n x (Arguments pc off src bytes.length x))
    (sp : x.regs[4] = 0x123fd40) (im : Immutable x.ram) :
    NicExec.GuardCert (n + (PrepCopy.Bus.cost bytes.length+1)) x (Inserted ret off bytes x) := by
  apply args.bind
  intro a h
  have rsp := (h.keep 4 (by decide) (by decide)).trans sp
  apply (chunk.invoke h.ip rsp (by rw [h.ram]; exact im) h.di h.si h.dx).weaken
  intro y out
  exact ⟨out.pc,out.sp,(h.keep.mono (by simp)).trans (out.keep.mono (by simp)),h.ram ▸ out.piece⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem arrowArgs (ip : x.pc = 0x20a24a) (ptr : x.regs[14] = Tx.atByte 156) :
    NicExec.GuardCert 3 x (Arguments 0x20a258 152 0x20c4fe 4 x) := by
  apply NicExec.GuardCert.atPc ip
  guard_step ip20a24a with [ptr]
  console_read ip20a24e
  console_read ip20a253
  refine .done ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp <;> rfl
  · simp
  · simp <;> rfl
  · intro j hj ne
    simp at ne
    simp (disch := omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem routerArgs (ip : x.pc = 0x20a25d) (bp : x.regs[5] = 0x123fe80) :
    NicExec.GuardCert 3 x (fun y => y.pc = 0x20a270 ∧ y.regs[0] = 0x123fd19 ∧
      y.regs[2] = 0 ∧ KeepsRegs [0,2] x.regs y.regs ∧ y.ram = x.ram) := by
  apply NicExec.GuardCert.atPc ip
  guard_step ip20a25d with [bp]
  console_read ip20a264
  console_read ip20a266
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simp <;> rfl
  · simp [Form.xor_self]
  · intro j hj ne
    simp at ne
    simp (disch := omega)

theorem toRouter (ip : x.pc = 0x20a24a) (ptr : x.regs[14] = Tx.atByte 156)
    (sp : x.regs[4] = 0x123fd40) (bp : x.regs[5] = 0x123fe80) (im : Immutable x.ram) :
    NicExec.GuardCert 36 x (fun y => Inserted 0x20a270 152 arrow x y ∧
      y.regs[0] = 0x123fd19 ∧ y.regs[2] = 0) := by
  apply (insert Chunk.arrow (arrowArgs ip ptr) sp im).bind (m := 3)
  intro a h
  apply (routerArgs h.ip ((h.keep 5 (by decide) (by decide)).trans bp)).weaken
  rintro y ⟨pc',ax,dx,keep,ram⟩
  exact ⟨⟨pc',(keep 4 (by decide) (by decide)).trans h.sp,h.keep.trans (keep.mono (by simp)),
    ram.symm ▸ h.piece⟩,ax,dx⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem submittedArgs (ip : x.pc = 0x20a34d) (ptr : x.regs[14] = Tx.atByte 201) :
    NicExec.GuardCert 3 x (Arguments 0x20a35b 182 0x20c503 20 x) := by
  apply NicExec.GuardCert.atPc ip
  guard_step ip20a34d with [ptr]
  console_read ip20a351
  console_read ip20a356
  refine .done ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp <;> rfl
  · simp
  · simp <;> rfl
  · intro j hj ne
    simp at ne
    simp (disch := omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem commandArgs (ip : x.pc = 0x20a360)
    (cnt : (memLoad x.ram 0x62a9e0 16).toNat = count) :
    NicExec.GuardCert 3 x (fun y => y.pc = 0x20a370 ∧
      (y.regs[0].setWidth 32).toNat = count ∧ y.regs[1] = 4 ∧
      KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  refine .issue ip20a360 ip ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (x.pc + 7 + 0x420679) 2
    rw [ip]
    direct_guard []
  change NicExec.GuardCert 2 ⟨x.pc+7,x.put 0
    ((memLoad x.ram (x.pc+7+0x420679) 16).setWidth 64),x.flags,x.ram⟩ _
  rw [ip]
  console_read ip20a367
  console_read ip20a36c
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simp only [Vector.getElem_set,show (1 : Nat) ≠ 0 by decide,ite_false,ite_true,
      BitVec.toNat_setWidth]
    have small := (memLoad x.ram 0x62a9e0#64 16).isLt
    change (memLoad x.ram 0x62a9e0#64 16).toNat = count at cnt
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),cnt]
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

theorem toCommands (ip : x.pc = 0x20a34d) (ptr : x.regs[14] = Tx.atByte 201)
    (sp : x.regs[4] = 0x123fd40) (im : Immutable x.ram)
    (cnt : (memLoad x.ram 0x62a9e0 16).toNat = count) :
    NicExec.GuardCert 116 x (fun y => Inserted 0x20a370 182 submitted x y ∧
      (y.regs[0].setWidth 32).toNat = count ∧ y.regs[1] = 4) := by
  apply (insert Chunk.submitted (submittedArgs ip ptr) sp im).bind (m := 3)
  intro a h
  have fr := h.piece.protectedFrame.mono fieldsProtected
  have rd := fr.load (n := 16) (fieldsArea.sub 26 2 (by decide))
  apply (commandArgs h.ip ((congrArg BitVec.toNat rd).trans cnt)).weaken
  rintro y ⟨pc',ax,cx,keep,ram⟩
  exact ⟨⟨pc',(keep 4 (by decide) (by decide)).trans h.sp,h.keep.trans (keep.mono (by simp)),
    ram.symm ▸ h.piece⟩,ax,cx⟩

end Kernel.Proofs.Direct.Console.Report
